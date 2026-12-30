//! This module contains a solver for complete Global Value Numbering.
//!
//! The algorithm here is based on Karthik Gargi.: A sparse algorithm for predicated global value numbering:
//! PLDI 2002 Pages 45–56: <https://dl.acm.org/doi/10.1145/512529.512536>.
//!
//! Also, to accomplish complete GVN, we use the `ValuePhi` concept which is described in
//! Rekha R. Pai.: Detection of Redundant Expressions: A Complete and Polynomial-Time Algorithm in SSA:
//! APLAS 2015 pp49-65: <https://link.springer.com/chapter/10.1007/978-3-319-26529-2_4>

use std::{cell::OnceCell, collections::BTreeSet};

use cranelift_entity::{PrimaryMap, SecondaryMap, entity_impl, packed_option::PackedOption};
use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;
use sonatina_ir::{
    AccessLoc, BlockId, ControlFlowGraph, DataFlowGraph, Function, I256, Immediate, InstId, Type,
    Value, ValueId,
    func_cursor::{CursorLocation, FuncCursor, InstInserter},
    inst::{
        BinaryInstKind, InstClassKind, InstKeyExt, OwnedInstKey, UnaryInstKind, arith, cmp,
        control_flow::BranchKind,
    },
};

use crate::{
    analysis::known_bits::{KnownBits, KnownBitsQuery},
    bitset::BitSet,
    cfg_edit::CfgEditor,
    cfg_scc::CfgSccAnalysis,
    domtree::{DomTree, DominatorTreeTraversable},
    object::lowering::{GvnFacts, GvnOperand, GvnTerm, InsertedPhi, StepFacts, StepKind},
    optim::{
        adce::divergent_blocks,
        aggregate::{CarrierSource, ObjectMemoryAnalysis, ObjectReadGvnKey},
        compare_sub_fusion::dominates,
        simplify_expr::{
            ExprFactProvider, SimplifiedResult, nontrivial_pow2_shift, simplify_key_with_facts,
        },
        steps::StepLog,
    },
    post_domtree::PostDomTree,
};

///  An initial class that assigned to all values.
///  If a value still has the initial class after value numbering, then the insn that defines the value is
///  unreachable.
const INITIAL_CLASS: Class = Class(0);

/// The rank reserved for immediates.
const IMMEDIATE_RANK: u32 = 0;

fn inst_to_gvn_key(func: &Function, inst_id: InstId) -> OwnedInstKey {
    let inst = func.dfg.inst(inst_id);
    let result_tys: Vec<_> = func
        .dfg
        .inst_results(inst_id)
        .iter()
        .map(|result| func.dfg.value_ty(*result))
        .collect();
    inst.owned_key(&result_tys)
}

fn make_gvn_unary_key(
    func: &Function,
    kind: UnaryInstKind,
    arg: ValueId,
    result_ty: Type,
) -> Option<OwnedInstKey> {
    let is = func.inst_set();
    match kind {
        UnaryInstKind::IsZero => {
            Some(cmp::IsZero::new(is.has_is_zero()?, arg).owned_key(&[result_ty]))
        }
        UnaryInstKind::Neg
        | UnaryInstKind::Fneg
        | UnaryInstKind::Fsqrt
        | UnaryInstKind::Not
        | UnaryInstKind::Bswap
        | UnaryInstKind::Clz
        | UnaryInstKind::Ctz
        | UnaryInstKind::Snego => None,
    }
}

fn make_gvn_binary_key(
    func: &Function,
    kind: BinaryInstKind,
    lhs: ValueId,
    rhs: ValueId,
    result_ty: Type,
) -> Option<OwnedInstKey> {
    let is = func.inst_set();
    match kind {
        BinaryInstKind::Add => {
            Some(arith::Add::new(is.has_add()?, lhs, rhs).owned_key(&[result_ty]))
        }
        BinaryInstKind::Sub => {
            Some(arith::Sub::new(is.has_sub()?, lhs, rhs).owned_key(&[result_ty]))
        }
        BinaryInstKind::Shl => {
            Some(arith::Shl::new(is.has_shl()?, lhs, rhs).owned_key(&[result_ty]))
        }
        _ => None,
    }
}

fn neg_source(func: &Function, value: ValueId) -> Option<ValueId> {
    let Value::Inst { inst, .. } = func.dfg.value(value) else {
        return None;
    };
    let inner = func.dfg.inst(*inst);
    if inner.kind() != InstClassKind::Unary(UnaryInstKind::Neg) {
        return None;
    }
    let values = inner.collect_values();
    let [arg] = values.as_slice() else {
        return None;
    };
    Some(*arg)
}

/// A GVN solver.
#[derive(Debug)]
pub struct GvnSolver {
    /// Store classes.
    classes: PrimaryMap<Class, ClassData>,

    /// Maps [`Value`] to [`GvnValue`].
    values: SecondaryMap<ValueId, GvnValue>,

    /// Maps [`GvnInsn`] to [`Class`].
    insn_table: FxHashMap<GvnInsn, Class>,

    /// Store edges.
    edges: PrimaryMap<Edge, EdgeData>,

    /// Maps [`Block`] to [`GvnBlock`]
    blocks: SecondaryMap<BlockId, GvnBlock>,

    value_phi_table: FxHashMap<ValuePhi, Class>,

    /// Hold always available values, i.e. immediates, globals, or function arguments.
    always_avail: Vec<ValueId>,

    /// The blocks on a CFG cycle.
    cyclic_blocks: BitSet<BlockId>,
}

struct GvnExprFacts<'a, 'b> {
    func: &'a Function,
    known_bits: &'b KnownBitsQuery,
}

impl ExprFactProvider for GvnExprFacts<'_, '_> {
    fn known_imm(&self, v: ValueId) -> Option<Immediate> {
        self.func.dfg.value_const_imm(v)
    }

    fn known_bits(&self, func: &Function, v: ValueId) -> KnownBits {
        if let Some(imm) = self.known_imm(v) {
            return KnownBits::from_imm(imm);
        }

        debug_assert_eq!(func.dfg.value_ty(v), self.func.dfg.value_ty(v));
        self.known_bits.for_value(func, v)
    }
}

impl GvnSolver {
    pub fn new() -> Self {
        Self {
            classes: PrimaryMap::default(),
            values: SecondaryMap::default(),
            insn_table: FxHashMap::default(),
            edges: PrimaryMap::default(),
            blocks: SecondaryMap::default(),
            value_phi_table: FxHashMap::default(),
            always_avail: Vec::default(),
            cyclic_blocks: BitSet::default(),
        }
    }
    /// The main entry point of the struct.
    /// `cfg` and `domtree` is modified to reflect graph structure change.
    pub fn run(
        &mut self,
        func: &mut Function,
        cfg: &mut ControlFlowGraph,
        domtree: &mut DomTree,
    ) -> bool {
        self.run_with_object_memory(func, cfg, domtree, None)
    }

    pub(crate) fn run_with_object_memory(
        &mut self,
        func: &mut Function,
        cfg: &mut ControlFlowGraph,
        domtree: &mut DomTree,
        object_memory: Option<&ObjectMemoryAnalysis>,
    ) -> bool {
        self.run_with_steps(func, cfg, domtree, object_memory, None)
    }

    pub(crate) fn run_with_steps(
        &mut self,
        func: &mut Function,
        cfg: &mut ControlFlowGraph,
        domtree: &mut DomTree,
        object_memory: Option<&ObjectMemoryAnalysis>,
        steps: Option<&mut StepLog>,
    ) -> bool {
        self.clear();
        cfg.compute(func);
        domtree.compute(cfg);

        // Return if the function has no blocks.
        if func.layout.entry_block().is_none() {
            return false;
        }

        let mut sccs = CfgSccAnalysis::new();
        sccs.compute(cfg);
        self.cyclic_blocks = domtree
            .rpo()
            .iter()
            .copied()
            .filter(|&block| {
                sccs.scc_of(block)
                    .is_some_and(|scc| sccs.scc_data(scc).is_cycle)
            })
            .collect();

        // Make dummy INITIAL_CLASS to which all values belong before congruence finding.
        self.classes.push(ClassData {
            values: BTreeSet::new(),
            gvn_insn: GvnInsn::Value(ValueId(u32::MAX)),
            value_phi: None,
        });
        debug_assert!(self.classes.len() == 1);

        // Constants get classes through the caches below. A constant missing
        // from them stays in `INITIAL_CLASS`, congruent to nothing.
        assert!(
            func.dfg.values_iter().all(|(value, data)| match *data {
                Value::Immediate { imm, .. } => func.dfg.immediates.get(&imm) == Some(&value),
                Value::Global { gv, .. } => func.dfg.globals.get(&gv) == Some(&value),
                Value::Zero { ty } => func.dfg.zeros.get(&ty) == Some(&value),
                Value::Inst { .. } | Value::Arg { .. } => true,
            }),
            "GVN input has a constant missing from the value caches"
        );

        // Make and assign classes for immediate values.
        for &value in func.dfg.immediates.values() {
            self.assign_class_to_imm_value(value);
        }

        // Make and assign classes for global values.
        for &value in func.dfg.globals.values() {
            self.assign_class_to_global_value(value);
        }

        // Make and assign classes for zero constants.
        for &value in func.dfg.zeros.values() {
            self.assign_class_to_zero_value(value);
        }

        // Assign rank to function arguments and create class for them.
        let mut rank = IMMEDIATE_RANK + 1;
        for &arg in &func.arg_values {
            self.values[arg].rank = rank;
            rank += 1;
            let gvn_insn = GvnInsn::Value(arg);
            self.always_avail.push(arg);
            let class = self.make_class(gvn_insn, None);
            self.assign_class(arg, class);
        }

        let known_bits = KnownBitsQuery::new(func);

        // Iterate all insns in RPO to assign ranks and analyze edges information.
        for &block in domtree.rpo() {
            // Assign rank to the block.
            self.blocks[block].rank = rank;
            rank += 1;

            let insts: Vec<_> = func.layout.iter_inst(block).collect();
            for insn in insts {
                for &inst_result in func.dfg.inst_results(insn) {
                    self.values[inst_result].rank = rank;
                    rank += 1;
                }

                // Make edge data and attach the edge to the originating block and the destinating block.
                if let Some(branch) = func.dfg.branch_info(insn) {
                    match branch.branch_kind() {
                        BranchKind::Jump(jump) => {
                            let dest = *jump.dest();
                            self.add_edge_info(block, dest, None, None, None);
                        }
                        BranchKind::Br(branch) => {
                            let cond = *branch.cond();

                            let then_block = *branch.nz_dest();
                            let else_block = *branch.z_dest();

                            // Create predicate for each edges.
                            // TODO: We need more elaborate representation of predicate.
                            let then_predicate =
                                self.extract_edge_predicate(func, &known_bits, cond, true);
                            let else_predicate =
                                self.extract_edge_predicate(func, &known_bits, cond, false);

                            // Make immediates to which the predicate and `cond` is evaluated when
                            // the edge is selected. Word branches are truthy, so the zero edge is
                            // exact but the nonzero edge is only exact when the condition is known
                            // to be normalized to 0/1.
                            let then_imm = self.branch_resolved_cond(func, &known_bits, cond, true);
                            let else_imm =
                                self.branch_resolved_cond(func, &known_bits, cond, false);

                            self.add_edge_info(
                                block,
                                then_block,
                                Some(cond),
                                then_predicate,
                                then_imm,
                            );
                            self.add_edge_info(
                                block,
                                else_block,
                                Some(cond),
                                else_predicate,
                                else_imm,
                            );
                        }
                        BranchKind::BrTable(br_table) => {
                            // Add edge destinating to default block.
                            if let Some(default) = *br_table.default() {
                                self.add_edge_info(block, default, None, None, None);
                            }
                            let cond = *br_table.scrutinee();

                            for (value, dest) in br_table.table() {
                                self.add_edge_info(block, *dest, Some(cond), None, Some(*value));
                            }
                        }
                    }
                }
            }
        }

        // Make the entry block reachable.
        let entry = func.layout.entry_block().unwrap();
        self.blocks[entry].reachable = true;
        let mut domtree_traversable = DominatorTreeTraversable::default();
        domtree_traversable.compute(domtree);

        // Reassign congruence classes until no more change happens.
        let mut touched = SecondaryMap::<BlockId, bool>::default();
        touched[entry] = true;
        loop {
            let mut changed = false;
            let mut next_touched = SecondaryMap::<BlockId, bool>::default();
            let mut next_touched_any = false;
            let mut retouch_all_reachable = false;

            for &block in domtree.rpo() {
                // If block is unreachable or untouched, skip all insns in the block.
                if !self.blocks[block].reachable || !touched[block] {
                    continue;
                }

                let mut block_changed = false;
                let mut next_insn = func.layout.first_inst_of(block);
                while let Some(insn) = next_insn {
                    // Reassign congruence class to the result value of the insn.
                    let inst_results = func.dfg.inst_results(insn).to_vec();
                    for inst_result in inst_results {
                        let result = self.reassign_congruence(
                            func,
                            domtree,
                            &known_bits,
                            object_memory,
                            insn,
                            inst_result,
                        );
                        if result.changed() {
                            changed = true;
                            block_changed = true;

                            match result.retouch {
                                CanonicalRetouch::None => {}
                                CanonicalRetouch::DirectUsers => {
                                    for &user in func.dfg.users(inst_result) {
                                        next_touched_any |= Self::mark_touched(
                                            &mut next_touched,
                                            func.layout.inst_block(user),
                                        );
                                    }
                                }
                                // Leader and value-phi changes affect canonicalized queries
                                // beyond the moved value's direct users. Fall back to a full
                                // rescan until we have explicit dependency tracking for
                                // canonicalized keys.
                                CanonicalRetouch::AllReachable => retouch_all_reachable = true,
                            }
                        }
                    }
                    next_insn = func.layout.next_inst_of(insn);
                }

                // If insn is terminator, analyze it to update edge and block reachability.
                if let Some(last_insn) = func.layout.last_inst_of(block) {
                    let edge_changes = self.analyze_last_insn(func, domtree, block, last_insn);
                    if !edge_changes.is_empty() {
                        changed = true;
                        block_changed = true;
                    }
                    for change in edge_changes {
                        next_touched_any |= Self::mark_touched(&mut next_touched, change.dest);
                        if change.dest_was_reachable {
                            next_touched_any |= self.mark_path_fact_dependents_touched(
                                &domtree_traversable,
                                &mut next_touched,
                                change.dest,
                            );
                        }
                    }
                }

                if block_changed {
                    next_touched_any |= Self::mark_touched(&mut next_touched, block);
                }
            }

            if retouch_all_reachable {
                for &reachable_block in domtree.rpo() {
                    if self.blocks[reachable_block].reachable {
                        next_touched_any |= Self::mark_touched(&mut next_touched, reachable_block);
                    }
                }
            }

            if !changed {
                break;
            }

            if !next_touched_any {
                for &block in domtree.rpo() {
                    if self.blocks[block].reachable {
                        Self::mark_touched(&mut next_touched, block);
                    }
                }
            }

            touched = next_touched;
        }

        // Remove redundant insn and unreachable block.
        let mut remover = RedundantCodeRemover::new(self);
        remover.remove_redundant_code(func, cfg, domtree, object_memory, &known_bits, steps)
    }

    /// Clear all internal data of the solver.
    pub fn clear(&mut self) {
        self.classes.clear();
        self.values.clear();
        self.insn_table.clear();
        self.edges.clear();
        self.blocks.clear();
        self.value_phi_table.clear();
        self.always_avail.clear();
        self.cyclic_blocks.clear();
    }

    fn mark_touched(next_touched: &mut SecondaryMap<BlockId, bool>, block: BlockId) -> bool {
        if next_touched[block] {
            false
        } else {
            next_touched[block] = true;
            true
        }
    }

    fn mark_path_fact_dependents_touched(
        &self,
        domtree_traversable: &DominatorTreeTraversable,
        next_touched: &mut SecondaryMap<BlockId, bool>,
        block: BlockId,
    ) -> bool {
        let mut changed = false;
        let mut stack = vec![block];
        while let Some(current) = stack.pop() {
            if current != block && self.blocks[current].reachable {
                changed |= Self::mark_touched(next_touched, current);
            }
            if self.blocks[current].reachable {
                for edge in &self.blocks[current].out_edges {
                    let edge_data = self.edge_data(*edge);
                    if edge_data.reachable {
                        // Phi keys in a successor can depend on path facts inferred at
                        // `current` for the incoming argument from `current`.
                        changed |= Self::mark_touched(next_touched, edge_data.to);
                    }
                }
                stack.extend_from_slice(domtree_traversable.children_of(current));
            }
        }
        changed
    }

    /// Analyze the last insn of the block.
    /// This function updates reachability of the edges and blocks.
    ///
    /// Returns the edges whose reachability changed.
    fn analyze_last_insn(
        &mut self,
        func: &Function,
        domtree: &DomTree,
        block: BlockId,
        insn: InstId,
    ) -> SmallVec<[EdgeReachabilityChange; 4]> {
        match func
            .dfg
            .branch_info(insn)
            .map(|branch| branch.branch_kind())
        {
            Some(BranchKind::Jump(_)) => {
                let out_edges = &self.blocks[block].out_edges;
                debug_assert_eq!(out_edges.len(), 1);
                let out_edge = out_edges[0];
                self.mark_edge_reachable(out_edge).into_iter().collect()
            }

            Some(BranchKind::Br(branch)) => {
                let cond = *branch.cond();
                let out_edges = &self.blocks[block].out_edges;
                debug_assert_eq!(out_edges.len(), 2);
                let then_edge = out_edges[0];
                let else_edge = out_edges[1];
                let then_dest = *branch.nz_dest();
                let else_dest = *branch.z_dest();

                // `br cond X X` is semantically an unconditional jump to `X`.
                // Both CFG edges must be marked reachable; otherwise later edge-pruning can
                // remove destination `X` and incorrectly turn the branch into `unreachable`.
                if then_dest == else_dest {
                    return self.mark_edges_reachable([then_edge, else_edge]);
                }

                // Try to infer reachability of edges.
                if self.infer_edge_reachability(func, cond, then_edge, domtree) {
                    self.mark_edge_reachable(then_edge).into_iter().collect()
                } else if self.infer_edge_reachability(func, cond, else_edge, domtree) {
                    self.mark_edge_reachable(else_edge).into_iter().collect()
                } else {
                    // Mark both edges if inference failed.
                    self.mark_edges_reachable([then_edge, else_edge])
                }
            }

            Some(BranchKind::BrTable(br_table)) => {
                let cond = *br_table.scrutinee();
                let out_edges = self.blocks[block].out_edges.clone();
                let table_offset = usize::from(br_table.default().is_some());
                debug_assert_eq!(out_edges.len(), br_table.table().len() + table_offset);

                // Iterate table entry, if one of the entry value is congruent to cond, then mark
                // the edge as reachable and stop marking.
                for (idx, _) in br_table.table().iter().enumerate() {
                    let edge = out_edges[table_offset + idx];
                    if self.infer_edge_reachability(func, cond, edge, domtree) {
                        return self.mark_edge_reachable(edge).into_iter().collect();
                    }
                }

                // If `cond` is a known immediate and no keyed edge is selected, the default edge
                // is the only reachable edge.
                if table_offset == 1
                    && func
                        .dfg
                        .value_imm(self.infer_value_at_block(func, domtree, cond, block))
                        .is_some()
                {
                    return self.mark_edge_reachable(out_edges[0]).into_iter().collect();
                }

                // If none of entry values is congruent to the cond, then mark all edges as
                // reachable.
                self.mark_edges_reachable(out_edges)
            }

            None => SmallVec::new(),
        }
    }

    /// Search and assign congruence class to the `inst_result`.
    /// Returns `true` if congruence class is changed.
    fn reassign_congruence(
        &mut self,
        func: &mut Function,
        domtree: &DomTree,
        known_bits: &KnownBitsQuery,
        object_memory: Option<&ObjectMemoryAnalysis>,
        insn: InstId,
        inst_result: ValueId,
    ) -> ReassignResult {
        let object_read = self.object_read_gvn_insn(func, object_memory, insn, inst_result);
        let gvn_insn = if let Some(gvn_insn) = object_read.clone() {
            gvn_insn
        } else {
            let block = func.layout.inst_block(insn);
            let Some(result_idx) = func.dfg.value_result_idx(inst_result) else {
                return ReassignResult::default();
            };
            self.perform_symbolic_evaluation(
                func,
                domtree,
                known_bits,
                inst_to_gvn_key(func, insn),
                result_idx,
                block,
            )
        };

        // If insn has a side effect, create new class if the value still belongs to
        // `INITIAL_CLASS`. A phi has none: its class follows its inputs.
        // Frame-invariant observations have stable values for the same
        // operands. Number them together so their consumers can simplify,
        // but leave the reads themselves in place for cheap rematerialization.
        if func.dfg.effect_summary(insn).has_effect()
            && object_read.is_none()
            && !func.dfg.inst(insn).is_frame_invariant_read()
        {
            if self.value_class(inst_result) == INITIAL_CLASS {
                let class = self.make_class(gvn_insn, None);
                let move_result = self.assign_class(inst_result, class);
                return ReassignResult::for_class_move(move_result.retouch);
            } else {
                return ReassignResult::default();
            }
        }

        let mut value_phi_changed = false;
        let new_class = if let GvnInsn::Value(value) = &gvn_insn {
            // If `gvn_insn` is value itself, just use the class of the value.
            self.value_class(*value)
        } else if let Some(class) = self.insn_table.get(&gvn_insn).copied() {
            // If gvn_insn is already inserted, use corresponding class.

            // We need to recompute value phi for the class to reflect reachability changes and
            // leader changes.
            value_phi_changed |=
                self.recompute_value_phi(func, domtree, known_bits, inst_result, class);
            class
        } else if let Some(value_phi) = ValuePhiFinder::new(self, domtree, known_bits, inst_result)
            .compute_value_phi(func, &gvn_insn)
        {
            if let Some(class) = self.value_phi_table.get(&value_phi) {
                *class
            } else {
                self.make_class(gvn_insn.clone(), Some(value_phi))
            }
        } else {
            self.make_class(gvn_insn.clone(), None)
        };

        let old_class = self.value_class(inst_result);
        if old_class == new_class {
            ReassignResult::for_value_phi_change(value_phi_changed)
        } else {
            let move_result = self.assign_class(inst_result, new_class);
            let retouch = if value_phi_changed {
                CanonicalRetouch::AllReachable
            } else {
                move_result.retouch.max(CanonicalRetouch::DirectUsers)
            };
            ReassignResult { retouch }
        }
    }

    fn object_read_gvn_insn(
        &self,
        func: &Function,
        object_memory: Option<&ObjectMemoryAnalysis>,
        insn: InstId,
        inst_result: ValueId,
    ) -> Option<GvnInsn> {
        let read = object_memory?.read_state(insn)?;
        let key = read.key();
        // A read of exactly the carried slice gives the carried value.
        if let CarrierSource::Value(value) = key.source
            && key.carrier_slice == key.read_slice
            && func.dfg.value_ty(value) == func.dfg.value_ty(inst_result)
        {
            return Some(GvnInsn::Value(value));
        }
        Some(GvnInsn::ObjectRead(key))
    }

    /// Perform value phi computation for the value.
    ///
    /// Returns `true` if computed value phi is changed from the old value phi of the value class.
    /// The computed value phi is assigned to the class's value phi.
    fn recompute_value_phi(
        &mut self,
        func: &mut Function,
        domtree: &DomTree,
        known_bits: &KnownBitsQuery,
        inst_result: ValueId,
        class: Class,
    ) -> bool {
        // Merging classes can leave multiple expression keys pointing at this class.
        // Its annotation belongs to the canonical expression, not the member being
        // revisited. Recomputing from different members can alternate between a
        // value phi and None forever, preventing the solver from reaching a fixpoint.
        let canonical_insn = self.classes[class].gvn_insn.clone();
        let value_phi = ValuePhiFinder::new(self, domtree, known_bits, inst_result)
            .compute_value_phi(func, &canonical_insn);
        self.update_class_value_phi(class, value_phi)
    }

    fn mark_edges_reachable(
        &mut self,
        edges: impl IntoIterator<Item = Edge>,
    ) -> SmallVec<[EdgeReachabilityChange; 4]> {
        edges
            .into_iter()
            .filter_map(|edge| self.mark_edge_reachable(edge))
            .collect()
    }

    /// Mark the edge and its destinating block as reachable if they are still unreachable.
    ///
    /// Returns a change record if the edge becomes reachable.
    fn mark_edge_reachable(&mut self, edge: Edge) -> Option<EdgeReachabilityChange> {
        let dest = self.edges[edge].to;
        if self.edges[edge].reachable {
            return None;
        }

        let dest_was_reachable = self.blocks[dest].reachable;
        self.edges[edge].reachable = true;
        self.blocks[dest].reachable = true;
        Some(EdgeReachabilityChange {
            dest,
            dest_was_reachable,
        })
    }

    /// Returns `true` if the `edge` is inferred as being reachable.
    /// If this function returns `true` then other outgoing edges from the same originating block
    /// are guaranteed to be unreachable.
    ///
    /// Edge is inferred as reachable if inferred cond value is congruent to the `resolved_cond` of the edge.
    fn infer_edge_reachability(
        &self,
        func: &Function,
        cond: ValueId,
        edge: Edge,
        domtree: &DomTree,
    ) -> bool {
        let edge_data = &self.edges[edge];
        // If `resolved_cond` doesn't exist, then the edge must be non conditional jump.
        let resolved_cond = match edge_data.resolved_cond.expand() {
            Some(cond) => cond,
            None => return edge_data.cond.expand().is_none(),
        };

        let inferred_value = self.infer_value_at_block(func, domtree, cond, edge_data.from);
        self.is_congruent_value(inferred_value, resolved_cond)
    }

    /// Returns representative value at the block by using edge's predicate.
    ///
    /// `value` can be inferred to `value2` if
    /// 1. The predicate of dominant incoming edge is represented as `value1 == value2`.
    /// 2. `value` is congruent to value1
    /// 3. `value2`.rank < `value`.rank.
    ///
    /// This process is recursively applied while tracing idom chain.
    /// If the dominant edge is back edge, then this process is stopped to avoid infinite loop.
    ///
    /// # Example
    /// In the below example, `value` inside if block is inferred to `value2`.
    ///
    /// ```pseudo
    /// let value2 = .. (rank0)
    /// let value1 = .. (rank1)
    /// let value = value1 + 0 (rank2)
    /// if value1 == value2 {
    ///     use value
    /// }
    /// ```
    fn infer_value_at_block(
        &self,
        func: &Function,
        domtree: &DomTree,
        value: ValueId,
        target_block: BlockId,
    ) -> ValueId {
        let mut rep_value = self.leader(value);

        let mut current_block = Some(target_block);
        // Try to infer value until the representative value becomes immediate or current block
        // becomes `None`.
        while current_block.is_some()
            && !func.dfg.value_is_imm(rep_value)
            && !func.dfg.value_is_zero(rep_value)
        {
            let block = current_block.unwrap();
            if let Some(dominant_edge) = self.dominant_reachable_in_edges(block) {
                // Stop looking up the value to avoid infinite lookup loop.
                if self.is_back_edge(dominant_edge) {
                    break;
                }

                // If the value inference succeeds, restart inference with the new representative value.
                if let Some(value) = self.infer_value_impl(dominant_edge, rep_value) {
                    if self.value_rank(value) < self.value_rank(rep_value) {
                        rep_value = value;
                        current_block = Some(target_block);
                    } else {
                        current_block = Some(self.edge_data(dominant_edge).from);
                    }
                } else {
                    // If the inference failed, change the current block to the originating block
                    // of the edge.
                    current_block = Some(self.edge_data(dominant_edge).from);
                }
            } else {
                // If no dominant edge found, change the current block to the immediate dominator
                // of the current block.
                current_block = domtree.idom_of(block);
            }
        }

        rep_value
    }

    /// Returns representative value at the edge by using edge's predicate.
    ///
    /// This is used to infer phi arguments which is guaranteed to flow through the specified edge.
    fn infer_value_at_edge(
        &self,
        func: &Function,
        domtree: &DomTree,
        value: ValueId,
        edge: Edge,
    ) -> ValueId {
        let mut rep_value = self.leader(value);

        if let Some(inferred_value) = self.infer_value_impl(edge, rep_value) {
            rep_value = inferred_value;
        }

        self.infer_value_at_block(func, domtree, rep_value, self.edge_data(edge).from)
    }

    /// A helper function to infer value using edge predicate.
    ///
    /// Returns inferred `value2` iff
    /// 1. The predicate of the `edge` is represented as `value1 == value2`.
    /// 2. `value` is congruent to value1
    /// 3. `value2`.rank < `value`.rank.
    fn infer_value_impl(&self, edge: Edge, value: ValueId) -> Option<ValueId> {
        let edge_data = self.edge_data(edge);
        let edge_cond = edge_data.cond.expand()?;
        // If value is congruent to edge cond value, then return resolved cond of the edge.
        if self.is_congruent_value(edge_cond, value)
            && let Some(resolved_cond) = edge_data.resolved_cond.expand()
        {
            return Some(resolved_cond);
        }

        let predicate = edge_data.predicate.as_ref()?;

        match predicate {
            PredicateRelation::Eq { lhs, rhs } => {
                if self.is_congruent_value(*lhs, value)
                    && self.value_rank(*rhs) < self.value_rank(value)
                {
                    Some(*rhs)
                } else if self.is_congruent_value(*rhs, value)
                    && self.value_rank(*lhs) < self.value_rank(value)
                {
                    Some(*lhs)
                } else {
                    None
                }
            }
        }
    }

    /// Returns reachable incoming edges of the block.
    fn reachable_in_edges(&self, block: BlockId) -> impl Iterator<Item = &Edge> {
        self.blocks[block]
            .in_edges
            .iter()
            .filter(|edge| self.edge_data(**edge).reachable)
    }

    /// Returns the incoming edge if the edge is only one reachable edge to the block.
    fn dominant_reachable_in_edges(&self, block: BlockId) -> Option<Edge> {
        let mut edges = self.reachable_in_edges(block);

        let dominant = edges.next()?;
        if edges.next().is_none() {
            Some(*dominant)
        } else {
            None
        }
    }

    /// Returns `true` if two values are congruent.
    /// NOTE: Returns `false` if both values belong to `INITIAL_CLASS`.
    fn is_congruent_value(&self, lhs: ValueId, rhs: ValueId) -> bool {
        let lhs_class = self.values[lhs].class;
        let rhs_class = self.values[rhs].class;
        (lhs_class == rhs_class) && (lhs_class != INITIAL_CLASS)
    }

    /// Perform symbolic evaluation for the `insn_data`.
    fn perform_symbolic_evaluation(
        &mut self,
        func: &mut Function,
        domtree: &DomTree,
        known_bits: &KnownBitsQuery,
        insn_expr: OwnedInstKey,
        result_idx: usize,
        block: BlockId,
    ) -> GvnInsn {
        // Get canonicalized insn by swapping arguments with leader values.
        //
        // If the insn is commutative, then argument order is also canonicalized.
        // And if the insn is phi, arguments from unreachable edges are omitted.
        let insn_expr = if let Some(phi_args) = insn_expr.phi_args() {
            let edges = &self.blocks[block].in_edges;
            let mut canonical_phi_args = SmallVec::with_capacity(phi_args.len());
            for &(value, from) in phi_args {
                match self.reachable_edge_state(edges, from, block) {
                    ReachableEdgeState::None => continue,
                    ReachableEdgeState::One(edge) => {
                        let inferred_value = self.infer_value_at_edge(func, domtree, value, edge);
                        canonical_phi_args.push((inferred_value, from));
                    }
                    // Phi arguments are keyed by predecessor block, not by edge. When multiple
                    // reachable edges exist from the same predecessor to this block, edge-specific
                    // predicate inference is not valid.
                    ReachableEdgeState::Many => {
                        let inferred_value = self.infer_value_at_block(func, domtree, value, from);
                        canonical_phi_args.push((inferred_value, from));
                    }
                }
            }

            // Canonicalize the argument order by block rank.
            canonical_phi_args.sort_unstable_by(|(_, block1), (_, block2)| {
                self.block_rank(*block1).cmp(&self.block_rank(*block2))
            });
            insn_expr.with_phi_args(canonical_phi_args).unwrap()
        } else if let Some(arg) = insn_expr.unary_arg() {
            let arg = self.infer_value_at_block(func, domtree, arg, block);
            insn_expr.with_unary_arg(arg).unwrap()
        } else if let Some((lhs, rhs)) = insn_expr.binary_args() {
            let mut lhs = self.infer_value_at_block(func, domtree, lhs, block);
            let mut rhs = self.infer_value_at_block(func, domtree, rhs, block);

            if insn_expr.is_commutative_binary() && self.value_rank(rhs) < self.value_rank(lhs) {
                std::mem::swap(&mut lhs, &mut rhs);
            }

            insn_expr.with_binary_args(lhs, rhs).unwrap()
        } else if let Some((arg, _)) = insn_expr.cast_arg_ty() {
            let arg = self.infer_value_at_block(func, domtree, arg, block);
            insn_expr.with_cast_arg(arg).unwrap()
        } else {
            let canonical_values: Vec<_> = insn_expr
                .values()
                .iter()
                .map(|&value| self.infer_value_at_block(func, domtree, value, block))
                .collect();
            if canonical_values.as_slice() == insn_expr.values() {
                insn_expr
            } else {
                insn_expr.with_values(canonical_values).unwrap_or(insn_expr)
            }
        };

        if let Some(result) = self.perform_simplification(func, known_bits, &insn_expr, result_idx)
        {
            result
        } else if insn_expr.phi_args().is_some() {
            GvnInsn::Phi {
                key: insn_expr,
                block,
            }
        } else {
            GvnInsn::expr(insn_expr, result_idx)
        }
    }

    /// Perform insn simplification.
    fn perform_simplification(
        &mut self,
        func: &mut Function,
        known_bits: &KnownBitsQuery,
        insn_expr: &OwnedInstKey,
        result_idx: usize,
    ) -> Option<GvnInsn> {
        let simplified = {
            let facts = GvnExprFacts { func, known_bits };
            simplify_key_with_facts(func, insn_expr, &facts).result(result_idx)
        };
        if let Some(result_ty) = insn_expr.result_tys().get(result_idx).copied()
            && let Some(result) = self.simplified_result_to_gvn(func, simplified, result_ty)
        {
            return Some(result);
        }

        if let InstClassKind::Binary(kind) = insn_expr.kind() {
            let (lhs, rhs) = insn_expr.binary_args()?;

            if matches!(kind, BinaryInstKind::Sub)
                && let Some(value) = self.simplify_sub_add_cancellation(func, lhs, rhs)
            {
                return Some(GvnInsn::Value(value));
            }

            if matches!(kind, BinaryInstKind::Add)
                && let Some(value) = self.simplify_add_sub_cancellation(func, lhs, rhs)
            {
                return Some(GvnInsn::Value(value));
            }

            if result_idx == 0
                && let Some(result_ty) = insn_expr.result_tys().first().copied()
            {
                if kind == BinaryInstKind::Eq
                    && func.dfg.value_ty(lhs).is_integral()
                    && func.dfg.value_ty(rhs).is_integral()
                {
                    if func.dfg.value_imm(lhs).is_some_and(Immediate::is_zero)
                        && let Some(key) =
                            make_gvn_unary_key(func, UnaryInstKind::IsZero, rhs, result_ty)
                    {
                        return Some(GvnInsn::expr(key, 0));
                    }
                    if func.dfg.value_imm(rhs).is_some_and(Immediate::is_zero)
                        && let Some(key) =
                            make_gvn_unary_key(func, UnaryInstKind::IsZero, lhs, result_ty)
                    {
                        return Some(GvnInsn::expr(key, 0));
                    }
                }

                if kind == BinaryInstKind::Add {
                    if let Some(arg) = neg_source(func, rhs)
                        && let Some(key) =
                            make_gvn_binary_key(func, BinaryInstKind::Sub, lhs, arg, result_ty)
                    {
                        return Some(GvnInsn::expr(key, 0));
                    }
                    if let Some(arg) = neg_source(func, lhs)
                        && let Some(key) =
                            make_gvn_binary_key(func, BinaryInstKind::Sub, rhs, arg, result_ty)
                    {
                        return Some(GvnInsn::expr(key, 0));
                    }
                }

                if kind == BinaryInstKind::Sub
                    && let Some(arg) = neg_source(func, rhs)
                    && let Some(key) =
                        make_gvn_binary_key(func, BinaryInstKind::Add, lhs, arg, result_ty)
                {
                    return Some(GvnInsn::expr(key, 0));
                }

                if kind == BinaryInstKind::Mul {
                    if let Some(imm) = func.dfg.value_imm(lhs)
                        && let Some(shift) = nontrivial_pow2_shift(imm)
                    {
                        let shift = self.make_imm(
                            &mut func.dfg,
                            Immediate::from_i256(sonatina_ir::I256::from(shift), imm.ty()),
                        );
                        if let Some(key) =
                            make_gvn_binary_key(func, BinaryInstKind::Shl, shift, rhs, result_ty)
                        {
                            return Some(GvnInsn::expr(key, 0));
                        }
                    }
                    if let Some(imm) = func.dfg.value_imm(rhs)
                        && let Some(shift) = nontrivial_pow2_shift(imm)
                    {
                        let shift = self.make_imm(
                            &mut func.dfg,
                            Immediate::from_i256(sonatina_ir::I256::from(shift), imm.ty()),
                        );
                        if let Some(key) =
                            make_gvn_binary_key(func, BinaryInstKind::Shl, shift, lhs, result_ty)
                        {
                            return Some(GvnInsn::expr(key, 0));
                        }
                    }
                }
            }
        }

        if let Some(phi_args) = insn_expr.phi_args() {
            return phi_args
                .first()
                .map(|(value, _)| *value)
                .filter(|first| phi_args.iter().all(|(value, _)| value == first))
                .map(GvnInsn::Value);
        }

        None
    }

    fn simplify_sub_add_cancellation(
        &self,
        func: &Function,
        lhs: ValueId,
        rhs: ValueId,
    ) -> Option<ValueId> {
        self.simplify_sub_add_cancellation_impl(func, lhs, rhs)
            .or_else(|| {
                let leader = self.leader(lhs);
                (leader != lhs)
                    .then(|| self.simplify_sub_add_cancellation_impl(func, leader, rhs))
                    .flatten()
            })
    }

    fn simplify_sub_add_cancellation_impl(
        &self,
        func: &Function,
        lhs: ValueId,
        rhs: ValueId,
    ) -> Option<ValueId> {
        let (add_lhs, add_rhs) = self.binary_args_of_value(func, lhs, BinaryInstKind::Add)?;
        if self.is_congruent_value(add_rhs, rhs) {
            return Some(add_lhs);
        }
        if self.is_congruent_value(add_lhs, rhs) {
            return Some(add_rhs);
        }

        None
    }

    fn simplify_add_sub_cancellation(
        &self,
        func: &Function,
        lhs: ValueId,
        rhs: ValueId,
    ) -> Option<ValueId> {
        self.simplify_add_sub_cancellation_impl(func, lhs, rhs)
            .or_else(|| self.simplify_add_sub_cancellation_impl(func, rhs, lhs))
    }

    fn simplify_add_sub_cancellation_impl(
        &self,
        func: &Function,
        lhs: ValueId,
        rhs: ValueId,
    ) -> Option<ValueId> {
        let (sub_lhs, sub_rhs) = self.binary_args_of_value(func, lhs, BinaryInstKind::Sub)?;
        self.is_congruent_value(sub_rhs, rhs).then_some(sub_lhs)
    }

    fn binary_args_of_value(
        &self,
        func: &Function,
        value: ValueId,
        kind: BinaryInstKind,
    ) -> Option<(ValueId, ValueId)> {
        let class = self.value_class(value);
        if class != INITIAL_CLASS
            && let GvnInsn::Expr { key: insn_expr, .. } = &self.classes[class].gvn_insn
            && matches!(insn_expr.kind(), InstClassKind::Binary(expr_kind) if expr_kind == kind)
            && let Some(args) = insn_expr.binary_args()
        {
            return Some(args);
        }

        let Value::Inst { inst, .. } = func.dfg.value(value) else {
            return None;
        };
        let insn_expr = inst_to_gvn_key(func, *inst);
        (matches!(insn_expr.kind(), InstClassKind::Binary(expr_kind) if expr_kind == kind))
            .then_some(())
            .and_then(|_| insn_expr.binary_args())
    }

    fn simplified_result_to_gvn(
        &mut self,
        func: &mut Function,
        simplified: SimplifiedResult,
        result_ty: Type,
    ) -> Option<GvnInsn> {
        match simplified {
            SimplifiedResult::Const(imm) if imm.ty() == result_ty => {
                let value = self.make_imm(&mut func.dfg, imm);
                Some(GvnInsn::Value(value))
            }
            SimplifiedResult::Copy(value) if func.dfg.value_ty(value) == result_ty => {
                Some(GvnInsn::Value(value))
            }
            SimplifiedResult::Const(_) | SimplifiedResult::Copy(_) | SimplifiedResult::NoChange => {
                None
            }
        }
    }

    fn branch_resolved_cond(
        &mut self,
        func: &mut Function,
        known_bits: &KnownBitsQuery,
        cond: ValueId,
        edge_truth: bool,
    ) -> Option<ValueId> {
        let cond_ty = func.dfg.value_ty(cond);
        if cond_ty == Type::I1 {
            return self.make_bool_imm(&mut func.dfg, cond_ty, edge_truth);
        }

        if cond_ty == Type::I256 && (!edge_truth || known_bits.fits_in_low_bits(func, cond, 1)) {
            return self.make_bool_imm(&mut func.dfg, cond_ty, edge_truth);
        }

        None
    }

    fn extract_edge_predicate(
        &mut self,
        func: &mut Function,
        known_bits: &KnownBitsQuery,
        cond: ValueId,
        edge_truth: bool,
    ) -> Option<PredicateRelation> {
        let (inst, result_idx) = func.dfg.value_inst_result(cond)?;
        let mut gvn_insn = GvnInsn::expr(inst_to_gvn_key(func, inst), result_idx);
        let mut expected_true = edge_truth;

        // Canonicalize predicates by peeling `not` and mapping `ne == false` to `eq`. Only an
        // `i1` `not` is a logical not: a word `not` is zero only when its operand is all ones.
        for _ in 0..16 {
            let (insn_expr, result_idx) = gvn_insn.expr_parts()?;

            if let Some(simplified) =
                self.perform_simplification(func, known_bits, insn_expr, result_idx)
                && let GvnInsn::Value(value) = simplified
                && let Some((value_inst, value_result_idx)) = func.dfg.value_inst_result(value)
            {
                gvn_insn = GvnInsn::expr(inst_to_gvn_key(func, value_inst), value_result_idx);
                continue;
            }

            if matches!(insn_expr.kind(), InstClassKind::Unary(UnaryInstKind::Not))
                && let Some(arg) = insn_expr.unary_arg()
                && func.dfg.value_ty(arg) == Type::I1
                && let Some((inner_inst, inner_result_idx)) = func.dfg.value_inst_result(arg)
            {
                gvn_insn = GvnInsn::expr(inst_to_gvn_key(func, inner_inst), inner_result_idx);
                expected_true = !expected_true;
                continue;
            }

            if let InstClassKind::Binary(kind @ (BinaryInstKind::Eq | BinaryInstKind::Ne)) =
                insn_expr.kind()
                && let Some((lhs, rhs)) = insn_expr.binary_args()
                && let Some((arg, imm)) =
                    self.bool_compare_arg_and_const(func, known_bits, lhs, rhs)
            {
                expected_true = match kind {
                    BinaryInstKind::Eq => expected_true == imm,
                    BinaryInstKind::Ne => expected_true != imm,
                    _ => unreachable!(),
                };

                if let Some((arg_inst, arg_result_idx)) = func.dfg.value_inst_result(arg) {
                    gvn_insn = GvnInsn::expr(inst_to_gvn_key(func, arg_inst), arg_result_idx);
                    continue;
                }

                let arg_ty = func.dfg.value_ty(arg);
                let expected = self.make_bool_imm(&mut func.dfg, arg_ty, expected_true)?;
                return Some(PredicateRelation::Eq {
                    lhs: arg,
                    rhs: expected,
                });
            }

            if let InstClassKind::Binary(BinaryInstKind::Eq) = insn_expr.kind()
                && expected_true
            {
                let (lhs, rhs) = insn_expr.binary_args()?;
                return Some(PredicateRelation::Eq { lhs, rhs });
            }

            if let InstClassKind::Binary(BinaryInstKind::Ne) = insn_expr.kind()
                && !expected_true
            {
                let (lhs, rhs) = insn_expr.binary_args()?;
                return Some(PredicateRelation::Eq { lhs, rhs });
            }

            if let InstClassKind::Unary(UnaryInstKind::IsZero) = insn_expr.kind()
                && let Some(arg) = insn_expr.unary_arg()
            {
                let arg_ty = func.dfg.value_ty(arg);
                // A pointer has no immediate form.
                if !arg_ty.is_integral() {
                    return None;
                }
                if expected_true {
                    let zero = self.make_imm(&mut func.dfg, Immediate::zero(arg_ty));
                    return Some(PredicateRelation::Eq {
                        lhs: arg,
                        rhs: zero,
                    });
                }

                if arg_ty == Type::I1 || known_bits.fits_in_low_bits(func, arg, 1) {
                    let one = self.make_bool_imm(&mut func.dfg, arg_ty, true)?;
                    return Some(PredicateRelation::Eq { lhs: arg, rhs: one });
                }
            }

            return None;
        }

        None
    }

    fn make_bool_imm(&mut self, dfg: &mut DataFlowGraph, ty: Type, value: bool) -> Option<ValueId> {
        let imm = match ty {
            Type::I1 => Immediate::from(value),
            Type::I256 => Immediate::from_i256(I256::from(u8::from(value)), Type::I256),
            _ => return None,
        };
        Some(self.make_imm(dfg, imm))
    }

    fn bool_compare_arg_and_const(
        &self,
        func: &Function,
        known_bits: &KnownBitsQuery,
        lhs: ValueId,
        rhs: ValueId,
    ) -> Option<(ValueId, bool)> {
        match (
            Self::value_bool_imm(func, lhs),
            Self::value_bool_imm(func, rhs),
        ) {
            (Some(lhs_imm), None) if Self::is_normalized_bool(func, known_bits, rhs) => {
                Some((rhs, lhs_imm))
            }
            (None, Some(rhs_imm)) if Self::is_normalized_bool(func, known_bits, lhs) => {
                Some((lhs, rhs_imm))
            }
            _ => None,
        }
    }

    fn is_normalized_bool(func: &Function, known_bits: &KnownBitsQuery, value: ValueId) -> bool {
        let ty = func.dfg.value_ty(value);
        ty == Type::I1 || (ty == Type::I256 && known_bits.fits_in_low_bits(func, value, 1))
    }

    fn value_bool_imm(func: &Function, value: ValueId) -> Option<bool> {
        let imm = func.dfg.value_imm(value)?;
        match imm.ty() {
            Type::I1 => {
                let Immediate::I1(value) = imm else {
                    unreachable!("i1 immediate must carry an i1 payload");
                };
                Some(value)
            }
            Type::I256 if imm.as_i256() == I256::from(0) => Some(false),
            Type::I256 if imm.as_i256() == I256::from(1) => Some(true),
            _ => None,
        }
    }

    /// Make edge data and append incoming/outgoing edges of corresponding blocks.
    fn add_edge_info(
        &mut self,
        from: BlockId,
        to: BlockId,
        cond: Option<ValueId>,
        predicate: Option<PredicateRelation>,
        resolved_cond: Option<ValueId>,
    ) {
        let edge_data = EdgeData {
            from,
            to,
            cond: cond.into(),
            predicate,
            resolved_cond: resolved_cond.into(),
            reachable: false,
        };

        // Append incoming/outgoing edges of corresponding blocks.
        let edge = self.edges.push(edge_data);
        self.blocks[to].in_edges.push(edge);
        self.blocks[from].out_edges.push(edge);
    }

    /// Assign `class` to `value`.
    fn assign_class(&mut self, value: ValueId, class: Class) -> ClassAssignResult {
        let old_class = self.value_class(value);
        if old_class == class {
            return ClassAssignResult::default();
        }

        let old_leader_before = self.class_leader_if_nonempty(old_class);
        let new_leader_before = self.class_leader_if_nonempty(class);
        let value_rank = self.value_rank(value);

        // Add value to the class.
        let class_data = &mut self.classes[class];
        class_data.values.insert((value_rank, value));
        self.values[value].class = class;

        // Remove `value` from `old` class.
        let removed = self.classes[old_class].values.remove(&(value_rank, value));

        let old_leader_after = self.class_leader_if_nonempty(old_class);
        let new_leader_after = self.class_leader_if_nonempty(class);
        let leader_changed = matches!(
            (old_leader_before, old_leader_after),
            (Some(before), Some(after)) if before != after
        ) || matches!(
            (new_leader_before, new_leader_after),
            (Some(before), Some(after)) if before != after
        );

        // Only a transition to empty invalidates indexes. The initial class
        // has no members, so first assignments must not scan both tables.
        if removed && self.classes[old_class].values.is_empty() {
            self.insn_table
                .retain(|_, mapped_class| *mapped_class != old_class);
            self.value_phi_table
                .retain(|_, mapped_class| *mapped_class != old_class);
        }

        ClassAssignResult {
            retouch: if leader_changed {
                CanonicalRetouch::AllReachable
            } else {
                CanonicalRetouch::None
            },
        }
    }

    /// Make value from immediate, also make a corresponding congruence class and update
    /// `insn_table` for the immediate value if they don't exist yet.
    fn make_imm(&mut self, dfg: &mut DataFlowGraph, imm: impl Into<Immediate>) -> ValueId {
        // `make_imm_value` return always same value for the same immediate.
        let value = dfg.make_imm_value(imm);

        // Assign new class to the `imm`.
        self.assign_class_to_imm_value(value);

        value
    }

    /// Make and assign class to immediate value.
    fn assign_class_to_imm_value(&mut self, value: ValueId) {
        let class = self.values[value].class;
        let gvn_insn = GvnInsn::Value(value);

        // If the congruence class for the value already exists, then return.
        if class != INITIAL_CLASS {
            debug_assert_eq!(self.values[value].rank, IMMEDIATE_RANK);
            return;
        }

        // Set rank.
        self.values[value].rank = IMMEDIATE_RANK;

        // Add the immediate to `always_avail` value.
        self.always_avail.push(value);

        // Create a congruence class for the immediate.
        let class = self.make_class(gvn_insn, None);
        self.assign_class(value, class);
    }

    /// Make and assign class to global value.
    fn assign_class_to_global_value(&mut self, value: ValueId) {
        // If the congruence class for the value already exists, then return.
        if self.values[value].class != INITIAL_CLASS {
            return;
        }

        // Set rank.
        self.values[value].rank = IMMEDIATE_RANK;

        // Add the global to `always_avail` value.
        self.always_avail.push(value);

        // Create a congruence class for the global.
        let class = self.make_class(GvnInsn::Value(value), None);
        self.assign_class(value, class);
    }

    /// Make and assign class to zero constant value.
    fn assign_class_to_zero_value(&mut self, value: ValueId) {
        if self.values[value].class != INITIAL_CLASS {
            return;
        }

        self.values[value].rank = IMMEDIATE_RANK;
        self.always_avail.push(value);
        let class = self.make_class(GvnInsn::Value(value), None);
        self.assign_class(value, class);
    }

    /// The classes, edge facts and dead edges of the solution, of the values
    /// and blocks of `func`, whose dominator tree is `domtree`: the function
    /// solved, or the function edge removal left if `pruned`. A value's
    /// representative is a member of its class that `func` still defines and
    /// that strictly dominates it, and a block whose terminator is a `jump`
    /// has no edge facts.
    fn export(&self, func: &Function, domtree: &DomTree, pruned: bool) -> GvnFacts {
        let layout = &func.layout;
        // Edge removal deletes the phis it leaves trivial.
        let live = |value| {
            func.dfg.has_value(value)
                && func
                    .dfg
                    .value_inst(value)
                    .is_none_or(|inst| layout.is_inst_inserted(inst))
        };
        let operand = |value| match func.dfg.value(value) {
            Value::Immediate { imm, .. } => Some(GvnOperand::Imm(*imm)),
            Value::Arg { .. } | Value::Inst { .. } => Some(GvnOperand::Value(value)),
            Value::Global { .. } | Value::Zero { .. } => None,
        };
        let positions: FxHashMap<_, _> = layout
            .iter_block()
            .flat_map(|block| layout.iter_inst(block).zip(0..))
            .collect();
        let strictly_dominates = |rep: InstId, inst: InstId| {
            let (rep_block, block) = (layout.inst_block(rep), layout.inst_block(inst));
            if rep_block == block {
                positions[&rep] < positions[&inst]
            } else {
                domtree.dominates(rep_block, block)
            }
        };
        let class = layout
            .iter_block()
            .flat_map(|block| layout.iter_inst(block))
            .flat_map(|inst| {
                func.dfg
                    .inst_results(inst)
                    .iter()
                    .map(move |&value| (inst, value))
            })
            .filter_map(|(inst, value)| {
                let class = self.value_class(value);
                let rep = self
                    .classes
                    .get(class)
                    .filter(|_| class != INITIAL_CLASS)?
                    .values
                    .iter()
                    .map(|&(_, member)| member)
                    // A phi deleted by edge removal is in no block, so test `live` first.
                    .find(|&member| {
                        member != value
                            && live(member)
                            && func
                                .dfg
                                .value_inst(member)
                                .is_none_or(|rep| strictly_dominates(rep, inst))
                    })?;
                Some((value, operand(rep)?))
            })
            .collect();
        let mut facts = GvnFacts {
            class,
            ..GvnFacts::default()
        };
        for block in layout
            .iter_block()
            .filter(|&block| self.blocks[block].reachable)
        {
            let Some(branch) = layout
                .last_inst_of(block)
                .and_then(|term| func.dfg.branch_info(term))
                .filter(|branch| !matches!(branch.branch_kind(), BranchKind::Jump(_)))
            else {
                continue;
            };
            let edges: Vec<_> = self.blocks[block]
                .out_edges
                .iter()
                .map(|&edge| self.edge_data(edge))
                .filter(|data| !pruned || data.reachable)
                .collect();
            // Edge removal keeps the order of the edges it keeps.
            assert_eq!(
                edges.len(),
                branch.num_dests(),
                "{block:?}: the edges of GVN are not the terminator's"
            );
            for (data, slot) in edges.into_iter().zip(0..) {
                if !data.reachable {
                    facts.dead_edges.push((block, slot));
                }
                let predicate = data
                    .predicate
                    .map(|PredicateRelation::Eq { lhs, rhs }| (lhs, rhs));
                let resolved = data.cond.expand().zip(data.resolved_cond.expand());
                for (lhs, rhs) in predicate.into_iter().chain(resolved) {
                    if live(lhs)
                        && live(rhs)
                        && let (Some(lhs), Some(rhs)) = (operand(lhs), operand(rhs))
                    {
                        facts.preds.push((block, slot, lhs, rhs));
                    }
                }
            }
        }
        facts
    }

    /// Returns `true` if the edge is backedge.
    fn is_back_edge(&self, edge: Edge) -> bool {
        let from = self.edge_data(edge).from;
        let to = self.edge_data(edge).to;

        self.blocks[to].rank <= self.blocks[from].rank
    }

    /// Returns the leader value of the congruent class to which `value` belongs.
    fn leader(&self, value: ValueId) -> ValueId {
        let class = self.values[value].class;
        if class == INITIAL_CLASS {
            return value;
        }

        self.class_data(class)
            .values
            .iter()
            .next()
            .map_or(value, |(_, leader)| *leader)
    }

    /// Returns the leader value of the congruent class.
    /// This method is mainly for [`ValuePhiFinder`], use [`Self::leader`] whenever possible.
    fn class_leader(&self, class: Class) -> ValueId {
        self.class_data(class).values.iter().next().unwrap().1
    }

    /// Returns `EdgeData`.
    fn edge_data(&self, edge: Edge) -> &EdgeData {
        &self.edges[edge]
    }

    /// Returns `ClassData`.
    fn class_data(&self, class: Class) -> &ClassData {
        &self.classes[class]
    }

    fn class_leader_if_nonempty(&self, class: Class) -> Option<ValueId> {
        self.classes
            .get(class)
            .and_then(|data| data.values.iter().next().map(|(_, leader)| *leader))
    }

    /// Returns the class of the value.
    fn value_class(&self, value: ValueId) -> Class {
        self.values[value].class
    }

    /// Returns the rank of the value.
    fn value_rank(&self, value: ValueId) -> u32 {
        self.values[value].rank
    }

    /// Returns the rank of the block.
    fn block_rank(&self, block: BlockId) -> u32 {
        self.blocks[block].rank
    }

    /// Make a new class and update tables.
    /// To assign the class to the value, use [`Self::assign_class`].
    fn make_class(&mut self, gvn_insn: GvnInsn, value_phi: Option<ValuePhi>) -> Class {
        let class_data = ClassData {
            values: BTreeSet::new(),
            gvn_insn: gvn_insn.clone(),
            value_phi: value_phi.clone(),
        };
        let class = self.classes.push(class_data);

        // Update tables.
        self.insn_table.insert(gvn_insn, class);
        if let Some(value_phi) = value_phi {
            self.value_phi_table.insert(value_phi, class);
        }

        class
    }

    fn update_class_value_phi(&mut self, class: Class, value_phi: Option<ValuePhi>) -> bool {
        if self.classes[class].value_phi.as_ref() == value_phi.as_ref() {
            return false;
        }

        if let Some(old_value_phi) = self.classes[class].value_phi.take()
            && self.value_phi_table.get(&old_value_phi) == Some(&class)
        {
            self.value_phi_table.remove(&old_value_phi);
        }

        if let Some(new_value_phi) = &value_phi {
            // Value phis describe the current reachable edges and operand classes.
            // Equal annotations can diverge as those facts change. Keep expression
            // keys attached to their own classes so later visits can reconsider
            // equivalence, rather than permanently aliasing their insn_table entries.
            self.value_phi_table.insert(new_value_phi.clone(), class);
        }

        self.classes[class].value_phi = value_phi;
        true
    }

    fn reachable_edge_state(
        &self,
        edges: &[Edge],
        from: BlockId,
        to: BlockId,
    ) -> ReachableEdgeState {
        let mut one = None;
        for edge in edges {
            let data = self.edge_data(*edge);
            if data.from != from || data.to != to || !data.reachable {
                continue;
            }

            if one.is_some() {
                return ReachableEdgeState::Many;
            }
            one = Some(*edge);
        }

        one.map_or(ReachableEdgeState::None, ReachableEdgeState::One)
    }
}

impl Default for GvnSolver {
    fn default() -> Self {
        Self::new()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Default)]
enum CanonicalRetouch {
    #[default]
    None,
    DirectUsers,
    AllReachable,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
struct ReassignResult {
    retouch: CanonicalRetouch,
}

impl ReassignResult {
    fn changed(self) -> bool {
        self.retouch != CanonicalRetouch::None
    }

    fn for_class_move(move_retouch: CanonicalRetouch) -> Self {
        Self {
            retouch: move_retouch.max(CanonicalRetouch::DirectUsers),
        }
    }

    fn for_value_phi_change(value_phi_changed: bool) -> Self {
        Self {
            retouch: if value_phi_changed {
                CanonicalRetouch::AllReachable
            } else {
                CanonicalRetouch::None
            },
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
struct ClassAssignResult {
    retouch: CanonicalRetouch,
}

#[derive(Debug, Clone, PartialEq, Eq, Copy, Hash, PartialOrd, Ord)]
struct Class(u32);
entity_impl!(Class);

/// A congruence class.
#[derive(Debug, Clone, PartialEq)]
struct ClassData {
    /// Values the class includes.
    /// NOTE: We need sort the value by rank.
    values: BTreeSet<(u32, ValueId)>,

    /// Representative insn of the class.
    gvn_insn: GvnInsn,

    /// A value phi of the class.
    value_phi: Option<ValuePhi>,
}

/// A collection of value data used by `GvnSolver`.
#[derive(Debug, Clone, PartialEq)]
struct GvnValue {
    /// A class to which the value belongs.
    class: Class,

    /// A rank of the value.
    /// If the value is immediate, then the rank is 0, otherwise the rank is assigned to each value in RPO order.
    /// This ensures `rankA` is defined earlier than `rankB` iff `rankA` < `rankB`.
    rank: u32,
}

impl Default for GvnValue {
    fn default() -> Self {
        Self {
            class: INITIAL_CLASS,
            rank: 0,
        }
    }
}

/// A canonicalized GVN value expression.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum GvnInsn {
    /// A value which occurs when insn is simplified/folded to value.
    Value(ValueId),
    /// A memory-backed object read keyed by reaching object-memory state.
    ObjectRead(ObjectReadGvnKey),
    /// A canonicalized expression key.
    Expr {
        key: OwnedInstKey,
        result_idx: usize,
    },
    /// A canonicalized phi key and the phi's block. Phis in two blocks with the same incoming
    /// values are equal, but neither block dominates the other, so neither phi can replace the
    /// other. In one class, an expression over one of them would get a value phi in the other's
    /// block.
    Phi { key: OwnedInstKey, block: BlockId },
}

impl From<ValueId> for GvnInsn {
    fn from(value: ValueId) -> Self {
        Self::Value(value)
    }
}

impl From<OwnedInstKey> for GvnInsn {
    fn from(insn: OwnedInstKey) -> Self {
        Self::Expr {
            key: insn,
            result_idx: 0,
        }
    }
}

impl GvnInsn {
    fn expr(key: OwnedInstKey, result_idx: usize) -> Self {
        Self::Expr { key, result_idx }
    }

    fn expr_parts(&self) -> Option<(&OwnedInstKey, usize)> {
        match self {
            Self::Expr { key, result_idx } => Some((key, *result_idx)),
            Self::Value(..) | Self::ObjectRead(..) | Self::Phi { .. } => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Copy, Hash, PartialOrd, Ord)]
struct Edge(u32);
entity_impl!(Edge);

#[derive(Debug, Clone, Copy)]
struct EdgeReachabilityChange {
    dest: BlockId,
    dest_was_reachable: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum PredicateRelation {
    Eq { lhs: ValueId, rhs: ValueId },
}

#[derive(Debug, Clone)]
struct EdgeData {
    /// An originating block.
    from: BlockId,

    /// A destinating block.
    to: BlockId,

    /// Hold a condition value if branch is conditional.
    cond: PackedOption<ValueId>,

    /// Hold a predicate relation if branch is conditional.
    predicate: Option<PredicateRelation>,

    /// An immediate to which cond is resolved if the edge is selected.
    resolved_cond: PackedOption<ValueId>,

    /// `true` if the edge is reachable.
    reachable: bool,
}

#[derive(Debug, Default, Clone)]
struct GvnBlock {
    /// Incoming edges.
    in_edges: Vec<Edge>,

    /// Outgoing edges.
    out_edges: Vec<Edge>,

    /// `true` if the block is reachable.
    reachable: bool,

    /// A rank of the block.
    /// The rank definition is same as `GvnValue::rank`.
    rank: u32,
}

/// This struct finds value phi that described in
/// `Detection of Redundant Expressions: A Complete and Polynomial-Time Algorithm in SSA`.
struct ValuePhiFinder<'a, 'b> {
    solver: &'a mut GvnSolver,
    domtree: &'b DomTree,
    known_bits: &'b KnownBitsQuery,
    /// Hold visited values to prevent infinite loop in `get_phi_of`.
    visited: FxHashSet<ValueId>,
    /// Hold visited queries to prevent infinite recursion in
    /// `lookup_value_phi_arg` → `compute_value_phi` cycles.
    visited_queries: FxHashSet<GvnInsn>,
}

impl<'a, 'b> ValuePhiFinder<'a, 'b> {
    fn new(
        solver: &'a mut GvnSolver,
        domtree: &'b DomTree,
        known_bits: &'b KnownBitsQuery,
        inst_result: ValueId,
    ) -> Self {
        let mut visited = FxHashSet::default();
        visited.insert(inst_result);
        Self {
            solver,
            domtree,
            known_bits,
            visited,
            visited_queries: FxHashSet::default(),
        }
    }

    /// Main entry of this struct.
    fn compute_value_phi(&mut self, func: &mut Function, gvn_insn: &GvnInsn) -> Option<ValuePhi> {
        // Break infinite loop if the block has been already visited.
        let (insn_expr, result_idx) = if let GvnInsn::Expr { key, result_idx } = gvn_insn {
            (key, *result_idx)
        } else {
            return None;
        };

        if let Some(arg) = insn_expr.unary_arg() {
            let arg = self.get_phi_of(func, arg)?;
            let make_query =
                |value| GvnInsn::expr(insn_expr.with_unary_arg(value).unwrap(), result_idx);
            return self.compute_value_phi_for_unary(func, arg, make_query);
        }

        if let Some((lhs, rhs)) = insn_expr.binary_args() {
            let (lhs, rhs) = if lhs == rhs {
                let lhs_phi = self.get_phi_of(func, lhs)?;
                let rhs_phi = lhs_phi.clone();
                (lhs_phi, rhs_phi)
            } else {
                match (self.get_phi_of(func, lhs), self.get_phi_of(func, rhs)) {
                    (Some(lhs_phi), Some(rhs_phi)) => (lhs_phi, rhs_phi),
                    (Some(lhs_phi), None) => (lhs_phi, ValuePhi::Value(rhs)),
                    (None, Some(rhs_phi)) => (ValuePhi::Value(lhs), rhs_phi),
                    (None, None) => return None,
                }
            };

            let commutative = insn_expr.is_commutative_binary();
            let make_query =
                |lhs, rhs| GvnInsn::expr(insn_expr.with_binary_args(lhs, rhs).unwrap(), result_idx);
            return self.compute_value_phi_for_binary(func, lhs, rhs, commutative, make_query);
        }

        if let Some((arg, _)) = insn_expr.cast_arg_ty() {
            let arg = self.get_phi_of(func, arg)?;
            let make_query =
                |value| GvnInsn::expr(insn_expr.with_cast_arg(value).unwrap(), result_idx);
            return self.compute_value_phi_for_cast(func, arg, make_query);
        }

        None
    }

    fn compute_value_phi_for_unary<F>(
        &mut self,
        func: &mut Function,
        value_phi: ValuePhi,
        make_query: F,
    ) -> Option<ValuePhi>
    where
        F: Fn(ValueId) -> GvnInsn + Copy,
    {
        let value_phi_insn = if let ValuePhi::PhiInsn(insn) = value_phi {
            insn
        } else {
            return None;
        };

        let mut result =
            ValuePhiInsn::with_capacity(value_phi_insn.block, value_phi_insn.args.len());

        for (arg, block) in value_phi_insn.args.into_iter() {
            match arg {
                ValuePhi::Value(value) => {
                    let phi_arg = self.lookup_value_phi_arg(func, make_query(value))?;
                    result.args.push((phi_arg, block));
                }
                ValuePhi::PhiInsn(_) => {
                    let phi_arg = self.compute_value_phi_for_unary(func, arg, make_query)?;
                    result.args.push((phi_arg, block));
                }
            }
        }

        self.canonicalize_value_phi_insn(result)
    }

    fn compute_value_phi_for_binary<F>(
        &mut self,
        func: &mut Function,
        lhs: ValuePhi,
        rhs: ValuePhi,
        commutative: bool,
        make_query: F,
    ) -> Option<ValuePhi>
    where
        F: Fn(ValueId, ValueId) -> GvnInsn + Copy,
    {
        // Unpack the value phis and create args to lookup value phi.
        //
        // 1. In case both lhs and rhs are phi insn.
        // lhs := PhiInsn(lhs_arg1: block1, .., lhs_argN: blockN, phi_block)
        // rhs := PhiInsn(rhs_arg1: block1, .., rhs_argN: blockN, phi_block)
        // args := [((lhs_arg1, rhs_arg1): block1), .., ((lhs_argN, rhs_argN), BlockN), phi_block)]
        //
        // 2. In case lhs is a phi insn and rhs is a value.
        // lhs := PhiInsn(lhs_arg1: block1, .., lhs_argN: blockN, phi_block)
        // rhs := rhs_value
        // args := [((lhs_arg1, rhs_value): block1), .., ((lhs_argN, rhs_value), blockN), phi_block)]
        // `rhs_value` is the instance the instruction uses, so it pairs with a phi argument only
        // if that argument is not an older instance of it or of anything computed from it: see
        // `pairs_with`.
        //
        // 3. In case rhs is a phi insn and lhs is a value.
        // Same as 2.
        //
        // 4. In case both args are value, then return `None`.
        let (args, phi_block): (Vec<_>, _) = match (lhs, rhs) {
            (ValuePhi::PhiInsn(lhs_phi), ValuePhi::PhiInsn(rhs_phi)) => {
                // If two blocks are not identical or number of phi args are not the same, return.
                if lhs_phi.block != rhs_phi.block || lhs_phi.args.len() != rhs_phi.args.len() {
                    return None;
                }

                let mut args = Vec::with_capacity(lhs_phi.args.len());
                for ((lhs_arg, lhs_block), (rhs_arg, rhs_block)) in
                    lhs_phi.args.into_iter().zip(rhs_phi.args)
                {
                    // If two blocks which phi arg passed through are not identical, return.
                    if lhs_block != rhs_block {
                        return None;
                    }
                    args.push(((lhs_arg, rhs_arg), lhs_block));
                }
                (args, lhs_phi.block)
            }

            (ValuePhi::PhiInsn(lhs_phi), ValuePhi::Value(rhs_value))
                if self.pairs_with(func, rhs_value, &lhs_phi) =>
            {
                (
                    lhs_phi
                        .args
                        .into_iter()
                        .map(|(phi_arg, block)| ((phi_arg, ValuePhi::Value(rhs_value)), block))
                        .collect(),
                    lhs_phi.block,
                )
            }

            (ValuePhi::Value(lhs_value), ValuePhi::PhiInsn(rhs_phi))
                if self.pairs_with(func, lhs_value, &rhs_phi) =>
            {
                (
                    rhs_phi
                        .args
                        .into_iter()
                        .map(|(phi_arg, block)| ((ValuePhi::Value(lhs_value), phi_arg), block))
                        .collect(),
                    rhs_phi.block,
                )
            }

            _ => return None,
        };

        let mut result = ValuePhiInsn::with_capacity(phi_block, args.len());
        for ((lhs_arg, rhs_arg), block) in args {
            match (lhs_arg, rhs_arg) {
                (ValuePhi::Value(mut lhs_value), ValuePhi::Value(mut rhs_value)) => {
                    if commutative
                        && self.solver.value_rank(rhs_value) < self.solver.value_rank(lhs_value)
                    {
                        // Reorder args if the insn is commutative.
                        std::mem::swap(&mut lhs_value, &mut rhs_value);
                    }
                    let phi_arg =
                        self.lookup_value_phi_arg(func, make_query(lhs_value, rhs_value))?;
                    result.args.push((phi_arg, block));
                }
                (lhs_arg, rhs_arg) => {
                    let phi_arg = self.compute_value_phi_for_binary(
                        func,
                        lhs_arg,
                        rhs_arg,
                        commutative,
                        make_query,
                    )?;
                    result.args.push((phi_arg, block));
                }
            }
        }

        self.canonicalize_value_phi_insn(result)
    }

    fn compute_value_phi_for_cast<F>(
        &mut self,
        func: &mut Function,
        value_phi: ValuePhi,
        make_query: F,
    ) -> Option<ValuePhi>
    where
        F: Fn(ValueId) -> GvnInsn + Copy,
    {
        let value_phi_insn = if let ValuePhi::PhiInsn(insn) = value_phi {
            insn
        } else {
            return None;
        };

        let mut result =
            ValuePhiInsn::with_capacity(value_phi_insn.block, value_phi_insn.args.len());

        for (arg, block) in value_phi_insn.args.into_iter() {
            match arg {
                ValuePhi::Value(value) => {
                    let phi_arg = self.lookup_value_phi_arg(func, make_query(value))?;
                    result.args.push((phi_arg, block));
                }
                ValuePhi::PhiInsn(_) => {
                    let phi_arg = self.compute_value_phi_for_cast(func, arg, make_query)?;
                    result.args.push((phi_arg, block));
                }
            }
        }

        self.canonicalize_value_phi_insn(result)
    }

    fn canonicalize_value_phi_insn(&self, phi_insn: ValuePhiInsn) -> Option<ValuePhi> {
        let mut reachable_preds: FxHashSet<_> = self
            .solver
            .reachable_in_edges(phi_insn.block)
            .map(|edge| self.solver.edge_data(*edge).from)
            .collect();

        if phi_insn
            .args
            .iter()
            .all(|(_, block)| reachable_preds.remove(block))
            && reachable_preds.is_empty()
        {
            phi_insn.canonicalize()
        } else {
            None
        }
    }

    /// Lookup value phi argument.
    fn lookup_value_phi_arg(&mut self, func: &mut Function, query: GvnInsn) -> Option<ValuePhi> {
        // Perform shared simplification and GVN expression canonicalization on the query.
        let query = if let GvnInsn::Expr { key, result_idx } = query {
            if let Some(simplified) =
                self.solver
                    .perform_simplification(func, self.known_bits, &key, result_idx)
            {
                if let GvnInsn::Value(value) = simplified {
                    return Some(ValuePhi::Value(value));
                } else {
                    simplified
                }
            } else {
                GvnInsn::expr(key, result_idx)
            }
        } else {
            return None;
        };

        // If class already exists for the query, return the leader value of the class.
        if let Some(class) = self.solver.insn_table.get(&query) {
            let leader = self.solver.class_leader(*class);
            return Some(ValuePhi::Value(leader));
        }

        // Break cycle: if we are already computing a value phi for this
        // exact query higher up the call stack, bail out to avoid infinite
        // recursion through lookup_value_phi_arg → compute_value_phi →
        // compute_value_phi_for_binary → lookup_value_phi_arg.
        //
        // Use backtracking (remove after the call) so that the same query
        // reached through a different non-cyclic branch is not incorrectly
        // suppressed.
        if !self.visited_queries.insert(query.clone()) {
            return None;
        }

        // Try to further compute value phi for the query insn.
        let result = self.compute_value_phi(func, &query);
        self.visited_queries.remove(&query);
        result
    }

    /// Whether `value`, as an instruction pairs it with `phi`, may be paired with each argument
    /// of `phi` on that argument's edge. It may if it is defined before `phi`'s block, so it is
    /// the same instance on every edge; or if `phi`'s block is on no CFG cycle, so it runs once
    /// and each argument was computed earlier in the same pass. On a cycle, an argument may come
    /// from the previous pass around it, even with no backedge into the block, as in an
    /// irreducible cycle: paired with a `value` defined in the cycle, `lt x x` would compare two
    /// passes.
    fn pairs_with(&self, func: &Function, value: ValueId, phi: &ValuePhiInsn) -> bool {
        func.dfg.value_inst(value).is_none_or(|inst| {
            self.domtree
                .strictly_dominates(func.layout.inst_block(inst), phi.block)
        }) || !self.solver.cyclic_blocks.contains(phi.block)
    }

    /// Returns the `ValuePhi` if the value is defined by the phi insn or the class of the value
    /// is annotated with `ValuePhi`.
    /// The result reflects the reachability of the incoming edges,
    /// i.e. if a phi arg pass through an unreachable incoming edge, then the arg and blocks
    /// are omitted from the result. If no incoming edge to the phi remains reachable, returns
    /// `None`.
    ///
    /// The result is sorted in the block order.
    fn get_phi_of(&mut self, func: &Function, value: ValueId) -> Option<ValuePhi> {
        if !self.visited.insert(value) {
            return None;
        }

        let value_phi = (|| {
            let class = self.solver.value_class(value);
            let phi_block = func.layout.inst_block(func.dfg.value_inst(value)?);

            // if the gvn_insn of the value class is phi, then create `ValuePhi::PhiInsn` from its args.
            if let GvnInsn::Phi { key, .. } = &self.solver.classes[class].gvn_insn
                && let Some(phi_args) = key.phi_args()
            {
                let mut result = ValuePhiInsn::with_capacity(phi_block, phi_args.len());
                let in_edges = &self.solver.blocks[phi_block].in_edges;

                for &(value, from) in phi_args {
                    // Phi arguments are keyed by predecessor block.
                    if !matches!(
                        self.solver.reachable_edge_state(in_edges, from, phi_block),
                        ReachableEdgeState::None
                    ) {
                        result.args.push((ValuePhi::Value(value), from))
                    }
                }

                return self.canonicalize_value_phi_insn(result);
            };

            // If the value is annotated with value phi, then return it.
            let class = self.solver.value_class(value);
            match &self.solver.classes[class].value_phi {
                Some(ValuePhi::PhiInsn(phi_insn)) => {
                    self.canonicalize_value_phi_insn(phi_insn.clone())
                }
                _ => None,
            }
        })();

        self.visited.remove(&value);
        value_phi
    }
}

/// Value phi that described in
/// `Detection of Redundant Expressions: A Complete and Polynomial-Time Algorithm in SSA`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
enum ValuePhi {
    /// `ValuePhi` may become value itself if the all arguments of the `ValuePhiInsn` is the same
    /// value.
    Value(ValueId),
    /// Phi instruction which is resolved to a "normal" phi insn in the later pass of `GvnSolver`.
    PhiInsn(ValuePhiInsn),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct ValuePhiInsn {
    /// The Block where the phi insn should be inserted.
    block: BlockId,
    /// Argument of the value phi.
    args: Vec<(ValuePhi, BlockId)>,
}

impl ValuePhiInsn {
    fn with_capacity(block: BlockId, cap: usize) -> Self {
        Self {
            block,
            args: Vec::with_capacity(cap),
        }
    }

    /// Canonicalize the value phi insn and convert into value phi.
    ///
    /// Returns `None` if resolving the value phi would need two different phi insns in one
    /// block. Such a value phi tells apart the paths through a chain of joins, e.g. an if-ladder
    /// that accumulates constants, and resolving it can insert a phi for every path:
    /// exponentially many in the length of the chain.
    fn canonicalize(mut self) -> Option<ValuePhi> {
        let first_arg = &self.args.first()?.0;

        // If all arguments are the same, then return first argument.
        if self
            .args
            .iter()
            .all(|(value_phi, _)| value_phi == first_arg)
        {
            Some(first_arg.clone())
        } else {
            // Sort arguments in block order.
            self.args.sort_by_key(|(_, block)| *block);
            self.places_one_phi_per_block()
                .then_some(ValuePhi::PhiInsn(self))
        }
    }

    /// Returns `true` if no two different phi insns of this value phi share a block. Equal phi
    /// insns are resolved to a single phi.
    fn places_one_phi_per_block(&self) -> bool {
        let mut placed = FxHashMap::default();
        let mut pending = vec![self];
        while let Some(insn) = pending.pop() {
            match placed.insert(insn.block, insn) {
                Some(placed_insn) if placed_insn != insn => return false,
                Some(_) => {}
                None => pending.extend(insn.args.iter().filter_map(|(arg, _)| match arg {
                    ValuePhi::PhiInsn(insn) => Some(insn),
                    ValuePhi::Value(_) => None,
                })),
            }
        }
        true
    }
}

#[derive(Debug, Clone, Default)]
struct BlockAvailSet {
    parent: PackedOption<BlockId>,
    local: FxHashMap<Class, ValueId>,
}

/// A struct for redundant code/edge/block removal.
/// This struct also resolve value phis and insert phi insns to the appropriate block.
struct RedundantCodeRemover<'a> {
    solver: &'a GvnSolver,

    /// Record pairs of available class and representative value in bottom of blocks.
    /// This is necessary to decide whether the args of inserted phi functions are dominated by its
    /// definitions.
    avail_set: SecondaryMap<BlockId, BlockAvailSet>,

    /// Record resolved value phis.
    resolved_value_phis: FxHashMap<ValuePhi, ValueId>,

    /// Computed on demand when resolving a value phi of constants. Inserting phis doesn't
    /// change the CFG, so it stays valid while value phis are resolved.
    post_domtree: OnceCell<PostDomTree>,

    renames: FxHashMap<ValueId, ValueId>,

    /// Instructions with a replaced result, in visit order, erased once value phis are resolved
    /// if their results are still dead. Until then lookups may hand out, and value phis may
    /// name, any result the solver numbered.
    replaced: Vec<InstId>,
    changed: bool,

    /// When recording steps, the function value phis are resolved in.
    inserted: Option<InsertedPhis>,
}

/// The phis `RedundantCodeRemover` inserted into `input`, a copy of the
/// function before it inserted any.
struct InsertedPhis {
    input: Function,
    /// Each phi as `(phi, block, args)`, in the order inserted.
    phis: Vec<(ValueId, BlockId, PhiArgs)>,
}

type PhiArgs = Vec<(ValueId, BlockId)>;

/// The unfoldings of a term through instructions in `InsertedPhi` terms.
const TERM_DEPTH: usize = 4;

impl InsertedPhis {
    /// The phis, with what each stands for, and each value `renames` replaced
    /// with one of them, whose dominator tree is `domtree`.
    fn facts(
        self,
        domtree: &DomTree,
        renames: &FxHashMap<ValueId, ValueId>,
    ) -> (Vec<InsertedPhi>, Vec<(ValueId, ValueId)>) {
        let blocks: FxHashMap<_, _> = self
            .phis
            .iter()
            .map(|&(phi, block, _)| (phi, block))
            .collect();
        let mut value_phis: Vec<_> = renames
            .iter()
            .filter(|(_, phi)| blocks.contains_key(phi))
            .map(|(&value, &phi)| (value, phi))
            .collect();
        value_phis.sort_unstable();
        let mut terms = FxHashMap::default();
        for &(value, phi) in &value_phis {
            terms
                .entry(phi)
                .or_insert_with(|| self.term(domtree, value, blocks[&phi], TERM_DEPTH));
        }
        // A phi's incoming phis were inserted before it.
        for (phi, block, args) in self.phis.iter().rev() {
            let Some(Some(term)) = terms.get(phi).cloned() else {
                continue;
            };
            for &(arg, pred) in args {
                if let Some(&arg_block) = blocks.get(&arg) {
                    terms
                        .entry(arg)
                        .or_insert_with(|| self.rebase(domtree, &term, *block, pred, arg_block));
                }
            }
        }
        let phis = self
            .phis
            .iter()
            .map(|&(phi, block, _)| InsertedPhi {
                phi,
                block,
                term: terms.remove(&phi).flatten(),
            })
            .collect();
        (phis, value_phis)
    }

    /// What `value` computes at `block`: a term whose leaves are phis of
    /// `block`, immediates and values that strictly dominate `block`,
    /// unfolding at most `depth` pure instructions on a path.
    fn term(
        &self,
        domtree: &DomTree,
        value: ValueId,
        block: BlockId,
        depth: usize,
    ) -> Option<GvnTerm> {
        let func = &self.input;
        if let Some(imm) = func.dfg.value_imm(value) {
            return Some(GvnTerm::Imm(imm));
        }
        let Some(inst) = func.dfg.value_inst(value) else {
            return Some(GvnTerm::Value(value));
        };
        let def_block = func.layout.inst_block(inst);
        if (def_block == block && func.dfg.is_phi(inst))
            || (def_block != block && domtree.dominates(def_block, block))
        {
            return Some(GvnTerm::Value(value));
        }
        (depth > 0
            && !func.dfg.is_phi(inst)
            && func.dfg.has_value_semantics(inst)
            && func.dfg.inst_results(inst) == [value])
        .then_some(())?;
        let args = func.dfg.inst(inst).collect_values().into_iter();
        let args = args.map(|arg| self.term(domtree, arg, block, depth - 1));
        Some(GvnTerm::Inst {
            inst,
            args: args.collect::<Option<_>>()?,
        })
    }

    /// `term`, of a phi of `block`, on the edge from `pred`, as a term at
    /// `to`.
    fn rebase(
        &self,
        domtree: &DomTree,
        term: &GvnTerm,
        block: BlockId,
        pred: BlockId,
        to: BlockId,
    ) -> Option<GvnTerm> {
        let func = &self.input;
        match term {
            GvnTerm::Imm(imm) => Some(GvnTerm::Imm(*imm)),
            GvnTerm::Value(value) => {
                let phi = func
                    .dfg
                    .value_inst(*value)
                    .filter(|&inst| func.layout.inst_block(inst) == block)
                    .and_then(|inst| func.dfg.cast_phi(inst));
                let value = match phi {
                    Some(phi) => phi.args().iter().find(|(_, from)| *from == pred)?.0,
                    None => *value,
                };
                self.term(domtree, value, to, TERM_DEPTH)
            }
            GvnTerm::Inst { inst, args } => Some(GvnTerm::Inst {
                inst: *inst,
                args: args
                    .iter()
                    .map(|arg| self.rebase(domtree, arg, block, pred, to))
                    .collect::<Option<_>>()?,
            }),
        }
    }
}

impl<'a> RedundantCodeRemover<'a> {
    fn new(solver: &'a GvnSolver) -> Self {
        Self {
            solver,
            inserted: None,
            avail_set: SecondaryMap::default(),
            resolved_value_phis: FxHashMap::default(),
            post_domtree: OnceCell::new(),
            renames: FxHashMap::default(),
            replaced: Vec::new(),
            changed: false,
        }
    }

    fn change_to_alias(
        &mut self,
        func: &mut Function,
        domtree: &DomTree,
        value: ValueId,
        target: ValueId,
    ) {
        debug_assert!(
            func.dfg.value_inst(target).is_none_or(|def| dominates(
                func,
                domtree,
                def,
                func.dfg.value_inst(value).unwrap()
            )),
            "GVN aliases {value:?} to {target:?}, whose definition does not dominate it"
        );
        func.dfg.change_to_alias(value, target);
        self.renames.insert(value, target);
        self.changed = true;
    }

    fn resolve_alias(&self, mut value: ValueId) -> ValueId {
        for _ in 0..1 + self.renames.len() {
            match self.renames.get(&value) {
                Some(v) => value = *v,
                None => return value,
            }
        }
        panic!("alias loop detected");
    }

    fn inst_results_are_dead(&self, func: &Function, inst: InstId) -> bool {
        func.dfg
            .inst_results(inst)
            .iter()
            .all(|&result| func.dfg.users_num(result) == 0)
    }

    fn lookup_avail_from(&self, mut block: Option<BlockId>, class: Class) -> Option<ValueId> {
        while let Some(current) = block {
            let avails = &self.avail_set[current];
            if let Some(value) = avails.local.get(&class) {
                return Some(*value);
            }
            block = avails.parent.expand();
        }

        None
    }

    fn lookup_avail_in_block(
        &self,
        class: Class,
        local_avails: &FxHashMap<Class, ValueId>,
        parent: Option<BlockId>,
    ) -> Option<ValueId> {
        local_avails
            .get(&class)
            .copied()
            .or_else(|| self.lookup_avail_from(parent, class))
    }

    /// The entry function of redundant code removal.
    ///
    /// This function
    /// 1. Removes unreachable edges and blocks.
    /// 2. Recomputes control flow graph and dominator tree.
    /// 3. Removes redundant code.
    /// 4. Resolves value phis and insert phi insns to the appropriate blocks. If value phi
    ///    resolution fails, then the value and its defining insn is left as is.
    /// 5. Erases the instructions whose results were all replaced.
    fn remove_redundant_code(
        &mut self,
        func: &mut Function,
        cfg: &mut ControlFlowGraph,
        domtree: &mut DomTree,
        object_memory: Option<&ObjectMemoryAnalysis>,
        known_bits: &KnownBitsQuery,
        mut steps: Option<&mut StepLog>,
    ) -> bool {
        // The solver's facts, of the function it solved and still of the
        // function edge removal leaves.
        let recording = steps.is_some();
        let facts = |func: &Function, domtree: &DomTree, pruned| {
            recording.then(|| StepFacts {
                known_bits: known_bits.export(func),
                gvn: Some(self.solver.export(func, domtree, pruned)),
                ..StepFacts::default()
            })
        };
        // Remove unreachable edges and blocks before redundant code removal to calculate precise
        // dominator tree.
        let prune_facts = facts(func, domtree, false);
        self.changed |= self.remove_unreachable_edges(func);
        StepLog::step(&mut steps, 0, StepKind::GvnPrune, func, prune_facts);

        // Recompute cfg and domtree.
        cfg.compute(func);
        domtree.compute(cfg);
        let mut rewrite_facts = facts(func, domtree, true);
        self.inserted = recording.then(|| InsertedPhis {
            input: func.clone(),
            phis: Vec::new(),
        });

        // Compute domtree traversable.
        let mut domtree_traversable = DominatorTreeTraversable::default();
        domtree_traversable.compute(domtree);

        let entry = func.layout.entry_block().unwrap();
        let mut blocks = vec![entry];
        while let Some(block) = blocks.pop() {
            blocks.extend_from_slice(domtree_traversable.children_of(block));
            self.remove_code_in_block(func, domtree, object_memory, block);
        }

        // Resolve value phis in the function.
        let mut next_block = Some(entry);
        while let Some(block) = next_block {
            self.resolve_value_phi_in_block(func, cfg, domtree, block);
            next_block = func.layout.next_block_of(block);
        }

        for inst in std::mem::take(&mut self.replaced) {
            if self.inst_results_are_dead(func, inst) {
                if func.layout.is_inst_inserted(inst) {
                    func.layout.remove_inst(inst);
                }
                func.erase_inst(inst);
                self.changed = true;
            }
        }
        if let Some(gvn) = rewrite_facts.as_mut().and_then(|facts| facts.gvn.as_mut())
            && let Some(inserted) = self.inserted.take()
        {
            (gvn.phis, gvn.value_phis) = inserted.facts(domtree, &self.renames);
        }
        StepLog::step(&mut steps, 1, StepKind::GvnRewrite, func, rewrite_facts);
        self.changed
    }

    // A copy often has no result to value-number. Materialize a length
    // established on every path to this use so memory analysis can use it.
    fn fold_range_lengths(
        &mut self,
        func: &mut Function,
        domtree: &DomTree,
        block: BlockId,
        inst: InstId,
    ) {
        // Copies read and write the same length. Calls can have distinct
        // input and output lengths, so apply both edits to a single clone.
        let mut previous_len = None;
        let mut replacement = None;
        for access in func.dfg.effects(inst).accesses {
            let AccessLoc::LinearRange { len, .. } = access.loc else {
                continue;
            };
            if previous_len == Some(len)
                || func.dfg.value_is_imm(len)
                || !func.dfg.value_ty(len).is_integral()
            {
                continue;
            }
            previous_len = Some(len);
            let known = self.solver.infer_value_at_block(func, domtree, len, block);
            if func.dfg.value_is_imm(known) && func.dfg.value_ty(len) == func.dfg.value_ty(known) {
                let inst = replacement.get_or_insert_with(|| func.dfg.clone_inst(inst));
                inst.for_each_value_mut(&mut |operand| {
                    if *operand == len {
                        *operand = known;
                    }
                });
            }
        }
        if let Some(replacement) = replacement {
            func.dfg.replace_inst_preserving_results(inst, replacement);
            self.changed = true;
        }
    }

    /// Remove redundant code in the block.
    fn remove_code_in_block(
        &mut self,
        func: &mut Function,
        domtree: &DomTree,
        object_memory: Option<&ObjectMemoryAnalysis>,
        block: BlockId,
    ) {
        let (parent, mut local_avails) = if block == func.layout.entry_block().unwrap() {
            // Insert always available values to avail set of the entry block.
            let mut avails = FxHashMap::default();
            for &avail in &self.solver.always_avail {
                let class = self.solver.value_class(avail);
                avails.insert(class, avail);
            }
            (None, avails)
        } else {
            // Use avails of the immediate dominator.
            (Some(domtree.idom_of(block).unwrap()), FxHashMap::default())
        };

        let mut inserter = InstInserter::at_location(CursorLocation::BlockTop(block));
        loop {
            match inserter.loc() {
                CursorLocation::BlockTop(_) => {
                    inserter.proceed(func);
                }

                CursorLocation::BlockBottom(..) | CursorLocation::NoWhere => {
                    break;
                }

                CursorLocation::At(insn) => {
                    let block = inserter.block(func).unwrap();
                    let effects = func.dfg.effect_summary(insn);
                    if effects.may_write_memory() || effects.may_read_memory() {
                        self.fold_range_lengths(func, domtree, block, insn);
                    }
                    let inst_results = func.dfg.inst_results(insn).to_vec();
                    if inst_results.is_empty() {
                        inserter.proceed(func);
                        continue;
                    }

                    let mut changed = false;
                    let mut aliased_results = FxHashSet::default();
                    if !effects.has_effect()
                        || self.inst_is_eliminable_object_read(func, object_memory, insn)
                    {
                        for &inst_result in &inst_results {
                            let class = self.solver.value_class(inst_result);
                            if let Some(value) =
                                self.lookup_avail_in_block(class, &local_avails, parent)
                            {
                                self.change_to_alias(func, domtree, inst_result, value);
                                aliased_results.insert(inst_result);
                                changed = true;
                            }
                        }
                    }

                    // Only out of the layout for now: see `replaced`.
                    if changed && self.inst_results_are_dead(func, insn) {
                        inserter.proceed(func);
                        func.layout.remove_inst(insn);
                        self.replaced.push(insn);
                        continue;
                    }

                    if func.dfg.is_phi(insn) {
                        self.changed |= self.rewrite_phi(func, insn, block);
                    }
                    for &inst_result in &inst_results {
                        if aliased_results.contains(&inst_result) {
                            continue;
                        }
                        let class = self.solver.value_class(inst_result);
                        local_avails.insert(class, inst_result);
                    }

                    inserter.proceed(func);
                }
            }
        }

        // Record avail set at the bottom of the block.
        self.avail_set[block] = BlockAvailSet {
            parent: parent.into(),
            local: local_avails,
        };
    }

    /// Resolve value phis in the block.
    fn resolve_value_phi_in_block(
        &mut self,
        func: &mut Function,
        cfg: &ControlFlowGraph,
        domtree: &DomTree,
        block: BlockId,
    ) {
        let mut inserter = InstInserter::at_location(CursorLocation::BlockTop(block));
        loop {
            match inserter.loc() {
                CursorLocation::BlockTop(_) => {
                    inserter.proceed(func);
                }

                CursorLocation::BlockBottom(..) | CursorLocation::NoWhere => {
                    break;
                }

                CursorLocation::At(insn) => {
                    let block = inserter.block(func).unwrap();
                    let inst_results = func.dfg.inst_results(insn).to_vec();
                    let mut changed = false;
                    for &inst_result in &inst_results {
                        // If value phi exists for the `inst_result` and its resolution succeeds,
                        // then use resolved phi value and remove the instruction if all attached
                        // results become dead.
                        let class = self.solver.value_class(inst_result);
                        if let Some(value_phi) = &self.solver.classes[class].value_phi {
                            let ty = func.dfg.value_ty(inst_result);
                            // Avail sets hold what is available at the end of a block, where
                            // phi operands are used. A value replacing `inst_result` must also
                            // come before it; a phi is inserted at the top of its block.
                            let precedes = match value_phi {
                                ValuePhi::Value(value) => self
                                    .lookup_avail_from(Some(block), self.solver.value_class(*value))
                                    .and_then(|avail| {
                                        func.dfg.value_inst(self.resolve_alias(avail))
                                    })
                                    .is_none_or(|def| dominates(func, domtree, def, insn)),
                                ValuePhi::PhiInsn(_) => true,
                            };
                            if self.is_value_phi_resolvable(domtree, value_phi, block)
                                && precedes
                                && self
                                    .pushes_constants_only_where_used(func, cfg, value_phi, block)
                            {
                                let value = self.resolve_value_phi(
                                    func,
                                    domtree,
                                    &mut inserter,
                                    value_phi,
                                    ty,
                                    block,
                                );

                                self.change_to_alias(func, domtree, inst_result, value);
                                changed = true;
                            }
                        }
                    }

                    // A result left unreplaced may still be looked up: see `replaced`.
                    if changed {
                        self.replaced.push(insn);
                    }
                    inserter.proceed(func);
                }
            }
        }
    }

    fn inst_is_eliminable_object_read(
        &self,
        func: &Function,
        object_memory: Option<&ObjectMemoryAnalysis>,
        insn: InstId,
    ) -> bool {
        let [_] = func.dfg.inst_results(insn) else {
            return false;
        };
        // The analysis predates code removal, so its carrier may already have
        // been erased. A read with a state was numbered by what it reads, which
        // is all its elimination needs.
        object_memory
            .and_then(|memory| memory.read_state(insn))
            .is_some()
    }

    /// Returns `true` if the `value_phi` can be resolved for a use in `block`: at its end for a
    /// phi operand, or at an instruction of it at the top level. A value must be available
    /// there, and a phi, inserted at the top of its own block, must be in a block that
    /// dominates `block`.
    fn is_value_phi_resolvable(
        &self,
        domtree: &DomTree,
        value_phi: &ValuePhi,
        block: BlockId,
    ) -> bool {
        match value_phi {
            ValuePhi::Value(value) => self
                .lookup_avail_from(Some(block), self.solver.value_class(*value))
                .is_some(),
            ValuePhi::PhiInsn(phi_insn) => {
                domtree.dominates(phi_insn.block, block)
                    && (self.resolved_value_phis.contains_key(value_phi)
                        || phi_insn
                            .args
                            .iter()
                            .all(|(arg, pred)| self.is_value_phi_resolvable(domtree, arg, *pred)))
            }
        }
    }

    /// Require each new constant phi to be consumed on every path to an exit.
    ///
    /// Nested phis are consumed on their parents' incoming edges, not just by reaching the
    /// final instruction's block. Check shared phis against all their consuming edges together,
    /// and follow their results through intermediate phis even if those have no immediate args.
    /// Blocks that cannot reach a CFG exit remain extra exits; loops with exit paths may fold.
    fn pushes_constants_only_where_used(
        &self,
        func: &Function,
        cfg: &ControlFlowGraph,
        value_phi: &ValuePhi,
        block: BlockId,
    ) -> bool {
        let mut pending = vec![value_phi];
        let mut seen = FxHashSet::default();
        let mut uses = FxHashMap::<BlockId, FxHashSet<(BlockId, BlockId)>>::default();
        let mut needs_check = Vec::new();
        while let Some(value_phi) = pending.pop() {
            let ValuePhi::PhiInsn(phi_insn) = value_phi else {
                continue;
            };
            // Canonical value phis place at most one distinct phi in each block.
            if self.resolved_value_phis.contains_key(value_phi) || !seen.insert(phi_insn.block) {
                continue;
            }
            if phi_insn.args.iter().any(|(arg, _)| {
                matches!(arg, ValuePhi::Value(value) if func.dfg.value_is_imm(self.resolve_alias(*value)))
            }) {
                needs_check.push(phi_insn.block);
            }
            for (arg, pred) in &phi_insn.args {
                if let ValuePhi::PhiInsn(child) = arg
                    && !self.resolved_value_phis.contains_key(arg)
                {
                    uses.entry(child.block)
                        .or_default()
                        .insert((*pred, phi_insn.block));
                    pending.push(arg);
                }
            }
        }

        seen.clear();
        while let Some(phi_block) = needs_check.pop() {
            if !seen.insert(phi_block) {
                continue;
            }
            let post_domtree = self.post_domtree.get_or_init(|| {
                let divergent_blocks = divergent_blocks(cfg);
                let mut post_domtree = PostDomTree::new();
                post_domtree.compute_with_extra_exits(func, &divergent_blocks);
                post_domtree
            });
            if let Some(edges) = uses.get(&phi_block) {
                if !post_domtree.edges_post_dominate(edges, phi_block) {
                    return false;
                }
                // Consuming a constant in another phi only pays if that result is used too.
                needs_check.extend(edges.iter().map(|(_, parent)| *parent));
            } else if !post_domtree.post_dominates(block, phi_block) {
                return false;
            }
        }
        true
    }

    /// Insert phi insn to appropriate location and returns the value that defined by
    /// the inserted phi insn.
    fn resolve_value_phi(
        &mut self,
        func: &mut Function,
        domtree: &DomTree,
        inserter: &mut InstInserter,
        value_phi: &ValuePhi,
        ty: Type,
        block: BlockId,
    ) -> ValueId {
        debug_assert!(self.is_value_phi_resolvable(domtree, value_phi, block));

        if let Some(value) = self.resolved_value_phis.get(value_phi) {
            return *value;
        }

        match value_phi {
            ValuePhi::Value(value) => {
                // An earlier resolution may have replaced the class's leader.
                let class = self.solver.value_class(*value);
                self.resolve_alias(self.lookup_avail_from(Some(block), class).unwrap())
            }

            ValuePhi::PhiInsn(phi_insn) => {
                // Memorize current inserter loc to restore later.
                let current_inserter_loc = inserter.loc();

                // Resolve phi value's arguments and append them to the newly inserted phi.
                let mut phi_args = SmallVec::with_capacity(phi_insn.args.len());
                for (value_phi, phi_block) in &phi_insn.args {
                    let resolved =
                        self.resolve_value_phi(func, domtree, inserter, value_phi, ty, *phi_block);
                    let resolved = self.resolve_alias(resolved);
                    debug_assert!(func.dfg.value_inst(resolved).is_none_or(|def| {
                        domtree.dominates(func.layout.inst_block(def), *phi_block)
                    }));
                    phi_args.push((resolved, *phi_block));
                }
                let args = self.inserted.is_some().then(|| phi_args.to_vec());
                let phi = func.dfg.make_phi(phi_args);

                // Insert new phi insn to top of the phi_insn block.
                inserter.set_location(CursorLocation::BlockTop(phi_insn.block));
                let insn = inserter.insert_inst_data(func, phi);
                let result = inserter.make_result(func, insn, ty);
                inserter.attach_result(func, insn, result);
                self.changed = true;
                if let (Some(inserted), Some(args)) = (&mut self.inserted, args) {
                    inserted.phis.push((result, phi_insn.block, args));
                }

                // Restore the inserter loc.
                inserter.set_location(current_inserter_loc);

                // Store resolved value phis.
                self.resolved_value_phis.insert(value_phi.clone(), result);

                // Returns inserted phi insn result.
                result
            }
        }
    }

    /// Remove unreachable edges and blocks.
    fn remove_unreachable_edges(&self, func: &mut Function) -> bool {
        let mut editor = CfgEditor::new(func);
        let mut changed = false;

        let blocks: Vec<_> = editor.func().layout.iter_block().collect();
        for block in blocks {
            if !self.solver.blocks[block].reachable {
                continue;
            }

            let Some(term) = editor.func().layout.last_inst_of(block) else {
                continue;
            };
            if !editor.func().dfg.is_branch(term) {
                continue;
            }
            let out_edges = self.solver.blocks[block].out_edges.clone();
            let keep_mask: SmallVec<[bool; 4]> = out_edges
                .into_iter()
                .map(|edge| self.solver.edge_data(edge).reachable)
                .collect();
            if keep_mask.iter().all(|keep| *keep) {
                continue;
            }
            changed |= editor.retain_out_edges(block, &keep_mask);
        }

        editor.recompute_cfg();
        let reachable = editor.cfg().reachable_blocks();
        let unreachable: Vec<_> = editor
            .func()
            .layout
            .iter_block()
            .filter(|block| !reachable[*block])
            .collect();
        if !unreachable.is_empty() {
            changed |= editor.delete_blocks_unreachable(&unreachable);
        }
        changed
    }

    /// Rewrite phi insn when there is at least one unreachable incoming edge to the block.
    fn rewrite_phi(&self, func: &mut Function, insn: InstId, block: BlockId) -> bool {
        if !func.dfg.is_phi(insn) {
            return false;
        }

        let edges = &self.solver.blocks[block].in_edges;
        func.dfg.edit_phi(insn, |phi| {
            let old_len = phi.args().len();
            phi.retain(|from| {
                !matches!(
                    self.solver.reachable_edge_state(edges, from, block),
                    ReachableEdgeState::None
                )
            });
            old_len != phi.args().len()
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ReachableEdgeState {
    None,
    One(Edge),
    Many,
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::{
        BinaryInstKind, CanonicalRetouch, ClassData, GvnInsn, GvnSolver, InstClassKind,
        RedundantCodeRemover, ValuePhi, ValuePhiFinder, ValuePhiInsn, inst_to_gvn_key,
        make_gvn_binary_key,
    };
    use crate::{
        analysis::known_bits::{KnownBitsQuery, count_query_news_for_test},
        domtree::DomTree,
        object::lowering::{FuncSnap, GvnOperand, GvnTerm, StepKind},
        optim::{aggregate::ObjectMemoryAnalysis, steps::StepLog},
    };
    use sonatina_ir::{
        BlockId, ControlFlowGraph, Function, Immediate, Type, ValueId,
        inst::{CastInstKind, OwnedInstKey},
        ir_writer::FuncWriter,
    };
    use sonatina_parser::parse_module;
    use sonatina_verifier::{VerificationLevel, VerifierConfig, verify_module_or_panic};

    fn run_gvn(source: &str) -> String {
        let module = parse_module(source).expect("parse should succeed").module;
        let func_ref = module.funcs()[0];
        module.func_store.modify(func_ref, |func| {
            let mut cfg = ControlFlowGraph::default();
            cfg.compute(func);
            let mut domtree = DomTree::default();
            domtree.compute(&cfg);
            GvnSolver::new().run(func, &mut cfg, &mut domtree);
        });
        module.func_store.view(func_ref, |func| {
            FuncWriter::new(func_ref, func).dump_string()
        })
    }

    #[test]
    fn gvn_materializes_a_guarded_range_length_at_its_use() {
        let out = run_gvn(
            r#"
target = "evm-ethereum-osaka"
func public %copy(v0.i256, v1.i256) -> i256 {
block0:
    v2.i1 = eq v1 40.i256;
    br v2 block1 block3;
block1:
    v3.i1 = gt v0 8.i256;
    br v3 block2 block3;
block2:
    evm_calldata_copy v0 0.i256 v1;
    v4.i256 = evm_keccak256 v0 v1;
    return v4;
block3:
    evm_calldata_copy v0 64.i256 v1;
    return 0.i256;
}
"#,
        );
        assert!(
            out.contains("evm_calldata_copy v0 0.i256 40.i256;"),
            "{out}"
        );
        assert!(out.contains("evm_keccak256 v0 40.i256;"), "{out}");
        assert!(out.contains("evm_calldata_copy v0 64.i256 v1;"), "{out}");
    }

    #[test]
    fn gvn_materializes_both_call_lengths_without_changing_the_result() {
        let (parsed, _) = gvn_steps(
            r#"
target = "evm-ethereum-osaka"
func public %call(v0.i256, v1.i256) -> i256 {
block0:
    v2.i1 = eq 40.i256 v0;
    br v2 block1 block3;
block1:
    v3.i1 = ne v1 20.i256;
    br v3 block3 block2;
block2:
    v4.i256 = evm_call 5000.i256 1.i256 0.i256 0.i256 v0 64.i256 v1;
    return v4;
block3:
    return 0.i256;
}
"#,
        );
        let module = parsed.module;
        verify_module_or_panic(&module, &VerifierConfig::for_level(VerificationLevel::Full));
        let func_ref = module.funcs()[0];
        let out = module.func_store.view(func_ref, |func| {
            FuncWriter::new(func_ref, func).dump_string()
        });
        assert!(
            out.contains("evm_call 5000.i256 1.i256 0.i256 0.i256 40.i256 64.i256 20.i256;"),
            "{out}"
        );
        assert!(out.contains("return v4;"), "{out}");
    }

    #[test]
    fn gvn_range_lengths_preserve_loop_carried_values() {
        let out = run_gvn(
            r#"
target = "evm-ethereum-osaka"
func public %move(v0.i256) {
block0:
    v1.i1 = eq v0 40.i256;
    br v1 block1 block3;
block1:
    evm_mcopy 128.i256 0.i256 v0;
    jump block2;
block2:
    v2.i256 = phi (v0 block1) (v3 block2);
    evm_mcopy 256.i256 64.i256 v2;
    v3.i256 = sub v2 1.i256;
    v4.i1 = gt v3 0.i256;
    br v4 block2 block3;
block3:
    return;
}
"#,
        );
        assert!(out.contains("evm_mcopy 128.i256 0.i256 40.i256;"), "{out}");
        assert!(out.contains("evm_mcopy 256.i256 64.i256 v2;"), "{out}");
    }

    #[test]
    fn gvn_range_lengths_distinguish_switch_edges_through_a_join() {
        let out = run_gvn(
            r#"
target = "evm-ethereum-osaka"
func public %copy(v0.i256, v1.i1) {
block0:
    br_table v0 block6 (0.i256 block1) (40.i256 block2) (8.i256 block5) (16.i256 block5);
block1:
    evm_mcopy 128.i256 0.i256 v0;
    return;
block2:
    br v1 block3 block4;
block3:
    jump block4;
block4:
    evm_mcopy 192.i256 0.i256 v0;
    return;
block5:
    evm_mcopy 256.i256 0.i256 v0;
    return;
block6:
    return;
}
"#,
        );
        assert!(out.contains("evm_mcopy 128.i256 0.i256 0.i256;"), "{out}");
        assert!(out.contains("evm_mcopy 192.i256 0.i256 40.i256;"), "{out}");
        assert!(out.contains("evm_mcopy 256.i256 0.i256 v0;"), "{out}");
    }

    #[test]
    fn gvn_range_lengths_require_an_exact_value_on_every_path() {
        for cond in ["gt v0 40.i256", "eq v0 40.i256"] {
            let out = run_gvn(&format!(
                r#"
target = "evm-ethereum-osaka"
func public %copy(v0.i256) {{
block0:
    v1.i1 = {cond};
    br v1 block1 block2;
block1:
    evm_calldata_copy 32.i256 0.i256 v0;
    jump block2;
block2:
    evm_calldata_copy 64.i256 0.i256 v0;
    return;
}}
"#
            ));
            assert!(
                out.contains("evm_calldata_copy 64.i256 0.i256 v0;"),
                "{out}"
            );
            if cond.starts_with("gt") {
                assert!(
                    out.contains("evm_calldata_copy 32.i256 0.i256 v0;"),
                    "{out}"
                );
            }
        }
    }

    #[test]
    fn frame_reads_have_stable_values_but_can_be_materialized_twice() {
        let optimize = |a, b, op| {
            run_gvn(&format!(
                r#"
target = "evm-ethereum-osaka"
func public %f() -> i256 {{
block0:
    v0.i256 = evm_{a};
    jump block1;
block1:
    v1.i256 = evm_{b};
    v2.i256 = {op} v0 v1;
    return v2;
}}
"#
            ))
        };
        for read in [
            "address",
            "origin",
            "caller",
            "call_value",
            "calldata_size",
            "code_size",
            "gas_price",
            "block_hash 1.i256",
            "coin_base",
            "timestamp",
            "number",
            "prev_randao",
            "gas_limit",
            "chain_id",
            "base_fee",
            "blob_hash 0.i256",
            "blob_base_fee",
        ] {
            let out = optimize(read, read, "xor");
            assert!(out.contains("return 0.i256;"), "{read}: {out}");
        }
        // Both reads are cheaper than one read followed by DUP1.
        let out = optimize("calldata_size", "calldata_size", "add");
        assert_eq!(out.matches("evm_calldata_size").count(), 2, "{out}");
        for read in [
            "gas",
            "return_data_size",
            "msize",
            "balance 1.i256",
            "ext_code_hash 1.i256",
            "ext_code_size 1.i256",
            "self_balance",
        ] {
            let out = optimize(read, read, "xor");
            assert!(out.contains(" = xor "), "{read}: {out}");
        }
        for (a, b) in [
            ("block_hash 1.i256", "block_hash 2.i256"),
            ("blob_hash 0.i256", "blob_hash 1.i256"),
            ("caller", "address"),
        ] {
            let out = optimize(a, b, "xor");
            assert!(out.contains(" = xor "), "{out}");
        }
    }

    /// The prune collapses the `br_table` to a `jump` and deletes the phi of
    /// `block4`, which became trivial and which the predicate of `block4`'s
    /// branch names.
    const PRUNED_TRIVIAL_PHI: &str = r#"
target = "evm-ethereum-osaka"

func public %f(v0.i256) -> i256 {
    block0:
        v1.i256 = sub v0 v0;
        br_table v1 block3 (0.i256 block1) (1.i256 block2);

    block1:
        jump block4;

    block2:
        jump block4;

    block3:
        jump block4;

    block4:
        v2.i256 = phi (v0 block1) (7.i256 block2) (8.i256 block3);
        v3.i256 = eq v2 5.i256;
        br v3 block5 block6;

    block5:
        return 1.i256;

    block6:
        v4.i256 = add v2 1.i256;
        v5.i256 = add v0 1.i256;
        v6.i256 = mul v4 v5;
        return v6;
}
"#;

    /// The steps GVN reports on the only function of `source`, with the
    /// parsed module.
    fn gvn_steps(source: &str) -> (sonatina_parser::ParsedModule, StepLog) {
        let parsed = parse_module(source).expect("parse should succeed");
        let func_ref = parsed.module.funcs()[0];
        let mut log = parsed.module.func_store.view(func_ref, |func| {
            StepLog::new(FuncSnap::capture(func_ref, func))
        });
        parsed.module.func_store.modify(func_ref, |func| {
            let mut cfg = ControlFlowGraph::default();
            cfg.compute(func);
            let mut domtree = DomTree::default();
            domtree.compute(&cfg);
            GvnSolver::new().run_with_steps(func, &mut cfg, &mut domtree, None, Some(&mut log));
        });
        (parsed, log)
    }

    #[test]
    fn gvn_prune_facts_name_only_values_and_slots_of_each_step_input() {
        let (parsed, log) = gvn_steps(PRUNED_TRIVIAL_PHI);
        let func = parsed.module.funcs()[0];
        let phi = parsed.debug.value(func, "v2").unwrap();
        let facts = |index: usize| {
            let (kind, .., step) = &log.steps[index];
            let step = step
                .as_ref()
                .unwrap_or_else(|| panic!("{kind:?} changes nothing"));
            step.facts.gvn.clone().unwrap()
        };
        assert_eq!(
            log.steps.iter().map(|(kind, ..)| *kind).collect::<Vec<_>>(),
            [StepKind::GvnPrune, StepKind::GvnRewrite]
        );
        // The default and the case 1 slot of `block0`'s `br_table` never run.
        assert_eq!(facts(0).dead_edges, [(BlockId(0), 0), (BlockId(0), 2)]);
        let rewrite = facts(1);
        let names_phi = |operand: &GvnOperand| *operand == GvnOperand::Value(phi);
        assert!(rewrite.dead_edges.is_empty());
        assert!(
            rewrite
                .class
                .iter()
                .all(|(value, rep)| *value != phi && !names_phi(rep))
        );
        // The prune made `block0`'s `br_table` a `jump`.
        assert!(
            rewrite
                .preds
                .iter()
                .all(|&(block, slot, ref lhs, ref rhs)| {
                    block == BlockId(4) && slot < 2 && !names_phi(lhs) && !names_phi(rhs)
                })
        );
    }

    /// The prune deletes `block1` and folds `v3`, left with one incoming
    /// value, into `v1`, whose class still holds the deleted phi.
    #[test]
    fn gvn_rewrite_facts_skip_class_members_the_prune_deleted() {
        let (parsed, log) = gvn_steps(
            r#"
target = "evm-ethereum-osaka"

func public %f(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        v2.i256 = sub v0 v0;
        br v2 block1 block2;

    block1:
        jump block3;

    block2:
        jump block3;

    block3:
        v3.i256 = phi (7.i256 block1) (v1 block2);
        v4.i256 = mul v3 v1;
        return v4;
}
"#,
        );
        let func = parsed.module.funcs()[0];
        let value = |name| parsed.debug.value(func, name).unwrap();
        let (sum, phi) = (value("v1"), value("v3"));
        let [prune, rewrite] = [0, 1].map(|index| {
            let (.., step) = &log.steps[index];
            step.as_ref().unwrap().facts.gvn.clone().unwrap().class
        });
        assert!(prune.contains(&(phi, GvnOperand::Value(sum))));
        assert!(
            rewrite
                .iter()
                .all(|&(value, rep)| ![sum, phi].contains(&value) && rep != GvnOperand::Value(phi))
        );
    }

    /// `v11 = add v10 1` is `add v5 1` from `block1` and, from `block5`,
    /// `add v9 1`, which is `add v2 1` from `block3` and `add v3 1` from
    /// `block4`: the rewrite inserts a phi in `block5` and one in `block6`.
    #[test]
    fn gvn_rewrite_lists_nested_value_phis_with_their_terms() {
        let source = r#"
target = "evm-ethereum-osaka"

func public %f(v0.i256, v1.i256, v2.i256, v3.i256) -> i256 {
    block0:
        v4.i1 = lt v0 v1;
        br v4 block1 block2;

    block1:
        v5.i256 = add v1 1.i256;
        jump block6;

    block2:
        v6.i1 = lt v0 v2;
        br v6 block3 block4;

    block3:
        v7.i256 = add v2 1.i256;
        jump block5;

    block4:
        v8.i256 = add v3 1.i256;
        jump block5;

    block5:
        v9.i256 = phi (v2 block3) (v3 block4);
        jump block6;

    block6:
        v10.i256 = phi (v1 block1) (v9 block5);
        v11.i256 = add v10 1.i256;
        return v11;
}
"#;
        let (parsed, log) = gvn_steps(source);
        let func = parsed.module.funcs()[0];
        let value = |name| parsed.debug.value(func, name).unwrap();
        // GVN deletes `v11`; a second parse has it with the same ids.
        let input = parse_module(source).unwrap().module;
        let add = input.func_store.view(func, |function| {
            function.dfg.value_inst(value("v11")).unwrap()
        });
        let (kind, .., step) = log.steps.last().unwrap();
        assert_eq!(*kind, StepKind::GvnRewrite);
        let gvn = step.as_ref().unwrap().facts.gvn.clone().unwrap();
        let term = |phi| GvnTerm::Inst {
            inst: add,
            args: vec![
                GvnTerm::Value(value(phi)),
                GvnTerm::Imm(Immediate::I256(1.into())),
            ],
        };
        let [inner, outer] = &gvn.phis[..] else {
            panic!("two inserted phis: {:?}", gvn.phis);
        };
        assert_eq!((inner.block, &inner.term), (BlockId(5), &Some(term("v9"))));
        assert_eq!((outer.block, &outer.term), (BlockId(6), &Some(term("v10"))));
        assert_eq!(gvn.value_phis, [(value("v11"), outer.phi)]);
    }

    #[test]
    fn gvn_eliminates_object_reads_after_their_carrier_is_removed() {
        let module = parse_module(
            r#"
target = "evm-ethereum-london"

func public %f(v0.i256) -> i256 {
block0:
    v1.i256 = add v0 0.i256;
    v2.objref<i256> = obj.alloc i256;
    obj.store v2 v1;
    v3.i256 = obj.load v2;
    return v3;
}
"#,
        )
        .expect("module parses")
        .module;
        let func_ref = module.funcs()[0];
        module.func_store.modify(func_ref, |func| {
            let mut cfg = ControlFlowGraph::default();
            cfg.compute(func);
            let mut domtree = DomTree::default();
            domtree.compute(&cfg);
            let mut object_memory = ObjectMemoryAnalysis::default();
            object_memory.compute(func, None, None);

            GvnSolver::new().run_with_object_memory(
                func,
                &mut cfg,
                &mut domtree,
                Some(&object_memory),
            );
        });
        verify_module_or_panic(&module, &VerifierConfig::for_level(VerificationLevel::Full));
        let dumped = module.func_store.view(func_ref, |func| {
            FuncWriter::new(func_ref, func).dump_string()
        });
        assert!(!dumped.contains("obj.load"), "{dumped}");
        assert!(dumped.contains("return v0;"), "{dumped}");
    }

    fn simplify_to_value(
        func: &mut Function,
        solver: &mut GvnSolver,
        key: &OwnedInstKey,
        result_idx: usize,
        expect_msg: &str,
    ) -> ValueId {
        let known_bits = KnownBitsQuery::new(func);
        let simplified = solver
            .perform_simplification(func, &known_bits, key, result_idx)
            .expect(expect_msg);
        let GvnInsn::Value(value) = simplified else {
            panic!("{expect_msg}");
        };
        value
    }

    #[test]
    fn update_class_value_phi_keeps_value_phi_table_synchronized() {
        let mut solver = GvnSolver::new();
        let class = solver.make_class(GvnInsn::Value(ValueId::from_u32(0)), None);

        let phi1 = ValuePhi::Value(ValueId::from_u32(1));
        assert!(solver.update_class_value_phi(class, Some(phi1.clone())));
        assert_eq!(solver.value_phi_table.get(&phi1), Some(&class));

        let phi2 = ValuePhi::Value(ValueId::from_u32(2));
        assert!(solver.update_class_value_phi(class, Some(phi2.clone())));
        assert!(!solver.value_phi_table.contains_key(&phi1));
        assert_eq!(solver.value_phi_table.get(&phi2), Some(&class));

        assert!(solver.update_class_value_phi(class, None));
        assert!(!solver.value_phi_table.contains_key(&phi2));
        assert!(!solver.update_class_value_phi(class, None));
    }

    #[test]
    fn gvn_reuses_one_known_bits_query_for_analysis() {
        let parsed = parse_module(
            r#"
target = "evm-ethereum-london"

func public %f(v0.i256) -> i256 {
block0:
    v1.i256 = shr 224.i256 v0;
    v2.i256 = and v1 4294967295.i256;
    v3.i1 = eq v2 0.i256;
    br v3 block1 block2;

block1:
    return v2;

block2:
    v4.i256 = and v2 4294967295.i256;
    return v4;
}
"#,
        )
        .expect("module parses");
        let func_ref = parsed.module.funcs()[0];

        parsed.module.func_store.modify(func_ref, |func| {
            let mut cfg = ControlFlowGraph::default();
            cfg.compute(func);
            let mut domtree = DomTree::default();
            domtree.compute(&cfg);

            let (_, query_news) = count_query_news_for_test(|| {
                let mut solver = GvnSolver::new();
                solver.run(func, &mut cfg, &mut domtree);
            });
            assert_eq!(
                query_news, 1,
                "GVN should build one known-bits snapshot per run"
            );
        });
    }

    #[test]
    fn gvn_does_not_treat_i256_eq_one_as_bool_predicate_without_normalized_fact() {
        let dumped = run_gvn(
            r#"
target = "evm-ethereum-london"

func private %promo_piece(v0.i1, v1.i256) -> i256 {
    block0:
        br v0 block1 block2;

    block1:
        v2.i1 = eq v1 1.i256;
        br v2 block3 block4;

    block2:
        v3.i1 = eq v1 1.i256;
        br v3 block3 block7;

    block3:
        v4.i256 = phi (2.i256 block1) (3.i256 block4) (4.i256 block5) (5.i256 block6) (10.i256 block2) (11.i256 block7) (12.i256 block8) (13.i256 block9);
        return v4;

    block4:
        v5.i1 = eq v1 2.i256;
        br v5 block3 block5;

    block5:
        v6.i1 = eq v1 3.i256;
        br v6 block3 block6;

    block6:
        jump block3;

    block7:
        v7.i1 = eq v1 2.i256;
        br v7 block3 block8;

    block8:
        v8.i1 = eq v1 3.i256;
        br v8 block3 block9;

    block9:
        jump block3;
}
"#,
        );

        assert!(dumped.contains("eq v1 2.i256"), "{dumped}");
        assert!(dumped.contains("eq v1 3.i256"), "{dumped}");
        assert!(dumped.contains("(3.i256 block4)"), "{dumped}");
        assert!(dumped.contains("(11.i256 block7)"), "{dumped}");
    }

    /// `block3` and `block4` have the same predecessors, so `v7` and `v9` are equal, but neither
    /// block dominates the other. Each `add` resolves to a phi of `v5` and `v6` in its own block.
    #[test]
    fn value_phi_of_sibling_phi_class_stays_in_its_block() {
        let module = parse_module(
            r#"
target = "evm-ethereum-london"

func public %f(v0.i1, v1.i1, v2.i1, v3.i32, v4.i32) -> i32 {
    block0:
        br v0 block1 block2;

    block1:
        v5.i32 = add v3 1.i32;
        br v1 block3 block4;

    block2:
        v6.i32 = add v4 1.i32;
        br v2 block3 block4;

    block3:
        v7.i32 = phi (v3 block1) (v4 block2);
        v8.i32 = add v7 1.i32;
        return v8;

    block4:
        v9.i32 = phi (v3 block1) (v4 block2);
        v10.i32 = add v9 1.i32;
        return v10;
}
"#,
        )
        .expect("module parses")
        .module;
        let func_ref = module.funcs()[0];
        module.func_store.modify(func_ref, |func| {
            let mut cfg = ControlFlowGraph::default();
            cfg.compute(func);
            let mut domtree = DomTree::default();
            domtree.compute(&cfg);
            GvnSolver::new().run(func, &mut cfg, &mut domtree);
        });
        verify_module_or_panic(&module, &VerifierConfig::for_level(VerificationLevel::Full));
        let dumped = module.func_store.view(func_ref, |func| {
            FuncWriter::new(func_ref, func).dump_string()
        });
        assert_eq!(
            dumped.matches("phi (v5 block1) (v6 block2)").count(),
            2,
            "{dumped}"
        );
    }

    /// `v8` is `v1 + 1` on both edges, a value phi of `v2`'s class, which in `block3` only `v9`
    /// has, defined after `v8`. `v8` must stay: the store reads it before `v9` exists.
    #[test]
    fn value_phi_of_value_defined_later_in_block_is_not_resolved() {
        let module = parse_module(
            r#"
target = "evm-ethereum-osaka"

func public %f(v0.i1, v1.i32) -> i32 {
    block0:
        br v0 block1 block2;

    block1:
        v2.i32 = add v1 1.i32;
        v3.i32 = add v2 2.i32;
        jump block3;

    block2:
        v4.i32 = add v1 1.i32;
        v5.i32 = add v4 3.i32;
        jump block3;

    block3:
        v6.i32 = phi (v3 block1) (v5 block2);
        v7.i32 = phi (2.i32 block1) (3.i32 block2);
        v8.i32 = sub v6 v7;
        mstore 0.i256 v8 i32;
        v9.i32 = add v1 1.i32;
        return v9;
}
"#,
        )
        .expect("module parses")
        .module;
        let func_ref = module.funcs()[0];
        module.func_store.modify(func_ref, |func| {
            let mut cfg = ControlFlowGraph::default();
            cfg.compute(func);
            let mut domtree = DomTree::default();
            domtree.compute(&cfg);
            GvnSolver::new().run(func, &mut cfg, &mut domtree);
        });
        verify_module_or_panic(&module, &VerifierConfig::for_level(VerificationLevel::Full));
        let dumped = module.func_store.view(func_ref, |func| {
            FuncWriter::new(func_ref, func).dump_string()
        });
        assert!(dumped.contains("mstore 0.i256 v8 i32"), "{dumped}");
    }

    /// `block4`'s `uaddo` resolves its sum to a value phi and is erased; its overflow flag, which
    /// nothing uses, stays unresolved. `v13` in `block8` is that flag's value and must not be
    /// replaced by the erased `v9`.
    #[test]
    fn erased_multi_result_inst_is_not_available() {
        let module = parse_module(
            r#"
target = "evm-ethereum-osaka"

func public %f(v0.i1, v1.i1, v2.i1, v3.i32, v4.i32) -> i32 {
block0:
    br v0 block1 block2;

block1:
    jump block3;

block2:
    (v5.i32, v6.i1) = uaddo v3 v4;
    jump block3;

block3:
    v7.i32 = phi (0.i32 block1) (v4 block2);
    br v1 block4 block7;

block7:
    return 0.i32;

block4:
    (v8.i32, v9.i1) = uaddo v3 v7;
    br v2 block5 block6;

block5:
    jump block8;

block6:
    jump block8;

block8:
    v10.i32 = phi (v3 block5) (v7 block6);
    v11.i32 = phi (v7 block5) (v3 block6);
    (v12.i32, v13.i1) = uaddo v10 v11;
    v14.i32 = zext v13 i32;
    v15.i32 = add v8 v14;
    return v15;
}
"#,
        )
        .expect("module parses")
        .module;
        let func_ref = module.funcs()[0];
        module.func_store.modify(func_ref, |func| {
            let mut cfg = ControlFlowGraph::default();
            cfg.compute(func);
            let mut domtree = DomTree::default();
            domtree.compute(&cfg);
            GvnSolver::new().run(func, &mut cfg, &mut domtree);
        });
        verify_module_or_panic(&module, &VerifierConfig::for_level(VerificationLevel::Full));
        let dumped = module.func_store.view(func_ref, |func| {
            FuncWriter::new(func_ref, func).dump_string()
        });
        assert!(dumped.contains("uaddo v3 v7"), "{dumped}");
        assert!(dumped.contains("zext v9 i32"), "{dumped}");
    }

    const NESTED_PHI_OUTSIDE_PREDECESSOR: &str = r#"
target = "evm-ethereum-osaka"

func public %f(v0.i1, v1.i1, v2.i32, v3.i32, v4.i32) -> i32 {
block0:
    br v0 block1 block2;

block1:
    jump block3;

block2:
    jump block3;

block3:
    v5.i32 = phi (v2 block1) (0.i32 block2);
    br v1 block4 block5;

block4:
    v6.i32 = sub v2 v3;
    jump block6;

block5:
    v7.i32 = sub v2 v4;
    jump block6;

block6:
    v8.i32 = phi (v3 block4) (v4 block5);
    v9.i32 = neg v8;
    v10.i32 = add v5 v9;
    return v10;
}
"#;

    /// On the edge from `block1`, `add v5 v9` is `sub v2 v8`, a phi of `v6` and `v7` in
    /// `block6`, which does not dominate `block1`; the value phi of `v10` in `block3` must not
    /// be resolved through it.
    #[test]
    fn nested_value_phi_outside_its_predecessor_is_not_resolved() {
        let module = parse_module(NESTED_PHI_OUTSIDE_PREDECESSOR)
            .expect("module parses")
            .module;
        let func_ref = module.funcs()[0];
        module.func_store.modify(func_ref, |func| {
            let mut cfg = ControlFlowGraph::default();
            cfg.compute(func);
            let mut domtree = DomTree::default();
            domtree.compute(&cfg);
            GvnSolver::new().run(func, &mut cfg, &mut domtree);
        });
        verify_module_or_panic(&module, &VerifierConfig::for_level(VerificationLevel::Full));
    }

    /// A phi resolved in `block6` is not available at the end of `block1` or `block2`, which
    /// `block6` does not dominate, even once it exists.
    #[test]
    fn resolved_phi_is_resolvable_only_where_its_block_dominates() {
        let module = parse_module(NESTED_PHI_OUTSIDE_PREDECESSOR)
            .expect("module parses")
            .module;
        module.func_store.view(module.funcs()[0], |func| {
            let mut cfg = ControlFlowGraph::default();
            cfg.compute(func);
            let mut domtree = DomTree::default();
            domtree.compute(&cfg);
            let solver = GvnSolver::new();
            let mut remover = RedundantCodeRemover::new(&solver);
            let nested = ValuePhi::PhiInsn(ValuePhiInsn {
                block: BlockId(6),
                args: vec![
                    (ValuePhi::Value(ValueId(6)), BlockId(4)),
                    (ValuePhi::Value(ValueId(7)), BlockId(5)),
                ],
            });
            remover
                .resolved_value_phis
                .insert(nested.clone(), ValueId(11));
            let outer = ValuePhi::PhiInsn(ValuePhiInsn {
                block: BlockId(3),
                args: vec![(nested.clone(), BlockId(1)), (nested, BlockId(2))],
            });
            assert!(!remover.is_value_phi_resolvable(&domtree, &outer, BlockId(3)));
        });
    }

    /// Two phis of one block with the same incoming values are one value.
    #[test]
    fn equal_phis_in_one_block_share_a_class() {
        let dumped = run_gvn(
            r#"
target = "evm-ethereum-london"

func public %f(v0.i1, v1.i32, v2.i32) -> i32 {
    block0:
        br v0 block1 block2;

    block1:
        jump block3;

    block2:
        jump block3;

    block3:
        v3.i32 = phi (v1 block1) (v2 block2);
        v4.i32 = phi (v1 block1) (v2 block2);
        v5.i32 = add v3 v4;
        return v5;
}
"#,
        );
        assert_eq!(dumped.matches(" phi ").count(), 1, "{dumped}");
        assert!(dumped.contains("add v3 v3"), "{dumped}");
    }

    #[test]
    fn equal_value_phis_do_not_permanently_alias_expression_classes() {
        let mut solver = GvnSolver::new();
        solver.classes.push(ClassData {
            values: BTreeSet::new(),
            gvn_insn: GvnInsn::Value(ValueId(u32::MAX)),
            value_phi: None,
        });
        let value0 = ValueId::from_u32(10);
        let value1 = ValueId::from_u32(11);
        let key0 = GvnInsn::Value(value0);
        let key1 = GvnInsn::Value(value1);
        let class0 = solver.make_class(key0.clone(), None);
        let class1 = solver.make_class(key1.clone(), None);
        solver.assign_class(value0, class0);
        solver.assign_class(value1, class1);

        // Equal annotations are provisional: newly reachable incoming edges
        // or changed operand classes can make the expressions differ later.
        let phi = ValuePhi::Value(ValueId::from_u32(12));
        assert!(solver.update_class_value_phi(class1, Some(phi.clone())));
        assert!(solver.update_class_value_phi(class0, Some(phi.clone())));
        assert_eq!(solver.value_phi_table.get(&phi), Some(&class0));
        assert_eq!(solver.value_class(value0), class0);
        assert_eq!(solver.value_class(value1), class1);
        assert_eq!(solver.insn_table.get(&key0), Some(&class0));
        assert_eq!(solver.insn_table.get(&key1), Some(&class1));

        // When the annotations diverge, each expression must still resolve to
        // its own class, rather than inherit the other expression's facts.
        let different_phi = ValuePhi::Value(ValueId::from_u32(13));
        assert!(solver.update_class_value_phi(class0, Some(different_phi.clone())));
        assert_eq!(solver.classes[class0].value_phi, Some(different_phi));
        assert_eq!(solver.classes[class1].value_phi, Some(phi));
        assert_eq!(solver.insn_table.get(&key1), Some(&class1));
        assert_eq!(solver.value_class(value1), class1);
    }

    #[test]
    fn assign_class_reports_new_class_leader_changes() {
        let mut solver = GvnSolver::new();
        solver.classes.push(ClassData {
            values: BTreeSet::new(),
            gvn_insn: GvnInsn::Value(ValueId(u32::MAX)),
            value_phi: None,
        });

        let lower_rank = ValueId::from_u32(10);
        let current_leader = ValueId::from_u32(11);
        solver.values[lower_rank].rank = 1;
        solver.values[current_leader].rank = 2;

        let lower_rank_class = solver.make_class(GvnInsn::Value(lower_rank), None);
        let target_class = solver.make_class(GvnInsn::Value(current_leader), None);
        assert_eq!(
            solver.assign_class(lower_rank, lower_rank_class).retouch,
            CanonicalRetouch::None
        );
        assert_eq!(
            solver.assign_class(current_leader, target_class).retouch,
            CanonicalRetouch::None
        );

        let result = solver.assign_class(lower_rank, target_class);
        assert_eq!(result.retouch, CanonicalRetouch::AllReachable);
        assert_eq!(solver.class_leader(target_class), lower_rank);
    }

    #[test]
    fn assign_class_reports_old_class_leader_changes() {
        let mut solver = GvnSolver::new();
        solver.classes.push(ClassData {
            values: BTreeSet::new(),
            gvn_insn: GvnInsn::Value(ValueId(u32::MAX)),
            value_phi: None,
        });

        let old_leader = ValueId::from_u32(10);
        let remaining_member = ValueId::from_u32(11);
        let destination_leader = ValueId::from_u32(12);
        solver.values[destination_leader].rank = 1;
        solver.values[old_leader].rank = 2;
        solver.values[remaining_member].rank = 3;

        let src = solver.make_class(GvnInsn::Value(old_leader), None);
        let dst = solver.make_class(GvnInsn::Value(destination_leader), None);
        assert_eq!(
            solver.assign_class(old_leader, src).retouch,
            CanonicalRetouch::None
        );
        assert_eq!(
            solver.assign_class(remaining_member, src).retouch,
            CanonicalRetouch::None
        );
        assert_eq!(
            solver.assign_class(destination_leader, dst).retouch,
            CanonicalRetouch::None
        );

        let result = solver.assign_class(old_leader, dst);
        assert_eq!(result.retouch, CanonicalRetouch::AllReachable);
        assert_eq!(solver.class_leader(src), remaining_member);
        assert_eq!(solver.class_leader(dst), destination_leader);
    }

    #[test]
    fn reassign_congruence_updates_target_class_value_phi_before_class_move() {
        let source = r#"
target = "evm-ethereum-london"

func private %entry(v0.i32, v1.i32) -> i32 {
    block0:
        v2.i32 = add v0 v1;
        return v2;
}
"#;

        let module = parse_module(source).expect("parse should succeed").module;
        let func_ref = module.funcs()[0];
        module.func_store.modify(func_ref, |func| {
            let add_inst = func
                .layout
                .iter_all_insts()
                .find(|&inst| {
                    matches!(
                        inst_to_gvn_key(func, inst).kind(),
                        InstClassKind::Binary(BinaryInstKind::Add)
                    )
                })
                .expect("test function should contain an add instruction");
            let add_result = func
                .dfg
                .inst_result(add_inst)
                .expect("add instruction should produce a result");

            let mut cfg = ControlFlowGraph::default();
            cfg.compute(func);
            let mut domtree = DomTree::default();
            domtree.compute(&cfg);

            let mut solver = GvnSolver::new();
            solver.classes.push(ClassData {
                values: BTreeSet::new(),
                gvn_insn: GvnInsn::Value(ValueId(u32::MAX)),
                value_phi: None,
            });

            let stale_phi = ValuePhi::Value(func.arg_values[0]);
            let class = solver.make_class(
                GvnInsn::expr(inst_to_gvn_key(func, add_inst), 0),
                Some(stale_phi.clone()),
            );

            let known_bits = KnownBitsQuery::new(func);
            let result =
                solver.reassign_congruence(func, &domtree, &known_bits, None, add_inst, add_result);
            assert!(result.changed());
            assert_eq!(result.retouch, CanonicalRetouch::AllReachable);
            assert_eq!(solver.value_class(add_result), class);
            assert_eq!(solver.classes[class].value_phi, None);
            assert!(!solver.value_phi_table.contains_key(&stale_phi));
        });
    }

    #[test]
    fn merged_expressions_recompute_the_canonical_value_phi() {
        let source = r#"
target = "evm-ethereum-london"
func private %entry(v0.i1) -> i32 {
    block0:
        br v0 block1 block2;
    block1:
        jump block3;
    block2:
        jump block3;
    block3:
        v1.i32 = phi (1.i32 block1) (2.i32 block2);
        v2.i32 = phi (4.i32 block1) (5.i32 block2);
        v3.i32 = add v1 3.i32;
        return v3;
}
"#;
        let module = parse_module(source).unwrap().module;
        module.func_store.modify(module.funcs()[0], |func| {
            let mut cfg = ControlFlowGraph::default();
            cfg.compute(func);
            let mut domtree = DomTree::default();
            domtree.compute(&cfg);
            let mut solver = GvnSolver::new();
            solver.classes.push(ClassData {
                values: BTreeSet::new(),
                gvn_insn: GvnInsn::Value(ValueId(u32::MAX)),
                value_phi: None,
            });
            for &value in func.dfg.immediates.values() {
                solver.assign_class_to_imm_value(value);
            }
            let phis: Vec<_> = func
                .layout
                .iter_all_insts()
                .filter(|&inst| func.dfg.is_phi(inst))
                .collect();
            let phi_key = inst_to_gvn_key(func, phis[0]);
            let join = func.layout.inst_block(phis[0]);
            for &(_, pred) in phi_key.phi_args().unwrap() {
                solver.add_edge_info(pred, join, None, None, None);
            }
            for edge in solver.blocks[join].in_edges.clone() {
                solver.edges[edge].reachable = true;
            }
            let input = func.dfg.inst_result(phis[0]).unwrap();
            let input_class = solver.make_class(
                GvnInsn::Phi {
                    key: phi_key,
                    block: join,
                },
                None,
            );
            solver.assign_class(input, input_class);
            let add = func
                .layout
                .iter_all_insts()
                .find(|&inst| {
                    matches!(
                        inst_to_gvn_key(func, inst).kind(),
                        InstClassKind::Binary(BinaryInstKind::Add)
                    )
                })
                .unwrap();
            let result = func.dfg.inst_result(add).unwrap();
            let canonical = GvnInsn::expr(inst_to_gvn_key(func, add), 0);
            let known_bits = KnownBitsQuery::new(func);
            let value_phi = ValuePhiFinder::new(&mut solver, &domtree, &known_bits, result)
                .compute_value_phi(func, &canonical)
                .unwrap();
            let class = solver.make_class(canonical, Some(value_phi.clone()));
            solver.assign_class(result, class);
            // The phi and the add both produce 4 or 5. Model their merged class,
            // whose canonical expression is the add, then revisit the phi member.
            let alias = func.dfg.inst_result(phis[1]).unwrap();
            solver.assign_class(alias, class);
            solver.insn_table.insert(
                GvnInsn::Phi {
                    key: inst_to_gvn_key(func, phis[1]),
                    block: join,
                },
                class,
            );
            let changed =
                solver.reassign_congruence(func, &domtree, &known_bits, None, phis[1], alias);
            assert!(!changed.changed());
            assert_eq!(solver.classes[class].value_phi, Some(value_phi));
        });
    }

    #[test]
    fn value_phi_finder_allows_revisiting_non_cyclic_values() {
        let source = r#"
target = "evm-ethereum-london"

func private %entry(v0.i1) -> i32 {
    block0:
        br v0 block1 block2;

    block1:
        jump block3;

    block2:
        jump block3;

    block3:
        v1.i32 = phi (1.i32 block1) (2.i32 block2);
        v2.i32 = add v1 3.i32;
        return v2;
}
"#;

        let module = parse_module(source).expect("parse should succeed").module;
        let func_ref = module.funcs()[0];
        module.func_store.modify(func_ref, |func| {
            let mut solver = GvnSolver::new();
            solver.classes.push(ClassData {
                values: BTreeSet::new(),
                gvn_insn: GvnInsn::Value(ValueId(u32::MAX)),
                value_phi: None,
            });

            let phi_inst = func
                .layout
                .iter_all_insts()
                .find(|&inst| func.dfg.is_phi(inst))
                .expect("test function should contain a phi instruction");
            let phi_value = func
                .dfg
                .inst_result(phi_inst)
                .expect("test function should contain a phi result");
            let phi_block = func.layout.inst_block(phi_inst);
            let phi_key = inst_to_gvn_key(func, phi_inst);
            let phi_args = phi_key
                .phi_args()
                .expect("phi instruction should have args");

            for &(_, from) in phi_args {
                solver.add_edge_info(from, phi_block, None, None, None);
            }
            let in_edges = solver.blocks[phi_block].in_edges.clone();
            for edge in in_edges {
                solver.edges[edge].reachable = true;
            }

            let class = solver.make_class(
                GvnInsn::Phi {
                    key: phi_key,
                    block: phi_block,
                },
                None,
            );
            solver.assign_class(phi_value, class);

            let known_bits = KnownBitsQuery::new(func);
            let domtree = DomTree::new();
            let mut finder =
                ValuePhiFinder::new(&mut solver, &domtree, &known_bits, func.arg_values[0]);
            assert!(finder.get_phi_of(func, phi_value).is_some());
            assert!(finder.get_phi_of(func, phi_value).is_some());
        });
    }

    #[test]
    fn value_phi_finder_returns_none_when_phi_has_no_reachable_args() {
        let source = r#"
target = "evm-ethereum-london"

func private %entry(v0.i1) -> i32 {
    block0:
        br v0 block1 block2;

    block1:
        jump block3;

    block2:
        jump block3;

    block3:
        v1.i32 = phi (1.i32 block1) (2.i32 block2);
        return v1;
}
"#;

        let module = parse_module(source).expect("parse should succeed").module;
        let func_ref = module.funcs()[0];
        module.func_store.modify(func_ref, |func| {
            let mut solver = GvnSolver::new();
            solver.classes.push(ClassData {
                values: BTreeSet::new(),
                gvn_insn: GvnInsn::Value(ValueId(u32::MAX)),
                value_phi: None,
            });

            let phi_inst = func
                .layout
                .iter_all_insts()
                .find(|&inst| func.dfg.is_phi(inst))
                .expect("test function should contain a phi instruction");
            let phi_value = func
                .dfg
                .inst_result(phi_inst)
                .expect("test function should contain a phi result");
            let phi_block = func.layout.inst_block(phi_inst);
            let phi_key = inst_to_gvn_key(func, phi_inst);
            let phi_args = phi_key
                .phi_args()
                .expect("phi instruction should have args");

            for &(_, from) in phi_args {
                solver.add_edge_info(from, phi_block, None, None, None);
            }

            let class = solver.make_class(
                GvnInsn::Phi {
                    key: phi_key,
                    block: phi_block,
                },
                None,
            );
            solver.assign_class(phi_value, class);

            let known_bits = KnownBitsQuery::new(func);
            let domtree = DomTree::new();
            let mut finder =
                ValuePhiFinder::new(&mut solver, &domtree, &known_bits, func.arg_values[0]);
            assert_eq!(finder.get_phi_of(func, phi_value), None);
        });
    }

    #[test]
    fn value_phi_finder_rejects_stale_cached_value_phi() {
        let source = r#"
target = "evm-ethereum-london"

func private %entry(v0.i1) -> i32 {
    block0:
        br v0 block1 block2;

    block1:
        jump block3;

    block2:
        jump block3;

    block3:
        v1.i32 = phi (1.i32 block1) (2.i32 block2);
        return v1;
}
"#;

        let module = parse_module(source).expect("parse should succeed").module;
        let func_ref = module.funcs()[0];
        module.func_store.modify(func_ref, |func| {
            let mut solver = GvnSolver::new();
            solver.classes.push(ClassData {
                values: BTreeSet::new(),
                gvn_insn: GvnInsn::Value(ValueId(u32::MAX)),
                value_phi: None,
            });

            let blocks: Vec<_> = func.layout.iter_block().collect();
            let [_, block1, block2, block3] = blocks.as_slice() else {
                panic!("test function should have four blocks");
            };
            for pred in [*block1, *block2] {
                solver.add_edge_info(pred, *block3, None, None, None);
            }
            let in_edges = solver.blocks[*block3].in_edges.clone();
            for edge in in_edges {
                solver.edges[edge].reachable = true;
            }

            let phi_inst = func
                .layout
                .iter_inst(*block3)
                .find(|&inst| func.dfg.is_phi(inst))
                .expect("test function should contain a phi instruction");
            let phi_value = func
                .dfg
                .inst_result(phi_inst)
                .expect("test function should contain a phi result");
            let stale_value_phi = ValuePhi::PhiInsn(ValuePhiInsn {
                block: *block3,
                args: vec![(ValuePhi::Value(func.arg_values[0]), *block1)],
            });
            let class = solver.make_class(GvnInsn::Value(phi_value), Some(stale_value_phi));
            solver.assign_class(phi_value, class);

            let known_bits = KnownBitsQuery::new(func);
            let domtree = DomTree::new();
            let mut finder =
                ValuePhiFinder::new(&mut solver, &domtree, &known_bits, func.arg_values[0]);
            assert_eq!(finder.get_phi_of(func, phi_value), None);
        });
    }

    #[test]
    fn multi_result_values_use_distinct_congruence_classes() {
        let source = r#"
target = "evm-ethereum-london"

func private %entry(v0.i256, v1.i256) -> i256 {
    block0:
        (v2.i256, v3.i1) = uaddo v0 v1;
        br v3 block1 block2;

    block1:
        return v2;

    block2:
        return v0;
}
"#;

        let module = parse_module(source).expect("parse should succeed").module;
        let func_ref = module.funcs()[0];
        module.func_store.modify(func_ref, |func| {
            let mut cfg = ControlFlowGraph::default();
            cfg.compute(func);
            let mut domtree = DomTree::default();
            domtree.compute(&cfg);

            let uaddo_inst = func
                .layout
                .iter_all_insts()
                .find(|&inst| {
                    matches!(
                        inst_to_gvn_key(func, inst).kind(),
                        InstClassKind::Binary(BinaryInstKind::Uaddo)
                    )
                })
                .expect("test function should contain a uaddo instruction");
            let inst_results = func.dfg.inst_results(uaddo_inst).to_vec();
            let [sum, overflow] = inst_results.as_slice() else {
                panic!("uaddo should produce exactly two results");
            };

            let mut solver = GvnSolver::new();
            solver.run(func, &mut cfg, &mut domtree);

            assert_ne!(solver.value_class(*sum), solver.value_class(*overflow));
        });
    }

    #[test]
    fn run_invalidates_stale_queries_after_leader_change() {
        let source = r#"
target = "evm-ethereum-london"

func private %entry(v0.i32, v9.i1) -> i32 {
    block0:
        jump block10;

    block10:
        v1.i32 = phi (v0 block0) (v2 block2);
        v3.i32 = add v1 1.i32;
        jump block1;

    block1:
        jump block2;

    block2:
        v2.i32 = add v0 1.i32;
        v4.i32 = add v2 2.i32;
        br v9 block10 block11;

    block11:
        return v4;
}
"#;

        let module = parse_module(source).expect("parse should succeed").module;
        let func_ref = module.funcs()[0];
        module.func_store.modify(func_ref, |func| {
            let mut cfg = ControlFlowGraph::default();
            cfg.compute(func);
            let mut domtree = DomTree::default();
            domtree.compute(&cfg);

            let arg_plus_one: Vec<_> = func
                .layout
                .iter_all_insts()
                .filter(|&inst| {
                    matches!(
                        inst_to_gvn_key(func, inst).kind(),
                        InstClassKind::Binary(BinaryInstKind::Add)
                    ) && func
                        .dfg
                        .inst(inst)
                        .collect_values()
                        .last()
                        .and_then(|value| func.dfg.value_imm(*value))
                        == Some(Immediate::I32(1))
                })
                .collect();
            let [old_leader_inst, new_leader_inst] = arg_plus_one.as_slice() else {
                panic!("test function should contain exactly two add-1 instructions");
            };
            let old_leader = func
                .dfg
                .inst_result(*old_leader_inst)
                .expect("initial leader should produce a result");
            let new_leader = func
                .dfg
                .inst_result(*new_leader_inst)
                .expect("replacement leader should produce a result");
            let dependent_inst = func
                .layout
                .iter_inst(func.layout.inst_block(*new_leader_inst))
                .find(|&inst| {
                    matches!(
                        inst_to_gvn_key(func, inst).kind(),
                        InstClassKind::Binary(BinaryInstKind::Add)
                    ) && func
                        .dfg
                        .inst(inst)
                        .collect_values()
                        .last()
                        .and_then(|value| func.dfg.value_imm(*value))
                        == Some(Immediate::I32(2))
                })
                .expect("later block should contain a dependent add");
            let dependent_rhs = func.dfg.inst(dependent_inst).collect_values()[1];
            let stale_key = make_gvn_binary_key(
                func,
                BinaryInstKind::Add,
                old_leader,
                dependent_rhs,
                Type::I32,
            )
            .expect("stale add query should be constructible");

            let mut solver = GvnSolver::new();
            solver.run(func, &mut cfg, &mut domtree);

            assert_eq!(
                solver.class_leader(solver.value_class(new_leader)),
                new_leader
            );
            assert!(
                !solver.insn_table.contains_key(&GvnInsn::expr(stale_key, 0)),
                "stale query keyed by the old leader should have been invalidated"
            );
        });
    }

    #[test]
    fn constant_folding_shr_uses_logical_shift() {
        let source = r#"
target = "evm-ethereum-london"

func private %entry() -> i8 {
    block0:
        v0.i8 = shr 1.i8 -8.i8;
        return v0;
}
"#;

        let module = parse_module(source).expect("parse should succeed").module;
        let func_ref = module.funcs()[0];
        module.func_store.modify(func_ref, |func| {
            let shr_inst = func
                .layout
                .iter_all_insts()
                .find(|&inst| {
                    matches!(
                        inst_to_gvn_key(func, inst).kind(),
                        InstClassKind::Binary(BinaryInstKind::Shr)
                    )
                })
                .expect("test function should contain a shr instruction");
            let key = inst_to_gvn_key(func, shr_inst);
            let mut solver = GvnSolver::new();
            let folded = simplify_to_value(
                func,
                &mut solver,
                &key,
                0,
                "shr constant folding should succeed",
            );
            assert_eq!(func.dfg.value_imm(folded), Some(Immediate::I8(124)));
        });
    }

    #[test]
    fn constant_folding_sar_uses_arithmetic_shift() {
        let source = r#"
target = "evm-ethereum-london"

func private %entry() -> i8 {
    block0:
        v0.i8 = sar 1.i8 -8.i8;
        return v0;
}
"#;

        let module = parse_module(source).expect("parse should succeed").module;
        let func_ref = module.funcs()[0];
        module.func_store.modify(func_ref, |func| {
            let sar_inst = func
                .layout
                .iter_all_insts()
                .find(|&inst| {
                    matches!(
                        inst_to_gvn_key(func, inst).kind(),
                        InstClassKind::Binary(BinaryInstKind::Sar)
                    )
                })
                .expect("test function should contain a sar instruction");
            let key = inst_to_gvn_key(func, sar_inst);
            let mut solver = GvnSolver::new();
            let folded = simplify_to_value(
                func,
                &mut solver,
                &key,
                0,
                "sar constant folding should succeed",
            );
            assert_eq!(func.dfg.value_imm(folded), Some(Immediate::I8(-4)));
        });
    }

    #[test]
    fn constant_folding_bitcast_preserves_raw_bits() {
        let source = r#"
target = "evm-ethereum-osaka"

func private %entry() -> i256 {
    block0:
        v0.i256 = bitcast 1.i1 i256;
        return v0;
}
"#;

        let module = parse_module(source).expect("parse should succeed").module;
        let func_ref = module.funcs()[0];
        module.func_store.modify(func_ref, |func| {
            let bitcast_inst = func
                .layout
                .iter_all_insts()
                .find(|&inst| {
                    matches!(
                        inst_to_gvn_key(func, inst).kind(),
                        InstClassKind::Cast(CastInstKind::Bitcast)
                    )
                })
                .expect("test function should contain a bitcast instruction");
            let key = inst_to_gvn_key(func, bitcast_inst);
            let mut solver = GvnSolver::new();
            let folded = simplify_to_value(
                func,
                &mut solver,
                &key,
                0,
                "bitcast constant folding should succeed",
            );
            assert_eq!(func.dfg.value_imm(folded), Some(Immediate::one(Type::I256)));
        });
    }

    // Construct the candidate directly so these tests cover placement independently of GVN's
    // ability to discover nested value phis at unbalanced joins.
    fn phi_tree(func: &Function, value: ValueId) -> ValuePhi {
        if let Some(inst) = func.dfg.value_inst(value)
            && let Some(args) = inst_to_gvn_key(func, inst).phi_args()
        {
            ValuePhiInsn {
                block: func.layout.inst_block(inst),
                args: args
                    .iter()
                    .map(|&(arg, pred)| (phi_tree(func, arg), pred))
                    .collect(),
            }
            .canonicalize()
            .unwrap()
        } else {
            ValuePhi::Value(value)
        }
    }

    #[test]
    fn constant_phi_placement_collects_shared_consuming_edges() {
        let module = parse_module(
            r#"
target = "evm-ethereum-london"
func public %shared(v0.i1, v1.i1, v2.i1, v3.i256) -> i256 {
    block0:
        br v0 block1 block2;
    block1:
        br v1 block3 block4;
    block2:
        jump block8;
    block3:
        jump block5;
    block4:
        jump block5;
    block5:
        v4.i256 = phi (1.i256 block3) (2.i256 block4);
        br v2 block6 block7;
    block6:
        jump block8;
    block7:
        jump block8;
    block8:
        v5.i256 = phi (v3 block2) (v4 block6) (v4 block7);
        return v5;
}
"#,
        )
        .unwrap()
        .module;
        verify_module_or_panic(&module, &VerifierConfig::for_level(VerificationLevel::Full));
        module.func_store.view(module.funcs()[0], |func| {
            let mut cfg = ControlFlowGraph::new();
            cfg.compute(func);
            let solver = GvnSolver::new();
            let mut remover = RedundantCodeRemover::new(&solver);
            let block = BlockId(8);
            let shared = phi_tree(func, ValueId(5));
            assert!(remover.pushes_constants_only_where_used(func, &cfg, &shared, block));

            let mut partial = shared.clone();
            let ValuePhi::PhiInsn(parent) = &mut partial else {
                panic!("expected outer phi");
            };
            let inner = parent.args[1].0.clone();
            parent.args[1].0 = ValuePhi::Value(ValueId(3));
            assert!(!remover.pushes_constants_only_where_used(func, &cfg, &partial, block));

            // An existing inner phi has no new materialization cost, even on the unused edge.
            remover.resolved_value_phis.insert(inner, ValueId(4));
            assert!(remover.pushes_constants_only_where_used(func, &cfg, &partial, block));
        });
    }

    #[test]
    fn constant_phi_placement_follows_nonconstant_parent_results() {
        let module = parse_module(
            r#"
target = "evm-ethereum-london"
func public %intermediate(v0.i1, v1.i1, v2.i1, v3.i256) -> i256 {
    block0:
        br v0 block1 block2;
    block1:
        br v1 block3 block4;
    block2:
        jump block6;
    block3:
        jump block5;
    block4:
        jump block5;
    block5:
        v4.i256 = phi (1.i256 block3) (2.i256 block4);
        jump block6;
    block6:
        v5.i256 = phi (v3 block2) (v4 block5);
        br v2 block7 block8;
    block7:
        jump block9;
    block8:
        jump block9;
    block9:
        v6.i256 = phi (v5 block7) (v3 block8);
        return v6;
}
"#,
        )
        .unwrap()
        .module;
        verify_module_or_panic(&module, &VerifierConfig::for_level(VerificationLevel::Full));
        module.func_store.view(module.funcs()[0], |func| {
            let mut cfg = ControlFlowGraph::new();
            cfg.compute(func);
            let solver = GvnSolver::new();
            let remover = RedundantCodeRemover::new(&solver);
            let block = BlockId(9);
            let intermediate = phi_tree(func, ValueId(5));
            // The inner constant phi is always consumed by the intermediate phi.
            assert!(remover.pushes_constants_only_where_used(func, &cfg, &intermediate, block));
            // But the outer phi can discard that intermediate result.
            let outer = phi_tree(func, ValueId(6));
            assert!(!remover.pushes_constants_only_where_used(func, &cfg, &outer, block));
        });
    }

    #[test]
    fn value_phi_needs_at_most_one_phi_per_block() {
        let value = |value| ValuePhi::Value(ValueId::from_u32(value));
        let join = |lhs, rhs| {
            ValuePhiInsn {
                block: BlockId::from_u32(1),
                args: vec![
                    (value(lhs), BlockId::from_u32(2)),
                    (value(rhs), BlockId::from_u32(3)),
                ],
            }
            .canonicalize()
            .unwrap()
        };
        let top = |lhs, rhs| {
            ValuePhiInsn {
                block: BlockId::from_u32(4),
                args: vec![
                    (lhs, BlockId::from_u32(1)),
                    (rhs, BlockId::from_u32(5)),
                    (value(9), BlockId::from_u32(6)),
                ],
            }
            .canonicalize()
        };

        // The same phi in `block1` reached over two edges resolves to one phi.
        assert!(top(join(10, 11), join(10, 11)).is_some());
        // Two different phis in `block1` tell apart the paths through both joins.
        assert_eq!(top(join(10, 11), join(12, 13)), None);
    }

    #[test]
    fn gvn_assigns_congruence_class_to_zero_values() {
        let module = parse_module(
            r#"
target = "evm-ethereum-osaka"

func public %f(v0.*i256) -> i1 {
    block0:
        v1.i1 = eq v0 zero.*i256;
        br v1 block1 block2;
    block1:
        v2.i1 = eq v0 zero.*i256;
        return v2;
    block2:
        return 0.i1;
}
"#,
        )
        .unwrap()
        .module;
        let func_ref = module.funcs()[0];
        module.func_store.modify(func_ref, |func| {
            let mut cfg = ControlFlowGraph::new();
            let mut domtree = DomTree::new();
            let mut solver = GvnSolver::new();
            solver.run(func, &mut cfg, &mut domtree);
            let zero = *func.dfg.zeros.values().next().unwrap();
            assert!(solver.is_congruent_value(zero, zero));
            // In block1, `v1` implies `v0 == zero.*i256`, so `v2` folds to `1.i1`.
            let block1 = BlockId(1);
            let ret = func.layout.last_inst_of(block1).unwrap();
            let ret_val = func.dfg.inst(ret).collect_values()[0];
            assert_eq!(func.dfg.value_imm(ret_val), Some(Immediate::I1(true)));
        });
    }
}
