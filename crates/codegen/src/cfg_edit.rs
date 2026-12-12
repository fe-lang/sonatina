use std::collections::BTreeSet;

use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;
use sonatina_ir::{
    BlockId, ControlFlowGraph, Function, Inst, InstId, Type, Value, ValueId,
    func_cursor::{CursorLocation, FuncCursor, InstInserter},
    inst::control_flow::Jump,
};
use vec_collections::VecSet;

/// Structured CFG editing helpers that keep CFG preds and phi incoming sets consistent.
///
/// Passes that mutate terminators directly without repairing successor phis should run a
/// cleanup pass (e.g. `CfgCleanup`) before relying on CFG/phi invariants.
///
/// Edits update the CFG for only the blocks they change. Its predecessor and successor sets stay
/// current, but its edge ids and the order of predecessor edges and exits drift from a fresh
/// computation until [`Self::recompute_cfg`] or [`Self::into_cfg`]. Edits through
/// [`Self::func_mut`] are invisible to the editor: one that changes a terminator must be followed
/// by [`Self::recompute_cfg`] before [`Self::cfg`] is read.
pub struct CfgEditor<'f> {
    func: &'f mut Function,
    cfg: ControlFlowGraph,
    cfg_is_fresh: bool,
}

impl<'f> CfgEditor<'f> {
    pub fn new(func: &'f mut Function) -> Self {
        let mut cfg = ControlFlowGraph::default();
        cfg.compute(func);
        Self {
            func,
            cfg,
            cfg_is_fresh: true,
        }
    }

    pub fn func(&self) -> &Function {
        self.func
    }

    /// The function, for edits the editor doesn't track; [`Self::into_cfg`] rebuilds the CFG
    /// after any.
    pub fn func_mut(&mut self) -> &mut Function {
        self.cfg_is_fresh = false;
        self.func
    }

    pub fn cfg(&self) -> &ControlFlowGraph {
        &self.cfg
    }

    pub fn recompute_cfg(&mut self) {
        self.cfg.compute(self.func);
        self.cfg_is_fresh = true;
    }

    /// The CFG as [`ControlFlowGraph::compute`] builds it for the edited function.
    pub fn into_cfg(mut self) -> ControlFlowGraph {
        if !self.cfg_is_fresh {
            self.cfg.compute(self.func);
        }
        self.cfg
    }

    /// Updates the CFG after an edit that changed the terminators of `blocks` or removed them.
    fn recompute_blocks(&mut self, blocks: &[BlockId]) {
        for &block in blocks {
            self.cfg.recompute_block(self.func, block);
        }
        self.cfg_is_fresh = false;
        #[cfg(test)]
        tests::assert_cfg_matches_function(self.func, &self.cfg);
    }

    fn value_is_defined_in_block(&self, block: BlockId, value: ValueId) -> bool {
        self.func.dfg.value_inst(value).is_some_and(|def_inst| {
            self.func.layout.is_inst_inserted(def_inst)
                && self.func.layout.inst_block(def_inst) == block
        })
    }

    fn branch_terminator(&self, block: BlockId) -> InstId {
        let Some(term) = self.func.layout.last_inst_of(block) else {
            panic!("block {block:?} has no terminator");
        };
        assert!(
            self.func.dfg.is_terminator(term),
            "block {block:?} does not end with a terminator"
        );
        assert!(
            self.func.dfg.branch_info(term).is_some(),
            "terminator {term:?} has no branch info"
        );
        term
    }

    pub fn truncate_block_from_inst(&mut self, first_inst: InstId) -> BlockId {
        assert!(self.func.layout.is_inst_inserted(first_inst));
        let block = self.func.layout.inst_block(first_inst);

        let mut insts = Vec::new();
        let mut current = Some(first_inst);
        while let Some(inst_id) = current {
            insts.push(inst_id);
            current = self.func.layout.next_inst_of(inst_id);
        }

        for &inst_id in &insts {
            self.func.layout.remove_inst(inst_id);
        }
        self.func.erase_insts(&insts);

        block
    }

    pub fn append_inst_with_results(
        &mut self,
        block: BlockId,
        inst: Box<dyn Inst>,
        result_tys: &[Type],
    ) -> (InstId, SmallVec<[ValueId; 2]>) {
        assert!(self.func.layout.is_block_inserted(block));
        let inst_id = self.func.dfg.make_inst_dyn(inst);
        self.func.layout.append_inst(inst_id, block);

        let results = result_tys
            .iter()
            .enumerate()
            .map(|(result_idx, ty)| {
                let value = self.func.dfg.make_value(Value::Inst {
                    inst: inst_id,
                    result_idx: result_idx.try_into().expect("too many instruction results"),
                    ty: *ty,
                });
                self.func.dfg.append_result(inst_id, value);
                value
            })
            .collect();

        (inst_id, results)
    }

    pub fn append_inst_with_result(
        &mut self,
        block: BlockId,
        inst: Box<dyn Inst>,
        result_ty: Option<Type>,
    ) -> (InstId, Option<ValueId>) {
        let (inst_id, results) = match result_ty {
            Some(result_ty) => self.append_inst_with_results(block, inst, &[result_ty]),
            None => self.append_inst_with_results(block, inst, &[]),
        };
        debug_assert!(results.len() <= 1);
        (inst_id, results.first().copied())
    }

    pub fn trim_after_terminator(&mut self) -> bool {
        let mut changed = false;

        let blocks: Vec<_> = self.func.layout.iter_block().collect();
        for block in blocks {
            let mut to_remove = Vec::new();
            let mut found_term = false;
            let mut next_inst = self.func.layout.first_inst_of(block);
            while let Some(inst) = next_inst {
                next_inst = self.func.layout.next_inst_of(inst);
                if found_term {
                    to_remove.push(inst);
                    changed = true;
                    continue;
                }

                found_term = self.func.dfg.is_terminator(inst);
            }

            for &inst in &to_remove {
                self.func.layout.remove_inst(inst);
            }
            self.func.erase_insts(&to_remove);
        }

        changed
    }

    pub fn remove_succ(&mut self, from: BlockId, to: BlockId) -> bool {
        let changed = remove_succ_and_repair_phis(self.func, from, to);
        if changed {
            self.recompute_blocks(&[from]);
        }
        changed
    }

    pub fn retain_out_edges(&mut self, from: BlockId, keep_mask: &[bool]) -> bool {
        assert!(self.func.layout.is_block_inserted(from));

        let term = self.branch_terminator(from);
        let branch_info = self.func.dfg.branch_info(term).unwrap();
        let old_dests = branch_info.dests();
        assert_eq!(
            keep_mask.len(),
            old_dests.len(),
            "keep mask length {} does not match outgoing edge count {} for {from:?}",
            keep_mask.len(),
            old_dests.len()
        );
        if keep_mask.iter().all(|keep| *keep) {
            return false;
        }

        self.func.dfg.retain_branch_edges(term, keep_mask);

        let mut removed_dests = FxHashSet::default();
        for (edge_idx, &dest) in old_dests.iter().enumerate() {
            if keep_mask[edge_idx]
                || old_dests.iter().enumerate().any(|(other_idx, other_dest)| {
                    other_idx != edge_idx && keep_mask[other_idx] && *other_dest == dest
                })
            {
                continue;
            }
            removed_dests.insert(dest);
        }

        for dest in removed_dests {
            assert!(
                self.func.layout.is_block_inserted(dest),
                "branch target {dest:?} is not inserted"
            );
            remove_phi_incoming_from(self.func, dest, from);
            simplify_trivial_phis_in_block(self.func, dest);
        }

        self.recompute_blocks(&[from]);
        true
    }

    pub fn retarget_out_edge(
        &mut self,
        from: BlockId,
        edge_idx: usize,
        new_to: BlockId,
        phi_inputs: &[(InstId, ValueId)],
    ) -> bool {
        assert!(self.func.layout.is_block_inserted(from));
        assert!(self.func.layout.is_block_inserted(new_to));

        let term = self.branch_terminator(from);
        let branch_info = self.func.dfg.branch_info(term).unwrap();
        let old_dests = branch_info.dests();
        let old_to = *old_dests
            .get(edge_idx)
            .unwrap_or_else(|| panic!("outgoing edge index out of bounds: {edge_idx}"));
        if old_to == new_to {
            return false;
        }

        assert!(
            self.func.layout.is_block_inserted(old_to),
            "branch target {old_to:?} is not inserted"
        );

        let old_has_other_edge = old_dests
            .iter()
            .enumerate()
            .any(|(other_idx, dest)| other_idx != edge_idx && *dest == old_to);
        let from_already_preds_new_to = old_dests
            .iter()
            .enumerate()
            .any(|(other_idx, dest)| other_idx != edge_idx && *dest == new_to);

        self.func
            .dfg
            .rewrite_branch_edge_dest(term, edge_idx, new_to);

        if !old_has_other_edge {
            remove_phi_incoming_from(self.func, old_to, from);
            simplify_trivial_phis_in_block(self.func, old_to);
        }

        if from_already_preds_new_to {
            assert!(
                phi_inputs.is_empty(),
                "phi mapping must be empty when {from:?} already precedes {new_to:?}"
            );
        } else {
            append_phi_inputs_for_new_pred(self.func, new_to, from, phi_inputs);
        }

        self.recompute_blocks(&[from]);
        true
    }

    pub fn prune_phi_to_current_preds(&mut self, block: BlockId) -> bool {
        let preds = self.cfg.preds_as_slice(block);
        prune_phi_to_preds(self.func, block, preds)
    }

    pub fn split_block_at(&mut self, at: InstId) -> (BlockId, BlockId) {
        assert!(self.func.layout.is_inst_inserted(at));
        assert!(!self.func.dfg.is_phi(at), "cannot split at a phi");

        let from = self.func.layout.inst_block(at);
        let Some(term) = self.func.layout.last_inst_of(from) else {
            panic!("block {from:?} has no terminator");
        };
        assert!(
            self.func.dfg.is_terminator(term),
            "block {from:?} does not end with a terminator"
        );

        let succs: VecSet<[BlockId; 4]> = self
            .func
            .dfg
            .branch_info(term)
            .map_or_else(VecSet::empty, |bi| bi.dests().into_iter().collect());

        let new_block = self.func.dfg.make_block();
        InstInserter::at_location(CursorLocation::BlockTop(from))
            .insert_block(self.func, new_block);

        let mut insts = Vec::new();
        let mut next_inst = Some(at);
        while let Some(inst) = next_inst {
            insts.push(inst);
            next_inst = self.func.layout.next_inst_of(inst);
        }
        for inst in insts {
            self.func.layout.remove_inst(inst);
            self.func.layout.append_inst(inst, new_block);
        }

        assert!(
            !self
                .func
                .layout
                .last_inst_of(from)
                .is_some_and(|inst| self.func.dfg.is_terminator(inst)),
            "split moved range did not include the terminator of {from:?}"
        );

        InstInserter::at_location(CursorLocation::BlockBottom(from))
            .insert_inst_data(self.func, self.func.dfg.make_jump(new_block));

        for succ in succs {
            assert!(
                self.func.layout.is_block_inserted(succ),
                "branch target {succ:?} is not inserted"
            );
            replace_phi_incoming_block(self.func, succ, from, new_block);
            simplify_trivial_phis_in_block(self.func, succ);
        }

        self.recompute_blocks(&[from, new_block]);
        (from, new_block)
    }

    pub(crate) fn insert_edge_block(&mut self, to: BlockId) -> BlockId {
        let mid = self.func.dfg.make_block();
        if self.func.layout.entry_block() == Some(to) {
            // Splitting an edge whose destination is the entry block (e.g. a multiway self-loop
            // on the entry): inserting `mid` immediately before `to` would make `mid` the new
            // entry, because `Layout::insert_block_before` reassigns `entry_block` when `before`
            // has no predecessor in the layout. Keep `to` as the entry by placing `mid` after it;
            // layout order past the entry is only a fallthrough hint and is recomputed by later
            // analyses.
            self.func.layout.insert_block_after(mid, to);
        } else {
            self.func.layout.insert_block_before(mid, to);
        }
        let mut cursor = InstInserter::at_location(CursorLocation::BlockTop(mid));
        cursor.append_inst_data(self.func, Jump::new(self.func.dfg.inst_set().jump(), to));

        mid
    }

    /// Split one outgoing branch edge slot through its own new jump block.
    ///
    /// Phi nodes are keyed by predecessor block rather than edge slot. If another parallel edge
    /// from `from` to the same target remains, its incoming value is copied for the new block;
    /// otherwise the predecessor label is moved from `from` to the new block.
    pub fn split_out_edge(&mut self, from: BlockId, edge_idx: usize) -> BlockId {
        assert!(self.func.layout.is_block_inserted(from));

        let term = self.branch_terminator(from);
        let branch_info = self.func.dfg.branch_info(term).unwrap();
        let dests = branch_info.dests();
        let to = *dests
            .get(edge_idx)
            .unwrap_or_else(|| panic!("outgoing edge index out of bounds: {edge_idx}"));
        assert!(self.func.layout.is_block_inserted(to));

        let has_parallel_edge = dests
            .iter()
            .enumerate()
            .any(|(other_idx, &dest)| other_idx != edge_idx && dest == to);
        let mid = self.insert_edge_block(to);
        self.func.dfg.rewrite_branch_edge_dest(term, edge_idx, mid);

        if has_parallel_edge {
            copy_phi_incoming_block(self.func, to, from, mid);
        } else {
            replace_phi_incoming_block(self.func, to, from, mid);
        }

        self.recompute_blocks(&[from, mid]);
        mid
    }

    /// Create or reuse a loop preheader for `lp_header` using predecessors outside the loop.
    ///
    /// Returns:
    /// - `Some(preheader)` when an existing preheader can be reused or a new one is created.
    /// - `None` in the entry-header edge case where preheader creation is not valid.
    pub fn create_or_reuse_loop_preheader(
        &mut self,
        lp_header: BlockId,
        outside_preds: &[BlockId],
    ) -> Option<BlockId> {
        assert!(self.func.layout.is_block_inserted(lp_header));

        let is_entry_header = self.func.layout.entry_block() == Some(lp_header);
        let header_starts_with_phi = self
            .func
            .layout
            .first_inst_of(lp_header)
            .is_some_and(|inst| self.func.dfg.is_phi(inst));
        // Entry headers with no leading phi are allowed even when `outside_preds` is empty.
        // Inserting a block before the entry updates function entry to that block, so the
        // preheader is reachable and suitable for hoisting.
        if outside_preds.is_empty() && (!is_entry_header || header_starts_with_phi) {
            return None;
        }

        if outside_preds.len() == 1 && self.cfg.succs_of(outside_preds[0]).count() == 1 {
            return Some(outside_preds[0]);
        }

        let new_preheader = self.func.dfg.make_block();
        let mut inserter = InstInserter::at_location(CursorLocation::BlockTop(lp_header));
        inserter.insert_block_before(self.func, new_preheader);

        inserter.set_location(CursorLocation::BlockTop(new_preheader));
        inserter.append_inst_data(
            self.func,
            Jump::new(self.func.dfg.inst_set().jump(), lp_header),
        );

        for &pred in outside_preds {
            assert!(
                self.func.layout.is_block_inserted(pred),
                "preheader predecessor {pred:?} is not inserted"
            );

            let term = self.branch_terminator(pred);
            let branch_info = self.func.dfg.branch_info(term).unwrap();
            assert!(
                branch_info
                    .dests()
                    .into_iter()
                    .any(|dest| dest == lp_header),
                "edge {pred:?} -> {lp_header:?} does not exist"
            );

            self.func
                .dfg
                .rewrite_branch_edges_to_block(term, lp_header, new_preheader);
        }

        self.rewrite_loop_header_phis_for_preheader(lp_header, outside_preds, new_preheader);
        let edited: Vec<_> = outside_preds
            .iter()
            .copied()
            .chain([new_preheader])
            .collect();
        self.recompute_blocks(&edited);
        Some(new_preheader)
    }

    pub fn fold_trampoline_block(&mut self, block: BlockId) -> bool {
        if !self.func.layout.is_block_inserted(block)
            || self.func.layout.entry_block() == Some(block)
        {
            return false;
        }

        let Some(term) = self.func.layout.last_inst_of(block) else {
            return false;
        };
        let Some(jump) = self.func.dfg.cast_jump(term) else {
            return false;
        };
        let succ = *jump.dest();

        if self.func.layout.first_inst_of(block) != Some(term) {
            return false;
        }

        let preds: Vec<_> = self.cfg.preds_of(block).copied().collect();
        let [pred] = preds.as_slice() else {
            return false;
        };
        let pred = *pred;
        if pred == succ {
            return false;
        }

        if iter_phis_in_block(self.func, succ).any(|phi_inst| {
            self.func
                .dfg
                .cast_phi(phi_inst)
                .unwrap()
                .args()
                .iter()
                .any(|(_, b)| *b == pred)
        }) {
            return false;
        }

        let Some(pred_term) = self.func.layout.last_inst_of(pred) else {
            panic!("block {pred:?} has no terminator");
        };
        assert!(
            self.func.dfg.is_terminator(pred_term),
            "block {pred:?} does not end with a terminator"
        );
        let Some(pred_branch) = self.func.dfg.branch_info(pred_term) else {
            return false;
        };
        if !pred_branch.dests().into_iter().any(|dest| dest == block) {
            return false;
        }

        self.func
            .dfg
            .rewrite_branch_edges_to_block(pred_term, block, succ);
        replace_phi_incoming_block(self.func, succ, block, pred);
        simplify_trivial_phis_in_block(self.func, succ);
        InstInserter::at_location(CursorLocation::BlockTop(block)).remove_block(self.func);
        self.recompute_blocks(&[pred, block]);
        true
    }

    pub fn forward_bridge_block(&mut self, block: BlockId) -> bool {
        if !self.func.layout.is_block_inserted(block)
            || self.func.layout.entry_block() == Some(block)
        {
            return false;
        }

        let Some(term) = self.func.layout.last_inst_of(block) else {
            return false;
        };
        let Some(jump) = self.func.dfg.cast_jump(term) else {
            return false;
        };
        let succ = *jump.dest();
        if succ == block || !self.func.layout.is_block_inserted(succ) {
            return false;
        }

        let block_phis: Vec<_> = iter_phis_in_block(self.func, block).collect();
        let first_non_phi = match block_phis.last().copied() {
            Some(last_phi) => self.func.layout.next_inst_of(last_phi),
            None => self.func.layout.first_inst_of(block),
        };
        if first_non_phi != Some(term) {
            return false;
        }

        let preds: Vec<_> = self.cfg.preds_of(block).copied().collect();
        if preds.is_empty() || preds.iter().any(|&pred| pred == block || pred == succ) {
            return false;
        }

        let pred_positions: FxHashMap<_, _> = preds
            .iter()
            .copied()
            .enumerate()
            .map(|(idx, pred)| (pred, idx))
            .collect();
        let succ_preds: FxHashSet<_> = self.cfg.preds_of(succ).copied().collect();
        if preds.iter().any(|pred| succ_preds.contains(pred)) {
            return false;
        }

        let succ_phis: Vec<_> = iter_phis_in_block(self.func, succ).collect();
        let succ_phi_set: FxHashSet<_> = succ_phis.iter().copied().collect();
        let mut block_phi_inputs = FxHashMap::default();
        for phi_inst in &block_phis {
            let phi_res = self
                .func
                .dfg
                .inst_result(*phi_inst)
                .expect("phi has no result");
            let phi = self.func.dfg.cast_phi(*phi_inst).unwrap();

            let mut per_pred = vec![None; preds.len()];
            for &(value, pred) in phi.args() {
                if self.value_is_defined_in_block(block, value) {
                    return false;
                }
                let Some(&pred_idx) = pred_positions.get(&pred) else {
                    return false;
                };
                if per_pred[pred_idx].replace(value).is_some() {
                    return false;
                }
            }
            if per_pred.iter().any(Option::is_none) {
                return false;
            }

            // Only a successor phi's input on the edge from `block` is rewritten. A use anywhere
            // else would lose the predecessor the value came from once the edges bypass `block`.
            for user in self.func.dfg.users(phi_res).copied() {
                if self.func.layout.is_inst_inserted(user)
                    && (!succ_phi_set.contains(&user)
                        || self
                            .func
                            .dfg
                            .cast_phi(user)
                            .unwrap()
                            .args()
                            .iter()
                            .any(|&(value, pred)| value == phi_res && pred != block))
                {
                    return false;
                }
            }

            block_phi_inputs.insert(
                phi_res,
                per_pred
                    .into_iter()
                    .map(|value| value.expect("bridge phi predecessor input missing"))
                    .collect::<Vec<_>>(),
            );
        }

        let mut succ_inputs_from_block = Vec::with_capacity(succ_phis.len());
        for phi_inst in succ_phis {
            let phi = self.func.dfg.cast_phi(phi_inst).unwrap();
            let Some(incoming_from_block) = phi
                .args()
                .iter()
                .find_map(|&(value, pred)| (pred == block).then_some(value))
            else {
                return false;
            };
            succ_inputs_from_block.push((phi_inst, incoming_from_block));
        }

        let mut per_pred_phi_inputs = Vec::with_capacity(preds.len());
        for (pred_idx, &pred) in preds.iter().enumerate() {
            let mut phi_inputs = Vec::with_capacity(succ_inputs_from_block.len());
            for &(succ_phi, incoming_from_block) in &succ_inputs_from_block {
                let mapped = if let Some(per_pred) = block_phi_inputs.get(&incoming_from_block) {
                    per_pred[pred_idx]
                } else {
                    if self.value_is_defined_in_block(block, incoming_from_block) {
                        return false;
                    }
                    incoming_from_block
                };
                phi_inputs.push((succ_phi, mapped));
            }
            per_pred_phi_inputs.push((pred, phi_inputs));
        }

        let is_multi_pred = per_pred_phi_inputs.len() >= 2;
        for (pred, phi_inputs) in per_pred_phi_inputs {
            self.replace_succ(pred, block, succ, &phi_inputs);
        }

        if is_multi_pred {
            self.func.merge_loop_unroll_hint(block, succ);
        }
        let deleted = self.delete_block_unreachable(block);
        debug_assert!(deleted);
        true
    }

    pub fn merge_linear_successor(&mut self, block: BlockId) -> bool {
        if !self.func.layout.is_block_inserted(block) {
            return false;
        }

        let Some(term) = self.func.layout.last_inst_of(block) else {
            return false;
        };
        let Some(jump) = self.func.dfg.cast_jump(term) else {
            return false;
        };
        let succ = *jump.dest();
        if succ == block
            || !self.func.layout.is_block_inserted(succ)
            || self.func.layout.entry_block() == Some(succ)
        {
            return false;
        }

        let preds: Vec<_> = self.cfg.preds_of(succ).copied().collect();
        if preds.as_slice() != [block] {
            return false;
        }

        simplify_trivial_phis_in_block(self.func, succ);
        if self
            .func
            .layout
            .first_inst_of(succ)
            .is_some_and(|inst| self.func.dfg.is_phi(inst))
        {
            return false;
        }

        let succ_succs: Vec<_> = self.cfg.succs_of(succ).copied().collect();
        InstInserter::at_location(CursorLocation::At(term)).remove_inst(self.func);

        let succ_insts: Vec<_> = self.func.layout.iter_inst(succ).collect();
        for inst in succ_insts {
            self.func.layout.remove_inst(inst);
            self.func.layout.append_inst(inst, block);
        }

        for &succ_succ in &succ_succs {
            if !self.func.layout.is_block_inserted(succ_succ) {
                continue;
            }
            replace_phi_incoming_block(self.func, succ_succ, succ, block);
            simplify_trivial_phis_in_block(self.func, succ_succ);
        }

        InstInserter::at_location(CursorLocation::BlockTop(succ)).remove_block(self.func);
        self.recompute_blocks(&[block, succ]);
        true
    }

    pub fn delete_block_unreachable(&mut self, b: BlockId) -> bool {
        if !self.func.layout.is_block_inserted(b) {
            return false;
        }

        let preds: Vec<_> = self.cfg.preds_of(b).copied().collect();
        for pred in preds {
            if self.func.layout.is_block_inserted(pred) {
                let removed = self.remove_succ(pred, b);
                assert!(removed, "edge {pred:?} -> {b:?} does not exist");
            }
        }

        let succs: Vec<_> = self.cfg.succs_of(b).copied().collect();
        for succ in succs {
            if self.func.layout.is_block_inserted(succ) {
                remove_phi_incoming_from(self.func, succ, b);
                simplify_trivial_phis_in_block(self.func, succ);
            }
        }

        self.func.clear_loop_unroll_hint(b);
        InstInserter::at_location(CursorLocation::BlockTop(b)).remove_block(self.func);
        self.recompute_blocks(&[b]);
        true
    }

    /// Deletes a closed unreachable region after callers have identified every block in it.
    ///
    /// `blocks` must include every inserted block that will be removed. If a live successor or
    /// predecessor is omitted, cross-region users may survive and instruction erasure can panic.
    pub fn delete_blocks_unreachable(&mut self, blocks: &[BlockId]) -> bool {
        let mut to_delete = Vec::new();
        let mut to_delete_set = FxHashSet::default();
        for &block in blocks {
            if self.func.layout.is_block_inserted(block) && to_delete_set.insert(block) {
                to_delete.push(block);
            }
        }
        if to_delete.is_empty() {
            return false;
        }

        let mut edited_preds = Vec::new();
        {
            let cfg = &self.cfg;
            let func = &mut self.func;
            for &block in &to_delete {
                for &pred in cfg.preds_of(block) {
                    if to_delete_set.contains(&pred) || !func.layout.is_block_inserted(pred) {
                        continue;
                    }

                    let removed = remove_succ_and_repair_phis(func, pred, block);
                    assert!(removed, "edge {pred:?} -> {block:?} does not exist");
                    edited_preds.push(pred);
                }
            }

            for &block in &to_delete {
                for &succ in cfg.succs_of(block) {
                    if to_delete_set.contains(&succ) || !func.layout.is_block_inserted(succ) {
                        continue;
                    }

                    remove_phi_incoming_from(func, succ, block);
                    simplify_trivial_phis_in_block(func, succ);
                }
            }

            let mut insts = Vec::new();
            for &block in &to_delete {
                insts.extend(func.layout.iter_inst(block));
            }
            debug_assert!(
                {
                    let inst_set: FxHashSet<_> = insts.iter().copied().collect();
                    insts.iter().copied().all(|inst| {
                        func.dfg.inst_results(inst).iter().copied().all(|value| {
                            func.dfg.users(value).all(|user| {
                                !func.layout.is_inst_inserted(*user) || inst_set.contains(user)
                            })
                        })
                    })
                },
                "delete_blocks_unreachable requires a closed region"
            );
            for &inst in &insts {
                func.layout.remove_inst(inst);
            }
            func.erase_insts(&insts);

            for &block in &to_delete {
                func.layout.remove_block(block);
                func.erase_block(block);
            }
        }

        edited_preds.extend(to_delete);
        self.recompute_blocks(&edited_preds);
        true
    }

    pub fn replace_succ(
        &mut self,
        from: BlockId,
        old_to: BlockId,
        new_to: BlockId,
        phi_inputs: &[(InstId, ValueId)],
    ) {
        let replaced = self.replace_succ_inner(from, old_to, new_to, phi_inputs, false);
        assert!(replaced, "edge {from:?} -> {old_to:?} does not exist");
    }

    /// Replace successor `old_to` with `new_to`.
    ///
    /// Unlike [`Self::replace_succ`], this variant allows retargeting to a destination that
    /// already has `from` as a predecessor. In that case, `phi_inputs` must be empty.
    pub fn replace_succ_allow_existing_pred(
        &mut self,
        from: BlockId,
        old_to: BlockId,
        new_to: BlockId,
        phi_inputs: &[(InstId, ValueId)],
    ) -> bool {
        self.replace_succ_inner(from, old_to, new_to, phi_inputs, true)
    }

    fn replace_succ_inner(
        &mut self,
        from: BlockId,
        old_to: BlockId,
        new_to: BlockId,
        phi_inputs: &[(InstId, ValueId)],
        allow_existing_pred: bool,
    ) -> bool {
        assert!(self.func.layout.is_block_inserted(from));
        assert!(self.func.layout.is_block_inserted(new_to));
        if old_to == new_to {
            return false;
        }
        assert!(
            self.func.layout.is_block_inserted(old_to),
            "branch target {old_to:?} is not inserted"
        );

        let term = self.branch_terminator(from);
        let branch_info = self.func.dfg.branch_info(term).unwrap();
        if !branch_info.dests().into_iter().any(|dest| dest == old_to) {
            return false;
        }

        let from_already_preds_new_to = self.cfg.preds_of(new_to).any(|pred| *pred == from);

        self.func
            .dfg
            .rewrite_branch_edges_to_block(term, old_to, new_to);

        remove_phi_incoming_from(self.func, old_to, from);
        simplify_trivial_phis_in_block(self.func, old_to);

        if from_already_preds_new_to && allow_existing_pred {
            assert!(
                phi_inputs.is_empty(),
                "phi mapping must be empty when {from:?} already precedes {new_to:?}"
            );
        } else {
            append_phi_inputs_for_new_pred(self.func, new_to, from, phi_inputs);
        }

        self.recompute_blocks(&[from]);
        true
    }

    fn rewrite_loop_header_phis_for_preheader(
        &mut self,
        lp_header: BlockId,
        outside_preds: &[BlockId],
        new_preheader: BlockId,
    ) {
        if outside_preds.is_empty() {
            return;
        }

        let mut inserted_phis = FxHashMap::default();

        let mut next_inst = self.func.layout.first_inst_of(lp_header);
        while let Some(phi_inst_id) = next_inst {
            if self.func.dfg.cast_phi(phi_inst_id).is_none() {
                break;
            }

            let phi_result = self
                .func
                .dfg
                .inst_result(phi_inst_id)
                .unwrap_or_else(|| panic!("phi {phi_inst_id:?} has no result"));
            let phi_ty = self.func.dfg.value_ty(phi_result);

            let mut new_phi = self.func.dfg.make_phi(SmallVec::new());
            self.func.dfg.edit_phi(phi_inst_id, |old_phi| {
                for &pred in outside_preds {
                    let value = old_phi.remove_phi_arg(pred).unwrap_or_else(|| {
                        panic!(
                            "phi {phi_inst_id:?} in {lp_header:?} missing incoming from {pred:?}"
                        )
                    });
                    new_phi.append_phi_arg(value, pred);
                }
            });

            let preheader_phi_result = match inserted_phis.get(&new_phi) {
                Some(&value) => value,
                None => {
                    let mut inserter =
                        InstInserter::at_location(CursorLocation::BlockTop(new_preheader));
                    let new_phi_inst = inserter.insert_inst_data(self.func, new_phi.clone());
                    let result = inserter.make_result(self.func, new_phi_inst, phi_ty);
                    inserter.attach_result(self.func, new_phi_inst, result);
                    inserted_phis.insert(new_phi, result);
                    result
                }
            };

            self.func
                .dfg
                .append_phi_arg(phi_inst_id, preheader_phi_result, new_preheader);
            next_inst = self.func.layout.next_inst_of(phi_inst_id);
        }
    }
}

fn remove_succ_and_repair_phis(func: &mut Function, from: BlockId, to: BlockId) -> bool {
    let Some(term) = func.layout.last_inst_of(from) else {
        panic!("block {from:?} has no terminator");
    };
    assert!(
        func.dfg.is_terminator(term),
        "block {from:?} does not end with a terminator"
    );

    let Some(branch_info) = func.dfg.branch_info(term) else {
        return false;
    };
    if !branch_info.dests().into_iter().any(|dest| dest == to) {
        return false;
    }

    func.dfg.remove_branch_edges_to_block(term, to);
    assert!(
        func.layout.is_block_inserted(to),
        "branch target {to:?} is not inserted"
    );

    remove_phi_incoming_from(func, to, from);
    simplify_trivial_phis_in_block(func, to);
    true
}

fn append_phi_inputs_for_new_pred(
    func: &mut Function,
    block: BlockId,
    pred: BlockId,
    phi_inputs: &[(InstId, ValueId)],
) {
    let expected: BTreeSet<_> = iter_phis_in_block(func, block).collect();
    let provided: BTreeSet<_> = phi_inputs.iter().map(|(phi, _)| *phi).collect();
    assert_eq!(expected, provided, "phi mapping is incomplete");

    for &(phi_inst, incoming) in phi_inputs {
        func.dfg.edit_phi(phi_inst, |phi| {
            assert!(
                !phi.args()
                    .iter()
                    .any(|(_, existing_pred)| *existing_pred == pred),
                "phi {phi_inst:?} already has incoming from {pred:?}"
            );
            phi.append_phi_arg(incoming, pred);
        });
    }
}

pub(crate) fn iter_phis_in_block(
    func: &Function,
    block: BlockId,
) -> impl Iterator<Item = InstId> + '_ {
    let mut next_inst = func.layout.first_inst_of(block);
    std::iter::from_fn(move || {
        let inst = next_inst?;
        func.dfg.cast_phi(inst)?;
        next_inst = func.layout.next_inst_of(inst);
        Some(inst)
    })
}

/// Whether `value` is the result of an instruction in `block`.
pub(crate) fn defined_in(func: &Function, value: ValueId, block: BlockId) -> bool {
    matches!(
        func.dfg.get_value(value),
        Some(Value::Inst { inst, .. }) if func.layout.is_inst_inserted(*inst)
            && func.layout.inst_block(*inst) == block
    )
}

/// Inserts a copy of `inst` before `before`, with its operands renamed through
/// `map`, and maps each of `inst`'s results to the copy's.
pub(crate) fn clone_inst_before(
    func: &mut Function,
    inst: InstId,
    before: InstId,
    map: &mut FxHashMap<ValueId, ValueId>,
) {
    let mut cloned = func.dfg.clone_inst(inst);
    cloned.for_each_value_mut(&mut |value| {
        if let Some(&mapped) = map.get(value) {
            *value = mapped;
        }
    });
    let attribution = func.inst_attribution(inst);
    let new_inst = func.dfg.make_inst_dyn(cloned);
    func.layout.insert_inst_before(new_inst, before);
    let results: SmallVec<[ValueId; 2]> = func
        .dfg
        .inst_results(inst)
        .to_vec()
        .into_iter()
        .enumerate()
        .map(|(result_idx, old)| {
            let new = func.dfg.make_value(Value::Inst {
                inst: new_inst,
                result_idx: result_idx.try_into().expect("too many instruction results"),
                ty: func.dfg.value_ty(old),
            });
            map.insert(old, new);
            new
        })
        .collect();
    func.dfg.attach_results(new_inst, &results);
    func.apply_inst_attribution(new_inst, &attribution);
}

pub(crate) fn remove_phi_incoming_from(func: &mut Function, block: BlockId, pred: BlockId) {
    for phi_inst in iter_phis_in_block(func, block).collect::<Vec<_>>() {
        func.dfg.edit_phi(phi_inst, |phi| phi.retain(|b| b != pred));
    }
}

fn replace_phi_incoming_block(
    func: &mut Function,
    block: BlockId,
    old_pred: BlockId,
    new_pred: BlockId,
) {
    for phi_inst in iter_phis_in_block(func, block).collect::<Vec<_>>() {
        func.dfg.edit_phi(phi_inst, |phi| {
            assert!(
                !phi.args().iter().any(|(_, pred)| *pred == new_pred),
                "phi {phi_inst:?} already has incoming from {new_pred:?}"
            );
            let mut replaced = false;
            for (_, pred) in phi.args_mut() {
                if *pred == old_pred {
                    *pred = new_pred;
                    replaced = true;
                }
            }
            assert!(
                replaced,
                "phi {phi_inst:?} in {block:?} missing incoming from {old_pred:?}"
            );
        });
    }
}

pub(crate) fn copy_phi_incoming_block(
    func: &mut Function,
    block: BlockId,
    old_pred: BlockId,
    new_pred: BlockId,
) {
    let phi_inputs = iter_phis_in_block(func, block)
        .map(|phi_inst| {
            let phi = func.dfg.cast_phi(phi_inst).unwrap();
            let mut incoming = phi
                .args()
                .iter()
                .filter(|(_, pred)| *pred == old_pred)
                .map(|(value, _)| *value);
            let value = incoming.next().unwrap_or_else(|| {
                panic!("phi {phi_inst:?} in {block:?} missing incoming from {old_pred:?}")
            });
            assert!(
                incoming.next().is_none(),
                "phi {phi_inst:?} in {block:?} has duplicate incoming from {old_pred:?}"
            );
            (phi_inst, value)
        })
        .collect::<Vec<_>>();
    append_phi_inputs_for_new_pred(func, block, new_pred, &phi_inputs);
}

pub(crate) fn simplify_trivial_phis_in_block(func: &mut Function, block: BlockId) -> bool {
    let mut changed = false;
    let mut next_inst = func.layout.first_inst_of(block);
    while let Some(phi_inst) = next_inst {
        next_inst = func.layout.next_inst_of(phi_inst);
        if func.dfg.cast_phi(phi_inst).is_none() {
            break;
        }
        changed |= simplify_trivial_phi(func, phi_inst);
    }
    changed
}

/// The one value among `phi_inst`'s inputs other than its own result. A phi with no such input
/// is in a block that no path from the entry reaches, and goes when that block does.
pub(crate) fn trivial_phi_input(func: &Function, phi_inst: InstId) -> Option<ValueId> {
    let phi_value = func.dfg.inst_result(phi_inst)?;
    let mut inputs = func
        .dfg
        .cast_phi(phi_inst)?
        .args()
        .iter()
        .map(|&(value, _)| value)
        .filter(|&value| value != phi_value);
    let first = inputs.next()?;
    inputs.all(|value| value == first).then_some(first)
}

pub(crate) fn simplify_trivial_phi(func: &mut Function, phi_inst: InstId) -> bool {
    let Some(input) = trivial_phi_input(func, phi_inst) else {
        return false;
    };
    let phi_value = func.dfg.inst_result(phi_inst).expect("phi has no result");
    func.dfg.change_to_alias(phi_value, input);
    InstInserter::at_location(CursorLocation::At(phi_inst)).remove_inst(func);
    true
}

pub fn prune_phi_to_preds(func: &mut Function, block: BlockId, preds: &[BlockId]) -> bool {
    let mut changed = false;

    for phi_inst in iter_phis_in_block(func, block).collect::<Vec<_>>() {
        changed |= func.dfg.edit_phi(phi_inst, |phi| {
            let old_len = phi.args().len();
            phi.retain(|pred| preds.binary_search(&pred).is_ok());

            let mut seen = Vec::with_capacity(phi.args().len());
            for &(_, pred) in phi.args() {
                assert!(
                    !seen.contains(&pred),
                    "phi {phi_inst:?} in {block:?} has duplicate incoming from {pred:?}"
                );
                seen.push(pred);
            }
            seen.sort_unstable();

            for pred in preds {
                assert!(
                    seen.binary_search(pred).is_ok(),
                    "phi {phi_inst:?} in {block:?} missing incoming from {pred:?}"
                );
            }
            phi.args().len() != old_len
        });
    }

    changed
}

#[cfg(test)]
mod tests {
    use crate::test_support::parse_test_module;
    use std::collections::BTreeSet;

    use smallvec::{SmallVec, smallvec};
    use sonatina_ir::{
        Immediate, Type, Value,
        builder::test_util::{dump_func, test_func_builder, test_module_builder},
        inst::{
            arith::{Add, Sub},
            cmp::Slt,
            control_flow::{Br, Jump, Phi, Return},
        },
        isa::Isa,
    };

    use super::{CfgEditor, simplify_trivial_phis_in_block};
    use sonatina_ir::{BlockId, ControlFlowGraph, Function, cfg::CfgEdge};

    /// Checks the CFG that [`CfgEditor`]'s edits maintain against one computed from `func`.
    pub(super) fn assert_cfg_matches_function(func: &Function, cfg: &ControlFlowGraph) {
        let mut fresh = ControlFlowGraph::default();
        fresh.compute(func);
        let edges = |cfg: &ControlFlowGraph, edges: &[CfgEdge]| -> Vec<(BlockId, BlockId, usize)> {
            edges
                .iter()
                .map(|&edge| {
                    let data = cfg.edge_data(edge);
                    (data.from, data.to, data.branch_slot)
                })
                .collect()
        };
        fn sorted<T: Ord>(mut items: Vec<T>) -> Vec<T> {
            items.sort_unstable();
            items
        }

        assert_eq!(cfg.entry(), fresh.entry());
        assert_eq!(sorted(cfg.exits.to_vec()), sorted(fresh.exits.to_vec()));
        for block in func.layout.iter_block() {
            assert_eq!(cfg.preds_as_slice(block), fresh.preds_as_slice(block));
            assert_eq!(cfg.succs_as_slice(block), fresh.succs_as_slice(block));
            assert_eq!(
                edges(cfg, cfg.succ_edges_as_slice(block)),
                edges(&fresh, fresh.succ_edges_as_slice(block))
            );
            assert_eq!(
                sorted(edges(cfg, cfg.pred_edges_as_slice(block))),
                sorted(edges(&fresh, fresh.pred_edges_as_slice(block)))
            );
        }
    }

    #[test]
    fn into_cfg_sees_terminators_edited_through_func_mut() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

func private %f(v0.i1) -> i32 {
block0:
    br v0 block1 block2;

block1:
    return 1.i32;

block2:
    return 2.i32;
}
"#,
        );
        let func_ref = module.funcs()[0];
        module.func_store.modify(func_ref, |func| {
            let [b0, b1, _] = func.layout.iter_block().collect::<Vec<_>>()[..] else {
                panic!("three blocks");
            };
            let mut editor = CfgEditor::new(func);
            let term = editor.func().layout.last_inst_of(b0).unwrap();
            let jump = Jump::new_unchecked(editor.func().inst_set(), b1);
            editor.func_mut().dfg.replace_inst(term, Box::new(jump));

            let cfg = editor.into_cfg();
            assert_eq!(cfg.succs_as_slice(b0), &[b1]);
            assert_cfg_matches_function(func, &cfg);
        });
    }

    #[test]
    fn replace_succ_allow_existing_pred_does_not_duplicate_phi_inputs() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I1], Type::I32);
        let is = evm.inst_set();

        let b0 = builder.append_block();
        let b1 = builder.append_block();
        let b2 = builder.append_block();
        let cond = builder.args()[0];

        builder.switch_to_block(b0);
        builder.insert_inst_no_result_with(|| Br::new(is, cond, b1, b2));

        builder.switch_to_block(b1);
        builder.insert_inst_no_result_with(|| Jump::new(is, b2));

        builder.switch_to_block(b2);
        let one = builder.make_imm_value(1i32);
        let two = builder.make_imm_value(2i32);
        let phi =
            builder.insert_inst_with(|| Phi::new(is, smallvec![(one, b0), (two, b1)]), Type::I32);
        builder.insert_inst_no_result_with(|| Return::new_single(is, phi));

        builder.seal_all();
        builder.finish();

        let module = mb.build();
        let func_ref = module.funcs()[0];
        module.func_store.modify(func_ref, |func| {
            let mut editor = CfgEditor::new(func);
            assert!(editor.replace_succ_allow_existing_pred(b0, b1, b2, &[]));

            let phi_inst = editor.func().layout.first_inst_of(b2).unwrap();
            let phi = editor.func().dfg.cast_phi(phi_inst).unwrap();
            assert_eq!(phi.args().len(), 2);
            assert_eq!(phi.args().iter().filter(|(_, pred)| *pred == b0).count(), 1);
            assert_eq!(phi.args().iter().filter(|(_, pred)| *pred == b1).count(), 1);

            let term = editor.func().layout.last_inst_of(b0).unwrap();
            let jump = editor.func().dfg.cast_jump(term).unwrap();
            assert_eq!(*jump.dest(), b2);
        });
    }

    #[test]
    fn retain_out_edges_keeps_phi_when_duplicate_pred_edge_remains() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

func private %f() -> i32 {
block0:
    br_table 0.i8 block2 (0.i8 block1) (1.i8 block1);

block1:
    v0.i32 = phi (7.i32 block0);
    return v0;

block2:
    return 9.i32;
}
"#,
        );
        let func_ref = module.funcs()[0];
        module.func_store.modify(func_ref, |func| {
            let blocks: Vec<_> = func.layout.iter_block().collect();
            let [b0, b1, _] = blocks.as_slice() else {
                panic!("expected three blocks");
            };

            let mut editor = CfgEditor::new(func);
            assert!(editor.retain_out_edges(*b0, &[false, true, false]));

            let term = editor.func().layout.last_inst_of(*b0).unwrap();
            let jump = editor.func().dfg.cast_jump(term).unwrap();
            assert_eq!(*jump.dest(), *b1);

            let phi_inst = editor.func().layout.first_inst_of(*b1).unwrap();
            let phi = editor.func().dfg.cast_phi(phi_inst).unwrap();
            assert_eq!(phi.args().as_slice(), &[(phi.args()[0].0, *b0)]);
            assert_eq!(editor.cfg().pred_edges_as_slice(*b1).len(), 1);
            assert_eq!(editor.cfg().preds_as_slice(*b1), &[*b0]);
        });
    }

    #[test]
    fn retarget_out_edge_keeps_old_phi_when_duplicate_pred_edge_remains() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

func private %f() -> i32 {
block0:
    br_table 0.i8 block1 (0.i8 block1) (1.i8 block2);

block1:
    v0.i32 = phi (7.i32 block0);
    return v0;

block2:
    jump block3;

block3:
    v1.i32 = phi (9.i32 block2);
    return v1;
}
"#,
        );
        let func_ref = module.funcs()[0];
        module.func_store.modify(func_ref, |func| {
            let blocks: Vec<_> = func.layout.iter_block().collect();
            let [b0, b1, b2, b3] = blocks.as_slice() else {
                panic!("expected four blocks");
            };

            let mut editor = CfgEditor::new(func);
            let phi_inst = editor.func().layout.first_inst_of(*b3).unwrap();
            let eleven = editor.func_mut().dfg.make_imm_value(11i32);
            assert!(editor.retarget_out_edge(*b0, 1, *b3, &[(phi_inst, eleven)]));

            let old_phi_inst = editor.func().layout.first_inst_of(*b1).unwrap();
            let old_phi = editor.func().dfg.cast_phi(old_phi_inst).unwrap();
            assert_eq!(old_phi.args().len(), 1);
            assert_eq!(old_phi.args()[0].1, *b0);

            let new_phi_inst = editor.func().layout.first_inst_of(*b3).unwrap();
            let new_phi = editor.func().dfg.cast_phi(new_phi_inst).unwrap();
            assert_eq!(new_phi.args().len(), 2);
            assert_eq!(
                new_phi
                    .args()
                    .iter()
                    .filter(|(_, pred)| *pred == *b0)
                    .count(),
                1
            );
            assert!(new_phi.args().iter().any(|&(value, pred)| {
                pred == *b0
                    && matches!(
                        editor.func().dfg.value(value),
                        Value::Immediate {
                            imm: Immediate::I32(11),
                            ..
                        }
                    )
            }));
            assert!(new_phi.args().iter().any(|&(value, pred)| {
                pred == *b2
                    && matches!(
                        editor.func().dfg.value(value),
                        Value::Immediate {
                            imm: Immediate::I32(9),
                            ..
                        }
                    )
            }));
        });
    }

    #[test]
    fn retarget_out_edge_to_existing_pred_does_not_duplicate_phi_inputs() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

func private %f() -> i32 {
block0:
    br_table 0.i8 block1 (0.i8 block2) (1.i8 block1);

block1:
    v0.i32 = phi (7.i32 block0);
    return v0;

block2:
    return 9.i32;
}
"#,
        );
        let func_ref = module.funcs()[0];
        module.func_store.modify(func_ref, |func| {
            let blocks: Vec<_> = func.layout.iter_block().collect();
            let [b0, b1, _] = blocks.as_slice() else {
                panic!("expected three blocks");
            };

            let mut editor = CfgEditor::new(func);
            assert!(editor.retarget_out_edge(*b0, 1, *b1, &[]));

            let phi_inst = editor.func().layout.first_inst_of(*b1).unwrap();
            let phi = editor.func().dfg.cast_phi(phi_inst).unwrap();
            assert_eq!(phi.args().len(), 1);
            assert_eq!(phi.args()[0].1, *b0);

            let term = editor.func().layout.last_inst_of(*b0).unwrap();
            let jump = editor.func().dfg.cast_jump(term).unwrap();
            assert_eq!(*jump.dest(), *b1);
            assert_eq!(editor.cfg().preds_as_slice(*b1), &[*b0]);
            assert_eq!(editor.cfg().pred_edges_as_slice(*b1).len(), 1);
        });
    }

    #[test]
    fn split_out_edge_preserves_parallel_phi_inputs() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

func private %f() -> i32 {
block0:
    br_table 0.i8 block1 (0.i8 block1) (1.i8 block2);

block1:
    v0.i32 = phi (7.i32 block0);
    return v0;

block2:
    return 9.i32;
}
"#,
        );
        let func_ref = module.funcs()[0];
        module.func_store.modify(func_ref, |func| {
            let blocks: Vec<_> = func.layout.iter_block().collect();
            let [b0, b1, b2] = blocks.as_slice() else {
                panic!("expected three blocks");
            };

            let phi_inst = func.layout.first_inst_of(*b1).unwrap();
            let incoming = func.dfg.cast_phi(phi_inst).unwrap().args()[0].0;
            let mut editor = CfgEditor::new(func);
            let first_mid = editor.split_out_edge(*b0, 0);
            let second_mid = editor.split_out_edge(*b0, 1);

            let term = editor.func().layout.last_inst_of(*b0).unwrap();
            let dests = editor.func().dfg.branch_info(term).unwrap().dests();
            assert_eq!(dests.as_slice(), &[first_mid, second_mid, *b2]);

            let phi = editor.func().dfg.cast_phi(phi_inst).unwrap();
            assert_eq!(phi.args().len(), 2);
            assert!(phi.args().iter().all(
                |&(value, pred)| value == incoming && (pred == first_mid || pred == second_mid)
            ));
            assert_eq!(editor.cfg().preds_as_slice(*b1).len(), 2);
            assert!(editor.cfg().preds_of(*b1).any(|&pred| pred == first_mid));
            assert!(editor.cfg().preds_of(*b1).any(|&pred| pred == second_mid));
        });
    }

    #[test]
    fn truncate_block_from_inst_and_append_inst_with_result_rebuild_tail() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I32], Type::I32);
        let is = evm.inst_set();

        let b0 = builder.append_block();
        let arg0 = builder.args()[0];
        builder.switch_to_block(b0);
        let one = builder.make_imm_value(1i32);
        let v0 = builder.insert_inst_with(|| Add::new(is, arg0, one), Type::I32);
        builder.insert_inst_no_result_with(|| Return::new_single(is, v0));
        builder.seal_all();
        builder.finish();

        let module = mb.build();
        let func_ref = module.funcs()[0];
        module.func_store.modify(func_ref, |func| {
            let mut editor = CfgEditor::new(func);
            let block = editor.func().layout.entry_block().unwrap();
            let first_inst = editor.func().layout.first_inst_of(block).unwrap();
            let arg0 = editor.func().arg_values[0];
            let two = editor.func_mut().dfg.make_imm_value(2i32);

            let truncated = editor.truncate_block_from_inst(first_inst);
            assert_eq!(truncated, block);
            assert!(editor.func().layout.first_inst_of(block).is_none());

            let (_, add_res) = editor.append_inst_with_result(
                block,
                Box::new(Add::new(is, arg0, two)),
                Some(Type::I32),
            );
            let add_res = add_res.unwrap();

            editor.append_inst_with_result(block, Box::new(Return::new_single(is, add_res)), None);
            editor.recompute_cfg();

            let term = editor.func().layout.last_inst_of(block).unwrap();
            assert!(editor.func().dfg.is_return(term));
            assert!(editor.func().layout.next_inst_of(term).is_none());
        });
    }

    #[test]
    fn create_or_reuse_loop_preheader_factors_header_phis() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I1, Type::I32], Type::Unit);
        let is = evm.inst_set();

        let b0 = builder.append_block();
        let b1 = builder.append_block();
        let b2 = builder.append_block();
        let b3 = builder.append_block();
        let b4 = builder.append_block();
        let b5 = builder.append_block();

        let cond = builder.args()[0];
        let base = builder.args()[1];

        builder.switch_to_block(b0);
        let one = builder.make_imm_value(1i32);
        builder.insert_inst_with(|| Add::new(is, base, one), Type::I32);
        let one_again = builder.make_imm_value(1i32);
        let v3 = builder.insert_inst_with(|| Sub::new(is, base, one_again), Type::I32);
        builder.insert_inst_no_result_with(|| Br::new(is, cond, b1, b2));

        builder.switch_to_block(b1);
        builder.insert_inst_no_result_with(|| Jump::new(is, b3));

        builder.switch_to_block(b2);
        builder.insert_inst_no_result_with(|| Jump::new(is, b3));

        builder.switch_to_block(b3);
        let phi_seed_1 = builder.make_imm_value(1i32);
        let phi_seed_2 = builder.make_imm_value(2i32);
        let v4 = builder.insert_inst_with(
            || Phi::new(is, smallvec![(phi_seed_1, b1), (phi_seed_2, b2)]),
            Type::I32,
        );
        builder.insert_inst_no_result_with(|| Jump::new(is, b4));

        builder.switch_to_block(b4);
        let v6 = builder.insert_inst_with(|| Add::new(is, v4, v3), Type::I32);
        let ten = builder.make_imm_value(10i32);
        let v7 = builder.insert_inst_with(|| Slt::new(is, v6, ten), Type::I1);
        builder.insert_inst_no_result_with(|| Br::new(is, v7, b3, b5));
        builder.append_phi_arg(v4, v6, b4);

        builder.switch_to_block(b5);
        builder.insert_inst_no_result_with(|| Return::new_unit(is));

        builder.seal_all();
        builder.finish();

        let module = mb.build();
        let func_ref = module.funcs()[0];
        module.func_store.modify(func_ref, |func| {
            let mut editor = CfgEditor::new(func);
            let preheader = editor
                .create_or_reuse_loop_preheader(b3, &[b1, b2])
                .expect("preheader must be created");
            assert_ne!(preheader, b1);
            assert_ne!(preheader, b2);

            let b1_term = editor.func().layout.last_inst_of(b1).unwrap();
            let b1_jump = editor.func().dfg.cast_jump(b1_term).unwrap();
            assert_eq!(*b1_jump.dest(), preheader);
            let b2_term = editor.func().layout.last_inst_of(b2).unwrap();
            let b2_jump = editor.func().dfg.cast_jump(b2_term).unwrap();
            assert_eq!(*b2_jump.dest(), preheader);

            let pre_term = editor.func().layout.last_inst_of(preheader).unwrap();
            let pre_jump = editor.func().dfg.cast_jump(pre_term).unwrap();
            assert_eq!(*pre_jump.dest(), b3);

            let header_phi_inst = editor.func().layout.first_inst_of(b3).unwrap();
            let header_phi = editor.func().dfg.cast_phi(header_phi_inst).unwrap();
            assert_eq!(header_phi.args().len(), 2);
            assert!(header_phi.args().iter().any(|(_, pred)| *pred == b4));
            assert!(header_phi.args().iter().any(|(_, pred)| *pred == preheader));

            let preheader_phi_inst = editor.func().layout.first_inst_of(preheader).unwrap();
            let preheader_phi = editor.func().dfg.cast_phi(preheader_phi_inst).unwrap();
            assert_eq!(preheader_phi.args().len(), 2);
            assert!(preheader_phi.args().iter().any(|(_, pred)| *pred == b1));
            assert!(preheader_phi.args().iter().any(|(_, pred)| *pred == b2));

            let preds: BTreeSet<_> = editor.cfg().preds_of(b3).copied().collect();
            assert_eq!(preds, BTreeSet::from([b4, preheader]));
        });

        let output = dump_func(&module, func_ref);
        assert!(output.contains("phi"));
    }

    #[test]
    fn create_or_reuse_loop_preheader_entry_header_without_phi_becomes_entry() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I1, Type::I32], Type::I32);
        let is = evm.inst_set();

        let b0 = builder.append_block();
        let b1 = builder.append_block();
        let cond = builder.args()[0];
        let seed = builder.args()[1];

        builder.switch_to_block(b0);
        let one = builder.make_imm_value(1i32);
        let v0 = builder.insert_inst_with(|| Add::new(is, seed, one), Type::I32);
        builder.insert_inst_no_result_with(|| Br::new(is, cond, b0, b1));

        builder.switch_to_block(b1);
        builder.insert_inst_no_result_with(|| Return::new_single(is, v0));

        builder.seal_all();
        builder.finish();

        let module = mb.build();
        let func_ref = module.funcs()[0];
        module.func_store.modify(func_ref, |func| {
            let mut editor = CfgEditor::new(func);
            let preheader = editor
                .create_or_reuse_loop_preheader(b0, &[])
                .expect("entry-only loop should create a reachable preheader");

            assert_eq!(editor.func().layout.entry_block(), Some(preheader));
            let pre_term = editor.func().layout.last_inst_of(preheader).unwrap();
            let pre_jump = editor.func().dfg.cast_jump(pre_term).unwrap();
            assert_eq!(*pre_jump.dest(), b0);
            assert_eq!(
                editor.func().layout.first_inst_of(preheader),
                Some(pre_term)
            );

            let header_preds: BTreeSet<_> = editor.cfg().preds_of(b0).copied().collect();
            assert_eq!(header_preds, BTreeSet::from([b0, preheader]));
        });
    }

    #[test]
    fn create_or_reuse_loop_preheader_rejects_entry_header_with_leading_phi() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[], Type::Unit);
        let is = evm.inst_set();

        let b0 = builder.append_block();
        let b1 = builder.append_block();
        let b2 = builder.append_block();

        builder.switch_to_block(b0);
        let phi = builder.insert_inst_with(|| Phi::new(is, SmallVec::new()), Type::I32);
        builder.insert_inst_no_result_with(|| Jump::new(is, b1));

        builder.switch_to_block(b1);
        let one = builder.make_imm_value(1i32);
        let v1 = builder.insert_inst_with(|| Add::new(is, phi, one), Type::I32);
        let ten = builder.make_imm_value(10i32);
        let cond = builder.insert_inst_with(|| Slt::new(is, v1, ten), Type::I1);
        builder.insert_inst_no_result_with(|| Br::new(is, cond, b0, b2));
        builder.append_phi_arg(phi, v1, b1);

        builder.switch_to_block(b2);
        builder.insert_inst_no_result_with(|| Return::new_unit(is));

        builder.seal_all();
        builder.finish();

        let module = mb.build();
        let func_ref = module.funcs()[0];
        module.func_store.modify(func_ref, |func| {
            let mut editor = CfgEditor::new(func);
            assert!(editor.create_or_reuse_loop_preheader(b0, &[]).is_none());
            assert_eq!(editor.func().layout.entry_block(), Some(b0));
            assert_eq!(editor.func().layout.iter_block().count(), 3);
        });
    }

    #[test]
    fn simplify_trivial_phi_folds_self_recursive_invariant() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I1, Type::I32], Type::I32);
        let is = evm.inst_set();

        let b0 = builder.append_block();
        let b1 = builder.append_block();
        let b2 = builder.append_block();
        let b3 = builder.append_block();
        let cond = builder.args()[0];
        let seed = builder.args()[1];

        builder.switch_to_block(b0);
        builder.insert_inst_no_result_with(|| Jump::new(is, b1));

        builder.switch_to_block(b1);
        let phi = builder.insert_inst_with(|| Phi::new(is, smallvec![(seed, b0)]), Type::I32);
        builder.insert_inst_no_result_with(|| Br::new(is, cond, b2, b3));

        builder.switch_to_block(b2);
        builder.insert_inst_no_result_with(|| Jump::new(is, b1));
        builder.append_phi_arg(phi, phi, b2);

        builder.switch_to_block(b3);
        builder.insert_inst_no_result_with(|| Return::new_single(is, phi));

        builder.seal_all();
        builder.finish();

        let module = mb.build();
        let func_ref = module.funcs()[0];
        module.func_store.modify(func_ref, |func| {
            assert!(simplify_trivial_phis_in_block(func, b1));

            let first = func.layout.first_inst_of(b1).unwrap();
            assert!(!func.dfg.is_phi(first));

            let term = func.layout.last_inst_of(b3).unwrap();
            assert_eq!(func.dfg.return_args(term), Some(&[seed][..]));
        });
    }

    #[test]
    fn merge_linear_successor_rewrites_phi_predecessor() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I1, Type::I32], Type::I32);
        let is = evm.inst_set();

        let b0 = builder.append_block();
        let b1 = builder.append_block();
        let b2 = builder.append_block();
        let b3 = builder.append_block();
        let b4 = builder.append_block();
        let cond = builder.args()[0];
        let seed = builder.args()[1];

        builder.switch_to_block(b0);
        builder.insert_inst_no_result_with(|| Br::new(is, cond, b1, b4));

        builder.switch_to_block(b1);
        let one = builder.make_imm_value(1i32);
        let v1 = builder.insert_inst_with(|| Add::new(is, seed, one), Type::I32);
        builder.insert_inst_no_result_with(|| Jump::new(is, b2));

        builder.switch_to_block(b2);
        let two = builder.make_imm_value(2i32);
        let v2 = builder.insert_inst_with(|| Add::new(is, v1, two), Type::I32);
        builder.insert_inst_no_result_with(|| Jump::new(is, b3));

        builder.switch_to_block(b4);
        builder.insert_inst_no_result_with(|| Jump::new(is, b3));

        builder.switch_to_block(b3);
        let phi =
            builder.insert_inst_with(|| Phi::new(is, smallvec![(v2, b2), (seed, b4)]), Type::I32);
        builder.insert_inst_no_result_with(|| Return::new_single(is, phi));

        builder.seal_all();
        builder.finish();

        let module = mb.build();
        let func_ref = module.funcs()[0];
        module.func_store.modify(func_ref, |func| {
            let mut editor = CfgEditor::new(func);
            assert!(editor.merge_linear_successor(b1));
            assert!(!editor.func().layout.is_block_inserted(b2));

            let b1_term = editor.func().layout.last_inst_of(b1).unwrap();
            let b1_jump = editor.func().dfg.cast_jump(b1_term).unwrap();
            assert_eq!(*b1_jump.dest(), b3);

            let phi_inst = editor.func().layout.first_inst_of(b3).unwrap();
            let phi = editor.func().dfg.cast_phi(phi_inst).unwrap();
            assert!(phi.args().iter().any(|(_, pred)| *pred == b1));
            assert!(phi.args().iter().any(|(_, pred)| *pred == b4));
            assert!(!phi.args().iter().any(|(_, pred)| *pred == b2));

            let b1_succs: Vec<_> = editor.cfg().succs_of(b1).copied().collect();
            assert_eq!(b1_succs, vec![b3]);

            let b3_preds: Vec<_> = editor.cfg().preds_of(b3).copied().collect();
            assert_eq!(b3_preds, vec![b1, b4]);
        });
    }

    #[test]
    fn fold_trampoline_then_merge_linear_successor_uses_updated_cfg() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[], Type::I32);
        let is = evm.inst_set();

        let b0 = builder.append_block();
        let b1 = builder.append_block();
        let b2 = builder.append_block();

        builder.switch_to_block(b0);
        builder.insert_inst_no_result_with(|| Jump::new(is, b1));

        builder.switch_to_block(b1);
        builder.insert_inst_no_result_with(|| Jump::new(is, b2));

        builder.switch_to_block(b2);
        let one = builder.make_imm_value(1i32);
        builder.insert_inst_no_result_with(|| Return::new_single(is, one));

        builder.seal_all();
        builder.finish();

        let module = mb.build();
        let func_ref = module.funcs()[0];
        module.func_store.modify(func_ref, |func| {
            let mut editor = CfgEditor::new(func);
            assert!(editor.fold_trampoline_block(b1));

            let b0_succs: Vec<_> = editor.cfg().succs_of(b0).copied().collect();
            assert_eq!(b0_succs, vec![b2]);

            let b2_preds: Vec<_> = editor.cfg().preds_of(b2).copied().collect();
            assert_eq!(b2_preds, vec![b0]);

            assert!(editor.merge_linear_successor(b0));
            assert!(!editor.func().layout.is_block_inserted(b2));

            let b0_term = editor.func().layout.last_inst_of(b0).unwrap();
            assert!(editor.func().dfg.is_return(b0_term));
            assert_eq!(editor.cfg().exits.as_slice(), [b0]);

            let b0_succs: Vec<_> = editor.cfg().succs_of(b0).copied().collect();
            assert!(b0_succs.is_empty());
        });
    }

    #[test]
    fn forward_bridge_block_retargets_multi_pred_jump_only_block() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

func private %f(v0.i1, v1.i32) -> i32 {
block0:
    br v0 block1 block2;

block1:
    jump block3;

block2:
    jump block3;

block3:
    jump block4;

block4:
    return v1;
}
"#,
        );
        let func_ref = module.funcs()[0];
        module.func_store.modify(func_ref, |func| {
            let blocks: Vec<_> = func.layout.iter_block().collect();
            let [b0, b1, b2, b3, b4] = blocks.as_slice() else {
                panic!("expected five blocks");
            };

            let mut editor = CfgEditor::new(func);
            assert!(editor.forward_bridge_block(*b3));
            assert!(!editor.func().layout.is_block_inserted(*b3));

            let b1_term = editor.func().layout.last_inst_of(*b1).unwrap();
            let b1_jump = editor.func().dfg.cast_jump(b1_term).unwrap();
            assert_eq!(*b1_jump.dest(), *b4);

            let b2_term = editor.func().layout.last_inst_of(*b2).unwrap();
            let b2_jump = editor.func().dfg.cast_jump(b2_term).unwrap();
            assert_eq!(*b2_jump.dest(), *b4);

            let b4_preds: BTreeSet<_> = editor.cfg().preds_of(*b4).copied().collect();
            assert_eq!(b4_preds, BTreeSet::from([*b1, *b2]));
            let b0_succs: BTreeSet<_> = editor.cfg().succs_of(*b0).copied().collect();
            assert_eq!(b0_succs, BTreeSet::from([*b1, *b2]));
        });
    }

    #[test]
    fn forward_bridge_block_composes_phi_inputs_into_successor_phis() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

func private %f(v0.i1, v1.i1, v2.i32) -> i32 {
block0:
    br v0 block1 block2;

block1:
    jump block3;

block2:
    br v1 block3 block4;

block3:
    v3.i32 = phi (1.i32 block1) (2.i32 block2);
    jump block5;

block4:
    jump block5;

block5:
    v4.i32 = phi (v3 block3) (v2 block4);
    return v4;
}
"#,
        );
        let func_ref = module.funcs()[0];
        module.func_store.modify(func_ref, |func| {
            let blocks: Vec<_> = func.layout.iter_block().collect();
            let [b0, b1, b2, b3, b4, b5] = blocks.as_slice() else {
                panic!("expected six blocks");
            };

            let mut editor = CfgEditor::new(func);
            assert!(editor.forward_bridge_block(*b3));
            assert!(!editor.func().layout.is_block_inserted(*b3));

            let phi_inst = editor.func().layout.first_inst_of(*b5).unwrap();
            let phi = editor.func().dfg.cast_phi(phi_inst).unwrap();
            assert_eq!(phi.args().len(), 3);
            assert!(phi.args().iter().any(|&(value, pred)| {
                matches!(
                    editor.func().dfg.value(value),
                    Value::Immediate {
                        imm: Immediate::I32(1),
                        ..
                    }
                ) && pred == *b1
            }));
            assert!(phi.args().iter().any(|&(value, pred)| {
                matches!(
                    editor.func().dfg.value(value),
                    Value::Immediate {
                        imm: Immediate::I32(2),
                        ..
                    }
                ) && pred == *b2
            }));
            assert!(
                phi.args()
                    .iter()
                    .any(|&(value, pred)| value == editor.func().arg_values[2] && pred == *b4)
            );

            let b5_preds: BTreeSet<_> = editor.cfg().preds_of(*b5).copied().collect();
            assert_eq!(b5_preds, BTreeSet::from([*b1, *b2, *b4]));
            let b0_succs: BTreeSet<_> = editor.cfg().succs_of(*b0).copied().collect();
            assert_eq!(b0_succs, BTreeSet::from([*b1, *b2]));
        });
    }

    #[test]
    fn forward_bridge_block_rejects_phi_results_with_non_phi_users() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

func private %f(v0.i1) -> i32 {
block0:
    br v0 block1 block2;

block1:
    jump block3;

block2:
    jump block3;

block3:
    v1.i32 = phi (1.i32 block1) (2.i32 block2);
    jump block4;

block4:
    v2.i32 = add v1 1.i32;
    return v2;
}
"#,
        );
        let func_ref = module.funcs()[0];
        module.func_store.modify(func_ref, |func| {
            let blocks: Vec<_> = func.layout.iter_block().collect();
            let [_, _, _, b3, b4] = blocks.as_slice() else {
                panic!("expected five blocks");
            };

            let mut editor = CfgEditor::new(func);
            assert!(!editor.forward_bridge_block(*b3));
            assert!(editor.func().layout.is_block_inserted(*b3));

            let b4_preds: BTreeSet<_> = editor.cfg().preds_of(*b4).copied().collect();
            assert_eq!(b4_preds, BTreeSet::from([*b3]));
        });
    }

    /// Asserts that `forward_bridge_block` leaves the function as is for its block at `index` in
    /// layout order.
    fn assert_bridge_block_kept(src: &str, index: usize) {
        let module = parse_test_module(src);
        let func_ref = module.funcs()[0];
        let before = dump_func(&module, func_ref);
        module.func_store.modify(func_ref, |func| {
            let block = func.layout.iter_block().nth(index).unwrap();
            assert!(!CfgEditor::new(func).forward_bridge_block(block));
        });
        assert_eq!(dump_func(&module, func_ref), before);
    }

    /// `v4` takes `v3` from `block5`. Forwarding `block3` dropped `block1`'s input to `v3`,
    /// which then folded to `2` on that edge too.
    #[test]
    fn forward_bridge_block_rejects_phi_results_used_on_other_edges() {
        assert_bridge_block_kept(
            r#"
target = "evm-ethereum-osaka"

func private %f(v0.i1) -> i32 {
block0:
    br v0 block1 block2;

block1:
    jump block3;

block2:
    jump block3;

block3:
    v3.i32 = phi (1.i32 block1) (2.i32 block2);
    jump block4;

block4:
    v4.i32 = phi (0.i32 block3) (v3 block5);
    v5.i1 = eq v4 0.i32;
    br v5 block5 block6;

block5:
    jump block4;

block6:
    return v4;
}
"#,
            3,
        );
    }

    /// With one predecessor, forwarding `block3` left `v3` without inputs but still used by `v4`,
    /// and deleting `block3` panicked.
    #[test]
    fn forward_bridge_block_rejects_single_input_phi_used_on_other_edges() {
        assert_bridge_block_kept(
            r#"
target = "evm-ethereum-osaka"

func private %f(v0.i32) -> i32 {
block0:
    jump block1;

block1:
    jump block3;

block3:
    v3.i32 = phi (v0 block1);
    jump block4;

block4:
    v4.i32 = phi (0.i32 block3) (v3 block5);
    v5.i1 = eq v4 0.i32;
    br v5 block5 block6;

block5:
    jump block4;

block6:
    return v4;
}
"#,
            2,
        );
    }

    /// A phi left without inputs goes with its block when its only use is on the forwarded edge.
    #[test]
    fn forward_bridge_block_forwards_single_input_phi() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

func private %f(v0.i32) -> i32 {
block0:
    jump block1;

block1:
    jump block3;

block3:
    v3.i32 = phi (v0 block1);
    jump block4;

block4:
    v4.i32 = phi (v3 block3) (v6 block5);
    v5.i1 = eq v4 0.i32;
    br v5 block5 block6;

block5:
    v6.i32 = add v4 1.i32;
    jump block4;

block6:
    return v4;
}
"#,
        );
        let func_ref = module.funcs()[0];
        module.func_store.modify(func_ref, |func| {
            let b3 = func.layout.iter_block().nth(2).unwrap();
            assert!(CfgEditor::new(func).forward_bridge_block(b3));
        });
        assert_eq!(
            dump_func(&module, func_ref),
            "func private %f(v0.i32) -> i32 {
    block0:
        jump block1;

    block1:
        jump block4;

    block4:
        v2.i32 = phi (v4 block5) (v0 block1);
        v3.i1 = eq v2 0.i32;
        br v3 block5 block6;

    block5:
        v4.i32 = add v2 1.i32;
        jump block4;

    block6:
        return v2;
}
"
        );
    }

    #[test]
    fn split_block_at_deduplicates_duplicate_successors_before_phi_rewrite() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

func private %f(v0.i1, v1.i32) -> i32 {
block0:
    br v0 block1 block1;

block1:
    v2.i32 = phi (v1 block0) (9.i32 block2);
    return v2;

block2:
    jump block1;
}
"#,
        );
        let func_ref = module.funcs()[0];
        module.func_store.modify(func_ref, |func| {
            let blocks: Vec<_> = func.layout.iter_block().collect();
            let [b0, b1, b2] = blocks.as_slice() else {
                panic!("expected three blocks");
            };
            let mut editor = CfgEditor::new(func);
            let term = editor.func().layout.last_inst_of(*b0).unwrap();
            let (old_block, new_block) = editor.split_block_at(term);
            assert_eq!(old_block, *b0);

            let phi_inst = editor.func().layout.first_inst_of(*b1).unwrap();
            let phi = editor.func().dfg.cast_phi(phi_inst).unwrap();
            assert_eq!(phi.args().len(), 2);
            assert!(phi.args().iter().any(|(_, pred)| *pred == new_block));
            assert!(phi.args().iter().any(|(_, pred)| *pred == *b2));

            let new_term = editor.func().layout.last_inst_of(new_block).unwrap();
            let branch_info = editor.func().dfg.branch_info(new_term).unwrap();
            let branch_succs: Vec<_> = branch_info.dests().into_iter().collect();
            assert_eq!(branch_succs, vec![*b1, *b1]);
        });
    }

    #[test]
    fn phis_left_without_inputs_go_with_their_blocks() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

func private %f(v0.i1) -> i32 {
block0:
    br v0 block1 block3;

block1:
    v1.i32 = phi (7.i32 block0) (v1 block1);
    br v0 block1 block2;

block2:
    v2.i32 = phi (v1 block1);
    v3.i32 = add v2 1.i32;
    return v3;

block3:
    return 9.i32;
}
"#,
        );
        let func_ref = module.funcs()[0];
        module.func_store.modify(func_ref, |func| {
            let blocks: Vec<_> = func.layout.iter_block().collect();
            let [b0, b1, b2, b3] = blocks.as_slice() else {
                panic!("expected four blocks");
            };
            let mut editor = CfgEditor::new(func);
            let phi_args = |editor: &CfgEditor, block| {
                let phi_inst = editor.func().layout.first_inst_of(block).unwrap();
                editor.func().dfg.cast_phi(phi_inst).unwrap().args().len()
            };

            // The loop's phi keeps only itself, and the exit's phi nothing.
            assert!(editor.remove_succ(*b0, *b1));
            assert_eq!(phi_args(&editor, *b1), 1);
            assert!(editor.remove_succ(*b1, *b2));
            assert_eq!(phi_args(&editor, *b2), 0);

            assert!(editor.delete_blocks_unreachable(&[*b1, *b2]));
            let blocks: Vec<_> = editor.func().layout.iter_block().collect();
            assert_eq!(blocks, [*b0, *b3]);
        });
    }
}
