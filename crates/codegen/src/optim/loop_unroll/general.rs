//! Generalized single-entry natural-loop simulator and SSA-preserving cloner.
//!
//! Unlike the single-chain automatic unroller in `super`, `plan_general` and
//! `unroll_general` handle arbitrary single-entry natural loops: internal
//! branches and diamonds, early exits (`break`, `return`, panics), loop-defined
//! values used outside the loop, checked-arithmetic multi-result induction
//! variables, multi-entry headers, multi-latch loops, and nested loops.

use std::{cell::RefCell, fmt};

use cranelift_entity::SecondaryMap;
use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;
use sonatina_ir::{
    BlockId, ControlFlowGraph, Function, Immediate, InstId, Type, Value, ValueId,
    builder::SsaBuilder,
    inst::{
        InstClassKind,
        control_flow::{BranchKind, Jump, PhiArgs, Unreachable},
        evm::{EvmInvalid, EvmRevert, EvmRevertWord},
        logic::Select,
    },
};

use crate::{
    cfg_edit::{CfgEditor, clone_inst_before, iter_phis_in_block, simplify_trivial_phis_in_block},
    domtree::DomTree,
    loop_analysis::{Loop, LoopTree},
    optim::{
        inst_size,
        simplify_expr::{ExprFactProvider, SimplifiedResult, simplify_inst_with_facts},
    },
};

/// Hard iteration cap for generalized natural-loop unrolling.
pub const MAX_GENERAL_TRIPS: usize = 256;

/// Hard emitted-instruction cap for a single generalized unrolled loop.
pub const MAX_GENERAL_UNROLLED_INSTS: usize = 32_768;

/// Hard total-function instruction cap for generalized unrolling across loops
/// and rounds.
pub const MAX_GENERAL_FUNC_INSTS: usize = 65_536;

/// Why `plan_general` declined to unroll a natural loop.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GeneralUnrollError {
    NonConstantTripCount,
    TripCountExceedsCap { max_trips: usize },
    SizeExceedsCap { max_insts: usize },
    UnsupportedShape(&'static str),
}

impl fmt::Display for GeneralUnrollError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NonConstantTripCount => {
                write!(f, "loop trip count is not a compile-time constant")
            }
            Self::TripCountExceedsCap { max_trips } => {
                write!(
                    f,
                    "loop trip count exceeds maximum unroll limit of {max_trips}"
                )
            }
            Self::SizeExceedsCap { max_insts } => {
                write!(
                    f,
                    "unrolled loop exceeds maximum size limit of {max_insts} instructions"
                )
            }
            Self::UnsupportedShape(detail) => {
                write!(f, "unsupported loop shape for unrolling: {detail}")
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum Lattice {
    Undef,
    Const(Immediate),
    Overdefined,
}

impl Lattice {
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Undef, x) | (x, Self::Undef) => x,
            (Self::Const(a), Self::Const(b)) if a == b => Self::Const(a),
            _ => Self::Overdefined,
        }
    }
}

struct LatticeFacts<'a> {
    func: &'a Function,
    defined_in_loop: &'a FxHashSet<ValueId>,
    lattice: &'a FxHashMap<ValueId, Lattice>,
    queried_deps: RefCell<SmallVec<[ValueId; 4]>>,
}

impl LatticeFacts<'_> {
    fn eval(&self, value: ValueId) -> Lattice {
        if self.defined_in_loop.contains(&value) {
            let mut deps = self.queried_deps.borrow_mut();
            if !deps.contains(&value) {
                deps.push(value);
            }
            self.lattice.get(&value).copied().unwrap_or(Lattice::Undef)
        } else if let Some(imm) = self.func.dfg.value_const_imm(value) {
            Lattice::Const(imm)
        } else {
            Lattice::Overdefined
        }
    }
}

impl ExprFactProvider for LatticeFacts<'_> {
    fn known_imm(&self, value: ValueId) -> Option<Immediate> {
        match self.eval(value) {
            Lattice::Const(imm) => Some(imm),
            Lattice::Undef | Lattice::Overdefined => None,
        }
    }

    fn known_bits(
        &self,
        func: &Function,
        value: ValueId,
    ) -> crate::analysis::known_bits::KnownBits {
        self.known_imm(value).map_or_else(
            || crate::analysis::known_bits::KnownBits::unknown(func.dfg.value_ty(value)),
            crate::analysis::known_bits::KnownBits::from_imm,
        )
    }
}

pub(super) struct HeaderPhi {
    pub(super) result: ValueId,
    pub(super) ty: Type,
    pub(super) incoming: FxHashMap<BlockId, ValueId>,
}

/// Consecutive iterations observing an overdefined non-trap exit with no
/// constant conditional branches before rejecting a dynamic loop early.
const MAX_DYNAMIC_ONLY_PROBE_ITERS: usize = 8;

pub(super) struct SimIter {
    pub(super) exec_blocks: FxHashSet<BlockId>,
    pub(super) exec_back_preds: Vec<BlockId>,
    pub(super) const_vals: FxHashMap<ValueId, Immediate>,
    saw_overdefined_non_trap_exit: bool,
    saw_const_non_trap_exit_guard: bool,
    saw_const_branch: bool,
}

/// Verified unrolling plan produced by `plan_general` and consumed by
/// `unroll_general` (and cost estimators).
pub struct GeneralPlan {
    pub(super) header: BlockId,
    pub(super) loop_blocks: Vec<BlockId>,
    pub(super) loop_set: FxHashSet<BlockId>,
    pub(super) entry_preds: Vec<BlockId>,
    pub(super) header_phis: Vec<HeaderPhi>,
    pub(super) exit_blocks: Vec<BlockId>,
    pub(super) iterations: Vec<SimIter>,
}

fn eval_outside(func: &Function, value: ValueId) -> Lattice {
    func.dfg
        .value_const_imm(value)
        .map_or(Lattice::Overdefined, Lattice::Const)
}

fn is_trap_block(func: &Function, block: BlockId) -> bool {
    let Some(term) = func.layout.last_inst_of(block) else {
        return false;
    };
    func.dfg.downcast::<&Unreachable>(term).is_some()
        || func.dfg.downcast::<&EvmRevert>(term).is_some()
        || func.dfg.downcast::<&EvmRevertWord>(term).is_some()
        || func.dfg.downcast::<&EvmInvalid>(term).is_some()
}

fn is_pure_foldable_inst(func: &Function, inst: InstId) -> bool {
    let inst_ref = func.dfg.inst(inst);
    match inst_ref.kind() {
        InstClassKind::Unary(_) | InstClassKind::Binary(_) | InstClassKind::Cast(_) => true,
        InstClassKind::Opaque => func.dfg.downcast::<&Select>(inst).is_some(),
        InstClassKind::Phi => false,
    }
}

fn block_emitted_inst_size(func: &Function, block: BlockId) -> usize {
    let term = func.layout.last_inst_of(block);
    let mut size = 0usize;
    for inst in func.layout.iter_inst(block) {
        if func.dfg.is_phi(inst) {
            continue;
        }
        if Some(inst) == term {
            size += 1;
        } else {
            size += inst_size(func, inst);
        }
    }
    size
}

pub(super) fn func_emitted_inst_size(func: &Function) -> usize {
    func.layout
        .iter_block()
        .map(|block| block_emitted_inst_size(func, block))
        .sum()
}

/// Simulates a single-entry natural loop `lp` on constant induction state and
/// builds a `GeneralPlan` if the loop terminates within `max_trips`,
/// `max_unrolled_insts`, and `max_func_insts`.
#[allow(clippy::too_many_arguments)]
pub fn plan_general(
    func: &Function,
    cfg: &ControlFlowGraph,
    domtree: &DomTree,
    lpt: &LoopTree,
    lp: Loop,
    max_trips: usize,
    max_unrolled_insts: usize,
    max_func_insts: usize,
) -> Result<GeneralPlan, GeneralUnrollError> {
    let header = lpt.loop_header(lp);
    if func.layout.entry_block() == Some(header) {
        return Err(GeneralUnrollError::UnsupportedShape(
            "loop header is the function entry block",
        ));
    }

    let mut loop_blocks: Vec<BlockId> = lpt.iter_blocks_post_order(cfg, lp).collect();
    loop_blocks.reverse();
    if loop_blocks.first().copied() != Some(header) {
        return Err(GeneralUnrollError::UnsupportedShape(
            "loop header is not reachable from itself",
        ));
    }
    let loop_set: FxHashSet<BlockId> = loop_blocks.iter().copied().collect();
    let reachable = cfg.reachable_blocks();

    for &block in &loop_blocks {
        if func.layout.last_inst_of(block).is_none() {
            return Err(GeneralUnrollError::UnsupportedShape(
                "loop block has no terminator",
            ));
        }
        if block == header {
            continue;
        }
        if !domtree.dominates(header, block)
            || cfg
                .preds_of(block)
                .any(|&pred| reachable[pred] && !loop_set.contains(&pred))
        {
            return Err(GeneralUnrollError::UnsupportedShape(
                "loop has multiple entries",
            ));
        }
    }

    let mut entry_preds = Vec::new();
    let mut back_preds = Vec::new();
    for &pred in cfg.preds_of(header) {
        if !reachable[pred] {
            continue;
        }
        if loop_set.contains(&pred) {
            back_preds.push(pred);
        } else {
            entry_preds.push(pred);
        }
    }
    if entry_preds.is_empty() || back_preds.is_empty() {
        return Err(GeneralUnrollError::UnsupportedShape(
            "loop is missing reachable entry or back edges",
        ));
    }

    let mut header_phis = Vec::new();
    for phi_inst in iter_phis_in_block(func, header) {
        let Some(phi) = func.dfg.cast_phi(phi_inst) else {
            continue;
        };
        let Some(result) = func.dfg.inst_result(phi_inst) else {
            return Err(GeneralUnrollError::UnsupportedShape("phi has no result"));
        };
        let mut incoming = FxHashMap::default();
        for &(val, pred) in phi.args() {
            incoming.insert(pred, val);
        }
        for &pred in entry_preds.iter().chain(back_preds.iter()) {
            if !incoming.contains_key(&pred) {
                return Err(GeneralUnrollError::UnsupportedShape(
                    "header phi is missing an incoming predecessor",
                ));
            }
        }
        header_phis.push(HeaderPhi {
            result,
            ty: func.dfg.value_ty(result),
            incoming,
        });
    }

    let mut defined_in_loop = FxHashSet::default();
    let mut exit_set = FxHashSet::default();
    let mut exit_blocks = Vec::new();
    for &block in &loop_blocks {
        for inst in func.layout.iter_inst(block) {
            for &res in func.dfg.inst_results(inst) {
                defined_in_loop.insert(res);
            }
        }
        if let Some(term) = func.layout.last_inst_of(block)
            && let Some(bi) = func.dfg.branch_info(term)
        {
            for dest in bi.dests() {
                if !loop_set.contains(&dest) && exit_set.insert(dest) {
                    exit_blocks.push(dest);
                }
            }
        }
    }

    let mut header_state: Vec<Lattice> = header_phis
        .iter()
        .map(|phi| {
            entry_preds.iter().fold(Lattice::Undef, |acc, pred| {
                acc.join(eval_outside(func, phi.incoming[pred]))
            })
        })
        .collect();

    let mut seen_states: FxHashSet<Vec<Lattice>> = FxHashSet::default();
    let mut iterations = Vec::new();
    let mut total_emitted_insts = 0usize;
    let loop_orig_insts: usize = loop_blocks
        .iter()
        .map(|&block| block_emitted_inst_size(func, block))
        .sum();
    let base_other_insts = func_emitted_inst_size(func).saturating_sub(loop_orig_insts);

    let mut consecutive_pure_dynamic_iters = 0usize;
    loop {
        if !seen_states.insert(header_state.clone()) {
            return Err(GeneralUnrollError::NonConstantTripCount);
        }

        let (sim, next_state, iter_insts) = simulate_iteration(
            func,
            header,
            &loop_set,
            &back_preds,
            &header_phis,
            &defined_in_loop,
            &header_state,
        );

        let terminates = sim.exec_back_preds.is_empty();
        if !terminates && sim.saw_overdefined_non_trap_exit && !sim.saw_const_branch {
            consecutive_pure_dynamic_iters += 1;
            if consecutive_pure_dynamic_iters >= MAX_DYNAMIC_ONLY_PROBE_ITERS {
                return Err(GeneralUnrollError::NonConstantTripCount);
            }
        } else {
            consecutive_pure_dynamic_iters = 0;
        }

        total_emitted_insts = total_emitted_insts.saturating_add(iter_insts);
        if total_emitted_insts > max_unrolled_insts {
            return Err(GeneralUnrollError::SizeExceedsCap {
                max_insts: max_unrolled_insts,
            });
        }
        if base_other_insts.saturating_add(total_emitted_insts) > max_func_insts {
            return Err(GeneralUnrollError::SizeExceedsCap {
                max_insts: max_func_insts,
            });
        }

        let reaches_latch = back_preds.iter().any(|b| sim.exec_blocks.contains(b));
        let header_exit_only = terminates && !reaches_latch;

        if iterations.len() == max_trips && !header_exit_only {
            return Err(
                if sim.saw_overdefined_non_trap_exit && !sim.saw_const_non_trap_exit_guard {
                    GeneralUnrollError::NonConstantTripCount
                } else {
                    GeneralUnrollError::TripCountExceedsCap { max_trips }
                },
            );
        }

        iterations.push(sim);

        if terminates {
            break;
        }

        header_state = next_state;
    }

    Ok(GeneralPlan {
        header,
        loop_blocks,
        loop_set,
        entry_preds,
        header_phis,
        exit_blocks,
        iterations,
    })
}

fn simulate_iteration(
    func: &Function,
    header: BlockId,
    loop_set: &FxHashSet<BlockId>,
    back_preds: &[BlockId],
    header_phis: &[HeaderPhi],
    defined_in_loop: &FxHashSet<ValueId>,
    header_state: &[Lattice],
) -> (SimIter, Vec<Lattice>, usize) {
    let mut lattice: FxHashMap<ValueId, Lattice> = FxHashMap::default();
    for (phi, &lat) in header_phis.iter().zip(header_state.iter()) {
        lattice.insert(phi.result, lat);
    }

    let mut exec_blocks: FxHashSet<BlockId> = FxHashSet::default();
    let mut exec_edges: FxHashSet<(BlockId, BlockId)> = FxHashSet::default();
    let mut block_worklist: Vec<BlockId> = Vec::new();
    let mut inst_worklist: Vec<InstId> = Vec::new();
    let mut aux_users_by_value: FxHashMap<ValueId, SmallVec<[InstId; 2]>> = FxHashMap::default();

    let mark_block =
        |b: BlockId, exec_blocks: &mut FxHashSet<BlockId>, block_worklist: &mut Vec<BlockId>| {
            if exec_blocks.insert(b) {
                block_worklist.push(b);
            }
        };

    let mark_edge = |from: BlockId,
                     to: BlockId,
                     exec_edges: &mut FxHashSet<(BlockId, BlockId)>,
                     exec_blocks: &mut FxHashSet<BlockId>,
                     block_worklist: &mut Vec<BlockId>,
                     inst_worklist: &mut Vec<InstId>| {
        if !exec_edges.insert((from, to)) {
            return;
        }
        if to != header && loop_set.contains(&to) {
            if exec_blocks.insert(to) {
                block_worklist.push(to);
            } else {
                for phi_inst in iter_phis_in_block(func, to) {
                    inst_worklist.push(phi_inst);
                }
            }
        }
    };

    mark_block(header, &mut exec_blocks, &mut block_worklist);

    let eval_val = |v: ValueId, lattice: &FxHashMap<ValueId, Lattice>| -> Lattice {
        if defined_in_loop.contains(&v) {
            lattice.get(&v).copied().unwrap_or(Lattice::Undef)
        } else {
            eval_outside(func, v)
        }
    };

    let update_val = |v: ValueId,
                      new_lat: Lattice,
                      lattice: &mut FxHashMap<ValueId, Lattice>,
                      exec_blocks: &FxHashSet<BlockId>,
                      aux_users_by_value: &FxHashMap<ValueId, SmallVec<[InstId; 2]>>,
                      inst_worklist: &mut Vec<InstId>| {
        let old = lattice.get(&v).copied().unwrap_or(Lattice::Undef);
        let joined = old.join(new_lat);
        if joined != old {
            lattice.insert(v, joined);
            for &user in func.dfg.users(v) {
                if func.layout.is_inst_inserted(user) {
                    let ub = func.layout.inst_block(user);
                    if exec_blocks.contains(&ub) {
                        inst_worklist.push(user);
                    }
                }
            }
            if let Some(aux_users) = aux_users_by_value.get(&v) {
                for &user in aux_users {
                    if func.layout.is_inst_inserted(user) {
                        let ub = func.layout.inst_block(user);
                        if exec_blocks.contains(&ub) {
                            inst_worklist.push(user);
                        }
                    }
                }
            }
        }
    };

    let eval_inst =
        |inst: InstId,
         block: BlockId,
         lattice: &mut FxHashMap<ValueId, Lattice>,
         exec_blocks: &mut FxHashSet<BlockId>,
         exec_edges: &mut FxHashSet<(BlockId, BlockId)>,
         block_worklist: &mut Vec<BlockId>,
         inst_worklist: &mut Vec<InstId>,
         aux_users_by_value: &mut FxHashMap<ValueId, SmallVec<[InstId; 2]>>| {
            if func.dfg.is_phi(inst) {
                if block == header {
                    return;
                }
                let Some(phi) = func.dfg.cast_phi(inst) else {
                    return;
                };
                let Some(res) = func.dfg.inst_result(inst) else {
                    return;
                };
                let mut joined = Lattice::Undef;
                for &(val, pred) in phi.args() {
                    if exec_edges.contains(&(pred, block)) {
                        joined = joined.join(eval_val(val, lattice));
                    }
                }
                update_val(
                    res,
                    joined,
                    lattice,
                    exec_blocks,
                    aux_users_by_value,
                    inst_worklist,
                );
                return;
            }

            if func.dfg.is_terminator(inst) {
                let Some(bi) = func.dfg.branch_info(inst) else {
                    return;
                };
                match bi.branch_kind() {
                    BranchKind::Jump(jump) => {
                        mark_edge(
                            block,
                            *jump.dest(),
                            exec_edges,
                            exec_blocks,
                            block_worklist,
                            inst_worklist,
                        );
                    }
                    BranchKind::Br(br) => {
                        let cond = *br.cond();
                        let (nz, z) = (*br.nz_dest(), *br.z_dest());
                        match eval_val(cond, lattice) {
                            Lattice::Undef => {}
                            Lattice::Const(imm) => {
                                let dest = if imm.is_zero() { z } else { nz };
                                mark_edge(
                                    block,
                                    dest,
                                    exec_edges,
                                    exec_blocks,
                                    block_worklist,
                                    inst_worklist,
                                );
                            }
                            Lattice::Overdefined => {
                                mark_edge(
                                    block,
                                    nz,
                                    exec_edges,
                                    exec_blocks,
                                    block_worklist,
                                    inst_worklist,
                                );
                                mark_edge(
                                    block,
                                    z,
                                    exec_edges,
                                    exec_blocks,
                                    block_worklist,
                                    inst_worklist,
                                );
                            }
                        }
                    }
                    BranchKind::BrTable(table) => match eval_val(*table.scrutinee(), lattice) {
                        Lattice::Undef => {}
                        Lattice::Const(imm) => {
                            let mut matched = None;
                            let mut has_undef_key = false;
                            let mut dynamic_key = false;
                            for &(key, dest) in table.table() {
                                match eval_val(key, lattice) {
                                    Lattice::Const(key_imm) if key_imm == imm => {
                                        matched = Some(dest);
                                        break;
                                    }
                                    Lattice::Const(_) => {}
                                    Lattice::Undef => {
                                        has_undef_key = true;
                                    }
                                    Lattice::Overdefined => {
                                        dynamic_key = true;
                                        break;
                                    }
                                }
                            }
                            if dynamic_key {
                                for dest in bi.dests() {
                                    mark_edge(
                                        block,
                                        dest,
                                        exec_edges,
                                        exec_blocks,
                                        block_worklist,
                                        inst_worklist,
                                    );
                                }
                            } else if has_undef_key && matched.is_none() {
                                // Defer until undef keys resolve or are widened by the cycle breaker.
                            } else if let Some(dest) = matched.or(*table.default()) {
                                mark_edge(
                                    block,
                                    dest,
                                    exec_edges,
                                    exec_blocks,
                                    block_worklist,
                                    inst_worklist,
                                );
                            }
                        }
                        Lattice::Overdefined => {
                            for dest in bi.dests() {
                                mark_edge(
                                    block,
                                    dest,
                                    exec_edges,
                                    exec_blocks,
                                    block_worklist,
                                    inst_worklist,
                                );
                            }
                        }
                    },
                }
                return;
            }

            let results = func.dfg.inst_results(inst);
            if results.is_empty() {
                return;
            }

            if !is_pure_foldable_inst(func, inst) {
                for &res in results {
                    update_val(
                        res,
                        Lattice::Overdefined,
                        lattice,
                        exec_blocks,
                        aux_users_by_value,
                        inst_worklist,
                    );
                }
                return;
            }

            if let Some(sel) = func.dfg.downcast::<&Select>(inst) {
                let cond = eval_val(*sel.cond(), lattice);
                let t = eval_val(*sel.then_value(), lattice);
                let f = eval_val(*sel.else_value(), lattice);
                let out = match cond {
                    Lattice::Undef => return,
                    Lattice::Const(imm) => {
                        let chosen = if imm.is_zero() { f } else { t };
                        if chosen == Lattice::Undef {
                            return;
                        }
                        chosen
                    }
                    Lattice::Overdefined => {
                        if *sel.then_value() == *sel.else_value() {
                            if t == Lattice::Undef {
                                return;
                            }
                            t
                        } else if t == Lattice::Undef || f == Lattice::Undef {
                            return;
                        } else {
                            t.join(f)
                        }
                    }
                };
                update_val(
                    results[0],
                    out,
                    lattice,
                    exec_blocks,
                    aux_users_by_value,
                    inst_worklist,
                );
                return;
            }

            let mut has_undef = false;
            let mut direct_operands: SmallVec<[ValueId; 4]> = SmallVec::new();
            func.dfg.inst(inst).for_each_value(&mut |v| {
                direct_operands.push(v);
                if eval_val(v, lattice) == Lattice::Undef {
                    has_undef = true;
                }
            });
            if has_undef {
                return;
            }

            let facts = LatticeFacts {
                func,
                defined_in_loop,
                lattice,
                queried_deps: RefCell::new(SmallVec::new()),
            };
            let simplified = simplify_inst_with_facts(func, inst, &facts);
            let new_vals: SmallVec<[(ValueId, Lattice); 2]> = results
                .iter()
                .enumerate()
                .map(|(idx, &res)| {
                    let lat = match simplified.result(idx) {
                        SimplifiedResult::Const(imm) => Lattice::Const(imm),
                        SimplifiedResult::Copy(src) => facts.eval(src),
                        SimplifiedResult::NoChange => Lattice::Overdefined,
                    };
                    (res, lat)
                })
                .collect();
            for dep in facts.queried_deps.into_inner() {
                if !direct_operands.contains(&dep) {
                    let users = aux_users_by_value.entry(dep).or_default();
                    if !users.contains(&inst) {
                        users.push(inst);
                    }
                }
            }
            for (res, lat) in new_vals {
                update_val(
                    res,
                    lat,
                    lattice,
                    exec_blocks,
                    aux_users_by_value,
                    inst_worklist,
                );
            }
        };

    loop {
        while !block_worklist.is_empty() || !inst_worklist.is_empty() {
            while let Some(block) = block_worklist.pop() {
                for inst in func.layout.iter_inst(block) {
                    eval_inst(
                        inst,
                        block,
                        &mut lattice,
                        &mut exec_blocks,
                        &mut exec_edges,
                        &mut block_worklist,
                        &mut inst_worklist,
                        &mut aux_users_by_value,
                    );
                }
            }
            while let Some(inst) = inst_worklist.pop() {
                let block = func.layout.inst_block(inst);
                if exec_blocks.contains(&block) {
                    eval_inst(
                        inst,
                        block,
                        &mut lattice,
                        &mut exec_blocks,
                        &mut exec_edges,
                        &mut block_worklist,
                        &mut inst_worklist,
                        &mut aux_users_by_value,
                    );
                }
            }
        }

        // Guard against self-referential undef cycles leaving a branch condition or key Undef.
        let mut resolved_undef = false;
        let snapshot: Vec<BlockId> = exec_blocks.iter().copied().collect();
        for block in snapshot {
            let Some(term) = func.layout.last_inst_of(block) else {
                continue;
            };
            let Some(bi) = func.dfg.branch_info(term) else {
                continue;
            };
            match bi.branch_kind() {
                BranchKind::Br(br) => {
                    let cond = *br.cond();
                    if eval_val(cond, &lattice) == Lattice::Undef {
                        update_val(
                            cond,
                            Lattice::Overdefined,
                            &mut lattice,
                            &exec_blocks,
                            &aux_users_by_value,
                            &mut inst_worklist,
                        );
                        resolved_undef = true;
                    }
                }
                BranchKind::BrTable(table) => {
                    let scrutinee = *table.scrutinee();
                    if eval_val(scrutinee, &lattice) == Lattice::Undef {
                        update_val(
                            scrutinee,
                            Lattice::Overdefined,
                            &mut lattice,
                            &exec_blocks,
                            &aux_users_by_value,
                            &mut inst_worklist,
                        );
                        resolved_undef = true;
                    }
                    for &(key, _) in table.table() {
                        if eval_val(key, &lattice) == Lattice::Undef {
                            update_val(
                                key,
                                Lattice::Overdefined,
                                &mut lattice,
                                &exec_blocks,
                                &aux_users_by_value,
                                &mut inst_worklist,
                            );
                            resolved_undef = true;
                        }
                    }
                }
                BranchKind::Jump(_) => {}
            }
        }
        if !resolved_undef {
            break;
        }
    }

    let exec_back_preds: Vec<BlockId> = back_preds
        .iter()
        .copied()
        .filter(|&pred| exec_edges.contains(&(pred, header)))
        .collect();

    let next_state: Vec<Lattice> = header_phis
        .iter()
        .map(|phi| {
            exec_back_preds.iter().fold(Lattice::Undef, |acc, pred| {
                acc.join(eval_val(phi.incoming[pred], &lattice))
            })
        })
        .collect();

    let const_vals: FxHashMap<ValueId, Immediate> = lattice
        .iter()
        .filter_map(|(&v, &lat)| match lat {
            Lattice::Const(imm) => Some((v, imm)),
            Lattice::Undef | Lattice::Overdefined => None,
        })
        .collect();

    let mut emitted_insts = 0usize;
    for &block in &exec_blocks {
        let term = func.layout.last_inst_of(block);
        for inst in func.layout.iter_inst(block) {
            if func.dfg.is_phi(inst) {
                continue;
            }
            if Some(inst) == term {
                emitted_insts += 1;
                continue;
            }
            let results = func.dfg.inst_results(inst);
            let folds_away = !results.is_empty()
                && func.dfg.has_value_semantics(inst)
                && !func.dfg.is_call(inst)
                && results.iter().all(|r| const_vals.contains_key(r));
            if !folds_away {
                emitted_insts += inst_size(func, inst);
            }
        }
    }

    let mut saw_overdefined_non_trap_exit = false;
    let mut saw_const_non_trap_exit_guard = false;
    let mut saw_const_branch = false;
    for &block in &exec_blocks {
        let Some(term) = func.layout.last_inst_of(block) else {
            continue;
        };
        let Some(bi) = func.dfg.branch_info(term) else {
            continue;
        };
        match bi.branch_kind() {
            BranchKind::Jump(_) => {}
            BranchKind::Br(br) => {
                let cond = *br.cond();
                let (nz, z) = (*br.nz_dest(), *br.z_dest());
                match eval_val(cond, &lattice) {
                    Lattice::Const(imm) => {
                        saw_const_branch = true;
                        let dest = if imm.is_zero() { z } else { nz };
                        let other = if imm.is_zero() { nz } else { z };
                        if defined_in_loop.contains(&cond)
                            && loop_set.contains(&dest)
                            && !loop_set.contains(&other)
                            && !is_trap_block(func, other)
                        {
                            saw_const_non_trap_exit_guard = true;
                        }
                    }
                    Lattice::Overdefined => {
                        if (!loop_set.contains(&nz) && !is_trap_block(func, nz))
                            || (!loop_set.contains(&z) && !is_trap_block(func, z))
                        {
                            saw_overdefined_non_trap_exit = true;
                        }
                    }
                    Lattice::Undef => {}
                }
            }
            BranchKind::BrTable(table) => {
                let dests = bi.dests();
                let has_non_trap_exit = dests
                    .iter()
                    .any(|&d| !loop_set.contains(&d) && !is_trap_block(func, d));
                match eval_val(*table.scrutinee(), &lattice) {
                    Lattice::Const(imm) => {
                        let mut matched = None;
                        let mut has_undef_key = false;
                        let mut dynamic_key = false;
                        for &(key, dest) in table.table() {
                            match eval_val(key, &lattice) {
                                Lattice::Const(key_imm) if key_imm == imm => {
                                    matched = Some(dest);
                                    break;
                                }
                                Lattice::Const(_) => {}
                                Lattice::Undef => {
                                    has_undef_key = true;
                                }
                                Lattice::Overdefined => {
                                    dynamic_key = true;
                                    break;
                                }
                            }
                        }
                        if dynamic_key {
                            if has_non_trap_exit {
                                saw_overdefined_non_trap_exit = true;
                            }
                        } else if !has_undef_key || matched.is_some() {
                            saw_const_branch = true;
                            if has_non_trap_exit
                                && let Some(dest) = matched.or(*table.default())
                                && defined_in_loop.contains(table.scrutinee())
                                && loop_set.contains(&dest)
                            {
                                saw_const_non_trap_exit_guard = true;
                            }
                        }
                    }
                    Lattice::Overdefined => {
                        if has_non_trap_exit {
                            saw_overdefined_non_trap_exit = true;
                        }
                    }
                    Lattice::Undef => {}
                }
            }
        }
    }

    (
        SimIter {
            exec_blocks,
            exec_back_preds,
            const_vals,
            saw_overdefined_non_trap_exit,
            saw_const_non_trap_exit_guard,
            saw_const_branch,
        },
        next_state,
        emitted_insts,
    )
}

pub(super) fn folded_branch_dest(
    func: &Function,
    term: InstId,
    const_vals: &FxHashMap<ValueId, Immediate>,
) -> Option<Option<BlockId>> {
    let bi = func.dfg.branch_info(term)?;
    let lookup_const = |v: ValueId| -> Option<Immediate> {
        const_vals
            .get(&v)
            .copied()
            .or_else(|| func.dfg.value_const_imm(v))
    };
    match bi.branch_kind() {
        BranchKind::Jump(_) => None,
        BranchKind::Br(br) => {
            let imm = lookup_const(*br.cond())?;
            Some(Some(if imm.is_zero() {
                *br.z_dest()
            } else {
                *br.nz_dest()
            }))
        }
        BranchKind::BrTable(table) => {
            let imm = lookup_const(*table.scrutinee())?;
            for &(key, dest) in table.table() {
                let key_imm = lookup_const(key)?;
                if key_imm == imm {
                    return Some(Some(dest));
                }
            }
            Some(*table.default())
        }
    }
}

impl GeneralPlan {
    /// Only remove alternating latch tests when simulation proves that all
    /// odd iterations continue and the sole exit is the final even test.
    pub(super) fn pair_latch(&self, func: &Function) -> Option<BlockId> {
        let n = self.iterations.len();
        if n < 4 || !n.is_multiple_of(2) {
            return None;
        }
        let body_size: usize = self
            .loop_blocks
            .iter()
            .map(|&b| block_emitted_inst_size(func, b))
            .sum();
        if body_size * 2 > MAX_GENERAL_UNROLLED_INSTS
            || func_emitted_inst_size(func) + body_size > MAX_GENERAL_FUNC_INSTS
        {
            return None;
        }
        let [latch] = *self.iterations[0].exec_back_preds.as_slice() else {
            return None;
        };
        let [exit] = *self.exit_blocks.as_slice() else {
            return None;
        };
        for &block in &self.loop_blocks {
            let term = func.layout.last_inst_of(block)?;
            let branch = func.dfg.branch_info(term)?;
            if block == latch {
                let BranchKind::Br(br) = branch.branch_kind() else {
                    return None;
                };
                if ![(*br.nz_dest(), *br.z_dest()), (*br.z_dest(), *br.nz_dest())]
                    .contains(&(self.header, exit))
                {
                    return None;
                }
            } else if branch
                .dests()
                .iter()
                .any(|&dest| dest == self.header || dest == exit)
            {
                return None;
            }
        }
        let term = func.layout.last_inst_of(latch)?;
        for (i, sim) in self.iterations.iter().enumerate() {
            let expected = if i + 1 == n { exit } else { self.header };
            if sim.exec_blocks != self.loop_set
                || folded_branch_dest(func, term, &sim.const_vals) != Some(Some(expected))
            {
                return None;
            }
        }
        Some(latch)
    }

    pub(super) fn unroll_pairs(mut self, func: &mut Function, latch: BlockId) {
        // Each copy runs at many induction values. Keep the original body
        // and fold only the first latch, never per-iteration constants.
        self.iterations.truncate(2);
        for sim in &mut self.iterations {
            sim.const_vals.clear();
        }
        clone_iterations(func, &self, Some(latch));
    }
}

/// Applies `plan` to `func`, cloning each simulated iteration, folding known
/// constants and branches, repairing exit phis and external SSA uses, and
/// removing the original loop blocks.
pub fn unroll_general(func: &mut Function, plan: &GeneralPlan) {
    clone_iterations(func, plan, None);
}

fn clone_iterations(func: &mut Function, plan: &GeneralPlan, pair_latch: Option<BlockId>) {
    let header = plan.header;
    let num_iters = plan.iterations.len();
    assert!(num_iters > 0);

    // 1. Pre-create all cloned blocks in layout order right before `header`.
    let mut block_maps: Vec<FxHashMap<BlockId, BlockId>> = Vec::with_capacity(num_iters);
    for sim in &plan.iterations {
        let mut bmap = FxHashMap::default();
        for &orig in &plan.loop_blocks {
            if sim.exec_blocks.contains(&orig) {
                let copy = func.dfg.make_block();
                func.layout.insert_block_before(copy, header);
                if orig != header {
                    let hint = func.loop_unroll_hint(orig);
                    func.set_loop_unroll_hint(copy, hint);
                }
                bmap.insert(orig, copy);
            }
        }
        block_maps.push(bmap);
    }

    let mut value_maps: Vec<FxHashMap<ValueId, ValueId>> = Vec::with_capacity(num_iters);

    // 2. Clone each iteration in order.
    for iter_idx in 0..num_iters {
        let sim = &plan.iterations[iter_idx];
        let mut vmap: FxHashMap<ValueId, ValueId> = FxHashMap::default();
        let copy_header = block_maps[iter_idx][&header];

        // 2a. Header phis: direct alias when single predecessor, phi when multiple.
        if iter_idx == 0 {
            if pair_latch.is_none() && plan.entry_preds.len() == 1 {
                let pred = plan.entry_preds[0];
                for phi in &plan.header_phis {
                    vmap.insert(phi.result, phi.incoming[&pred]);
                }
            } else {
                for phi in &plan.header_phis {
                    let args: SmallVec<[(ValueId, BlockId); 4]> = plan
                        .entry_preds
                        .iter()
                        .map(|&pred| (phi.incoming[&pred], pred))
                        .collect();
                    let new_phi = func.dfg.make_phi(args.into_iter().collect());
                    let inst = func.dfg.make_inst(new_phi);
                    let res = func.dfg.make_value(Value::Inst {
                        inst,
                        result_idx: 0,
                        ty: phi.ty,
                    });
                    func.dfg.attach_results(inst, &[res]);
                    func.layout.append_inst(inst, copy_header);
                    vmap.insert(phi.result, res);
                }
            }
        } else {
            let prev_back = &plan.iterations[iter_idx - 1].exec_back_preds;
            let prev_vmap = &value_maps[iter_idx - 1];
            let prev_bmap = &block_maps[iter_idx - 1];
            if prev_back.len() == 1 {
                let pred = prev_back[0];
                for phi in &plan.header_phis {
                    let orig_in = phi.incoming[&pred];
                    let mapped = prev_vmap.get(&orig_in).copied().unwrap_or(orig_in);
                    vmap.insert(phi.result, mapped);
                }
            } else {
                for phi in &plan.header_phis {
                    let args: SmallVec<[(ValueId, BlockId); 4]> = prev_back
                        .iter()
                        .map(|&pred| {
                            let orig_in = phi.incoming[&pred];
                            let mapped = prev_vmap.get(&orig_in).copied().unwrap_or(orig_in);
                            (mapped, prev_bmap[&pred])
                        })
                        .collect();
                    let new_phi = func.dfg.make_phi(args.into_iter().collect());
                    let inst = func.dfg.make_inst(new_phi);
                    let res = func.dfg.make_value(Value::Inst {
                        inst,
                        result_idx: 0,
                        ty: phi.ty,
                    });
                    func.dfg.attach_results(inst, &[res]);
                    func.layout.append_inst(inst, copy_header);
                    vmap.insert(phi.result, res);
                }
            }
        }

        // 2b. Pre-create empty placeholder phis for non-header executable blocks.
        let mut pending_phis: Vec<(BlockId, BlockId, InstId, InstId)> = Vec::new();
        for &orig in &plan.loop_blocks {
            if orig == header || !sim.exec_blocks.contains(&orig) {
                continue;
            }
            let copy = block_maps[iter_idx][&orig];
            let orig_phis: Vec<InstId> = iter_phis_in_block(func, orig).collect();
            for orig_phi in orig_phis {
                let old_res = func.dfg.inst_result(orig_phi).expect("phi has result");
                let ty = func.dfg.value_ty(old_res);
                let new_phi = func.dfg.make_phi(PhiArgs::new());
                let new_phi_inst = func.dfg.make_inst(new_phi);
                let new_res = func.dfg.make_value(Value::Inst {
                    inst: new_phi_inst,
                    result_idx: 0,
                    ty,
                });
                func.dfg.attach_results(new_phi_inst, &[new_res]);
                func.layout.append_inst(new_phi_inst, copy);
                vmap.insert(old_res, new_res);
                pending_phis.push((orig, copy, orig_phi, new_phi_inst));
            }
        }

        // Helper to map an original branch destination for iteration `iter_idx`.
        let next_header = block_maps
            .get(iter_idx + 1)
            .map(|next| next[&header])
            .or_else(|| pair_latch.map(|_| block_maps[0][&header]));

        // 2c. Clone instructions and terminators in loop RPO order.
        for &orig in &plan.loop_blocks {
            if !sim.exec_blocks.contains(&orig) {
                continue;
            }
            let copy = block_maps[iter_idx][&orig];
            let orig_term = func
                .layout
                .last_inst_of(orig)
                .expect("loop block terminated");
            let body_insts: Vec<InstId> = func
                .layout
                .iter_inst(orig)
                .filter(|&inst| !func.dfg.is_phi(inst) && inst != orig_term)
                .collect();

            // Place a temporary terminator so `clone_inst_before` can insert before it.
            let sentinel = func
                .dfg
                .make_inst(Unreachable::new_unchecked(func.inst_set()));
            func.layout.append_inst(sentinel, copy);

            for inst in body_insts {
                let results: SmallVec<[ValueId; 2]> =
                    func.dfg.inst_results(inst).iter().copied().collect();
                let folds_away = !results.is_empty()
                    && func.dfg.has_value_semantics(inst)
                    && !func.dfg.is_call(inst)
                    && results.iter().all(|r| sim.const_vals.contains_key(r));
                if folds_away {
                    for res in results {
                        let imm = sim.const_vals[&res];
                        let imm_val = func.dfg.make_imm_value(imm);
                        vmap.insert(res, imm_val);
                    }
                    continue;
                }
                clone_inst_before(func, inst, sentinel, &mut vmap);
            }

            let map_dest = |dest: BlockId| -> BlockId {
                if dest == header {
                    next_header.expect("back edge taken on non-final iteration")
                } else if plan.loop_set.contains(&dest) {
                    block_maps[iter_idx][&dest]
                } else {
                    dest
                }
            };

            let folded = match pair_latch {
                Some(latch) if orig == latch && iter_idx == 0 => Some(Some(header)),
                Some(_) => None,
                None => folded_branch_dest(func, orig_term, &sim.const_vals),
            };
            if let Some(folded_dest) = folded {
                match folded_dest {
                    Some(orig_dest) => {
                        let target = map_dest(orig_dest);
                        let attribution = func.inst_attribution(orig_term);
                        let jump = Jump::new_unchecked(func.inst_set(), target);
                        func.dfg.replace_inst(sentinel, Box::new(jump));
                        func.apply_inst_attribution(sentinel, &attribution);
                    }
                    None => {
                        // Unmatched BrTable without default: leave `unreachable`.
                    }
                }
            } else {
                let mut cloned_term = func.dfg.clone_inst(orig_term);
                cloned_term.for_each_value_mut(&mut |val| {
                    if let Some(&mapped) = vmap.get(val) {
                        *val = mapped;
                    }
                });
                let attribution = func.inst_attribution(orig_term);
                func.dfg.replace_inst(sentinel, cloned_term);
                func.apply_inst_attribution(sentinel, &attribution);

                if let Some(bi) = func.dfg.branch_info(sentinel) {
                    let dests = bi.dests();
                    for (edge_idx, orig_dest) in dests.into_iter().enumerate() {
                        let target = map_dest(orig_dest);
                        if target != orig_dest {
                            func.dfg
                                .rewrite_branch_edge_dest(sentinel, edge_idx, target);
                        }
                    }
                }
            }
        }

        // 2d. Populate placeholder phis for non-header blocks using live cloned edges.
        let mut live_in_copy: FxHashSet<(BlockId, BlockId)> = FxHashSet::default();
        for &orig in &plan.loop_blocks {
            if !sim.exec_blocks.contains(&orig) {
                continue;
            }
            let copy = block_maps[iter_idx][&orig];
            if let Some(term) = func.layout.last_inst_of(copy)
                && let Some(bi) = func.dfg.branch_info(term)
            {
                for dest in bi.dests() {
                    live_in_copy.insert((copy, dest));
                }
            }
        }

        for (_orig_block, copy_block, orig_phi, new_phi_inst) in pending_phis {
            let orig_args: SmallVec<[(ValueId, BlockId); 4]> = func
                .dfg
                .cast_phi(orig_phi)
                .expect("phi")
                .args()
                .iter()
                .copied()
                .collect();
            let mut new_args = Vec::new();
            for (orig_val, orig_pred) in orig_args {
                let Some(&copy_pred) = block_maps[iter_idx].get(&orig_pred) else {
                    continue;
                };
                if live_in_copy.contains(&(copy_pred, copy_block)) {
                    let mapped = vmap.get(&orig_val).copied().unwrap_or(orig_val);
                    new_args.push((mapped, copy_pred));
                }
            }
            for (val, pred) in new_args {
                func.dfg.append_phi_arg(new_phi_inst, val, pred);
            }
        }

        value_maps.push(vmap);
    }

    if let Some(latch) = pair_latch {
        // Close the loop only after all second-copy definitions exist.
        for phi in &plan.header_phis {
            let inst = func
                .dfg
                .value_inst(value_maps[0][&phi.result])
                .expect("header phi");
            let arg = phi.incoming[&latch];
            let value = value_maps[1].get(&arg).copied().unwrap_or(arg);
            func.dfg.append_phi_arg(inst, value, block_maps[1][&latch]);
        }
    }

    // 3. Rewire all entry predecessors from `header` to `copy_0[header]`.
    let first_header = block_maps[0][&header];
    for &pred in &plan.entry_preds {
        let term = func
            .layout
            .last_inst_of(pred)
            .expect("entry pred terminated");
        func.dfg
            .rewrite_branch_edges_to_block(term, header, first_header);
    }

    // 4. Update existing phis in all exit blocks for edges coming from `L`.
    let mut copy_exits_to: FxHashMap<(usize, BlockId, BlockId), bool> = FxHashMap::default();
    for (iter_idx, bmap) in block_maps.iter().enumerate() {
        for (&orig, &copy) in bmap {
            if let Some(term) = func.layout.last_inst_of(copy)
                && let Some(bi) = func.dfg.branch_info(term)
            {
                for dest in bi.dests() {
                    if !plan.loop_set.contains(&dest) {
                        copy_exits_to.insert((iter_idx, orig, dest), true);
                    }
                }
            }
        }
    }

    for &exit in &plan.exit_blocks {
        let exit_phis: Vec<InstId> = iter_phis_in_block(func, exit).collect();
        for phi_inst in exit_phis {
            let orig_args: Vec<(ValueId, BlockId)> =
                func.dfg.cast_phi(phi_inst).expect("phi").args().to_vec();
            let mut new_args: PhiArgs = PhiArgs::with_capacity(orig_args.len());
            for (val, pred) in orig_args {
                if !plan.loop_set.contains(&pred) {
                    new_args.push((val, pred));
                    continue;
                }
                for (iter_idx, bmap) in block_maps.iter().enumerate() {
                    if copy_exits_to.contains_key(&(iter_idx, pred, exit)) {
                        let copy_pred = bmap[&pred];
                        let mapped = value_maps[iter_idx].get(&val).copied().unwrap_or(val);
                        new_args.push((mapped, copy_pred));
                    }
                }
            }
            func.dfg.edit_phi(phi_inst, |phi| {
                *phi.args_mut() = new_args;
            });
        }
    }

    // 5. Repair remaining external uses of loop-defined values with `SsaBuilder`
    //    over the new reachable CFG (which excludes original `loop_blocks`).
    let mut new_cfg = ControlFlowGraph::new();
    new_cfg.compute(func);
    let reachable = new_cfg.reachable_blocks();

    let mut ssa = SsaBuilder::new();
    for from in func.layout.iter_block().filter(|&b| reachable[b]) {
        let mut seen = SmallVec::<[BlockId; 4]>::new();
        for &to in new_cfg.succs_of(from) {
            if !seen.contains(&to) {
                seen.push(to);
                ssa.append_pred(to, from);
            }
        }
    }
    ssa.seal_all(func);

    // Map each loop-defined value to its defining original block.
    let mut def_block_of: Vec<(ValueId, BlockId)> = Vec::new();
    for &orig in &plan.loop_blocks {
        for inst in func.layout.iter_inst(orig) {
            for &res in func.dfg.inst_results(inst) {
                def_block_of.push((res, orig));
            }
        }
    }

    for (val, orig_def_block) in def_block_of {
        let users: Vec<InstId> = func
            .dfg
            .users(val)
            .copied()
            .filter(|&user| {
                func.layout.is_inst_inserted(user) && {
                    let ub = func.layout.inst_block(user);
                    reachable[ub]
                }
            })
            .collect();
        if users.is_empty() {
            continue;
        }

        let var = ssa.declare_var(func.dfg.value_ty(val));
        for (iter_idx, bmap) in block_maps.iter().enumerate() {
            if let Some(&copy_def_block) = bmap.get(&orig_def_block)
                && reachable[copy_def_block]
                && let Some(&mapped_val) = value_maps[iter_idx].get(&val)
            {
                ssa.def_var(var, mapped_val, copy_def_block);
            }
        }

        for user in users {
            if func.dfg.is_phi(user) {
                let froms: SmallVec<[BlockId; 4]> = func
                    .dfg
                    .cast_phi(user)
                    .expect("phi")
                    .args()
                    .iter()
                    .filter(|&&(input, from)| input == val && reachable[from])
                    .map(|&(_, from)| from)
                    .collect();
                for from in froms {
                    let reaching = ssa.use_var(func, var, from);
                    func.dfg.edit_phi(user, |phi| {
                        for (input, at) in phi.args_mut() {
                            if *input == val && *at == from {
                                *input = reaching;
                            }
                        }
                    });
                }
            } else {
                let ub = func.layout.inst_block(user);
                let reaching = ssa.use_var(func, var, ub);
                let mut cloned = func.dfg.clone_inst(user);
                cloned.for_each_value_mut(&mut |op| {
                    if *op == val {
                        *op = reaching;
                    }
                });
                func.dfg.replace_inst(user, cloned);
            }
        }
    }

    // 6. Delete all unreachable blocks (original loop blocks + dead exits).
    let unreachable: Vec<BlockId> = func
        .layout
        .iter_block()
        .filter(|&b| !reachable[b])
        .collect();
    if !unreachable.is_empty() {
        let mut editor = CfgEditor::new(func);
        editor.delete_blocks_unreachable(&unreachable);
    }

    // 7. Simplify trivial 1-pred phis left in cloned blocks and exit blocks.
    let mut simplify_blocks: SecondaryMap<BlockId, bool> = SecondaryMap::default();
    let mut to_simplify = Vec::new();
    for bmap in &block_maps {
        for &orig in &plan.loop_blocks {
            if let Some(&copy) = bmap.get(&orig)
                && func.layout.is_block_inserted(copy)
                && !simplify_blocks[copy]
            {
                simplify_blocks[copy] = true;
                to_simplify.push(copy);
            }
        }
    }
    for &exit in &plan.exit_blocks {
        if func.layout.is_block_inserted(exit) && !simplify_blocks[exit] {
            simplify_blocks[exit] = true;
            to_simplify.push(exit);
        }
    }
    for block in to_simplify {
        simplify_trivial_phis_in_block(func, block);
    }
}
