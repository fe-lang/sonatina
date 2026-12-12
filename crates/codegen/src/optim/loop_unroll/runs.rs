//! `EvmCostPolicy`-driven automatic generalized loop unrolling.
//!
//! Uses `plan_general` / `unroll_general` together with `optim::evm_cost` and
//! interprocedural `FuncFreqMap` to unroll constant-trip natural loops whenever
//! profitable under [`EvmCostPolicy`] while respecting per-section runtime byte
//! budgets.

use std::cmp::Ordering;

use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;
use sonatina_ir::{
    BlockId, ControlFlowGraph, Function, Immediate, InstId, Module, ValueId,
    inst::control_flow::{BranchKind, Jump},
    module::{FuncHints, FuncRef},
};
use tracing::debug;

use super::{
    MAX_GENERAL_FUNC_INSTS, MAX_GENERAL_TRIPS, MAX_GENERAL_UNROLLED_INSTS,
    general::{GeneralPlan, SimIter, folded_branch_dest, plan_general, unroll_general},
};
use crate::{
    domtree::DomTree,
    isa::evm::{
        COLD_FUNC_MAX_RUNTIME_RUNS, COLD_FUNC_RUNS_DIVISOR, EvmCostPolicy, RunsTarget,
        breakeven_runs,
    },
    loop_analysis::{Loop, LoopTree},
    optim::{
        cfg_cleanup::CfgCleanup,
        evm_cost::{
            BR_BYTES, BR_GAS, DYNAMIC_ENCLOSING_LOOP_TRIPS, FREQ_SCALE, FuncFreqMap, JUMP_BYTES,
            JUMP_GAS, JUMPDEST_BYTES, JUMPDEST_GAS, MAX_FREQ_MULTIPLIER, STACK_DUP_GAS,
            apply_growth_margin, base_block_freq_x1024, blocks_reaching_normal_exit,
            collect_runtime_sections, estimate_function_bytes, immediate_cost, ir_inst_cost,
            is_trap_exit_block, terminator_bytes,
        },
        sccp::SccpSolver,
    },
};

/// Hard iteration cap for cost-policy-driven loop unrolling.
pub const MAX_AUTO_RUNS_TRIPS: usize = MAX_GENERAL_TRIPS;

/// Maximum automatic cost-model unrolling selections in one module pass.
const MAX_RUNS_UNROLL_STEPS: usize = 64;

/// Runtime byte budget enforced per runtime section during cost-policy loop
/// unrolling, supporting per-section overrides for Tier 2 calibration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RuntimeSizeBudget {
    pub default_bytes: usize,
    pub per_section: FxHashMap<String, usize>,
}

impl RuntimeSizeBudget {
    pub fn uniform(bytes: usize) -> Self {
        Self {
            default_bytes: bytes,
            per_section: FxHashMap::default(),
        }
    }

    pub fn budget_for(&self, section_name: &str) -> usize {
        self.per_section
            .get(section_name)
            .copied()
            .unwrap_or(self.default_bytes)
    }
}

/// Per-runtime-section statistics reported by [`run_loop_unroll_for_policy`].
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct SectionUnrollStats {
    pub est_bytes: usize,
    pub unrolled_loops: usize,
}

/// Summary returned by [`run_loop_unroll_for_policy`] for calibration and
/// Tier 2 EIP-170 recovery decisions.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct LoopUnrollPolicyStats {
    pub changed: bool,
    pub unrolled_loops: usize,
    pub max_section_est_bytes: usize,
    pub sections: FxHashMap<String, SectionUnrollStats>,
}

/// Estimated EVM bytecode and runtime gas impact of unrolling one loop.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct UnrollCostEstimate {
    /// Effective body executions per loop entry.
    pub trips: usize,
    /// Estimated entries into this loop per contract execution, scaled by `FREQ_SCALE` (1024 = 1.0).
    pub freq_x1024: u64,
    /// Estimated static runtime bytes of the rolled loop.
    pub rolled_bytes: u64,
    /// Estimated static runtime bytes of the unrolled loop.
    pub unrolled_bytes: u64,
    /// Unmargined `unrolled_bytes - rolled_bytes`.
    pub raw_bytes_added: i64,
    /// Conservative runtime byte delta after applying the positive growth margin.
    pub bytes_added: i64,
    /// Estimated runtime gas saved for one entry into the loop.
    pub gas_saved_per_entry: i64,
    /// Estimated runtime gas saved per contract execution (`gas_saved_per_entry * freq`).
    pub gas_saved_total: i64,
    /// Exact fixed-point `gas_saved_per_entry * freq_x1024` (before dividing by `FREQ_SCALE`).
    pub gas_saved_total_x1024: i128,
}

struct RunsCandidate {
    header: BlockId,
    plan: GeneralPlan,
    estimate: UnrollCostEstimate,
}

fn inst_folds_away(
    func: &Function,
    inst: InstId,
    const_vals: &FxHashMap<ValueId, Immediate>,
) -> bool {
    let results = func.dfg.inst_results(inst);
    !results.is_empty()
        && func.dfg.has_value_semantics(inst)
        && !func.dfg.is_call(inst)
        && results.iter().all(|r| const_vals.contains_key(r))
}

fn effective_trip_count(plan: &GeneralPlan) -> usize {
    let n = plan.iterations.len();
    if plan.loop_blocks.len() > 1
        && plan
            .iterations
            .last()
            .is_some_and(|last| last.exec_blocks.len() == 1 && last.exec_back_preds.is_empty())
    {
        n.saturating_sub(1)
    } else {
        n
    }
}

fn header_entry_needs_jumpdest(func: &Function, entry_preds: &[BlockId], header: BlockId) -> bool {
    if entry_preds.len() != 1 {
        return true;
    }
    let pred = entry_preds[0];
    let Some(term) = func.layout.last_inst_of(pred) else {
        return true;
    };
    func.dfg
        .downcast::<&Jump>(term)
        .is_none_or(|jump| *jump.dest() != header)
}

fn iter_back_edge_is_straight_line(func: &Function, prev: &SimIter, header: BlockId) -> bool {
    if prev.exec_back_preds.len() != 1 {
        return false;
    }
    let bp = prev.exec_back_preds[0];
    let Some(term) = func.layout.last_inst_of(bp) else {
        return false;
    };
    if let Some(Some(dest)) = folded_branch_dest(func, term, &prev.const_vals) {
        return dest == header;
    }
    func.dfg
        .downcast::<&Jump>(term)
        .is_some_and(|jump| *jump.dest() == header)
}

/// Computes per-block execution probabilities within one simulated iteration
/// given `entry_prob` (scaled by `FREQ_SCALE`) of reaching the header on this
/// iteration, and returns `(block_probs, next_iter_entry_prob)` where
/// `next_iter_entry_prob` is the accumulated probability of taking a back-edge
/// into the next iteration.
fn compute_iter_block_probs(
    func: &Function,
    plan: &GeneralPlan,
    sim: &SimIter,
    entry_prob: u64,
) -> (FxHashMap<BlockId, u64>, u64) {
    let mut probs: FxHashMap<BlockId, u64> = FxHashMap::default();
    if entry_prob == 0 {
        return (probs, 0);
    }
    probs.insert(plan.header, entry_prob);
    let mut back_edge_prob = 0u64;

    for &block in &plan.loop_blocks {
        if !sim.exec_blocks.contains(&block) {
            continue;
        }
        let p = probs.get(&block).copied().unwrap_or(0);
        if p == 0 {
            continue;
        }
        let Some(term) = func.layout.last_inst_of(block) else {
            continue;
        };
        let mut add_edge = |dest: BlockId, share: u64| {
            if dest == plan.header {
                back_edge_prob = back_edge_prob.saturating_add(share).min(entry_prob);
            } else if plan.loop_set.contains(&dest) {
                let entry = probs.entry(dest).or_insert(0);
                *entry = entry.saturating_add(share).min(entry_prob);
            }
        };
        if let Some(folded) = folded_branch_dest(func, term, &sim.const_vals) {
            if let Some(dest) = folded {
                add_edge(dest, p);
            }
            continue;
        }
        let Some(bi) = func.dfg.branch_info(term) else {
            continue;
        };
        match bi.branch_kind() {
            BranchKind::Jump(jump) => {
                add_edge(*jump.dest(), p);
            }
            BranchKind::Br(br) => {
                let (nz, z) = (*br.nz_dest(), *br.z_dest());
                let nz_trap = is_trap_exit_block(func, nz);
                let z_trap = is_trap_exit_block(func, z);
                if nz == z {
                    add_edge(nz, p);
                } else if nz_trap && !z_trap {
                    add_edge(z, p);
                } else if z_trap && !nz_trap {
                    add_edge(nz, p);
                } else {
                    let half = p / 2;
                    add_edge(nz, half);
                    add_edge(z, half);
                }
            }
            BranchKind::BrTable(table) => {
                let mut targets: SmallVec<[BlockId; 8]> = SmallVec::new();
                for &(_, dest) in table.table() {
                    if !is_trap_exit_block(func, dest) && !targets.contains(&dest) {
                        targets.push(dest);
                    }
                }
                if let Some(default) = *table.default()
                    && !is_trap_exit_block(func, default)
                    && !targets.contains(&default)
                {
                    targets.push(default);
                }
                if !targets.is_empty() {
                    let share = p / targets.len() as u64;
                    for dest in targets {
                        add_edge(dest, share);
                    }
                }
            }
        }
    }

    (probs, back_edge_prob)
}

fn estimate_rolled_loop_bytes(
    func: &Function,
    cfg: &ControlFlowGraph,
    plan: &GeneralPlan,
    runs_target: RunsTarget,
) -> u64 {
    let mut bytes = 0u64;
    let mut seen_fallthrough_target: FxHashSet<BlockId> = FxHashSet::default();

    for &block in &plan.loop_blocks {
        let needs_jd = if block == plan.header {
            true
        } else {
            let mut preds = cfg.preds_of(block);
            let first = preds.next().copied();
            preds.next().is_some()
                || first.is_none_or(|pred| {
                    func.layout
                        .last_inst_of(pred)
                        .and_then(|t| func.dfg.downcast::<&Jump>(t))
                        .is_none_or(|j| *j.dest() != block)
                })
        };
        if needs_jd {
            bytes += JUMPDEST_BYTES;
        }

        let term = func.layout.last_inst_of(block);
        for inst in func.layout.iter_inst(block) {
            if func.dfg.is_phi(inst) || Some(inst) == term {
                continue;
            }
            bytes += ir_inst_cost(func, inst, None, runs_target).bytes;
        }

        if let Some(term) = term {
            if let Some(bi) = func.dfg.branch_info(term) {
                match bi.branch_kind() {
                    BranchKind::Jump(jump) => {
                        let dest = *jump.dest();
                        if dest == plan.header
                            || !plan.loop_set.contains(&dest)
                            || !seen_fallthrough_target.insert(dest)
                        {
                            bytes += JUMP_BYTES;
                        }
                    }
                    BranchKind::Br(_) => {
                        bytes += BR_BYTES;
                    }
                    BranchKind::BrTable(_) => {
                        bytes += terminator_bytes(func, term, None, None, runs_target);
                    }
                }
            } else {
                bytes += ir_inst_cost(func, term, None, runs_target).bytes;
            }
        }
    }

    bytes
}

fn estimate_unrolled_loop_bytes_and_gas(
    func: &Function,
    plan: &GeneralPlan,
    runs_target: RunsTarget,
) -> (u64, i64) {
    let mut unrolled_bytes = 0u64;
    let mut gas_saved_x1024 = 0i128;
    let num_iters = plan.iterations.len();
    let entry_jd = header_entry_needs_jumpdest(func, &plan.entry_preds, plan.header);
    let mut survive_prob = FREQ_SCALE;

    for (iter_idx, sim) in plan.iterations.iter().enumerate() {
        let is_last_iter = iter_idx + 1 == num_iters;
        let (probs, next_survive_prob) = compute_iter_block_probs(func, plan, sim, survive_prob);

        // Header JUMPDEST analysis for iteration `iter_idx`.
        let header_needs_jd = if iter_idx == 0 {
            entry_jd
        } else {
            !iter_back_edge_is_straight_line(func, &plan.iterations[iter_idx - 1], plan.header)
        };
        if header_needs_jd {
            unrolled_bytes += JUMPDEST_BYTES;
        } else if survive_prob > 0 {
            // Rolled code always had a JUMPDEST at `header`, weighted by the
            // survival probability of reaching this iteration.
            gas_saved_x1024 += i128::from(JUMPDEST_GAS) * i128::from(survive_prob);
        }

        // Precompute live in-iteration predecessors and branch targets.
        let mut in_iter_preds: FxHashMap<BlockId, usize> = FxHashMap::default();
        let mut has_br_pred: FxHashSet<BlockId> = FxHashSet::default();
        for &block in &plan.loop_blocks {
            if !sim.exec_blocks.contains(&block) {
                continue;
            }
            let Some(term) = func.layout.last_inst_of(block) else {
                continue;
            };
            if let Some(folded) = folded_branch_dest(func, term, &sim.const_vals) {
                if let Some(dest) = folded
                    && dest != plan.header
                    && plan.loop_set.contains(&dest)
                {
                    *in_iter_preds.entry(dest).or_insert(0) += 1;
                }
                continue;
            }
            if let Some(bi) = func.dfg.branch_info(term) {
                let is_branch = !matches!(bi.branch_kind(), BranchKind::Jump(_));
                for dest in bi.dests() {
                    if dest != plan.header && plan.loop_set.contains(&dest) {
                        *in_iter_preds.entry(dest).or_insert(0) += 1;
                        if is_branch {
                            has_br_pred.insert(dest);
                        }
                    }
                }
            }
        }

        let mut seen_fallthrough_target: FxHashSet<BlockId> = FxHashSet::default();
        let mut seen_back_fallthrough = false;

        for &block in &plan.loop_blocks {
            if !sim.exec_blocks.contains(&block) {
                continue;
            }
            let w = i128::from(probs.get(&block).copied().unwrap_or(0));

            if block != plan.header {
                let preds = in_iter_preds.get(&block).copied().unwrap_or(0);
                if preds > 1 || has_br_pred.contains(&block) {
                    unrolled_bytes += JUMPDEST_BYTES;
                }
            }

            let term = func.layout.last_inst_of(block);
            for inst in func.layout.iter_inst(block) {
                if func.dfg.is_phi(inst) || Some(inst) == term {
                    continue;
                }
                if inst_folds_away(func, inst, &sim.const_vals) {
                    if w > 0 {
                        let rolled_gas =
                            i128::from(ir_inst_cost(func, inst, None, runs_target).gas);
                        gas_saved_x1024 += rolled_gas * w;
                    }
                } else {
                    unrolled_bytes +=
                        ir_inst_cost(func, inst, Some(&sim.const_vals), runs_target).bytes;
                    if w > 0 {
                        // Account for operands that newly became constants in this iteration.
                        let mut delta_op_gas = 0i128;
                        func.dfg.inst(inst).for_each_value(&mut |val| {
                            if func.dfg.value_const_imm(val).is_none()
                                && let Some(&imm) = sim.const_vals.get(&val)
                            {
                                let rolled_op_gas = if func.dfg.users_num(val) > 1 {
                                    i128::from(STACK_DUP_GAS)
                                } else {
                                    0
                                };
                                let unrolled_op_gas =
                                    i128::from(immediate_cost(imm, runs_target).gas);
                                delta_op_gas += rolled_op_gas - unrolled_op_gas;
                            }
                        });
                        gas_saved_x1024 += delta_op_gas * w;
                    }
                }
            }

            let Some(term) = term else {
                continue;
            };
            if let Some(folded) = folded_branch_dest(func, term, &sim.const_vals) {
                let rolled_term_gas = match func.dfg.branch_info(term).map(|b| b.branch_kind()) {
                    Some(BranchKind::BrTable(_)) => 19i128,
                    _ => i128::from(BR_GAS),
                };
                match folded {
                    Some(dest) if dest == plan.header => {
                        let needs_jump = sim.exec_back_preds.len() > 1 && seen_back_fallthrough;
                        seen_back_fallthrough = true;
                        if needs_jump {
                            unrolled_bytes += JUMP_BYTES;
                            gas_saved_x1024 += (rolled_term_gas - i128::from(JUMP_GAS)) * w;
                        } else {
                            gas_saved_x1024 += rolled_term_gas * w;
                        }
                    }
                    Some(dest) if plan.loop_set.contains(&dest) => {
                        if seen_fallthrough_target.insert(dest) {
                            gas_saved_x1024 += rolled_term_gas * w;
                        } else {
                            unrolled_bytes += JUMP_BYTES;
                            gas_saved_x1024 += (rolled_term_gas - i128::from(JUMP_GAS)) * w;
                        }
                    }
                    Some(_) => {
                        if is_last_iter {
                            gas_saved_x1024 += rolled_term_gas * w;
                        } else {
                            unrolled_bytes += JUMP_BYTES;
                            gas_saved_x1024 += (rolled_term_gas - i128::from(JUMP_GAS)) * w;
                        }
                    }
                    None => {
                        unrolled_bytes += 1;
                    }
                }
                continue;
            }

            if let Some(bi) = func.dfg.branch_info(term) {
                match bi.branch_kind() {
                    BranchKind::Jump(jump) => {
                        let dest = *jump.dest();
                        if dest == plan.header {
                            let needs_jump = sim.exec_back_preds.len() > 1 && seen_back_fallthrough;
                            seen_back_fallthrough = true;
                            if needs_jump {
                                unrolled_bytes += JUMP_BYTES;
                            } else {
                                gas_saved_x1024 += i128::from(JUMP_GAS) * w;
                            }
                        } else if plan.loop_set.contains(&dest) {
                            if !seen_fallthrough_target.insert(dest) {
                                unrolled_bytes += JUMP_BYTES;
                            }
                        } else if !is_last_iter {
                            unrolled_bytes += JUMP_BYTES;
                        }
                    }
                    BranchKind::Br(_) => {
                        unrolled_bytes += BR_BYTES;
                    }
                    BranchKind::BrTable(_) => {
                        unrolled_bytes +=
                            terminator_bytes(func, term, None, Some(&sim.const_vals), runs_target);
                    }
                }
            } else {
                unrolled_bytes +=
                    ir_inst_cost(func, term, Some(&sim.const_vals), runs_target).bytes;
            }
        }

        survive_prob = next_survive_prob;
    }

    let gas_saved_per_entry = i64::try_from(gas_saved_x1024 / i128::from(FREQ_SCALE)).unwrap_or(
        if gas_saved_x1024 >= 0 {
            i64::MAX
        } else {
            i64::MIN
        },
    );
    (unrolled_bytes, gas_saved_per_entry)
}

fn estimate_enclosing_loop_freq_x1024(
    func: &Function,
    cfg: &ControlFlowGraph,
    domtree: &DomTree,
    lpt: &LoopTree,
    lp: Loop,
    base_freq_x1024: u64,
    outer_trip_cache: &mut FxHashMap<BlockId, Option<usize>>,
) -> u64 {
    if base_freq_x1024 == 0 {
        return 0;
    }
    let max_freq = FREQ_SCALE.saturating_mul(MAX_FREQ_MULTIPLIER);
    let mut freq = base_freq_x1024;
    let mut parent = lpt.parent_loop(lp);
    while let Some(outer) = parent {
        let outer_header = lpt.loop_header(outer);
        let outer_trips = *outer_trip_cache.entry(outer_header).or_insert_with(|| {
            plan_general(
                func,
                cfg,
                domtree,
                lpt,
                outer,
                MAX_AUTO_RUNS_TRIPS,
                MAX_GENERAL_UNROLLED_INSTS,
                MAX_GENERAL_FUNC_INSTS,
            )
            .ok()
            .map(|p| effective_trip_count(&p))
        });
        let mult = match outer_trips {
            Some(trips) => (trips as u64).max(1),
            None => DYNAMIC_ENCLOSING_LOOP_TRIPS,
        };
        freq = freq.saturating_mul(mult).min(max_freq);
        parent = lpt.parent_loop(outer);
    }
    freq
}

#[allow(clippy::too_many_arguments)]
fn estimate_unroll_cost(
    func: &Function,
    cfg: &ControlFlowGraph,
    domtree: &DomTree,
    lpt: &LoopTree,
    lp: Loop,
    plan: &GeneralPlan,
    func_entry_freq_x1024: u64,
    normal_exits: &FxHashSet<BlockId>,
    outer_trip_cache: &mut FxHashMap<BlockId, Option<usize>>,
    runs_target: RunsTarget,
) -> UnrollCostEstimate {
    let trips = effective_trip_count(plan);
    let rolled_bytes = estimate_rolled_loop_bytes(func, cfg, plan, runs_target);
    let (unrolled_bytes, gas_saved_per_entry) =
        estimate_unrolled_loop_bytes_and_gas(func, plan, runs_target);
    let raw_bytes_added = (unrolled_bytes as i128 - rolled_bytes as i128)
        .clamp(i128::from(i64::MIN), i128::from(i64::MAX)) as i64;
    let bytes_added = apply_growth_margin(raw_bytes_added);

    let base_freq = base_block_freq_x1024(
        func,
        cfg,
        domtree,
        normal_exits,
        plan.header,
        func_entry_freq_x1024,
    );
    let freq_x1024 = estimate_enclosing_loop_freq_x1024(
        func,
        cfg,
        domtree,
        lpt,
        lp,
        base_freq,
        outer_trip_cache,
    );
    let gas_saved_total_x1024 = i128::from(gas_saved_per_entry) * i128::from(freq_x1024);
    let gas_saved_total = (gas_saved_total_x1024 / i128::from(FREQ_SCALE))
        .clamp(i128::from(i64::MIN), i128::from(i64::MAX)) as i64;

    UnrollCostEstimate {
        trips,
        freq_x1024,
        rolled_bytes,
        unrolled_bytes,
        raw_bytes_added,
        bytes_added,
        gas_saved_per_entry,
        gas_saved_total,
        gas_saved_total_x1024,
    }
}

fn collect_runs_candidates(
    func: &Function,
    func_entry_freq_x1024: u64,
    runs_target: RunsTarget,
) -> Vec<RunsCandidate> {
    if func.layout.entry_block().is_none() {
        return Vec::new();
    }
    let mut cfg = ControlFlowGraph::new();
    let mut domtree = DomTree::new();
    let mut lpt = LoopTree::new();
    cfg.compute(func);
    domtree.compute(&cfg);
    lpt.compute(&cfg, &domtree);

    let normal_exits = blocks_reaching_normal_exit(func, &cfg);
    let mut outer_trip_cache: FxHashMap<BlockId, Option<usize>> = FxHashMap::default();
    let mut candidates = Vec::new();

    for lp in lpt.loops().rev() {
        let header = lpt.loop_header(lp);
        if func.loop_unroll_hint(header) == sonatina_ir::LoopUnrollHint::Never {
            continue;
        }
        let Ok(plan) = plan_general(
            func,
            &cfg,
            &domtree,
            &lpt,
            lp,
            MAX_AUTO_RUNS_TRIPS,
            MAX_GENERAL_UNROLLED_INSTS,
            MAX_GENERAL_FUNC_INSTS,
        ) else {
            continue;
        };
        outer_trip_cache.insert(header, Some(effective_trip_count(&plan)));
        let estimate = estimate_unroll_cost(
            func,
            &cfg,
            &domtree,
            &lpt,
            lp,
            &plan,
            func_entry_freq_x1024,
            &normal_exits,
            &mut outer_trip_cache,
            runs_target,
        );
        candidates.push(RunsCandidate {
            header,
            plan,
            estimate,
        });
    }

    candidates
}

#[cfg(test)]
pub(crate) fn estimate_loop_unroll_costs(
    func: &Function,
    func_hints: FuncHints,
) -> Vec<(BlockId, UnrollCostEstimate)> {
    let entry_freq = if func_hints.contains(FuncHints::COLD) {
        (FREQ_SCALE / COLD_FUNC_RUNS_DIVISOR).max(1)
    } else {
        FREQ_SCALE
    };
    collect_runs_candidates(func, entry_freq, RunsTarget::Finite(200))
        .into_iter()
        .map(|c| (c.header, c.estimate))
        .collect()
}

/// Compares two profitable unrolling candidates; `Ordering::Greater` means `a`
/// should be selected before `b` (higher total gas saved per total deployed
/// byte added across all sections/copies).
fn compare_candidate_priority(
    a_est: UnrollCostEstimate,
    a_total_bytes_added: i64,
    a_key: (u32, u32),
    b_est: UnrollCostEstimate,
    b_total_bytes_added: i64,
    b_key: (u32, u32),
) -> Ordering {
    let a_non_growing = a_total_bytes_added <= 0;
    let b_non_growing = b_total_bytes_added <= 0;
    match (a_non_growing, b_non_growing) {
        (true, false) => Ordering::Greater,
        (false, true) => Ordering::Less,
        (true, true) => b_total_bytes_added
            .cmp(&a_total_bytes_added)
            .then_with(|| {
                a_est
                    .gas_saved_total_x1024
                    .cmp(&b_est.gas_saved_total_x1024)
            })
            .then_with(|| b_key.cmp(&a_key)),
        (false, false) => {
            let lhs = (a_est.gas_saved_total_x1024.max(0) as u128)
                .saturating_mul(b_total_bytes_added as u128);
            let rhs = (b_est.gas_saved_total_x1024.max(0) as u128)
                .saturating_mul(a_total_bytes_added as u128);
            lhs.cmp(&rhs)
                .then_with(|| b_total_bytes_added.cmp(&a_total_bytes_added))
                .then_with(|| b_key.cmp(&a_key))
        }
    }
}

fn post_unroll_local_cleanup(func: &mut Function) {
    CfgCleanup::new().run(func);
    let mut cfg = ControlFlowGraph::new();
    cfg.compute(func);
    SccpSolver::new().run(func, &mut cfg);
    CfgCleanup::new().run(func);
}

/// Runs [`EvmCostPolicy`]-driven loop unrolling across `module`, using
/// interprocedural call-graph frequencies and enforcing `runtime_size_budget`
/// jointly across all functions in each runtime section.
pub fn run_loop_unroll_for_policy(
    module: &Module,
    policy: EvmCostPolicy,
    runtime_size_budget: &RuntimeSizeBudget,
) -> LoopUnrollPolicyStats {
    let mut stats = LoopUnrollPolicyStats::default();

    let sections = collect_runtime_sections(module);
    if sections.is_empty() {
        return stats;
    }

    let freq_map = FuncFreqMap::compute(module, &sections);

    let mut func_to_sections: FxHashMap<FuncRef, SmallVec<[(usize, usize); 2]>> =
        FxHashMap::default();
    let mut runtime_funcs: Vec<FuncRef> = Vec::new();
    let mut seen_funcs: FxHashSet<FuncRef> = FxHashSet::default();
    let mut func_est_bytes: FxHashMap<FuncRef, usize> = FxHashMap::default();
    let mut section_est_bytes: Vec<usize> = Vec::with_capacity(sections.len());
    let mut section_unrolled_loops: Vec<usize> = vec![0; sections.len()];

    let mut add_func_to_section = |func_ref: FuncRef, sec_idx: usize| {
        let entries = func_to_sections.entry(func_ref).or_default();
        if let Some((_, count)) = entries.iter_mut().find(|(idx, _)| *idx == sec_idx) {
            *count += 1;
        } else {
            entries.push((sec_idx, 1));
        }
    };

    for (sec_idx, sec) in sections.iter().enumerate() {
        let mut sec_bytes = sec.data_bytes;
        for &func_ref in &sec.funcs {
            add_func_to_section(func_ref, sec_idx);
            let f_bytes = *func_est_bytes.entry(func_ref).or_insert_with(|| {
                let eff = policy.effective_runs_for_hints(module.ctx.func_hints(func_ref));
                module
                    .func_store
                    .view(func_ref, |f| estimate_function_bytes(f, eff))
            });
            sec_bytes = sec_bytes.saturating_add(f_bytes);
            if seen_funcs.insert(func_ref) {
                runtime_funcs.push(func_ref);
            }
        }
        for &func_ref in &sec.embedded_funcs {
            add_func_to_section(func_ref, sec_idx);
            let f_bytes = *func_est_bytes.entry(func_ref).or_insert_with(|| {
                let eff = policy.effective_runs_for_hints(module.ctx.func_hints(func_ref));
                module
                    .func_store
                    .view(func_ref, |f| estimate_function_bytes(f, eff))
            });
            sec_bytes = sec_bytes.saturating_add(f_bytes);
        }
        section_est_bytes.push(sec_bytes);
    }
    runtime_funcs.sort_unstable();

    let mut candidates_by_func: FxHashMap<FuncRef, Vec<RunsCandidate>> = FxHashMap::default();
    for &func_ref in &runtime_funcs {
        let hints = module.ctx.func_hints(func_ref);
        let eff_target = policy.effective_runs_for_hints(hints);
        let entry_freq = freq_map.get(func_ref);
        let cands = module.func_store.view(func_ref, |func| {
            collect_runs_candidates(func, entry_freq, eff_target)
        });
        candidates_by_func.insert(func_ref, cands);
    }

    for _step in 0..MAX_RUNS_UNROLL_STEPS {
        let mut best: Option<(FuncRef, usize, UnrollCostEstimate, i64, usize)> = None;

        for &func_ref in &runtime_funcs {
            let Some(cands) = candidates_by_func.get(&func_ref) else {
                continue;
            };
            let hints = module.ctx.func_hints(func_ref);
            // `freq_x1024` already incorporates `COLD_FUNC_RUNS_DIVISOR` (16x)
            // from `FuncFreqMap`. Under `RunsTarget::MaxRuntime`, cap cold
            // helpers to `COLD_FUNC_MAX_RUNTIME_RUNS` effective runs instead of
            // letting them expand unconditionally.
            let payoff_target = match policy.target_runs {
                RunsTarget::Finite(_) => policy.target_runs,
                RunsTarget::MaxRuntime if hints.contains(FuncHints::COLD) => {
                    RunsTarget::Finite(COLD_FUNC_MAX_RUNTIME_RUNS * COLD_FUNC_RUNS_DIVISOR)
                }
                RunsTarget::MaxRuntime => RunsTarget::MaxRuntime,
            };
            let sec_indices = &func_to_sections[&func_ref];
            let total_deployed_copies: usize = sec_indices
                .iter()
                .map(|&(_, count)| count)
                .sum::<usize>()
                .max(1);

            for (cand_idx, cand) in cands.iter().enumerate() {
                let est = cand.estimate;
                let total_bytes_added =
                    est.bytes_added.saturating_mul(total_deployed_copies as i64);
                if !payoff_target.pays_scaled(
                    est.gas_saved_total_x1024,
                    total_bytes_added,
                    i128::from(FREQ_SCALE),
                ) {
                    continue;
                }
                if est.bytes_added > 0 {
                    let added = est.bytes_added as usize;
                    let fits = sec_indices.iter().all(|&(sec_idx, count)| {
                        let sec_budget = runtime_size_budget.budget_for(&sections[sec_idx].name);
                        section_est_bytes[sec_idx].saturating_add(added.saturating_mul(count))
                            <= sec_budget
                    });
                    if !fits {
                        continue;
                    }
                }
                let replace = match best {
                    None => true,
                    Some((best_func, best_cand_idx, best_est, best_total_bytes_added, _)) => {
                        let best_header = candidates_by_func[&best_func][best_cand_idx].header;
                        compare_candidate_priority(
                            est,
                            total_bytes_added,
                            (func_ref.as_u32(), cand.header.0),
                            best_est,
                            best_total_bytes_added,
                            (best_func.as_u32(), best_header.0),
                        ) == Ordering::Greater
                    }
                };
                if replace {
                    best = Some((
                        func_ref,
                        cand_idx,
                        est,
                        total_bytes_added,
                        total_deployed_copies,
                    ));
                }
            }
        }

        let Some((func_ref, cand_idx, est, total_bytes_added, deployed_copies)) = best else {
            break;
        };

        let chosen = candidates_by_func
            .get_mut(&func_ref)
            .expect("chosen func present")
            .swap_remove(cand_idx);

        let func_name = module.ctx.func_sig(func_ref, |sig| sig.name().to_string());
        let old_bytes = func_est_bytes[&func_ref];
        let hints = module.ctx.func_hints(func_ref);
        let eff_target = policy.effective_runs_for_hints(hints);
        let new_bytes = module.func_store.modify(func_ref, |func| {
            unroll_general(func, &chosen.plan);
            post_unroll_local_cleanup(func);
            estimate_function_bytes(func, eff_target)
        });
        stats.changed = true;
        stats.unrolled_loops += 1;

        func_est_bytes.insert(func_ref, new_bytes);
        for &(sec_idx, count) in &func_to_sections[&func_ref] {
            section_est_bytes[sec_idx] = section_est_bytes[sec_idx]
                .saturating_sub(old_bytes.saturating_mul(count))
                .saturating_add(new_bytes.saturating_mul(count));
            section_unrolled_loops[sec_idx] += 1;
        }

        let break_even = breakeven_runs(est.gas_saved_total, total_bytes_added);
        debug!(
            target: "sonatina.optim.cost_policy",
            func = %func_name,
            block = chosen.header.0,
            trips = est.trips,
            freq_x1024 = est.freq_x1024,
            raw_bytes_added = est.raw_bytes_added,
            bytes_added = est.bytes_added,
            deployed_copies,
            total_bytes_added,
            gas_saved_per_entry = est.gas_saved_per_entry,
            gas_saved_total = est.gas_saved_total,
            breakeven_runs = ?break_even,
            target_runs = %policy.target_runs,
            old_func_bytes = old_bytes,
            new_func_bytes = new_bytes,
            default_budget = runtime_size_budget.default_bytes,
            "unrolled loop under EvmCostPolicy"
        );

        let entry_freq = freq_map.get(func_ref);
        let refreshed = module.func_store.view(func_ref, |func| {
            collect_runs_candidates(func, entry_freq, eff_target)
        });
        candidates_by_func.insert(func_ref, refreshed);
    }

    for (sec_idx, sec) in sections.iter().enumerate() {
        let sec_est = section_est_bytes[sec_idx];
        let sec_unrolls = section_unrolled_loops[sec_idx];
        debug!(
            target: "sonatina.optim.cost_policy",
            section = %sec.name,
            target_runs = %policy.target_runs,
            budget = runtime_size_budget.budget_for(&sec.name),
            est_bytes = sec_est,
            unrolled_loops = sec_unrolls,
            "cost-policy loop unroll section summary"
        );
        stats.sections.insert(
            sec.name.clone(),
            SectionUnrollStats {
                est_bytes: sec_est,
                unrolled_loops: sec_unrolls,
            },
        );
    }

    stats.max_section_est_bytes = section_est_bytes.into_iter().max().unwrap_or(0);
    stats
}
