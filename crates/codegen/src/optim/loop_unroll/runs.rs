//! Expected-runs EVM cost-model automatic loop unrolling.
//!
//! Uses `plan_general` / `unroll_general` together with `optim::evm_cost` to
//! unroll constant-trip natural loops whenever
//! `gas_saved_total * runs > 200 * bytes_added` while respecting per-section
//! EIP-170 bytecode budgets.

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
    loop_analysis::{Loop, LoopTree},
    optim::{
        cfg_cleanup::CfgCleanup,
        evm_cost::{
            BR_BYTES, BR_GAS, DYNAMIC_ENCLOSING_LOOP_TRIPS, FREQ_SCALE, JUMP_BYTES, JUMP_GAS,
            JUMPDEST_BYTES, JUMPDEST_GAS, MAX_FREQ_MULTIPLIER, STACK_DUP_GAS, apply_growth_margin,
            base_block_freq_x1024, blocks_reaching_normal_exit, breakeven_runs,
            collect_runtime_sections, estimate_function_bytes, immediate_cost, ir_inst_cost,
            is_trap_exit_block, pays_at_runs, terminator_bytes,
        },
        sccp::SccpSolver,
    },
};

/// Hard iteration cap for cost-model-driven (`--optimize-runs`) unrolling.
pub const MAX_AUTO_RUNS_TRIPS: usize = MAX_GENERAL_TRIPS;

/// Maximum automatic cost-model unrolling selections in one module pass.
const MAX_RUNS_UNROLL_STEPS: usize = 64;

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

fn compute_iter_block_probs(
    func: &Function,
    plan: &GeneralPlan,
    sim: &SimIter,
) -> FxHashMap<BlockId, u64> {
    let mut probs: FxHashMap<BlockId, u64> = FxHashMap::default();
    probs.insert(plan.header, FREQ_SCALE);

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
        if let Some(folded) = folded_branch_dest(func, term, &sim.const_vals) {
            if let Some(dest) = folded
                && dest != plan.header
                && plan.loop_set.contains(&dest)
            {
                let entry = probs.entry(dest).or_insert(0);
                *entry = (*entry + p).min(FREQ_SCALE);
            }
            continue;
        }
        let Some(bi) = func.dfg.branch_info(term) else {
            continue;
        };
        match bi.branch_kind() {
            BranchKind::Jump(jump) => {
                let dest = *jump.dest();
                if dest != plan.header && plan.loop_set.contains(&dest) {
                    let entry = probs.entry(dest).or_insert(0);
                    *entry = (*entry + p).min(FREQ_SCALE);
                }
            }
            BranchKind::Br(br) => {
                let (nz, z) = (*br.nz_dest(), *br.z_dest());
                let nz_trap = is_trap_exit_block(func, nz);
                let z_trap = is_trap_exit_block(func, z);
                let mut add_prob = |dest: BlockId, share: u64| {
                    if dest != plan.header && plan.loop_set.contains(&dest) {
                        let entry = probs.entry(dest).or_insert(0);
                        *entry = (*entry + share).min(FREQ_SCALE);
                    }
                };
                if nz == z {
                    add_prob(nz, p);
                } else if nz_trap && !z_trap {
                    add_prob(z, p);
                } else if z_trap && !nz_trap {
                    add_prob(nz, p);
                } else {
                    let half = p / 2;
                    add_prob(nz, half);
                    add_prob(z, half);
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
                        if dest != plan.header && plan.loop_set.contains(&dest) {
                            let entry = probs.entry(dest).or_insert(0);
                            *entry = (*entry + share).min(FREQ_SCALE);
                        }
                    }
                }
            }
        }
    }

    probs
}

fn estimate_rolled_loop_bytes(func: &Function, cfg: &ControlFlowGraph, plan: &GeneralPlan) -> u64 {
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
            bytes += ir_inst_cost(func, inst, None).bytes;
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
                        bytes += terminator_bytes(func, term, None, None);
                    }
                }
            } else {
                bytes += ir_inst_cost(func, term, None).bytes;
            }
        }
    }

    bytes
}

fn estimate_unrolled_loop_bytes_and_gas(func: &Function, plan: &GeneralPlan) -> (u64, i64) {
    let mut unrolled_bytes = 0u64;
    let mut gas_saved_x1024 = 0i128;
    let num_iters = plan.iterations.len();
    let entry_jd = header_entry_needs_jumpdest(func, &plan.entry_preds, plan.header);

    for (iter_idx, sim) in plan.iterations.iter().enumerate() {
        let is_last_iter = iter_idx + 1 == num_iters;
        let probs = compute_iter_block_probs(func, plan, sim);

        // Header JUMPDEST analysis for iteration `iter_idx`.
        let header_needs_jd = if iter_idx == 0 {
            entry_jd
        } else {
            !iter_back_edge_is_straight_line(func, &plan.iterations[iter_idx - 1], plan.header)
        };
        if header_needs_jd {
            unrolled_bytes += JUMPDEST_BYTES;
        } else {
            // Rolled code always had a JUMPDEST at `header`, executed on every iteration.
            gas_saved_x1024 += i128::from(JUMPDEST_GAS) * i128::from(FREQ_SCALE);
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
                        let rolled_gas = i128::from(ir_inst_cost(func, inst, None).gas);
                        gas_saved_x1024 += rolled_gas * w;
                    }
                } else {
                    unrolled_bytes += ir_inst_cost(func, inst, Some(&sim.const_vals)).bytes;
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
                                let unrolled_op_gas = i128::from(immediate_cost(imm).gas);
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
                        // Exiting the loop: fallthrough on the final iteration.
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
                                // Back-edge JUMP becomes fallthrough to the next iteration.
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
                        unrolled_bytes += terminator_bytes(func, term, None, Some(&sim.const_vals));
                    }
                }
            } else {
                unrolled_bytes += ir_inst_cost(func, term, Some(&sim.const_vals)).bytes;
            }
        }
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
    func_hints: FuncHints,
    normal_exits: Option<&FxHashSet<BlockId>>,
    outer_trip_cache: &mut FxHashMap<BlockId, Option<usize>>,
) -> UnrollCostEstimate {
    let trips = effective_trip_count(plan);
    let rolled_bytes = estimate_rolled_loop_bytes(func, cfg, plan);
    let (unrolled_bytes, gas_saved_per_entry) = estimate_unrolled_loop_bytes_and_gas(func, plan);
    let raw_bytes_added = (unrolled_bytes as i128 - rolled_bytes as i128)
        .clamp(i128::from(i64::MIN), i128::from(i64::MAX)) as i64;
    let bytes_added = apply_growth_margin(raw_bytes_added);

    let base_freq =
        base_block_freq_x1024(func, cfg, domtree, normal_exits, plan.header, func_hints);
    let freq_x1024 = estimate_enclosing_loop_freq_x1024(
        func,
        cfg,
        domtree,
        lpt,
        lp,
        base_freq,
        outer_trip_cache,
    );
    let gas_saved_total_128 =
        (i128::from(gas_saved_per_entry) * i128::from(freq_x1024)) / i128::from(FREQ_SCALE);
    let gas_saved_total =
        gas_saved_total_128.clamp(i128::from(i64::MIN), i128::from(i64::MAX)) as i64;

    UnrollCostEstimate {
        trips,
        freq_x1024,
        rolled_bytes,
        unrolled_bytes,
        raw_bytes_added,
        bytes_added,
        gas_saved_per_entry,
        gas_saved_total,
    }
}

fn collect_runs_candidates(func: &Function, func_hints: FuncHints) -> Vec<RunsCandidate> {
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
            func_hints,
            normal_exits.as_ref(),
            &mut outer_trip_cache,
        );
        candidates.push(RunsCandidate {
            header,
            plan,
            estimate,
        });
    }

    candidates
}

/// Computes cost estimates for every constant-trip natural loop in `func`
/// (used by tests and diagnostics).
#[cfg(test)]
pub(crate) fn estimate_loop_unroll_costs(
    func: &Function,
    func_hints: FuncHints,
) -> Vec<(BlockId, UnrollCostEstimate)> {
    collect_runs_candidates(func, func_hints)
        .into_iter()
        .map(|c| (c.header, c.estimate))
        .collect()
}

/// Compares two profitable unrolling candidates; `Ordering::Greater` means `a`
/// should be selected before `b` (higher gas saved per added byte).
fn compare_candidate_priority(
    a_est: UnrollCostEstimate,
    a_key: (u32, u32),
    b_est: UnrollCostEstimate,
    b_key: (u32, u32),
) -> Ordering {
    let a_non_growing = a_est.bytes_added <= 0;
    let b_non_growing = b_est.bytes_added <= 0;
    match (a_non_growing, b_non_growing) {
        (true, false) => Ordering::Greater,
        (false, true) => Ordering::Less,
        (true, true) => {
            // Prefer larger shrinkage, then more gas saved.
            b_est
                .bytes_added
                .cmp(&a_est.bytes_added)
                .then_with(|| a_est.gas_saved_total.cmp(&b_est.gas_saved_total))
                .then_with(|| b_key.cmp(&a_key))
        }
        (false, false) => {
            // Exact cross-multiplication of gas_saved_total / bytes_added.
            let lhs = (a_est.gas_saved_total.max(0) as u128) * (b_est.bytes_added as u128);
            let rhs = (b_est.gas_saved_total.max(0) as u128) * (a_est.bytes_added as u128);
            lhs.cmp(&rhs)
                .then_with(|| b_est.bytes_added.cmp(&a_est.bytes_added))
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

pub(super) fn run_single_func_for_runs(
    func: &mut Function,
    func_hints: FuncHints,
    runs: u64,
    budget_bytes: usize,
) -> bool {
    let mut changed = false;
    let mut est_bytes = estimate_function_bytes(func);

    for _ in 0..MAX_RUNS_UNROLL_STEPS {
        let mut candidates = collect_runs_candidates(func, func_hints);
        let best_idx = candidates
            .iter()
            .enumerate()
            .filter(|(_, c)| {
                pays_at_runs(c.estimate.gas_saved_total, c.estimate.bytes_added, runs)
                    && (c.estimate.bytes_added <= 0
                        || est_bytes.saturating_add(c.estimate.bytes_added as usize)
                            <= budget_bytes)
            })
            .max_by(|(_, a), (_, b)| {
                compare_candidate_priority(a.estimate, (0, a.header.0), b.estimate, (0, b.header.0))
            })
            .map(|(idx, _)| idx);

        let Some(idx) = best_idx else {
            break;
        };
        let chosen = candidates.swap_remove(idx);
        unroll_general(func, &chosen.plan);
        post_unroll_local_cleanup(func);
        changed = true;
        est_bytes = estimate_function_bytes(func);
    }

    changed
}

/// Runs expected-runs cost-model loop unrolling across `module`, enforcing
/// `runtime_size_budget` jointly across all functions in each runtime section.
pub fn run_loop_unroll_for_runs(module: &Module, runs: u64, runtime_size_budget: usize) -> bool {
    let mut changed = false;

    let sections = collect_runtime_sections(module);
    if sections.is_empty() {
        return changed;
    }

    let mut func_to_sections: FxHashMap<FuncRef, SmallVec<[(usize, usize); 2]>> =
        FxHashMap::default();
    let mut runtime_funcs: Vec<FuncRef> = Vec::new();
    let mut seen_funcs: FxHashSet<FuncRef> = FxHashSet::default();
    let mut func_est_bytes: FxHashMap<FuncRef, usize> = FxHashMap::default();
    let mut section_est_bytes: Vec<usize> = Vec::with_capacity(sections.len());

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
            let f_bytes = *func_est_bytes
                .entry(func_ref)
                .or_insert_with(|| module.func_store.view(func_ref, estimate_function_bytes));
            sec_bytes = sec_bytes.saturating_add(f_bytes);
            if seen_funcs.insert(func_ref) {
                runtime_funcs.push(func_ref);
            }
        }
        for &func_ref in &sec.embedded_funcs {
            add_func_to_section(func_ref, sec_idx);
            let f_bytes = *func_est_bytes
                .entry(func_ref)
                .or_insert_with(|| module.func_store.view(func_ref, estimate_function_bytes));
            sec_bytes = sec_bytes.saturating_add(f_bytes);
        }
        section_est_bytes.push(sec_bytes);
    }
    runtime_funcs.sort_unstable();

    let mut candidates_by_func: FxHashMap<FuncRef, Vec<RunsCandidate>> = FxHashMap::default();
    for &func_ref in &runtime_funcs {
        let hints = module.ctx.func_hints(func_ref);
        let cands = module
            .func_store
            .view(func_ref, |func| collect_runs_candidates(func, hints));
        candidates_by_func.insert(func_ref, cands);
    }

    let mut total_predicted_gas_by_sec: Vec<i64> = vec![0; sections.len()];
    let mut total_predicted_bytes_by_sec: Vec<i64> = vec![0; sections.len()];

    for _step in 0..MAX_RUNS_UNROLL_STEPS {
        let mut best: Option<(FuncRef, usize, UnrollCostEstimate)> = None;

        for &func_ref in &runtime_funcs {
            let Some(cands) = candidates_by_func.get(&func_ref) else {
                continue;
            };
            let sec_indices = &func_to_sections[&func_ref];
            for (cand_idx, cand) in cands.iter().enumerate() {
                let est = cand.estimate;
                if !pays_at_runs(est.gas_saved_total, est.bytes_added, runs) {
                    continue;
                }
                if est.bytes_added > 0 {
                    let added = est.bytes_added as usize;
                    let fits = sec_indices.iter().all(|&(sec_idx, count)| {
                        section_est_bytes[sec_idx].saturating_add(added.saturating_mul(count))
                            <= runtime_size_budget
                    });
                    if !fits {
                        continue;
                    }
                }
                let replace = match best {
                    None => true,
                    Some((best_func, best_cand_idx, best_est)) => {
                        let best_header = candidates_by_func[&best_func][best_cand_idx].header;
                        compare_candidate_priority(
                            est,
                            (func_ref.as_u32(), cand.header.0),
                            best_est,
                            (best_func.as_u32(), best_header.0),
                        ) == Ordering::Greater
                    }
                };
                if replace {
                    best = Some((func_ref, cand_idx, est));
                }
            }
        }

        let Some((func_ref, cand_idx, est)) = best else {
            break;
        };

        let chosen = candidates_by_func
            .get_mut(&func_ref)
            .expect("chosen func present")
            .swap_remove(cand_idx);

        let func_name = module.ctx.func_sig(func_ref, |sig| sig.name().to_string());
        let old_bytes = func_est_bytes[&func_ref];
        let new_bytes = module.func_store.modify(func_ref, |func| {
            unroll_general(func, &chosen.plan);
            post_unroll_local_cleanup(func);
            estimate_function_bytes(func)
        });
        changed = true;

        func_est_bytes.insert(func_ref, new_bytes);
        for &(sec_idx, count) in &func_to_sections[&func_ref] {
            section_est_bytes[sec_idx] = section_est_bytes[sec_idx]
                .saturating_sub(old_bytes.saturating_mul(count))
                .saturating_add(new_bytes.saturating_mul(count));
            total_predicted_gas_by_sec[sec_idx] =
                total_predicted_gas_by_sec[sec_idx].saturating_add(est.gas_saved_total);
            total_predicted_bytes_by_sec[sec_idx] = total_predicted_bytes_by_sec[sec_idx]
                .saturating_add(est.bytes_added.saturating_mul(count as i64));
        }

        let break_even = breakeven_runs(est.gas_saved_total, est.bytes_added);
        debug!(
            target: "sonatina.optim.optimize_runs",
            func = %func_name,
            block = chosen.header.0,
            trips = est.trips,
            freq_x1024 = est.freq_x1024,
            raw_bytes_added = est.raw_bytes_added,
            bytes_added = est.bytes_added,
            gas_saved_per_entry = est.gas_saved_per_entry,
            gas_saved_total = est.gas_saved_total,
            breakeven_runs = ?break_even,
            runs,
            old_func_bytes = old_bytes,
            new_func_bytes = new_bytes,
            budget = runtime_size_budget,
            "unrolled loop under optimize-runs"
        );

        // Recompute candidates only for the mutated function.
        let hints = module.ctx.func_hints(func_ref);
        let refreshed = module
            .func_store
            .view(func_ref, |func| collect_runs_candidates(func, hints));
        candidates_by_func.insert(func_ref, refreshed);
    }

    if tracing::enabled!(target: "sonatina.optim.optimize_runs", tracing::Level::DEBUG) {
        for &func_ref in &runtime_funcs {
            let func_name = module.ctx.func_sig(func_ref, |sig| sig.name().to_string());
            let sec_indices = &func_to_sections[&func_ref];
            for cand in &candidates_by_func[&func_ref] {
                let est = cand.estimate;
                let reason = if !pays_at_runs(est.gas_saved_total, est.bytes_added, runs) {
                    "unprofitable"
                } else {
                    "budget"
                };
                let max_sec = sec_indices
                    .iter()
                    .map(|&(s, _)| section_est_bytes[s])
                    .max()
                    .unwrap_or(0);
                debug!(
                    target: "sonatina.optim.optimize_runs",
                    reason,
                    func = %func_name,
                    block = cand.header.0,
                    trips = est.trips,
                    freq_x1024 = est.freq_x1024,
                    raw_bytes_added = est.raw_bytes_added,
                    bytes_added = est.bytes_added,
                    gas_saved_per_entry = est.gas_saved_per_entry,
                    gas_saved_total = est.gas_saved_total,
                    breakeven_runs = ?breakeven_runs(est.gas_saved_total, est.bytes_added),
                    runs,
                    max_sec_bytes = max_sec,
                    budget = runtime_size_budget,
                    "skipped loop under optimize-runs"
                );
            }
        }
        for (sec_idx, sec) in sections.iter().enumerate() {
            debug!(
                target: "sonatina.optim.optimize_runs",
                section = %sec.name,
                runs,
                budget = runtime_size_budget,
                est_bytes = section_est_bytes[sec_idx],
                predicted_gas_saved = total_predicted_gas_by_sec[sec_idx],
                predicted_bytes_added = total_predicted_bytes_by_sec[sec_idx],
                "optimize-runs section summary"
            );
        }
    }

    changed
}
