use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;
use sonatina_ir::{
    BlockId, ControlFlowGraph, EffectCostClass, Function, Immediate, Linkage, Module,
    inst::{control_flow, data, evm},
    module::{FuncHints, FuncRef},
};

use crate::{
    cfg_scc::has_cycle,
    domtree::DomTree,
    isa::native::is_free_cast,
    loop_analysis::LoopTree,
    module_analysis::ModuleInfo,
    optim::inst_size,
    transform::aggregate::{objref_element_ty, scalarize::AggregateScalarize, shape},
};

use super::{
    super::{
        aggregate::{LocalObjectArgMap, ObjectEffectSummaryMap, ObjectReturnEffect},
        sccp::SccpSolver,
    },
    InlinerConfig,
};

/// Check raw size limits before depth and growth. For bounded leaf candidates
/// that exceed the block limit, check the specialized block count only after
/// those cheaper limits pass. Single-use removal and inline hints waive size.
#[derive(Debug, Clone, Copy)]
pub(super) enum InlineSkipReason {
    NoBody,
    RecursiveScc,
    /// The callee exceeds the block or instruction cap.
    InlineeSize,
    /// The callee has had too many levels inlined into it this run.
    Depth,
    /// The caller's growth budget for the run is spent.
    CallerGrowth,
    /// The module's growth budget for the run is spent.
    ModuleGrowth,
    Cost,
    NoInlineHint,
}

#[derive(Debug, Clone, Copy)]
pub(super) enum InlineDecision {
    Inline(InlinePlan),
    Skip(InlineSkipReason),
}

#[derive(Debug, Clone, Copy)]
pub(super) struct InlinePlan {
    pub removed_insts: usize,
}

#[derive(Debug, Clone, Copy, Default)]
pub(super) struct InlineeSummary {
    pub has_body: bool,
    pub blocks: usize,
    /// Instructions, by `inst_size`, less the casts
    /// [`InlinerConfig::free_casts`] sizes as nothing: what the size caps
    /// and the cost model judge.
    pub insts: usize,
    /// Instructions, by `inst_size`: what inlining adds to the caller, for
    /// the growth budgets.
    pub ir_insts: usize,
    pub calls: usize,
    pub phis: usize,
    pub returns: usize,
    pub returns_constant: bool,
    pub has_loop: bool,
    pub base_cost: i32,
    pub scalarization: ScalarizationBenefitSummary,
}

#[derive(Debug, Clone, Copy, Default)]
pub(super) struct ScalarizationBenefitSummary {
    pub local_object_arg_count: usize,
    pub fresh_object_return_count: usize,
    pub object_store_count: usize,
    pub object_load_count: usize,
    pub object_slice_count: usize,
    pub enum_object_op_count: usize,
    pub aggregate_insert_count: usize,
    pub aggregate_extract_count: usize,
    pub aggregate_return_count: usize,
    pub score: i32,
}

impl ScalarizationBenefitSummary {
    fn tracked_object_root_count(self) -> usize {
        self.local_object_arg_count + self.fresh_object_return_count
    }

    fn object_op_count(self) -> usize {
        self.object_store_count
            + self.object_load_count
            + self.object_slice_count
            + self.enum_object_op_count
    }

    fn aggregate_value_op_count(self) -> usize {
        self.aggregate_insert_count + self.aggregate_extract_count
    }

    fn has_object_opportunity(self) -> bool {
        self.tracked_object_root_count() > 0 && self.object_op_count() > 0
    }

    fn has_aggregate_value_opportunity(self) -> bool {
        self.aggregate_value_op_count() > 0
    }

    fn has_opportunity(self) -> bool {
        self.has_object_opportunity() || self.has_aggregate_value_opportunity()
    }
}

#[derive(Debug, Clone, Copy)]
pub(super) struct InlineRequest {
    pub callee_ref: FuncRef,
    pub callee_call_count: usize,
    pub callee_removable: bool,
    pub caller_insts: usize,
    pub caller_growth: usize,
    pub total_growth: usize,
    pub callee_depth: usize,
    pub call_arg_count: usize,
    pub call_result_count: usize,
    pub reconstruction_insts: usize,
    pub call_returns_to_caller: bool,
    pub call_callee_may_commit: bool,
    pub call_continuation_may_commit: bool,
    pub call_in_loop: bool,
    pub call_in_unrolled_loop: bool,
    pub known_arg_mask: u128,
}

#[derive(Debug, Clone, Copy)]
pub(super) struct InlineDecisionContext<'a> {
    pub module_info: &'a ModuleInfo,
    pub local_object_args: Option<&'a LocalObjectArgMap>,
    pub object_effects: Option<&'a ObjectEffectSummaryMap>,
    /// The call's immediate arguments, by index.
    pub known_args: &'a [(usize, Immediate)],
    /// The call produces a single result used by the caller.
    pub result_used: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum SummaryKey {
    Live(FuncRef),
    Snapshot(FuncRef),
}

/// A call's immediate arguments, by index.
pub(super) type KnownArgs = SmallVec<[(usize, Immediate); 4]>;

/// Summaries of callee bodies, as they are and with a call's immediate
/// arguments in place of their parameters.
#[derive(Default)]
pub(super) struct SummaryCache {
    bodies: FxHashMap<SummaryKey, InlineeSummary>,
    bound: FxHashMap<SummaryKey, FxHashMap<KnownArgs, InlineeSummary>>,
    loop_control_args: FxHashMap<SummaryKey, u128>,
    nested_loops: FxHashMap<SummaryKey, bool>,
}

impl SummaryCache {
    /// Forgets the summaries of the body `key` names, which changed.
    pub(super) fn invalidate(&mut self, key: SummaryKey) {
        self.bodies.remove(&key);
        self.bound.remove(&key);
        self.loop_control_args.remove(&key);
        self.nested_loops.remove(&key);
    }
}

pub(super) fn decide_inline(
    module: &Module,
    summary_cache: &mut SummaryCache,
    callee: Option<&Function>,
    recursive_callsite: bool,
    ctx: InlineDecisionContext<'_>,
    request: InlineRequest,
    config: &InlinerConfig,
) -> InlineDecision {
    let hints = module.ctx.func_hints(request.callee_ref);
    if hints.contains(FuncHints::NOINLINE) {
        return InlineDecision::Skip(InlineSkipReason::NoInlineHint);
    }

    if !module.ctx.func_linkage(request.callee_ref).has_definition() {
        return InlineDecision::Skip(InlineSkipReason::NoBody);
    }

    if recursive_callsite
        && !config.allow_inline_recursive
        && !hints.contains(FuncHints::ALWAYSINLINE)
    {
        return InlineDecision::Skip(InlineSkipReason::RecursiveScc);
    }

    let summary = get_inlinee_summary(
        module,
        &mut summary_cache.bodies,
        request.callee_ref,
        callee,
        ctx.local_object_args,
        ctx.object_effects,
        config,
    );

    if !summary.has_body {
        return InlineDecision::Skip(InlineSkipReason::NoBody);
    }

    // The split-block jump replaces the call. Each result needs a merge phi
    // when there are multiple returns; the remaining growth is the cloned body,
    // less the call sequence inlining removes.
    let predicted_growth = summary
        .ir_insts
        .saturating_add(if summary.returns > 1 {
            request.call_result_count
        } else {
            0
        })
        .saturating_sub(config.call_site_insts);

    if hints.contains(FuncHints::ALWAYSINLINE) {
        return InlineDecision::Inline(InlinePlan { removed_insts: 0 });
    }

    let removable_single_use = request.callee_removable
        && config.max_single_use_caller_insts > 0
        && config.single_use_fits_unroll(summary.ir_insts, request.call_in_unrolled_loop)
        && request.caller_insts.saturating_add(predicted_growth)
            <= config.max_single_use_caller_insts
        && summary.blocks > 1
        && (request.call_continuation_may_commit
            || (!request.call_returns_to_caller && request.call_callee_may_commit));
    // Removing a private definition offsets code growth, but the caller's loop
    // state still has to survive two more levels of loops on the EVM stack.
    // Apply normal limits to large loop nests in that case.
    let removable_single_use = removable_single_use
        && !(request.call_in_loop
            && !hints.contains(FuncHints::INLINEHINT)
            && summary.has_loop
            && exceeds_cap(summary.insts, config.max_inlinee_insts)
            && matches!(
                module.ctx.triple.operating_system,
                sonatina_triple::OperatingSystem::Evm(_)
            )
            && has_nested_loops(module, summary_cache, callee, request.callee_ref));
    // DFE removes the now-unreferenced private definition. Do not count moving
    // that body into its only caller as duplication, or refund earlier growth.
    let removed_insts = if removable_single_use {
        summary.ir_insts
    } else {
        0
    };
    let growth = predicted_growth.saturating_sub(removed_insts);

    // Bound the cost of probing a helper over the block limit. Only try
    // loop-free leaves within a finite instruction budget. Defer the probe
    // until the full cost of copying the original body fits the budgets.
    let over_blocks = exceeds_cap(summary.blocks, config.max_inlinee_blocks);
    if !removable_single_use
        && !hints.contains(FuncHints::INLINEHINT)
        && (exceeds_cap(summary.insts, config.max_inlinee_insts)
            || (over_blocks
                && (config.max_inlinee_insts == 0
                    || config.small_function_inst_limit == 0
                    || summary.calls != 0
                    || summary.has_loop
                    || ctx.known_args.is_empty()
                    || !request.call_continuation_may_commit)))
    {
        return InlineDecision::Skip(InlineSkipReason::InlineeSize);
    }
    if config.max_inline_depth > 0 && request.callee_depth + 1 > config.max_inline_depth {
        return InlineDecision::Skip(InlineSkipReason::Depth);
    }
    if exceeds_budget(request.caller_growth, growth, config.max_growth_per_caller) {
        return InlineDecision::Skip(InlineSkipReason::CallerGrowth);
    }
    if exceeds_budget(request.total_growth, growth, config.max_total_growth) {
        return InlineDecision::Skip(InlineSkipReason::ModuleGrowth);
    }

    if removable_single_use {
        return InlineDecision::Inline(InlinePlan { removed_insts });
    }

    // A plain inline hint is a strong preference: bypass the local inlinee and
    // cost heuristics once the callsite has cleared hard legality, recursion,
    // growth, and depth constraints.
    if hints.contains(FuncHints::INLINEHINT) {
        return InlineDecision::Inline(InlinePlan { removed_insts: 0 });
    }

    // Specialization can remove checked arithmetic and expose a constant
    // to the caller even when some dynamic guards remain.
    let should_force_small_cleanup_helper = request.call_continuation_may_commit
        && ((is_multi_block_small_leaf_helper(summary, config)
            && (request.known_arg_mask != 0
                || (config.scalarization_bonus_cap > 0
                    && summary.scalarization.has_opportunity())))
            || reduces_to_small_leaf_helper(
                module,
                summary_cache,
                callee,
                ctx,
                request.callee_ref,
                summary,
                config,
            ));
    if should_force_small_cleanup_helper {
        return InlineDecision::Inline(InlinePlan { removed_insts: 0 });
    }
    if over_blocks {
        return InlineDecision::Skip(InlineSkipReason::InlineeSize);
    }

    let is_leaf = ctx
        .module_info
        .func_info
        .get(&request.callee_ref)
        .map(|info| info.is_leaf)
        .unwrap_or_else(|| {
            ctx.module_info
                .call_graph
                .is_leaf(&module.ctx, request.callee_ref)
        });

    let known_arg_bonus = compute_callsite_known_arg_bonus(module, callee, request, config);
    let waive_loop_penalty = config.specialize_const_loop_callees
        && summary.has_loop
        && module.ctx.func_linkage(request.callee_ref) == Linkage::Private
        && request.known_arg_mask != 0
        && known_args_affect_loop_control(
            module,
            summary_cache,
            callee,
            request.callee_ref,
            request.known_arg_mask,
        );

    let threshold = if (summary.has_loop && !waive_loop_penalty) || summary.calls > 0 {
        config.inline_threshold_cold
    } else {
        config.inline_threshold
    };

    let mut score = summary.base_cost - request.reconstruction_insts as i32;
    score += summary.phis as i32;
    score += summary.returns.saturating_sub(1) as i32;
    if summary.has_loop && !waive_loop_penalty {
        score += config.loop_penalty;
    }
    if request.callee_call_count == 1 {
        score -= config.single_use_bonus;
    }
    if is_leaf {
        score -= config.leaf_bonus;
    }
    // Small leaf helpers often shrink after the next simplification round; avoid
    // letting the multi-use code-size model dominate those callsites too early.
    if config.small_function_bonus > 0 && is_small_leaf_helper(summary, config) {
        score -= config.small_function_bonus;
    }
    let call_overhead = compute_call_overhead_bonus(request, config);
    score -= call_overhead;
    if request.call_in_loop {
        score -= call_overhead * config.loop_call_overhead_scale;
    }
    // Known actual arguments can expose constant branches, allocation sizes, and
    // return fields once the callee body is in the caller.
    score -= known_arg_bonus;
    if request.callee_call_count > 1 && summary.blocks > 1 {
        score += summary.blocks.saturating_sub(1) as i32 * config.duplicated_block_penalty;
    }
    if request.callee_call_count > 1
        && !(request.call_in_loop && config.loop_calls_skip_multi_use_penalty)
    {
        score += summary
            .insts
            .saturating_sub(request.reconstruction_insts)
            .saturating_sub(config.multi_use_inst_free_allowance) as i32
            * request.callee_call_count.saturating_sub(1) as i32
            * config.multi_use_excess_inst_penalty;
    }
    if hints.contains(FuncHints::INLINEHINT) {
        score -= 2;
    }
    score -= summary
        .scalarization
        .score
        .min(config.scalarization_bonus_cap);
    score -= compute_scalarization_helper_cluster_bonus(
        module,
        &mut summary_cache.bodies,
        ctx,
        request.callee_ref,
        summary,
        config,
    );

    if score > threshold {
        InlineDecision::Skip(InlineSkipReason::Cost)
    } else {
        InlineDecision::Inline(InlinePlan { removed_insts: 0 })
    }
}

fn exceeds_cap(value: usize, cap: usize) -> bool {
    cap > 0 && value > cap
}

fn exceeds_budget(used: usize, growth: usize, cap: usize) -> bool {
    cap > 0 && used.saturating_add(growth) > cap
}

fn is_small_leaf_helper(summary: InlineeSummary, config: &InlinerConfig) -> bool {
    summary.calls == 0
        && !summary.has_loop
        && !exceeds_cap(summary.blocks, config.max_inlinee_blocks)
        && !exceeds_cap(summary.blocks, config.small_function_block_limit)
        && !exceeds_cap(summary.insts, config.small_function_inst_limit)
}

fn is_multi_block_small_leaf_helper(summary: InlineeSummary, config: &InlinerConfig) -> bool {
    summary.blocks > 1 && is_small_leaf_helper(summary, config)
}

/// The most rounds of constant propagation over a body with a call's
/// immediate arguments bound.
const BOUND_SCCP_ROUNDS: usize = 4;

/// Whether binding immediate arguments yields a small leaf, or shrinks
/// a guarded helper to a constant result used by the caller.
fn reduces_to_small_leaf_helper(
    module: &Module,
    summary_cache: &mut SummaryCache,
    callee: Option<&Function>,
    ctx: InlineDecisionContext<'_>,
    callee_ref: FuncRef,
    summary: InlineeSummary,
    config: &InlinerConfig,
) -> bool {
    if ctx.known_args.is_empty()
        || config.small_function_inst_limit == 0
        || is_small_leaf_helper(summary, config)
    {
        return false;
    }
    let key = match callee {
        Some(_) => SummaryKey::Snapshot(callee_ref),
        None => SummaryKey::Live(callee_ref),
    };
    let bound = *summary_cache
        .bound
        .entry(key)
        .or_default()
        .entry(ctx.known_args.into())
        .or_insert_with(|| {
            let bind = |func: &Function| {
                let mut func = func.clone();
                for &(index, imm) in ctx.known_args {
                    let value = func.dfg.make_imm_value(imm);
                    func.dfg.change_to_alias(func.arg_values[index], value);
                }
                // A round can fold a branch condition only after removing
                // edges, leaving the branch to the next.
                let mut cfg = ControlFlowGraph::default();
                for _ in 0..BOUND_SCCP_ROUNDS {
                    cfg.compute(&func);
                    if !SccpSolver::new().run(&mut func, &mut cfg) {
                        break;
                    }
                }
                compute_inlinee_summary(
                    callee_ref,
                    &func,
                    ctx.local_object_args,
                    ctx.object_effects,
                    config,
                )
            };
            callee.map_or_else(
                || {
                    module
                        .func_store
                        .try_view(callee_ref, bind)
                        .unwrap_or_default()
                },
                bind,
            )
        });
    if !bound.has_body || exceeds_cap(bound.blocks, config.max_inlinee_blocks) {
        return false;
    }
    // Allow the normal block limit for guards only if folding saves code
    // and exposes a new constant. Keep the small instruction limit.
    is_small_leaf_helper(bound, config)
        || (ctx.result_used
            && summary.returns == 1
            && bound.returns_constant
            && bound.insts < summary.insts
            && !summary.returns_constant
            && bound.calls == 0
            && !bound.has_loop
            && !exceeds_cap(bound.insts, config.small_function_inst_limit))
}

fn compute_scalarization_helper_cluster_bonus(
    module: &Module,
    summary_cache: &mut FxHashMap<SummaryKey, InlineeSummary>,
    ctx: InlineDecisionContext<'_>,
    callee_ref: FuncRef,
    summary: InlineeSummary,
    config: &InlinerConfig,
) -> i32 {
    if config.scalarization_helper_cluster_bonus <= 0
        || module.ctx.func_linkage(callee_ref) != Linkage::Private
        || !summary.scalarization.has_opportunity()
    {
        return 0;
    }

    ctx.module_info
        .call_graph
        .callee_of(callee_ref)
        .iter()
        .copied()
        .filter(|&nested| {
            nested != callee_ref && module.ctx.func_linkage(nested) == Linkage::Private
        })
        .filter(|&nested| {
            get_inlinee_summary(
                module,
                summary_cache,
                nested,
                None,
                ctx.local_object_args,
                ctx.object_effects,
                config,
            )
            .scalarization
            .has_opportunity()
        })
        .take(2)
        .count() as i32
        * config.scalarization_helper_cluster_bonus
}

fn compute_callsite_known_arg_bonus(
    module: &Module,
    callee: Option<&Function>,
    request: InlineRequest,
    config: &InlinerConfig,
) -> i32 {
    if request.known_arg_mask == 0
        || config.callsite_known_arg_use_bonus <= 0
        || config.callsite_known_arg_bonus_cap <= 0
    {
        return 0;
    }

    let use_score = callee.map_or_else(
        || {
            module
                .func_store
                .try_view(request.callee_ref, |func| {
                    known_arg_use_score(func, request.known_arg_mask)
                })
                .unwrap_or(0)
        },
        |func| known_arg_use_score(func, request.known_arg_mask),
    );

    (use_score as i32 * config.callsite_known_arg_use_bonus)
        .min(config.callsite_known_arg_bonus_cap)
}

fn compute_call_overhead_bonus(request: InlineRequest, config: &InlinerConfig) -> i32 {
    let mut bonus = config.call_overhead_bonus.max(0);
    if !request.call_returns_to_caller || !request.call_continuation_may_commit {
        return bonus;
    }

    bonus += config.call_return_overhead_bonus.max(0);
    if request.call_arg_count > 0 {
        bonus += config.call_arg_shuffle_bonus.max(0);
    }
    bonus + request.call_result_count as i32 * config.call_result_shuffle_bonus.max(0)
}

fn known_arg_use_score(func: &Function, known_arg_mask: u128) -> usize {
    func.arg_values
        .iter()
        .enumerate()
        .filter(|(index, _)| {
            *index < u128::BITS as usize && known_arg_mask & (1u128 << *index) != 0
        })
        .map(|(_, &arg)| func.dfg.users_num(arg).min(4))
        .sum()
}

/// Returns whether any argument bit set in `known_arg_mask` flows through
/// pure/phi operations into a conditional branch or `br_table` inside a loop
/// of `callee_ref`. Cached per callee body in `summary_cache`.
///
/// This prevents `specialize_const_loop_callees` from bloating code when an
/// immediate argument only feeds loop data (e.g. a salt or accumulator) without
/// affecting loop control flow.
fn known_args_affect_loop_control(
    module: &Module,
    summary_cache: &mut SummaryCache,
    callee: Option<&Function>,
    callee_ref: FuncRef,
    known_arg_mask: u128,
) -> bool {
    let key = match callee {
        Some(_) => SummaryKey::Snapshot(callee_ref),
        None => SummaryKey::Live(callee_ref),
    };
    let mask = *summary_cache
        .loop_control_args
        .entry(key)
        .or_insert_with(|| {
            let compute = |func: &Function| -> u128 {
                let mut cfg = ControlFlowGraph::default();
                cfg.compute(func);
                let mut dom = DomTree::default();
                dom.compute(&cfg);
                let mut lpt = LoopTree::default();
                lpt.compute(&cfg, &dom);

                if lpt.loops().next().is_none() {
                    return 0;
                }

                let mut seen: FxHashSet<sonatina_ir::ValueId> = FxHashSet::default();
                let mut worklist: Vec<sonatina_ir::ValueId> = Vec::new();
                for block in func.layout.iter_block() {
                    if lpt.loop_of_block(block).is_none() {
                        continue;
                    }
                    let Some(term) = func.layout.last_inst_of(block) else {
                        continue;
                    };
                    let Some(bi) = func.dfg.branch_info(term) else {
                        continue;
                    };
                    if matches!(bi.branch_kind(), control_flow::BranchKind::Jump(_)) {
                        continue;
                    }
                    func.dfg.inst(term).for_each_value(&mut |val| {
                        if seen.insert(val) {
                            worklist.push(val);
                        }
                    });
                }

                let mut arg_mask = 0u128;
                while let Some(val) = worklist.pop() {
                    match func.dfg.value(val) {
                        sonatina_ir::Value::Arg { idx, .. } => {
                            if *idx < u128::BITS as usize {
                                arg_mask |= 1u128 << *idx;
                            }
                        }
                        sonatina_ir::Value::Inst { inst, .. }
                            if func.layout.is_inst_inserted(*inst)
                                && (func.dfg.is_phi(*inst)
                                    || func.dfg.has_value_semantics(*inst)) =>
                        {
                            func.dfg.inst(*inst).for_each_value(&mut |op| {
                                if seen.insert(op) {
                                    worklist.push(op);
                                }
                            });
                        }
                        _ => {}
                    }
                }
                arg_mask
            };

            callee.map_or_else(
                || module.func_store.try_view(callee_ref, compute).unwrap_or(0),
                compute,
            )
        });
    (mask & known_arg_mask) != 0
}

fn has_nested_loops(
    module: &Module,
    cache: &mut SummaryCache,
    callee: Option<&Function>,
    callee_ref: FuncRef,
) -> bool {
    let key = match callee {
        Some(_) => SummaryKey::Snapshot(callee_ref),
        None => SummaryKey::Live(callee_ref),
    };
    *cache.nested_loops.entry(key).or_insert_with(|| {
        let compute = |func: &Function| {
            let mut cfg = ControlFlowGraph::default();
            cfg.compute(func);
            let mut dom = DomTree::default();
            dom.compute(&cfg);
            let mut loops = LoopTree::default();
            loops.compute(&cfg, &dom);
            loops.loops().any(|lp| loops.parent_loop(lp).is_some())
        };
        callee.map_or_else(
            || {
                module
                    .func_store
                    .try_view(callee_ref, compute)
                    .unwrap_or(false)
            },
            compute,
        )
    })
}

fn get_inlinee_summary(
    module: &Module,
    summary_cache: &mut FxHashMap<SummaryKey, InlineeSummary>,
    callee_ref: FuncRef,
    callee: Option<&Function>,
    local_object_args: Option<&LocalObjectArgMap>,
    object_effects: Option<&ObjectEffectSummaryMap>,
    config: &InlinerConfig,
) -> InlineeSummary {
    *summary_cache
        .entry(match callee {
            Some(_) => SummaryKey::Snapshot(callee_ref),
            None => SummaryKey::Live(callee_ref),
        })
        .or_insert_with(|| {
            callee.map_or_else(
                || {
                    module
                        .func_store
                        .try_view(callee_ref, |func| {
                            compute_inlinee_summary(
                                callee_ref,
                                func,
                                local_object_args,
                                object_effects,
                                config,
                            )
                        })
                        .unwrap_or_default()
                },
                |func| {
                    compute_inlinee_summary(
                        callee_ref,
                        func,
                        local_object_args,
                        object_effects,
                        config,
                    )
                },
            )
        })
}

fn compute_inlinee_summary(
    func_ref: FuncRef,
    func: &Function,
    local_object_args: Option<&LocalObjectArgMap>,
    object_effects: Option<&ObjectEffectSummaryMap>,
    config: &InlinerConfig,
) -> InlineeSummary {
    let Some(_entry) = func.layout.entry_block() else {
        return InlineeSummary {
            has_body: false,
            ..Default::default()
        };
    };

    let mut cfg = ControlFlowGraph::default();
    cfg.compute(func);

    let mut reachable_rpo: Vec<BlockId> = cfg.post_order().collect();
    reachable_rpo.reverse();

    let mut blocks = 0usize;
    let mut insts = 0usize;
    let mut ir_insts = 0usize;
    let mut calls = 0usize;
    let mut phis = 0usize;
    let mut returns = 0usize;
    let mut returns_constant = false;
    let mut base_cost = 0i32;
    let mut scalarization = ScalarizationBenefitSummary {
        local_object_arg_count: local_object_args
            .and_then(|args| args.get(&func_ref))
            .map_or(0, |args| args.len()),
        fresh_object_return_count: object_effects
            .and_then(|effects| effects.get(&func_ref))
            .map_or(0, |summary| {
                matches!(summary.ret_effect, ObjectReturnEffect::FreshObject) as usize
            }),
        ..Default::default()
    };

    for block in reachable_rpo {
        blocks += 1;
        for inst_id in func.layout.iter_inst(block) {
            let ir_weight = inst_size(func, inst_id);
            let weight = if config.free_casts && is_free_cast(func, inst_id) {
                0
            } else {
                ir_weight
            };
            ir_insts += ir_weight;
            insts += weight;

            if func.dfg.downcast::<&data::ObjLoad>(inst_id).is_some() {
                scalarization.object_load_count += 1;
            } else if func.dfg.downcast::<&data::ObjStore>(inst_id).is_some() {
                scalarization.object_store_count += 1;
            } else if func.dfg.downcast::<&data::ObjProj>(inst_id).is_some()
                || func.dfg.downcast::<&data::ObjIndex>(inst_id).is_some()
                || func.dfg.downcast::<&data::EnumProj>(inst_id).is_some()
            {
                scalarization.object_slice_count += 1;
            } else if func.dfg.downcast::<&data::EnumGetTag>(inst_id).is_some()
                || func.dfg.downcast::<&data::EnumSetTag>(inst_id).is_some()
                || func
                    .dfg
                    .downcast::<&data::EnumWriteVariant>(inst_id)
                    .is_some()
            {
                scalarization.enum_object_op_count += 1;
            } else if let Some(insert) = func.dfg.downcast::<&data::InsertValue>(inst_id)
                && is_scalarizable_aggregate_value(func, *insert.dest())
            {
                scalarization.aggregate_insert_count += 1;
            } else if func.dfg.downcast::<&data::AggMake>(inst_id).is_some()
                && let Some(result) = func.dfg.inst_result(inst_id)
                && is_scalarizable_aggregate_value(func, result)
            {
                scalarization.aggregate_insert_count += weight;
            } else if let Some(extract) = func.dfg.downcast::<&data::ExtractValue>(inst_id)
                && is_scalarizable_aggregate_value(func, *extract.dest())
            {
                scalarization.aggregate_extract_count += 1;
            }

            if func.dfg.is_phi(inst_id) {
                phis += 1;
                base_cost += 1;
                continue;
            }

            if func.dfg.is_return(inst_id) {
                returns += 1;
                if let Some(ret) = func.dfg.downcast::<&control_flow::Return>(inst_id) {
                    returns_constant = matches!(ret.args().as_slice(), [value] if func.dfg.value_imm(*value).is_some());
                    scalarization.aggregate_return_count += ret
                        .args()
                        .iter()
                        .filter(|&&arg| is_scalarizable_aggregate_value(func, arg))
                        .count();
                }
            }

            if func.dfg.is_call(inst_id) {
                calls += 1;
                base_cost += 5;
                continue;
            }

            // `evm_revert_word` costs what its two stores and revert did.
            if func.dfg.downcast::<&evm::EvmRevertWord>(inst_id).is_some() {
                base_cost +=
                    2 * EffectCostClass::Mutate.base_cost() + EffectCostClass::Control.base_cost();
                continue;
            }

            base_cost += func.dfg.effect_cost_class(inst_id).base_cost() * weight as i32;
        }
    }

    if blocks > 1 {
        base_cost += ((blocks - 1) * 3) as i32;
    }

    let has_loop = has_cycle(&cfg);
    scalarization.score = compute_scalarization_benefit_score(scalarization);

    InlineeSummary {
        has_body: true,
        blocks,
        insts,
        ir_insts,
        calls,
        phis,
        returns,
        returns_constant: returns == 1 && returns_constant,
        has_loop,
        base_cost,
        scalarization,
    }
}

/// Scalarization can eliminate repacking a loaded scalar into the same field.
/// Keep charging for the load and projection, and credit each
/// load only once so repeated inserts cannot hide an arbitrarily large body.
pub(super) fn loaded_field_reconstruction(
    func: &Function,
    scalarizable_returns: &[bool],
) -> (usize, Vec<bool>) {
    let writes_fields = |inst| {
        func.dfg.downcast::<&data::InsertValue>(inst).is_some()
            || func.dfg.downcast::<&data::AggMake>(inst).is_some()
    };
    // Most callees have no loaded field to reconstruct anywhere; skip the CFG.
    if !func
        .layout
        .iter_all_insts()
        .any(|inst| func.dfg.downcast::<&data::ObjLoad>(inst).is_some())
        || !func.layout.iter_all_insts().any(writes_fields)
    {
        return (0, Vec::new());
    }
    let mut cfg = ControlFlowGraph::new();
    cfg.compute(func);
    let insts: Vec<_> = cfg
        .post_order()
        .flat_map(|block| func.layout.iter_inst(block))
        .collect();
    let mut loads: FxHashSet<_> = insts
        .iter()
        .copied()
        .filter(|&inst| func.dfg.downcast::<&data::ObjLoad>(inst).is_some())
        .collect();
    if loads.is_empty() || !insts.iter().copied().any(writes_fields) {
        return (0, Vec::new());
    }
    let scalarizable =
        AggregateScalarize::default().scalarizable_values_for_inlining(func, scalarizable_returns);
    let mut eligible_returns = scalarizable_returns.to_vec();
    for &inst in &insts {
        if let Some(ret) = func.dfg.downcast::<&control_flow::Return>(inst) {
            for (eligible, &value) in eligible_returns.iter_mut().zip(ret.args().iter()) {
                *eligible &= !is_scalarizable_aggregate_value(func, value) || scalarizable[value];
            }
        }
    }
    // The fields inserts and `agg.make`s write: the aggregate, the field's
    // index and its value.
    let mut writes = Vec::new();
    for &inst in &insts {
        if let Some(insert) = func.dfg.downcast::<&data::InsertValue>(inst)
            && let Some(result) = func.dfg.inst_result(inst)
        {
            writes.push((
                result,
                shape::const_u32(&func.dfg, *insert.idx()),
                *insert.value(),
            ));
        } else if let Some(make) = func.dfg.downcast::<&data::AggMake>(inst)
            && let Some(result) = func.dfg.inst_result(inst)
        {
            writes.extend(
                (0..)
                    .zip(make.values())
                    .map(|(index, &value)| (result, Some(index), value)),
            );
        }
    }
    let count = writes
        .into_iter()
        .filter_map(|(result, index, value)| {
            if !scalarizable[result] {
                return None;
            }
            let aggregate_ty = func.dfg.value_ty(result);
            if !func.dfg.value_ty(value).is_integral()
                || !shape::is_supported_aggregate_ty(func.ctx(), aggregate_ty)
            {
                return None;
            }
            let load_inst = func.dfg.value_inst(value)?;
            let load = func.dfg.downcast::<&data::ObjLoad>(load_inst)?;
            let projection_inst = func.dfg.value_inst(*load.object())?;
            let projection = func.dfg.downcast::<&data::ObjProj>(projection_inst)?;
            let [object, field] = projection.values().as_slice() else {
                return None;
            };
            let field = shape::const_u32(&func.dfg, *field)?;
            (index == Some(field)
                && objref_element_ty(func.ctx(), func.dfg.value_ty(*object)) == Some(aggregate_ty)
                && loads.remove(&load_inst))
            .then_some(())
        })
        .count();
    (count, eligible_returns)
}

fn is_scalarizable_aggregate_value(func: &Function, value: sonatina_ir::ValueId) -> bool {
    shape::is_supported_scalar_shape_ty(func.ctx(), func.dfg.value_ty(value))
}

fn compute_scalarization_benefit_score(summary: ScalarizationBenefitSummary) -> i32 {
    let mut score = 0;
    if summary.has_object_opportunity() {
        score += (summary.local_object_arg_count as i32 * 4)
            + (summary.fresh_object_return_count as i32 * 5)
            + (summary.object_store_count.min(4) as i32 * 2)
            + summary.object_load_count.min(4) as i32
            + summary.object_slice_count.min(4) as i32
            + (summary.enum_object_op_count.min(4) as i32 * 2);
    }
    if summary.has_aggregate_value_opportunity() {
        score += (summary.aggregate_insert_count.min(6) as i32 * 2)
            + summary.aggregate_extract_count.min(6) as i32
            + (summary.aggregate_return_count.min(2) as i32 * 5);
    }
    score
}
