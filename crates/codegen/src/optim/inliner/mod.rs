use std::collections::BTreeSet;

use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;
use sonatina_ir::{
    BlockId, ControlFlowGraph, Function, InstDowncast, InstId, LoopUnrollHint, Module, Value,
    inst::control_flow,
    module::{FuncHints, FuncRef},
};

use crate::{
    analysis::func_behavior::blocks_that_may_reach_commit, domtree::DomTree,
    loop_analysis::LoopTree, module_analysis, transform::aggregate::scalarize::AggregateScalarize,
};

use super::{
    aggregate::{collect_local_object_arg_info_with_effects, compute_object_effect_summaries},
    dead_func::{collect_object_roots, non_call_func_ref},
    inst_size,
};

mod cost;
mod full;
mod rewrite;
mod trivial;

#[derive(Clone, Copy)]
struct CallSite {
    call_inst: InstId,
    callee: FuncRef,
    arg_count: usize,
    result_count: usize,
    returns_to_caller: bool,
    callee_may_commit: bool,
    continuation_may_commit: bool,
    in_loop: bool,
    in_unrolled_loop: bool,
}

#[derive(Default)]
struct CallChanges {
    removed: SmallVec<[FuncRef; 1]>,
    added: SmallVec<[FuncRef; 1]>,
}

impl CallChanges {
    fn apply(self, counts: &mut FxHashMap<FuncRef, usize>) {
        for callee in self.removed {
            *counts.get_mut(&callee).expect("call was counted") -= 1;
        }
        for callee in self.added {
            *counts.entry(callee).or_default() += 1;
        }
    }
}

/// The functions inlined to create each call site, as LLVM's inliner keeps
/// them. A caller outside a recursive cycle would otherwise inline one
/// member, then the members its body calls, and so on, unrolling the
/// recursion until the growth budget runs out. Only inlining a function in a
/// cycle is recorded, as only those can recur along a chain.
#[derive(Default)]
struct InlineHistory {
    /// Each inlined function and the history of the site it was inlined at.
    chains: Vec<(FuncRef, Option<usize>)>,
    sites: FxHashMap<(FuncRef, InstId), usize>,
}

impl InlineHistory {
    /// Whether inlining `callee` at `call_inst` in `caller` repeats a
    /// function already inlined to create that call.
    fn contains(&self, caller: FuncRef, call_inst: InstId, callee: FuncRef) -> bool {
        let mut chain = self.sites.get(&(caller, call_inst)).copied();
        while let Some(index) = chain {
            let (inlined, parent) = self.chains[index];
            if inlined == callee {
                return true;
            }
            chain = parent;
        }
        false
    }

    /// Records that inlining `callee` at `call_inst` in `caller` created the
    /// caller's calls that `before`, its calls until then, lacks.
    fn record(
        &mut self,
        module: &Module,
        caller: FuncRef,
        call_inst: InstId,
        callee: FuncRef,
        before: &FxHashMap<InstId, FuncRef>,
    ) {
        let parent = self.sites.get(&(caller, call_inst)).copied();
        self.chains.push((callee, parent));
        let chain = self.chains.len() - 1;
        for (inst, target) in calls_of(module, caller) {
            if before.get(&inst) != Some(&target) {
                self.sites.insert((caller, inst), chain);
            }
        }
    }
}

/// The calls of `func`, with their callees.
fn calls_of(module: &Module, func: FuncRef) -> FxHashMap<InstId, FuncRef> {
    module.func_store.view(func, |func| {
        func.layout
            .iter_block()
            .flat_map(|block| func.layout.iter_inst(block))
            .filter_map(|inst| Some((inst, func.dfg.call_info(inst)?.callee())))
            .collect()
    })
}

#[derive(Clone, Copy, Debug)]
pub struct InlinerConfig {
    pub enable_noop: bool,
    pub enable_return_alias: bool,
    pub enable_wrapper_rewrite: bool,
    pub enable_single_block_splice: bool,

    /// The ordinary splice limit, including casts. Single-use callees
    /// can exceed it unless an enclosing unroll risks a large duplication.
    pub splice_max_insts: usize,
    pub splice_require_pure: bool,

    pub enable_full_inliner: bool,

    pub max_inlinee_blocks: usize,
    pub max_inlinee_insts: usize,
    /// Size the casts that native code for the module's target, a Cranelift
    /// target or wasm32, lowers to nothing
    /// ([`is_free_cast`](crate::isa::native::is_free_cast)) as zero for the
    /// size caps and the cost model. The growth budgets and the single-use
    /// caller cap still count them: they bound the IR inlining adds.
    pub free_casts: bool,
    /// Net instructions one inliner run may add to a caller; zero is no limit.
    /// `inline(always)` callees neither count against nor spend it.
    pub max_growth_per_caller: usize,
    /// Net instructions one inliner run may add to the module; zero is no
    /// limit. A pipeline that runs the inliner repeatedly allows this per run.
    /// `inline(always)` callees neither count against nor spend it.
    pub max_total_growth: usize,
    /// Levels of nested inlining one inliner run allows: a callee into which
    /// inlines nest this deep stays a call; zero is no limit. An
    /// `inline(always)` callee adds no level, only the levels inlined into it.
    pub max_inline_depth: usize,
    pub allow_inline_recursive: bool,
    /// Instructions a call site costs beyond the call itself: pushing the
    /// return address and callee, the jumps, and shuffling arguments and
    /// results. Inlining removes them, so they are credited against its
    /// growth, and a callee no larger than a call spends no budget.
    pub call_site_insts: usize,

    /// Prefer removable single-use callees up to this resulting caller size.
    /// In a loop marked for unrolling, both this preference and the
    /// single-use splice exemption require two copies of the callee
    /// alone to fit. The unroller budgets actual expansion separately.
    /// Zero disables the preference. Growth budgets charge only net module growth.
    pub max_single_use_caller_insts: usize,

    pub inline_threshold: i32,
    pub inline_threshold_cold: i32,
    pub small_function_block_limit: usize,
    pub small_function_inst_limit: usize,
    pub small_function_bonus: i32,
    pub callsite_known_arg_use_bonus: i32,
    pub callsite_known_arg_bonus_cap: i32,
    pub single_use_bonus: i32,
    pub leaf_bonus: i32,
    pub call_overhead_bonus: i32,
    pub call_return_overhead_bonus: i32,
    pub call_arg_shuffle_bonus: i32,
    pub call_result_shuffle_bonus: i32,
    /// Extra multiples of the call overhead bonuses credited to a call inside
    /// a loop of its caller, which pays that overhead on every iteration.
    pub loop_call_overhead_scale: i32,
    pub duplicated_block_penalty: i32,
    pub multi_use_inst_free_allowance: usize,
    pub multi_use_excess_inst_penalty: i32,
    /// Charge a call inside a loop of its caller no
    /// `multi_use_excess_inst_penalty`: inlining copies the callee once, while
    /// the call pays its overhead on every iteration. The size caps, the depth
    /// limit and the growth budgets still bound the copies.
    pub loop_calls_skip_multi_use_penalty: bool,
    pub loop_penalty: i32,
    /// Waive `loop_penalty` for small private callees when a call site passes
    /// known immediate arguments that flow into a loop branch/switch condition,
    /// while still enforcing size, depth, and growth budgets.
    pub specialize_const_loop_callees: bool,
    pub scalarization_bonus_cap: i32,
    pub scalarization_helper_cluster_bonus: i32,
}

impl InlinerConfig {
    // A single static use can be copied by unrolling. Bound the duplicated
    // body without charging for unrelated code outside the loop.
    fn single_use_fits_unroll(&self, callee_insts: usize, in_unrolled_loop: bool) -> bool {
        !in_unrolled_loop || callee_insts <= self.max_single_use_caller_insts / 2
    }
}

impl Default for InlinerConfig {
    fn default() -> Self {
        Self {
            enable_noop: true,
            enable_return_alias: true,
            enable_wrapper_rewrite: true,
            enable_single_block_splice: true,

            splice_max_insts: 6,
            splice_require_pure: false,

            enable_full_inliner: false,

            max_inlinee_blocks: 0,
            max_inlinee_insts: 0,
            free_casts: false,
            max_growth_per_caller: 0,
            max_total_growth: 0,
            max_inline_depth: 8,
            allow_inline_recursive: false,
            call_site_insts: 0,

            max_single_use_caller_insts: 1024,

            inline_threshold: 24,
            inline_threshold_cold: 12,
            small_function_block_limit: 0,
            small_function_inst_limit: 0,
            small_function_bonus: 0,
            callsite_known_arg_use_bonus: 0,
            callsite_known_arg_bonus_cap: 0,
            single_use_bonus: 12,
            leaf_bonus: 4,
            call_overhead_bonus: 6,
            call_return_overhead_bonus: 0,
            call_arg_shuffle_bonus: 0,
            call_result_shuffle_bonus: 0,
            loop_call_overhead_scale: 0,
            duplicated_block_penalty: 1,
            multi_use_inst_free_allowance: 5,
            multi_use_excess_inst_penalty: 1,
            loop_calls_skip_multi_use_penalty: false,
            loop_penalty: 20,
            specialize_const_loop_callees: false,
            scalarization_bonus_cap: 10,
            scalarization_helper_cluster_bonus: 4,
        }
    }
}

#[derive(Default)]
pub struct InlineStats {
    /// Whether any inline transformation mutated the module.
    pub changed: bool,
    pub calls_removed: usize,
    pub calls_rewritten: usize,
    pub calls_spliced: usize,
    pub skipped_no_body: usize,
    pub skipped_multi_block: usize,
    pub skipped_non_straight_line: usize,
    pub skipped_not_pure: usize,
    pub skipped_effectful: usize,
    pub skipped_too_large: usize,

    pub full_calls_inlined: usize,
    pub full_blocks_cloned: usize,
    pub full_insts_cloned: usize,
    pub full_phi_fixups: usize,
    pub skipped_recursive_scc: usize,
    /// Calls to a function that inlining it already produced along the same
    /// chain, which would unroll its recursion.
    pub skipped_inline_history: usize,
    pub skipped_recursive_guard: usize,
    /// Calls to a callee over the block or instruction cap. A deferred
    /// block check after specialization follows depth and growth checks.
    pub skipped_inlinee_size: usize,
    /// Calls to a callee at the inline depth limit.
    pub skipped_depth: usize,
    /// Calls whose growth the caller's budget for the run cannot afford.
    pub skipped_caller_growth: usize,
    /// Calls whose growth the module's budget for the run cannot afford.
    pub skipped_module_growth: usize,
    pub skipped_cost: usize,
    pub skipped_noinline_hint: usize,
    /// Calls from a caller that is not cold to a cold callee.
    pub skipped_cold_callee: usize,
    pub skipped_sig_mismatch: usize,
    pub skipped_callsite_unreachable: usize,
}

pub struct Inliner {
    pub config: InlinerConfig,
    /// Kept across runs, as a pipeline inlines again after cleanup.
    history: InlineHistory,
}

impl Inliner {
    pub fn new(config: InlinerConfig) -> Self {
        Self {
            config,
            history: InlineHistory::default(),
        }
    }

    pub fn run(&mut self, module: &mut Module) -> InlineStats {
        const MAX_ITERS: usize = 8;
        let mut stats = InlineStats::default();
        let mut any_changed = false;

        let mut total_growth = 0usize;
        let mut inline_depth_by_func: FxHashMap<FuncRef, usize> = FxHashMap::default();
        let mut growth_by_caller: FxHashMap<FuncRef, usize> = FxHashMap::default();
        let mut forced_recursive_callers: FxHashSet<FuncRef> = FxHashSet::default();

        // Inlining can copy these references, but cannot introduce a new target.
        // Keep even references in dead bodies conservatively until ordinary DFE.
        let mut retained_funcs: FxHashSet<_> = collect_object_roots(module).into_iter().collect();
        for func_ref in module.funcs() {
            module.func_store.view(func_ref, |func| {
                for block in func.layout.iter_block() {
                    for inst in func.layout.iter_inst(block) {
                        if let Some(target) = non_call_func_ref(func, inst) {
                            retained_funcs.insert(target);
                        }
                    }
                }
            });
        }

        // Callee bodies found rewriteable for full inlining. Only callers are
        // edited, and each edit drops that caller's entry.
        let mut validated_callees: FxHashSet<cost::SummaryKey> = FxHashSet::default();
        let mut iter = 0;
        while iter < MAX_ITERS {
            let funcs = module.funcs();
            let (sites_by_caller, mut call_counts) = collect_iteration_call_data(module, &funcs);
            let analysis = module_analysis::analyze_module(module);
            let object_effects = self
                .config
                .enable_full_inliner
                .then(|| compute_object_effect_summaries(module));
            let local_object_args = object_effects
                .as_ref()
                .map(|effects| collect_local_object_arg_info_with_effects(module, effects));
            let caller_order = caller_order_bottom_up_scc(&funcs, &analysis);
            let recursive_snapshots = collect_recursive_snapshots(module, &funcs, &analysis);
            // A frozen recursive body may reintroduce a call after the live
            // body's last call was inlined. It cannot earn definition-removal
            // credit while that snapshot remains available for cloning.
            for snapshot in recursive_snapshots.values() {
                for block in snapshot.layout.iter_block() {
                    for inst in snapshot.layout.iter_inst(block) {
                        if let Some(call) = snapshot.dfg.call_info(inst) {
                            retained_funcs.insert(call.callee());
                        }
                    }
                }
            }
            let depth_at_iter_start = inline_depth_by_func.clone();
            let mut inlinee_summaries = cost::SummaryCache::default();
            // Recursive snapshots are taken afresh each iteration.
            validated_callees.retain(|key| matches!(key, cost::SummaryKey::Live(_)));

            let mut changed = false;
            for caller_ref in caller_order {
                let caller_hints = module.ctx.func_hints(caller_ref);
                let caller_cold = caller_hints.contains(FuncHints::COLD);
                let mut reachable_blocks: Option<FxHashSet<BlockId>> = None;
                let mut forced_recursive_inline_succeeded = false;
                let sites = sites_by_caller
                    .get(&caller_ref)
                    .cloned()
                    .unwrap_or_default();

                for site in sites {
                    // Earlier inlining may have deleted later callsites in this snapshot,
                    // for example when a terminating splice truncates the block.
                    if !module.func_store.view(caller_ref, |caller| {
                        caller.layout.is_inst_inserted(site.call_inst)
                    }) {
                        continue;
                    }

                    let hints = module.ctx.func_hints(site.callee);
                    if hints.contains(FuncHints::NOINLINE) {
                        stats.skipped_noinline_hint += 1;
                        continue;
                    }
                    let always_inline = hints.contains(FuncHints::ALWAYSINLINE);
                    // A cold callee stays out of line, where its call keeps
                    // marking the path to it unlikely.
                    if hints.contains(FuncHints::COLD) && !caller_cold && !always_inline {
                        stats.skipped_cold_callee += 1;
                        continue;
                    }

                    let recursive_callsite =
                        is_recursive_callsite(&analysis, caller_ref, site.callee);
                    if recursive_callsite
                        && always_inline
                        && forced_recursive_callers.contains(&caller_ref)
                    {
                        stats.skipped_recursive_guard += 1;
                        continue;
                    }
                    if recursive_callsite && !self.config.allow_inline_recursive && !always_inline {
                        stats.skipped_recursive_scc += 1;
                        continue;
                    }
                    if self
                        .history
                        .contains(caller_ref, site.call_inst, site.callee)
                    {
                        stats.skipped_inline_history += 1;
                        continue;
                    }
                    let calls_before = analysis
                        .scc
                        .scc_info(analysis.scc.scc_ref(site.callee))
                        .is_cycle
                        .then(|| calls_of(module, caller_ref));
                    let snapshot_callee = recursive_callsite.then(|| {
                        recursive_snapshots
                            .get(&site.callee)
                            .expect("recursive callsites should have iteration snapshots")
                    });

                    let callee_calls = call_counts.get(&site.callee).copied().unwrap_or(0);
                    let (known_arg_mask, known_args, result_used) =
                        module.func_store.view(caller_ref, |caller| {
                            (
                                callsite_known_arg_mask(caller, site.call_inst),
                                callsite_known_args(caller, site.call_inst),
                                matches!(caller.dfg.inst_results(site.call_inst), [result] if caller.dfg.users_num(*result) != 0),
                            )
                        });

                    // Caller uses and callee definitions constrain each other:
                    // a second, non-scalarizable result can keep a shared use alive.
                    let mut scalarizable_returns = vec![true; site.result_count];
                    let reconstruction_insts = loop {
                        let (count, eligible_returns) = snapshot_callee.map_or_else(
                            || {
                                module.func_store.view(site.callee, |callee| {
                                    cost::loaded_field_reconstruction(callee, &scalarizable_returns)
                                })
                            },
                            |callee| {
                                cost::loaded_field_reconstruction(callee, &scalarizable_returns)
                            },
                        );
                        if count == 0 {
                            break 0;
                        }
                        let closed_returns = module.func_store.view(caller_ref, |caller| {
                            AggregateScalarize::default().scalarizable_call_results(
                                caller,
                                site.call_inst,
                                &eligible_returns,
                            )
                        });
                        if closed_returns == scalarizable_returns {
                            break count;
                        }
                        scalarizable_returns = closed_returns;
                    };

                    let splice_site = trivial::SpliceSite {
                        callee_calls,
                        in_unrolled_loop: site.in_unrolled_loop && !always_inline,
                        reconstruction_insts,
                        local_arg: !recursive_callsite
                            && self.config.scalarization_bonus_cap > 0
                            && local_object_args
                                .as_ref()
                                .and_then(|a| a.get(&site.callee))
                                .is_some_and(|args| args.contains_key(&0)),
                        // Constant indices alone let the pack fold. Since splicing
                        // bypasses the growth budget, limit the extra allowance to
                        // calls where a known argument may also simplify the fields.
                        projects_result: callee_calls > 1
                            && !recursive_callsite
                            && result_used
                            && !known_args.is_empty()
                            && self.config.enable_single_block_splice
                            && module.func_store.view(caller_ref, |caller| {
                                trivial::only_projects_result(caller, site.call_inst)
                            }),
                    };
                    let trivial_plan = if let Some(callee) = snapshot_callee {
                        trivial::analyze_callee(
                            module,
                            site.callee,
                            callee,
                            splice_site,
                            &self.config,
                            &mut stats,
                        )
                    } else {
                        module.func_store.view(site.callee, |callee| {
                            trivial::analyze_callee(
                                module,
                                site.callee,
                                callee,
                                splice_site,
                                &self.config,
                                &mut stats,
                            )
                        })
                    };
                    let trivial_plan_changes_cfg = trivial_plan
                        .as_ref()
                        .is_some_and(trivial::summary_changes_cfg);
                    let trivial_changes = if let Some(plan_summary) = trivial_plan {
                        let plan = snapshot_callee.map_or_else(
                            || {
                                module.func_store.view(site.callee, |callee| {
                                    trivial::materialize_plan(callee, &plan_summary)
                                })
                            },
                            |callee| trivial::materialize_plan(callee, &plan_summary),
                        );
                        module.func_store.modify(caller_ref, |caller| {
                            trivial::apply_plan(caller, site.call_inst, plan, &mut stats)
                        })
                    } else {
                        None
                    };
                    if let Some(changes) = trivial_changes {
                        changed = true;
                        changes.apply(&mut call_counts);
                        if let Some(before) = &calls_before {
                            self.history.record(
                                module,
                                caller_ref,
                                site.call_inst,
                                site.callee,
                                before,
                            );
                        }
                        inlinee_summaries.invalidate(cost::SummaryKey::Live(caller_ref));
                        validated_callees.remove(&cost::SummaryKey::Live(caller_ref));
                        forced_recursive_inline_succeeded |= recursive_callsite && always_inline;
                        // Most trivial plans don't change CFG reachability.
                        // Terminator splicing can make reachable blocks unreachable.
                        if trivial_plan_changes_cfg {
                            reachable_blocks = None;
                        }
                        continue;
                    }

                    if !self.config.enable_full_inliner {
                        continue;
                    }

                    // A forced caller is copied into each of its callers, so
                    // its one call is not a single use: absorbing the callee
                    // would copy it, unbudgeted, into all of them. Once the
                    // caller is inlined and removed, a copy left in its only
                    // caller is a single use.
                    let callee_removable = callee_calls == 1
                        && !caller_hints.contains(FuncHints::ALWAYSINLINE)
                        && module.ctx.func_linkage(site.callee).is_private()
                        && !retained_funcs.contains(&site.callee)
                        && !recursive_callsite;

                    let decision = cost::decide_inline(
                        module,
                        &mut inlinee_summaries,
                        snapshot_callee,
                        recursive_callsite,
                        cost::InlineDecisionContext {
                            module_info: &analysis,
                            local_object_args: local_object_args.as_ref(),
                            object_effects: object_effects.as_ref(),
                            known_args: &known_args,
                            result_used,
                        },
                        cost::InlineRequest {
                            callee_ref: site.callee,
                            callee_call_count: callee_calls,
                            callee_removable,
                            caller_insts: if callee_removable {
                                module.func_store.view(caller_ref, |func| {
                                    func.layout
                                        .iter_all_insts()
                                        .map(|inst| inst_size(func, inst))
                                        .sum()
                                })
                            } else {
                                0
                            },
                            caller_growth: growth_by_caller.get(&caller_ref).copied().unwrap_or(0),
                            total_growth,
                            callee_depth: if recursive_callsite {
                                depth_at_iter_start.get(&site.callee).copied().unwrap_or(0)
                            } else {
                                inline_depth_by_func.get(&site.callee).copied().unwrap_or(0)
                            },
                            call_arg_count: site.arg_count,
                            call_result_count: site.result_count,
                            reconstruction_insts,
                            call_returns_to_caller: site.returns_to_caller,
                            call_callee_may_commit: site.callee_may_commit,
                            call_continuation_may_commit: site.continuation_may_commit,
                            call_in_loop: site.in_loop,
                            call_in_unrolled_loop: site.in_unrolled_loop,
                            known_arg_mask,
                        },
                        &self.config,
                    );

                    let cost::InlineDecision::Inline(plan) = decision else {
                        apply_inline_skip(decision, &mut stats);
                        continue;
                    };

                    let Some(mut caller_func) = module.func_store.remove(caller_ref) else {
                        stats.skipped_no_body += 1;
                        continue;
                    };

                    let Some(call_block) = caller_func.layout.try_inst_block(site.call_inst) else {
                        module.func_store.restore(caller_ref, caller_func);
                        continue;
                    };

                    if !reachable_blocks
                        .get_or_insert_with(|| compute_reachable_blocks(&caller_func))
                        .contains(&call_block)
                    {
                        stats.skipped_callsite_unreachable += 1;
                        module.func_store.restore(caller_ref, caller_func);
                        continue;
                    }

                    let full_result = if let Some(callee) = snapshot_callee {
                        full::try_inline_callsite_full(
                            module,
                            &mut caller_func,
                            site.call_inst,
                            site.callee,
                            (cost::SummaryKey::Snapshot(site.callee), callee),
                            &mut validated_callees,
                        )
                    } else {
                        module.func_store.view(site.callee, |callee| {
                            full::try_inline_callsite_full(
                                module,
                                &mut caller_func,
                                site.call_inst,
                                site.callee,
                                (cost::SummaryKey::Live(site.callee), callee),
                                &mut validated_callees,
                            )
                        })
                    };
                    module.func_store.restore(caller_ref, caller_func);

                    match full_result {
                        Ok(result) => {
                            changed = true;
                            result.call_changes.apply(&mut call_counts);
                            if let Some(before) = &calls_before {
                                self.history.record(
                                    module,
                                    caller_ref,
                                    site.call_inst,
                                    site.callee,
                                    before,
                                );
                            }
                            inlinee_summaries.invalidate(cost::SummaryKey::Live(caller_ref));
                            validated_callees.remove(&cost::SummaryKey::Live(caller_ref));
                            forced_recursive_inline_succeeded |=
                                recursive_callsite && always_inline;

                            stats.full_calls_inlined += 1;
                            stats.full_blocks_cloned += result.blocks_cloned;
                            stats.full_insts_cloned += result.insts_cloned;
                            stats.full_phi_fixups += result.phi_fixups;

                            // Forced inlines bypass the budgets, and do not spend
                            // them either: that would starve unrelated callers.
                            let growth = if always_inline {
                                0
                            } else {
                                result
                                    .net_growth
                                    .saturating_sub(plan.removed_insts)
                                    .saturating_sub(self.config.call_site_insts)
                            };
                            *growth_by_caller.entry(caller_ref).or_insert(0) += growth;
                            total_growth += growth;

                            // A forced callee's body becomes the caller's as if
                            // written there, so it adds no level of its own:
                            // counting it would keep the caller out of its own
                            // callers until a later run. Its inlined levels
                            // still count.
                            let callee_depth =
                                inline_depth_by_func.get(&site.callee).copied().unwrap_or(0)
                                    + usize::from(!always_inline);
                            let caller_depth =
                                inline_depth_by_func.get(&caller_ref).copied().unwrap_or(0);
                            inline_depth_by_func.insert(caller_ref, caller_depth.max(callee_depth));

                            // Full inlining always splits the callsite block. If the callee
                            // can return, keep the cache and mark the continuation reachable
                            // so later callsites moved into it are still visited this iteration.
                            // If the callee never returns, old reachability may be invalid.
                            if result.cont_reachable {
                                if let Some(reachable_blocks) = reachable_blocks.as_mut() {
                                    reachable_blocks.insert(result.cont_block);
                                }
                            } else {
                                reachable_blocks = None;
                            }
                        }
                        Err(full::FullInlineFail::SignatureMismatch) => {
                            stats.skipped_sig_mismatch += 1;
                        }
                        Err(full::FullInlineFail::NoBody) => {
                            stats.skipped_no_body += 1;
                        }
                        Err(full::FullInlineFail::CallGone)
                        | Err(full::FullInlineFail::NotCall)
                        | Err(full::FullInlineFail::CalleeMismatch)
                        | Err(full::FullInlineFail::MalformedCallee) => {}
                    }
                }

                if forced_recursive_inline_succeeded {
                    forced_recursive_callers.insert(caller_ref);
                }
            }

            if !changed {
                break;
            }

            any_changed = true;
            iter += 1;
        }

        stats.changed = any_changed;
        stats
    }
}

fn apply_inline_skip(decision: cost::InlineDecision, stats: &mut InlineStats) {
    let cost::InlineDecision::Skip(reason) = decision else {
        return;
    };

    match reason {
        cost::InlineSkipReason::NoBody => stats.skipped_no_body += 1,
        cost::InlineSkipReason::RecursiveScc => stats.skipped_recursive_scc += 1,
        cost::InlineSkipReason::InlineeSize => stats.skipped_inlinee_size += 1,
        cost::InlineSkipReason::Depth => stats.skipped_depth += 1,
        cost::InlineSkipReason::CallerGrowth => stats.skipped_caller_growth += 1,
        cost::InlineSkipReason::ModuleGrowth => stats.skipped_module_growth += 1,
        cost::InlineSkipReason::Cost => stats.skipped_cost += 1,
        cost::InlineSkipReason::NoInlineHint => stats.skipped_noinline_hint += 1,
    }
}

fn collect_call_sites(func: &Function) -> Vec<CallSite> {
    let is = func.inst_set();
    let mut cfg = ControlFlowGraph::new();
    cfg.compute(func);
    let committing_blocks =
        blocks_that_may_reach_commit(func, &cfg, |func_ref| func.ctx().func_effects(func_ref));
    let mut domtree = DomTree::new();
    domtree.compute(&cfg);
    let mut loops = LoopTree::new();
    loops.compute(&cfg, &domtree);
    let mut sites = Vec::new();

    for block in func.layout.iter_block() {
        for inst_id in func.layout.iter_inst(block) {
            let inst = func.dfg.inst(inst_id);
            let Some(call) = <&control_flow::Call as InstDowncast>::downcast(is, inst) else {
                continue;
            };

            let effects = func.ctx().func_effects(*call.callee());
            // An outer unroll can duplicate the entire inner loop, even
            // when the inner loop itself has a Never hint.
            let enclosing = loops.loop_of_block(block);
            let in_unrolled_loop = func.has_loop_unroll_hints()
                && std::iter::successors(enclosing, |&lp| loops.parent_loop(lp)).any(|lp| {
                    func.loop_unroll_hint(loops.loop_header(lp)) == LoopUnrollHint::Always
                });
            sites.push(CallSite {
                call_inst: inst_id,
                callee: *call.callee(),
                arg_count: call.args().len(),
                result_count: func.dfg.inst_results(inst_id).len(),
                returns_to_caller: effects.may_return_to_caller(),
                callee_may_commit: effects.may_commit_visible_writes,
                continuation_may_commit: committing_blocks.contains(&block),
                in_loop: enclosing.is_some(),
                in_unrolled_loop,
            });
        }
    }

    sites
}

fn collect_iteration_call_data(
    module: &Module,
    funcs: &[FuncRef],
) -> (FxHashMap<FuncRef, Vec<CallSite>>, FxHashMap<FuncRef, usize>) {
    let mut sites_by_caller: FxHashMap<FuncRef, Vec<CallSite>> = FxHashMap::default();
    let mut counts: FxHashMap<FuncRef, usize> = FxHashMap::default();

    for &caller in funcs {
        let sites = module.func_store.view(caller, collect_call_sites);
        for site in &sites {
            *counts.entry(site.callee).or_insert(0) += 1;
        }
        sites_by_caller.insert(caller, sites);
    }

    (sites_by_caller, counts)
}

fn callsite_known_arg_mask(func: &Function, call_inst: InstId) -> u128 {
    let Some(call) = func.dfg.cast_call(call_inst) else {
        return 0;
    };

    call.args()
        .iter()
        .take(u128::BITS as usize)
        .enumerate()
        .fold(0, |mask, (index, &arg)| {
            if matches!(
                func.dfg.value(arg),
                Value::Immediate { .. } | Value::Global { .. } | Value::Zero { .. }
            ) {
                mask | (1u128 << index)
            } else {
                mask
            }
        })
}

/// The call's immediate arguments, by index.
fn callsite_known_args(func: &Function, call_inst: InstId) -> cost::KnownArgs {
    let Some(call) = func.dfg.cast_call(call_inst) else {
        return cost::KnownArgs::new();
    };
    call.args()
        .iter()
        .enumerate()
        .filter_map(|(index, &arg)| func.dfg.value_const_imm(arg).map(|imm| (index, imm)))
        .collect()
}

fn compute_reachable_blocks(func: &Function) -> FxHashSet<BlockId> {
    let mut cfg = ControlFlowGraph::default();
    cfg.compute(func);
    cfg.post_order().collect()
}

fn is_recursive_callsite(
    analysis: &module_analysis::ModuleInfo,
    caller_ref: FuncRef,
    callee_ref: FuncRef,
) -> bool {
    let caller_scc = analysis.scc.scc_ref(caller_ref);
    caller_scc == analysis.scc.scc_ref(callee_ref) && analysis.scc.scc_info(caller_scc).is_cycle
}

fn collect_recursive_snapshots(
    module: &Module,
    funcs: &[FuncRef],
    analysis: &module_analysis::ModuleInfo,
) -> FxHashMap<FuncRef, Function> {
    let mut snapshots = FxHashMap::default();
    for &func_ref in funcs {
        if !analysis
            .scc
            .scc_info(analysis.scc.scc_ref(func_ref))
            .is_cycle
        {
            continue;
        }

        let func = module.func_store.view(func_ref, |func| func.clone());
        snapshots.insert(func_ref, func);
    }
    snapshots
}

fn caller_order_bottom_up_scc(
    funcs: &[FuncRef],
    analysis: &module_analysis::ModuleInfo,
) -> Vec<FuncRef> {
    let mut funcs_by_scc: FxHashMap<module_analysis::SccRef, Vec<FuncRef>> = FxHashMap::default();
    let mut succ_sccs: FxHashMap<module_analysis::SccRef, Vec<module_analysis::SccRef>> =
        FxHashMap::default();
    let mut indegree: FxHashMap<module_analysis::SccRef, usize> = FxHashMap::default();

    for &func_ref in funcs {
        let scc_ref = analysis.scc.scc_ref(func_ref);
        funcs_by_scc.entry(scc_ref).or_default().push(func_ref);
        succ_sccs.entry(scc_ref).or_default();
        indegree.entry(scc_ref).or_insert(0);
    }

    for component in funcs_by_scc.values_mut() {
        component.sort_unstable_by_key(|func_ref| func_ref.as_u32());
    }

    for &caller in funcs {
        let from_scc = analysis.scc.scc_ref(caller);
        for &callee in analysis.call_graph.callee_of(caller) {
            let to_scc = analysis.scc.scc_ref(callee);
            if from_scc == to_scc || !funcs_by_scc.contains_key(&to_scc) {
                continue;
            }
            succ_sccs.entry(from_scc).or_default().push(to_scc);
        }
    }

    for succs in succ_sccs.values_mut() {
        succs.sort_unstable_by_key(|scc_ref| scc_ref.as_u32());
        succs.dedup();
        for &succ in succs.iter() {
            *indegree
                .get_mut(&succ)
                .expect("all SCCs in edge list should have indegree slots") += 1;
        }
    }

    let mut ready: BTreeSet<module_analysis::SccRef> = BTreeSet::new();
    for (&scc_ref, &deg) in &indegree {
        if deg == 0 {
            ready.insert(scc_ref);
        }
    }

    let mut topo = Vec::with_capacity(indegree.len());
    while let Some(scc_ref) = ready.pop_first() {
        topo.push(scc_ref);
        for &succ in succ_sccs.get(&scc_ref).into_iter().flatten() {
            let deg = indegree
                .get_mut(&succ)
                .expect("all SCC successors should have indegree slots");
            *deg -= 1;
            if *deg == 0 {
                ready.insert(succ);
            }
        }
    }
    debug_assert_eq!(topo.len(), indegree.len());

    let mut ordered_funcs = Vec::with_capacity(funcs.len());
    for scc_ref in topo.into_iter().rev() {
        ordered_funcs.extend(funcs_by_scc.get(&scc_ref).into_iter().flatten().copied());
    }
    ordered_funcs
}

#[cfg(test)]
mod tests {
    use super::{
        InlineStats, InlinerConfig, collect_iteration_call_data, cost::SummaryKey, full, trivial,
    };
    use crate::analysis::func_behavior;
    use rustc_hash::FxHashSet;
    use sonatina_verifier::{VerificationLevel, VerifierConfig, verify_module};

    #[test]
    fn trivial_call_changes_match_rewritten_ir() {
        for (callee, call) in [
            (
                "func private %callee() {\nblock0:\n    return;\n}",
                "call %callee;",
            ),
            (
                "func private %callee(v0.i256) -> i256 {\nblock0:\n    return v0;\n}",
                "v1.i256 = call %callee v0;",
            ),
            (
                "func private %callee(v0.i256) -> i256 {\nblock0:\n    v1.i256 = call %target v0;\n    return v1;\n}",
                "v1.i256 = call %callee v0;",
            ),
            (
                "func private %callee(v0.i256) -> i256 {\nblock0:\n    v1.i256 = add v0 1.i256;\n    v2.i256 = call %target v1;\n    v3.i256 = add v2 2.i256;\n    return v3;\n}",
                "v1.i256 = call %callee v0;",
            ),
            (
                "func private %callee(v0.i256) {\nblock0:\n    v1.i256 = call %target v0;\n    evm_revert 0.i256 0.i256;\n}",
                "call %callee v0;",
            ),
        ] {
            let source = format!(
                r#"
target = "evm-ethereum-osaka"
func private %target(v0.i256) -> i256 {{
    block0:
        return v0;
}}
{callee}
func public %caller(v0.i256) {{
    block0:
        {call}
        v2.i256 = call %target v0;
        return;
}}
"#
            );
            let module = sonatina_parser::parse_module(&source).unwrap().module;
            func_behavior::analyze_module(&module);
            let funcs = module.funcs();
            let (sites, mut counts) = collect_iteration_call_data(&module, &funcs);
            let caller = *funcs.last().unwrap();
            let site = sites[&caller][0];
            let mut stats = InlineStats::default();
            let plan = module.func_store.view(site.callee, |callee| {
                let summary = trivial::analyze_callee(
                    &module,
                    site.callee,
                    callee,
                    trivial::SpliceSite {
                        callee_calls: counts[&site.callee],
                        in_unrolled_loop: site.in_unrolled_loop,
                        reconstruction_insts: 0,
                        projects_result: false,
                        local_arg: false,
                    },
                    &InlinerConfig::default(),
                    &mut stats,
                )
                .expect("fixture should admit a trivial rewrite");
                trivial::materialize_plan(callee, &summary)
            });
            let changes = module.func_store.modify(caller, |func| {
                trivial::apply_plan(func, site.call_inst, plan, &mut stats).unwrap()
            });
            changes.apply(&mut counts);
            counts.retain(|_, count| *count != 0);
            let (_, actual_counts) = collect_iteration_call_data(&module, &funcs);
            assert_eq!(counts, actual_counts, "{source}");
            let report =
                verify_module(&module, &VerifierConfig::for_level(VerificationLevel::Full));
            assert!(!report.has_errors(), "{report}");
        }
    }

    #[test]
    fn full_call_changes_match_rewritten_ir() {
        for (callee, caller) in [
            (
                "func private %callee(v0.i256) {\nblock0:\n    evm_revert 0.i256 0.i256;\n}",
                "block0:\n    call %callee v0;\n    v2.i256 = call %target v0;\n    return;",
            ),
            (
                "func private %callee(v0.i256) {\nblock0:\n    v1.i256 = call %target v0;\n    evm_revert 0.i256 0.i256;\n}",
                "block0:\n    v1.i1 = lt v0 1.i256;\n    br v1 block1 block3;\nblock1:\n    call %callee v0;\n    jump block2;\nblock2:\n    v2.i256 = call %target v0;\n    jump block3;\nblock3:\n    v3.i256 = call %target v0;\n    return;",
            ),
            (
                "func private %callee(v0.i256) -> i256 {\nblock0:\n    v1.i256 = call %target v0;\n    return v1;\n}",
                "block0:\n    v1.i256 = call %callee v0;\n    v2.i256 = call %target v1;\n    return;",
            ),
        ] {
            let source = format!(
                r#"
target = "evm-ethereum-osaka"
func private %target(v0.i256) -> i256 {{
    block0:
        return v0;
}}
{callee}
func public %caller(v0.i256) {{
{caller}
}}
"#
            );
            let module = sonatina_parser::parse_module(&source).unwrap().module;
            func_behavior::analyze_module(&module);
            let funcs = module.funcs();
            let func = |name: &str| {
                funcs
                    .iter()
                    .copied()
                    .find(|&func| module.ctx.func_sig(func, |sig| sig.name() == name))
                    .unwrap()
            };
            let (callee, caller) = (func("callee"), func("caller"));
            let (sites, mut counts) = collect_iteration_call_data(&module, &funcs);
            let site = sites[&caller]
                .iter()
                .find(|site| site.callee == callee)
                .unwrap();
            let mut caller_func = module.func_store.remove(caller).unwrap();
            let result = module
                .func_store
                .view(callee, |callee_func| {
                    full::try_inline_callsite_full(
                        &module,
                        &mut caller_func,
                        site.call_inst,
                        callee,
                        (SummaryKey::Live(callee), callee_func),
                        &mut FxHashSet::default(),
                    )
                })
                .expect("fixture inlines");
            module.func_store.restore(caller, caller_func);
            result.call_changes.apply(&mut counts);
            counts.retain(|_, count| *count != 0);
            let (_, actual_counts) = collect_iteration_call_data(&module, &funcs);
            assert_eq!(counts, actual_counts, "{source}");
            let report =
                verify_module(&module, &VerifierConfig::for_level(VerificationLevel::Full));
            assert!(!report.has_errors(), "{report}");
        }
    }
}
