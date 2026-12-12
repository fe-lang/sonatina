use cranelift_entity::{EntityRef, SecondaryMap};
use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;
use sonatina_ir::{
    AccessKind, AccessLoc, BlockId, Function, InstId, InstSetExt, Module, ValueId,
    cfg::ControlFlowGraph,
    inst::evm::inst_set::EvmInstKind,
    isa::{
        Isa,
        evm::{Evm, space::MEMORY},
    },
    module::{FuncRef, ModuleCtx},
};

use crate::{
    bitset::BitSet,
    module_analysis::{CallGraphSchedule, SccRef},
    object::lowering::FixedMallocRule,
};

use super::{
    super::{
        EvmBackend, heap_plan, malloc_plan,
        memory_plan::{
            self, BackendSpillPlan, BackendSpillReserve, FinalScratchReserveRange, FuncPreAnalysis,
            StableMode, WORD_BYTES, expect_func_entry,
        },
        prepare::{
            ArenaBaseFacts, SectionMemoryLayout, choose_arena_base,
            compute_return_escape_caller_clamp_words, function_free_ptr_slot_facts, value_imm_u32,
        },
        private_malloc::{
            PrivateMallocUseAnalysis, malloc_private_uses_are_compatible_with_fixed_base,
        },
        ptr_escape::PtrEscapeSummaries,
        ptr_provenance::Provenance,
        static_arena_alloc::{
            BlockLiveSegment, LiveRegion, PackedObject, StackObjId, compute_block_order,
            pack_objects_presorted,
        },
    },
    free_ptr_floor::{
        CallFreePtrEffect, ProgramFreePtrFloorInput, compute_call_free_ptr_effects,
        compute_free_ptr_write_summaries, compute_program_free_ptr_floor_before_malloc,
    },
    heap_state::compute_exact_heap_base_before_malloc,
};

/// Minimum access weight for a static object at absolute word 0 to keep
/// `arena_base == 0` (`PUSH0`) instead of yielding `[0x00, 0x40)` to fixed-slot
/// stackify spills.
const HOT_ZERO_WORD_OBJECT_MIN_WEIGHT: u64 = 32;

#[derive(Clone, Debug)]
pub(crate) struct EvmMemoryPlacementPlan {
    pub(crate) arena_base: u32,
    pub(crate) global_dyn_base: u32,
    pub(crate) scratch_peak_words: u32,
    pub(crate) stable_chain_peak_words: u32,
    pub(crate) has_heap_mallocs: bool,
    /// Keeps `arena_base == 0` when a hot static object occupies word 0 so
    /// stackify spills go to arena spill words instead of pushing the arena to
    /// `0x40`.
    pub(crate) preserve_hot_zero_word: bool,
    /// The free pointer the section entry initializes, above every heap
    /// malloc's minimum base, so no heap malloc needs to clamp it.
    pub(crate) section_entry_free_ptr: Option<u32>,
    /// The section entry may run again within an invocation, so it stores
    /// `section_entry_free_ptr` only while the slot holds zero.
    pub(crate) section_entry_reentered: bool,
    /// Some function accesses the free-pointer slot by a literal address, to
    /// share the free pointer with `evm_malloc` (`docs/memory.md`, E2).
    pub(crate) shares_free_ptr: bool,
    pub(crate) funcs: FxHashMap<FuncRef, EvmFuncPlacementPlan>,
}

#[derive(Clone, Debug)]
pub(crate) struct EvmFuncPlacementPlan {
    pub(crate) final_scratch_reserve: FinalScratchReserveRange,
    pub(crate) mem_plan: memory_plan::SemanticFuncPlan,
    pub(crate) malloc_placements: FxHashMap<InstId, MallocPlacement>,
    pub(crate) free_ptr_floor_before_malloc: FxHashMap<InstId, Option<u32>>,
    /// Internal returns restore the free pointer the function was entered
    /// with, releasing its own heap allocations.
    pub(crate) restores_free_ptr: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum MallocPlacement {
    Fixed {
        base: u32,
        rule: FixedMallocRule,
    },
    Heap {
        min_base: u32,
        needs_dyn_sp_clamp: bool,
        update_free_ptr: bool,
        /// The free-pointer slot still holds what the section entry started
        /// with (zero, or the entry's initial free pointer), so the base is
        /// this constant.
        exact_base: Option<u32>,
    },
}

#[derive(Clone, Debug, Default)]
struct PrivateStaticMallocProgramPlan {
    funcs: FxHashMap<FuncRef, PrivateStaticMallocFuncPlan>,
}

impl PrivateStaticMallocProgramPlan {
    fn backend_spill_reserves(&self) -> FxHashMap<FuncRef, BackendSpillReserve> {
        self.funcs
            .iter()
            .filter_map(|(&func, plan)| {
                (plan.extra_scratch_words != 0).then_some((
                    func,
                    BackendSpillReserve {
                        scratch_words: plan.extra_scratch_words,
                        stable_words: 0,
                    },
                ))
            })
            .collect()
    }
}

#[derive(Clone, Debug, Default)]
struct PrivateStaticMallocFuncPlan {
    word_offsets: FxHashMap<InstId, u32>,
    extra_scratch_words: u32,
}

#[derive(Clone, Debug)]
struct PrivateStaticMallocCandidate {
    malloc: InstId,
    size_words: u32,
    region: LiveRegion,
}

struct PrivateStaticMallocProgramCtx<'a> {
    module: &'a Module,
    funcs: &'a [FuncRef],
    analyses: &'a FxHashMap<FuncRef, FuncPreAnalysis>,
    semantic_plan: &'a memory_plan::ProgramMemoryPlan,
    isa: &'a Evm,
    heap_facts: &'a FxHashMap<FuncRef, FuncHeapFacts>,
    has_persistent_mallocs: bool,
    free_ptr_slot_may_be_touched: bool,
}

struct PrivateStaticMallocFuncCtx<'a> {
    function: &'a Function,
    analysis: &'a FuncPreAnalysis,
    func_plan: &'a memory_plan::SemanticFuncPlan,
    module: &'a ModuleCtx,
    isa: &'a Evm,
    heap_facts: &'a FuncHeapFacts,
    has_persistent_mallocs: bool,
    free_ptr_slot_may_be_touched: bool,
}

#[derive(Clone, Copy)]
pub(crate) struct MemoryPlacementSection<'a> {
    pub(crate) schedule: &'a CallGraphSchedule,
    pub(crate) funcs: &'a [FuncRef],
    pub(crate) entry: FuncRef,
    pub(crate) includes: &'a [FuncRef],
    pub(crate) fixed_reservations: &'a SectionMemoryLayout,
}

pub(crate) fn compute_semantic_memory_placement(
    module: &Module,
    section: MemoryPlacementSection<'_>,
    analyses: &FxHashMap<FuncRef, FuncPreAnalysis>,
    ptr_escape: &PtrEscapeSummaries,
    fixed_slot_effects: &FxHashSet<FuncRef>,
    backend: &EvmBackend,
    backend_spills: &BackendSpillPlan,
) -> EvmMemoryPlacementPlan {
    let backend_spill_reserves = &backend_spills.reserves;
    let schedule = section.schedule;
    let funcs = section.funcs;
    let mut semantic_plan = memory_plan::compute_semantic_program_memory_plan(
        module,
        schedule,
        analyses,
        ptr_escape,
        &backend.isa,
        &backend.arena_cost_model,
    );
    semantic_plan.apply_backend_spill_reserves(schedule, backend_spill_reserves);
    let final_scratch_reserves =
        final_scratch_reserve_ranges(funcs, &semantic_plan, backend_spill_reserves);

    let (free_ptr_slot_may_be_touched, shares_free_ptr, free_ptr_write_summaries) =
        compute_program_free_ptr_slot_facts(module, schedule, backend);
    let transient_malloc_call_barriers = malloc_plan::compute_transient_malloc_call_barriers(
        module,
        schedule,
        &semantic_plan.funcs,
        &backend.isa,
    );

    let mut annotations: Vec<_> = sonatina_ir::parallel::map(&module.func_store, funcs, |&func| {
        let analysis = expect_func_entry(analyses, func, "pre-analysis");
        let (malloc_escape_kinds, transient_mallocs, restores_free_ptr) =
            module.func_store.view(func, |function| {
                let escape_kinds = malloc_plan::compute_malloc_escape_kinds_for_function(
                    function,
                    &module.ctx,
                    &backend.isa,
                    ptr_escape,
                    &analysis.prov,
                );
                let transient = malloc_plan::compute_transient_mallocs(
                    function,
                    &module.ctx,
                    &backend.isa,
                    ptr_escape,
                    &analysis.prov,
                    &transient_malloc_call_barriers,
                    &analysis.inst_liveness,
                );
                // A raw write of the slot, here or in a callee, may have
                // allocated what outlives the call; the restore would free it.
                let restores_free_ptr =
                    !free_ptr_write_summaries.get(&func).copied().unwrap_or(true)
                        && malloc_plan::should_restore_free_ptr_on_internal_returns(
                            function,
                            &module.ctx,
                            &backend.isa,
                            &analysis.cfg,
                            ptr_escape,
                            &analysis.prov,
                            &transient,
                        );
                (escape_kinds, transient, restores_free_ptr)
            });
        (
            func,
            malloc_escape_kinds,
            transient_mallocs,
            restores_free_ptr,
        )
    });
    annotations.sort_unstable_by_key(|(func, ..)| func.as_u32());
    let mut free_ptr_restoring_funcs = FxHashSet::default();
    for (func, malloc_escape_kinds, transient_mallocs, restores_free_ptr) in annotations {
        if let Some(func_plan) = semantic_plan.funcs.get_mut(&func) {
            func_plan.malloc_escape_kinds = malloc_escape_kinds;
            func_plan.transient_mallocs = transient_mallocs;
        }
        if restores_free_ptr {
            free_ptr_restoring_funcs.insert(func);
        }
    }
    let has_dynamic_frames = semantic_plan
        .funcs
        .values()
        .any(memory_plan::SemanticFuncPlan::has_dynamic_frame);
    let backend_spill_scratch_reserve_peak = backend_spill_reserves
        .values()
        .map(|reserve| reserve.scratch_words)
        .max()
        .unwrap_or(0);
    let has_persistent_mallocs = funcs.iter().copied().any(|func| {
        let Some(func_plan) = semantic_plan.funcs.get(&func) else {
            return false;
        };
        module.func_store.view(func, |function| {
            function.layout.iter_block().any(|block| {
                function.layout.iter_inst(block).any(|inst| {
                    matches!(
                        backend.isa.inst_set().resolve_inst(function.dfg.inst(inst)),
                        EvmInstKind::EvmMalloc(_)
                    ) && !func_plan.transient_mallocs.contains(&inst)
                })
            })
        })
    });
    let entry_may_have_live_frame = compute_entry_may_have_live_frame(schedule, &semantic_plan);
    let call_effects = compute_call_free_ptr_effects(
        module,
        schedule,
        analyses,
        &semantic_plan.funcs,
        backend.isa.inst_set(),
        &free_ptr_write_summaries,
        &free_ptr_restoring_funcs,
    );
    let mut heap_facts_results: Vec<_> =
        sonatina_ir::parallel::map(&module.func_store, funcs, |&func| {
            let func_plan = expect_func_entry(&semantic_plan.funcs, func, "semantic plan");
            let analysis = expect_func_entry(analyses, func, "pre-analysis");
            let needs_dyn_sp_clamp = func_plan.has_dynamic_frame()
                || entry_may_have_live_frame
                    .get(&func)
                    .copied()
                    .unwrap_or(false);
            let facts = module.func_store.view(func, |function| {
                compute_func_heap_facts(
                    function,
                    &module.ctx,
                    &backend.isa,
                    analysis,
                    func_plan,
                    &call_effects,
                    needs_dyn_sp_clamp,
                )
            });
            (func, facts)
        });
    heap_facts_results.sort_unstable_by_key(|(func, _)| func.as_u32());
    let heap_facts: FxHashMap<FuncRef, FuncHeapFacts> = heap_facts_results.into_iter().collect();

    let private_static_mallocs =
        compute_private_static_malloc_program_plan(PrivateStaticMallocProgramCtx {
            module,
            funcs,
            analyses,
            semantic_plan: &semantic_plan,
            isa: &backend.isa,
            heap_facts: &heap_facts,
            has_persistent_mallocs,
            free_ptr_slot_may_be_touched,
        });
    let private_static_reserves = private_static_mallocs.backend_spill_reserves();
    semantic_plan.apply_backend_spill_reserves(schedule, &private_static_reserves);
    let return_escape_caller_abs_words =
        compute_return_escape_caller_clamp_words(schedule, &semantic_plan);
    for (func, return_escape_caller_abs_words) in return_escape_caller_abs_words {
        if let Some(func_plan) = semantic_plan.funcs.get_mut(&func) {
            func_plan.return_escape_caller_abs_words = return_escape_caller_abs_words;
        }
    }

    // The section entry finds the free-pointer slot as the invocation began
    // (zero, or what `section_entry_free_ptr` stores) only when it runs once
    // per invocation: an entry the section can enter again, as an include
    // root, through a call, or along a branch back to its entry block, may
    // find a live heap.
    let entry_cfg = &expect_func_entry(analyses, section.entry, "pre-analysis").cfg;
    let entry_reentered = section.includes.contains(&section.entry)
        || entry_cfg
            .entry()
            .is_some_and(|block| entry_cfg.pred_num_of(block) != 0)
        || schedule
            .funcs()
            .iter()
            .any(|&func| schedule.call_graph.callee_of(func).contains(&section.entry));
    let placement_rules = MallocPlacementRules {
        isa: &backend.isa,
        module: &module.ctx,
        section_entry: section.entry,
        entry_runs_once: !entry_reentered,
        has_persistent_mallocs,
        free_ptr_slot_may_be_touched,
        private_static_mallocs: &private_static_mallocs,
    };
    let malloc_rules: FxHashMap<_, _> = funcs
        .iter()
        .copied()
        .map(|func| {
            let func_plan = expect_func_entry(&semantic_plan.funcs, func, "semantic plan");
            let rules = module.func_store.view(func, |function| {
                placement_rules.compute_func_rules(function, func, &heap_facts[&func], func_plan)
            });
            (func, rules)
        })
        .collect();
    let has_heap_mallocs = malloc_rules
        .values()
        .flat_map(FxHashMap::values)
        .any(|rule| matches!(rule, MallocPlacementRule::Heap { .. }));

    let arena_base = choose_arena_base(
        section.fixed_reservations,
        ArenaBaseFacts {
            has_dynamic_frames,
            has_stackify_fixed_slot_spills: !fixed_slot_effects.is_empty(),
            has_heap_mallocs,
        },
    );
    if has_dynamic_frames {
        semantic_plan.scratch_peak_words = semantic_plan
            .scratch_peak_words
            .max(backend_spill_scratch_reserve_peak);
    }
    semantic_plan.set_arena_base(arena_base);

    let mut malloc_bounds = heap_plan::compute_semantic_malloc_future_abs_words(
        module,
        schedule,
        &semantic_plan,
        analyses,
        &backend.isa,
    );
    for (&func, &reserve) in backend_spill_reserves {
        if let Some(bounds) = malloc_bounds.get_mut(&func)
            && let Some(func_plan) = semantic_plan.funcs.get(&func)
        {
            let reserve_abs_words = backend_spill_reserve_abs_words(func_plan, reserve);
            for (&inst, bound) in bounds.iter_mut() {
                let spill_bound = backend_spills
                    .malloc_bounds
                    .get(&func)
                    .and_then(|bounds| bounds.get(&inst))
                    .copied()
                    .unwrap_or(reserve_abs_words);
                *bound = (*bound).max(spill_bound);
            }
        }
    }
    for (func, bounds) in malloc_bounds {
        if let Some(func_plan) = semantic_plan.funcs.get_mut(&func) {
            func_plan.malloc_future_abs_words = bounds;
        }
    }

    let min_base = |func: FuncRef, inst: InstId| {
        malloc_min_base(
            expect_func_entry(&semantic_plan.funcs, func, "semantic plan"),
            semantic_plan.global_dyn_base,
            backend_spill_scratch_reserve_peak,
            inst,
        )
    };
    // Starting the heap above every heap malloc's minimum base once, at the
    // section entry, replaces a clamp at each malloc. Dynamic frames share
    // the region above the global base, so sections with them keep clamping.
    // The store must run once, before any allocation, so a re-entered entry
    // keeps clamping. Code that accesses the slot (MSIZE counts) could
    // observe the store on a path that allocates nothing, so such sections
    // keep clamping too.
    //
    // A section that shares the free pointer always starts it there, at or
    // above the global base, before any of its code runs: the module then
    // never finds it below the backend's memory, and frames, which take the
    // free pointer, start above the static arena. A re-entered entry stores
    // it only while the slot still holds zero, which it does only before the
    // first store, since no store lowers it.
    let section_entry_free_ptr = (shares_free_ptr
        || (has_heap_mallocs
            && !has_dynamic_frames
            && !entry_reentered
            && !free_ptr_slot_may_be_touched))
        .then(|| {
            malloc_rules
                .iter()
                .flat_map(|(&func, rules)| {
                    rules
                        .iter()
                        .filter(|(_, rule)| matches!(rule, MallocPlacementRule::Heap { .. }))
                        .map(move |(&inst, _)| min_base(func, inst))
                })
                .fold(semantic_plan.global_dyn_base, u32::max)
        });
    let malloc_placements: FxHashMap<_, _> = funcs
        .iter()
        .copied()
        .map(|func| {
            let func_plan = expect_func_entry(&semantic_plan.funcs, func, "semantic plan");
            // Where the module shares the free pointer, frames are allocated
            // from it, so it is never below the dynamic SP.
            let needs_dyn_sp_clamp = heap_facts[&func].needs_dyn_sp_clamp && !shares_free_ptr;
            let malloc_placements = malloc_rules[&func]
                .iter()
                .map(|(&inst, &rule)| {
                    let min_base = min_base(func, inst);
                    let placement = match rule {
                        MallocPlacementRule::MinBase(rule) => MallocPlacement::Fixed {
                            base: min_base,
                            rule,
                        },
                        MallocPlacementRule::PrivateStatic { word } => MallocPlacement::Fixed {
                            base: func_plan.abs_addr_for_word(word),
                            rule: FixedMallocRule::PrivateStatic,
                        },
                        MallocPlacementRule::Heap {
                            update_free_ptr,
                            fresh_free_ptr,
                        } => MallocPlacement::Heap {
                            min_base,
                            needs_dyn_sp_clamp,
                            update_free_ptr,
                            exact_base: fresh_free_ptr.then(|| {
                                section_entry_free_ptr.map_or(min_base, |free| free.max(min_base))
                            }),
                        },
                    };
                    (inst, placement)
                })
                .collect();
            (func, malloc_placements)
        })
        .collect();
    let free_ptr_floor_before_malloc =
        compute_program_free_ptr_floor_before_malloc(ProgramFreePtrFloorInput {
            module,
            funcs,
            section_entry: section.entry,
            section_entry_free_ptr,
            section_includes: section.includes,
            analyses,
            source_is: backend.isa.inst_set(),
            malloc_placements: &malloc_placements,
            call_effects: &call_effects,
        });
    let func_placements = funcs
        .iter()
        .copied()
        .map(|func| {
            let func_plan = expect_func_entry(&semantic_plan.funcs, func, "semantic plan");
            let malloc_placements = malloc_placements.get(&func).cloned().unwrap_or_default();
            // Where the module shares the free pointer, it never drops below
            // what the section entry starts it at, which is at or above every
            // heap malloc's minimum base. This holds for include roots too,
            // whose callers are unknown: execution starts at the section
            // entry, so they run only after its store.
            let shared_floor = section_entry_free_ptr.filter(|_| shares_free_ptr);
            let free_ptr_floor_before_malloc = free_ptr_floor_before_malloc
                .get(&func)
                .into_iter()
                .flatten()
                .map(|(&inst, &floor)| (inst, floor.max(shared_floor)))
                .collect();
            (
                func,
                EvmFuncPlacementPlan {
                    final_scratch_reserve: final_scratch_reserves
                        .get(&func)
                        .copied()
                        .unwrap_or_default(),
                    mem_plan: func_plan.clone(),
                    malloc_placements,
                    free_ptr_floor_before_malloc,
                    restores_free_ptr: free_ptr_restoring_funcs.contains(&func),
                },
            )
        })
        .collect();

    let preserve_hot_zero_word = semantic_plan.arena_base == 0
        && semantic_plan
            .funcs
            .values()
            .any(|plan| plan.zero_word_object_weight() >= HOT_ZERO_WORD_OBJECT_MIN_WEIGHT);

    EvmMemoryPlacementPlan {
        arena_base: semantic_plan.arena_base,
        global_dyn_base: semantic_plan.global_dyn_base,
        scratch_peak_words: semantic_plan.scratch_peak_words,
        stable_chain_peak_words: semantic_plan.stable_chain_peak_words,
        has_heap_mallocs,
        preserve_hot_zero_word,
        section_entry_free_ptr,
        section_entry_reentered: entry_reentered,
        shares_free_ptr,
        funcs: func_placements,
    }
}

/// Per-function heap facts computed once and shared by malloc placement and
/// private-static malloc planning.
pub(crate) struct FuncHeapFacts {
    exact_heap_base_before_malloc: FxHashMap<InstId, bool>,
    terminal_private_mallocs: FxHashSet<InstId>,
    needs_dyn_sp_clamp: bool,
}

fn compute_func_heap_facts(
    function: &Function,
    module: &ModuleCtx,
    isa: &Evm,
    analysis: &FuncPreAnalysis,
    func_plan: &memory_plan::SemanticFuncPlan,
    call_effects: &FxHashMap<FuncRef, CallFreePtrEffect>,
    needs_dyn_sp_clamp: bool,
) -> FuncHeapFacts {
    let exact_heap_base_before_malloc = compute_exact_heap_base_before_malloc(
        function,
        isa,
        &analysis.cfg,
        func_plan,
        call_effects,
        !needs_dyn_sp_clamp,
    );
    let terminal_private_mallocs = TerminalPrivateMallocAnalysis {
        function,
        module,
        isa,
        cfg: &analysis.cfg,
        prov: &analysis.prov.value,
        exact_heap_base_before_malloc: &exact_heap_base_before_malloc,
    }
    .compute();
    FuncHeapFacts {
        exact_heap_base_before_malloc,
        terminal_private_mallocs,
        needs_dyn_sp_clamp,
    }
}

/// How a malloc is placed. The rule is independent of the arena base, which only
/// sets concrete addresses, so arena selection can see which mallocs read the
/// free-pointer slot.
#[derive(Clone, Copy)]
enum MallocPlacementRule {
    /// Fixed at the malloc's minimum base, by a rule other than
    /// `PrivateStatic`.
    MinBase(FixedMallocRule),
    /// Fixed in the function's private static malloc words.
    PrivateStatic { word: u32 },
    /// Allocated from the free pointer.
    Heap {
        update_free_ptr: bool,
        fresh_free_ptr: bool,
    },
}

struct MallocPlacementRules<'a> {
    isa: &'a Evm,
    module: &'a ModuleCtx,
    section_entry: FuncRef,
    /// The section entry runs once per invocation, before anything writes
    /// the free-pointer slot.
    entry_runs_once: bool,
    has_persistent_mallocs: bool,
    free_ptr_slot_may_be_touched: bool,
    private_static_mallocs: &'a PrivateStaticMallocProgramPlan,
}

impl MallocPlacementRules<'_> {
    fn compute_func_rules(
        &self,
        function: &Function,
        func: FuncRef,
        heap_facts: &FuncHeapFacts,
        func_plan: &memory_plan::SemanticFuncPlan,
    ) -> FxHashMap<InstId, MallocPlacementRule> {
        let mut out = FxHashMap::default();
        for block in function.layout.iter_block() {
            for inst in function.layout.iter_inst(block) {
                if !matches!(
                    self.isa.inst_set().resolve_inst(function.dfg.inst(inst)),
                    EvmInstKind::EvmMalloc(_)
                ) {
                    continue;
                }

                let transient = func_plan.transient_mallocs.contains(&inst);
                let exact_heap_base = heap_facts
                    .exact_heap_base_before_malloc
                    .get(&inst)
                    .copied()
                    .unwrap_or(false);
                // A fixed base takes no DYN_SP clamp, so it would overlap a
                // dynamic frame live at the malloc.
                let terminal_or_program_rule = if !transient || heap_facts.needs_dyn_sp_clamp {
                    None
                } else if heap_facts.terminal_private_mallocs.contains(&inst) {
                    Some(FixedMallocRule::Terminal)
                } else {
                    (!self.free_ptr_slot_may_be_touched
                        && !self.has_persistent_mallocs
                        // Transience proves storage is no longer needed;
                        // it does not make encoded pointer bits unobservable.
                        && malloc_private_uses_are_compatible_with_fixed_base(
                            function,
                            self.module,
                            self.isa,
                            inst,
                            exact_heap_base,
                        ))
                    .then_some(FixedMallocRule::Program)
                };
                // An entry that runs once has not written the free-pointer
                // slot since it started, so the heap base is a known constant.
                let fresh_free_ptr = exact_heap_base
                    && self.entry_runs_once
                    && self.section_entry == func
                    && function.arg_values.is_empty();
                let fixed_by_exact_entry_rule = terminal_or_program_rule.is_none()
                    && transient
                    && fresh_free_ptr
                    && malloc_private_uses_are_compatible_with_fixed_base(
                        function,
                        self.module,
                        self.isa,
                        inst,
                        exact_heap_base,
                    );
                let private_static_word = self
                    .private_static_mallocs
                    .funcs
                    .get(&func)
                    .and_then(|plan| plan.word_offsets.get(&inst))
                    .copied();
                let rule = if let Some(rule) = terminal_or_program_rule {
                    MallocPlacementRule::MinBase(rule)
                } else if transient && let Some(word) = private_static_word {
                    MallocPlacementRule::PrivateStatic { word }
                } else if fixed_by_exact_entry_rule {
                    MallocPlacementRule::MinBase(FixedMallocRule::ExactEntry)
                } else {
                    MallocPlacementRule::Heap {
                        update_free_ptr: !transient,
                        fresh_free_ptr,
                    }
                };
                out.insert(inst, rule);
            }
        }
        out
    }
}

fn final_scratch_reserve_ranges(
    funcs: &[FuncRef],
    semantic_plan: &memory_plan::ProgramMemoryPlan,
    backend_spill_reserves: &FxHashMap<FuncRef, BackendSpillReserve>,
) -> FxHashMap<FuncRef, FinalScratchReserveRange> {
    funcs
        .iter()
        .copied()
        .map(|func| {
            let reserve = backend_spill_reserves
                .get(&func)
                .copied()
                .unwrap_or_default();
            let func_plan = expect_func_entry(&semantic_plan.funcs, func, "semantic plan");
            let start_word = func_plan
                .scratch_words
                .checked_sub(reserve.scratch_words)
                .expect("backend scratch spill reserve exceeds scratch words");
            (
                func,
                FinalScratchReserveRange {
                    start_word,
                    words: reserve.scratch_words,
                },
            )
        })
        .collect()
}

fn compute_private_static_malloc_program_plan(
    ctx: PrivateStaticMallocProgramCtx<'_>,
) -> PrivateStaticMallocProgramPlan {
    let funcs = ctx
        .funcs
        .iter()
        .copied()
        .filter_map(|func| {
            let function_plan = ctx.semantic_plan.funcs.get(&func)?;
            let analysis = expect_func_entry(ctx.analyses, func, "pre-analysis");
            let plan = ctx.module.func_store.view(func, |function| {
                compute_private_static_malloc_func_plan(PrivateStaticMallocFuncCtx {
                    function,
                    analysis,
                    func_plan: function_plan,
                    module: &ctx.module.ctx,
                    isa: ctx.isa,
                    heap_facts: &ctx.heap_facts[&func],
                    has_persistent_mallocs: ctx.has_persistent_mallocs,
                    free_ptr_slot_may_be_touched: ctx.free_ptr_slot_may_be_touched,
                })
            });
            (!plan.word_offsets.is_empty()).then_some((func, plan))
        })
        .collect();

    PrivateStaticMallocProgramPlan { funcs }
}

fn compute_private_static_malloc_func_plan(
    ctx: PrivateStaticMallocFuncCtx<'_>,
) -> PrivateStaticMallocFuncPlan {
    if !ctx.has_persistent_mallocs
        && !ctx.free_ptr_slot_may_be_touched
        && !ctx.heap_facts.needs_dyn_sp_clamp
    {
        return PrivateStaticMallocFuncPlan::default();
    }

    let exact_heap_base_before_malloc = &ctx.heap_facts.exact_heap_base_before_malloc;
    let terminal_private_mallocs = &ctx.heap_facts.terminal_private_mallocs;

    let mut candidates = Vec::new();
    for block in ctx.function.layout.iter_block() {
        for inst in ctx.function.layout.iter_inst(block) {
            if terminal_private_mallocs.contains(&inst) {
                continue;
            }
            if let Some(candidate) = private_static_malloc_candidate(
                ctx.function,
                ctx.analysis,
                ctx.func_plan,
                ctx.module,
                ctx.isa,
                inst,
                exact_heap_base_before_malloc
                    .get(&inst)
                    .copied()
                    .unwrap_or(false),
            ) {
                candidates.push(candidate);
            }
        }
    }
    if candidates.is_empty() {
        return PrivateStaticMallocFuncPlan::default();
    }

    let mut objects: Vec<_> = candidates
        .iter()
        .enumerate()
        .map(|(idx, candidate)| {
            let id = StackObjId::new(idx);
            PackedObject {
                id,
                size_words: candidate.size_words,
                region: candidate.region.clone(),
                min_offset_words: ctx.func_plan.scratch_words,
            }
        })
        .collect();
    objects.sort_unstable_by_key(|object| object.region.sort_key(object.id));
    let (offsets, peak_words) = pack_objects_presorted(&objects);
    let mut word_offsets = FxHashMap::default();
    for (idx, candidate) in candidates.iter().enumerate() {
        let id = StackObjId::new(idx);
        let Some(&offset) = offsets.get(&id) else {
            continue;
        };
        word_offsets.insert(candidate.malloc, offset);
    }

    PrivateStaticMallocFuncPlan {
        word_offsets,
        extra_scratch_words: peak_words
            .checked_sub(ctx.func_plan.scratch_words)
            .expect("private static malloc peak below scratch base"),
    }
}

fn private_static_malloc_candidate(
    function: &Function,
    analysis: &FuncPreAnalysis,
    func_plan: &memory_plan::SemanticFuncPlan,
    module: &ModuleCtx,
    isa: &Evm,
    inst: InstId,
    exact_heap_base: bool,
) -> Option<PrivateStaticMallocCandidate> {
    let EvmInstKind::EvmMalloc(malloc) = isa.inst_set().resolve_inst(function.dfg.inst(inst))
    else {
        return None;
    };
    if !func_plan.transient_mallocs.contains(&inst) {
        return None;
    }
    let size_bytes = value_imm_u32(function, *malloc.size())?;
    let size_words = aligned_malloc_words(size_bytes)?;
    if size_words == 0 {
        return None;
    }

    let malloc_uses = PrivateMallocUseAnalysis::new(function, module, isa, inst);
    malloc_uses.analyze_bounded_private_address_uses(*malloc.size(), exact_heap_base)?;
    if private_static_malloc_live_across_internal_call(function, analysis, &malloc_uses) {
        return None;
    }
    let region = private_static_malloc_live_region(function, analysis, &malloc_uses)?;
    Some(PrivateStaticMallocCandidate {
        malloc: inst,
        size_words,
        region,
    })
}

fn aligned_malloc_words(size_bytes: u32) -> Option<u32> {
    size_bytes
        .checked_add(WORD_BYTES - 1)
        .map(|size| size / WORD_BYTES)
}

fn private_static_malloc_live_across_internal_call(
    function: &Function,
    analysis: &FuncPreAnalysis,
    malloc_uses: &PrivateMallocUseAnalysis<'_>,
) -> bool {
    function.layout.iter_block().any(|block| {
        function.layout.iter_inst(block).any(|inst| {
            function.dfg.call_info(inst).is_some()
                && (malloc_uses.inst_uses_derived_value(inst)
                    || analysis
                        .inst_liveness
                        .live_out(inst)
                        .iter()
                        .any(|value| malloc_uses.is_derived_value(value)))
        })
    })
}

fn private_static_malloc_live_region(
    function: &Function,
    analysis: &FuncPreAnalysis,
    malloc_uses: &PrivateMallocUseAnalysis<'_>,
) -> Option<LiveRegion> {
    let blocks = compute_block_order(function, &analysis.block_order);
    let mut segments = SmallVec::<[BlockLiveSegment; 4]>::new();
    let mut first_rank: Option<u32> = None;
    let mut last_rank = 0;
    let mut next_rank = 0u32;
    let mut has_use = false;

    for block in blocks {
        let block_base_rank = next_rank;
        let mut segment_start = None;
        let mut segment_end = 0u32;
        let mut inst_idx = 0u32;
        for inst in function.layout.iter_inst(block) {
            let uses_candidate =
                !malloc_uses.is_origin_inst(inst) && malloc_uses.inst_uses_derived_value(inst);
            has_use |= uses_candidate;
            let live_after = analysis
                .inst_liveness
                .live_out(inst)
                .iter()
                .any(|value| malloc_uses.is_derived_value(value));
            if malloc_uses.is_origin_inst(inst) || uses_candidate || live_after {
                segment_start.get_or_insert(inst_idx);
                segment_end = inst_idx.checked_add(1)?;
            }
            inst_idx = inst_idx.checked_add(1)?;
        }
        next_rank = next_rank.checked_add(inst_idx)?;

        if let Some(start_boundary) = segment_start
            && start_boundary != segment_end
        {
            segments.push(BlockLiveSegment {
                block,
                start_boundary,
                end_boundary: segment_end,
            });
            let start_rank = block_base_rank.checked_add(start_boundary)?;
            let end_rank = block_base_rank.checked_add(segment_end)?;
            first_rank = Some(first_rank.map_or(start_rank, |rank| rank.min(start_rank)));
            last_rank = last_rank.max(end_rank);
        }
    }

    if !has_use || segments.is_empty() {
        return None;
    }
    segments.sort_unstable_by_key(|segment| {
        (
            segment.block.as_u32(),
            segment.start_boundary,
            segment.end_boundary,
        )
    });

    Some(LiveRegion {
        segments,
        phi_edges: BitSet::default(),
        first_rank: first_rank?,
        last_rank,
    })
}

/// Finds transient mallocs whose buffer only feeds the halting payload, so
/// they can sit at their minimum base regardless of other live heap memory.
/// Everything after such a malloc writes memory only through its buffer or
/// through immediate addresses, then halts reading the same.
///
/// Immediate addresses stay clear of the buffer: a range is either reserved
/// below the arena or is a terminal payload written after every buffer write.
/// Any other address may reach a live heap object or frame the buffer
/// overlaps.
struct TerminalPrivateMallocAnalysis<'a> {
    function: &'a Function,
    module: &'a ModuleCtx,
    isa: &'a Evm,
    cfg: &'a ControlFlowGraph,
    prov: &'a SecondaryMap<ValueId, Provenance>,
    exact_heap_base_before_malloc: &'a FxHashMap<InstId, bool>,
}

impl TerminalPrivateMallocAnalysis<'_> {
    fn compute(&self) -> FxHashSet<InstId> {
        let mut out = FxHashSet::default();
        for block in self.function.layout.iter_block() {
            for inst in self.function.layout.iter_inst(block) {
                if matches!(self.resolve(inst), EvmInstKind::EvmMalloc(_))
                    && self.malloc_is_private(inst)
                    && self.suffix_is_terminal_private(
                        &self.terminal_private_blocks(inst),
                        inst,
                        block,
                        self.function.layout.next_inst_of(inst),
                    )
                {
                    out.insert(inst);
                }
            }
        }

        out
    }

    fn terminal_private_blocks(&self, malloc: InstId) -> SecondaryMap<BlockId, bool> {
        let mut blocks = SecondaryMap::new();
        let mut changed = true;
        while changed {
            changed = false;
            for block in self.function.layout.iter_block() {
                let first = self.function.layout.first_inst_of(block);
                let next = self.suffix_is_terminal_private(&blocks, malloc, block, first);
                changed |= blocks[block] != next;
                blocks[block] = next;
            }
        }
        blocks
    }

    fn suffix_is_terminal_private(
        &self,
        blocks: &SecondaryMap<BlockId, bool>,
        malloc: InstId,
        block: BlockId,
        mut cursor: Option<InstId>,
    ) -> bool {
        while let Some(inst) = cursor {
            let (addr, len) = match self.resolve(inst) {
                EvmInstKind::EvmReturn(ret) => (*ret.addr(), *ret.len()),
                EvmInstKind::EvmRevert(revert) => (*revert.addr(), *revert.len()),
                // Its payload is in no memory.
                EvmInstKind::EvmRevertWord(_) => return true,
                _ if self.function.dfg.inst(inst).is_terminator() => {
                    let mut succs = self.cfg.succs_of(block);
                    return succs
                        .next()
                        .is_some_and(|first| blocks[*first] && succs.all(|succ| blocks[*succ]));
                }
                _ if self.inst_writes_privately(inst, malloc) => {
                    cursor = self.function.layout.next_inst_of(inst);
                    continue;
                }
                _ => return false,
            };
            return value_imm_u32(self.function, len) == Some(0)
                || self.addr_is_private(addr, malloc);
        }
        false
    }

    fn inst_writes_privately(&self, inst: InstId, malloc: InstId) -> bool {
        let effects = self.function.dfg.effects(inst);
        self.function.dfg.call_info(inst).is_none()
            && effects.other.is_empty()
            && effects.accesses.iter().all(|access| {
                access.kind == AccessKind::Write
                    && access.space == MEMORY
                    && match &access.loc {
                        AccessLoc::LinearExact { addr, .. }
                        | AccessLoc::LinearRange { addr, .. } => {
                            self.addr_is_private(*addr, malloc)
                        }
                        AccessLoc::LinearExactImm { .. } => true,
                        AccessLoc::WholeSpace
                        | AccessLoc::Unknown
                        | AccessLoc::KeyedExact { .. } => false,
                    }
            })
    }

    fn addr_is_private(&self, addr: ValueId, malloc: InstId) -> bool {
        self.function.dfg.value_is_imm(addr) || self.prov[addr].is_within_malloc(malloc)
    }

    fn malloc_is_private(&self, inst: InstId) -> bool {
        malloc_private_uses_are_compatible_with_fixed_base(
            self.function,
            self.module,
            self.isa,
            inst,
            self.exact_heap_base_before_malloc
                .get(&inst)
                .copied()
                .unwrap_or(false),
        )
    }

    fn resolve(&self, inst: InstId) -> EvmInstKind<'_> {
        self.isa
            .inst_set()
            .resolve_inst(self.function.dfg.inst(inst))
    }
}

fn compute_program_free_ptr_slot_facts(
    module: &Module,
    schedule: &CallGraphSchedule,
    backend: &EvmBackend,
) -> (bool, bool, FxHashMap<FuncRef, bool>) {
    let local_facts: FxHashMap<_, _> = schedule
        .funcs()
        .iter()
        .copied()
        .map(|func| {
            let facts = module.func_store.view(func, |function| {
                function_free_ptr_slot_facts(function, backend)
            });
            (func, facts)
        })
        .collect();
    let local_writes = local_facts
        .iter()
        .map(|(&func, facts)| (func, facts.writes))
        .collect();

    (
        local_facts.values().any(|facts| facts.touches),
        local_facts.values().any(|facts| facts.literal),
        compute_free_ptr_write_summaries(schedule, &local_writes),
    )
}

fn backend_spill_reserve_abs_words(
    func_plan: &memory_plan::SemanticFuncPlan,
    reserve: BackendSpillReserve,
) -> u32 {
    let scratch_end = if reserve.scratch_words == 0 {
        0
    } else {
        func_plan.scratch_words
    };
    let stable_end = match func_plan.stable_mode {
        StableMode::StableAbs { base_word } if reserve.stable_words != 0 => base_word
            .checked_add(func_plan.stable_words)
            .expect("backend stable reserve end overflow"),
        StableMode::None | StableMode::DynamicFrame | StableMode::StableAbs { .. } => 0,
    };

    scratch_end.max(stable_end)
}

fn compute_entry_may_have_live_frame(
    schedule: &CallGraphSchedule,
    semantic_plan: &memory_plan::ProgramMemoryPlan,
) -> FxHashMap<FuncRef, bool> {
    // A function may be entered while a dynamic frame is live iff some
    // transitive caller uses a dynamic frame. One forward-topo pass over the
    // condensation; a cyclic SCC with a dyn-frame member marks all members.
    let scc_uses_dyn_frame = |scc_ref| {
        schedule.members(scc_ref).iter().any(|func| {
            semantic_plan
                .funcs
                .get(func)
                .is_some_and(memory_plan::SemanticFuncPlan::has_dynamic_frame)
        })
    };

    let mut incoming_live: FxHashMap<SccRef, bool> = FxHashMap::default();
    let mut entry_may_have_live_frame: FxHashMap<FuncRef, bool> = FxHashMap::default();
    for &scc_ref in &schedule.topo {
        let members_use_dyn_frame = scc_uses_dyn_frame(scc_ref);
        let live = incoming_live.get(&scc_ref).copied().unwrap_or(false)
            || (schedule.sccs.scc_info(scc_ref).is_cycle && members_use_dyn_frame);
        for &func in schedule.members(scc_ref) {
            entry_may_have_live_frame.insert(func, live);
        }
        if live || members_use_dyn_frame {
            for callee_scc in schedule.scc_edges.get(&scc_ref).into_iter().flatten() {
                incoming_live.insert(*callee_scc, true);
            }
        }
    }

    entry_may_have_live_frame
}

fn malloc_min_base(
    func_plan: &memory_plan::SemanticFuncPlan,
    global_dyn_base: u32,
    backend_spill_reserve_peak: u32,
    inst: InstId,
) -> u32 {
    let dyn_base_words = global_dyn_base
        .checked_sub(func_plan.arena_base)
        .expect("global dynamic base below arena base")
        / WORD_BYTES;
    let mut future_words = func_plan
        .malloc_future_abs_words
        .get(&inst)
        .copied()
        .unwrap_or(dyn_base_words)
        .max(func_plan.return_escape_caller_abs_words)
        .max(backend_spill_reserve_peak);
    let escape_kinds = func_plan
        .malloc_escape_kinds
        .get(&inst)
        .copied()
        .unwrap_or_default();
    if escape_kinds.has_global_or_unknown() {
        future_words = future_words.max(dyn_base_words.max(backend_spill_reserve_peak));
    }

    func_plan
        .arena_base
        .checked_add(
            WORD_BYTES
                .checked_mul(future_words)
                .expect("malloc minimum base overflow"),
        )
        .expect("malloc minimum base overflow")
}

#[cfg(test)]
mod tests {
    use rustc_hash::{FxHashMap, FxHashSet};
    use sonatina_ir::InstId;

    use super::*;
    use crate::isa::evm::{STATIC_BASE, malloc_plan::MallocEscapeKind};

    fn mem_plan_for_malloc(escape_kinds: MallocEscapeKind) -> memory_plan::SemanticFuncPlan {
        let malloc = InstId::from_u32(7);
        let mut malloc_future_abs_words = FxHashMap::default();
        malloc_future_abs_words.insert(malloc, 1);
        let mut malloc_escape_kinds = FxHashMap::default();
        malloc_escape_kinds.insert(malloc, escape_kinds);

        memory_plan::SemanticFuncPlan {
            arena_base: STATIC_BASE,
            scratch_words: 0,
            stable_words: 0,
            stable_mode: memory_plan::StableMode::None,
            entry_abs_words: 0,
            obj_loc: FxHashMap::default(),
            alloca_loc: FxHashMap::default(),
            call_preserve: FxHashMap::default(),
            malloc_future_abs_words,
            transient_mallocs: FxHashSet::default(),
            malloc_escape_kinds,
            return_escape_caller_abs_words: 10,
            scratch_zero_word_weight: 0,
            stable_zero_word_weight: 0,
        }
    }

    #[test]
    fn local_malloc_honors_caller_clamp() {
        let malloc = InstId::from_u32(7);
        let min_base = malloc_min_base(
            &mem_plan_for_malloc(MallocEscapeKind::default()),
            STATIC_BASE + WORD_BYTES,
            0,
            malloc,
        );

        assert_eq!(min_base, STATIC_BASE + 10 * WORD_BYTES);
    }

    #[test]
    fn global_or_unknown_escaping_malloc_honors_caller_clamp() {
        let malloc = InstId::from_u32(7);
        let min_base = malloc_min_base(
            &mem_plan_for_malloc(MallocEscapeKind::UNKNOWN),
            STATIC_BASE + WORD_BYTES,
            0,
            malloc,
        );

        assert_eq!(min_base, STATIC_BASE + 10 * WORD_BYTES);
    }

    #[test]
    fn local_malloc_honors_backend_spill_reserve() {
        let malloc = InstId::from_u32(7);
        let min_base = malloc_min_base(
            &mem_plan_for_malloc(MallocEscapeKind::default()),
            STATIC_BASE + WORD_BYTES,
            16,
            malloc,
        );

        assert_eq!(min_base, STATIC_BASE + 16 * WORD_BYTES);
    }
}
