//! Optimization pipeline for composing and running optimization passes.
//!
//! The pipeline sequences two kinds of work:
//!
//! - **Module-level passes** like inlining that need cross-function access
//! - **Per-function passes** (SCCP, LICM, etc.) that run independently and
//!   in parallel across all functions
//!
//! [`Step`] represents one unit of work in the pipeline. [`Pipeline`] holds
//! an ordered sequence of steps and executes them against a module.

use std::sync::atomic::{AtomicBool, Ordering};

use rustc_hash::{FxHashMap, FxHashSet};
use sonatina_ir::{
    ControlFlowGraph, Function,
    module::{FuncRef, Module},
};
use tracing::{debug_span, info_span, trace_span};

use crate::{
    analysis::{
        func_behavior,
        tail_position::{recursive_tail_callees, tail_callers, tail_calls, tail_switches},
    },
    compile::OptLevel,
    domtree::DomTree,
    isa::evm::{EvmCostPolicy, RunsTarget},
    loop_analysis::LoopTree,
    object::lowering::StepKind,
    transform::aggregate::{
        ObjectArgPromotion,
        object_arg_invariance::{FunctionArgInvariance, compute_arg_invariance},
    },
};

use super::{
    adce::{AdceCallPolicy, AdceSolver},
    aggregate::{
        AggregateCombine, AggregateScalarize, LocalObjectArgMap, ModuleObjectFacts,
        ObjectEffectSummaryMap, ObjectLoadStore, ObjectMemoryAnalysis,
    },
    bool_phi_fold::BoolPhiFold,
    branch_canonicalize::BranchCanonicalize,
    cfg_cleanup::CfgCleanup,
    checked_arith_elim::{CheckedArithElim, has_supported_checked_arith},
    coalesce_object_copies::CoalesceObjectCopies,
    code_sink::CodeSink,
    compare_sub_fusion::CompareSubFusion,
    dead_arg::{DeadArgElimConfig, run_dead_arg_elim},
    dead_func::{DeadFuncElimConfig, collect_object_roots, run_dead_func_elim},
    gvn::GvnSolver,
    hoist_insert_chains::HoistInsertChains,
    if_convert::IfConvert,
    inliner::{Inliner, InlinerConfig},
    jump_thread::JumpThread,
    known_bits_simplify::KnownBitsSimplify,
    licm::LicmSolver,
    load_store::LoadStoreSolver,
    loop_rotate::LoopRotate,
    loop_strength_reduce::LoopStrengthReduce,
    loop_unroll::{LoopUnroll, RuntimeSizeBudget, SectionUnrollStats, run_loop_unroll_for_policy},
    merge_index_checks::MergeIndexChecks,
    multi_result_legalize::legalize_multi_result,
    narrow_object_loads::NarrowObjectLoads,
    range_branch_simplify::{RangeBranchSimplify, has_conditional_branch},
    return_thread::ReturnThread,
    scalar_canonicalize::ScalarCanonicalize,
    sccp::SccpSolver,
    steps::{StepLog, StepRecorder},
    switch_formation::SwitchFormation,
};

/// A per-function optimization pass.
///
/// [`Pass::Sccp`] is a composite pass that internally runs CfgCleanup, SCCP
/// solving, CfgCleanup, and ADCE. Use [`Pass::Adce`] only in custom pipelines
/// where standalone dead code elimination is needed without constant propagation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Pass {
    LegalizeMultiResult,
    /// Control flow graph cleanup (dead block removal, phi pruning, terminator repair).
    CfgCleanup,
    /// Local aggregate InstCombine rewrites.
    AggregateCombine,
    /// Canonicalize boolean branch conditions and invert expensive compares.
    BranchCanonicalize,
    /// Object-space load/store forwarding and dead-store elimination for fresh semantic objects.
    ObjectLoadStore,
    /// Aggregate scalarization (SROA + closed SSA-web scalarization).
    AggregateScalarize,
    /// Per-space load/store forwarding and dead-store elimination.
    LoadStore,
    /// Cheap local scalar canonicalization (zero-compares, neg-arith, pow2 mul, cast chains).
    ScalarCanonicalize,
    /// Simplify expressions with precise known-bit reasoning.
    KnownBitsSimplify,
    /// Eliminate checked arithmetic and div/mod overflow flags proven unreachable by range analysis.
    CheckedArithElim,
    /// Thread predecessors past a branch on a phi of constants.
    JumpThread,
    /// Strengthen the first of a run of bounds checks on consecutive indexes
    /// to cover the run, for `RangeBranchSimplify` to fold the rest.
    MergeIndexChecks,
    /// Remove conditional branches whose truth is proven by range analysis.
    RangeBranchSimplify,
    /// Sparse conditional constant propagation (composite: CfgCleanup + SCCP + CfgCleanup + ADCE).
    Sccp,
    /// Standalone aggressive dead code elimination.
    Adce,
    /// Loop invariant code motion.
    Licm,
    /// Move a loop's exit test from its header to its latch.
    LoopRotate,
    /// Run each iteration of a one-block loop with a constant trip count in
    /// sequence (native pipelines only).
    LoopUnroll,
    /// Unroll the loops with a constant trip count that unrolling makes no
    /// larger, leaving runtime-start loops to the runs policy if present.
    LoopUnrollSmall,
    /// Also lower explicitly requested bounded EVM loops to fallthrough ladders.
    LoopUnrollEvm,
    /// Loop strength reduction for affine memory addresses.
    LoopStrengthReduce,
    /// Sink pure instructions into the blocks that use their results.
    CodeSink,
    /// Complete Global Value Numbering (legacy sparse predicated solver).
    Gvn,
    /// Replace a binary MSB search with a bit count on Osaka.
    BitScan,
    /// Turn a phi of 1 and 0 at the join of a branch into a `zext` of its
    /// condition (native pipelines only).
    BoolPhiFold,
    /// Turn trees of branches on comparisons of one integer with constants into
    /// a `br_table` (native pipelines only, up to 64-bit integer keys).
    SwitchFormation,
    /// EVM-safe switch formation: small unsigned `i256` keys (`< u64::MAX`)
    /// with at most 1 key per replaced comparison so range checks are not
    /// expanded into equality chains.
    SwitchFormationEvm,
    /// Fuse an unsigned comparison with the subtractions of its operands it
    /// dominates into `usubo` (native pipelines only).
    CompareSubFusion,
    /// Move a `return` of an aggregate phi into the predecessors that jump to
    /// it, which then build the value in the return buffer (native pipelines
    /// only).
    ReturnThread,
    /// Load only the fields that `extract_value`s read of a loaded struct or
    /// array (native pipelines only).
    NarrowObjectLoads,
    IfConvert,
    /// Read a local object instead of a whole copy of it that nothing else
    /// writes, when nothing writes it after the copy (native pipelines only).
    CoalesceObjectCopies,
    /// Move an `agg.make`, with the inserts updating it in place, up to its
    /// last input when its result fills a field of another chain or is
    /// returned (native pipelines only).
    HoistInsertChains,
    /// Recompute `dfg.users` from layout-inserted instructions only.
    ///
    /// Use after passes that can leave stale user entries
    /// due to `change_to_alias` + layout removal interactions.
    RebuildUsers,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct PassInfo {
    name: &'static str,
    needs_func_behavior: bool,
    invalidates_func_behavior: bool,
}

impl Pass {
    const fn info(self) -> PassInfo {
        match self {
            Pass::LegalizeMultiResult => PassInfo {
                name: "legalize_multi_result",
                needs_func_behavior: false,
                invalidates_func_behavior: false,
            },
            Pass::CfgCleanup => PassInfo {
                name: "cfg_cleanup",
                needs_func_behavior: true,
                invalidates_func_behavior: true,
            },
            Pass::AggregateCombine => PassInfo {
                name: "aggregate_combine",
                needs_func_behavior: false,
                invalidates_func_behavior: true,
            },
            Pass::BranchCanonicalize => PassInfo {
                name: "branch_canonicalize",
                needs_func_behavior: false,
                invalidates_func_behavior: true,
            },
            Pass::ObjectLoadStore => PassInfo {
                name: "object_load_store",
                needs_func_behavior: false,
                invalidates_func_behavior: true,
            },
            Pass::AggregateScalarize => PassInfo {
                name: "aggregate_scalarize",
                needs_func_behavior: false,
                invalidates_func_behavior: true,
            },
            Pass::LoadStore => PassInfo {
                name: "load_store",
                needs_func_behavior: true,
                invalidates_func_behavior: true,
            },
            Pass::ScalarCanonicalize => PassInfo {
                name: "scalar_canonicalize",
                needs_func_behavior: false,
                invalidates_func_behavior: true,
            },
            Pass::KnownBitsSimplify => PassInfo {
                name: "known_bits_simplify",
                needs_func_behavior: false,
                invalidates_func_behavior: true,
            },
            Pass::CheckedArithElim => PassInfo {
                name: "checked_arith_elim",
                needs_func_behavior: false,
                invalidates_func_behavior: true,
            },
            Pass::JumpThread => PassInfo {
                name: "jump_thread",
                needs_func_behavior: false,
                invalidates_func_behavior: true,
            },
            Pass::MergeIndexChecks => PassInfo {
                name: "merge_index_checks",
                needs_func_behavior: false,
                invalidates_func_behavior: false,
            },
            Pass::RangeBranchSimplify => PassInfo {
                name: "range_branch_simplify",
                needs_func_behavior: false,
                invalidates_func_behavior: true,
            },
            Pass::Sccp => PassInfo {
                name: "sccp",
                needs_func_behavior: true,
                invalidates_func_behavior: true,
            },
            Pass::Adce => PassInfo {
                name: "adce",
                needs_func_behavior: true,
                invalidates_func_behavior: true,
            },
            Pass::Licm => PassInfo {
                name: "licm",
                needs_func_behavior: true,
                invalidates_func_behavior: true,
            },
            Pass::BitScan => PassInfo {
                name: "bit_scan",
                needs_func_behavior: false,
                invalidates_func_behavior: true,
            },
            Pass::LoopRotate => PassInfo {
                name: "loop_rotate",
                needs_func_behavior: false,
                invalidates_func_behavior: true,
            },
            Pass::LoopUnroll => PassInfo {
                name: "loop_unroll",
                needs_func_behavior: false,
                invalidates_func_behavior: true,
            },
            Pass::LoopUnrollEvm => PassInfo {
                name: "loop_unroll_evm",
                needs_func_behavior: false,
                invalidates_func_behavior: true,
            },
            Pass::LoopUnrollSmall => PassInfo {
                name: "loop_unroll_small",
                needs_func_behavior: false,
                invalidates_func_behavior: true,
            },
            Pass::LoopStrengthReduce => PassInfo {
                name: "loop_strength_reduce",
                needs_func_behavior: false,
                invalidates_func_behavior: true,
            },
            Pass::CodeSink => PassInfo {
                name: "code_sink",
                needs_func_behavior: false,
                invalidates_func_behavior: false,
            },
            Pass::Gvn => PassInfo {
                name: "gvn",
                needs_func_behavior: true,
                invalidates_func_behavior: true,
            },
            Pass::BoolPhiFold => PassInfo {
                name: "bool_phi_fold",
                needs_func_behavior: false,
                invalidates_func_behavior: false,
            },
            Pass::SwitchFormation => PassInfo {
                name: "switch_formation",
                needs_func_behavior: false,
                invalidates_func_behavior: true,
            },
            Pass::SwitchFormationEvm => PassInfo {
                name: "switch_formation_evm",
                needs_func_behavior: false,
                invalidates_func_behavior: true,
            },
            Pass::CompareSubFusion => PassInfo {
                name: "compare_sub_fusion",
                needs_func_behavior: false,
                invalidates_func_behavior: false,
            },
            Pass::ReturnThread => PassInfo {
                name: "return_thread",
                needs_func_behavior: false,
                invalidates_func_behavior: true,
            },
            Pass::NarrowObjectLoads => PassInfo {
                name: "narrow_object_loads",
                needs_func_behavior: false,
                invalidates_func_behavior: false,
            },
            Pass::IfConvert => PassInfo {
                name: "if_convert",
                needs_func_behavior: false,
                invalidates_func_behavior: false,
            },
            Pass::CoalesceObjectCopies => PassInfo {
                name: "coalesce_object_copies",
                needs_func_behavior: false,
                invalidates_func_behavior: false,
            },
            Pass::HoistInsertChains => PassInfo {
                name: "hoist_insert_chains",
                needs_func_behavior: false,
                invalidates_func_behavior: false,
            },
            Pass::RebuildUsers => PassInfo {
                name: "rebuild_users",
                needs_func_behavior: false,
                invalidates_func_behavior: false,
            },
        }
    }

    pub const fn as_str(self) -> &'static str {
        self.info().name
    }

    const fn needs_func_behavior(self) -> bool {
        self.info().needs_func_behavior
    }

    const fn needs_object_facts(self) -> bool {
        matches!(
            self,
            Pass::AggregateCombine
                | Pass::ObjectLoadStore
                | Pass::AggregateScalarize
                | Pass::LoadStore
                | Pass::Licm
                | Pass::Gvn
        )
    }

    const fn invalidates_func_behavior(self) -> bool {
        self.info().invalidates_func_behavior
    }

    const fn invalidates_object_facts(self) -> bool {
        !matches!(self, Pass::CodeSink | Pass::RebuildUsers)
    }
}

/// A step in the module-level optimization pipeline.
///
/// Steps execute sequentially. [`Step::Inline`] operates on the whole module;
/// [`Step::FuncPasses`] runs per-function passes in parallel across all
/// functions; [`Step::DeadArgElim`] rewrites dead private formals; [`Step::DeadFuncElim`]
/// prunes unreachable function definitions.
#[derive(Debug, Clone)]
pub enum Step {
    /// Run the inliner across the whole module (cross-function).
    Inline,
    /// Run per-function optimization passes in parallel across all functions.
    FuncPasses(Vec<Pass>),
    /// Remove dead formal arguments from rewritable functions and update direct callsites.
    DeadArgElim,
    /// Pass private object arguments as bounded sets of unconditionally read scalar fields.
    PromoteObjectArgs,
    /// Remove unreachable function definitions rooted at object `entry`/`include` directives.
    DeadFuncElim,
    /// Run `EvmCostPolicy`-driven loop unrolling across runtime sections.
    LoopUnrollPolicy {
        policy: EvmCostPolicy,
        runtime_size_budget: RuntimeSizeBudget,
    },
}

impl Step {
    pub const fn as_str(&self) -> &'static str {
        match self {
            Step::Inline => "inline",
            Step::FuncPasses(_) => "func_passes",
            Step::DeadArgElim => "dead_arg_elim",
            Step::PromoteObjectArgs => "promote_object_args",
            Step::DeadFuncElim => "dead_func_elim",
            Step::LoopUnrollPolicy { .. } => "loop_unroll_policy",
        }
    }
}

/// Observe the ordered passes of one pipeline or compile call. A function
/// pass produces one pair around the complete parallel round. Indices start
/// at zero. Each callback receives a fresh snapshot: even interior mutations
/// through the function store cannot affect compilation or later events.
pub trait PassObserver {
    fn pre_pass(&mut self, index: usize, name: &'static str, module: &Module);
    /// The pass's change flag, which need not imply different printed IR.
    fn post_pass(&mut self, index: usize, name: &'static str, module: &Module, changed: bool);
    /// A size retry is starting from an earlier module. Its passes may be
    /// discarded if backend compilation fails. Indices continue across retries.
    fn on_retry(&mut self) {}
}

// Static dispatch keeps the ordinary runner free of snapshots and counters.
pub(crate) trait Hooks {
    fn before(&mut self, _name: &'static str, _module: &Module) {}
    fn after(&mut self, _name: &'static str, _module: &Module, _changed: bool) {}
    fn retry(&mut self) {}
}

impl Hooks for () {}

pub(crate) struct Observed<'a> {
    observer: &'a mut dyn PassObserver,
    index: usize,
}

impl<'a> Observed<'a> {
    pub(crate) fn new(observer: &'a mut dyn PassObserver) -> Self {
        Self { observer, index: 0 }
    }
}

impl Hooks for Observed<'_> {
    fn before(&mut self, name: &'static str, module: &Module) {
        let snapshot = module.clone_for_funcs(&module.funcs());
        self.observer.pre_pass(self.index, name, &snapshot);
    }

    fn after(&mut self, name: &'static str, module: &Module, changed: bool) {
        let snapshot = module.clone_for_funcs(&module.funcs());
        self.observer
            .post_pass(self.index, name, &snapshot, changed);
        self.index += 1;
    }

    fn retry(&mut self) {
        self.observer.on_retry();
    }
}

/// Summary reported by [`Pipeline::run_with_report`] for EIP-170 recovery
/// calibration.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct PipelineRunReport {
    pub unrolled_loops: usize,
    pub max_section_est_bytes: usize,
    /// Per-runtime-section (`"{object}.{section}"`) latest IR byte estimate
    /// and cumulative unrolled loop count.
    pub section_stats: FxHashMap<String, SectionUnrollStats>,
}

/// An ordered sequence of optimization steps.
///
/// Use [`Pipeline::default_pipeline`] for the default speed-oriented preset, or build a
/// custom sequence with [`Pipeline::new`] and [`Pipeline::add_step`].
///
/// # Analysis lifecycle
///
/// Each per-function pass that requires analyses (CFG, dominator tree, loop
/// tree) recomputes them from the current IR state. Module pipelines execute
/// pass-major function rounds so cross-function behavior summaries stay fresh
/// between passes.
#[derive(Debug)]
pub struct Pipeline {
    steps: Vec<Step>,
    /// Configuration for all [`Step::Inline`] steps in this pipeline.
    pub inliner_config: InlinerConfig,
    /// Whether [`Step::DeadArgElim`] keeps the parameters of functions that
    /// recursive cycles tail-call, which native code makes tail calls.
    keep_tail_callee_args: bool,
}

const PRIMARY_FUNC_PASSES: &[Pass] = &[
    Pass::CfgCleanup,
    Pass::AggregateCombine,
    Pass::BranchCanonicalize,
    Pass::ObjectLoadStore,
    Pass::AggregateScalarize,
    Pass::LoadStore,
    Pass::CheckedArithElim,
    Pass::JumpThread,
    Pass::MergeIndexChecks,
    Pass::RangeBranchSimplify,
    Pass::LoopRotate,
    Pass::LoopUnroll,
    Pass::Sccp,
    Pass::ScalarCanonicalize,
    Pass::Gvn,
    Pass::Licm,
    Pass::CfgCleanup,
    Pass::ScalarCanonicalize,
    Pass::Gvn,
    Pass::KnownBitsSimplify,
    Pass::Sccp,
    Pass::BranchCanonicalize,
    Pass::CodeSink,
    Pass::BitScan,
    Pass::CfgCleanup,
];

/// The function passes after the second and third inline rounds. Code they
/// inline into loops gets the first round's `Gvn`, `Licm`, `Gvn`, so the round
/// costs a little less than the first, which also runs `KnownBitsSimplify` and
/// another `Sccp`. Each of these passes reanalyzes call behavior and object
/// facts across the module when the pass before it changed a function. O1 runs
/// this list once, after its last inline round: its builds are quicker for
/// having half the rounds, and each round optimizes as at O2.
const SECONDARY_FUNC_PASSES: &[Pass] = &[
    Pass::CfgCleanup,
    Pass::AggregateCombine,
    Pass::BranchCanonicalize,
    Pass::ObjectLoadStore,
    Pass::AggregateScalarize,
    Pass::LoadStore,
    Pass::CheckedArithElim,
    Pass::JumpThread,
    Pass::MergeIndexChecks,
    Pass::RangeBranchSimplify,
    Pass::LoopRotate,
    Pass::LoopUnroll,
    Pass::Sccp,
    Pass::ScalarCanonicalize,
    Pass::Gvn,
    Pass::Licm,
    Pass::Gvn,
    Pass::BranchCanonicalize,
    Pass::CodeSink,
    Pass::BitScan,
    Pass::CfgCleanup,
];

const POST_DEAD_ARG_CLEANUP_PASSES: &[Pass] = &[
    Pass::CfgCleanup,
    Pass::Sccp,
    Pass::BranchCanonicalize,
    Pass::CodeSink,
    Pass::CfgCleanup,
];

const POST_INLINE_CLEANUP_PASSES: &[Pass] = &[
    Pass::CfgCleanup,
    Pass::AggregateCombine,
    Pass::AggregateScalarize,
    Pass::BranchCanonicalize,
    Pass::Sccp,
    Pass::ScalarCanonicalize,
    Pass::CodeSink,
    Pass::CfgCleanup,
];

const PRE_POLICY_UNROLL_PASSES: &[Pass] = &[
    Pass::CfgCleanup,
    Pass::AggregateCombine,
    Pass::BranchCanonicalize,
    Pass::ObjectLoadStore,
    Pass::AggregateScalarize,
    Pass::LoadStore,
    Pass::CheckedArithElim,
    Pass::JumpThread,
    Pass::MergeIndexChecks,
    Pass::RangeBranchSimplify,
    Pass::LoopRotate,
    Pass::LoopUnrollSmall,
    Pass::Sccp,
    Pass::ScalarCanonicalize,
    Pass::Gvn,
    Pass::Licm,
    Pass::Gvn,
    // Form EVM-safe equality switches before FuncFreqMap & LoopUnrollPolicy
    // so dispatcher arm splits are visible to interprocedural frequency analysis.
    Pass::SwitchFormationEvm,
];

const POST_POLICY_UNROLL_CLEANUP_PASSES: &[Pass] = &[
    Pass::CfgCleanup,
    Pass::Sccp,
    Pass::JumpThread,
    Pass::SwitchFormationEvm,
    Pass::ScalarCanonicalize,
    Pass::Gvn,
    Pass::KnownBitsSimplify,
    Pass::Sccp,
    Pass::BranchCanonicalize,
    Pass::CodeSink,
    Pass::BitScan,
    Pass::CfgCleanup,
];

const POST_FINAL_POLICY_UNROLL_PASSES: &[Pass] = &[
    Pass::CfgCleanup,
    Pass::Sccp,
    Pass::JumpThread,
    Pass::SwitchFormationEvm,
    Pass::BranchCanonicalize,
    Pass::CodeSink,
    Pass::CfgCleanup,
];

/// What the optimization schedule does to loops.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Loops {
    /// Unroll the loops that unrolling makes no larger, without rotating.
    UnrollSmall,
    /// Native size builds use only the target-independent unroller.
    NativeSize,
    /// Rotate, then unroll only when the estimated IR size does not grow.
    RotateAndUnrollSmall,
    /// Rotate, then unroll the one-block loops that run a few times.
    Unroll,
}

fn size_inliner_config() -> InlinerConfig {
    InlinerConfig {
        // The size-oriented mode still runs the full optimization schedule, but
        // uses a wider full-inlining budget because that tends to reduce overall
        // bytecode once later cleanup and dead-function elimination run.
        enable_full_inliner: true,
        splice_max_insts: 6,
        max_inlinee_blocks: 8,
        max_inlinee_insts: 48,
        max_growth_per_caller: 64,
        max_total_growth: 640,
        max_inline_depth: 3,
        call_site_insts: 4,
        inline_threshold: 16,
        inline_threshold_cold: 10,
        small_function_block_limit: 4,
        small_function_inst_limit: 16,
        small_function_bonus: 4,
        callsite_known_arg_use_bonus: 6,
        callsite_known_arg_bonus_cap: 32,
        single_use_bonus: 8,
        leaf_bonus: 2,
        call_overhead_bonus: 6,
        call_return_overhead_bonus: 6,
        call_arg_shuffle_bonus: 2,
        call_result_shuffle_bonus: 2,
        duplicated_block_penalty: 1,
        multi_use_inst_free_allowance: 5,
        multi_use_excess_inst_penalty: 1,
        loop_penalty: 32,
        scalarization_bonus_cap: 8,
        scalarization_helper_cluster_bonus: 3,
        ..InlinerConfig::default()
    }
}

fn speed_inliner_config() -> InlinerConfig {
    InlinerConfig {
        // The speed-oriented mode stays more selective about inlining, because
        // on the EVM a smaller post-inline body often wins on runtime gas.
        enable_full_inliner: true,
        splice_max_insts: 6,
        max_inlinee_blocks: 8,
        max_inlinee_insts: 32,
        max_growth_per_caller: 48,
        // No module cap: the per-caller cap already bounds growth by the
        // number of callers, and a fixed module cap leaves a large module's
        // later callers uninlined.
        max_total_growth: 0,
        max_inline_depth: 3,
        call_site_insts: 4,
        inline_threshold: 8,
        inline_threshold_cold: 4,
        small_function_block_limit: 4,
        small_function_inst_limit: 16,
        small_function_bonus: 8,
        callsite_known_arg_use_bonus: 8,
        callsite_known_arg_bonus_cap: 64,
        single_use_bonus: 8,
        leaf_bonus: 2,
        call_overhead_bonus: 6,
        call_return_overhead_bonus: 6,
        call_arg_shuffle_bonus: 2,
        call_result_shuffle_bonus: 2,
        // A call in a loop pays its overhead on every iteration.
        loop_call_overhead_scale: 1,
        duplicated_block_penalty: 1,
        multi_use_inst_free_allowance: 5,
        multi_use_excess_inst_penalty: 1,
        // Inlining a call in a loop copies the callee once and saves the
        // call's overhead on every iteration.
        loop_calls_skip_multi_use_penalty: true,
        loop_penalty: 32,
        scalarization_bonus_cap: 10,
        scalarization_helper_cluster_bonus: 4,
        ..InlinerConfig::default()
    }
}

fn native_inliner_config() -> InlinerConfig {
    InlinerConfig {
        // A native call passes i256 and aggregate values through memory and
        // stops optimization at its boundary, while code size costs little,
        // so native code inlines small callees however many call sites they
        // have. A callee is measured before cleanup, just after its own
        // callees are inlined into it, so the caps allow twice what it
        // usually shrinks to. A call inside a callee, often a slow path,
        // does not make it cold.
        max_inlinee_blocks: 32,
        max_inlinee_insts: 128,
        // Native code lowers `zext i64 -> i128` and truncations to nothing
        // (on wasm32, those to 64 bits or more), so a limb of a multi-limb
        // addition, `(a as u128) + (b as u128) + carry`, counts its
        // additions and shift, not its casts.
        free_casts: true,
        max_growth_per_caller: 4096,
        // No module cap, as in the speed config: a native build is one
        // module, so a fixed cap is spent partway through a large one and
        // its later callers, identical or not, keep their calls. The
        // per-caller cap bounds growth instead. It holds for one inliner
        // run, and the pipeline starts a run for each inline round (four at
        // O2, two at O1), so a caller grows by at most 4096 instructions a
        // round and the module by that much for each caller, besides forced
        // inlines and single-block splices, which spend no budget.
        max_total_growth: 0,
        // The EVM call sequence the speed config credits differs from a
        // native call's.
        call_site_insts: 0,
        inline_threshold: 64,
        inline_threshold_cold: 64,
        duplicated_block_penalty: 0,
        multi_use_excess_inst_penalty: 0,
        ..speed_inliner_config()
    }
}

impl Pipeline {
    /// The optimization schedule. Without `late_rounds` it stops after the
    /// second of its four inline rounds.
    fn optimized(inliner_config: InlinerConfig, loops: Loops, late_rounds: bool) -> Self {
        // Size-oriented code avoids rotation. EVM speed code rotates loops,
        // then unrolls only when the estimated IR size does not grow. Native
        // code also allows the bounded code growth of full unrolling.
        let passes = |passes: &[Pass]| {
            passes
                .iter()
                .filter_map(|&pass| match pass {
                    Pass::LoopRotate => {
                        matches!(loops, Loops::RotateAndUnrollSmall | Loops::Unroll).then_some(pass)
                    }
                    Pass::LoopUnroll => match loops {
                        Loops::UnrollSmall | Loops::RotateAndUnrollSmall => {
                            Some(Pass::LoopUnrollEvm)
                        }
                        Loops::NativeSize => Some(Pass::LoopUnrollSmall),
                        Loops::Unroll => Some(pass),
                    },
                    _ => Some(pass),
                })
                .collect()
        };
        let mut p = Self::new();
        p.inliner_config = inliner_config;
        p.add_step(Step::Inline);
        // Prune helpers made unreachable by inlining before analyzing their bodies.
        p.add_step(Step::DeadFuncElim);
        p.add_step(Step::FuncPasses(passes(PRIMARY_FUNC_PASSES)));
        p.add_step(Step::Inline);
        p.add_step(Step::FuncPasses(passes(SECONDARY_FUNC_PASSES)));
        p.add_step(Step::DeadArgElim);
        p.add_step(Step::FuncPasses(POST_DEAD_ARG_CLEANUP_PASSES.to_vec()));
        p.add_step(Step::DeadFuncElim);
        if late_rounds {
            p.add_step(Step::PromoteObjectArgs);
            p.add_step(Step::Inline);
            p.add_step(Step::FuncPasses(passes(SECONDARY_FUNC_PASSES)));
            p.add_step(Step::Inline);
            p.add_step(Step::FuncPasses(POST_INLINE_CLEANUP_PASSES.to_vec()));
            p.add_step(Step::DeadFuncElim);
        }
        p
    }

    /// Create an empty pipeline with default inliner configuration.
    pub fn new() -> Self {
        Self {
            steps: Vec::new(),
            inliner_config: InlinerConfig::default(),
            keep_tail_callee_args: false,
        }
    }

    /// No optimization pipeline.
    ///
    /// This is equivalent to [`Pipeline::new`].
    pub fn none() -> Self {
        Self::new()
    }

    /// Size-oriented optimization pipeline preset.
    ///
    /// It uses the same aggressive pass schedule as [`Pipeline::speed`], but
    /// keeps inlining biased toward avoiding code size growth and skips
    /// general loop rotation. Both EVM presets also honor explicit unroll
    /// hints for short runtime-start loops with a compact jump table.
    pub fn size() -> Self {
        Self::optimized(size_inliner_config(), Loops::UnrollSmall, true)
    }

    /// Speed-oriented optimization pipeline preset.
    ///
    /// Uses the same pass schedule as [`Pipeline::size`], but widens the
    /// inliner budget for runtime speed and rotates loops before conservatively
    /// unrolling those whose estimated IR size does not grow. Explicit hints
    /// can also select the bounded jump-table expansion used by size builds.
    pub fn speed() -> Self {
        Self::optimized(speed_inliner_config(), Loops::RotateAndUnrollSmall, true)
    }

    /// Smoothly derives an [`InlinerConfig`] from `policy`.
    fn inliner_config_for_policy(policy: EvmCostPolicy) -> InlinerConfig {
        if policy.is_min_size() {
            return size_inliner_config();
        }
        match policy.target_runs {
            RunsTarget::Finite(0) => size_inliner_config(),
            RunsTarget::Finite(runs) if runs < 50 => {
                let mut cfg = size_inliner_config();
                if runs >= 10 {
                    cfg.loop_call_overhead_scale = 1;
                }
                cfg
            }
            RunsTarget::Finite(runs) if runs < 200 => speed_inliner_config(),
            RunsTarget::Finite(runs) if runs < 2_000 => InlinerConfig {
                specialize_const_loop_callees: true,
                ..speed_inliner_config()
            },
            RunsTarget::Finite(_) | RunsTarget::MaxRuntime => InlinerConfig {
                specialize_const_loop_callees: true,
                loop_call_overhead_scale: 2,
                duplicated_block_penalty: 0,
                inline_threshold: 12,
                ..speed_inliner_config()
            },
        }
    }

    fn filter_policy_passes(passes: &[Pass], allow_rotate: bool) -> Vec<Pass> {
        passes
            .iter()
            .filter_map(|&pass| match pass {
                Pass::LoopRotate => allow_rotate.then_some(pass),
                Pass::LoopUnroll => Some(Pass::LoopUnrollSmall),
                _ => Some(pass),
            })
            .collect()
    }

    /// Pre-growth portion of [`Self::evm_for_policy`] (rounds 1–3, scalarization,
    /// LICM, GVN, and initial EVM switch formation) up to the snapshot boundary
    /// right before cost-policy loop unrolling.
    pub fn evm_pre_growth_for_policy(policy: EvmCostPolicy) -> Self {
        let allow_rotate = !policy.is_min_size();
        let mut p = Self::new();
        p.inliner_config = Self::inliner_config_for_policy(policy);
        p.add_step(Step::Inline);
        p.add_step(Step::DeadFuncElim);
        p.add_step(Step::FuncPasses(Self::filter_policy_passes(
            PRIMARY_FUNC_PASSES,
            allow_rotate,
        )));
        p.add_step(Step::Inline);
        p.add_step(Step::FuncPasses(Self::filter_policy_passes(
            SECONDARY_FUNC_PASSES,
            allow_rotate,
        )));
        p.add_step(Step::DeadArgElim);
        p.add_step(Step::FuncPasses(POST_DEAD_ARG_CLEANUP_PASSES.to_vec()));
        p.add_step(Step::DeadFuncElim);
        p.add_step(Step::PromoteObjectArgs);
        p.add_step(Step::Inline);
        p.add_step(Step::FuncPasses(Self::filter_policy_passes(
            PRE_POLICY_UNROLL_PASSES,
            allow_rotate,
        )));
        p
    }

    /// Growth and finalization portion of [`Self::evm_for_policy`] with a
    /// per-section [`RuntimeSizeBudget`] (used by Tier 2 recovery).
    pub(crate) fn evm_growth_for_policy_budget(
        policy: EvmCostPolicy,
        runtime_size_budget: RuntimeSizeBudget,
    ) -> Self {
        let mut p = Self::new();
        p.inliner_config = Self::inliner_config_for_policy(policy);
        if !policy.is_min_size() {
            p.add_step(Step::LoopUnrollPolicy {
                policy,
                runtime_size_budget: runtime_size_budget.clone(),
            });
            p.add_step(Step::FuncPasses(POST_POLICY_UNROLL_CLEANUP_PASSES.to_vec()));
        }
        p.add_step(Step::Inline);
        p.add_step(Step::FuncPasses(POST_INLINE_CLEANUP_PASSES.to_vec()));
        if !policy.is_min_size() {
            p.add_step(Step::LoopUnrollPolicy {
                policy,
                runtime_size_budget,
            });
            p.add_step(Step::FuncPasses(POST_FINAL_POLICY_UNROLL_PASSES.to_vec()));
        }
        p.add_step(Step::DeadFuncElim);
        p
    }

    /// Growth and finalization portion of [`Self::evm_for_policy`] (budgeted
    /// cost-policy loop unrolling, late cleanup/inlining, and dead-function
    /// elimination). Can be re-run cheaply from a pre-growth snapshot during
    /// Tier 2 EIP-170 budget recovery.
    pub fn evm_growth_for_policy(policy: EvmCostPolicy, runtime_size_budget: usize) -> Self {
        Self::evm_growth_for_policy_budget(policy, RuntimeSizeBudget::uniform(runtime_size_budget))
    }

    /// Full EVM optimization pipeline driven by [`EvmCostPolicy`] and a
    /// proactive runtime byte budget (`runtime_size_budget`).
    pub fn evm_for_policy(policy: EvmCostPolicy, runtime_size_budget: usize) -> Self {
        let mut p = Self::evm_pre_growth_for_policy(policy);
        let growth = Self::evm_growth_for_policy(policy, runtime_size_budget);
        p.steps.extend(growth.steps);
        p
    }

    /// Optimization pipeline for native code, which runs on a register
    /// machine rather than the EVM.
    ///
    /// O2 runs the speed schedule with an inliner tuned for native code,
    /// unrolling the loops that run a few times after rotating them. O1
    /// stops that schedule after its second of four inline rounds, for
    /// quicker builds. Both end by eliminating checked arithmetic, with the
    /// overflow paths it leaves unreachable, and simplifying with known bits
    /// and ranges again, so code inlined after the first round has its
    /// provably safe overflow checks removed and bounded shift counts masked
    /// too, then coalescing local object copies, narrowing aggregate loads to
    /// the fields read, folding boolean phis, threading returns, forming
    /// switches from comparison trees, fusing comparisons with the
    /// subtractions they guard and converting branches whose paths meet at
    /// once to selects, then hoisting aggregate construction to its inputs.
    /// Os runs the size pipeline, whose inliner and loop unrolling do not
    /// grow code, and ends the same way: a switch is smaller than the tree
    /// of comparisons it replaces, and it takes one jump where the tree
    /// takes a comparison per case.
    pub fn native(level: OptLevel) -> Self {
        let mut pipeline = match level {
            OptLevel::O0 => return Self::none(),
            OptLevel::O1 => Self::optimized(native_inliner_config(), Loops::Unroll, false),
            OptLevel::Os => Self::optimized(size_inliner_config(), Loops::NativeSize, true),
            OptLevel::O2 => Self::optimized(native_inliner_config(), Loops::Unroll, true),
        };
        pipeline.add_step(Step::FuncPasses(vec![
            Pass::CoalesceObjectCopies,
            Pass::NarrowObjectLoads,
            Pass::CheckedArithElim,
            Pass::Sccp,
            Pass::KnownBitsSimplify,
            Pass::BoolPhiFold,
            Pass::ReturnThread,
            Pass::CfgCleanup,
            Pass::SwitchFormation,
            Pass::CompareSubFusion,
            Pass::IfConvert,
            Pass::CfgCleanup,
            Pass::HoistInsertChains,
        ]));
        pipeline.keep_tail_callee_args = true;
        pipeline
    }

    /// Default optimization pipeline with a speed-oriented ordering.
    ///
    /// Current sequence:
    /// 1. `Inline` — module-level inlining (trivial + constrained full inliner),
    ///    followed by `DeadFuncElim` to prune helpers made unreachable by inlining
    /// 2. Per-function passes (parallel):
    ///    - `CfgCleanup`
    ///    - `AggregateCombine`
    ///    - `BranchCanonicalize`
    ///    - `ObjectLoadStore`
    ///    - `AggregateScalarize`
    ///    - `LoadStore`
    ///    - `CheckedArithElim`
    ///    - `JumpThread`
    ///    - `MergeIndexChecks`
    ///    - `RangeBranchSimplify`
    ///    - `LoopRotate` — move header exit tests to the latch
    ///    - `Sccp` — constant propagation + dead code elimination (composite)
    ///    - `ScalarCanonicalize` — local canonical forms for scalar SSA instructions
    ///    - `Gvn` — sparse predicated global value numbering with value-phi resolution
    ///    - `Licm` — loop invariant code motion
    ///    - `CfgCleanup` — clean up after LICM structural changes
    ///    - `ScalarCanonicalize` — canonicalize new local forms exposed by LICM cleanup
    ///    - `Gvn` — second value-numbering round for LICM-exposed redundancy
    ///    - `KnownBitsSimplify` — fact-driven local simplification
    ///    - `Sccp` — second round catches constants exposed by the new local rewrites
    ///    - `BranchCanonicalize`
    ///    - `CfgCleanup` — final cleanup
    /// 3. `Inline` — repeat inlining with freshly simplified callees/callers
    /// 4. Per-function passes (parallel):
    ///    - `CfgCleanup`
    ///    - `AggregateCombine`
    ///    - `BranchCanonicalize`
    ///    - `ObjectLoadStore`
    ///    - `AggregateScalarize`
    ///    - `LoadStore`
    ///    - `CheckedArithElim`
    ///    - `JumpThread`
    ///    - `MergeIndexChecks`
    ///    - `RangeBranchSimplify`
    ///    - `LoopRotate`
    ///    - `Sccp`
    ///    - `ScalarCanonicalize`
    ///    - `Gvn`
    ///    - `Licm` — hoist the invariants of callees this round inlined into loops
    ///    - `Gvn` — fold what hoisting exposes, such as a callee's bounds check
    ///      that the loop's own test decides
    ///    - `BranchCanonicalize`
    ///    - `CfgCleanup`
    /// 5. `DeadArgElim` — remove dead private formals and rewrite direct calls
    /// 6. Per-function cleanup:
    ///    - `CfgCleanup`
    ///    - `Sccp`
    ///    - `BranchCanonicalize`
    ///    - `CfgCleanup`
    /// 7. `DeadFuncElim` — prune unreachable private definitions from object roots
    pub fn default_pipeline() -> Self {
        Self::speed()
    }

    /// Append a step to the pipeline. Returns `&mut Self` for chaining.
    pub fn add_step(&mut self, step: Step) -> &mut Self {
        self.steps.push(step);
        self
    }

    /// Run the full pipeline on a module.
    ///
    /// Steps execute sequentially. [`Step::Inline`] mutates the module
    /// directly; [`Step::FuncPasses`] parallelizes across functions via
    /// `FuncStore::par_for_each`.
    ///
    /// Function behavior analysis runs lazily before `Inline` and before each
    /// pass round in [`Step::FuncPasses`] that needs call attributes. Mutating
    /// rounds mark summaries dirty again, while no-op inline rounds keep the
    /// already-analyzed summaries live for later passes.
    pub fn run(&self, module: &mut Module) {
        self.run_with_report(module);
    }

    /// Run the full pipeline on `module` and return a [`PipelineRunReport`].
    pub fn run_with_report(&self, module: &mut Module) -> PipelineRunReport {
        self.run_with_hooks(module, &mut ())
    }

    /// Run the same pipeline, reporting each module step and each individual
    /// pass inside a function round. Snapshot costs are opt-in.
    pub fn run_with_observer(
        &self,
        module: &mut Module,
        observer: &mut dyn PassObserver,
    ) -> PipelineRunReport {
        self.run_with_hooks(module, &mut Observed::new(observer))
    }

    pub(crate) fn run_with_hooks(
        &self,
        module: &mut Module,
        hooks: &mut impl Hooks,
    ) -> PipelineRunReport {
        let _run_span = info_span!(
            "sonatina.optim.pipeline.run",
            steps_len = self.steps.len(),
            func_count = module.funcs().len()
        )
        .entered();
        let mut report = PipelineRunReport::default();
        let mut func_behavior_dirty = true;
        // One inliner for every inline step, so its history spans them.
        let mut inliner = Inliner::new(self.inliner_config);

        for (step_index, step) in self.steps.iter().enumerate() {
            let _step_span = debug_span!(
                "sonatina.optim.pipeline.step",
                step_index,
                step = step.as_str()
            )
            .entered();
            if !matches!(step, Step::FuncPasses(_)) {
                hooks.before(step.as_str(), module);
            }
            let changed = match step {
                Step::Inline => {
                    if func_behavior_dirty {
                        let _span =
                            trace_span!("sonatina.optim.pipeline.func_behavior_analyze").entered();
                        func_behavior::analyze_module(module);
                    }
                    let _span = debug_span!("sonatina.optim.pipeline.inline").entered();
                    let stats = {
                        let _span = trace_span!("sonatina.optim.pipeline.pass.inliner").entered();
                        inliner.run(module)
                    };
                    func_behavior_dirty = stats.changed;
                    stats.changed
                }
                Step::FuncPasses(passes) => {
                    let _span = debug_span!(
                        "sonatina.optim.pipeline.func_passes",
                        pass_count = passes.len()
                    )
                    .entered();
                    run_round_with_hooks(
                        module,
                        passes,
                        &mut func_behavior_dirty,
                        PassScope::Module,
                        hooks,
                    );
                    continue;
                }
                Step::DeadArgElim => {
                    let _span = debug_span!("sonatina.optim.pipeline.dead_arg_elim").entered();
                    let roots = if self.keep_tail_callee_args {
                        recursive_tail_callees(module)
                    } else {
                        Vec::new()
                    };
                    let stats = run_dead_arg_elim(module, &roots, DeadArgElimConfig::default());
                    func_behavior_dirty = true;
                    stats.rewritten_funcs != 0
                }
                Step::PromoteObjectArgs => {
                    let _span =
                        debug_span!("sonatina.optim.pipeline.promote_object_args").entered();
                    let stats = ObjectArgPromotion::default().run(module);
                    func_behavior_dirty = true;
                    stats.promoted_args != 0
                }
                Step::DeadFuncElim => {
                    let _span = debug_span!("sonatina.optim.pipeline.dead_func_elim").entered();
                    let roots = collect_object_roots(module);
                    let stats = run_dead_func_elim(module, &roots, DeadFuncElimConfig::default());
                    func_behavior_dirty = true;
                    stats.removed_defs != 0
                }
                Step::LoopUnrollPolicy {
                    policy,
                    runtime_size_budget,
                } => {
                    let _span = debug_span!(
                        "sonatina.optim.pipeline.loop_unroll_policy",
                        target_runs = %policy.target_runs,
                        default_budget = runtime_size_budget.default_bytes
                    )
                    .entered();
                    let stats = run_loop_unroll_for_policy(module, *policy, runtime_size_budget);
                    if stats.changed {
                        func_behavior_dirty = true;
                    }
                    report.unrolled_loops =
                        report.unrolled_loops.saturating_add(stats.unrolled_loops);
                    report.max_section_est_bytes = report
                        .max_section_est_bytes
                        .max(stats.max_section_est_bytes);
                    for (sec_name, sec_stat) in stats.sections {
                        let entry = report.section_stats.entry(sec_name).or_default();
                        entry.est_bytes = sec_stat.est_bytes;
                        entry.unrolled_loops =
                            entry.unrolled_loops.saturating_add(sec_stat.unrolled_loops);
                    }
                    stats.changed
                }
            };
            hooks.after(step.as_str(), module, changed);
        }
        report
    }
}

impl Default for Pipeline {
    /// Returns [`Pipeline::default_pipeline`], not an empty pipeline.
    fn default() -> Self {
        Self::default_pipeline()
    }
}

/// The machine round must use the same rewrites with and without a recorder.
pub(crate) enum PassScope<'a> {
    Module,
    Functions(&'a [FuncRef]),
    Machine(&'a [FuncRef], Option<&'a mut StepRecorder>),
}

pub(crate) fn run_function_pass_round(
    module: &Module,
    passes: &[Pass],
    func_behavior_dirty: &mut bool,
    scope: PassScope<'_>,
) {
    run_round_with_hooks(module, passes, func_behavior_dirty, scope, &mut ());
}

fn run_round_with_hooks(
    module: &Module,
    passes: &[Pass],
    func_behavior_dirty: &mut bool,
    mut scope: PassScope<'_>,
    hooks: &mut impl Hooks,
) {
    let mut round_facts = RoundFacts::default();
    for &pass in passes {
        if *func_behavior_dirty && pass.needs_func_behavior() {
            let _span = trace_span!("sonatina.optim.pipeline.func_behavior_analyze").entered();
            func_behavior::analyze_module(module);
            *func_behavior_dirty = false;
        }
        hooks.before(pass.as_str(), module);
        let result = run_module_pass(pass, module, &mut scope, &mut round_facts);
        hooks.after(pass.as_str(), module, result.changed);
        if result.changed && result.invalidates_func_behavior {
            *func_behavior_dirty = true;
        }
        if result.changed && result.invalidates_object_facts {
            round_facts.clear();
        }
    }
}

#[derive(Default)]
struct RoundFacts {
    objects: Option<ModuleObjectFacts>,
}

impl RoundFacts {
    fn clear(&mut self) {
        self.objects = None;
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct PassResult {
    changed: bool,
    invalidates_func_behavior: bool,
    invalidates_object_facts: bool,
}

impl PassResult {
    fn new(pass: Pass, changed: bool) -> Self {
        Self {
            changed,
            invalidates_func_behavior: pass.invalidates_func_behavior(),
            invalidates_object_facts: pass.invalidates_object_facts(),
        }
    }
}

fn run_module_pass(
    pass: Pass,
    module: &Module,
    scope: &mut PassScope<'_>,
    round_facts: &mut RoundFacts,
) -> PassResult {
    let _span = debug_span!("sonatina.optim.pipeline.pass_round", pass = pass.as_str()).entered();
    if pass.needs_object_facts() {
        round_facts
            .objects
            .get_or_insert_with(|| ModuleObjectFacts::compute(module));
    }
    let object_effects = round_facts.objects.as_ref().map(ModuleObjectFacts::effects);
    let local_object_args = round_facts
        .objects
        .as_ref()
        .map(ModuleObjectFacts::local_args);
    // Infer from the complete baseline before any caller/callee is scalarized.
    // This map is owned by this one batch, never by the reusable round cache.
    let arg_invariance = (pass == Pass::AggregateScalarize)
        .then(|| compute_arg_invariance(module, round_facts.objects.as_ref().unwrap()));
    let tail_callers: FxHashSet<_> = if pass == Pass::CompareSubFusion {
        tail_callers(module).into_iter().collect()
    } else {
        FxHashSet::default()
    };
    let changed = AtomicBool::new(false);
    let machine = matches!(scope, PassScope::Machine(..));
    let run_on = |func_ref: FuncRef, func: &mut Function, log: Option<&mut StepLog>| {
        let _span = debug_span!(
            "sonatina.optim.pipeline.function",
            func_ref = func_ref.as_u32()
        )
        .entered();
        let mut ctx = PassContext {
            machine,
            ..Default::default()
        };
        if run_pass(
            pass,
            Some(func_ref),
            func,
            &mut ctx,
            local_object_args,
            object_effects,
            arg_invariance
                .as_ref()
                .and_then(|proofs| proofs.get(&func_ref)),
            tail_callers.contains(&func_ref),
            log,
        )
        .changed
        {
            changed.store(true, Ordering::Relaxed);
        }
    };
    match scope {
        PassScope::Machine(funcs, Some(recorder)) => {
            let logs = recorder.begin_pass(module, pass.into());
            let logs = sonatina_ir::parallel::map_owned(
                &module.func_store,
                funcs.iter().copied().zip(logs).collect(),
                |(func_ref, mut log)| {
                    module
                        .func_store
                        .modify(func_ref, |func| run_on(func_ref, func, Some(&mut log)));
                    log
                },
            );
            recorder.end_pass(logs);
        }
        PassScope::Functions(funcs) | PassScope::Machine(funcs, None) => {
            sonatina_ir::parallel::for_each(&module.func_store, funcs, |&func_ref| {
                module
                    .func_store
                    .modify(func_ref, |func| run_on(func_ref, func, None));
            })
        }
        PassScope::Module => module
            .func_store
            .par_for_each(|func_ref, func| run_on(func_ref, func, None)),
    }
    PassResult::new(pass, changed.load(Ordering::Relaxed))
}

/// Reusable analysis allocations for a single pass sequence on one function.
///
/// Analyses are recomputed fresh before each pass that needs them;
/// the allocated storage is reused across passes to avoid repeated heap
/// allocation.
#[derive(Default)]
struct PassContext {
    machine: bool,
    cfg: ControlFlowGraph,
    domtree: DomTree,
    lpt: LoopTree,
}

/// Dispatch a single pass, recomputing any required analyses from the
/// current function state. The passes of the EVM machine round report their
/// steps to `log`.
#[allow(clippy::too_many_arguments)]
fn run_pass(
    pass: Pass,
    func_ref: Option<FuncRef>,
    func: &mut Function,
    ctx: &mut PassContext,
    local_object_args: Option<&LocalObjectArgMap>,
    object_effects: Option<&ObjectEffectSummaryMap>,
    arg_invariance: Option<&FunctionArgInvariance>,
    tail_caller: bool,
    mut log: Option<&mut StepLog>,
) -> PassResult {
    let _span = trace_span!("sonatina.optim.pipeline.pass", pass = pass.as_str()).entered();
    let changed = match pass {
        Pass::LegalizeMultiResult => {
            let _span = trace_span!("sonatina.optim.pipeline.pass.legalize_multi_result").entered();
            legalize_multi_result(func)
        }
        Pass::CfgCleanup => {
            let _span = trace_span!("sonatina.optim.pipeline.pass.cfg_cleanup").entered();
            let changed = CfgCleanup::new().run(func);
            StepLog::step(&mut log, 0, StepKind::CfgCleanup, func, None);
            changed
        }
        Pass::AggregateCombine => {
            let _span = trace_span!("sonatina.optim.pipeline.pass.aggregate_combine").entered();
            AggregateCombine::default().run_with_effects(func, object_effects)
        }
        Pass::BranchCanonicalize => {
            let _span = trace_span!("sonatina.optim.pipeline.pass.branch_canonicalize").entered();
            let changed = BranchCanonicalize::new().run(func);
            StepLog::step(&mut log, 0, StepKind::BranchCanonicalize, func, None);
            changed
        }
        Pass::ObjectLoadStore => {
            let _span = trace_span!("sonatina.optim.pipeline.pass.object_load_store").entered();
            if let (Some(func_ref), Some(local_object_args), Some(object_effects)) =
                (func_ref, local_object_args, object_effects)
            {
                ObjectLoadStore::default().run_for_func(
                    func_ref,
                    func,
                    local_object_args,
                    object_effects,
                )
            } else {
                ObjectLoadStore::default().run(func)
            }
        }
        Pass::AggregateScalarize => {
            let _span = trace_span!("sonatina.optim.pipeline.pass.aggregate_scalarize").entered();
            if let (Some(func_ref), Some(local_object_args), Some(object_effects)) =
                (func_ref, local_object_args, object_effects)
            {
                AggregateScalarize::default().run_for_func(
                    func_ref,
                    func,
                    local_object_args,
                    object_effects,
                    arg_invariance,
                )
            } else {
                AggregateScalarize::default().run(func)
            }
        }
        Pass::LoadStore => {
            let _span = trace_span!("sonatina.optim.pipeline.pass.load_store").entered();
            {
                let _span = trace_span!("sonatina.optim.pipeline.load_store.compute_cfg").entered();
                ctx.cfg.compute(func);
            }
            let mut solver = LoadStoreSolver::new();
            {
                let _span = trace_span!("sonatina.optim.pipeline.load_store.solve").entered();
                solver.run_with_effects(func, &mut ctx.cfg, object_effects)
            }
        }
        Pass::ScalarCanonicalize => {
            let _span = trace_span!("sonatina.optim.pipeline.pass.scalar_canonicalize").entered();
            ScalarCanonicalize::new().run_with_steps(func, log)
        }
        Pass::BitScan => {
            let _span = trace_span!("sonatina.optim.pipeline.pass.bit_scan").entered();
            super::bit_scan::run(func)
        }
        Pass::KnownBitsSimplify => {
            let _span = trace_span!("sonatina.optim.pipeline.pass.known_bits_simplify").entered();
            if ctx.machine {
                KnownBitsSimplify::new().run_machine(func, log)
            } else {
                KnownBitsSimplify::new().run(func)
            }
        }
        Pass::CheckedArithElim => {
            let _span = trace_span!("sonatina.optim.pipeline.pass.checked_arith_elim").entered();
            if !has_supported_checked_arith(func) {
                false
            } else {
                {
                    let _span =
                        trace_span!("sonatina.optim.pipeline.checked_arith_elim.compute_cfg")
                            .entered();
                    ctx.cfg.compute(func);
                }
                {
                    let _span =
                        trace_span!("sonatina.optim.pipeline.checked_arith_elim.compute_domtree")
                            .entered();
                    ctx.domtree.compute(&ctx.cfg);
                }
                {
                    let _span =
                        trace_span!("sonatina.optim.pipeline.checked_arith_elim.compute_looptree")
                            .entered();
                    ctx.lpt.compute(&ctx.cfg, &ctx.domtree);
                }
                {
                    let _span =
                        trace_span!("sonatina.optim.pipeline.checked_arith_elim.solve").entered();
                    CheckedArithElim::new().run(func, &ctx.cfg, &ctx.domtree, &ctx.lpt)
                }
            }
        }
        Pass::JumpThread => {
            let _span = trace_span!("sonatina.optim.pipeline.pass.jump_thread").entered();
            JumpThread::new().run(func)
        }
        Pass::BoolPhiFold => {
            let _span = trace_span!("sonatina.optim.pipeline.pass.bool_phi_fold").entered();
            BoolPhiFold::new().run(func)
        }
        Pass::ReturnThread => {
            let _span = trace_span!("sonatina.optim.pipeline.pass.return_thread").entered();
            ReturnThread.run(func)
        }
        Pass::NarrowObjectLoads => {
            let _span = trace_span!("sonatina.optim.pipeline.pass.narrow_object_loads").entered();
            NarrowObjectLoads.run(func)
        }
        Pass::IfConvert => {
            let _span = trace_span!("sonatina.optim.pipeline.pass.if_convert").entered();
            IfConvert.run(func)
        }
        Pass::CoalesceObjectCopies => {
            let _span =
                trace_span!("sonatina.optim.pipeline.pass.coalesce_object_copies").entered();
            ctx.cfg.compute(func);
            ctx.domtree.compute(&ctx.cfg);
            CoalesceObjectCopies.run(func, &ctx.cfg, &ctx.domtree)
        }
        Pass::HoistInsertChains => {
            let _span = trace_span!("sonatina.optim.pipeline.pass.hoist_insert_chains").entered();
            ctx.cfg.compute(func);
            ctx.domtree.compute(&ctx.cfg);
            ctx.lpt.compute(&ctx.cfg, &ctx.domtree);
            HoistInsertChains.run(func, &ctx.domtree, &ctx.lpt)
        }
        Pass::SwitchFormation => {
            let _span = trace_span!("sonatina.optim.pipeline.pass.switch_formation").entered();
            SwitchFormation::new().run(func)
        }
        Pass::SwitchFormationEvm => {
            let _span = trace_span!("sonatina.optim.pipeline.pass.switch_formation_evm").entered();
            SwitchFormation::for_evm().run(func)
        }
        Pass::CompareSubFusion => {
            let _span = trace_span!("sonatina.optim.pipeline.pass.compare_sub_fusion").entered();
            ctx.cfg.compute(func);
            ctx.domtree.compute(&ctx.cfg);
            let switches: Vec<_> = match func_ref.filter(|_| tail_caller) {
                Some(func_ref) => {
                    let sites = tail_calls(func_ref, func)
                        .into_iter()
                        .map(|(call, _)| call)
                        .collect();
                    tail_switches(func, &sites)
                        .into_iter()
                        .map(|(br_table, _)| br_table)
                        .collect()
                }
                None => Vec::new(),
            };
            CompareSubFusion::new().run(func, &ctx.domtree, &switches)
        }
        Pass::MergeIndexChecks => {
            let _span = trace_span!("sonatina.optim.pipeline.pass.merge_index_checks").entered();
            if !has_conditional_branch(func) {
                false
            } else {
                ctx.cfg.compute(func);
                MergeIndexChecks.run(func, &ctx.cfg)
            }
        }
        Pass::RangeBranchSimplify => {
            let _span = trace_span!("sonatina.optim.pipeline.pass.range_branch_simplify").entered();
            if !has_conditional_branch(func) {
                false
            } else {
                {
                    let _span =
                        trace_span!("sonatina.optim.pipeline.range_branch_simplify.compute_cfg")
                            .entered();
                    ctx.cfg.compute(func);
                }
                {
                    let _span = trace_span!(
                        "sonatina.optim.pipeline.range_branch_simplify.compute_domtree"
                    )
                    .entered();
                    ctx.domtree.compute(&ctx.cfg);
                }
                {
                    let _span = trace_span!(
                        "sonatina.optim.pipeline.range_branch_simplify.compute_looptree"
                    )
                    .entered();
                    ctx.lpt.compute(&ctx.cfg, &ctx.domtree);
                }
                {
                    let _span = trace_span!("sonatina.optim.pipeline.range_branch_simplify.solve")
                        .entered();
                    RangeBranchSimplify::new().run(func, &ctx.cfg, &ctx.domtree, &ctx.lpt)
                }
            }
        }
        Pass::Sccp => {
            let _span = trace_span!("sonatina.optim.pipeline.pass.sccp").entered();
            // SccpSolver::run is composite: internally does
            //   CfgCleanup → SCCP solving → CfgCleanup → ADCE.
            {
                let _span = trace_span!("sonatina.optim.pipeline.sccp.compute_cfg").entered();
                ctx.cfg.compute(func);
            }
            let mut solver = SccpSolver::new();
            let changed = {
                let _span = trace_span!("sonatina.optim.pipeline.sccp.solve").entered();
                solver.run_with_steps(func, &mut ctx.cfg, log.as_deref_mut())
            };
            let cleaned = {
                let _span = trace_span!("sonatina.optim.pipeline.sccp.cleanup").entered();
                CfgCleanup::new().run(func)
            };
            StepLog::step(&mut log, 6, StepKind::CfgCleanup, func, None);
            changed || cleaned
        }
        Pass::Adce => {
            let _span = trace_span!("sonatina.optim.pipeline.pass.adce").entered();
            AdceSolver::with_call_policy(AdceCallPolicy::UseCurrentFuncEffects)
                .run_with_steps(func, log, 0)
        }
        Pass::Licm => {
            let _span = trace_span!("sonatina.optim.pipeline.pass.licm").entered();
            {
                let _span = trace_span!("sonatina.optim.pipeline.licm.compute_cfg").entered();
                ctx.cfg.compute(func);
            }
            {
                let _span = trace_span!("sonatina.optim.pipeline.licm.compute_domtree").entered();
                ctx.domtree.compute(&ctx.cfg);
            }
            {
                let _span = trace_span!("sonatina.optim.pipeline.licm.compute_looptree").entered();
                ctx.lpt.compute(&ctx.cfg, &ctx.domtree);
            }
            let mut solver = LicmSolver::new();
            let mut object_memory = ObjectMemoryAnalysis::default();
            let func_local_object_args = func_ref
                .and_then(|func_ref| local_object_args.and_then(|args| args.get(&func_ref)));
            object_memory.compute(func, func_local_object_args, object_effects);
            let changed = {
                let _span = trace_span!("sonatina.optim.pipeline.licm.solve").entered();
                solver.run_with_object_memory(
                    func,
                    &mut ctx.cfg,
                    &mut ctx.lpt,
                    Some(&object_memory),
                )
            };
            let cleaned = {
                let _span = trace_span!("sonatina.optim.pipeline.licm.cleanup").entered();
                CfgCleanup::new().run(func)
            };
            changed || cleaned
        }
        Pass::LoopRotate => {
            let _span = trace_span!("sonatina.optim.pipeline.pass.loop_rotate").entered();
            LoopRotate::new().run(func)
        }
        Pass::LoopUnroll => {
            let _span = trace_span!("sonatina.optim.pipeline.pass.loop_unroll").entered();
            LoopUnroll::default().run(func)
        }
        Pass::LoopUnrollEvm => {
            let _span = trace_span!("sonatina.optim.pipeline.pass.loop_unroll_evm").entered();
            let changed = LoopUnroll::small().run(func);
            super::loop_unroll::run_hinted_ladders(func) || changed
        }
        Pass::LoopUnrollSmall => {
            let _span = trace_span!("sonatina.optim.pipeline.pass.loop_unroll_small").entered();
            LoopUnroll::small().run(func)
        }
        Pass::LoopStrengthReduce => {
            let _span = trace_span!("sonatina.optim.pipeline.pass.loop_strength_reduce").entered();
            {
                let _span = trace_span!("sonatina.optim.pipeline.loop_strength_reduce.compute_cfg")
                    .entered();
                ctx.cfg.compute(func);
            }
            {
                let _span =
                    trace_span!("sonatina.optim.pipeline.loop_strength_reduce.compute_domtree")
                        .entered();
                ctx.domtree.compute(&ctx.cfg);
            }
            {
                let _span =
                    trace_span!("sonatina.optim.pipeline.loop_strength_reduce.compute_looptree")
                        .entered();
                ctx.lpt.compute(&ctx.cfg, &ctx.domtree);
            }
            {
                let _span =
                    trace_span!("sonatina.optim.pipeline.loop_strength_reduce.solve").entered();
                LoopStrengthReduce::new().run(func, &mut ctx.cfg, &mut ctx.domtree, &mut ctx.lpt)
            }
        }
        Pass::CodeSink => {
            let _span = trace_span!("sonatina.optim.pipeline.pass.code_sink").entered();
            {
                let _span = trace_span!("sonatina.optim.pipeline.code_sink.compute_cfg").entered();
                ctx.cfg.compute(func);
            }
            {
                let _span =
                    trace_span!("sonatina.optim.pipeline.code_sink.compute_domtree").entered();
                ctx.domtree.compute(&ctx.cfg);
            }
            {
                let _span =
                    trace_span!("sonatina.optim.pipeline.code_sink.compute_looptree").entered();
                ctx.lpt.compute(&ctx.cfg, &ctx.domtree);
            }
            CodeSink::new().run(func, &ctx.cfg, &ctx.domtree, &ctx.lpt)
        }
        Pass::Gvn => {
            let _span = trace_span!("sonatina.optim.pipeline.pass.gvn").entered();
            {
                let _span = trace_span!("sonatina.optim.pipeline.gvn.compute_cfg").entered();
                ctx.cfg.compute(func);
            }
            {
                let _span = trace_span!("sonatina.optim.pipeline.gvn.compute_domtree").entered();
                ctx.domtree.compute(&ctx.cfg);
            }
            let mut solver = GvnSolver::new();
            let mut object_memory = ObjectMemoryAnalysis::default();
            let func_local_object_args = func_ref
                .and_then(|func_ref| local_object_args.and_then(|args| args.get(&func_ref)));
            object_memory.compute(func, func_local_object_args, object_effects);
            {
                let _span = trace_span!("sonatina.optim.pipeline.gvn.solve").entered();
                solver.run_with_steps(
                    func,
                    &mut ctx.cfg,
                    &mut ctx.domtree,
                    Some(&object_memory),
                    log,
                )
            }
        }
        Pass::RebuildUsers => {
            let _span = trace_span!("sonatina.optim.pipeline.pass.rebuild_users").entered();
            func.rebuild_users();
            false
        }
    };
    PassResult::new(pass, changed)
}

#[cfg(test)]
mod tests {
    use super::*;
    use smallvec::smallvec;
    use sonatina_ir::{
        Type,
        builder::test_util::*,
        inst::{
            arith::{Add, Mul},
            control_flow::{Call, Return},
            data::ObjLoad,
        },
        ir_writer::FuncWriter,
        module::{FuncHints, InlineHint},
        prelude::*,
    };
    use sonatina_parser::parse_module;
    use sonatina_verifier::{VerificationLevel, VerifierConfig, verify_module};

    /// Build a module with a single function: `fn test(i32) -> i32 { arg0 + 1 }`.
    fn build_test_module() -> sonatina_ir::module::Module {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I32], Type::I32);
        let is = evm.inst_set();

        let b0 = builder.append_block();
        builder.switch_to_block(b0);

        let arg = builder.args()[0];
        let c1 = builder.make_imm_value(1i32);
        let sum = builder.insert_inst_with(|| Add::new(is, arg, c1), Type::I32);
        builder.insert_inst_no_result_with(|| Return::new_single(is, sum));
        builder.seal_all();
        builder.finish();

        mb.build()
    }

    fn run_test_func_passes(module: &mut sonatina_ir::module::Module, passes: &[Pass]) {
        let mut pipeline = Pipeline::new();
        pipeline.add_step(Step::FuncPasses(passes.to_vec()));
        pipeline.run(module);
    }

    #[test]
    fn load_store_forwards_across_calls_without_memory_accesses() {
        // `load_store` reads the callee's object accesses from the object
        // effect summaries; without them every call may access any memory.
        let mut module = parse_module(
            r#"
target = "evm-ethereum-osaka"
func private %inc(v0.i256) -> i256 {
block0:
    v1.i256 = add v0 1.i256;
    return v1;
}
func public %f(v0.*i256, v1.i256) -> i256 {
block0:
    mstore v0 1.i256 i256;
    v2.i256 = call %inc v1;
    v3.i256 = mload v0 i256;
    v4.i256 = add v2 v3;
    return v4;
}
"#,
        )
        .unwrap()
        .module;
        run_test_func_passes(&mut module, &[Pass::LoadStore]);
        let f = module
            .funcs()
            .into_iter()
            .find(|&func| module.ctx.func_sig(func, |sig| sig.name() == "f"))
            .unwrap();
        module.func_store.view(f, |func| {
            let text = FuncWriter::new(f, func).dump_string();
            assert!(!text.contains("mload"), "{text}");
        });
    }

    #[test]
    fn object_facts_are_recomputed_after_same_signature_call_changes() {
        for change_call in [false, true] {
            let module = parse_module(
                r#"
target = "evm-ethereum-osaka"
func private %read(v0.objref<i256>) {
block0:
    v1.i256 = obj.load v0;
    return;
}
func private %write(v0.objref<i256>) {
block0:
    obj.store v0 22.i256;
    return;
}
func private %helper(v0.objref<i256>) {
block0:
    call %read v0;
    return;
}
func private %f(v0.objref<i256>, v1.objref<i256>) -> i256 {
block0:
    v2.i256 = obj.load v0;
    call %helper v1;
    v3.i256 = obj.load v0;
    v4.i256 = add v2 v3;
    return v4;
}
"#,
            )
            .unwrap()
            .module;
            let lookup = |name| {
                module
                    .funcs()
                    .into_iter()
                    .find(|&func| module.ctx.func_sig(func, |sig| sig.name() == name))
                    .unwrap()
            };
            let helper = lookup("helper");
            let observer = lookup("f");
            let writer = lookup("write");
            let config = VerifierConfig::for_level(VerificationLevel::Full);
            assert!(verify_module(&module, &config).is_ok());

            // Warm the module analyses without rewriting the observer. The round
            // owns its snapshot; it cannot be supplied to the next round.
            let mut behavior_dirty = true;
            run_function_pass_round(
                &module,
                &[Pass::AggregateCombine],
                &mut behavior_dirty,
                PassScope::Functions(&[helper]),
            );
            if change_call {
                module.func_store.modify(helper, |func| {
                    let inst = func
                        .layout
                        .iter_inst(func.layout.entry_block().unwrap())
                        .find(|&inst| func.dfg.downcast::<&Call>(inst).is_some())
                        .unwrap();
                    let call =
                        Call::new_unchecked(func.inst_set(), writer, smallvec![func.arg_values[0]]);
                    func.dfg.replace_inst(inst, Box::new(call));
                    func.rebuild_users();
                });
            }
            run_function_pass_round(
                &module,
                &[Pass::AggregateScalarize],
                &mut behavior_dirty,
                PassScope::Functions(&[observer]),
            );
            assert!(verify_module(&module, &config).is_ok());
            module.func_store.view(observer, |func| {
                let text = FuncWriter::new(observer, func).dump_string();
                assert_eq!(
                    text.matches("obj.load").count(),
                    if change_call { 2 } else { 1 },
                    "{text}"
                );
            });
        }
    }

    #[test]
    fn object_facts_refresh_within_a_round_after_cfg_rewrites() {
        let mut module = parse_module(
            r#"
target = "evm-ethereum-osaka"
func private %helper(v0.objref<i256>) {
block0:
    br 0.i1 block1 block2;
block1:
    obj.store v0 22.i256;
    return;
block2:
    return;
}
func private %f(v0.objref<i256>, v1.objref<i256>) -> i256 {
block0:
    v2.i256 = obj.load v0;
    call %helper v1;
    v3.i256 = obj.load v0;
    v4.i256 = add v2 v3;
    return v4;
}
"#,
        )
        .unwrap()
        .module;
        let config = VerifierConfig::for_level(VerificationLevel::Full);
        assert!(verify_module(&module, &config).is_ok());
        run_test_func_passes(
            &mut module,
            &[Pass::AggregateCombine, Pass::Sccp, Pass::AggregateScalarize],
        );
        assert!(verify_module(&module, &config).is_ok());
        let observer = module
            .funcs()
            .into_iter()
            .find(|&func| module.ctx.func_sig(func, |sig| sig.name() == "f"))
            .unwrap();
        module.func_store.view(observer, |func| {
            let text = FuncWriter::new(observer, func).dump_string();
            assert_eq!(text.matches("obj.load").count(), 1, "{text}");
        });
    }

    #[test]
    fn final_inline_cleanup_scalarizes_reconstructed_aggregate_stores() {
        let mut module = parse_module(
            r#"
target = "evm-ethereum-osaka"
type @Pair = { i256, i256 };
func private %entry(v0.objref<@Pair>, v1.i256) -> i256 {
block0:
    v2.objref<i256> = obj.proj v0 0.i8;
    v3.i256 = obj.load v2;
    v5.@Pair = agg.make @Pair v3 v1;
    v6.objref<@Pair> = obj.alloc @Pair;
    obj.store v6 v5;
    v7.objref<i256> = obj.proj v6 0.i8;
    v8.i256 = obj.load v7;
    return v8;
}
"#,
        )
        .unwrap()
        .module;
        let config = VerifierConfig::for_level(VerificationLevel::Full);
        let report = verify_module(&module, &config);
        assert!(report.is_ok(), "{report:?}");
        run_test_func_passes(&mut module, POST_INLINE_CLEANUP_PASSES);
        let report = verify_module(&module, &config);
        assert!(report.is_ok(), "{report:?}");
        let function = module.funcs()[0];
        let text = module.func_store.view(function, |func| {
            FuncWriter::new(function, func).dump_string()
        });
        assert!(!text.contains("insert_value"), "{text}");
        assert!(!text.contains("obj.alloc"), "{text}");
        assert_eq!(text.matches("obj.load").count(), 1, "{text}");
    }

    #[test]
    fn secondary_passes_hoist_loop_invariant_loads_of_inlined_helpers() {
        // `%bump_all` is a vector update loop just after a later inline round
        // spliced the helper that bounds-checks and indexes the vector into
        // its body: the helper reloads the vector's length and pointer on
        // every iteration, and its bounds check repeats the loop's own test.
        // In `%store_either`, both arms multiply by a header phi of equal
        // values: only GVN shows the products invariant, and they become one
        // only once LICM has moved both to the preheader, so LICM must run
        // between the two GVNs.
        let mut module = parse_module(
            r#"
target = "x86_64-unknown-native"
type @vec = {*i8, i64, i64};
declare external %panic(i64);
func private %bump_all(noalias nocapture v0.objref<@vec>) {
block0:
    v1.objref<i64> = obj.proj v0 1.i256;
    v2.i64 = obj.load v1;
    jump block1;
block1:
    v3.i64 = phi (0.i64 block0) (v16 block6);
    v4.i1 = lt v3 v2;
    br v4 block2 block7;
block2:
    v5.objref<i64> = obj.proj v0 1.i256;
    v6.i64 = obj.load v5;
    v7.i1 = lt v3 v6;
    br v7 block4 block3;
block3:
    call %panic 50.i64;
    unreachable;
block4:
    v8.objref<*i8> = obj.proj v0 0.i256;
    v9.*i8 = obj.load v8;
    v10.i64 = shl 3.i64 v3;
    v11.*i8 = gep v9 v10;
    v12.i64 = mload v11 i64;
    (v13.i64, v14.i1) = uaddo v12 1.i64;
    br v14 block5 block6;
block5:
    call %panic 17.i64;
    unreachable;
block6:
    mstore v11 v13 i64;
    v16.i64 = add v3 1.i64;
    jump block1;
block7:
    return;
}
func private %store_either(v0.*i64, v1.i64, v2.i64) {
block0:
    v3.i64 = add v2 1.i64;
    jump block1;
block1:
    v4.i64 = phi (0.i64 block0) (v12 block5);
    v5.i64 = phi (v3 block0) (v13 block5);
    v6.i1 = lt v4 v1;
    br v6 block2 block6;
block2:
    v7.i64 = and v4 1.i64;
    v8.i1 = is_zero v7;
    br v8 block3 block4;
block3:
    v9.i64 = mul v5 v2;
    mstore v0 v9 i64;
    jump block5;
block4:
    v10.i64 = mul v5 v2;
    v11.*i64 = gep v0 1.i64;
    mstore v11 v10 i64;
    jump block5;
block5:
    v12.i64 = add v4 1.i64;
    v13.i64 = add v2 1.i64;
    jump block1;
block6:
    return;
}
"#,
        )
        .unwrap()
        .module;
        run_test_func_passes(&mut module, SECONDARY_FUNC_PASSES);
        let config = VerifierConfig::for_level(VerificationLevel::Full);
        let report = verify_module(&module, &config);
        assert!(report.is_ok(), "{report:?}");
        // The loads and products each function must leave outside its loop.
        for (name, loads, products) in [("bump_all", 2, 0), ("store_either", 0, 1)] {
            let func_ref = module
                .funcs()
                .into_iter()
                .find(|&func| module.ctx.func_sig(func, |sig| sig.name() == name))
                .unwrap();
            module.func_store.view(func_ref, |func| {
                let text = FuncWriter::new(func_ref, func).dump_string();
                let mut cfg = ControlFlowGraph::new();
                cfg.compute(func);
                let mut domtree = DomTree::new();
                domtree.compute(&cfg);
                let mut lpt = LoopTree::new();
                lpt.compute(&cfg, &domtree);
                assert_eq!(lpt.loop_num(), 1, "{text}");
                let hoisted: Vec<_> = func
                    .layout
                    .iter_all_insts()
                    .filter(|&inst| {
                        func.dfg.downcast::<&ObjLoad>(inst).is_some()
                            || func.dfg.downcast::<&Mul>(inst).is_some()
                    })
                    .collect();
                let count = |is_load: bool| {
                    hoisted
                        .iter()
                        .filter(|&&inst| func.dfg.downcast::<&ObjLoad>(inst).is_some() == is_load)
                        .count()
                };
                assert_eq!((count(true), count(false)), (loads, products), "{text}");
                assert!(
                    hoisted
                        .iter()
                        .all(|&inst| lpt.loop_of_block(func.layout.inst_block(inst)).is_none()),
                    "{text}"
                );
                assert!(!text.contains("call %panic 50"), "{text}");
            });
        }
    }

    #[test]
    fn default_pipeline_runs() {
        let pipeline = Pipeline::default_pipeline();
        let mut module = build_test_module();
        pipeline.run(&mut module);
    }

    #[test]
    fn default_pipeline_uses_speed_profile() {
        let pipeline = Pipeline::default_pipeline();
        assert_eq!(
            pipeline.inliner_config.splice_max_insts,
            Pipeline::speed().inliner_config.splice_max_insts
        );
        assert_eq!(
            pipeline.inliner_config.max_total_growth,
            Pipeline::speed().inliner_config.max_total_growth
        );
        assert_ne!(
            pipeline.inliner_config.max_total_growth,
            Pipeline::size().inliner_config.max_total_growth
        );
    }

    #[test]
    fn custom_pipeline_runs() {
        let mut pipeline = Pipeline::new();
        pipeline.add_step(Step::FuncPasses(vec![
            Pass::CfgCleanup,
            Pass::Adce,
            Pass::CfgCleanup,
        ]));

        let mut module = build_test_module();
        pipeline.run(&mut module);
    }

    #[test]
    fn inline_then_optimize() {
        let mut pipeline = Pipeline::new();
        pipeline
            .add_step(Step::Inline)
            .add_step(Step::FuncPasses(vec![Pass::CfgCleanup, Pass::Sccp]));

        let mut module = build_test_module();
        pipeline.run(&mut module);
    }

    #[test]
    fn empty_pipeline_is_identity() {
        let pipeline = Pipeline::new();
        let mut module = build_test_module();
        pipeline.run(&mut module);
    }

    #[test]
    fn licm_pass_triggers_func_behavior_analysis() {
        assert!(Pass::Licm.needs_func_behavior());
        assert!(Pass::Licm.invalidates_func_behavior());
    }

    #[test]
    fn func_passes_single_function_module() {
        let mut module = build_test_module();
        run_test_func_passes(
            &mut module,
            &[
                Pass::CfgCleanup,
                Pass::Sccp,
                Pass::ScalarCanonicalize,
                Pass::Gvn,
                Pass::KnownBitsSimplify,
            ],
        );
    }

    #[test]
    fn func_passes_refresh_func_behavior_between_passes() {
        let source = r#"
target = "evm-ethereum-osaka"

func private %exit_now() {
    block0:
        br 1.i1 block1 block2;

    block1:
        evm_return 0.i256 0.i256;

    block2:
        return;
}

func private %caller() {
    block0:
        call %exit_now;
        return;
}
"#;

        let mut module = parse_module(source).expect("parse should succeed").module;
        let mut pipeline = Pipeline::new();
        pipeline.add_step(Step::FuncPasses(vec![
            Pass::CfgCleanup,
            Pass::Sccp,
            Pass::CfgCleanup,
        ]));
        pipeline.run(&mut module);

        let caller = module
            .funcs()
            .into_iter()
            .find(|func_ref| module.ctx.func_sig(*func_ref, |sig| sig.name() == "caller"))
            .expect("caller should exist");
        module.func_store.view(caller, |func| {
            let dumped = FuncWriter::new(caller, func).dump_string();
            assert!(
                dumped.contains("unreachable;"),
                "caller should be trimmed after a now-noreturn call:\n{dumped}"
            );
            assert!(
                !dumped.contains("return;"),
                "return after noreturn call should be removed:\n{dumped}"
            );
        });
    }

    #[test]
    fn cfg_cleanup_trims_noreturn_call_with_split_continuation() {
        let source = r#"
target = "evm-ethereum-osaka"

func private %run() -> i256 {
block0:
    evm_return 0.i256 0.i256;
}

func private %test_run() {
block0:
    v0.i256 = call %run;
    v3.i1 = eq v0 2.i256;
    jump block2;

block2:
    v4.i1 = is_zero v3;
    br v4 block3 block4;

block3:
    evm_revert 0.i256 0.i256;

block4:
    jump block1;

block1:
    return;
}
"#;

        let mut module = parse_module(source).expect("parse should succeed").module;
        run_test_func_passes(&mut module, &[Pass::CfgCleanup]);

        let test_run = module
            .funcs()
            .into_iter()
            .find(|func_ref| {
                module
                    .ctx
                    .func_sig(*func_ref, |sig| sig.name() == "test_run")
            })
            .expect("test_run should exist");
        module.func_store.view(test_run, |func| {
            let dumped = FuncWriter::new(test_run, func).dump_string();
            // Nothing of the continuation is left, and no value is made for it.
            assert_eq!(
                dumped,
                "func private %test_run() {\n    block0:\n        v0.i256 = call %run;\n        unreachable;\n}\n",
            );
        });
    }

    #[test]
    fn default_pipeline_prunes_unreachable_private_functions() {
        let source = r#"
target = "evm-ethereum-london"

func private %entry() {
    block0:
        return;
}

func private %dead() {
    block0:
        return;
}

object @O {
    section runtime {
        entry %entry;
    }
}
"#;

        let mut module = parse_module(source).expect("parse should succeed").module;
        Pipeline::default_pipeline().run(&mut module);

        let mut names = module
            .funcs()
            .into_iter()
            .map(|func_ref| module.ctx.func_sig(func_ref, |sig| sig.name().to_string()))
            .collect::<Vec<_>>();
        names.sort();
        assert_eq!(names, vec!["entry".to_string()]);
    }

    #[test]
    fn sccp_folds_logical_shr_mask_with_known_bits() {
        let source = r#"
target = "evm-ethereum-london"

func private %entry(v0.i256) -> i256 {
    block0:
        v1.i256 = shr 224.i256 v0;
        v2.i256 = and v1 4294967295.i256;
        return v2;
}
"#;

        let mut module = parse_module(source).expect("parse should succeed").module;
        let func_ref = module.funcs()[0];
        run_test_func_passes(
            &mut module,
            &[Pass::CfgCleanup, Pass::Sccp, Pass::CfgCleanup],
        );

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            assert!(dumped.contains("v1.i256 = shr 224.i256 v0;"), "{dumped}");
            assert!(!dumped.contains(" and "), "{dumped}");
            assert!(dumped.contains("return v1;"), "{dumped}");
        });
    }

    #[test]
    fn sccp_keeps_sar_mask_when_sign_is_unknown() {
        let source = r#"
target = "evm-ethereum-london"

func private %entry(v0.i256) -> i256 {
    block0:
        v1.i256 = sar 224.i256 v0;
        v2.i256 = and v1 4294967295.i256;
        return v2;
}
"#;

        let mut module = parse_module(source).expect("parse should succeed").module;
        let func_ref = module.funcs()[0];
        run_test_func_passes(
            &mut module,
            &[Pass::CfgCleanup, Pass::Sccp, Pass::CfgCleanup],
        );

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            assert!(
                dumped.contains("v2.i256 = and v1 4294967295.i256;"),
                "{dumped}"
            );
        });
    }

    #[test]
    fn sccp_folds_compare_contradiction_on_nonconst_operands() {
        let source = r#"
target = "evm-ethereum-london"

func private %entry(v0.i8) -> i256 {
    block0:
        v1.i8 = and v0 1.i8;
        v2.i8 = or v1 2.i8;
        v3.i1 = eq v1 v2;
        br v3 block1 block2;

    block1:
        return 1.i256;

    block2:
        return 2.i256;
}
"#;

        let mut module = parse_module(source).expect("parse should succeed").module;
        let func_ref = module.funcs()[0];
        run_test_func_passes(
            &mut module,
            &[Pass::CfgCleanup, Pass::Sccp, Pass::CfgCleanup],
        );

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            assert!(!dumped.contains("return 1.i256;"), "{dumped}");
            assert!(dumped.contains("return 2.i256;"), "{dumped}");
        });
    }

    #[test]
    fn gvn_cses_pure_opaque_gep_with_identical_operands() {
        let source = r#"
target = "evm-ethereum-london"

func private %entry(v0.*i256) -> *i256 {
    block0:
        v1.*i256 = gep v0 0.i256 1.i256;
        v2.*i256 = gep v0 0.i256 1.i256;
        return v2;
}
"#;

        let mut module = parse_module(source).expect("parse should succeed").module;
        let func_ref = module.funcs()[0];
        run_test_func_passes(
            &mut module,
            &[Pass::CfgCleanup, Pass::Gvn, Pass::CfgCleanup],
        );

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            let gep_count = dumped.matches(" = gep ").count();
            assert_eq!(
                gep_count, 1,
                "expected duplicate pure opaque geps to CSE:\n{dumped}"
            );
        });
    }

    #[test]
    fn gvn_canonicalizes_non_binary_operands_before_cse() {
        let source = r#"
target = "evm-ethereum-london"

func private %entry(v0.*i256, v1.i256) -> *i256 {
    block0:
        v2.i256 = add v1 0.i256;
        v3.*i256 = gep v0 0.i256 v2;
        v4.*i256 = gep v0 0.i256 v1;
        return v4;
}
"#;

        let mut module = parse_module(source).expect("parse should succeed").module;
        let func_ref = module.funcs()[0];
        run_test_func_passes(
            &mut module,
            &[Pass::CfgCleanup, Pass::Gvn, Pass::CfgCleanup],
        );

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            let gep_count = dumped.matches(" = gep ").count();
            assert_eq!(
                gep_count, 1,
                "expected congruent n-ary operands to canonicalize before CSE:\n{dumped}"
            );
        });
    }

    #[test]
    fn gvn_keeps_distinct_obj_allocs_unique() {
        let source = r#"
target = "evm-ethereum-london"

type @box = { i256 };

func private %entry() -> i256 {
    block0:
        v0.objref<@box> = obj.alloc @box;
        v1.objref<i256> = obj.proj v0 0.i8;
        obj.store v1 1.i256;
        v2.objref<@box> = obj.alloc @box;
        v3.objref<i256> = obj.proj v2 0.i8;
        obj.store v3 2.i256;
        v4.i256 = obj.load v1;
        v5.i256 = obj.load v3;
        v6.i256 = add v4 v5;
        return v6;
}
"#;

        let mut module = parse_module(source).expect("parse should succeed").module;
        let func_ref = module.funcs()[0];
        run_test_func_passes(
            &mut module,
            &[Pass::CfgCleanup, Pass::Gvn, Pass::CfgCleanup],
        );

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            let alloc_count = dumped.matches(" = obj.alloc ").count();
            assert_eq!(
                alloc_count, 2,
                "distinct object allocations must not CSE:\n{dumped}"
            );
        });
    }

    #[test]
    fn gvn_does_not_reuse_obj_load_across_obj_store() {
        let source = r#"
target = "evm-ethereum-london"

func private %entry() -> i256 {
    block0:
        v0.objref<i256> = obj.alloc i256;
        obj.store v0 1.i256;
        v1.i256 = obj.load v0;
        obj.store v0 2.i256;
        v2.i256 = obj.load v0;
        v3.i256 = add v1 v2;
        return v3;
}
"#;

        let mut module = parse_module(source).expect("parse should succeed").module;
        let func_ref = module.funcs()[0];
        run_test_func_passes(
            &mut module,
            &[Pass::CfgCleanup, Pass::Gvn, Pass::CfgCleanup],
        );

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            assert!(
                !dumped.contains(" = obj.load "),
                "GVN should fold each load to its reaching stored value:\n{dumped}"
            );
            assert!(
                dumped.contains("return 3.i256;"),
                "intervening store must still keep the two load results distinct:\n{dumped}"
            );
        });
    }

    #[test]
    fn gvn_cses_uninitialized_obj_loads_from_fresh_alloc() {
        // Both reads see the same unwritten contents, so they agree whatever
        // those contents are.
        let source = r#"
target = "evm-ethereum-london"

func private %entry() -> i256 {
    block0:
        v0.objref<i256> = obj.alloc i256;
        v1.i256 = obj.load v0;
        v2.i256 = obj.load v0;
        v3.i256 = add v1 v2;
        return v3;
}
"#;

        let mut module = parse_module(source).expect("parse should succeed").module;
        let func_ref = module.funcs()[0];
        run_test_func_passes(
            &mut module,
            &[Pass::CfgCleanup, Pass::Gvn, Pass::CfgCleanup],
        );

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            assert_eq!(dumped.matches(" = obj.load ").count(), 1, "{dumped}");
        });
    }

    #[test]
    fn gvn_cses_obj_loads_across_read_only_helper_call() {
        let mut parsed = parse_module(
            r#"
target = "evm-ethereum-london"

func private %peek(v0.objref<i256>) {
    block0:
        v1.i256 = obj.load v0;
        return;
}

func private %entry(v0.i256) -> i256 {
    block0:
        v1.objref<i256> = obj.alloc i256;
        obj.store v1 v0;
        call %peek v1;
        v2.i256 = obj.load v1;
        v3.i256 = obj.load v1;
        v4.i256 = add v2 v3;
        return v4;
}
"#,
        )
        .expect("parse should succeed");
        let entry = parsed
            .module
            .funcs()
            .into_iter()
            .find(|&func_ref| {
                parsed
                    .module
                    .ctx
                    .func_sig(func_ref, |sig| sig.name() == "entry")
            })
            .expect("entry should exist");

        let mut pipeline = Pipeline::new();
        pipeline.add_step(Step::FuncPasses(vec![
            Pass::CfgCleanup,
            Pass::Gvn,
            Pass::CfgCleanup,
        ]));
        pipeline.run(&mut parsed.module);

        let dumped = parsed
            .module
            .func_store
            .view(entry, |func| FuncWriter::new(entry, func).dump_string());
        assert!(
            dumped.contains("call %peek v1;"),
            "helper call should remain visible:\n{dumped}"
        );
        assert!(
            !dumped.contains("obj.load v1"),
            "summary-aware GVN should eliminate repeated loads after the read-only helper:\n{dumped}"
        );
    }

    #[test]
    fn gvn_cses_repeated_join_obj_loads_through_object_memory_phi() {
        let source = r#"
target = "evm-ethereum-london"

func private %entry(v0.i1, v1.i256, v2.i256) -> i256 {
    block0:
        v3.objref<i256> = obj.alloc i256;
        br v0 block1 block2;

    block1:
        obj.store v3 v1;
        jump block3;

    block2:
        obj.store v3 v2;
        jump block3;

    block3:
        v4.i256 = obj.load v3;
        v5.i256 = obj.load v3;
        v6.i256 = add v4 v5;
        return v6;
}
"#;

        let mut module = parse_module(source).expect("parse should succeed").module;
        let func_ref = module.funcs()[0];
        run_test_func_passes(
            &mut module,
            &[Pass::CfgCleanup, Pass::Gvn, Pass::CfgCleanup],
        );

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            let load_count = dumped.matches(" = obj.load ").count();
            assert_eq!(
                load_count, 1,
                "GVN should CSE repeated join loads keyed by the same object-memory phi:\n{dumped}"
            );
        });
    }

    #[test]
    fn gvn_treats_globals_as_always_available() {
        let source = r#"
target = "evm-ethereum-london"

global public const i256 $G = 0;

func private %entry(v0.i1) -> *i256 {
    block0:
        br v0 block1 block2;

    block1:
        jump block3;

    block2:
        jump block3;

    block3:
        v1.*i256 = phi ($G block1) ($G block2);
        return v1;
}
"#;

        let mut module = parse_module(source).expect("parse should succeed").module;
        let func_ref = module.funcs()[0];
        run_test_func_passes(
            &mut module,
            &[Pass::CfgCleanup, Pass::Gvn, Pass::CfgCleanup],
        );

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            assert!(
                dumped.contains("return $G;"),
                "expected global to be available for phi simplification:\n{dumped}"
            );
            assert!(
                !dumped.contains(" = phi "),
                "phi over identical globals should be eliminated:\n{dumped}"
            );
        });
    }

    #[test]
    fn licm_hoists_initialized_obj_load_out_of_loop() {
        let source = r#"
target = "evm-ethereum-london"

func private %entry(v0.i256, v1.i1) -> i256 {
    block0:
        v2.objref<i256> = obj.alloc i256;
        obj.store v2 v0;
        jump block1;

    block1:
        br v1 block2 block3;

    block2:
        v3.i256 = obj.load v2;
        v4.i256 = add v3 1.i256;
        jump block1;

    block3:
        return 0.i256;
}
"#;

        let mut module = parse_module(source).expect("parse should succeed").module;
        let func_ref = module.funcs()[0];
        module.func_store.view(func_ref, |func| {
            let mut object_memory = ObjectMemoryAnalysis::default();
            object_memory.compute(func, None, None);
            let mut cfg = ControlFlowGraph::new();
            cfg.compute(func);
            let mut domtree = DomTree::new();
            domtree.compute(&cfg);
            let mut lpt = LoopTree::new();
            lpt.compute(&cfg, &domtree);
            let load = func
                .layout
                .iter_all_insts()
                .find(|&inst| {
                    sonatina_ir::inst::downcast::<&sonatina_ir::inst::data::ObjLoad>(
                        func.inst_set(),
                        func.dfg.inst(inst),
                    )
                    .is_some()
                })
                .expect("loop load should exist before LICM");
            let lp = lpt.loops().next().expect("loop should exist");
            assert!(
                object_memory.read_is_loop_invariant(func, &cfg, &domtree, &lpt, lp, load),
                "object-memory analysis should mark the loop load as invariant before LICM"
            );
        });
        run_test_func_passes(
            &mut module,
            &[Pass::CfgCleanup, Pass::Licm, Pass::CfgCleanup],
        );

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            let block0 = dumped
                .split("block0:")
                .nth(1)
                .and_then(|tail| tail.split("block1:").next())
                .expect("block0 section should exist");
            let block2 = dumped
                .split("block2:")
                .nth(1)
                .and_then(|tail| tail.split("block3:").next())
                .expect("block2 section should exist");
            assert!(
                block0.contains("obj.load"),
                "loop-invariant object load should hoist to the preheader:\n{dumped}"
            );
            assert!(
                !block2.contains("obj.load"),
                "loop body should no longer contain the hoisted object load:\n{dumped}"
            );
        });
    }

    #[test]
    fn licm_hoists_initialized_obj_load_out_of_loop_across_read_only_helper_call() {
        let mut parsed = parse_module(
            r#"
target = "evm-ethereum-london"

func private %peek(v0.objref<i256>) {
    block0:
        v1.i256 = obj.load v0;
        return;
}

func private %entry(v0.i256, v1.i1) -> i256 {
    block0:
        v2.objref<i256> = obj.alloc i256;
        obj.store v2 v0;
        jump block1;

    block1:
        br v1 block2 block3;

    block2:
        call %peek v2;
        v3.i256 = obj.load v2;
        v4.i256 = add v3 1.i256;
        jump block1;

    block3:
        return 0.i256;
}
"#,
        )
        .expect("parse should succeed");
        let entry = parsed
            .module
            .funcs()
            .into_iter()
            .find(|&func_ref| {
                parsed
                    .module
                    .ctx
                    .func_sig(func_ref, |sig| sig.name() == "entry")
            })
            .expect("entry should exist");

        let mut pipeline = Pipeline::new();
        pipeline.add_step(Step::FuncPasses(vec![
            Pass::CfgCleanup,
            Pass::Licm,
            Pass::CfgCleanup,
        ]));
        pipeline.run(&mut parsed.module);

        let dumped = parsed
            .module
            .func_store
            .view(entry, |func| FuncWriter::new(entry, func).dump_string());
        let block0 = dumped
            .split("block0:")
            .nth(1)
            .and_then(|tail| tail.split("block1:").next())
            .expect("block0 section should exist");
        let block2 = dumped
            .split("block2:")
            .nth(1)
            .and_then(|tail| tail.split("block3:").next())
            .expect("block2 section should exist");
        assert!(
            block0.contains("obj.load"),
            "LICM should hoist the loop-invariant load into the preheader even across a read-only helper call:\n{dumped}"
        );
        assert!(
            !block2.contains("obj.load"),
            "loop body should no longer contain the hoisted load:\n{dumped}"
        );
    }

    #[test]
    fn licm_does_not_hoist_obj_load_across_loop_store() {
        let source = r#"
target = "evm-ethereum-london"

func private %entry(v0.i256, v1.i1) -> i256 {
    block0:
        v2.objref<i256> = obj.alloc i256;
        obj.store v2 0.i256;
        jump block1;

    block1:
        br v1 block2 block3;

    block2:
        obj.store v2 v0;
        v3.i256 = obj.load v2;
        v4.i256 = add v3 1.i256;
        jump block1;

    block3:
        return 0.i256;
}
"#;

        let mut module = parse_module(source).expect("parse should succeed").module;
        let func_ref = module.funcs()[0];
        run_test_func_passes(
            &mut module,
            &[Pass::CfgCleanup, Pass::Licm, Pass::CfgCleanup],
        );

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            let block0 = dumped
                .split("block0:")
                .nth(1)
                .and_then(|tail| tail.split("block1:").next())
                .expect("block0 section should exist");
            let block2 = dumped
                .split("block2:")
                .nth(1)
                .and_then(|tail| tail.split("block3:").next())
                .expect("block2 section should exist");
            assert!(
                !block0.contains("obj.load"),
                "loop-clobbered object load must not hoist:\n{dumped}"
            );
            assert!(
                block2.contains("obj.load"),
                "loop body should retain the load when the slice is clobbered each iteration:\n{dumped}"
            );
        });
    }

    #[test]
    fn gvn_keeps_duplicate_branch_dest_reachable() {
        let source = r#"
target = "evm-ethereum-london"

func private %entry() -> i256 {
    block0:
        v0.i1 = eq 0.i256 0.i256;
        br v0 block1 block1;

    block1:
        return 1.i256;
}
"#;

        let mut module = parse_module(source).expect("parse should succeed").module;
        let func_ref = module.funcs()[0];
        run_test_func_passes(
            &mut module,
            &[Pass::CfgCleanup, Pass::Sccp, Pass::Gvn, Pass::CfgCleanup],
        );

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            assert!(
                dumped.contains("return 1.i256;"),
                "expected return to survive duplicate-branch GVN:\n{dumped}"
            );
            assert!(
                !dumped.contains("unreachable;"),
                "duplicate branch destination collapsed to unreachable:\n{dumped}"
            );
        });
    }

    #[test]
    fn gvn_uses_br_table_default_when_known_scrutinee_has_no_match() {
        let source = r#"
target = "evm-ethereum-london"

func private %entry() -> i32 {
    block0:
        br_table 42.i8 block3 (0.i8 block1) (1.i8 block2);

    block1:
        return 11.i32;

    block2:
        return 22.i32;

    block3:
        return 33.i32;
}
"#;

        let mut module = parse_module(source).expect("parse should succeed").module;
        let func_ref = module.funcs()[0];
        run_test_func_passes(
            &mut module,
            &[Pass::CfgCleanup, Pass::Gvn, Pass::CfgCleanup],
        );

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            assert!(
                dumped.contains("return 33.i32;"),
                "expected default arm to stay reachable:\n{dumped}"
            );
            assert!(
                !dumped.contains("return 11.i32;"),
                "keyed arm with non-matching immediate scrutinee should be unreachable:\n{dumped}"
            );
            assert!(
                !dumped.contains("return 22.i32;"),
                "all non-default keyed arms should be unreachable when no key matches:\n{dumped}"
            );
        });
    }

    #[test]
    fn gvn_preserves_reachable_br_table_entry_with_duplicate_dest() {
        let source = r#"
target = "evm-ethereum-london"

func private %entry() -> i32 {
    block0:
        br_table 0.i8 block3 (0.i8 block1) (1.i8 block2) (2.i8 block1);

    block1:
        return 11.i32;

    block2:
        return 22.i32;

    block3:
        return 33.i32;
}
"#;

        let mut module = parse_module(source).expect("parse should succeed").module;
        let func_ref = module.funcs()[0];
        run_test_func_passes(
            &mut module,
            &[Pass::CfgCleanup, Pass::Gvn, Pass::CfgCleanup],
        );

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            assert!(
                dumped.contains("return 11.i32;"),
                "expected reachable br_table arm to survive duplicate-dest pruning:\n{dumped}"
            );
            assert!(
                !dumped.contains("return 33.i32;"),
                "default arm should be removed for constant scrutinee:\n{dumped}"
            );
        });
    }

    #[test]
    fn gvn_preserves_phi_arg_when_duplicate_pred_edge_remains_reachable() {
        let source = r#"
target = "evm-ethereum-london"

func private %entry() -> i32 {
    block0:
        br_table 0.i8 block2 (0.i8 block1) (1.i8 block1);

    block1:
        v0.i32 = phi (7.i32 block0);
        return v0;

    block2:
        return 9.i32;
}
"#;

        let mut module = parse_module(source).expect("parse should succeed").module;
        let func_ref = module.funcs()[0];
        run_test_func_passes(
            &mut module,
            &[Pass::CfgCleanup, Pass::Gvn, Pass::CfgCleanup],
        );

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            assert!(
                dumped.contains("return 7.i32;"),
                "phi argument from block0 should remain when one duplicate edge is reachable:\n{dumped}"
            );
            assert!(
                !dumped.contains("return 9.i32;"),
                "unreachable default arm should be removed for constant scrutinee:\n{dumped}"
            );
        });
    }

    #[test]
    fn gvn_phi_pruning_keeps_users_consistent_for_followup_sccp_dce() {
        let source = r#"
target = "evm-ethereum-london"

func private %entry(v0.i1, v1.i32) -> i32 {
    block0:
        br v0 block1 block2;

    block1:
        v2.i32 = add v1 3.i32;
        br 0.i1 block3 block4;

    block2:
        jump block3;

    block3:
        v3.i32 = phi (v2 block1) (7.i32 block2);
        return v3;

    block4:
        return 9.i32;
}
"#;

        let mut module = parse_module(source).expect("parse should succeed").module;
        let func_ref = module.funcs()[0];
        run_test_func_passes(
            &mut module,
            &[
                Pass::CfgCleanup,
                Pass::ScalarCanonicalize,
                Pass::Gvn,
                Pass::KnownBitsSimplify,
                Pass::Sccp,
                Pass::CfgCleanup,
            ],
        );

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            assert!(
                !dumped.contains(" = add "),
                "dead add should be removed after phi pruning:\n{dumped}"
            );
        });
    }

    #[test]
    fn gvn_folds_self_cmp_on_nonconst_value() {
        let source = r#"
target = "evm-ethereum-london"

func private %entry(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        v2.i1 = eq v1 v1;
        br v2 block1 block2;

    block1:
        return 1.i256;

    block2:
        return 2.i256;
}
"#;

        let mut module = parse_module(source).expect("parse should succeed").module;
        let func_ref = module.funcs()[0];
        run_test_func_passes(
            &mut module,
            &[Pass::CfgCleanup, Pass::Gvn, Pass::CfgCleanup],
        );

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            assert!(dumped.contains("return 1.i256;"), "{dumped}");
            assert!(!dumped.contains("return 2.i256;"), "{dumped}");
        });
    }

    #[test]
    fn gvn_folds_logical_shr_mask_with_known_bits() {
        let source = r#"
target = "evm-ethereum-london"

func private %entry(v0.i256) -> i256 {
    block0:
        v1.i256 = shr 224.i256 v0;
        v2.i256 = and v1 4294967295.i256;
        return v2;
}
"#;

        let mut module = parse_module(source).expect("parse should succeed").module;
        let func_ref = module.funcs()[0];
        run_test_func_passes(
            &mut module,
            &[Pass::CfgCleanup, Pass::Gvn, Pass::CfgCleanup],
        );

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            assert!(dumped.contains("v1.i256 = shr 224.i256 v0;"), "{dumped}");
            assert!(!dumped.contains(" and "), "{dumped}");
            assert!(dumped.contains("return v1;"), "{dumped}");
        });
    }

    #[test]
    fn gvn_folds_compare_contradiction_on_nonconst_operands() {
        let source = r#"
target = "evm-ethereum-london"

func private %entry(v0.i8) -> i256 {
    block0:
        v1.i8 = and v0 1.i8;
        v2.i8 = or v1 2.i8;
        v3.i1 = eq v1 v2;
        br v3 block1 block2;

    block1:
        return 1.i256;

    block2:
        return 2.i256;
}
"#;

        let mut module = parse_module(source).expect("parse should succeed").module;
        let func_ref = module.funcs()[0];
        run_test_func_passes(
            &mut module,
            &[Pass::CfgCleanup, Pass::Gvn, Pass::CfgCleanup],
        );

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            assert!(!dumped.contains("return 1.i256;"), "{dumped}");
            assert!(dumped.contains("return 2.i256;"), "{dumped}");
        });
    }

    #[test]
    fn gvn_cancels_add_sub_when_operand_is_defined() {
        let source = r#"
target = "evm-ethereum-london"

func private %entry(v0.i256, v1.i256) -> i256 {
    block0:
        v2.i256 = sub v0 v1;
        v3.i256 = add v1 v2;
        return v3;
}
"#;

        let mut module = parse_module(source).expect("parse should succeed").module;
        let func_ref = module.funcs()[0];
        run_test_func_passes(
            &mut module,
            &[Pass::CfgCleanup, Pass::Gvn, Pass::CfgCleanup],
        );

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            assert!(
                dumped.contains("return v0;"),
                "expected add/sub cancellation to fold to v0:\n{dumped}"
            );
            assert!(
                !dumped.contains(" = add "),
                "expected add instruction to be removed:\n{dumped}"
            );
        });
    }

    #[test]
    fn gvn_folds_constant_shifts() {
        let source = r#"
target = "evm-ethereum-london"

func private %entry() -> i32 {
    block0:
        v1.i32 = shl 2.i32 3.i32;
        v2.i32 = shr 1.i32 v1;
        return v2;
}
"#;

        let mut module = parse_module(source).expect("parse should succeed").module;
        let func_ref = module.funcs()[0];
        run_test_func_passes(
            &mut module,
            &[Pass::CfgCleanup, Pass::Gvn, Pass::CfgCleanup],
        );

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            assert!(
                dumped.contains("return 6.i32;"),
                "expected constant-shift chain to fold:\n{dumped}"
            );
            assert!(
                !dumped.contains(" = shl "),
                "expected shl instruction to be removed:\n{dumped}"
            );
            assert!(
                !dumped.contains(" = shr "),
                "expected shr instruction to be removed:\n{dumped}"
            );
        });
    }

    #[test]
    fn gvn_infers_equality_through_bool_zero_compare() {
        let source = r#"
target = "evm-ethereum-london"

func private %entry(v0.i32, v1.i32) -> i32 {
    block0:
        v2.i1 = ne v0 v1;
        v3.i1 = eq v2 0.i1;
        br v3 block1 block2;

    block1:
        v4.i32 = sub v0 v1;
        return v4;

    block2:
        return 7.i32;
}
"#;

        let mut module = parse_module(source).expect("parse should succeed").module;
        let func_ref = module.funcs()[0];
        run_test_func_passes(
            &mut module,
            &[Pass::CfgCleanup, Pass::Gvn, Pass::CfgCleanup],
        );

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            assert!(
                dumped.contains("return 0.i32;"),
                "expected inferred equality from eq(ne x y, 0) to fold sub in true branch:\n{dumped}"
            );
        });
    }

    #[test]
    fn size_and_speed_use_distinct_inliner_profiles() {
        let size = Pipeline::size();
        assert!(size.inliner_config.enable_full_inliner);
        assert_eq!(size.inliner_config.splice_max_insts, 6);
        assert!(size.inliner_config.call_overhead_bonus > 0);

        let speed = Pipeline::speed();
        assert!(speed.inliner_config.enable_full_inliner);
        assert_eq!(
            speed.inliner_config.splice_max_insts,
            size.inliner_config.splice_max_insts
        );
        assert!(speed.inliner_config.max_inlinee_blocks > 0);
        assert!(speed.inliner_config.max_inlinee_insts > 0);
        assert!(
            size.inliner_config.max_growth_per_caller >= speed.inliner_config.max_growth_per_caller
        );
        assert!(size.inliner_config.max_total_growth > 0);
        assert_eq!(speed.inliner_config.max_total_growth, 0);
        assert!(
            speed.inliner_config.small_function_bonus > size.inliner_config.small_function_bonus
        );
        assert!(
            speed.inliner_config.callsite_known_arg_use_bonus
                > size.inliner_config.callsite_known_arg_use_bonus
        );
        assert_ne!(
            speed.inliner_config.inline_threshold,
            size.inliner_config.inline_threshold
        );
        assert_ne!(
            speed.inliner_config.inline_threshold_cold,
            size.inliner_config.inline_threshold_cold
        );
    }

    #[test]
    fn native_o2_runs_the_speed_schedule_unrolling_loops_and_o1_its_first_two_inline_rounds() {
        let steps = |pipeline: &Pipeline| -> Vec<String> {
            pipeline
                .steps
                .iter()
                .map(|step| format!("{step:?}"))
                .collect()
        };
        // Both end by coalescing object copies, narrowing aggregate loads,
        // eliminating checked arithmetic, simplifying with known bits, folding
        // boolean phis, threading returns, forming switches, fusing comparisons
        // with subtractions, converting branches to selects and hoisting insert
        // chains.
        let switches = format!(
            "{:?}",
            Step::FuncPasses(vec![
                Pass::CoalesceObjectCopies,
                Pass::NarrowObjectLoads,
                Pass::CheckedArithElim,
                Pass::Sccp,
                Pass::KnownBitsSimplify,
                Pass::BoolPhiFold,
                Pass::ReturnThread,
                Pass::CfgCleanup,
                Pass::SwitchFormation,
                Pass::CompareSubFusion,
                Pass::IfConvert,
                Pass::CfgCleanup,
                Pass::HoistInsertChains,
            ])
        );
        let mut o1 = steps(&Pipeline::native(OptLevel::O1));
        let mut o2 = steps(&Pipeline::native(OptLevel::O2));
        let mut os = steps(&Pipeline::native(OptLevel::Os));
        assert_eq!(o1.pop(), Some(switches.clone()));
        assert_eq!(o2.pop(), Some(switches.clone()));
        assert_eq!(os.pop(), Some(switches));
        // Native code unrolls loops after rotating them.
        assert!(
            o2.iter()
                .any(|step| step.contains("LoopRotate, LoopUnroll, Sccp"))
        );
        let rotated: Vec<_> = o2
            .iter()
            .map(|step| step.replace("LoopUnroll, ", "LoopUnrollEvm, "))
            .collect();
        assert_eq!(rotated, steps(&Pipeline::speed()));
        assert!(o2.starts_with(&o1));
        let inline_rounds =
            |steps: &[String]| steps.iter().filter(|step| *step == "Inline").count();
        assert_eq!((inline_rounds(&o1), inline_rounds(&o2)), (2, 4));
        assert_eq!(o1.last().map(String::as_str), Some("DeadFuncElim"));
        assert!(Pipeline::native(OptLevel::O0).steps.is_empty());
        let evm_size: Vec<_> = os
            .iter()
            .map(|step| step.replace("LoopUnrollSmall, ", "LoopUnrollEvm, "))
            .collect();
        assert_eq!(evm_size, steps(&Pipeline::size()));
    }

    #[test]
    fn native_inliner_ignores_call_site_counts_and_widens_budgets() {
        let speed = Pipeline::speed().inliner_config;
        for level in [OptLevel::O1, OptLevel::O2] {
            let native = Pipeline::native(level).inliner_config;
            assert_eq!(native.multi_use_excess_inst_penalty, 0);
            assert_eq!(native.duplicated_block_penalty, 0);
            assert!(native.max_inlinee_insts > speed.max_inlinee_insts);
            assert!(native.inline_threshold > speed.inline_threshold);
            assert!(native.max_growth_per_caller > speed.max_growth_per_caller);
            assert_eq!(native.max_total_growth, 0);
        }
        // Os inlines as the size pipeline does, within a module cap.
        let os = Pipeline::native(OptLevel::Os).inliner_config;
        assert_eq!(
            os.max_total_growth,
            Pipeline::size().inliner_config.max_total_growth
        );
        assert!(os.max_total_growth > 0);
    }

    #[test]
    fn size_and_speed_differ_only_in_loop_passes() {
        let size = Pipeline::size();
        let speed = Pipeline::speed();
        assert_eq!(size.steps.len(), speed.steps.len());
        let mut rotates = false;
        for (size_step, speed_step) in size.steps.iter().zip(speed.steps.iter()) {
            match (size_step, speed_step) {
                (Step::Inline, Step::Inline)
                | (Step::DeadArgElim, Step::DeadArgElim)
                | (Step::PromoteObjectArgs, Step::PromoteObjectArgs)
                | (Step::DeadFuncElim, Step::DeadFuncElim) => {}
                (Step::FuncPasses(size_passes), Step::FuncPasses(speed_passes)) => {
                    rotates |= speed_passes.contains(&Pass::LoopRotate);
                    let unrolling: Vec<_> = speed_passes
                        .iter()
                        .copied()
                        .filter(|pass| *pass != Pass::LoopRotate)
                        .collect();
                    assert_eq!(size_passes, &unrolling);
                }
                _ => panic!("size and speed should share their step schedule"),
            }
        }
        assert!(rotates);
    }

    #[test]
    fn optimized_pipelines_preserve_noinline_hint_across_second_inline_round() {
        let source = r#"
target = "evm-ethereum-london"

func private %id(v0.i32) -> i32 {
    block0:
        return v0;
}

func public %caller(v0.i32) -> i32 {
    block0:
        v1.i32 = call %id v0;
        return v1;
}
"#;

        for (name, pipeline) in [("size", Pipeline::size()), ("speed", Pipeline::speed())] {
            let mut module = parse_module(source).expect("parse should succeed").module;
            let id = module
                .funcs()
                .into_iter()
                .find(|&func_ref| module.ctx.func_sig(func_ref, |sig| sig.name() == "id"))
                .expect("id function should exist");
            let caller = module
                .funcs()
                .into_iter()
                .find(|&func_ref| module.ctx.func_sig(func_ref, |sig| sig.name() == "caller"))
                .expect("caller function should exist");

            module.ctx.set_func_hints(id, FuncHints::NOINLINE);

            pipeline.run(&mut module);

            module.func_store.view(caller, |func| {
                let dumped = FuncWriter::new(caller, func).dump_string();
                assert!(
                    dumped.contains("call %id"),
                    "NOINLINE hint should survive the {name} pipeline:\n{dumped}"
                );
            });
        }
    }

    #[test]
    fn optimized_pipelines_keep_cold_callees_out_of_line() {
        let body = r#"
func cold private %id(v0.i32) -> i32 {
    block0:
        return v0;
}

func public %caller(v0.i32) -> i32 {
    block0:
        v1.i32 = call %id v0;
        return v1;
}
"#;

        for (name, target, pipeline) in [
            ("size", "evm-ethereum-london", Pipeline::size()),
            ("speed", "evm-ethereum-london", Pipeline::speed()),
            (
                "native",
                "x86_64-unknown-native",
                Pipeline::native(OptLevel::O2),
            ),
        ] {
            let source = format!("target = \"{target}\"\n{body}");
            let mut module = parse_module(&source).expect("parse should succeed").module;
            let caller = module
                .funcs()
                .into_iter()
                .find(|&func_ref| module.ctx.func_sig(func_ref, |sig| sig.name() == "caller"))
                .expect("caller function should exist");

            pipeline.run(&mut module);

            module.func_store.view(caller, |func| {
                let dumped = FuncWriter::new(caller, func).dump_string();
                assert!(
                    dumped.contains("call %id"),
                    "the {name} pipeline should keep a cold callee out of line:\n{dumped}"
                );
            });
        }
    }

    #[test]
    fn optimized_pipelines_treat_inline_hint_as_strong_preference() {
        let source = r#"
target = "evm-ethereum-london"

func private %costly(v0.i1, v1.i32) -> i32 {
    block0:
        br v0 block1 block2;

    block1:
        return v1;

    block2:
        v2.i32 = add v1 1.i32;
        v3.i32 = add v2 1.i32;
        v4.i32 = add v3 1.i32;
        v5.i32 = add v4 1.i32;
        v6.i32 = add v5 1.i32;
        v7.i32 = add v6 1.i32;
        v8.i32 = add v7 1.i32;
        v9.i32 = add v8 1.i32;
        v10.i32 = add v9 1.i32;
        v11.i32 = add v10 1.i32;
        v12.i32 = add v11 1.i32;
        v13.i32 = add v12 1.i32;
        v14.i32 = add v13 1.i32;
        v15.i32 = add v14 1.i32;
        v16.i32 = add v15 1.i32;
        v17.i32 = add v16 1.i32;
        v18.i32 = add v17 1.i32;
        v19.i32 = add v18 1.i32;
        return v19;
}

func public %caller(v0.i1, v1.i32) -> i32 {
    block0:
        v2.i32 = call %costly v0 v1;
        v3.i32 = call %costly v0 v2;
        return v3;
}
"#;

        for (name, pipeline) in [("size", Pipeline::size()), ("speed", Pipeline::speed())] {
            let mut baseline = parse_module(source).expect("parse should succeed").module;
            let caller = baseline
                .funcs()
                .into_iter()
                .find(|&func_ref| {
                    baseline
                        .ctx
                        .func_sig(func_ref, |sig| sig.name() == "caller")
                })
                .expect("caller function should exist");

            pipeline.run(&mut baseline);

            baseline.func_store.view(caller, |func| {
                let dumped = FuncWriter::new(caller, func).dump_string();
                assert!(
                    dumped.contains("call %costly"),
                    "baseline {name} pipeline should leave the costly helper uninlined:\n{dumped}"
                );
            });

            let mut hinted = parse_module(source).expect("parse should succeed").module;
            let costly = hinted
                .funcs()
                .into_iter()
                .find(|&func_ref| hinted.ctx.func_sig(func_ref, |sig| sig.name() == "costly"))
                .expect("costly function should exist");
            let caller = hinted
                .funcs()
                .into_iter()
                .find(|&func_ref| hinted.ctx.func_sig(func_ref, |sig| sig.name() == "caller"))
                .expect("caller function should exist");

            hinted.ctx.set_inline_hint(costly, InlineHint::Inline);
            pipeline.run(&mut hinted);

            hinted.func_store.view(caller, |func| {
                let dumped = FuncWriter::new(caller, func).dump_string();
                assert!(
                    !dumped.contains("call %costly"),
                    "inline hint should force the {name} pipeline past heuristic cost:\n{dumped}"
                );
            });
        }
    }

    #[test]
    fn inline_analyzes_func_behavior_before_first_round() {
        let source = r#"
target = "evm-ethereum-london"

func private %pure(v0.i1, v1.i32) -> i32 {
    block0:
        br v0 block1 block2;

    block1:
        return v1;

    block2:
        v2.i32 = add v1 2.i32;
        return v2;
}

func private %helper(v0.i1, v1.i32) -> i32 {
    block0:
        v2.i32 = call %pure v0 v1;
        v3.i32 = add v2 1.i32;
        return v3;
}

func public %caller(v0.i1, v1.i32) -> i32 {
    block0:
        v2.i32 = call %helper v0 v1;
        return v2;
}
"#;

        let mut module = parse_module(source).expect("parse should succeed").module;
        let caller = module
            .funcs()
            .into_iter()
            .find(|&func_ref| module.ctx.func_sig(func_ref, |sig| sig.name() == "caller"))
            .expect("caller function should exist");
        let mut pipeline = Pipeline::new();
        pipeline.inliner_config = InlinerConfig {
            splice_require_pure: true,
            ..InlinerConfig::default()
        };
        pipeline.add_step(Step::Inline);

        pipeline.run(&mut module);

        module.func_store.view(caller, |func| {
            let dumped = FuncWriter::new(caller, func).dump_string();
            assert!(
                !dumped.contains("call %helper"),
                "first inline round should splice helper once callee purity is analyzed:\n{dumped}"
            );
            assert!(
                dumped.contains("call %pure"),
                "multi-block pure callee should remain as a call after helper splicing:\n{dumped}"
            );
        });
    }

    #[test]
    fn inline_recomputes_func_behavior_before_second_round() {
        let source = r#"
target = "evm-ethereum-london"

func private %pure_after_cleanup(v0.i1, v1.*i32, v2.i32) -> i32 {
    block0:
        br v0 block1 block2;

    block1:
        br 0.i1 block3 block4;

    block2:
        return v2;

    block3:
        mstore v1 1.i32 i32;
        return 99.i32;

    block4:
        v3.i32 = add v2 2.i32;
        return v3;
}

func private %helper(v0.i1, v1.*i32, v2.i32) -> i32 {
    block0:
        v3.i32 = call %pure_after_cleanup v0 v1 v2;
        v4.i32 = add v3 1.i32;
        return v4;
}

func public %caller(v0.i1, v1.*i32, v2.i32) -> i32 {
    block0:
        v3.i32 = call %helper v0 v1 v2;
        return v3;
}
"#;

        let mut module = parse_module(source).expect("parse should succeed").module;
        let caller = module
            .funcs()
            .into_iter()
            .find(|&func_ref| module.ctx.func_sig(func_ref, |sig| sig.name() == "caller"))
            .expect("caller function should exist");
        let mut pipeline = Pipeline::new();
        pipeline.inliner_config = InlinerConfig {
            splice_require_pure: true,
            ..InlinerConfig::default()
        };
        pipeline
            .add_step(Step::Inline)
            .add_step(Step::FuncPasses(vec![
                Pass::CfgCleanup,
                Pass::Sccp,
                Pass::CfgCleanup,
            ]))
            .add_step(Step::Inline);

        pipeline.run(&mut module);

        module.func_store.view(caller, |func| {
            let dumped = FuncWriter::new(caller, func).dump_string();
            assert!(
                !dumped.contains("call %helper"),
                "second inline round should see updated callee purity after optimization:\n{dumped}"
            );
            assert!(
                dumped.contains("call %pure_after_cleanup"),
                "helper splicing should leave the still-multi-block inner call in place:\n{dumped}"
            );
        });
    }

    #[test]
    fn licm_recomputes_func_behavior_before_licm_only_step() {
        let source = r#"
target = "evm-ethereum-london"

func private %pure_after_cleanup(v0.i1, v1.*i32, v2.i32) -> i32 {
    block0:
        br v0 block1 block2;

    block1:
        br 0.i1 block3 block4;

    block2:
        return v2;

    block3:
        mstore v1 1.i32 i32;
        return 99.i32;

    block4:
        v3.i32 = add v2 2.i32;
        return v3;
}

func private %entry(v0.i1, v1.*i32, v2.i32) -> i32 {
    block0:
        jump block1;

    block1:
        v3.i32 = call %pure_after_cleanup v0 v1 v2;
        v4.i32 = add v3 1.i32;
        br v0 block1 block2;

    block2:
        return 0.i32;
}
"#;

        let mut module = parse_module(source).expect("parse should succeed").module;
        let entry = module
            .funcs()
            .into_iter()
            .find(|&func_ref| module.ctx.func_sig(func_ref, |sig| sig.name() == "entry"))
            .expect("entry should exist");
        let mut pipeline = Pipeline::new();
        pipeline
            .add_step(Step::FuncPasses(vec![
                Pass::CfgCleanup,
                Pass::Sccp,
                Pass::CfgCleanup,
            ]))
            .add_step(Step::FuncPasses(vec![Pass::Licm]));

        pipeline.run(&mut module);

        let dumped = module
            .func_store
            .view(entry, |func| FuncWriter::new(entry, func).dump_string());
        let block0 = dumped
            .split("block0:")
            .nth(1)
            .and_then(|tail| tail.split("block1:").next())
            .expect("block0 section should exist");
        let block1 = dumped
            .split("block1:")
            .nth(1)
            .and_then(|tail| tail.split("block2:").next())
            .expect("block1 section should exist");
        assert!(
            block0.contains("call %pure_after_cleanup"),
            "LICM-only step should see refreshed callee effects and hoist the invariant call:\n{dumped}"
        );
        assert!(
            !block1.contains("call %pure_after_cleanup"),
            "loop body should no longer contain the hoisted call after LICM:\n{dumped}"
        );
    }

    #[test]
    fn dead_arg_elim_step_is_followed_by_cleanup_that_erases_dead_actual_computation() {
        let source = r#"
target = "evm-ethereum-osaka"

func private %sink(v0.i256) -> i256 {
    block0:
        return 7.i256;
}

func private %caller(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        v2.i256 = call %sink v1;
        return v2;
}

func public %entry(v0.i256) -> i256 {
    block0:
        v1.i256 = call %caller v0;
        return v1;
}
"#;

        let mut module = parse_module(source).expect("parse should succeed").module;
        let caller = module
            .funcs()
            .into_iter()
            .find(|&func_ref| module.ctx.func_sig(func_ref, |sig| sig.name() == "caller"))
            .expect("caller function should exist");
        let mut pipeline = Pipeline::new();
        pipeline
            .add_step(Step::DeadArgElim)
            .add_step(Step::FuncPasses(POST_DEAD_ARG_CLEANUP_PASSES.to_vec()));

        pipeline.run(&mut module);

        let sig = module
            .ctx
            .get_sig(caller)
            .expect("caller signature should exist");
        assert!(sig.args().is_empty(), "caller arg should be eliminated");
        module.func_store.view(caller, |func| {
            let dumped = FuncWriter::new(caller, func).dump_string();
            assert!(
                !dumped.contains("add "),
                "cleanup after dead-arg elim should remove dead actual computation:\n{dumped}"
            );
            assert!(
                dumped.contains("call %sink"),
                "caller should still call sink after cleanup:\n{dumped}"
            );
        });
    }

    #[test]
    fn explicit_func_subset_only_runs_passes_on_selected_functions() {
        let source = r#"
target = "evm-ethereum-osaka"

func private %selected() -> i256 {
block0:
    br 1.i1 block1 block2;

block1:
    return 7.i256;

block2:
    return 9.i256;
}

func private %other() -> i256 {
block0:
    br 1.i1 block1 block2;

block1:
    return 11.i256;

block2:
    return 13.i256;
}
"#;

        let module = parse_module(source).expect("parse should succeed").module;
        let funcs = module.funcs();
        let selected = funcs
            .iter()
            .copied()
            .find(|func_ref| {
                module
                    .ctx
                    .func_sig(*func_ref, |sig| sig.name() == "selected")
            })
            .expect("selected should exist");
        let other = funcs
            .iter()
            .copied()
            .find(|func_ref| module.ctx.func_sig(*func_ref, |sig| sig.name() == "other"))
            .expect("other should exist");

        let mut func_behavior_dirty = true;
        run_function_pass_round(
            &module,
            &[Pass::Sccp, Pass::CfgCleanup],
            &mut func_behavior_dirty,
            PassScope::Functions(&[selected]),
        );

        module.func_store.view(selected, |func| {
            let dumped = FuncWriter::new(selected, func).dump_string();
            assert!(
                !dumped.contains("block2"),
                "selected function should be optimized by the subset pass round:\n{dumped}"
            );
        });
        module.func_store.view(other, |func| {
            let dumped = FuncWriter::new(other, func).dump_string();
            assert!(
                dumped.contains("block2"),
                "unselected function should not be mutated by the subset pass round:\n{dumped}"
            );
        });
    }
}
