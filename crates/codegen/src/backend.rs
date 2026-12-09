use sonatina_ir::Module;

use crate::{
    compile::OptLevel,
    optim::{Pipeline, loop_unroll::RuntimeSizeBudget, pipeline::PipelineRunReport},
};

/// Options shared by the optimization pipeline and target backend.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct BackendOptions {
    pub opt_level: OptLevel,
}

/// State passed to [`Backend::next_size_retry_after_compile`] after a
/// compilation pass.
#[derive(Debug, Clone, Copy)]
pub struct SizeRetryContext<'a> {
    pub options: &'a BackendOptions,
    pub current_budget: &'a RuntimeSizeBudget,
    pub report: &'a PipelineRunReport,
    pub tier2_attempts: usize,
    pub tier1_ran: bool,
}

/// Action requested by a backend when a compiled artifact exceeds a target
/// runtime size limit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SizeRetryAction {
    /// Tier 2: restore the pre-growth IR snapshot and re-run only the growth
    /// phase with calibrated per-section tighter byte budgets.
    TightenGrowth { next_budget: RuntimeSizeBudget },
    /// Tier 1: re-lower overflowing runtime sections using the min-size backend
    /// without altering the optimized IR.
    BackendSizeRecovery,
    /// Tier 3: restore the pre-opt IR snapshot and re-run with full size
    /// inlining and min-size backend recovery.
    FullSizeFallback,
}

/// A compilation backend that transforms optimized Sonatina IR into a
/// target-specific artifact.
pub trait Backend {
    type Artifact;
    type Error: std::fmt::Debug + Send;

    /// Check target requirements that optimization could erase from the IR.
    fn validate_before_optimization(&self, _module: &Module) -> Result<(), Vec<Self::Error>> {
        Ok(())
    }

    /// The optimization pipeline for `options`, tuned to this backend's
    /// target.
    fn pipeline(&self, options: &BackendOptions) -> Pipeline;

    /// Compile a module after the pipeline from [`Backend::pipeline`] has run.
    ///
    /// Backend-specific legalization belongs here. `options` is the same
    /// configuration that chose the optimization pipeline, so optimizer and
    /// backend optimization levels cannot silently diverge.
    fn compile_module(
        &self,
        module: &Module,
        options: &BackendOptions,
    ) -> Result<Self::Artifact, Vec<Self::Error>>;

    /// Compile a module with explicit control over whether Tier 1 backend-only
    /// size recovery is enabled during this compilation pass.
    fn compile_module_with_recovery(
        &self,
        module: &Module,
        options: &BackendOptions,
        _allow_backend_size_recovery: bool,
    ) -> Result<Self::Artifact, Vec<Self::Error>> {
        self.compile_module(module, options)
    }

    /// Initial target size budget used when Tier 2/3 post-layout size-budget
    /// recovery is enabled, or `None` when not used by this backend.
    fn initial_size_budget(&self, _options: &BackendOptions) -> Option<RuntimeSizeBudget> {
        None
    }

    /// Pre-growth portion of the optimization pipeline when Tier 2 pre-growth
    /// snapshotting is supported.
    fn pre_growth_pipeline(&self, _options: &BackendOptions) -> Option<Pipeline> {
        None
    }

    /// Growth and finalization portion of the optimization pipeline run after
    /// [`Self::pre_growth_pipeline`] and re-run during Tier 2 recovery.
    fn growth_pipeline(
        &self,
        options: &BackendOptions,
        _runtime_size_budget: &RuntimeSizeBudget,
    ) -> Pipeline {
        self.pipeline(options)
    }

    /// Full size-oriented fallback pipeline used for Tier 3 recovery.
    fn size_fallback_pipeline(&self, options: &BackendOptions) -> Pipeline {
        self.pipeline(options)
    }

    /// Backend compilation for Tier 3 full size fallback.
    fn compile_module_size_fallback(
        &self,
        module: &Module,
        options: &BackendOptions,
    ) -> Result<Self::Artifact, Vec<Self::Error>> {
        self.compile_module(module, options)
    }

    /// Whether the backend should defer Tier 1 backend size recovery on the
    /// initial attempt so Tier 2 unroll-budget tightening can run first.
    fn defer_backend_size_recovery(
        &self,
        _options: &BackendOptions,
        _report: &PipelineRunReport,
    ) -> bool {
        false
    }

    /// Inspect `artifact` after compilation and return the next Tier 2, Tier 1,
    /// or Tier 3 retry action if a runtime section still exceeds its size cap.
    fn next_size_retry_after_compile(
        &self,
        _module: &Module,
        _artifact: &Self::Artifact,
        _ctx: &SizeRetryContext<'_>,
    ) -> Option<SizeRetryAction> {
        None
    }

    /// Emit diagnostics if any runtime section in `artifact` still exceeds the
    /// configured size limit after all recovery tiers have completed.
    fn report_size_overflow(
        &self,
        _module: &Module,
        _options: &BackendOptions,
        _artifact: &Self::Artifact,
    ) {
    }
}
