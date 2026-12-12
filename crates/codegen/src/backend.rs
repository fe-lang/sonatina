use sonatina_ir::Module;

use crate::{
    compile::OptLevel,
    optim::{Pipeline, pipeline::PipelineRunReport},
};

/// Options shared by the optimization pipeline and target backend.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct BackendOptions {
    pub opt_level: OptLevel,
}

/// Action requested by a backend when a compiled artifact still exceeds a
/// target runtime size limit after Tier 1 backend-only recovery.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SizeRetryAction {
    /// Tier 2: restore the pre-growth IR snapshot and re-run only the growth
    /// phase with a calibrated tighter byte budget.
    TightenGrowth { next_budget: usize },
    /// Tier 3: restore the pre-opt IR snapshot and re-run with full size
    /// inlining and size backend recovery.
    FullSizeFallback,
}

/// A compilation backend that transforms optimized Sonatina IR into a
/// target-specific artifact.
pub trait Backend {
    type Artifact;
    type Error: std::fmt::Debug + Send;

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

    /// Initial target size budget used when Tier 2/3 post-layout size-budget
    /// recovery is enabled, or `None` when not used by this backend.
    fn initial_size_budget(&self, _options: &BackendOptions) -> Option<usize> {
        None
    }

    /// Pre-growth portion of the optimization pipeline when Tier 2 pre-growth
    /// snapshotting is supported.
    fn pre_growth_pipeline(&self, _options: &BackendOptions) -> Option<Pipeline> {
        None
    }

    /// Growth and finalization portion of the optimization pipeline run after
    /// [`Self::pre_growth_pipeline`] and re-run during Tier 2 recovery.
    fn growth_pipeline(&self, options: &BackendOptions, _runtime_size_budget: usize) -> Pipeline {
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

    /// Inspect `artifact` after compilation (including Tier 1 backend recovery)
    /// and return a Tier 2 or Tier 3 retry action if a runtime section still
    /// exceeds its target size limit.
    fn next_size_retry_after_compile(
        &self,
        _module: &Module,
        _artifact: &Self::Artifact,
        _current_budget: usize,
        _report: PipelineRunReport,
        _attempt: usize,
    ) -> Option<SizeRetryAction> {
        None
    }
}
