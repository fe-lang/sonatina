use sonatina_ir::Module;

use crate::{compile::OptLevel, optim::Pipeline};

/// Options shared by the optimization pipeline and target backend.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct BackendOptions {
    pub opt_level: OptLevel,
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

    /// Initial target size budget used when post-layout size-budget retry is
    /// enabled, or `None` when this backend does not retry on size limits.
    fn initial_size_budget(&self, _options: &BackendOptions) -> Option<usize> {
        None
    }

    /// Returns a tightened IR runtime size budget when `artifact` exceeds the
    /// target size limit and can be retried, or `None` when compilation is
    /// accepted as-is.
    fn next_size_budget_after_compile(
        &self,
        _module: &Module,
        _artifact: &Self::Artifact,
        _current_budget: usize,
        _attempt: usize,
    ) -> Option<usize> {
        None
    }

    /// Build the optimization pipeline for `options` using an explicit
    /// `runtime_size_budget` during post-layout retry.
    fn pipeline_with_size_budget(
        &self,
        options: &BackendOptions,
        _runtime_size_budget: usize,
    ) -> Pipeline {
        self.pipeline(options)
    }
}
