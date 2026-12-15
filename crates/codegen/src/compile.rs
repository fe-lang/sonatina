//! High-level compilation entrypoint that bundles the optimization pipeline
//! and backend codegen into a single API.
//!
//! [`Compile`] is the generic entry point. [`EvmCompile`] preserves the
//! existing EVM-specific convenience API.

use sonatina_ir::{InstId, Module, isa::evm::Evm, module::FuncRef};
use sonatina_triple::{Architecture, OperatingSystem, TargetTriple, Vendor};

use crate::{
    backend::{Backend, BackendOptions, SizeRetryAction, SizeRetryContext},
    isa::evm::{
        EIP170_RUNTIME_LIMIT, EvmBackend, EvmCostPolicy, ImmediateMaterializationMode,
        LateCleanupProfile, MIN_EVM_FORK, RunsTarget, check_delegation_opcode_conflict,
        instruction_fork_errors, is_runtime_section_name,
    },
    machinst::lower::build_section_membership,
    object::{CompileOptions, ObjectArtifact, ObjectCompileError, compile_all_objects},
    optim::{
        Pipeline, dead_func::collect_object_roots, evm_cost::collect_embedded_sections,
        loop_unroll::RuntimeSizeBudget, pipeline::PipelineRunReport,
    },
    stackalloc::StackifySearchProfile,
    transform::aggregate::fold_fresh_aggregates,
};

/// A deployed runtime section that exceeded its configured byte limit after
/// all size-recovery tiers.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RuntimeSectionOverflow {
    pub object: String,
    pub section: String,
    pub bytes: usize,
    pub limit: usize,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum OptLevel {
    #[default]
    O0,
    O1,
    Os,
    O2,
}

/// An optimized-IR instruction id, the namespace a frontend stamps provenance
/// against. Distinct from `MachineInstId` so a machine id cannot be handed to
/// the stamping door by mistake. Use `.raw()` to cross to a bare `InstId`. The
/// inner field is pub on purpose: crossing namespaces requires writing the wrap
/// explicitly, which is the reviewable act; the type does not try to prevent
/// deliberate reconstruction.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(transparent)]
pub struct OptInstId(pub InstId);

impl OptInstId {
    pub fn raw(self) -> InstId {
        self.0
    }
}

/// Generic shared-optimization and backend-codegen pipeline.
pub struct Compile<B> {
    module: Module,
    pre_opt_module: Option<Module>,
    pre_growth_module: Option<Module>,
    last_opt_report: PipelineRunReport,
    options: BackendOptions,
    backend: B,
    optimized: bool,
    provenance_stamped: bool,
}

impl<B> Compile<B> {
    pub fn new(module: Module, backend: B) -> Self {
        Self {
            module,
            pre_opt_module: None,
            pre_growth_module: None,
            last_opt_report: PipelineRunReport::default(),
            options: BackendOptions::default(),
            backend,
            optimized: false,
            provenance_stamped: false,
        }
    }

    pub fn with_opt_level(mut self, level: OptLevel) -> Self {
        self.options.opt_level = level;
        self
    }

    pub fn opt_level(&self) -> OptLevel {
        self.options.opt_level
    }

    pub fn module(&self) -> &Module {
        &self.module
    }

    pub fn backend(&self) -> &B {
        &self.backend
    }
}

impl<B: Backend> Compile<B> {
    /// Run the backend's optimization pipeline (idempotent) and return a
    /// reference to the optimized module for inspection or IR dumping.
    /// If target validation fails, the input is left intact for
    /// [`Self::compile`] to diagnose.
    pub fn optimize(&mut self) -> &Module {
        let _ = self.try_optimize();
        &self.module
    }

    fn try_optimize(&mut self) -> Result<(), Vec<B::Error>> {
        if !self.optimized {
            self.backend.validate_before_optimization(&self.module)?;
            if let Some(budget) = self.backend.initial_size_budget(&self.options) {
                let funcs = self.module.funcs();
                self.pre_opt_module = Some(self.module.clone_for_funcs(&funcs));
                fold_fresh_aggregates(&self.module);
                if let Some(pre_growth) = self.backend.pre_growth_pipeline(&self.options) {
                    pre_growth.run(&mut self.module);
                    let pre_growth_funcs = self.module.funcs();
                    self.pre_growth_module = Some(self.module.clone_for_funcs(&pre_growth_funcs));
                    self.last_opt_report = self
                        .backend
                        .growth_pipeline(&self.options, &budget)
                        .run_with_report(&mut self.module);
                } else {
                    self.last_opt_report = self
                        .backend
                        .pipeline(&self.options)
                        .run_with_report(&mut self.module);
                }
            } else {
                fold_fresh_aggregates(&self.module);
                self.last_opt_report = self
                    .backend
                    .pipeline(&self.options)
                    .run_with_report(&mut self.module);
            }
            self.optimized = true;
        }
        Ok(())
    }

    /// Stamp codegen-owned provenance after optimization. This is the sanctioned
    /// door and the easy path, but it does not revoke the module's interior
    /// mutability: `optimize()` still returns a `&Module` whose `pub func_store`
    /// can be mutated, so the door disincentivizes reaching around the stamping
    /// path, it does not close it. A read-only view return type is the real
    /// close, deferred to the next API window and tracked as the ModuleView
    /// follow-up so it does not calcify into a permanent excuse.
    pub fn stamp_post_opt_provenance(
        &mut self,
        func: FuncRef,
        inst: OptInstId,
        provenance: impl Into<String>,
    ) -> Result<(), String> {
        self.optimize();
        let inst = inst.raw();
        if !self.module.funcs().contains(&func) {
            return Err(format!("cannot stamp undefined function {func:?}"));
        }
        let valid = self
            .module
            .func_store
            .view(func, |function| function.dfg.has_inst(inst));
        if !valid {
            return Err(format!(
                "cannot stamp missing inst{} in function {func:?}",
                inst.0
            ));
        }
        self.module.func_store.modify(func, |function| {
            function.set_inst_provenance(inst, provenance.into());
        });
        self.provenance_stamped = true;
        Ok(())
    }

    /// Stamp post-optimization provenance across every function in one pass.
    ///
    /// The closure returns `Some(provenance)` to stamp a live instruction or
    /// `None` to leave it unstamped. Stamping many instructions this way runs
    /// one function-list scan instead of the per-call rescan that
    /// [`Self::stamp_post_opt_provenance`] pays.
    pub fn stamp_all_post_opt_provenance(
        &mut self,
        mut f: impl FnMut(FuncRef, OptInstId) -> Option<String>,
    ) {
        self.optimize();
        let funcs = self.module.funcs();
        let mut stamped_any = false;
        for func in funcs {
            self.module.func_store.modify(func, |function| {
                let insts: Vec<_> = function.dfg.inst_ids().collect();
                for inst in insts {
                    if let Some(provenance) = f(func, OptInstId(inst)) {
                        function.set_inst_provenance(inst, provenance);
                        stamped_any = true;
                    }
                }
            });
        }
        if stamped_any {
            self.provenance_stamped = true;
        }
    }

    fn compile_internal(
        &mut self,
        has_post_opt_hook: bool,
        mut on_post_opt: impl FnMut(&mut Self),
    ) -> Result<B::Artifact, Vec<B::Error>> {
        self.try_optimize()?;
        on_post_opt(self);
        let allow_ir_retries = has_post_opt_hook || !self.provenance_stamped;
        let has_retry_snapshot = self.pre_growth_module.is_some() || self.pre_opt_module.is_some();
        let initial_budget = self.backend.initial_size_budget(&self.options);
        let defer_tier1 = allow_ir_retries
            && has_retry_snapshot
            && initial_budget.is_some()
            && self
                .backend
                .defer_backend_size_recovery(&self.options, &self.last_opt_report);
        let mut tier1_ran = !defer_tier1;
        let mut artifact =
            self.backend
                .compile_module_with_recovery(&self.module, &self.options, tier1_ran)?;

        if let Some(mut budget) = initial_budget {
            if !allow_ir_retries {
                let retry_ctx = SizeRetryContext {
                    options: &self.options,
                    current_budget: &budget,
                    report: &self.last_opt_report,
                    tier2_attempts: 0,
                    tier1_ran,
                };
                if self
                    .backend
                    .next_size_retry_after_compile(&self.module, &artifact, &retry_ctx)
                    .is_some()
                {
                    tracing::warn!(
                        target: "sonatina.optim.cost_policy",
                        "skipping Tier 2/3 IR size recovery because post-optimization provenance was stamped before compile(); use compile_with_post_opt() to re-stamp provenance across retries"
                    );
                }
            } else {
                let mut tier2_attempts = 0usize;
                loop {
                    let retry_ctx = SizeRetryContext {
                        options: &self.options,
                        current_budget: &budget,
                        report: &self.last_opt_report,
                        tier2_attempts,
                        tier1_ran,
                    };
                    let Some(action) = self.backend.next_size_retry_after_compile(
                        &self.module,
                        &artifact,
                        &retry_ctx,
                    ) else {
                        break;
                    };
                    match action {
                        SizeRetryAction::TightenGrowth { next_budget } => {
                            tier2_attempts += 1;
                            budget = next_budget;
                            let mut retry_module =
                                if let Some(base) = self.pre_growth_module.as_ref() {
                                    let funcs = base.funcs();
                                    base.clone_for_funcs(&funcs)
                                } else if let Some(base) = self.pre_opt_module.as_ref() {
                                    let funcs = base.funcs();
                                    let module = base.clone_for_funcs(&funcs);
                                    fold_fresh_aggregates(&module);
                                    module
                                } else {
                                    break;
                                };
                            let retry_report = self
                                .backend
                                .growth_pipeline(&self.options, &budget)
                                .run_with_report(&mut retry_module);
                            let prev_module = std::mem::replace(&mut self.module, retry_module);
                            let prev_report =
                                std::mem::replace(&mut self.last_opt_report, retry_report);
                            on_post_opt(self);
                            match self.backend.compile_module_with_recovery(
                                &self.module,
                                &self.options,
                                false,
                            ) {
                                Ok(retry_artifact) => {
                                    artifact = retry_artifact;
                                    tier1_ran = false;
                                }
                                Err(errors) => {
                                    self.module = prev_module;
                                    self.last_opt_report = prev_report;
                                    tracing::warn!(
                                        target: "sonatina.optim.cost_policy",
                                        attempt = tier2_attempts,
                                        error_count = errors.len(),
                                        "Tier 2 size recovery failed; keeping previous valid artifact"
                                    );
                                    break;
                                }
                            }
                        }
                        SizeRetryAction::BackendSizeRecovery => {
                            tier1_ran = true;
                            match self.backend.compile_module_with_recovery(
                                &self.module,
                                &self.options,
                                true,
                            ) {
                                Ok(recovered) => {
                                    artifact = recovered;
                                }
                                Err(errors) => {
                                    tracing::warn!(
                                        target: "sonatina.optim.cost_policy",
                                        error_count = errors.len(),
                                        "Tier 1 backend size recovery failed; keeping previous valid artifact"
                                    );
                                }
                            }
                        }
                        SizeRetryAction::FullSizeFallback => {
                            let Some(base) = self.pre_opt_module.as_ref() else {
                                break;
                            };
                            let funcs = base.funcs();
                            let mut retry_module = base.clone_for_funcs(&funcs);
                            fold_fresh_aggregates(&retry_module);
                            let retry_report = self
                                .backend
                                .size_fallback_pipeline(&self.options)
                                .run_with_report(&mut retry_module);
                            let prev_module = std::mem::replace(&mut self.module, retry_module);
                            let prev_report =
                                std::mem::replace(&mut self.last_opt_report, retry_report);
                            on_post_opt(self);
                            match self
                                .backend
                                .compile_module_size_fallback(&self.module, &self.options)
                            {
                                Ok(recovered) => {
                                    artifact = recovered;
                                }
                                Err(errors) => {
                                    self.module = prev_module;
                                    self.last_opt_report = prev_report;
                                    tracing::warn!(
                                        target: "sonatina.optim.cost_policy",
                                        error_count = errors.len(),
                                        "Tier 3 full size fallback failed; keeping previous valid artifact"
                                    );
                                }
                            }
                            break;
                        }
                    }
                }
            }
        }
        self.backend
            .report_size_overflow(&self.module, &self.options, &artifact);
        Ok(artifact)
    }

    /// Compile the optimized module into the backend artifact, keeping
    /// `self.module` synchronized with the final optimized module (including
    /// after any Tier 2/3 EIP-170 size-budget retry).
    ///
    /// `on_post_opt` runs after optimization on the initial attempt and after
    /// each retry's re-optimization, immediately before backend codegen.
    pub fn compile_with_post_opt(
        &mut self,
        on_post_opt: impl FnMut(&mut Self),
    ) -> Result<B::Artifact, Vec<B::Error>> {
        self.compile_internal(true, on_post_opt)
    }

    pub fn compile(mut self) -> Result<B::Artifact, Vec<B::Error>> {
        self.compile_internal(false, |_| {})
    }
}

/// Maximum Tier 2 pre-growth calibrated retries before falling back to Tier 3.
const MAX_TIER2_GROWTH_RETRIES: usize = 2;

/// EVM backend adapter for the generic compilation pipeline.
#[derive(Debug, Clone, Copy, Default)]
pub struct EvmCompiler {
    emit_symbol_table: bool,
    emit_observability: bool,
    emit_lowering: bool,
    emit_geas: bool,
    cost_policy: Option<EvmCostPolicy>,
    max_runtime_bytes_override: Option<Option<usize>>,
    #[cfg(test)]
    test_initial_runtime_budget: Option<usize>,
}

impl EvmCompiler {
    pub fn with_symbol_table(mut self, on: bool) -> Self {
        self.emit_symbol_table = on;
        self
    }

    pub fn with_observability(mut self, on: bool) -> Self {
        self.emit_observability = on;
        self
    }

    pub fn with_lowering_record(mut self, on: bool) -> Self {
        self.emit_lowering = on;
        self
    }

    pub fn with_geas(mut self, on: bool) -> Self {
        self.emit_geas = on;
        self
    }

    /// Set a unified [`EvmCostPolicy`] driving both IR passes and backend
    /// lowering. When `None` (the default), the compiler preserves its
    /// existing `OptLevel` presets (with `-O2` enforcing EIP-170 via Tier 1
    /// backend recovery by default).
    pub fn with_cost_policy(mut self, policy: Option<EvmCostPolicy>) -> Self {
        self.cost_policy = policy;
        self
    }

    pub fn cost_policy(&self) -> Option<EvmCostPolicy> {
        self.cost_policy
    }

    /// Convenience wrapper setting [`EvmCostPolicy::for_target`] from an
    /// optional [`RunsTarget`] (`Finite(N)` or `MaxRuntime`), preserving any
    /// custom `max_runtime_bytes` already configured on an existing cost policy.
    pub fn with_optimize_runs(mut self, runs: Option<RunsTarget>) -> Self {
        self.cost_policy = runs.map(|target| match self.cost_policy {
            Some(existing) => EvmCostPolicy {
                target_runs: target,
                ..existing
            },
            None => EvmCostPolicy::for_target(target),
        });
        self
    }

    pub fn optimize_runs(&self) -> Option<RunsTarget> {
        self.cost_policy.map(|p| p.target_runs)
    }

    /// Override the maximum runtime section byte cap (e.g. `Some(24_576)` for
    /// EIP-170 or `None` to disable size recovery). Ignored at `OptLevel::O0`.
    pub fn with_max_runtime_bytes(mut self, limit: Option<usize>) -> Self {
        self.max_runtime_bytes_override = Some(limit);
        self
    }

    pub(crate) fn effective_max_runtime_bytes(&self, opt_level: OptLevel) -> Option<usize> {
        if opt_level == OptLevel::O0 {
            return None;
        }
        if let Some(override_limit) = self.max_runtime_bytes_override {
            return override_limit;
        }
        if let Some(policy) = self.cost_policy {
            return policy.max_runtime_bytes;
        }
        (opt_level == OptLevel::O2).then_some(EIP170_RUNTIME_LIMIT)
    }

    fn effective_cost_policy(&self, opt_level: OptLevel) -> Option<EvmCostPolicy> {
        if opt_level == OptLevel::O0 {
            return None;
        }
        self.cost_policy.map(|mut policy| {
            if let Some(override_limit) = self.max_runtime_bytes_override {
                policy.max_runtime_bytes = override_limit;
            }
            policy
        })
    }

    fn initial_runtime_budget(&self, policy: EvmCostPolicy) -> usize {
        #[cfg(test)]
        if let Some(budget) = self.test_initial_runtime_budget {
            return budget;
        }
        if policy.max_runtime_bytes.is_some() {
            policy.proactive_runtime_budget()
        } else {
            usize::MAX
        }
    }

    #[cfg(test)]
    pub(crate) fn with_test_initial_runtime_budget(mut self, budget: usize) -> Self {
        self.test_initial_runtime_budget = Some(budget);
        self
    }
}

impl Backend for EvmCompiler {
    type Artifact = Vec<ObjectArtifact>;
    type Error = ObjectCompileError;

    fn validate_before_optimization(&self, module: &Module) -> Result<(), Vec<Self::Error>> {
        let target = module.ctx.triple;
        validate_evm_target(target)?;
        check_delegation_opcode_conflict(module)
            .map_err(|message| vec![ObjectCompileError::UnsupportedTarget { target, message }])?;
        let roots = collect_object_roots(module);
        let Some((&entry, includes)) = roots.split_first() else {
            return Ok(());
        };
        // Every object is emitted by this compiler. Follow the union of its
        // section roots before inlining or dead-code elimination can change it.
        let membership = build_section_membership(module, entry, includes, &[]);
        let errors = instruction_fork_errors(module, &membership.funcs, target);
        if errors.is_empty() {
            Ok(())
        } else {
            Err(errors
                .into_iter()
                .map(|message| ObjectCompileError::UnsupportedTarget { target, message })
                .collect())
        }
    }

    fn pipeline(&self, options: &BackendOptions) -> Pipeline {
        if let Some(policy) = self.effective_cost_policy(options.opt_level) {
            return Pipeline::evm_for_policy(policy, self.initial_runtime_budget(policy));
        }
        match options.opt_level {
            OptLevel::O0 => Pipeline::none(),
            OptLevel::O1 | OptLevel::O2 => Pipeline::speed(),
            OptLevel::Os => Pipeline::size(),
        }
    }

    fn initial_size_budget(&self, options: &BackendOptions) -> Option<RuntimeSizeBudget> {
        let policy = self.effective_cost_policy(options.opt_level)?;
        policy
            .max_runtime_bytes
            .map(|_| RuntimeSizeBudget::uniform(self.initial_runtime_budget(policy)))
    }

    fn pre_growth_pipeline(&self, options: &BackendOptions) -> Option<Pipeline> {
        let policy = self.effective_cost_policy(options.opt_level)?;
        Some(Pipeline::evm_pre_growth_for_policy(policy))
    }

    fn growth_pipeline(
        &self,
        options: &BackendOptions,
        runtime_size_budget: &RuntimeSizeBudget,
    ) -> Pipeline {
        if let Some(policy) = self.effective_cost_policy(options.opt_level) {
            return Pipeline::evm_growth_for_policy_budget(policy, runtime_size_budget.clone());
        }
        self.pipeline(options)
    }

    fn size_fallback_pipeline(&self, options: &BackendOptions) -> Pipeline {
        let limit = self.effective_max_runtime_bytes(options.opt_level);
        Pipeline::evm_for_policy(EvmCostPolicy::min_size().with_max_runtime_bytes(limit), 0)
    }

    fn defer_backend_size_recovery(
        &self,
        options: &BackendOptions,
        report: &PipelineRunReport,
    ) -> bool {
        let Some(policy) = self.effective_cost_policy(options.opt_level) else {
            return false;
        };
        !policy.is_min_size() && report.unrolled_loops > 0
    }

    fn next_size_retry_after_compile(
        &self,
        module: &Module,
        artifact: &Self::Artifact,
        ctx: &SizeRetryContext<'_>,
    ) -> Option<SizeRetryAction> {
        let policy = self.effective_cost_policy(ctx.options.opt_level)?;
        let limit = self.effective_max_runtime_bytes(ctx.options.opt_level)?;
        let overflows = runtime_section_overflows(module, artifact, limit);
        if overflows.is_empty() {
            return None;
        }

        // Tier 2: calibrate budgets per overflowing section that actually
        // unrolled loops, comparing each section's own IR estimate against its
        // own emitted byte count without tightening healthy sections.
        if ctx.tier2_attempts < MAX_TIER2_GROWTH_RETRIES {
            let mut next_budget = ctx.current_budget.clone();
            let mut tightened_any = false;
            let target_bytes = if limit > 512 {
                limit - 512
            } else {
                limit.saturating_sub(limit / 8).max(1)
            };
            for overflow in &overflows {
                let sec_key = format!("{}.{}", overflow.object, overflow.section);
                let (sec_unrolls, sec_est) =
                    if let Some(sec_stat) = ctx.report.section_stats.get(&sec_key) {
                        (sec_stat.unrolled_loops, sec_stat.est_bytes)
                    } else if ctx.report.section_stats.is_empty() {
                        (ctx.report.unrolled_loops, ctx.report.max_section_est_bytes)
                    } else {
                        (0, 0)
                    };
                if sec_unrolls == 0 {
                    continue;
                }
                let prev_sec_budget = ctx.current_budget.budget_for(&sec_key);
                if prev_sec_budget == 0 {
                    continue;
                }
                let basis = if sec_est > 0 {
                    sec_est.min(prev_sec_budget)
                } else {
                    prev_sec_budget.min(limit)
                };
                let calibrated =
                    ((basis as u128) * (target_bytes as u128) / (overflow.bytes as u128)) as usize;
                let min_step = (prev_sec_budget / 16).clamp(1, 1_024);
                let tightened = calibrated.min(prev_sec_budget.saturating_sub(min_step));
                if tightened < prev_sec_budget {
                    next_budget.per_section.insert(sec_key.clone(), tightened);
                    tightened_any = true;
                    tracing::debug!(
                        target: "sonatina.optim.cost_policy",
                        attempt = ctx.tier2_attempts + 1,
                        section = %sec_key,
                        actual_bytes = overflow.bytes,
                        est_bytes = sec_est,
                        limit,
                        prev_budget = prev_sec_budget,
                        next_budget = tightened,
                        unrolled_loops = sec_unrolls,
                        "Tier 2 retry: tightening overflowing section unroll budget"
                    );
                }
            }
            if tightened_any {
                return Some(SizeRetryAction::TightenGrowth { next_budget });
            }
        }

        // Tier 1: re-lower overflowing sections with the min-size backend
        // before paying a full Tier 3 IR re-optimization.
        if !ctx.tier1_ran {
            tracing::debug!(
                target: "sonatina.optim.cost_policy",
                overflow_count = overflows.len(),
                limit,
                "Tier 1 fallback: retrying overflowing runtime sections with min-size backend"
            );
            return Some(SizeRetryAction::BackendSizeRecovery);
        }

        // Tier 3: full size inliner + min-size backend fallback.
        if policy.is_min_size() {
            return None;
        }
        let max_runtime = overflows.iter().map(|o| o.bytes).max().unwrap_or(0);
        tracing::debug!(
            target: "sonatina.optim.cost_policy",
            attempt = ctx.tier2_attempts + 1,
            max_runtime_bytes = max_runtime,
            limit,
            unrolled_loops = ctx.report.unrolled_loops,
            "Tier 3 fallback: retrying with size inliner and min-size backend"
        );
        Some(SizeRetryAction::FullSizeFallback)
    }

    fn compile_module(
        &self,
        module: &Module,
        options: &BackendOptions,
    ) -> Result<Self::Artifact, Vec<Self::Error>> {
        self.compile_module_with_recovery(module, options, true)
    }

    fn compile_module_with_recovery(
        &self,
        module: &Module,
        options: &BackendOptions,
        allow_backend_size_recovery: bool,
    ) -> Result<Self::Artifact, Vec<Self::Error>> {
        let policy = self.effective_cost_policy(options.opt_level);
        let max_runtime_bytes = if allow_backend_size_recovery {
            self.effective_max_runtime_bytes(options.opt_level)
        } else {
            None
        };
        let backend = evm_backend_for_module(module, options.opt_level, policy, max_runtime_bytes)?
            .with_lowering_record(self.emit_lowering);
        let opts = CompileOptions {
            emit_symtab: self.emit_symbol_table,
            emit_observability: self.emit_observability,
            emit_lowering: self.emit_lowering,
            emit_geas: self.emit_geas,
            ..CompileOptions::default()
        };
        compile_all_objects(module, &backend, &opts)
    }

    fn compile_module_size_fallback(
        &self,
        module: &Module,
        options: &BackendOptions,
    ) -> Result<Self::Artifact, Vec<Self::Error>> {
        let fallback_policy = EvmCostPolicy::min_size().with_max_runtime_bytes(None);
        let backend =
            evm_backend_for_module(module, options.opt_level, Some(fallback_policy), None)?
                .with_lowering_record(self.emit_lowering);
        let opts = CompileOptions {
            emit_symtab: self.emit_symbol_table,
            emit_observability: self.emit_observability,
            emit_lowering: self.emit_lowering,
            emit_geas: self.emit_geas,
            ..CompileOptions::default()
        };
        compile_all_objects(module, &backend, &opts)
    }

    fn report_size_overflow(
        &self,
        module: &Module,
        options: &BackendOptions,
        artifact: &Self::Artifact,
    ) {
        let Some(limit) = self.effective_max_runtime_bytes(options.opt_level) else {
            return;
        };
        for overflow in runtime_section_overflows(module, artifact, limit) {
            tracing::warn!(
                target: "sonatina.optim.cost_policy",
                object = %overflow.object,
                section = %overflow.section,
                bytes = overflow.bytes,
                limit = overflow.limit,
                "EVM runtime section still exceeds max_runtime_bytes after all size recovery tiers"
            );
        }
    }
}

/// Convenience wrapper preserving the existing EVM compilation API.
pub struct EvmCompile {
    inner: Compile<EvmCompiler>,
}

impl EvmCompile {
    pub fn new(module: Module) -> Self {
        Self {
            inner: Compile::new(module, EvmCompiler::default()),
        }
    }

    pub fn with_opt_level(mut self, level: OptLevel) -> Self {
        self.inner = self.inner.with_opt_level(level);
        self
    }

    pub fn with_cost_policy(mut self, policy: Option<EvmCostPolicy>) -> Self {
        self.inner.backend = self.inner.backend.with_cost_policy(policy);
        self
    }

    pub fn cost_policy(&self) -> Option<EvmCostPolicy> {
        self.inner.backend.cost_policy()
    }

    /// Optimize EVM bytecode for `runs` (`RunsTarget::Finite(N)` or
    /// `RunsTarget::MaxRuntime`), trading deploy cost (200 gas/byte) against
    /// runtime gas subject to EIP-170's 24,576-byte limit.
    pub fn with_optimize_runs(mut self, runs: Option<RunsTarget>) -> Self {
        self.inner.backend = self.inner.backend.with_optimize_runs(runs);
        self
    }

    pub fn optimize_runs(&self) -> Option<RunsTarget> {
        self.inner.backend.optimize_runs()
    }

    /// Override the maximum runtime section byte cap (`Some(bytes)` or `None`).
    pub fn with_max_runtime_bytes(mut self, limit: Option<usize>) -> Self {
        self.inner.backend = self.inner.backend.with_max_runtime_bytes(limit);
        self
    }

    /// Returns the effective runtime section byte cap for the configured
    /// optimization level and cost policy (`None` at `OptLevel::O0` or when
    /// explicitly disabled).
    pub fn effective_max_runtime_bytes(&self) -> Option<usize> {
        self.inner
            .backend
            .effective_max_runtime_bytes(self.inner.opt_level())
    }

    pub fn module(&self) -> &Module {
        self.inner.module()
    }

    pub fn with_observability(mut self, on: bool) -> Self {
        self.inner.backend = self.inner.backend.with_observability(on);
        self
    }

    /// Include linker symbol tables in the compiled object artifacts.
    ///
    /// Symbol tables are diagnostic metadata only and do not affect emitted
    /// section bytes. They are omitted by default.
    pub fn with_symbol_table(mut self, on: bool) -> Self {
        self.inner.backend = self.inner.backend.with_symbol_table(on);
        self
    }

    /// Include each section's `SectionLowering` in the compiled object
    /// artifacts: the IR machine lowering read, the machine IR the code is
    /// emitted from, and how it is laid out. It does not affect the bytes.
    pub fn with_lowering_record(mut self, on: bool) -> Self {
        self.inner.backend = self.inner.backend.with_lowering_record(on);
        self
    }

    /// Include geas source in each compiled section without changing its bytes.
    pub fn with_geas(mut self, on: bool) -> Self {
        self.inner.backend = self.inner.backend.with_geas(on);
        self
    }

    pub fn optimize(&mut self) -> &Module {
        self.inner.optimize()
    }

    pub fn stamp_post_opt_provenance(
        &mut self,
        func: FuncRef,
        inst: OptInstId,
        provenance: impl Into<String>,
    ) -> Result<(), String> {
        self.inner.stamp_post_opt_provenance(func, inst, provenance)
    }

    pub fn stamp_all_post_opt_provenance(
        &mut self,
        f: impl FnMut(FuncRef, OptInstId) -> Option<String>,
    ) {
        self.inner.stamp_all_post_opt_provenance(f);
    }

    pub fn compile_with_post_opt(
        &mut self,
        on_post_opt: impl FnMut(&mut Compile<EvmCompiler>),
    ) -> Result<Vec<ObjectArtifact>, Vec<ObjectCompileError>> {
        self.inner.compile_with_post_opt(on_post_opt)
    }

    pub fn compile(self) -> Result<Vec<ObjectArtifact>, Vec<ObjectCompileError>> {
        self.inner.compile()
    }
}

impl OptLevel {
    fn late_cleanup_profile(self) -> LateCleanupProfile {
        match self {
            OptLevel::O0 => LateCleanupProfile::Off,
            OptLevel::O1 => LateCleanupProfile::Speed,
            OptLevel::Os => LateCleanupProfile::Size,
            OptLevel::O2 => LateCleanupProfile::Speed,
        }
    }

    fn stackify_search_profile(self) -> StackifySearchProfile {
        match self {
            OptLevel::O0 => StackifySearchProfile::Fast,
            OptLevel::O1 => StackifySearchProfile::GreedyWide,
            OptLevel::Os | OptLevel::O2 => StackifySearchProfile::Exact,
        }
    }

    fn immediate_materialization_mode(self) -> ImmediateMaterializationMode {
        match self {
            OptLevel::Os => ImmediateMaterializationMode::Size,
            OptLevel::O0 | OptLevel::O1 | OptLevel::O2 => ImmediateMaterializationMode::Balanced,
        }
    }
}

/// Returns every deployed runtime section in `artifacts` whose emitted byte
/// length exceeds `limit`.
pub fn runtime_section_overflows(
    module: &Module,
    artifacts: &[ObjectArtifact],
    limit: usize,
) -> Vec<RuntimeSectionOverflow> {
    let embedded = collect_embedded_sections(module);
    let mut overflows = Vec::new();
    for artifact in artifacts {
        let obj_name = artifact.object.0.as_str();
        let has_init = artifact
            .sections
            .keys()
            .any(|name| name.0.as_str() == "init");
        for (name, section) in &artifact.sections {
            let is_embedded = embedded.contains(&(obj_name.to_string(), name.0.to_string()));
            if is_runtime_section_name(name.0.as_str(), has_init, is_embedded)
                && section.bytes.len() > limit
            {
                overflows.push(RuntimeSectionOverflow {
                    object: obj_name.to_string(),
                    section: name.0.to_string(),
                    bytes: section.bytes.len(),
                    limit,
                });
            }
        }
    }
    overflows
}

fn validate_evm_target(target: TargetTriple) -> Result<(), Vec<ObjectCompileError>> {
    let accepted = matches!(
        (target.architecture, target.vendor, target.operating_system),
        (
            Architecture::Evm,
            Vendor::Ethereum,
            OperatingSystem::Evm(version),
        ) if version >= MIN_EVM_FORK
    );
    if !accepted {
        return Err(vec![ObjectCompileError::UnsupportedTarget {
            target,
            message: format!("EVM codegen requires evm-ethereum-{MIN_EVM_FORK} or later"),
        }]);
    }
    Ok(())
}

fn evm_backend_for_module(
    module: &Module,
    opt_level: OptLevel,
    cost_policy: Option<EvmCostPolicy>,
    max_runtime_bytes: Option<usize>,
) -> Result<EvmBackend, Vec<ObjectCompileError>> {
    let target = module.ctx.triple;
    validate_evm_target(target)?;

    let (late_cleanup, imm_mode) = match (opt_level, cost_policy) {
        (OptLevel::O0, _) => (LateCleanupProfile::Off, ImmediateMaterializationMode::Gas),
        (_, Some(policy)) => {
            let late = if policy.is_min_size() {
                LateCleanupProfile::Size
            } else {
                LateCleanupProfile::Speed
            };
            let imm = match policy.target_runs {
                RunsTarget::Finite(0..=50) => ImmediateMaterializationMode::Size,
                RunsTarget::Finite(51..=1_000) => ImmediateMaterializationMode::Balanced,
                RunsTarget::Finite(_) | RunsTarget::MaxRuntime => ImmediateMaterializationMode::Gas,
            };
            (late, imm)
        }
        (_, None) => (
            opt_level.late_cleanup_profile(),
            opt_level.immediate_materialization_mode(),
        ),
    };

    let mut backend = EvmBackend::new(Evm::new(target))
        .with_late_cleanup_profile(late_cleanup)
        .with_stackify_search_profile(opt_level.stackify_search_profile())
        .with_immediate_materialization_mode(imm_mode);
    if let Some(policy) = cost_policy {
        backend = backend.with_cost_policy(policy);
    }
    backend = backend.with_max_runtime_bytes(max_runtime_bytes);
    Ok(backend)
}

#[cfg(test)]
mod tests {
    use sonatina_ir::{InstId, Module, isa::evm::Evm, module::FuncRef};
    use sonatina_parser::parse_module;
    use sonatina_triple::{EvmVersion, OperatingSystem};

    use crate::{
        backend::{Backend, BackendOptions},
        compile::{Compile, OptLevel},
        isa::evm::{OpCode, test_util::evm_triple},
        object::{ObjectArtifact, SymbolId},
        optim::Pipeline,
    };

    use super::{EvmCompile, EvmCompiler, ObjectCompileError, OptInstId};

    struct OptionsBackend;

    impl Backend for OptionsBackend {
        type Artifact = OptLevel;
        type Error = ();

        fn pipeline(&self, _options: &BackendOptions) -> Pipeline {
            Pipeline::none()
        }

        fn compile_module(
            &self,
            _module: &Module,
            options: &BackendOptions,
        ) -> Result<Self::Artifact, Vec<Self::Error>> {
            Ok(options.opt_level)
        }
    }

    fn module_for_evm(version: EvmVersion) -> Module {
        Module::new(&Evm::new(evm_triple(version)))
    }

    fn runtime_object_source(target: &str, body: &str) -> String {
        format!(
            r#"
target = "{target}"

func public %runtime() {{
    block0:
{body}
}}

object @Contract {{
  section runtime {{
    entry %runtime;
  }}
}}
"#
        )
    }

    const TXPARAM_BODY: &str = "        v0.i256 = evm_tx_param 8.i256;
        mstore 0.i256 v0 i256;
        evm_return 0.i256 32.i256;";

    fn compile_source(source: &str) -> Result<Vec<ObjectArtifact>, Vec<ObjectCompileError>> {
        EvmCompile::new(parse_test_module(source)).compile()
    }

    #[test]
    fn evm_pipelines_follow_the_opt_level() {
        for (opt_level, pipeline) in [
            (OptLevel::O0, Pipeline::none()),
            (OptLevel::O1, Pipeline::speed()),
            (OptLevel::Os, Pipeline::size()),
            (OptLevel::O2, Pipeline::speed()),
        ] {
            assert_eq!(
                format!(
                    "{:?}",
                    EvmCompiler::default().pipeline(&BackendOptions { opt_level })
                ),
                format!("{pipeline:?}"),
            );
        }
    }

    #[test]
    fn forks_before_osaka_are_rejected() {
        for version in [
            EvmVersion::Frontier,
            EvmVersion::London,
            EvmVersion::Shanghai,
            EvmVersion::Cancun,
        ] {
            let errors = EvmCompile::new(module_for_evm(version))
                .compile()
                .expect_err("forks before Osaka are not compiled");
            let [ObjectCompileError::UnsupportedTarget { target, message }] = errors.as_slice()
            else {
                panic!("{version}: expected one unsupported target error, got {errors:?}");
            };
            assert_eq!(target.operating_system, OperatingSystem::Evm(version));
            assert!(
                message.contains("EVM codegen requires evm-ethereum-osaka or later"),
                "{version}: {message}"
            );
        }
    }

    #[test]
    fn pre_osaka_target_is_rejected_before_optimization() {
        let mut observed = Vec::new();
        for body in [
            "        v0.i256 = evm_tx_param 0.i256;\n        evm_stop;",
            "        v0.i256 = add 1.i256 2.i256;\n        evm_stop;",
        ] {
            let source = runtime_object_source("evm-ethereum-cancun", body);
            let mut compile =
                EvmCompile::new(parse_test_module(&source)).with_opt_level(OptLevel::O2);
            let module = compile.optimize();
            let inst_count = module.func_store.view(module.funcs()[0], |function| {
                function.layout.iter_all_insts().count()
            });
            let errors = compile.compile().expect_err("Cancun is unsupported");
            let [ObjectCompileError::UnsupportedTarget { target, message }] = errors.as_slice()
            else {
                panic!("expected one unsupported target error, got {errors:?}");
            };
            assert_eq!(*target, evm_triple(EvmVersion::Cancun));
            observed.push((inst_count, message.clone()));
        }
        let diagnostic = "EVM codegen requires evm-ethereum-osaka or later".to_string();
        assert_eq!(observed, [(2, diagnostic.clone()), (2, diagnostic)]);
    }

    #[test]
    fn amsterdam_target_compiles_with_the_osaka_instructions() {
        let source = runtime_object_source(
            "evm-ethereum-amsterdam",
            "        v0.i256 = evm_gas;
        mstore 0.i256 v0 i256;
        evm_return 0.i256 32.i256;",
        );
        let artifacts = compile_source(&source).expect("amsterdam modules compile");
        assert_eq!(artifacts.len(), 1);
    }

    #[test]
    fn instruction_newer_than_the_target_fork_is_rejected() {
        let errors = compile_source(&runtime_object_source("evm-ethereum-osaka", TXPARAM_BODY))
            .expect_err("evm_tx_param needs bogota");
        let [ObjectCompileError::UnsupportedTarget { target, message }] = errors.as_slice() else {
            panic!("expected one unsupported target error, got {errors:?}");
        };
        assert_eq!(
            target.operating_system,
            OperatingSystem::Evm(EvmVersion::Osaka)
        );
        for part in ["evm_tx_param", "%runtime", "bogota", "osaka"] {
            assert!(message.contains(part), "`{part}` missing from: {message}");
        }
    }

    #[test]
    fn every_offending_instruction_is_reported() {
        let source = runtime_object_source(
            "evm-ethereum-amsterdam",
            "        v0.i256 = evm_tx_param 8.i256;
        v1.i256 = evm_frame_param 0.i256 4.i256;
        v2.i256 = add v0 v1;
        mstore 0.i256 v2 i256;
        evm_return 0.i256 32.i256;",
        );
        let errors = compile_source(&source).expect_err("both instructions need bogota");
        let messages: Vec<_> = errors
            .iter()
            .map(|error| match error {
                ObjectCompileError::UnsupportedTarget { message, .. } => message.as_str(),
                other => panic!("unexpected error {other:?}"),
            })
            .collect();
        assert_eq!(messages.len(), 2, "{messages:?}");
        assert!(messages.iter().any(|m| m.contains("evm_tx_param")));
        assert!(messages.iter().any(|m| m.contains("evm_frame_param")));
    }

    #[test]
    fn instruction_is_accepted_on_its_own_fork() {
        let artifacts = compile_source(&runtime_object_source("evm-ethereum-bogota", TXPARAM_BODY))
            .expect("bogota compiles");
        let runtime = artifacts[0]
            .sections
            .iter()
            .find(|(name, _)| name.0 == "runtime")
            .expect("runtime section exists");
        assert!(
            runtime.1.bytes.contains(&(OpCode::TXPARAM as u8)),
            "TXPARAM byte is emitted"
        );
    }

    #[test]
    fn post_opt_provenance_stamping_is_metadata_only() {
        let mut compile = EvmCompile::new(module_for_evm(EvmVersion::Osaka));
        let error = compile
            .stamp_post_opt_provenance(FuncRef::from_u32(0), OptInstId(InstId(0)), "post-opt:test")
            .expect_err("undefined functions must be rejected");

        assert!(error.contains("undefined function"));
        assert_eq!(compile.optimize().ctx.triple, evm_triple(EvmVersion::Osaka));
    }

    #[test]
    fn symbol_table_option_populates_embed_symbols_without_changing_bytes() {
        let source = r#"
target = "evm-ethereum-osaka"

func public %runtime() {
    block0:
        evm_return 0.i256 0.i256;
}

func public %init() {
    block0:
        v0.i256 = sym_addr &runtime;
        v1.i256 = sym_size &runtime;
        mstore 0.i256 v0 i256;
        mstore 32.i256 v1 i256;
        evm_return 0.i256 64.i256;
}

object @Contract {
  section init {
    entry %init;
    embed .runtime as &runtime;
  }
  section runtime {
    entry %runtime;
  }
}
"#;

        let compile = |emit_symbol_table| {
            EvmCompile::new(parse_module(source).expect("fixture parses").module)
                .with_symbol_table(emit_symbol_table)
                .with_observability(true)
                .compile()
                .expect("fixture compiles")
        };
        let without_symbols = compile(false);
        let with_symbols = compile(true);
        let without = &without_symbols[0];
        let with = &with_symbols[0];

        assert_eq!(without_symbols.len(), with_symbols.len());
        assert_eq!(without.sections.len(), with.sections.len());
        for ((without_name, without_section), (with_name, with_section)) in
            without.sections.iter().zip(with.sections.iter())
        {
            assert_eq!(without_name, with_name);
            assert_eq!(without_section.bytes, with_section.bytes);
            assert!(without_section.symtab.is_empty());
            assert!(with_section.observability.is_some());
        }
        let (_, init) = with
            .sections
            .iter()
            .find(|(name, _)| name.0.as_str() == "init")
            .expect("init section exists");
        assert!(
            init.symtab
                .keys()
                .any(|symbol| matches!(symbol, SymbolId::Embed(_))),
            "symbol table must contain the required runtime embed symbol"
        );
    }

    #[test]
    fn generic_compile_passes_optimization_level_to_backend() {
        let module = module_for_evm(EvmVersion::Osaka);
        let level = Compile::new(module, OptionsBackend)
            .with_opt_level(OptLevel::O2)
            .compile()
            .unwrap();
        assert_eq!(level, OptLevel::O2);
    }

    fn parse_test_module(source: &str) -> Module {
        parse_module(source).expect("fixture parses").module
    }

    fn rt_bytes(arts: &[crate::object::ObjectArtifact]) -> &[u8] {
        &arts[0]
            .sections
            .iter()
            .find(|(name, _)| name.0.as_str() == "runtime")
            .unwrap()
            .1
            .bytes
    }

    fn loop_contract_source(trips: usize, body_muls: usize) -> String {
        let mut extra = String::new();
        let mut prev = "v2".to_string();
        for idx in 0..body_muls {
            let next = format!("v{}", 200 + idx);
            let k = (idx % 13) + 3;
            extra.push_str(&format!("        {next}.i256 = mul {prev} {k}.i256;\n"));
            prev = next;
        }
        format!(
            r#"
target = "evm-ethereum-osaka"

func public %runtime() {{
    block0:
        v0.i256 = evm_calldata_load 0.i256;
        jump block1;

    block1:
        v1.i256 = phi (0.i256 block0) (v4 block1);
        v2.i256 = phi (v0 block0) (v3 block1);
{extra}        v3.i256 = add {prev} v1;
        v4.i256 = add v1 1.i256;
        v5.i1 = lt v4 {trips}.i256;
        br v5 block1 block2;

    block2:
        mstore 0.i256 v3 i256;
        evm_return 0.i256 32.i256;
}}

object @Contract {{
  section runtime {{
    entry %runtime;
  }}
}}
"#
        )
    }

    #[test]
    fn optimize_runs_default_matches_o2_and_scales_across_zero_finite_and_max() {
        use crate::isa::evm::RunsTarget;

        let source = loop_contract_source(16, 4);
        let default_o2 = EvmCompile::new(parse_test_module(&source))
            .with_opt_level(OptLevel::O2)
            .compile()
            .expect("default O2 compiles");
        let explicit_none = EvmCompile::new(parse_test_module(&source))
            .with_opt_level(OptLevel::O2)
            .with_optimize_runs(None)
            .compile()
            .expect("explicit None compiles");
        let os_art = EvmCompile::new(parse_test_module(&source))
            .with_opt_level(OptLevel::Os)
            .compile()
            .expect("Os compiles");
        let runs_zero = EvmCompile::new(parse_test_module(&source))
            .with_opt_level(OptLevel::O2)
            .with_optimize_runs(Some(RunsTarget::Finite(0)))
            .compile()
            .expect("runs=0 compiles");
        let runs_high = EvmCompile::new(parse_test_module(&source))
            .with_opt_level(OptLevel::O2)
            .with_optimize_runs(Some(RunsTarget::Finite(10_000)))
            .compile()
            .expect("runs=10_000 compiles");
        let runs_max = EvmCompile::new(parse_test_module(&source))
            .with_opt_level(OptLevel::O2)
            .with_optimize_runs(Some(RunsTarget::MaxRuntime))
            .compile()
            .expect("runs=max compiles");

        assert_eq!(rt_bytes(&default_o2), rt_bytes(&explicit_none));
        assert!(
            rt_bytes(&runs_zero).len() <= rt_bytes(&os_art).len() + 4,
            "runs=0 must minimize size comparably to -Os (runs0={}, os={})",
            rt_bytes(&runs_zero).len(),
            rt_bytes(&os_art).len()
        );
        assert!(
            rt_bytes(&runs_high).len() > rt_bytes(&runs_zero).len(),
            "runs=10_000 should unroll over runs=0: zero={}, high={}",
            rt_bytes(&runs_zero).len(),
            rt_bytes(&runs_high).len()
        );
        assert!(
            rt_bytes(&runs_max).len() > rt_bytes(&runs_zero).len(),
            "runs=max should unroll over runs=0: zero={}, max={}",
            rt_bytes(&runs_zero).len(),
            rt_bytes(&runs_max).len()
        );
    }

    #[test]
    fn o2_enforces_max_runtime_bytes_via_tier1_backend_recovery() {
        // Multi-case switch + duplicate return payloads: -O2 emits a binary
        // search tree and un-outlined returns; Tier 1 size recovery switches
        // to linear lowering + return outlining to shrink the section.
        let src = r#"
target = "evm-ethereum-osaka"

func public %runtime() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    br_table v0 block9 (1.i256 block1) (2.i256 block2) (3.i256 block3) (4.i256 block4) (5.i256 block5) (6.i256 block6) (7.i256 block7) (8.i256 block8);
block1:
    mstore 0.i256 100.i256 i256;
    mstore 32.i256 101.i256 i256;
    evm_return 0.i256 64.i256;
block2:
    mstore 0.i256 200.i256 i256;
    mstore 32.i256 201.i256 i256;
    evm_return 0.i256 64.i256;
block3:
    mstore 0.i256 300.i256 i256;
    mstore 32.i256 301.i256 i256;
    evm_return 0.i256 64.i256;
block4:
    mstore 0.i256 400.i256 i256;
    mstore 32.i256 401.i256 i256;
    evm_return 0.i256 64.i256;
block5:
    mstore 0.i256 500.i256 i256;
    mstore 32.i256 501.i256 i256;
    evm_return 0.i256 64.i256;
block6:
    mstore 0.i256 600.i256 i256;
    mstore 32.i256 601.i256 i256;
    evm_return 0.i256 64.i256;
block7:
    mstore 0.i256 700.i256 i256;
    mstore 32.i256 701.i256 i256;
    evm_return 0.i256 64.i256;
block8:
    mstore 0.i256 800.i256 i256;
    mstore 32.i256 801.i256 i256;
    evm_return 0.i256 64.i256;
block9:
    evm_revert 0.i256 0.i256;
}

object @Contract {
  section runtime {
    entry %runtime;
  }
}
"#;
        let uncapped = EvmCompile::new(parse_test_module(src))
            .with_opt_level(OptLevel::O2)
            .with_max_runtime_bytes(None)
            .compile()
            .expect("uncapped O2 compiles");
        let uncapped_len = rt_bytes(&uncapped).len();

        // Force Tier 1 recovery by setting a tight runtime cap below uncapped_len.
        let capped = EvmCompile::new(parse_test_module(src))
            .with_opt_level(OptLevel::O2)
            .with_max_runtime_bytes(Some(uncapped_len - 1))
            .compile()
            .expect("capped O2 compiles");
        let capped_len = rt_bytes(&capped).len();

        assert!(
            capped_len < uncapped_len,
            "Tier 1 backend recovery should shrink overflowing -O2 section (uncapped={uncapped_len} B, capped={capped_len} B)"
        );
    }

    #[test]
    fn max_runtime_enforces_eip170_proactively_and_via_tier2_pre_growth_retry() {
        use crate::isa::evm::{EIP170_RUNTIME_LIMIT, RunsTarget};

        let mut medium_ops = String::new();
        let mut mprev = "v11".to_string();
        for idx in 0..4 {
            let off = (idx % 2) * 32;
            let next = format!("v{}", 100 + idx);
            medium_ops.push_str(&format!(
                "        mstore {off}.i256 {mprev} i256;\n        {next}.i256 = evm_keccak256 0.i256 64.i256;\n"
            ));
            mprev = next;
        }
        let mut huge_ops = String::new();
        let mut hprev = "v21".to_string();
        for idx in 0..22 {
            let off = (idx % 2) * 32;
            let next = format!("v{}", 300 + idx);
            huge_ops.push_str(&format!(
                "        mstore {off}.i256 {hprev} i256;\n        {next}.i256 = evm_keccak256 0.i256 64.i256;\n"
            ));
            hprev = next;
        }
        let source = format!(
            r#"
target = "evm-ethereum-osaka"

func public %runtime() {{
    block0:
        v0.i256 = evm_calldata_load 0.i256;
        jump block1;

    block1:
        v10.i256 = phi (0.i256 block0) (v13 block1);
        v11.i256 = phi (v0 block0) (v12 block1);
{medium_ops}        v12.i256 = add {mprev} v10;
        v13.i256 = add v10 1.i256;
        v14.i1 = lt v13 32.i256;
        br v14 block1 block2;

    block2:
        v20.i256 = phi (0.i256 block1) (v23 block2);
        v21.i256 = phi (v12 block1) (v22 block2);
{huge_ops}        v22.i256 = xor {hprev} v20;
        v23.i256 = add v20 1.i256;
        v24.i1 = lt v23 180.i256;
        br v24 block2 block3;

    block3:
        mstore 0.i256 v22 i256;
        evm_return 0.i256 32.i256;
}}

object @Contract {{
  section runtime {{
    entry %runtime;
  }}
}}
"#
        );

        let baseline = EvmCompile::new(parse_test_module(&source))
            .with_opt_level(OptLevel::O1)
            .with_optimize_runs(Some(RunsTarget::Finite(0)))
            .compile()
            .expect("runs=0 baseline compiles");
        let baseline_len = rt_bytes(&baseline).len();

        let proactive = EvmCompile::new(parse_test_module(&source))
            .with_opt_level(OptLevel::O1)
            .with_optimize_runs(Some(RunsTarget::MaxRuntime))
            .compile()
            .expect("proactive runs=max compiles");
        let proactive_len = rt_bytes(&proactive).len();
        assert!(
            proactive_len <= EIP170_RUNTIME_LIMIT,
            "proactive EIP-170 cap exceeded: {proactive_len} > {EIP170_RUNTIME_LIMIT}"
        );
        assert!(
            proactive_len > baseline_len + 500,
            "smaller profitable loop should still unroll under EIP-170 cap (baseline={baseline_len} B, proactive={proactive_len} B)"
        );

        // Force an oversized initial IR budget (80 KB) so attempt 0 overflows
        // EIP-170 and exercises Tier 2 pre-growth calibrated retry.
        let mut hook_calls = 0usize;
        let mut compile = Compile::new(
            parse_test_module(&source),
            EvmCompiler::default()
                .with_optimize_runs(Some(RunsTarget::MaxRuntime))
                .with_test_initial_runtime_budget(80_000),
        )
        .with_opt_level(OptLevel::O1);
        let retried = compile
            .compile_with_post_opt(|_| {
                hook_calls += 1;
            })
            .expect("Tier 2 retry compiles");
        let retried_len = rt_bytes(&retried).len();
        assert!(
            hook_calls >= 2,
            "expected post-opt hook to run on initial attempt and Tier 2 retry, got {hook_calls}"
        );
        assert!(
            retried_len <= EIP170_RUNTIME_LIMIT,
            "Tier 2 retry failed to enforce EIP-170 cap: {retried_len} > {EIP170_RUNTIME_LIMIT}"
        );
        assert!(
            retried_len > baseline_len + 500,
            "Tier 2 retry should preserve smaller profitable loop (baseline={baseline_len} B, retried={retried_len} B)"
        );
    }

    #[test]
    fn bounded_ladder_enforces_eip170_proactively_and_via_tier2_pre_growth_retry() {
        use crate::isa::evm::{EIP170_RUNTIME_LIMIT, RunsTarget};

        // Small bounded loop (`end = 15`, 1 keccak per step) plus a huge bounded loop
        // (`end = 16`, many keccaks per step) whose 16x ladder overflows EIP-170.
        // Tier 2 pre-growth retry must retract the oversized bounded ladder while keeping
        // the smaller profitable bounded ladder and fitting under EIP-170.
        let mut huge_ops = String::new();
        let mut hprev = "v21".to_string();
        for idx in 0..320 {
            let off = (idx % 2) * 32;
            let next = format!("v{}", 300 + idx);
            huge_ops.push_str(&format!(
                "        mstore {off}.i256 {hprev} i256;\n        {next}.i256 = evm_keccak256 0.i256 64.i256;\n"
            ));
            hprev = next;
        }
        let source = format!(
            r#"
target = "evm-ethereum-osaka"

func public %runtime() {{
    block0:
        v0.i256 = evm_calldata_load 0.i256;
        v1.i256 = evm_calldata_load 32.i256;
        v2.i256 = shr 252.i256 v0;
        v3.i1 = lt v2 15.i256;
        br v3 block1 block4;

    block1:
        evm_mstore8 35.i256 0.i8;
        jump block2;

    block2:
        v10.i256 = phi (v2 block1) (v13 block3);
        v11.i256 = phi (v1 block1) (v12 block3);
        v15.i8 = trunc v10 i8;
        evm_mstore8 39.i256 v15;
        mstore 64.i256 v11 i256;
        v12.i256 = evm_keccak256 0.i256 96.i256;
        v13.i256 = add v10 1.i256;
        v14.i1 = lt v13 15.i256;
        br v14 block3 block4;

    block3:
        jump block2;

    block4:
        v16.i256 = phi (v1 block0) (v12 block2);
        v18.i256 = shr 251.i256 v0;
        v17.i1 = lt v18 16.i256;
        br v17 block5 block8;

    block5:
        evm_mstore8 35.i256 1.i8;
        jump block6;

    block6:
        v20.i256 = phi (v18 block5) (v23 block7);
        v21.i256 = phi (v16 block5) (v22 block7);
{huge_ops}        v22.i256 = xor {hprev} v20;
        v23.i256 = add v20 1.i256;
        v24.i1 = lt v23 16.i256;
        br v24 block7 block8;

    block7:
        jump block6;

    block8:
        v25.i256 = phi (v16 block4) (v22 block6);
        mstore 0.i256 v25 i256;
        evm_return 0.i256 32.i256;
}}

object @Contract {{
  section runtime {{
    entry %runtime;
  }}
}}
"#
        );

        let baseline = EvmCompile::new(parse_test_module(&source))
            .with_opt_level(OptLevel::O1)
            .with_optimize_runs(Some(RunsTarget::Finite(0)))
            .compile()
            .expect("runs=0 baseline compiles");
        let baseline_len = rt_bytes(&baseline).len();

        let proactive = EvmCompile::new(parse_test_module(&source))
            .with_opt_level(OptLevel::O1)
            .with_optimize_runs(Some(RunsTarget::MaxRuntime))
            .compile()
            .expect("proactive runs=max compiles");
        let proactive_len = rt_bytes(&proactive).len();
        assert!(
            proactive_len <= EIP170_RUNTIME_LIMIT,
            "proactive EIP-170 cap exceeded: {proactive_len} > {EIP170_RUNTIME_LIMIT}"
        );
        assert!(
            proactive_len > baseline_len + 100,
            "smaller profitable bounded ladder should still unroll under EIP-170 cap (baseline={baseline_len} B, proactive={proactive_len} B)"
        );

        // Force an oversized initial IR budget (80 KB) so attempt 0 overflows EIP-170
        // and exercises Tier 2 pre-growth retry retracting the oversized bounded ladder.
        let mut hook_calls = 0usize;
        let mut compile = Compile::new(
            parse_test_module(&source),
            EvmCompiler::default()
                .with_optimize_runs(Some(RunsTarget::MaxRuntime))
                .with_test_initial_runtime_budget(80_000),
        )
        .with_opt_level(OptLevel::O1);
        let retried = compile
            .compile_with_post_opt(|_| {
                hook_calls += 1;
            })
            .expect("Tier 2 retry compiles");
        let retried_len = rt_bytes(&retried).len();
        assert!(
            hook_calls >= 2,
            "expected post-opt hook on initial attempt and Tier 2 retry, got {hook_calls}"
        );
        assert!(
            retried_len <= EIP170_RUNTIME_LIMIT,
            "Tier 2 retry failed to enforce EIP-170 cap: {retried_len} > {EIP170_RUNTIME_LIMIT}"
        );
        assert!(
            retried_len > baseline_len + 100,
            "Tier 2 retry should preserve smaller profitable bounded ladder (baseline={baseline_len} B, retried={retried_len} B)"
        );
    }

    #[test]
    fn const_loop_callee_specialization_checks_loop_control_dependence() {
        use crate::isa::evm::RunsTarget;

        // Constant argument `v1` is only XORed inside the loop; the loop bound
        // `v2` is dynamic -> must NOT waive loop_penalty.
        let unrelated_const_src = r#"
target = "evm-ethereum-osaka"

func private %helper(v0.i256, v1.i256, v2.i256) -> i256 {
block0:
    jump block1;
block1:
    v3.i256 = phi (0.i256 block0) (v7 block1);
    v4.i256 = phi (v0 block0) (v6 block1);
    mstore 0.i256 v4 i256;
    v5.i256 = evm_keccak256 0.i256 32.i256;
    v6.i256 = xor v5 v1;
    v7.i256 = add v3 1.i256;
    v8.i1 = lt v7 v2;
    br v8 block1 block2;
block2:
    return v6;
}

func public %runtime() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = evm_calldata_load 32.i256;
    v2.i256 = call %helper v0 3.i256 v1;
    v3.i256 = call %helper v2 5.i256 v1;
    v4.i256 = call %helper v3 7.i256 v1;
    mstore 0.i256 v4 i256;
    evm_return 0.i256 32.i256;
}

object @Contract {
  section runtime {
    entry %runtime;
  }
}
"#;
        let mut unrelated = EvmCompile::new(parse_test_module(unrelated_const_src))
            .with_opt_level(OptLevel::O2)
            .with_optimize_runs(Some(RunsTarget::Finite(10_000)));
        unrelated.optimize();
        assert_eq!(
            unrelated.module().funcs().len(),
            2,
            "unrelated constant XOR salt must not trigger loop callee specialization"
        );

        // Constant argument `v2` IS the loop bound -> SHOULD waive loop_penalty
        // so the helper is inlined and its constant-trip loops unroll.
        let bound_const_src = r#"
target = "evm-ethereum-osaka"

func private %helper(v0.i256, v1.i256, v2.i256) -> i256 {
block0:
    jump block1;
block1:
    v3.i256 = phi (0.i256 block0) (v7 block1);
    v4.i256 = phi (v0 block0) (v6 block1);
    mstore 0.i256 v4 i256;
    v5.i256 = evm_keccak256 0.i256 32.i256;
    v6.i256 = xor v5 v1;
    v7.i256 = add v3 1.i256;
    v8.i1 = lt v7 v2;
    br v8 block1 block2;
block2:
    return v6;
}

func public %runtime() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = evm_calldata_load 32.i256;
    v2.i256 = call %helper v0 v1 4.i256;
    v3.i256 = call %helper v2 v1 4.i256;
    mstore 0.i256 v3 i256;
    evm_return 0.i256 32.i256;
}

object @Contract {
  section runtime {
    entry %runtime;
  }
}
"#;
        let mut bound = EvmCompile::new(parse_test_module(bound_const_src))
            .with_opt_level(OptLevel::O2)
            .with_optimize_runs(Some(RunsTarget::Finite(10_000)));
        bound.optimize();
        assert_eq!(
            bound.module().funcs().len(),
            1,
            "constant loop bound must specialize and inline private looped helper"
        );
    }

    #[test]
    fn size_retry_skips_tier2_when_no_loops_unrolled() {
        use crate::{
            backend::SizeRetryAction,
            isa::evm::{EIP170_RUNTIME_LIMIT, RunsTarget},
            optim::pipeline::PipelineRunReport,
        };

        let src = r#"
target = "evm-ethereum-osaka"

func public %runtime() {
block0:
    evm_return 0.i256 0.i256;
}

object @Contract {
  section runtime {
    entry %runtime;
  }
}
"#;
        let module = parse_test_module(src);
        let mut arts = EvmCompile::new(parse_test_module(src))
            .with_opt_level(OptLevel::O1)
            .compile()
            .expect("compiles");
        arts[0].sections[0].bytes = vec![0u8; EIP170_RUNTIME_LIMIT + 500];

        let compiler = EvmCompiler::default().with_optimize_runs(Some(RunsTarget::Finite(200)));
        let opts = BackendOptions {
            opt_level: OptLevel::O2,
        };
        let budget = crate::optim::loop_unroll::RuntimeSizeBudget::uniform(23_000);
        let report = PipelineRunReport {
            unrolled_loops: 0,
            max_section_est_bytes: 25_000,
            section_stats: Default::default(),
        };
        assert_eq!(
            compiler.next_size_retry_after_compile(
                &module,
                &arts,
                &crate::backend::SizeRetryContext {
                    options: &opts,
                    current_budget: &budget,
                    report: &report,
                    tier2_attempts: 0,
                    tier1_ran: true,
                },
            ),
            Some(SizeRetryAction::FullSizeFallback),
            "when unrolled_loops == 0 and Tier 1 already ran, recovery must skip Tier 2 and go straight to Tier 3"
        );
        assert_eq!(
            compiler.next_size_retry_after_compile(
                &module,
                &arts,
                &crate::backend::SizeRetryContext {
                    options: &opts,
                    current_budget: &budget,
                    report: &report,
                    tier2_attempts: 0,
                    tier1_ran: false,
                },
            ),
            Some(SizeRetryAction::BackendSizeRecovery),
            "when unrolled_loops == 0 and Tier 1 has not run yet, run Tier 1 before Tier 3"
        );
    }

    #[test]
    fn o0_disables_runtime_byte_cap_and_tier1_recovery() {
        use crate::isa::evm::RunsTarget;

        let compiler = EvmCompiler::default()
            .with_optimize_runs(Some(RunsTarget::Finite(200)))
            .with_max_runtime_bytes(Some(10));
        assert_eq!(compiler.effective_max_runtime_bytes(OptLevel::O0), None);
        assert_eq!(compiler.effective_max_runtime_bytes(OptLevel::O2), Some(10));
    }

    #[test]
    fn with_optimize_runs_preserves_custom_policy_cap() {
        use crate::isa::evm::{EvmCostPolicy, RunsTarget};

        let compiler = EvmCompiler::default()
            .with_cost_policy(Some(
                EvmCostPolicy::for_runs(200).with_max_runtime_bytes(Some(16_000)),
            ))
            .with_optimize_runs(Some(RunsTarget::MaxRuntime));
        assert_eq!(
            compiler.cost_policy(),
            Some(EvmCostPolicy::max_runtime().with_max_runtime_bytes(Some(16_000)))
        );
    }

    #[test]
    fn per_section_tier2_calibration_only_tightens_overflowing_section() {
        use rustc_hash::FxHashMap;

        use crate::{
            backend::SizeRetryAction,
            isa::evm::{EIP170_RUNTIME_LIMIT, RunsTarget},
            optim::{
                loop_unroll::{RuntimeSizeBudget, SectionUnrollStats},
                pipeline::PipelineRunReport,
            },
        };

        let src = r#"
target = "evm-ethereum-osaka"

func public %rt_a() {
block0:
    evm_return 0.i256 0.i256;
}

func public %rt_b() {
block0:
    evm_return 0.i256 0.i256;
}

object @ContractA {
  section runtime {
    entry %rt_a;
  }
}

object @ContractB {
  section runtime {
    entry %rt_b;
  }
}
"#;
        let module = parse_test_module(src);
        let mut arts = EvmCompile::new(parse_test_module(src))
            .with_opt_level(OptLevel::O1)
            .compile()
            .expect("compiles");
        for art in &mut arts {
            if art.object.0.as_str() == "ContractA" {
                art.sections[0].bytes = vec![0u8; EIP170_RUNTIME_LIMIT + 2_000];
            } else {
                art.sections[0].bytes = vec![0u8; 4_000];
            }
        }

        let mut section_stats = FxHashMap::default();
        section_stats.insert(
            "ContractA.runtime".to_string(),
            SectionUnrollStats {
                est_bytes: 23_000,
                unrolled_loops: 2,
            },
        );
        section_stats.insert(
            "ContractB.runtime".to_string(),
            SectionUnrollStats {
                est_bytes: 4_000,
                unrolled_loops: 1,
            },
        );
        let report = PipelineRunReport {
            unrolled_loops: 3,
            max_section_est_bytes: 23_000,
            section_stats,
        };
        let compiler = EvmCompiler::default().with_optimize_runs(Some(RunsTarget::MaxRuntime));
        let opts = BackendOptions {
            opt_level: OptLevel::O2,
        };
        let budget = RuntimeSizeBudget::uniform(23_552);
        let action = compiler.next_size_retry_after_compile(
            &module,
            &arts,
            &crate::backend::SizeRetryContext {
                options: &opts,
                current_budget: &budget,
                report: &report,
                tier2_attempts: 0,
                tier1_ran: false,
            },
        );
        let Some(SizeRetryAction::TightenGrowth { next_budget }) = action else {
            panic!("expected TightenGrowth, got {action:?}");
        };
        assert!(
            next_budget.budget_for("ContractA.runtime") < 23_552,
            "overflowing section ContractA.runtime must be tightened"
        );
        assert_eq!(
            next_budget.budget_for("ContractB.runtime"),
            23_552,
            "healthy section ContractB.runtime must keep its full budget"
        );
    }

    #[test]
    fn stamped_provenance_is_preserved_across_compile_and_compile_with_post_opt() {
        use crate::isa::evm::RunsTarget;

        let mut src = String::from("target = \"evm-ethereum-osaka\"\n\n");
        src.push_str(
            r#"func public %runtime() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    jump block1;
block1:
    v1.i256 = phi (0.i256 block0) (v5 block1);
    v2.i256 = phi (v0 block0) (v4 block1);
    mstore 0.i256 v2 i256;
    v3.i256 = evm_keccak256 0.i256 32.i256;
    v4.i256 = xor v3 v1;
    v5.i256 = add v1 1.i256;
    v6.i1 = lt v5 20.i256;
    br v6 block1 block2;
block2:
    mstore 0.i256 v4 i256;
    evm_return 0.i256 32.i256;
}

object @Contract {
  section runtime {
    entry %runtime;
  }
}
"#,
        );

        let has_any_provenance = |arts: &[crate::object::ObjectArtifact], prefix: &str| -> bool {
            let obs = arts[0].sections[0]
                .observability
                .as_ref()
                .expect("observability present");
            obs.pc_map.iter().any(|entry| {
                entry
                    .attribution
                    .post_opt_provenance()
                    .is_some_and(|p| p.starts_with(prefix))
            })
        };

        // 1. Documented flow: optimize() -> stamp_all_post_opt_provenance() -> compile().
        //    Even with a tiny cap that would trigger a Tier 2/3 retry, compile() must NOT
        //    replace the stamped module and drop provenance.
        let mut direct = Compile::new(
            parse_test_module(&src),
            EvmCompiler::default()
                .with_observability(true)
                .with_optimize_runs(Some(RunsTarget::MaxRuntime))
                .with_max_runtime_bytes(Some(64))
                .with_test_initial_runtime_budget(80_000),
        )
        .with_opt_level(OptLevel::O1);
        direct.optimize();
        direct.stamp_all_post_opt_provenance(|f, inst| {
            Some(format!("stamped:{}:{}", f.as_u32(), inst.raw().0))
        });
        let direct_arts = direct.compile().expect("compiles");
        assert!(
            has_any_provenance(&direct_arts, "stamped:"),
            "compile() must not silently drop stamped provenance on overflow"
        );

        // 2. Hooked flow: compile_with_post_opt re-stamps on every retry, so
        //    Tier 2/3 runs AND provenance stays intact in the final observability.
        let mut hook_calls = 0usize;
        let mut hooked = Compile::new(
            parse_test_module(&src),
            EvmCompiler::default()
                .with_observability(true)
                .with_optimize_runs(Some(RunsTarget::MaxRuntime))
                .with_max_runtime_bytes(Some(64))
                .with_test_initial_runtime_budget(80_000),
        )
        .with_opt_level(OptLevel::O1);
        let hooked_arts = hooked
            .compile_with_post_opt(|c| {
                hook_calls += 1;
                c.stamp_all_post_opt_provenance(|f, inst| {
                    Some(format!("hooked:{}:{}", f.as_u32(), inst.raw().0))
                });
            })
            .expect("compiles");
        assert!(
            hook_calls >= 2,
            "expected retry hook calls, got {hook_calls}"
        );
        assert!(
            has_any_provenance(&hooked_arts, "hooked:"),
            "compile_with_post_opt() must retain re-stamped provenance after retry"
        );

        // 3. Repeated compile_with_post_opt() calls must preserve retry snapshots
        //    so recovery still succeeds identically on subsequent compilations.
        let second_arts = hooked
            .compile_with_post_opt(|c| {
                c.stamp_all_post_opt_provenance(|f, inst| {
                    Some(format!("second:{}:{}", f.as_u32(), inst.raw().0))
                });
            })
            .expect("second compile_with_post_opt succeeds");
        assert!(
            has_any_provenance(&second_arts, "second:"),
            "repeated compile_with_post_opt() must preserve recovery state and provenance"
        );
    }

    /// Decode EVM bytecode opcodes while skipping `PUSH1..=PUSH32` immediate
    /// payloads so opcode counts never misread immediate data as instructions.
    fn decode_evm_opcodes(bytes: &[u8]) -> Vec<u8> {
        let mut ops = Vec::new();
        let mut pc = 0usize;
        while pc < bytes.len() {
            let op = bytes[pc];
            ops.push(op);
            pc += 1;
            if (0x60..=0x7f).contains(&op) {
                let imm_len = usize::from(op - 0x5f);
                pc = pc.saturating_add(imm_len);
            }
        }
        ops
    }

    fn count_evm_opcode(bytes: &[u8], opcode: u8) -> usize {
        decode_evm_opcodes(bytes)
            .into_iter()
            .filter(|&op| op == opcode)
            .count()
    }

    fn shifted_i256_literal(tag: u16) -> String {
        // Positive 256-bit constant `(0x4100 + tag) << 240`: plain encoding is
        // PUSH32 (33 bytes), while Balanced/Size encodes `PUSH2; PUSH1 240; SHL`
        // (6 bytes, saving 27 bytes each).
        format!("0x{:04x}{}.i256", 0x4100u16 + tag, "00".repeat(30))
    }

    /// Switch-free contract combining many distinct shift-compressible
    /// constants with repeated non-trap `keccak256` tails across independent
    /// branches, plus `init`, an unrelated `@Sibling.runtime`, and an embedded
    /// runtime payload section.
    fn speed_recovery_fixture_source() -> String {
        use std::fmt::Write as _;

        let mut src = String::from("target = \"evm-ethereum-osaka\"\n\n");

        // Primary runtime: 6 independent conditional branches (no switch /
        // br_table), each loading a distinct shift-compressible constant and
        // finishing with an identical two-hash tail before jumping to block_join.
        src.push_str("func public %runtime() {\nblock0:\n");
        src.push_str("    v0.i256 = evm_calldata_load 0.i256;\n");
        src.push_str("    v1.i256 = evm_calldata_load 32.i256;\n");
        src.push_str("    jump block1;\n");

        let branches = 6usize;
        for i in 0..branches {
            let test_blk = 1 + i * 2;
            let leaf_blk = 2 + i * 2;
            let next_blk = if i + 1 < branches {
                1 + (i + 1) * 2
            } else {
                2 + branches * 2
            };
            let cd_off = 64 + i * 32;
            let c_a = shifted_i256_literal((i * 2 + 1) as u16);
            let c_b = shifted_i256_literal((i * 2 + 2) as u16);
            let _ = writeln!(
                src,
                "block{test_blk}:\n\
                 \x20\x20\x20\x20v{cd}.i256 = evm_calldata_load {cd_off}.i256;\n\
                 \x20\x20\x20\x20v{cond}.i1 = is_zero v{cd};\n\
                 \x20\x20\x20\x20br v{cond} block{leaf_blk} block{next_blk};\n\
                 block{leaf_blk}:\n\
                 \x20\x20\x20\x20v{x1}.i256 = xor v0 {c_a};\n\
                 \x20\x20\x20\x20v{x2}.i256 = add v{x1} {c_b};\n\
                 \x20\x20\x20\x20mstore 0.i256 v{x2} i256;\n\
                 \x20\x20\x20\x20mstore 32.i256 v1 i256;\n\
                 \x20\x20\x20\x20v{h1}.i256 = evm_keccak256 0.i256 64.i256;\n\
                 \x20\x20\x20\x20mstore 0.i256 v{h1} i256;\n\
                 \x20\x20\x20\x20v{h2}.i256 = evm_keccak256 0.i256 64.i256;\n\
                 \x20\x20\x20\x20jump block99;",
                cd = 100 + i * 10,
                cond = 101 + i * 10,
                x1 = 102 + i * 10,
                x2 = 103 + i * 10,
                h1 = 104 + i * 10,
                h2 = 105 + i * 10,
            );
        }

        let fallthrough_blk = 2 + branches * 2;
        let c_default = shifted_i256_literal(50);
        let _ = writeln!(
            src,
            "block{fallthrough_blk}:\n\
             \x20\x20\x20\x20v290.i256 = xor v0 {c_default};\n\
             \x20\x20\x20\x20mstore 0.i256 v290 i256;\n\
             \x20\x20\x20\x20mstore 32.i256 v1 i256;\n\
             \x20\x20\x20\x20v291.i256 = evm_keccak256 0.i256 64.i256;\n\
             \x20\x20\x20\x20mstore 0.i256 v291 i256;\n\
             \x20\x20\x20\x20v292.i256 = evm_keccak256 0.i256 64.i256;\n\
             \x20\x20\x20\x20jump block99;"
        );

        let mut phi_args = String::new();
        for i in 0..branches {
            let leaf_blk = 2 + i * 2;
            let h2 = 105 + i * 10;
            let _ = write!(phi_args, " (v{h2} block{leaf_blk})");
        }
        let _ = write!(phi_args, " (v292 block{fallthrough_blk})");

        src.push_str("block99:\n");
        let _ = writeln!(src, "    v300.i256 = phi{phi_args};");
        let mut acc = "v300".to_string();
        for k in 0..10usize {
            let next = format!("v{}", 310 + k);
            let lit = shifted_i256_literal(60 + k as u16);
            let op = if k % 2 == 0 { "xor" } else { "add" };
            let _ = writeln!(src, "    {next}.i256 = {op} {acc} {lit};");
            acc = next;
        }
        let _ = writeln!(
            src,
            "    mstore 0.i256 {acc} i256;\n\
             \x20\x20\x20\x20evm_return 0.i256 32.i256;\n\
             }}\n"
        );

        // Init section with its own shift-compressible constants + embedded runtime.
        let init_c0 = shifted_i256_literal(100);
        let init_c1 = shifted_i256_literal(101);
        let _ = writeln!(
            src,
            "func public %init() {{\n\
             block0:\n\
             \x20\x20\x20\x20v0.i256 = sym_addr &runtime;\n\
             \x20\x20\x20\x20v1.i256 = sym_size &runtime;\n\
             \x20\x20\x20\x20v2.i256 = xor v0 {init_c0};\n\
             \x20\x20\x20\x20v3.i256 = add v2 {init_c1};\n\
             \x20\x20\x20\x20mstore 0.i256 v3 i256;\n\
             \x20\x20\x20\x20evm_code_copy 0.i256 v0 v1;\n\
             \x20\x20\x20\x20evm_return 0.i256 v1;\n\
             }}\n"
        );

        // Unrelated small sibling runtime with a couple shift-compressible constants.
        let sib_c0 = shifted_i256_literal(120);
        let sib_c1 = shifted_i256_literal(121);
        let _ = writeln!(
            src,
            "func public %sibling_rt() {{\n\
             block0:\n\
             \x20\x20\x20\x20v0.i256 = evm_calldata_load 0.i256;\n\
             \x20\x20\x20\x20v1.i256 = xor v0 {sib_c0};\n\
             \x20\x20\x20\x20v2.i256 = add v1 {sib_c1};\n\
             \x20\x20\x20\x20mstore 0.i256 v2 i256;\n\
             \x20\x20\x20\x20evm_return 0.i256 32.i256;\n\
             }}\n"
        );

        // Embedded payload section (named `payload`, embedded by `@EmbedHost.init`).
        src.push_str("func public %payload_entry() {\nblock0:\n");
        src.push_str("    v0.i256 = evm_calldata_load 0.i256;\n");
        let mut pacc = "v0".to_string();
        for k in 0..24usize {
            let next = format!("v{}", 400 + k);
            let lit = shifted_i256_literal(140 + k as u16);
            let op = if k % 2 == 0 { "xor" } else { "add" };
            let _ = writeln!(src, "    {next}.i256 = {op} {pacc} {lit};");
            pacc = next;
        }
        let _ = writeln!(
            src,
            "    mstore 0.i256 {pacc} i256;\n\
             \x20\x20\x20\x20evm_return 0.i256 32.i256;\n\
             }}\n"
        );

        let _ = writeln!(
            src,
            "func public %embed_init() {{\n\
             block0:\n\
             \x20\x20\x20\x20v0.i256 = sym_addr &payload;\n\
             \x20\x20\x20\x20v1.i256 = sym_size &payload;\n\
             \x20\x20\x20\x20evm_code_copy 0.i256 v0 v1;\n\
             \x20\x20\x20\x20evm_return 0.i256 v1;\n\
             }}\n"
        );

        src.push_str(
            r#"object @Contract {
  section init {
    entry %init;
    embed .runtime as &runtime;
  }
  section runtime {
    entry %runtime;
  }
}

object @Sibling {
  section runtime {
    entry %sibling_rt;
  }
}

object @EmbedHost {
  section init {
    entry %embed_init;
    embed .payload as &payload;
  }
  section payload {
    entry %payload_entry;
  }
}
"#,
        );
        src
    }

    fn section_artifact<'a>(
        arts: &'a [crate::object::ObjectArtifact],
        object: &str,
        section: &str,
    ) -> &'a crate::object::SectionArtifact {
        arts.iter()
            .find(|obj| obj.object.0.as_str() == object)
            .unwrap_or_else(|| panic!("missing object {object}"))
            .sections
            .iter()
            .find(|(name, _)| name.0.as_str() == section)
            .unwrap_or_else(|| panic!("missing section {object}.{section}"))
            .1
    }

    #[test]
    fn high_runs_overflow_recovers_via_compact_speed_backend_before_size_recovery() {
        use crate::isa::evm::RunsTarget;

        const OP_KECCAK256: u8 = 0x20;
        const OP_PUSH32: u8 = 0x7f;

        let src = speed_recovery_fixture_source();
        let compile =
            |opt: OptLevel, runs: Option<RunsTarget>, cap: Option<usize>, with_meta: bool| {
                let mut c = EvmCompile::new(parse_test_module(&src))
                    .with_opt_level(opt)
                    .with_optimize_runs(runs)
                    .with_max_runtime_bytes(cap);
                if with_meta {
                    c = c
                        .with_symbol_table(true)
                        .with_observability(true)
                        .with_lowering_record(true)
                        .with_geas(true);
                }
                c.compile().expect("fixture compiles")
            };

        // Baselines: default O2 (Balanced immediates, Speed cleanup), runs=0,
        // and uncapped high-runs (PUSH32 immediates, Speed cleanup).
        let default_o2 = compile(OptLevel::O2, None, None, false);
        let runs_zero = compile(OptLevel::O2, Some(RunsTarget::Finite(0)), None, false);
        let uncapped_1m = compile(
            OptLevel::O2,
            Some(RunsTarget::Finite(1_000_000)),
            None,
            false,
        );
        let uncapped_max = compile(OptLevel::O2, Some(RunsTarget::MaxRuntime), None, false);

        let default_rt = &section_artifact(&default_o2, "Contract", "runtime").bytes;
        let zero_rt = &section_artifact(&runs_zero, "Contract", "runtime").bytes;
        let uncapped_1m_rt = &section_artifact(&uncapped_1m, "Contract", "runtime").bytes;
        let uncapped_max_rt = &section_artifact(&uncapped_max, "Contract", "runtime").bytes;

        let default_keccaks = count_evm_opcode(default_rt, OP_KECCAK256);
        let zero_keccaks = count_evm_opcode(zero_rt, OP_KECCAK256);
        let uncapped_1m_push32 = count_evm_opcode(uncapped_1m_rt, OP_PUSH32);
        let default_push32 = count_evm_opcode(default_rt, OP_PUSH32);

        // Sanity-check the fixture separates all three regimes without switches:
        // size-mode (common-tail outlining) < default O2 (compact literals, direct tails)
        // < uncapped high-runs (PUSH32 literals, direct tails).
        assert!(
            zero_rt.len() < default_rt.len(),
            "runs=0 ({}) must be smaller than default O2 ({})",
            zero_rt.len(),
            default_rt.len()
        );
        assert!(
            default_rt.len() + 200 < uncapped_1m_rt.len(),
            "uncapped 1M ({}) must significantly exceed default O2 ({}) via PUSH32 immediates",
            uncapped_1m_rt.len(),
            default_rt.len()
        );
        assert_eq!(
            uncapped_1m_rt.len(),
            uncapped_max_rt.len(),
            "uncapped 1M and MaxRuntime should emit identical bytecode on this fixture"
        );
        assert!(
            uncapped_1m_push32 > default_push32 + 10,
            "uncapped 1M should emit PUSH32 for shift-compressible literals (1M={uncapped_1m_push32}, default={default_push32})"
        );
        assert!(
            zero_keccaks < default_keccaks,
            "runs=0 should outline repeated hash tails (runs=0 keccaks={zero_keccaks}, default={default_keccaks})"
        );

        // Calibrate cap strictly between the balanced speed size and uncapped
        // high-runs size, and above `@Sibling.runtime`'s uncapped 1M size.
        let sibling_uncapped_1m = &section_artifact(&uncapped_1m, "Sibling", "runtime").bytes;
        let cap = default_rt.len() + 32;
        assert!(cap < uncapped_1m_rt.len());
        assert!(
            sibling_uncapped_1m.len() <= cap,
            "sibling runtime ({}) must fit under calibrated cap ({cap})",
            sibling_uncapped_1m.len()
        );

        // 1. Finite(1_000_000) and MaxRuntime with calibrated cap recover via
        //    for_speed_recovery(): fit under cap, switch PUSH32 -> SHL, and
        //    preserve all direct KECCAK256 tails (no common-tail outlining).
        for target in [RunsTarget::Finite(1_000_000), RunsTarget::MaxRuntime] {
            let capped = compile(OptLevel::O2, Some(target), Some(cap), false);
            let capped_meta = compile(OptLevel::O2, Some(target), Some(cap), true);

            let rt = section_artifact(&capped, "Contract", "runtime");
            let rt_meta = section_artifact(&capped_meta, "Contract", "runtime");
            assert_eq!(
                rt.bytes, rt_meta.bytes,
                "lowering/observability/symtab/geas must not change speed-recovered bytes for {target}"
            );
            assert!(
                rt.bytes.len() <= cap,
                "speed recovery for {target} must fit cap ({} > {cap})",
                rt.bytes.len()
            );
            assert_eq!(
                rt.bytes.as_slice(),
                default_rt.as_slice(),
                "speed recovery for {target} should match default O2 speed bytecode"
            );
            assert_eq!(
                count_evm_opcode(&rt.bytes, OP_KECCAK256),
                default_keccaks,
                "speed recovery for {target} must preserve all direct hash tails without outlining"
            );
            assert_eq!(
                count_evm_opcode(&rt.bytes, OP_PUSH32),
                default_push32,
                "speed recovery for {target} should compact shift-compressible PUSH32 immediates"
            );

            // Winning artifact metadata must all match the winning speed-recovered bytes.
            let obs = rt_meta
                .observability
                .as_ref()
                .expect("observability present");
            assert_eq!(obs.section_bytes as usize, rt_meta.bytes.len());
            assert!(rt_meta.lowering.is_some(), "lowering record present");
            assert!(rt_meta.geas.is_some(), "geas source present");
            assert!(!rt_meta.symtab.is_empty(), "symtab present");

            // Unrelated sibling runtime fits under cap -> must stay at uncapped
            // high-runs PUSH32 encoding without being touched by speed recovery.
            let sib = &section_artifact(&capped, "Sibling", "runtime").bytes;
            assert!(
                count_evm_opcode(sib, OP_PUSH32) >= 2,
                "sibling runtime should retain PUSH32 immediates under {target}"
            );
            assert_eq!(
                sib.as_slice(),
                sibling_uncapped_1m.as_slice(),
                "unrelated fitting sibling runtime must keep high-runs bytes for {target}"
            );

            // Init section is not a runtime section: its own prefix keeps
            // high-runs PUSH32 constants even though init exceeds `cap`, while
            // its embedded runtime bytes match the recovered runtime.
            let init_capped = &section_artifact(&capped, "Contract", "init").bytes;
            let init_uncapped = &section_artifact(&uncapped_1m, "Contract", "init").bytes;
            assert!(init_capped.len() > cap);
            assert!(init_capped.ends_with(&rt.bytes));
            let init_code_capped = &init_capped[..init_capped.len() - rt.bytes.len()];
            let init_code_uncapped = &init_uncapped[..init_uncapped.len() - uncapped_1m_rt.len()];
            let init_push32 = count_evm_opcode(init_code_uncapped, OP_PUSH32);
            assert!(
                init_push32 >= 2,
                "init code should contain PUSH32 immediates before recovery check"
            );
            assert_eq!(
                count_evm_opcode(init_code_capped, OP_PUSH32),
                init_push32,
                "init section code must not undergo runtime speed/size recovery for {target}"
            );

            // Embedded payload section IS a deployed runtime section: it
            // exceeds `cap` under high-runs PUSH32s, recovers via
            // for_speed_recovery(), and EmbedHost.init embeds the recovered
            // payload bytes.
            let payload_default = &section_artifact(&default_o2, "EmbedHost", "payload").bytes;
            let payload_uncapped = &section_artifact(&uncapped_1m, "EmbedHost", "payload").bytes;
            let payload_capped = &section_artifact(&capped, "EmbedHost", "payload").bytes;
            let embed_init = &section_artifact(&capped, "EmbedHost", "init").bytes;
            assert!(
                payload_uncapped.len() > cap && payload_default.len() <= cap,
                "fixture embedded payload must straddle cap (default={}, cap={cap}, uncapped={})",
                payload_default.len(),
                payload_uncapped.len()
            );
            assert!(embed_init.ends_with(payload_capped));
            assert_eq!(
                payload_capped.as_slice(),
                payload_default.as_slice(),
                "oversized embedded payload section must recover via speed recovery for {target}"
            );
        }

        // 2. Finite(0) with an explicit cap stays identical to uncapped Finite(0).
        let runs_zero_capped = compile(OptLevel::O2, Some(RunsTarget::Finite(0)), Some(cap), false);
        assert_eq!(
            section_artifact(&runs_zero_capped, "Contract", "runtime").bytes,
            zero_rt.as_slice(),
            "Finite(0) must stay in size mode regardless of cap"
        );

        // 3. Tiny cap below the balanced speed size forces fallthrough from
        //    speed recovery to full size recovery (common-tail outlining).
        let tiny_cap = default_rt.len() - 1;
        for target in [RunsTarget::Finite(1_000_000), RunsTarget::MaxRuntime] {
            let tiny = compile(OptLevel::O2, Some(target), Some(tiny_cap), false);
            let tiny_meta = compile(OptLevel::O2, Some(target), Some(tiny_cap), true);
            let tiny_rt = section_artifact(&tiny, "Contract", "runtime");
            let tiny_rt_meta = section_artifact(&tiny_meta, "Contract", "runtime");
            assert_eq!(
                tiny_rt.bytes, tiny_rt_meta.bytes,
                "record on/off must be byte-identical on full size fallback for {target}"
            );
            assert!(
                tiny_rt.bytes.len() < default_rt.len(),
                "tiny cap ({tiny_cap}) for {target} must fall through to size recovery (got {} vs balanced {})",
                tiny_rt.bytes.len(),
                default_rt.len()
            );
            assert!(
                count_evm_opcode(&tiny_rt.bytes, OP_KECCAK256) < default_keccaks,
                "full size recovery fallback for {target} should outline repeated hash tails"
            );
            let obs = tiny_rt_meta
                .observability
                .as_ref()
                .expect("observability present");
            assert_eq!(obs.section_bytes as usize, tiny_rt_meta.bytes.len());
        }

        // 3. O0 ignores max_runtime_bytes and runs policy; Os stays in size mode.
        let o0_capped = compile(
            OptLevel::O0,
            Some(RunsTarget::Finite(1_000_000)),
            Some(64),
            false,
        );
        let o0_uncapped = compile(
            OptLevel::O0,
            Some(RunsTarget::Finite(1_000_000)),
            None,
            false,
        );
        assert_eq!(
            section_artifact(&o0_capped, "Contract", "runtime").bytes,
            section_artifact(&o0_uncapped, "Contract", "runtime").bytes,
            "O0 must ignore runtime cap and skip recovery"
        );

        let os_art = compile(OptLevel::Os, None, Some(cap), false);
        let os_rt = &section_artifact(&os_art, "Contract", "runtime").bytes;
        assert!(
            count_evm_opcode(os_rt, OP_KECCAK256) < default_keccaks,
            "Os must keep size-mode common-tail outlining"
        );
    }
    #[test]
    fn compile_with_post_opt_rejects_fork_and_delegation_conflicts_before_hook() {
        let wrong_fork = r#"
target = "evm-ethereum-osaka"

func public %entry() {
block0:
    evm_approve 0.i256 0.i256 3.i256;
}

object @Contract {
    section runtime {
        entry %entry;
    }
}
"#;
        let mut hook_calls = 0usize;
        let mut compile =
            EvmCompile::new(parse_test_module(wrong_fork)).with_opt_level(OptLevel::O2);
        let errors = compile
            .compile_with_post_opt(|_| {
                hook_calls += 1;
            })
            .expect_err("evm_approve on Osaka must fail before optimization");
        assert_eq!(hook_calls, 0);
        assert!(
            errors
                .iter()
                .any(|err| matches!(err, ObjectCompileError::UnsupportedTarget { .. })),
            "expected UnsupportedTarget error, got {errors:?}"
        );

        let mixed_0xa7 = r#"
target = "evm-ethereum-bogota"

func public %entry(v0.i256) {
block0:
    v1.i1 = is_zero v0;
    br v1 block1 block2;
block1:
    evm_set_self_delegate v0;
block2:
    v2.i256 = evm_set_code_from v0;
    evm_sstore 0.i256 v2;
    evm_stop;
}

object @Contract {
    section runtime {
        entry %entry;
    }
}
"#;
        let mut hook_calls = 0usize;
        let mut compile =
            EvmCompile::new(parse_test_module(mixed_0xa7)).with_opt_level(OptLevel::O2);
        let errors = compile
            .compile_with_post_opt(|_| {
                hook_calls += 1;
            })
            .expect_err("mixing set_self_delegate and set_code_from must fail before optimization");
        assert_eq!(hook_calls, 0);
        assert!(
            errors
                .iter()
                .any(|err| matches!(err, ObjectCompileError::UnsupportedTarget { .. })),
            "expected UnsupportedTarget error, got {errors:?}"
        );
    }

    #[test]
    fn cost_policy_passes_preserve_approve_and_set_self_delegate_exits() {
        use crate::{
            isa::evm::{RunsTarget, opcode::OpCode},
            optim::evm_cost::{FuncFreqMap, collect_runtime_sections},
        };

        // 1. Loop with sstore and early APPROVE / SETSELFDELEGATE exit under MaxRuntime.
        for (name, exit_inst, expected_op) in [
            (
                "approve",
                "evm_approve 0.i256 0.i256 3.i256;",
                OpCode::APPROVE as u8,
            ),
            (
                "set_self_delegate",
                "evm_set_self_delegate v0;",
                OpCode::SETSELFDELEGATE as u8,
            ),
        ] {
            let src = format!(
                r#"
target = "evm-ethereum-bogota"

func public %runtime() {{
block0:
    v0.i256 = evm_calldata_load 0.i256;
    jump block1;
block1:
    v1.i256 = phi (0.i256 block0) (v4 block3);
    v2.i256 = evm_sload v1;
    v3.i1 = eq v2 v0;
    br v3 block2 block3;
block2:
    evm_sstore 99.i256 v1;
    {exit_inst}
block3:
    v4.i256 = add v1 1.i256;
    v5.i1 = lt v4 4.i256;
    br v5 block1 block4;
block4:
    evm_revert 0.i256 0.i256;
}}

object @Contract {{
    section runtime {{
        entry %runtime;
    }}
}}
"#
            );

            let module = parse_test_module(&src);
            let sections = collect_runtime_sections(&module);
            let freqs = FuncFreqMap::compute(&module, &sections);
            let runtime_ref = module.funcs()[0];
            assert!(
                freqs.get(runtime_ref) > 0,
                "{name}: committing exit must receive non-zero FuncFreqMap frequency"
            );

            let mut compile = EvmCompile::new(module)
                .with_opt_level(OptLevel::O2)
                .with_optimize_runs(Some(RunsTarget::MaxRuntime))
                .with_geas(true);
            let arts = compile
                .compile_with_post_opt(|_| {})
                .expect("loop with committing exit must compile under MaxRuntime");
            let runtime = &arts[0].sections[0];
            assert!(
                runtime.bytes.contains(&(OpCode::SSTORE as u8)),
                "{name}: SSTORE before committing exit must be preserved"
            );
            assert!(
                runtime.bytes.contains(&expected_op),
                "{name}: terminating opcode 0x{expected_op:02x} must be preserved"
            );
            assert!(
                runtime.geas.is_some(),
                "{name}: geas output must render for Bogota runtime"
            );
        }

        // 2. Dense switch lowered with jump tables whose arms end in APPROVE and REVERT.
        let switch_src = r#"
target = "evm-ethereum-bogota"

func public %runtime() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = and v0 7.i256;
    br_table v1 block7 (0.i256 block1) (1.i256 block2) (2.i256 block3) (3.i256 block4) (4.i256 block5) (5.i256 block6);
block1:
    evm_sstore 0.i256 10.i256;
    evm_approve 0.i256 0.i256 0.i256;
block2:
    evm_sstore 1.i256 11.i256;
    evm_approve 0.i256 0.i256 1.i256;
block3:
    evm_sstore 2.i256 12.i256;
    evm_approve 0.i256 0.i256 2.i256;
block4:
    evm_sstore 3.i256 13.i256;
    evm_approve 0.i256 0.i256 3.i256;
block5:
    evm_sstore 4.i256 14.i256;
    evm_approve 0.i256 0.i256 0.i256;
block6:
    evm_sstore 5.i256 15.i256;
    evm_approve 0.i256 0.i256 1.i256;
block7:
    evm_revert 0.i256 0.i256;
}

object @Contract {
    section runtime {
        entry %runtime;
    }
}
"#;
        let switch_arts = EvmCompile::new(parse_test_module(switch_src))
            .with_opt_level(OptLevel::O2)
            .with_optimize_runs(Some(RunsTarget::MaxRuntime))
            .with_geas(true)
            .compile()
            .expect("jump-table switch with APPROVE arms must compile");
        let switch_runtime = &switch_arts[0].sections[0];
        assert!(
            switch_runtime.bytes.contains(&(OpCode::APPROVE as u8)),
            "jump-table switch must preserve APPROVE arms"
        );
        assert!(
            switch_runtime.geas.is_some(),
            "jump-table switch with APPROVE arms must render geas"
        );

        // 3. Hot static alloca plus fixed-address APPROVE payload must reserve [0, 32)
        //    so hot zero-word placement cannot collide with the approval payload.
        let mut hot_src = String::from(
            r#"target = "evm-ethereum-bogota"

func public %runtime() {
block0:
    v0.*i256 = alloca i256;
    v1.i256 = evm_calldata_load 0.i256;
    mstore v0 v1 i256;
"#,
        );
        let mut next_id = 2usize;
        let mut prev_id = 1usize;
        for _ in 0..40usize {
            let load_id = next_id;
            let add_id = next_id + 1;
            next_id += 2;
            hot_src.push_str(&format!(
                "    v{load_id}.i256 = mload v0 i256;\n    v{add_id}.i256 = add v{load_id} v{prev_id};\n    mstore v0 v{add_id} i256;\n"
            ));
            prev_id = add_id;
        }
        hot_src.push_str(&format!(
            r#"    mstore 0.i256 v{prev_id} i256;
    evm_approve 0.i256 32.i256 3.i256;
}}

object @Contract {{
    section runtime {{
        entry %runtime;
    }}
}}
"#
        ));
        let hot_module = parse_test_module(&hot_src);
        let hot_backend = crate::isa::evm::EvmBackend::new(Evm::new(hot_module.ctx.triple));
        let hot_funcs = hot_module.funcs();
        let prepared = hot_backend
            .prepare_section_for_codegen(crate::machinst::lower::SectionWorkModule::from_roots(
                &hot_module,
                hot_funcs[0],
                &[],
                &[],
            ))
            .unwrap_or_else(|_| panic!("section must prepare"));
        assert!(
            prepared.section_plan().arena_base >= 32,
            "fixed-address evm_approve payload at [0, 32) must keep arena_base >= 32, got {}",
            prepared.section_plan().arena_base
        );
    }
}
