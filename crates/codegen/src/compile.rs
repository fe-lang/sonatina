//! High-level compilation entrypoint that bundles the optimization pipeline
//! and backend codegen into a single API.
//!
//! [`Compile`] is the generic entry point. [`EvmCompile`] preserves the
//! existing EVM-specific convenience API.

use sonatina_ir::{
    InstId, Module,
    isa::evm::{Evm, min_evm_version},
    module::FuncRef,
};
use sonatina_triple::{Architecture, EvmVersion, OperatingSystem, Vendor};

use crate::{
    backend::{Backend, BackendOptions},
    isa::evm::{EvmBackend, ImmediateMaterializationMode, LateCleanupProfile, MIN_EVM_FORK},
    object::{CompileOptions, ObjectArtifact, ObjectCompileError, compile_all_objects},
    optim::Pipeline,
    stackalloc::StackifySearchProfile,
    transform::aggregate::fold_fresh_aggregates,
};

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
    options: BackendOptions,
    backend: B,
    optimized: bool,
}

impl<B> Compile<B> {
    pub fn new(module: Module, backend: B) -> Self {
        Self {
            module,
            options: BackendOptions::default(),
            backend,
            optimized: false,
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
    pub fn optimize(&mut self) -> &Module {
        if !self.optimized {
            fold_fresh_aggregates(&self.module);
            self.backend.pipeline(&self.options).run(&mut self.module);
            self.optimized = true;
        }
        &self.module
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
        for func in funcs {
            self.module.func_store.modify(func, |function| {
                let insts: Vec<_> = function.dfg.inst_ids().collect();
                for inst in insts {
                    if let Some(provenance) = f(func, OptInstId(inst)) {
                        function.set_inst_provenance(inst, provenance);
                    }
                }
            });
        }
    }

    pub fn compile(mut self) -> Result<B::Artifact, Vec<B::Error>> {
        self.optimize();
        self.backend.compile_module(&self.module, &self.options)
    }
}

/// EVM backend adapter for the generic compilation pipeline.
#[derive(Debug, Clone, Copy, Default)]
pub struct EvmCompiler {
    emit_symbol_table: bool,
    emit_observability: bool,
    emit_lowering: bool,
    emit_geas: bool,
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
}

impl Backend for EvmCompiler {
    type Artifact = Vec<ObjectArtifact>;
    type Error = ObjectCompileError;

    fn pipeline(&self, options: &BackendOptions) -> Pipeline {
        match options.opt_level {
            OptLevel::O0 => Pipeline::none(),
            OptLevel::O1 | OptLevel::O2 => Pipeline::speed(),
            OptLevel::Os => Pipeline::size(),
        }
    }

    fn compile_module(
        &self,
        module: &Module,
        options: &BackendOptions,
    ) -> Result<Self::Artifact, Vec<Self::Error>> {
        let backend = evm_backend_for_module(module, options.opt_level)?
            .with_lowering_record(self.emit_lowering);
        check_instruction_fork_requirements(module)?;
        let opts = CompileOptions {
            emit_symtab: self.emit_symbol_table,
            emit_observability: self.emit_observability,
            emit_lowering: self.emit_lowering,
            emit_geas: self.emit_geas,
            ..CompileOptions::default()
        };
        compile_all_objects(module, &backend, &opts)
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
            OptLevel::O2 => ImmediateMaterializationMode::Balanced,
            OptLevel::O0 | OptLevel::O1 => ImmediateMaterializationMode::Gas,
        }
    }
}

fn evm_backend_for_module(
    module: &Module,
    opt_level: OptLevel,
) -> Result<EvmBackend, Vec<ObjectCompileError>> {
    let target = module.ctx.triple;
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

    Ok(EvmBackend::new(Evm::new(target))
        .with_late_cleanup_profile(opt_level.late_cleanup_profile())
        .with_stackify_search_profile(opt_level.stackify_search_profile())
        .with_immediate_materialization_mode(opt_level.immediate_materialization_mode()))
}

/// Reject a module that targets a fork older than an instruction it contains
/// requires, before any lowering. This is the one place where the fork
/// requirement of an instruction (`min_evm_version`) is enforced. It runs after
/// optimization, so an instruction that optimization removed does not count: only
/// instructions that would be emitted are checked. One error is reported for each
/// instruction kind in each function.
fn check_instruction_fork_requirements(module: &Module) -> Result<(), Vec<ObjectCompileError>> {
    let target = module.ctx.triple;
    let OperatingSystem::Evm(fork) = target.operating_system else {
        return Ok(());
    };
    let mut errors = Vec::new();
    for func in module.funcs() {
        let offenders = module.func_store.view(func, |function| {
            let is = function.inst_set();
            let mut offenders: Vec<(&'static str, EvmVersion)> = Vec::new();
            for inst in function.layout.iter_all_insts() {
                let data = function.dfg.inst(inst);
                let required = min_evm_version(is, data);
                let entry = (data.as_text(), required);
                if required > fork && !offenders.contains(&entry) {
                    offenders.push(entry);
                }
            }
            offenders
        });
        if offenders.is_empty() {
            continue;
        }
        let name = module.ctx.func_sig(func, |sig| sig.name().to_string());
        errors.extend(offenders.into_iter().map(|(text, required)| {
            ObjectCompileError::UnsupportedTarget {
                target,
                message: format!(
                    "`{text}` in function %{name} requires evm-ethereum-{required} or later, \
                     but the module targets evm-ethereum-{fork}"
                ),
            }
        }));
    }
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors)
    }
}

#[cfg(test)]
mod tests;
