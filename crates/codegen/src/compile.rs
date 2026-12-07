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
    isa::evm::{EvmBackend, ImmediateMaterializationMode, LateCleanupProfile},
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

/// The earliest fork that the EVM backend compiles.
const MIN_EVM_FORK: EvmVersion = EvmVersion::Osaka;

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
mod tests {
    use sonatina_ir::{InstId, Module, isa::evm::Evm, module::FuncRef};
    use sonatina_parser::parse_module;
    use sonatina_triple::{Architecture, EvmVersion, OperatingSystem, TargetTriple, Vendor};

    use crate::{
        backend::{Backend, BackendOptions},
        compile::{Compile, OptLevel},
        object::SymbolId,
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

    fn evm_triple(version: EvmVersion) -> TargetTriple {
        TargetTriple::new(
            Architecture::Evm,
            Vendor::Ethereum,
            OperatingSystem::Evm(version),
        )
    }

    fn module_for_evm(version: EvmVersion) -> Module {
        Module::new(&Evm::new(evm_triple(version)))
    }

    /// A one-function object whose runtime reads transaction context with an
    /// instruction that needs the `bogota` fork.
    fn frame_tx_source(target: &str) -> String {
        format!(
            r#"
target = "{target}"

func public %runtime() {{
    block0:
        v0.i256 = evm_tx_param 8.i256;
        mstore 0.i256 v0 i256;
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

    fn compile_source(
        source: &str,
    ) -> Result<Vec<crate::object::ObjectArtifact>, Vec<ObjectCompileError>> {
        EvmCompile::new(parse_module(source).expect("fixture parses").module).compile()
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
    fn compile_uses_module_target() {
        let errors = EvmCompile::new(module_for_evm(EvmVersion::London))
            .compile()
            .expect_err("London modules should not be compiled");
        let [ObjectCompileError::UnsupportedTarget { target, message }] = errors.as_slice() else {
            panic!("expected unsupported target error, got {errors:?}");
        };
        assert_eq!(
            target.operating_system,
            OperatingSystem::Evm(EvmVersion::London)
        );
        assert!(
            message.contains("EVM codegen requires evm-ethereum-osaka or later"),
            "{message}"
        );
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
            assert!(
                matches!(
                    errors.as_slice(),
                    [ObjectCompileError::UnsupportedTarget { .. }]
                ),
                "{version}: {errors:?}"
            );
        }
    }

    #[test]
    fn amsterdam_target_compiles_with_the_osaka_instructions() {
        let source = frame_tx_source("evm-ethereum-amsterdam")
            .replace("v0.i256 = evm_tx_param 8.i256;", "v0.i256 = evm_gas;");
        let artifacts = compile_source(&source).expect("amsterdam modules compile");
        assert_eq!(artifacts.len(), 1);
    }

    #[test]
    fn instruction_newer_than_the_target_fork_is_rejected() {
        let errors = compile_source(&frame_tx_source("evm-ethereum-osaka"))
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
        let source = r#"
target = "evm-ethereum-amsterdam"

func public %runtime() {
    block0:
        v0.i256 = evm_tx_param 8.i256;
        v1.i256 = evm_frame_param 0.i256 4.i256;
        v2.i256 = add v0 v1;
        mstore 0.i256 v2 i256;
        evm_return 0.i256 32.i256;
}

object @Contract {
  section runtime {
    entry %runtime;
  }
}
"#;
        let errors = compile_source(source).expect_err("both instructions need bogota");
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
        let artifacts =
            compile_source(&frame_tx_source("evm-ethereum-bogota")).expect("bogota compiles");
        let runtime = artifacts[0]
            .sections
            .iter()
            .find(|(name, _)| name.0 == "runtime")
            .expect("runtime section exists");
        assert!(runtime.1.bytes.contains(&0xB0), "TXPARAM byte is emitted");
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
}
