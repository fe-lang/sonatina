//! High-level compilation entrypoint that bundles the optimization pipeline
//! and backend codegen into a single API.
//!
//! [`Compile`] is the generic entry point. [`EvmCompile`] preserves the
//! existing EVM-specific convenience API.

use sonatina_ir::{InstId, Module, isa::evm::Evm, module::FuncRef};
use sonatina_triple::{Architecture, EvmVersion, OperatingSystem, TargetTriple, Vendor};

use crate::{
    backend::{Backend, BackendOptions},
    isa::evm::{EvmBackend, ImmediateMaterializationMode, LateCleanupProfile},
    object::{CompileOptions, ObjectArtifact, ObjectCompileError, compile_all_objects},
    optim::{
        EIP170_RUNTIME_LIMIT, INITIAL_RUNTIME_BUDGET, Pipeline,
        evm_cost::{collect_embedded_sections, is_runtime_section_name},
    },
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
    pre_opt_module: Option<Module>,
    options: BackendOptions,
    backend: B,
    optimized: bool,
}

impl<B> Compile<B> {
    pub fn new(module: Module, backend: B) -> Self {
        Self {
            module,
            pre_opt_module: None,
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
            if self.backend.initial_size_budget(&self.options).is_some() {
                let funcs = self.module.funcs();
                self.pre_opt_module = Some(self.module.clone_for_funcs(&funcs));
            }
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
    ///
    /// Callers enabling post-layout size-budget retries should apply post-opt
    /// provenance inside [`Self::compile_with_post_opt`] so retried modules
    /// retain matching provenance.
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

    /// Compile the optimized module into the backend artifact, keeping
    /// `self.module` synchronized with the final optimized module (including
    /// after any post-layout size-budget retry).
    ///
    /// `on_post_opt` runs after optimization on the initial attempt and after
    /// each retry's re-optimization, immediately before backend codegen.
    pub fn compile_with_post_opt(
        &mut self,
        mut on_post_opt: impl FnMut(&mut Self),
    ) -> Result<B::Artifact, Vec<B::Error>> {
        self.optimize();
        on_post_opt(self);
        let mut artifact = self.backend.compile_module(&self.module, &self.options)?;
        if let Some(pre_opt) = self.pre_opt_module.take()
            && let Some(mut budget) = self.backend.initial_size_budget(&self.options)
        {
            let mut attempt = 0usize;
            while let Some(next_budget) = self.backend.next_size_budget_after_compile(
                &self.module,
                &artifact,
                budget,
                attempt,
            ) {
                attempt += 1;
                budget = next_budget;
                let funcs = pre_opt.funcs();
                let mut retry_module = pre_opt.clone_for_funcs(&funcs);
                fold_fresh_aggregates(&retry_module);
                self.backend
                    .pipeline_with_size_budget(&self.options, budget)
                    .run(&mut retry_module);
                self.module = retry_module;
                on_post_opt(self);
                artifact = self.backend.compile_module(&self.module, &self.options)?;
            }
        }
        Ok(artifact)
    }

    pub fn compile(mut self) -> Result<B::Artifact, Vec<B::Error>> {
        self.compile_with_post_opt(|_| {})
    }
}

/// Maximum post-layout tightening retries when an expected-runs build
/// exceeds EIP-170's 24,576-byte runtime limit.
const MAX_EIP170_SIZE_RETRIES: usize = 4;

/// EVM backend adapter for the generic compilation pipeline.
#[derive(Debug, Clone, Copy, Default)]
pub struct EvmCompiler {
    emit_symbol_table: bool,
    emit_observability: bool,
    emit_lowering: bool,
    optimize_runs: Option<u64>,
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

    /// Optimize EVM bytecode for `runs` expected executions of the deployed
    /// runtime code, trading deploy cost (200 gas/byte) against runtime gas
    /// subject to EIP-170's 24,576-byte limit.
    ///
    /// When `None` (the default), the compiler reproduces its existing preset
    /// behavior for every `OptLevel`.
    pub fn with_optimize_runs(mut self, runs: Option<u64>) -> Self {
        self.optimize_runs = runs;
        self
    }

    pub fn optimize_runs(&self) -> Option<u64> {
        self.optimize_runs
    }

    fn initial_runtime_budget(&self) -> usize {
        #[cfg(test)]
        if let Some(budget) = self.test_initial_runtime_budget {
            return budget;
        }
        INITIAL_RUNTIME_BUDGET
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

    fn pipeline(&self, options: &BackendOptions) -> Pipeline {
        self.pipeline_with_size_budget(options, self.initial_runtime_budget())
    }

    fn pipeline_with_size_budget(
        &self,
        options: &BackendOptions,
        runtime_size_budget: usize,
    ) -> Pipeline {
        match (options.opt_level, self.optimize_runs) {
            (OptLevel::O0, _) => Pipeline::none(),
            (_, Some(runs)) => Pipeline::evm_for_runs(runs, runtime_size_budget),
            (OptLevel::O1 | OptLevel::O2, None) => Pipeline::speed(),
            (OptLevel::Os, None) => Pipeline::size(),
        }
    }

    fn initial_size_budget(&self, options: &BackendOptions) -> Option<usize> {
        (options.opt_level != OptLevel::O0 && self.optimize_runs.is_some())
            .then(|| self.initial_runtime_budget())
    }

    fn next_size_budget_after_compile(
        &self,
        module: &Module,
        artifact: &Self::Artifact,
        current_budget: usize,
        attempt: usize,
    ) -> Option<usize> {
        if self.optimize_runs.is_none() || attempt >= MAX_EIP170_SIZE_RETRIES {
            return None;
        }
        if current_budget == 0 {
            return None;
        }
        let max_runtime = max_runtime_section_bytes(module, artifact)?;
        if max_runtime <= EIP170_RUNTIME_LIMIT {
            return None;
        }
        let effective_budget = current_budget.min(EIP170_RUNTIME_LIMIT);
        let next_budget = if attempt + 1 == MAX_EIP170_SIZE_RETRIES {
            0
        } else {
            let scaled = ((effective_budget as u128) * 24_000 / (max_runtime as u128)) as usize;
            scaled.min(effective_budget.saturating_sub(1_024))
        };
        if next_budget >= effective_budget {
            return None;
        }
        tracing::debug!(
            target: "sonatina.optim.optimize_runs",
            attempt = attempt + 1,
            max_runtime_bytes = max_runtime,
            limit = EIP170_RUNTIME_LIMIT,
            prev_budget = current_budget,
            next_budget,
            "runtime section exceeded EIP-170; retrying with tighter budget"
        );
        Some(next_budget)
    }

    fn compile_module(
        &self,
        module: &Module,
        options: &BackendOptions,
    ) -> Result<Self::Artifact, Vec<Self::Error>> {
        let backend = evm_backend_for_module(module, options.opt_level)?
            .with_lowering_record(self.emit_lowering);
        let opts = CompileOptions {
            emit_symtab: self.emit_symbol_table,
            emit_observability: self.emit_observability,
            emit_lowering: self.emit_lowering,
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

    /// Optimize for `runs` expected executions of the deployed runtime code,
    /// trading code deposit cost (200 gas/byte) against runtime gas subject to
    /// EIP-170's 24,576-byte limit.
    pub fn with_optimize_runs(mut self, runs: Option<u64>) -> Self {
        self.inner.backend = self.inner.backend.with_optimize_runs(runs);
        self
    }

    pub fn optimize_runs(&self) -> Option<u64> {
        self.inner.backend.optimize_runs()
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
            OptLevel::O2 => ImmediateMaterializationMode::Balanced,
            OptLevel::O0 | OptLevel::O1 => ImmediateMaterializationMode::Gas,
        }
    }
}

fn max_runtime_section_bytes(module: &Module, artifacts: &[ObjectArtifact]) -> Option<usize> {
    let embedded = collect_embedded_sections(module);
    let mut max_bytes: Option<usize> = None;
    for artifact in artifacts {
        let obj_name = artifact.object.0.as_str();
        let has_init = artifact
            .sections
            .keys()
            .any(|name| name.0.as_str() == "init");
        for (name, section) in &artifact.sections {
            let is_embedded = embedded.contains(&(obj_name.to_string(), name.0.to_string()));
            if is_runtime_section_name(name.0.as_str(), has_init, is_embedded) {
                let len = section.bytes.len();
                max_bytes = Some(max_bytes.map_or(len, |cur| cur.max(len)));
            }
        }
    }
    max_bytes
}

fn evm_backend_for_module(
    module: &Module,
    opt_level: OptLevel,
) -> Result<EvmBackend, Vec<ObjectCompileError>> {
    let target = module.ctx.triple;
    if target != evm_osaka_triple() {
        return Err(vec![ObjectCompileError::UnsupportedTarget {
            target,
            message: "EVM codegen currently requires evm-ethereum-osaka".to_string(),
        }]);
    }

    Ok(EvmBackend::new(Evm::new(target))
        .with_late_cleanup_profile(opt_level.late_cleanup_profile())
        .with_stackify_search_profile(opt_level.stackify_search_profile())
        .with_immediate_materialization_mode(opt_level.immediate_materialization_mode()))
}

fn evm_osaka_triple() -> TargetTriple {
    TargetTriple::new(
        Architecture::Evm,
        Vendor::Ethereum,
        OperatingSystem::Evm(EvmVersion::Osaka),
    )
}

#[cfg(test)]
mod tests {
    use sonatina_ir::{InstId, Module, isa::evm::Evm, module::FuncRef};
    use sonatina_parser::parse_module;
    use sonatina_triple::{EvmVersion, OperatingSystem, TargetTriple};

    use crate::{
        backend::{Backend, BackendOptions},
        compile::{Compile, OptLevel},
        object::SymbolId,
        optim::Pipeline,
    };

    use super::{EvmCompile, EvmCompiler, ObjectCompileError, OptInstId, evm_osaka_triple};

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
        let triple = evm_osaka_triple();
        Module::new(&Evm::new(TargetTriple {
            operating_system: OperatingSystem::Evm(version),
            ..triple
        }))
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
            .expect_err("London modules should not be compiled as Osaka");
        let [ObjectCompileError::UnsupportedTarget { target, .. }] = errors.as_slice() else {
            panic!("expected unsupported target error, got {errors:?}");
        };
        assert_eq!(
            target.operating_system,
            OperatingSystem::Evm(EvmVersion::London)
        );
    }

    #[test]
    fn post_opt_provenance_stamping_is_metadata_only() {
        let mut compile = EvmCompile::new(module_for_evm(EvmVersion::Osaka));
        let error = compile
            .stamp_post_opt_provenance(FuncRef::from_u32(0), OptInstId(InstId(0)), "post-opt:test")
            .expect_err("undefined functions must be rejected");

        assert!(error.contains("undefined function"));
        assert_eq!(compile.optimize().ctx.triple, evm_osaka_triple());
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
    fn optimize_runs_default_matches_o2_and_scales_runtime_size() {
        let source = loop_contract_source(16, 4);
        let default_art = EvmCompile::new(parse_test_module(&source))
            .with_opt_level(OptLevel::O2)
            .compile()
            .expect("default O2 compiles");
        let explicit_none = EvmCompile::new(parse_test_module(&source))
            .with_opt_level(OptLevel::O2)
            .with_optimize_runs(None)
            .compile()
            .expect("explicit None compiles");
        let low_runs = EvmCompile::new(parse_test_module(&source))
            .with_opt_level(OptLevel::O2)
            .with_optimize_runs(Some(1))
            .compile()
            .expect("runs=1 compiles");
        let high_runs = EvmCompile::new(parse_test_module(&source))
            .with_opt_level(OptLevel::O2)
            .with_optimize_runs(Some(10_000))
            .compile()
            .expect("runs=10_000 compiles");

        fn rt_bytes(arts: &[crate::object::ObjectArtifact]) -> &[u8] {
            &arts[0]
                .sections
                .iter()
                .find(|(name, _)| name.0.as_str() == "runtime")
                .unwrap()
                .1
                .bytes
        }

        assert_eq!(rt_bytes(&default_art), rt_bytes(&explicit_none));
        assert!(
            rt_bytes(&high_runs).len() > rt_bytes(&low_runs).len(),
            "runs=10_000 should unroll and grow runtime bytes over runs=1: low={}, high={}",
            rt_bytes(&low_runs).len(),
            rt_bytes(&high_runs).len()
        );
    }

    #[test]
    fn optimize_runs_enforces_eip170_limit_and_post_layout_retry() {
        // Two sequential loops with non-collapsible side effects (`mstore` +
        // `evm_keccak256`): one medium (~2 KB unrolled) and one huge (~30+ KB
        // unrolled). At runs = 10^9, both pay off economically, so EIP-170 must
        // keep the runtime strictly <= 24,576 bytes both proactively and when the
        // initial IR budget is deliberately set too high to force post-layout retry.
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

        let rt_len = |arts: &[crate::object::ObjectArtifact]| -> usize {
            arts[0]
                .sections
                .iter()
                .find(|(name, _)| name.0.as_str() == "runtime")
                .unwrap()
                .1
                .bytes
                .len()
        };

        let baseline = EvmCompile::new(parse_test_module(&source))
            .with_opt_level(OptLevel::O1)
            .with_optimize_runs(Some(1))
            .compile()
            .expect("runs=1 baseline compiles");
        let baseline_len = rt_len(&baseline);

        let proactive = EvmCompile::new(parse_test_module(&source))
            .with_opt_level(OptLevel::O1)
            .with_optimize_runs(Some(1_000_000_000))
            .compile()
            .expect("proactive runs=10^9 compiles");
        let proactive_len = rt_len(&proactive);
        assert!(
            proactive_len <= crate::optim::EIP170_RUNTIME_LIMIT,
            "proactive EIP-170 cap exceeded: {proactive_len} > {}",
            crate::optim::EIP170_RUNTIME_LIMIT
        );
        assert!(
            proactive_len > baseline_len + 500,
            "smaller profitable loop should still unroll under EIP-170 cap (baseline={baseline_len} B, proactive={proactive_len} B)"
        );

        // Force an oversized initial IR budget (80 KB) so attempt 0 overflows
        // 24,576 B and exercises the post-layout retry path.
        let retried = Compile::new(
            parse_test_module(&source),
            EvmCompiler::default()
                .with_optimize_runs(Some(1_000_000_000))
                .with_test_initial_runtime_budget(80_000),
        )
        .with_opt_level(OptLevel::O1)
        .compile()
        .expect("post-layout retry compiles");
        let retried_len = rt_len(&retried);
        assert!(
            retried_len <= crate::optim::EIP170_RUNTIME_LIMIT,
            "post-layout retry failed to enforce EIP-170 cap: {retried_len} > {}",
            crate::optim::EIP170_RUNTIME_LIMIT
        );
        assert!(
            retried_len > baseline_len + 500,
            "post-layout retry should preserve smaller profitable loop (baseline={baseline_len} B, retried={retried_len} B)"
        );

        // Verify compile_with_post_opt re-invokes the hook on retry, keeps
        // compile.module() synced with the retried IR, and preserves provenance.
        let mut hook_calls = 0usize;
        let mut compile = Compile::new(
            parse_test_module(&source),
            EvmCompiler::default()
                .with_optimize_runs(Some(1_000_000_000))
                .with_observability(true)
                .with_test_initial_runtime_budget(80_000),
        )
        .with_opt_level(OptLevel::O1);
        let hooked_arts = compile
            .compile_with_post_opt(|c| {
                hook_calls += 1;
                c.stamp_all_post_opt_provenance(|func, inst| {
                    Some(format!(
                        "attempt{hook_calls}:f{}:i{}",
                        func.as_u32(),
                        inst.raw().0
                    ))
                });
            })
            .expect("hooked post-layout retry compiles");
        assert!(
            hook_calls >= 2,
            "expected post-opt hook to run on initial attempt and retry, got {hook_calls}"
        );
        let hooked_rt = hooked_arts[0]
            .sections
            .iter()
            .find(|(name, _)| name.0.as_str() == "runtime")
            .unwrap()
            .1;
        assert_eq!(hooked_rt.bytes.len(), retried_len);
        let obs = hooked_rt
            .observability
            .as_ref()
            .expect("observability present");
        let expected_prefix = format!("attempt{hook_calls}:");
        assert!(
            obs.pc_map.iter().any(|e| {
                e.attribution
                    .post_opt_provenance()
                    .is_some_and(|p| p.starts_with(&expected_prefix))
            }),
            "retried artifact must retain provenance stamped on final attempt {hook_calls}"
        );
        // compile.module() itself has the final attempt's stamped provenance.
        let final_func = compile.module().funcs()[0];
        let has_final_stamp = compile.module().func_store.view(final_func, |f| {
            f.dfg.inst_ids().any(|id| {
                f.inst_provenance(id)
                    .is_some_and(|p| p.starts_with(&expected_prefix))
            })
        });
        assert!(
            has_final_stamp,
            "compile.module() must reflect the final retried module"
        );
    }

    #[test]
    fn next_size_budget_stops_at_zero_and_classifies_embedded_non_runtime_sections() {
        let src = r#"
target = "evm-ethereum-osaka"

func public %child_entry() {
block0:
    evm_return 0.i256 0.i256;
}

func public %factory_init() {
block0:
    v0.i256 = sym_addr &child;
    v1.i256 = sym_size &child;
    mstore 0.i256 v0 i256;
    mstore 32.i256 v1 i256;
    evm_return 0.i256 64.i256;
}

object @Child {
  section code {
    entry %child_entry;
  }
}

object @Factory {
  section init {
    entry %factory_init;
    embed @Child.code as &child;
  }
}
"#;
        let module = parse_test_module(src);
        let mut arts = EvmCompile::new(parse_test_module(src))
            .with_opt_level(OptLevel::O1)
            .compile()
            .expect("compiles");
        // Inflate @Child.code beyond EIP-170 to verify embedded non-"runtime" section detection.
        let child_art = arts
            .iter_mut()
            .find(|a| a.object.0.as_str() == "Child")
            .unwrap();
        child_art
            .sections
            .iter_mut()
            .find(|(n, _)| n.0.as_str() == "code")
            .unwrap()
            .1
            .bytes = vec![0u8; crate::optim::EIP170_RUNTIME_LIMIT + 100];

        let compiler = EvmCompiler::default().with_optimize_runs(Some(200));
        let next = compiler.next_size_budget_after_compile(&module, &arts, 20_000, 0);
        assert!(
            next.is_some(),
            "embedded @Child.code exceeding EIP-170 must trigger retry"
        );
        // Once budget has already reached 0, no redundant retries are scheduled.
        assert_eq!(
            compiler.next_size_budget_after_compile(&module, &arts, 0, 1),
            None
        );
        assert_eq!(
            compiler.next_size_budget_after_compile(&module, &arts, 0, 0),
            None
        );
    }

    #[test]
    fn emergency_zero_budget_reclaims_inlining_bloat() {
        // Construct a private dynamically-looped helper called 3 times with
        // distinct constant arguments (so unrolling cannot trigger, isolating
        // inliner behavior): at runs=10_000 with normal budget,
        // `specialize_const_loop_callees` waives `loop_penalty` and inlines the
        // helper at all callsites; at emergency budget=0, `Pipeline::evm_for_runs`
        // falls back to `size_inliner_config()` with
        // `specialize_const_loop_callees = false`, keeping the helper outlined
        // and shrinking runtime bytecode.
        let src = r#"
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

        let compile_with_budget = |budget: usize| -> (usize, usize) {
            let mut compile = Compile::new(
                parse_test_module(src),
                EvmCompiler::default()
                    .with_optimize_runs(Some(10_000))
                    .with_test_initial_runtime_budget(budget),
            )
            .with_opt_level(OptLevel::O1);
            let arts = compile.compile_with_post_opt(|_| {}).expect("compiles");
            let rt_len = arts[0]
                .sections
                .iter()
                .find(|(n, _)| n.0.as_str() == "runtime")
                .unwrap()
                .1
                .bytes
                .len();
            (rt_len, compile.module().funcs().len())
        };

        let (normal_len, normal_funcs) = compile_with_budget(crate::optim::INITIAL_RUNTIME_BUDGET);
        let (emergency_len, emergency_funcs) = compile_with_budget(0);
        assert_eq!(normal_funcs, 1, "normal budget should inline %helper");
        assert_eq!(
            emergency_funcs, 2,
            "emergency budget=0 should keep %helper outlined"
        );
        assert!(
            emergency_len < normal_len,
            "budget=0 emergency retry must reclaim inlining bloat (normal={normal_len} B, emergency={emergency_len} B)"
        );
    }
}
