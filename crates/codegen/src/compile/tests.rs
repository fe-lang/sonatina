use sonatina_ir::{InstId, Module, isa::evm::Evm, module::FuncRef};
use sonatina_triple::{EvmVersion, OperatingSystem};

use crate::{
    backend::{Backend, BackendOptions},
    compile::{Compile, OptLevel},
    isa::evm::{OpCode, test_util::evm_triple},
    object::{ObjectArtifact, SymbolId},
    optim::Pipeline,
    test_support::parse_test_module,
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
        let [ObjectCompileError::UnsupportedTarget { target, message }] = errors.as_slice() else {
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
        let mut compile = EvmCompile::new(parse_test_module(&source)).with_opt_level(OptLevel::O2);
        let module = compile.optimize();
        let inst_count = module.func_store.view(module.funcs()[0], |function| {
            function.layout.iter_all_insts().count()
        });
        let errors = compile.compile().expect_err("Cancun is unsupported");
        let [ObjectCompileError::UnsupportedTarget { target, message }] = errors.as_slice() else {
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
        EvmCompile::new(parse_test_module(source))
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
