use sonatina_codegen::{
    isa::evm::{EvmBackend, PushWidthPolicy, test_util::prepare_root},
    machinst::lower::SectionWorkModule,
    object::{CompileOptions, compile_object},
    optim::inliner::{Inliner, InlinerConfig},
};
use sonatina_ir::{Module, ir_writer::ModuleWriter, isa::evm::Evm, module::FuncRef};
use sonatina_parser::parse_module;
use sonatina_triple::{Architecture, OperatingSystem, TargetTriple, Vendor};
use sonatina_verifier::{VerificationLevel, VerifierConfig};

fn evm_backend() -> EvmBackend {
    EvmBackend::new(Evm::new(TargetTriple {
        architecture: Architecture::Evm,
        vendor: Vendor::Ethereum,
        operating_system: OperatingSystem::Evm(sonatina_triple::EvmVersion::Osaka),
    }))
}

fn find_func(module: &Module, name: &str) -> FuncRef {
    module
        .ctx
        .declared_funcs
        .iter()
        .find_map(|entry| (entry.value().name() == name).then(|| *entry.key()))
        .unwrap_or_else(|| panic!("missing function %{name}"))
}

#[test]
fn prepare_section_legalizes_width_sensitive_ops() {
    let source = r#"
target = "evm-ethereum-osaka"

func private %helper(v0.i8, v1.i8) -> (i8, i1) {
    block0:
        (v2.i8, v3.i1) = evm_sdivo v0 v1;
        return (v2, v3);
}

func public %main(v0.i8, v1.i8) -> i8 {
    block0:
        (v2.i8, v3.i1) = usubo v0 v1;
        v4.i16 = sext v2 i16;
        v5.i8 = trunc v4 i8;
        (v6.i8, v7.i1) = call %helper v5 v1;
        v8.i8 = sdiv v6 v1;
        v9.i1 = not v3;
        br v9 block1 block2;

    block1:
        return v8;

    block2:
        return v6;
}
"#;

    let parsed = parse_module(source).expect("module should parse");
    let backend = evm_backend();
    let prepared = prepare_root(&parsed.module, &backend, find_func(&parsed.module, "main"))
        .expect("prepare should succeed");

    let mut writer = ModuleWriter::new(prepared.module());
    let dumped = writer.dump_string();
    let original = ModuleWriter::new(&parsed.module).dump_string();

    for illegal in [
        "i8",
        "i16",
        "usubo",
        "evm_sdivo",
        "sext",
        "trunc",
        " = sdiv ",
        " = not ",
    ] {
        assert!(
            !dumped.contains(illegal),
            "legalized EVM IR should not contain `{illegal}`:\n{dumped}"
        );
    }
    assert!(
        dumped.contains("evm_sdiv"),
        "signed division should be rewritten to evm_sdiv:\n{dumped}"
    );
    assert!(
        !dumped.contains(" = not "),
        "late cleanup may fold the legalized form further, but `not` must be eliminated:\n{dumped}"
    );
    assert!(
        original.contains("usubo") && original.contains("evm_sdivo"),
        "prepare should not mutate the original module:\n{original}"
    );

    for &func in prepared.funcs() {
        backend
            .lower_function(&prepared, func)
            .expect("prepared machine function should verify and lower");
    }
}

#[test]
fn lower_function_legalizes_call_closure_after_prepare_section() {
    let source = r#"
target = "evm-ethereum-osaka"

func private %helper(v0.i8) -> i8 {
    block0:
        v1.i8 = add v0 1.i8;
        return v1;
}

func public %main(v0.i8) -> i8 {
    block0:
        v1.i8 = call %helper v0;
        return v1;
}
"#;

    let parsed = parse_module(source).expect("module should parse");
    let backend = evm_backend();
    let prepared = prepare_root(&parsed.module, &backend, find_func(&parsed.module, "main"))
        .expect("prepare should legalize the full call closure");
    backend
        .lower_function(&prepared, find_func(prepared.module(), "main"))
        .expect("lowering should consume the prepared call closure");

    for func_name in ["main", "helper"] {
        let sig = prepared
            .module()
            .ctx
            .get_sig(find_func(prepared.module(), func_name))
            .unwrap_or_else(|| panic!("missing signature for %{func_name}"));
        assert_eq!(sig.args(), &[sonatina_ir::Type::I256]);
        assert_eq!(sig.ret_tys(), &[sonatina_ir::Type::I256]);
    }
    let original_sig = parsed
        .module
        .ctx
        .get_sig(find_func(&parsed.module, "main"))
        .expect("missing original main signature");
    assert_eq!(original_sig.args(), &[sonatina_ir::Type::I8]);
}

#[test]
fn lower_function_takes_inlined_zero_pointer_arguments() {
    let source = r#"
target = "evm-ethereum-osaka"

func private %identity(v0.*i256) -> *i256 {
    block0:
        return v0;
}

func public %main() -> i256 {
    block0:
        v0.*i256 = call %identity zero.*i256;
        v1.i256 = ptr_to_int v0 i256;
        return v1;
}
"#;

    let mut module = parse_module(source).expect("module should parse").module;
    Inliner::new(InlinerConfig::default()).run(&mut module);
    let inlined = ModuleWriter::new(&module).dump_string();
    assert!(inlined.contains("ptr_to_int zero.*i256"), "{inlined}");

    let backend = evm_backend();
    let main = find_func(&module, "main");
    let prepared = prepare_root(&module, &backend, main).expect("prepare should succeed");
    backend
        .lower_function(&prepared, main)
        .expect("lowering should take the zero pointer");
}

#[test]
fn prepare_section_rejects_external_calls() {
    let source = r#"
target = "evm-ethereum-osaka"

declare external %pair_add(i32, i32) -> i32;

func public %main() -> i32 {
    block0:
        v0.i32 = call %pair_add 1.i32 2.i32;
        return v0;
}
"#;

    let parsed = parse_module(source).expect("module should parse");
    let backend = evm_backend();
    let err = match prepare_root(&parsed.module, &backend, find_func(&parsed.module, "main")) {
        Ok(_) => panic!("prepare should reject external calls"),
        Err(err) => err,
    };
    assert!(err.contains("calls to external or declaration-only function %pair_add"));
}

#[test]
fn prepare_section_rejects_call_arity_above_16() {
    let ret_tys = std::iter::repeat_n("i32", 17)
        .collect::<Vec<_>>()
        .join(", ");
    let ret_values = (0..17)
        .map(|idx| format!("{idx}.i32"))
        .collect::<Vec<_>>()
        .join(", ");
    let call_results = (0..17)
        .map(|idx| format!("v{idx}.i32"))
        .collect::<Vec<_>>()
        .join(", ");
    let source = format!(
        r#"
target = "evm-ethereum-osaka"

func public %pair_many() -> ({ret_tys}) {{
    block0:
        return ({ret_values});
}}

func public %main() -> i32 {{
    block0:
        ({call_results}) = call %pair_many;
        return v0;
}}
"#
    );

    let parsed = parse_module(&source).expect("module should parse");
    let backend = evm_backend();
    let err = match prepare_root(&parsed.module, &backend, find_func(&parsed.module, "main")) {
        Ok(_) => panic!("prepare should reject calls with more than 16 results"),
        Err(err) => err,
    };
    assert!(err.contains("supports at most 16"));
}

#[test]
fn compile_object_legalizes_checked_evm_divmod_and_overflow_ops() {
    let source = r#"
target = "evm-ethereum-osaka"

func public %main(v0.i8, v1.i8) -> i8 {
    block0:
        (v2.i8, v3.i1) = evm_udivo v0 v1;
        (v4.i8, v5.i1) = evm_smodo v2 v1;
        (v6.i8, v7.i1) = smulo v4 v2;
        br v3 block1 block2;

    block1:
        return v6;

    block2:
        return v4;
}

object @O {
  section runtime {
    entry %main;
  }
}
"#;

    let parsed = parse_module(source).expect("module should parse");
    let backend = evm_backend();
    let opts = CompileOptions {
        fixup_policy: PushWidthPolicy::MinimalRelax,
        emit_symtab: false,
        emit_observability: false,
        emit_lowering: false,
        emit_geas: false,
        verifier_cfg: VerifierConfig::for_level(VerificationLevel::Fast),
    };

    compile_object(&parsed.module, &backend, "O", &opts)
        .expect("object compilation should legalize checked EVM div/mod and overflow ops");
}

#[test]
fn late_return_cleanup_preserves_private_section_roots() {
    let module = parse_module(
        r#"
target = "evm-ethereum-osaka"
func private %entry() -> i256 {
block0:
    return 42.i256;
}
func private %included(v0.i256) -> i256 {
block0:
    return v0;
}
"#,
    )
    .unwrap()
    .module;
    let entry = find_func(&module, "entry");
    let included = find_func(&module, "included");
    let work = SectionWorkModule::from_roots(&module, entry, &[included], &[]);
    let prepared = evm_backend()
        .with_late_cleanup_optimizations(true)
        .prepare_section(work)
        .unwrap();
    for function in [entry, included] {
        assert_eq!(
            prepared
                .module()
                .ctx
                .func_sig(function, |sig| sig.ret_tys().len()),
            1
        );
    }
    let config = VerifierConfig::for_level(VerificationLevel::Full);
    assert!(sonatina_verifier::verify_module(prepared.module(), &config).is_ok());
}

#[test]
fn late_return_cleanup_preserves_private_root_arguments() {
    let module = parse_module(
        r#"
target = "evm-ethereum-osaka"
func private %echo(v0.i256) -> i256 {
block0:
    evm_sstore 0.i256 1.i256;
    return v0;
}
func private %entry(v0.i256) {
block0:
    v1.i256 = call %echo v0;
    return;
}
func private %included(v0.i256) {
block0:
    v1.i256 = call %echo v0;
    return;
}
"#,
    )
    .unwrap()
    .module;
    let entry = find_func(&module, "entry");
    let included = find_func(&module, "included");
    let helper = find_func(&module, "echo");
    let prepared = evm_backend()
        .with_late_cleanup_optimizations(true)
        .prepare_section(SectionWorkModule::from_roots(
            &module,
            entry,
            &[included],
            &[],
        ))
        .unwrap();
    for root in [entry, included] {
        assert_eq!(
            prepared.module().ctx.func_sig(root, |sig| sig.args().len()),
            1
        );
    }
    assert_eq!(
        prepared
            .module()
            .ctx
            .func_sig(helper, |sig| (sig.args().len(), sig.ret_tys().len())),
        (0, 0)
    );
    let config = VerifierConfig::for_level(VerificationLevel::Full);
    assert!(sonatina_verifier::verify_module(prepared.module(), &config).is_ok());
}
