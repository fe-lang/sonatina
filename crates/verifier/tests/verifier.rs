use sonatina_ir::{
    Function, GlobalVariableData, I256, Immediate, InstDowncastMut, InstId, Linkage, Signature,
    Type, Value, ValueId,
    builder::ModuleBuilder,
    global_variable::GvInitializer,
    inst::{
        arith::Add,
        control_flow::BrTable,
        data::{Gep, Mload, Mstore},
    },
    ir_writer::ModuleWriter,
    isa::{evm::Evm, wasm32::Wasm32},
    module::{FuncRef, ModuleCtx},
    types::CompoundTypeRef,
};
use sonatina_parser::parse_module;
use sonatina_triple::TargetTriple;
use sonatina_verifier::{
    DiagnosticCode, ModuleBuilderVerifyExt, ParseVerifyError, VerificationLevel,
    VerificationReport, VerifierConfig, build_and_verify, parse_and_verify_module,
    verify_function_signature, verify_module, verify_module_invariants,
};

fn has_code(report: &VerificationReport, code: &str) -> bool {
    report
        .diagnostics
        .iter()
        .any(|diagnostic| diagnostic.code.as_str() == code)
}

fn has_message(report: &VerificationReport, message: &str) -> bool {
    report
        .diagnostics
        .iter()
        .any(|diagnostic| diagnostic.message == message)
}

fn diagnostic_fingerprint(report: &VerificationReport) -> Vec<String> {
    report
        .diagnostics
        .iter()
        .map(|diagnostic| {
            let notes = diagnostic
                .notes
                .iter()
                .map(|note| note.message.as_str())
                .collect::<Vec<_>>()
                .join("|");
            format!(
                "{}|{}|{}|{}",
                diagnostic.code.as_str(),
                diagnostic.primary,
                diagnostic.message,
                notes
            )
        })
        .collect()
}

fn next_missing_compound_ref(module: &sonatina_ir::Module) -> CompoundTypeRef {
    module.ctx.with_ty_store(|store| {
        let next_ref = store
            .all_compound_refs()
            .map(|cmpd_ref| cmpd_ref.as_u32())
            .max()
            .expect("at least one compound type must exist")
            + 1;
        CompoundTypeRef::from_u32(next_ref)
    })
}

#[test]
fn parse_and_verify_module_reports_parse_errors() {
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let err = match parse_and_verify_module("this is not valid sonatina ir", &cfg) {
        Ok(_) => panic!("invalid source should fail parse"),
        Err(err) => err,
    };
    assert!(matches!(err, ParseVerifyError::Parse(_)));
}

#[test]
fn native_float_ops_require_matching_float_operands_and_results() {
    let cfg = VerifierConfig::for_level(VerificationLevel::Full);
    for (body, code) in [
        ("v2.i32 = fadd v0 v1;\n    return v2;", "IR0600"),
        ("v2.f32 = fadd v0 v1;\n    return v2;", "IR0600"),
        ("v2.f32 = feq v0 v1;\n    return v2;", "IR0601"),
    ] {
        let (params, ret) = if body.contains("v2.i32") {
            ("v0.i32, v1.i32", "i32")
        } else if body.contains("v1") && body.contains("fadd") {
            ("v0.f32, v1.f64", "f32")
        } else {
            ("v0.f32, v1.f32", "f32")
        };
        let src = format!(
            "target = \"x86_64-unknown-native\"\nfunc public %bad({params}) -> {ret} {{\nblock0:\n    {body}\n}}\n"
        );
        let parsed = parse_module(&src).expect("invalid float instruction should parse");
        let report = verify_module(&parsed.module, &cfg);
        assert!(has_code(&report, code), "expected {code}: {report}");
    }
}

#[test]
fn evm_float_types_are_rejected_by_target_layout() {
    let parsed =
        parse_module("target = \"evm-ethereum-london\"\ntype @float_pair = {f32, f64};\n").unwrap();
    let report = verify_module(
        &parsed.module,
        &VerifierConfig::for_level(VerificationLevel::Full),
    );
    assert!(
        has_message(
            &report,
            "floating-point types are unsupported by the EVM target"
        ),
        "{report}"
    );
}

#[test]
fn evm_primitive_float_signatures_and_values_are_rejected() {
    let sources = [
        "target = \"evm-ethereum-london\"\nfunc public %identity(v0.f32) -> f32 {\nblock0:\n    return v0;\n}\n",
        "target = \"evm-ethereum-london\"\nfunc public %value() -> i32 {\nblock0:\n    v0.f32 = bitcast 0.i32 f32;\n    return 0.i32;\n}\n",
    ];
    for source in sources {
        let parsed = parse_module(source).unwrap();
        let report = verify_module(
            &parsed.module,
            &VerifierConfig::for_level(VerificationLevel::Full),
        );
        assert!(
            has_message(
                &report,
                "floating-point types are unsupported by the EVM target"
            ),
            "{report}"
        );
    }
}

#[test]
fn targets_without_float_support_reject_all_float_storage() {
    let cfg = VerifierConfig::for_level(VerificationLevel::Full);
    for target in [
        "evm-ethereum-london",
        "wasm32-unknown-native",
        "riscv64im-succinct-zkvm-elf",
    ] {
        for source in [
            "global private const f32 $x = 1.5;",
            "global private f64 $x;",
            "type @Nested = { [f32; 2] };",
            "func public %f(v0.*f32) {\nblock0:\n    return;\n}",
            "func public %f(v0.f64) -> f64 {\nblock0:\n    return v0;\n}",
            "func public %f(v0.i32) -> i32 {\nblock0:\n    v1.f32 = bitcast v0 f32;\n    return v0;\n}",
        ] {
            let src = format!("target = \"{target}\"\n{source}\n");
            let parsed = parse_module(&src).unwrap();
            let report = verify_module(&parsed.module, &cfg);
            assert!(
                report
                    .errors()
                    .any(|err| err.message.contains("floating-point types are unsupported")),
                "{src}\n{report}"
            );
        }
    }
}

#[test]
fn sparse_block_ids_parse_verify_and_roundtrip() {
    let source = include_str!("fixtures/sparse_blocks.sntn");
    for target in ["evm-ethereum-london", "aarch64-unknown-native"] {
        let source = source.replace("evm-ethereum-london", target);
        for level in [VerificationLevel::Standard, VerificationLevel::Full] {
            let cfg = VerifierConfig::for_level(level);
            let parsed = parse_and_verify_module(&source, &cfg)
                .unwrap_or_else(|err| panic!("sparse blocks should verify for {target}: {err:?}"));
            for (func_ref, expected) in parsed
                .module
                .funcs()
                .into_iter()
                .zip([vec![7, 42, 19, 90, 63], vec![11, 3, 40, 27]])
            {
                parsed.module.func_store.view(func_ref, |func| {
                    let blocks: Vec<_> = func
                        .layout
                        .iter_block()
                        .map(|block| block.as_u32())
                        .collect();
                    assert_eq!(blocks, expected);
                    assert_eq!(func.dfg.block_ids().count(), blocks.len());
                });
            }
            let text =
                ModuleWriter::with_debug_provider(&parsed.module, &parsed.debug).dump_string();
            let reparsed = parse_and_verify_module(&text, &cfg).expect("roundtrip should verify");
            assert_eq!(
                ModuleWriter::with_debug_provider(&reparsed.module, &reparsed.debug).dump_string(),
                text
            );
        }
    }
}

#[test]
fn standalone_signature_verification_enforces_the_module_abi_rules() {
    let module = parse_module(
        r#"
target = "evm-ethereum-osaka"
declare external %consume(objref<i64>);
"#,
    )
    .unwrap()
    .module;
    let function = module.funcs()[0];
    let config = VerifierConfig::default();
    let signature = verify_function_signature(&module.ctx, function, &config);
    let whole_module = verify_module_invariants(&module, &config);
    assert!(signature.has_errors());
    assert_eq!(
        diagnostic_fingerprint(&signature),
        diagnostic_fingerprint(&whole_module)
    );
    let missing = verify_function_signature(&module.ctx, FuncRef::from_u32(u32::MAX - 1), &config);
    assert!(has_message(&missing, "function has no declared signature"));
}

#[test]
fn parse_and_verify_module_reports_verification_errors() {
    let src = r#"
target = "evm-ethereum-london"

declare external %callee(i32, i32) -> i32;

func public %caller() -> unit {
    block0:
        v0.i32 = call %callee 1.i32;
        return;
}
"#;

    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let err = match parse_and_verify_module(src, &cfg) {
        Ok(_) => panic!("source should fail verifier"),
        Err(err) => err,
    };
    let ParseVerifyError::Verify(report) = err else {
        panic!("expected verifier error");
    };
    assert!(has_code(&report, "IR0603"), "expected IR0603, got {report}");
}

#[test]
fn build_and_verify_reports_invalid_builder_module() {
    let triple = TargetTriple::parse("evm-ethereum-london").expect("valid target triple");
    let isa = Evm::new(triple);
    let builder = ModuleBuilder::new(ModuleCtx::new(&isa));
    builder
        .declare_function(Signature::new_unit("main", Linkage::Public, &[]))
        .expect("declaration should succeed");

    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = match build_and_verify(builder, &cfg) {
        Ok(_) => panic!("module should fail verification"),
        Err(report) => report,
    };
    assert!(has_code(&report, "IR0105"), "expected IR0105, got {report}");
}

#[test]
fn build_verified_extension_accepts_valid_builder_module() {
    let triple = TargetTriple::parse("evm-ethereum-london").expect("valid target triple");
    let isa = Evm::new(triple);
    let builder = ModuleBuilder::new(ModuleCtx::new(&isa));
    builder
        .declare_function(Signature::new_single(
            "decl",
            Linkage::External,
            &[Type::I32],
            Type::I32,
        ))
        .expect("declaration should succeed");

    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let module = builder
        .build_verified(&cfg)
        .expect("external declaration should verify");
    assert_eq!(module.funcs().len(), 1);
}

#[test]
fn valid_module_is_ok() {
    let src = r#"
target = "evm-ethereum-london"

func public %ok(v0.i32) -> i32 {
    block0:
        v1.i32 = add v0 1.i32;
        return v1;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Full);
    let report = verify_module(&parsed.module, &cfg);

    assert!(report.is_ok(), "expected no verifier errors, got {report}");
}

#[test]
fn public_signature_with_enum_is_rejected() {
    let src = r#"
target = "evm-ethereum-osaka"

type @OptionI256 = enum {
    #None,
    #Some(i256),
};

func public %bad(v0.@OptionI256) -> @OptionI256 {
block0:
    return v0;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);
    assert!(
        has_code(&report, "IR0610"),
        "expected invalid signature, got {report}"
    );
}

#[test]
fn enum_extract_without_variant_proof_is_rejected() {
    let src = r#"
target = "evm-ethereum-osaka"

type @OptionI256 = enum {
    #None,
    #Some(i256),
};

func private %bad(v0.@OptionI256) -> i256 {
block0:
    v1.i256 = enum.extract v0 #Some 0.i8;
    return v1;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);
    assert!(
        has_code(&report, "IR0600"),
        "expected enum.extract verification failure, got {report}"
    );
}

#[test]
fn dominating_enum_assert_variant_proves_value_extract() {
    let src = r#"
target = "evm-ethereum-osaka"

type @OptionI256 = enum {
    #None,
    #Some(i256),
};

func private %ok(v0.@OptionI256, v1.i1) -> i256 {
block0:
    enum.assert_variant v0 #Some;
    br v1 block1 block2;

block1:
    v2.i256 = enum.extract v0 #Some 0.i8;
    return v2;

block2:
    return 0.i256;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);
    assert!(report.is_ok(), "expected no verifier errors, got {report}");
}

#[test]
fn non_dominating_enum_assert_variant_does_not_prove_value_extract() {
    let src = r#"
target = "evm-ethereum-osaka"

type @OptionI256 = enum {
    #None,
    #Some(i256),
};

func private %bad(v0.@OptionI256, v1.i1) -> i256 {
block0:
    br v1 block1 block2;

block1:
    enum.assert_variant v0 #Some;
    jump block3;

block2:
    jump block3;

block3:
    v2.i256 = enum.extract v0 #Some 0.i8;
    return v2;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);
    assert!(
        has_code(&report, "IR0600"),
        "expected enum.extract verification failure without dominating proof, got {report}"
    );
}

#[test]
fn dominating_assert_for_other_variant_does_not_prove_value_extract() {
    let src = r#"
target = "evm-ethereum-osaka"

type @OptionI256 = enum {
    #None,
    #Some(i256),
};

func private %bad(v0.@OptionI256) -> i256 {
block0:
    enum.assert_variant v0 #None;
    jump block1;

block1:
    v1.i256 = enum.extract v0 #Some 0.i8;
    return v1;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);
    assert!(
        has_code(&report, "IR0600"),
        "expected enum.extract verification failure with wrong variant proof, got {report}"
    );
}

#[test]
fn dominating_assert_for_other_value_does_not_prove_value_extract() {
    let src = r#"
target = "evm-ethereum-osaka"

type @OptionI256 = enum {
    #None,
    #Some(i256),
};

func private %bad(v0.@OptionI256) -> i256 {
block0:
    v1.@OptionI256 = enum.make @OptionI256 #Some (1.i256);
    enum.assert_variant v1 #Some;
    jump block1;

block1:
    v2.i256 = enum.extract v0 #Some 0.i8;
    return v2;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);
    assert!(
        has_code(&report, "IR0600"),
        "expected enum.extract verification failure with wrong value proof, got {report}"
    );
}

#[test]
fn enum_assert_variant_ref_proves_object_field_load() {
    let src = r#"
target = "evm-ethereum-osaka"

type @OptionI256 = enum {
    #None,
    #Some(i256),
};

func private %ok(v0.objref<@OptionI256>) -> i256 {
block0:
    v1.objref<@OptionI256> = enum.assert_variant_ref v0 #Some;
    v2.objref<i256> = enum.proj v1 #Some 0.i8;
    v3.i256 = obj.load v2;
    return v3;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);
    assert!(report.is_ok(), "expected no verifier errors, got {report}");
}

#[test]
fn branch_proven_active_variant_does_not_imply_payload_init() {
    let src = r#"
target = "evm-ethereum-osaka"

type @OptionI256 = enum {
    #None,
    #Some(i256),
};

func private %bad() -> i256 {
block0:
    v0.objref<@OptionI256> = obj.alloc @OptionI256;
    enum.set_tag v0 #Some;
    v1.enumtag(@OptionI256) = enum.get_tag v0;
    br_table v1 block2 (1.enumtag(@OptionI256) block1) (0.enumtag(@OptionI256) block2);

block1:
    v2.objref<i256> = enum.proj v0 #Some 0.i8;
    v3.i256 = obj.load v2;
    return v3;

block2:
    return 0.i256;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);
    assert!(
        has_code(&report, "IR0600"),
        "expected enum payload load verification failure without payload store, got {report}"
    );
}

#[test]
fn branch_proven_variant_with_same_block_store_proves_object_field_load() {
    let src = r#"
target = "evm-ethereum-osaka"

type @OptionI256 = enum {
    #None,
    #Some(i256),
};

func private %ok(v0.objref<@OptionI256>, v1.i256) -> i256 {
block0:
    v2.enumtag(@OptionI256) = enum.get_tag v0;
    br_table v2 block2 (1.enumtag(@OptionI256) block1) (0.enumtag(@OptionI256) block2);

block1:
    v3.objref<i256> = enum.proj v0 #Some 0.i8;
    obj.store v3 v1;
    v4.i256 = obj.load v3;
    return v4;

block2:
    return 0.i256;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);
    assert!(report.is_ok(), "expected no verifier errors, got {report}");
}

/// `%entry` asserts `v0` is `Some`, then runs `effect` and reads the payload
/// through `projected`, the assertion's result `v1` or its operand `v0`.
fn assertion_entry(effect: &str, projected: &str) -> String {
    format!(
        r#"
target = "evm-ethereum-osaka"

type @OptionI256 = enum {{
    #None,
    #Some(i256),
}};

func private %retag(v0.objref<@OptionI256>) -> unit {{
block0:
    enum.set_tag v0 #None;
    return;
}}

func private %entry(v0.objref<@OptionI256>) -> i256 {{
block0:
    v1.objref<@OptionI256> = enum.assert_variant_ref v0 #Some;
    {effect}
    v2.objref<i256> = enum.proj {projected} #Some 0.i8;
    v3.i256 = obj.load v2;
    return v3;
}}
"#
    )
}

// What `enum.assert_variant_ref` proves of its operand's object ends at a
// write or call that may change it. A payload view of its result takes the
// assertion to every read.
#[test]
fn enum_assert_variant_ref_holds_for_payload_views_of_its_result() {
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    for effect in ["enum.set_tag v0 #None;", "call %retag v0;"] {
        let parsed = parse_module(&assertion_entry(effect, "v0")).expect("module should parse");
        let report = verify_module(&parsed.module, &cfg);
        assert!(has_code(&report, "IR0600"), "{effect}: {report}");
        let parsed = parse_module(&assertion_entry(effect, "v1")).expect("module should parse");
        let report = verify_module(&parsed.module, &cfg);
        assert!(report.is_ok(), "{effect}: {report}");
    }
}

#[test]
fn same_block_tag_write_and_field_store_prove_enum_field_load() {
    let src = r#"
target = "evm-ethereum-osaka"

type @OptionI256 = enum {
    #None,
    #Some(i256),
};

func private %ok(v0.objref<@OptionI256>, v1.i256) -> i256 {
block0:
    enum.set_tag v0 #Some;
    v2.objref<i256> = enum.proj v0 #Some 0.i8;
    obj.store v2 v1;
    v3.i256 = obj.load v2;
    return v3;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);
    assert!(report.is_ok(), "expected no verifier errors, got {report}");
}

#[test]
fn multi_return_functions_and_calls_verify() {
    let src = r#"
target = "evm-ethereum-london"

func private %pair_add(v0.i32, v1.i32) -> (i32, i1) {
    block0:
        (v2.i32, v3.i1) = uaddo v0 v1;
        return (v2, v3);
}

func public %caller(v0.i32, v1.i32) -> (i32, i1) {
    block0:
        (v2.i32, v3.i1) = call %pair_add v0 v1;
        return (v2, v3);
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Full);
    let report = verify_module(&parsed.module, &cfg);

    assert!(report.is_ok(), "expected no verifier errors, got {report}");
}

#[test]
fn multi_return_mismatches_are_reported() {
    let src = r#"
target = "evm-ethereum-london"

declare external %pair_add(i32, i32) -> (i32, i1);

func public %caller() -> i32 {
    block0:
        v0.i32 = call %pair_add 1.i32 2.i32;
        return v0;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(has_code(&report, "IR0601"), "expected IR0601, got {report}");
}

#[test]
fn multi_return_call_result_type_mismatch_is_reported() {
    let src = r#"
target = "evm-ethereum-london"

declare external %pair_add(i32, i32) -> (i32, i1);

func public %caller() -> unit {
    block0:
        (v0.i1, v1.i32) = call %pair_add 1.i32 2.i32;
        return;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(has_code(&report, "IR0601"), "expected IR0601, got {report}");
}

#[test]
fn multi_return_value_mismatches_are_reported() {
    let src = r#"
target = "evm-ethereum-london"

func public %bad_arity() -> (i32, i1) {
    block0:
        return 0.i32;
}

func public %bad_type() -> (i32, i1) {
    block0:
        return (0.i1, 0.i1);
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(has_code(&report, "IR0604"), "expected IR0604, got {report}");
}

#[test]
fn private_objref_helpers_verify() {
    let src = r#"
target = "evm-ethereum-london"

type @pair = { i256, i256 };

func private %make_pair(v0.i256, v1.i256) -> objref<@pair> {
    block0:
        v2.objref<@pair> = obj.alloc @pair;
        v3.objref<i256> = obj.proj v2 0.i8;
        obj.store v3 v0;
        v4.objref<i256> = obj.proj v2 1.i8;
        obj.store v4 v1;
        return v2;
}

func private %sum_pair(v0.objref<@pair>) -> i256 {
    block0:
        v1.objref<i256> = obj.proj v0 0.i8;
        v2.i256 = obj.load v1;
        v3.objref<i256> = obj.proj v0 1.i8;
        v4.i256 = obj.load v3;
        v5.i256 = add v2 v4;
        return v5;
}

func public %entry(v0.i256, v1.i256) -> i256 {
    block0:
        v2.objref<@pair> = call %make_pair v0 v1;
        v3.i256 = call %sum_pair v2;
        return v3;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Full);
    let report = verify_module(&parsed.module, &cfg);

    assert!(report.is_ok(), "expected no verifier errors, got {report}");
}

#[test]
fn const_load_rejects_pointer_payloads() {
    let src = r#"
target = "evm-ethereum-london"

func private %bad(v0.constref<*i256>) -> unit {
    block0:
        v1.*i256 = const.load v0;
        return;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Full);
    let report = verify_module(&parsed.module, &cfg);

    assert!(has_code(&report, "IR0600"), "expected IR0600, got {report}");
    assert!(
        has_message(
            &report,
            "const.load does not support pointer-typed const data"
        ),
        "expected pointer payload diagnostic, got {report}"
    );
}

#[test]
fn const_load_rejects_reference_payloads() {
    let src = r#"
target = "evm-ethereum-london"

func private %bad(v0.constref<objref<i256>>) -> unit {
    block0:
        v1.objref<i256> = const.load v0;
        return;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Full);
    let report = verify_module(&parsed.module, &cfg);

    assert!(has_code(&report, "IR0600"), "expected IR0600, got {report}");
    assert!(
        has_message(
            &report,
            "const.load does not support reference or enum-tag const data"
        ),
        "expected reference payload diagnostic, got {report}"
    );
}

#[test]
fn const_load_rejects_enum_tag_payloads() {
    let src = r#"
target = "evm-ethereum-osaka"

type @OptionI256 = enum {
    #None,
    #Some(i256),
};

func private %bad(v0.constref<enumtag(@OptionI256)>) -> unit {
    block0:
        v1.enumtag(@OptionI256) = const.load v0;
        return;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Full);
    let report = verify_module(&parsed.module, &cfg);

    assert!(has_code(&report, "IR0600"), "expected IR0600, got {report}");
    assert!(
        has_message(
            &report,
            "const.load does not support reference or enum-tag const data"
        ),
        "expected enum-tag payload diagnostic, got {report}"
    );
}

#[test]
fn public_objref_signature_is_rejected() {
    let src = r#"
target = "evm-ethereum-london"

type @pair = { i256, i256 };

func public %entry(v0.objref<@pair>) -> i256 {
    block0:
        v1.objref<i256> = obj.proj v0 0.i8;
        v2.i256 = obj.load v1;
        return v2;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(
        report.diagnostics.iter().any(|diagnostic| diagnostic
            .message
            .contains("must not expose object references")),
        "expected objref signature rejection, got {report}"
    );
}

#[test]
fn private_section_entry_objref_signature_is_rejected() {
    let src = r#"
target = "evm-ethereum-london"

type @pair = { i256, i256 };

func private %entry(v0.objref<@pair>) -> i256 {
    block0:
        v1.objref<i256> = obj.proj v0 0.i8;
        v2.i256 = obj.load v1;
        return v2;
}

object @Contract {
  section runtime {
    entry %entry;
  }
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(
        report.diagnostics.iter().any(|diagnostic| diagnostic
            .message
            .contains("section entry signatures must not expose object references")),
        "expected section-entry objref rejection, got {report}"
    );
}

#[test]
fn declaration_only_section_entry_is_rejected() {
    let src = r#"
target = "evm-ethereum-london"

declare external %entry();

object @Contract {
  section runtime {
    entry %entry;
  }
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(
        report.diagnostics.iter().any(|diagnostic| diagnostic
            .message
            .contains("section entry must reference a defined function body")),
        "expected declaration-only section entry rejection, got {report}"
    );
}

#[test]
fn bitcast_objref_is_rejected() {
    let src = r#"
target = "evm-ethereum-london"

type @pair = { i256, i256 };

func private %f(v0.objref<@pair>) -> *@pair {
    block0:
        v1.*@pair = bitcast v0 *@pair;
        return v1;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(
        report.diagnostics.iter().any(|diagnostic| diagnostic
            .message
            .contains("bitcast does not allow object-reference types")),
        "expected objref bitcast rejection, got {report}"
    );
}

#[test]
fn missing_terminator_is_reported() {
    let src = r#"
target = "evm-ethereum-london"

func public %missing_term() -> unit {
    block0:
        v0.i32 = add 1.i32 2.i32;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(has_code(&report, "IR0201"), "expected IR0201, got {report}");
}

#[test]
fn branch_condition_type_is_checked() {
    let src = r#"
target = "evm-ethereum-london"

func public %bad_br() -> unit {
    block0:
        br 1.i32 block1 block1;

    block1:
        return;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(has_code(&report, "IR0600"), "expected IR0600, got {report}");
}

#[test]
fn cmp_result_type_is_checked() {
    let src = r#"
target = "evm-ethereum-london"

func public %bad_cmp_result() -> unit {
    block0:
        v0.i256 = lt 1.i256 2.i256;
        return;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(has_code(&report, "IR0601"), "expected IR0601, got {report}");
}

#[test]
fn uaddo_result_types_are_checked() {
    let src = r#"
target = "evm-ethereum-london"

func public %bad_uaddo(v0.i32, v1.i32) -> unit {
    block0:
        (v2.i32, v3.i32) = uaddo v0 v1;
        return;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(has_code(&report, "IR0601"), "expected IR0601, got {report}");
}

#[test]
fn other_overflow_ops_result_types_are_checked() {
    let src = r#"
target = "evm-ethereum-london"

func public %bad_ssubo(v0.i32, v1.i32) -> unit {
    block0:
        (v2.i32, v3.i32) = ssubo v0 v1;
        return;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(has_code(&report, "IR0601"), "expected IR0601, got {report}");
}

#[test]
fn saturating_result_types_are_checked() {
    let src = r#"
target = "evm-ethereum-london"

func public %bad_uaddsat(v0.i32, v1.i32) -> unit {
    block0:
        v2.i1 = uaddsat v0 v1;
        return;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(has_code(&report, "IR0601"), "expected IR0601, got {report}");
}

#[test]
fn saturating_ops_reject_i1_operands() {
    let src = r#"
target = "evm-ethereum-london"

func public %bad_i1(v0.i1, v1.i1) -> unit {
    block0:
        v2.i1 = uaddsat v0 v1;
        return;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(has_code(&report, "IR0600"), "expected IR0600, got {report}");
}

#[test]
fn bswap_rejects_i1_and_mismatched_results() {
    let src = r#"
target = "evm-ethereum-london"

func public %bad_i1(v0.i1) -> unit {
    block0:
        v1.i1 = bswap v0;
        return;
}

func public %bad_result(v0.i32) -> unit {
    block0:
        v1.i64 = bswap v0;
        return;
}

func public %bad_operand(v0.*i32) -> unit {
    block0:
        v1.*i32 = bswap v0;
        return;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(
        has_message(&report, "bswap does not support i1 operands"),
        "expected the i1 rejection, got {report}"
    );
    assert!(
        has_message(&report, "bswap operand must be integral"),
        "expected the pointer rejection, got {report}"
    );
    assert!(has_code(&report, "IR0601"), "expected IR0601, got {report}");
}

#[test]
fn bswap_accepts_every_integer_width_from_i8() {
    let src = r#"
target = "evm-ethereum-london"

func public %widths(v0.i8, v1.i16, v2.i32, v3.i64, v4.i128, v5.i256) -> unit {
    block0:
        v6.i8 = bswap v0;
        v7.i16 = bswap v1;
        v8.i32 = bswap v2;
        v9.i64 = bswap v3;
        v10.i128 = bswap v4;
        v11.i256 = bswap v5;
        return;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(!report.has_errors(), "unexpected errors: {report}");
}

#[test]
fn bit_counts_accept_every_integer_width() {
    let src = r#"
target = "evm-ethereum-london"

func public %widths(v0.i1, v1.i8, v2.i16, v3.i32, v4.i64, v5.i128, v6.i256) -> unit {
    block0:
        v7.i1 = clz v0;
        v8.i8 = ctz v1;
        v9.i16 = clz v2;
        v10.i32 = ctz v3;
        v11.i64 = clz v4;
        v12.i128 = ctz v5;
        v13.i256 = clz v6;
        return;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(!report.has_errors(), "unexpected errors: {report}");
}

#[test]
fn bit_counts_reject_pointers_and_mismatched_results() {
    let src = r#"
target = "evm-ethereum-london"

func public %bad_result(v0.i32) -> unit {
    block0:
        v1.i64 = clz v0;
        return;
}

func public %bad_operand(v0.*i32) -> unit {
    block0:
        v1.*i32 = ctz v0;
        return;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(
        has_message(&report, "ctz operand must be integral"),
        "expected the pointer rejection, got {report}"
    );
    assert!(has_code(&report, "IR0601"), "expected IR0601, got {report}");
}

#[test]
fn evm_checked_divmod_result_types_are_checked() {
    let src = r#"
target = "evm-ethereum-london"

func public %bad_evm_sdivo(v0.i32, v1.i32) -> unit {
    block0:
        (v2.i32, v3.i32) = evm_sdivo v0 v1;
        return;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(has_code(&report, "IR0601"), "expected IR0601, got {report}");
}

#[test]
fn evm_saturating_ops_reject_i256_width_type() {
    let src = r#"
target = "evm-ethereum-london"

func public %bad_evm_uaddsat(v0.i256, v1.i256) -> unit {
    block0:
        v2.i256 = evm_uaddsat v0 v1 i256;
        return;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(has_code(&report, "IR0600"), "expected IR0600, got {report}");
}

#[test]
fn uaddo_missing_results_are_checked() {
    let src = r#"
target = "evm-ethereum-london"

func public %bad_uaddo(v0.i32, v1.i32) -> unit {
    block0:
        uaddo v0 v1;
        return;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(has_code(&report, "IR0601"), "expected IR0601, got {report}");
}

#[test]
fn uaddo_extra_results_are_checked() {
    let src = r#"
target = "evm-ethereum-london"

func public %bad_uaddo(v0.i32, v1.i32) -> unit {
    block0:
        (v2.i32, v3.i1, v4.i1) = uaddo v0 v1;
        return;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(has_code(&report, "IR0601"), "expected IR0601, got {report}");
}

#[test]
fn multi_result_metadata_mismatch_is_reported() {
    let src = r#"
target = "evm-ethereum-london"

func public %ok_uaddo(v0.i32, v1.i32) -> unit {
    block0:
        (v2.i32, v3.i1) = uaddo v0 v1;
        return;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let module = parsed.module;
    let func_ref = module.funcs()[0];

    module.func_store.modify(func_ref, |func| {
        let entry = func.layout.entry_block().expect("entry block must exist");
        let inst = func
            .layout
            .first_inst_of(entry)
            .expect("uaddo must be first inst");
        let results = func.dfg.inst_results(inst).to_vec();
        let bad = results[1];
        let Value::Inst { result_idx, .. } = &mut func.dfg.values[bad] else {
            panic!("expected instruction result");
        };
        *result_idx = 0;
    });

    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&module, &cfg);

    assert!(has_code(&report, "IR0701"), "expected IR0701, got {report}");
}

#[test]
fn multi_result_metadata_mismatch_is_reported_in_fast_mode() {
    let src = r#"
target = "evm-ethereum-london"

func public %ok_uaddo(v0.i32, v1.i32) -> unit {
    block0:
        (v2.i32, v3.i1) = uaddo v0 v1;
        return;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let module = parsed.module;
    let func_ref = module.funcs()[0];

    module.func_store.modify(func_ref, |func| {
        let entry = func.layout.entry_block().expect("entry block must exist");
        let inst = func
            .layout
            .first_inst_of(entry)
            .expect("uaddo must be first inst");
        let results = func.dfg.inst_results(inst).to_vec();
        let bad = results[1];
        let Value::Inst { result_idx, .. } = &mut func.dfg.values[bad] else {
            panic!("expected instruction result");
        };
        *result_idx = 0;
    });

    let cfg = VerifierConfig::for_level(VerificationLevel::Fast);
    let report = verify_module(&module, &cfg);

    assert!(has_code(&report, "IR0701"), "expected IR0701, got {report}");
}

#[test]
fn branch_table_without_destinations_is_rejected() {
    let src = r#"
target = "evm-ethereum-london"

func public %bad_brt(v0.i32) -> unit {
    block0:
        br_table v0 block1;

    block1:
        return;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let module = parsed.module;
    let func_ref = module.funcs()[0];

    module.func_store.modify(func_ref, |func| {
        let entry = func.layout.entry_block().expect("entry block must exist");
        let term = func
            .layout
            .last_inst_of(entry)
            .expect("entry terminator must exist");
        let inst_set = func.inst_set();
        let inst = func.dfg.inst_mut(term);
        let br_table =
            <&mut BrTable as InstDowncastMut>::downcast_mut(inst_set, inst).expect("br_table");

        *br_table.default_mut() = None;
        br_table.table_mut().clear();
    });

    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&module, &cfg);

    assert!(has_code(&report, "IR0302"), "expected IR0302, got {report}");
}

#[test]
fn call_arity_is_checked() {
    let src = r#"
target = "evm-ethereum-london"

declare external %callee(i32, i32) -> i32;

func public %caller() -> unit {
    block0:
        v0.i32 = call %callee 1.i32;
        return;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(has_code(&report, "IR0603"), "expected IR0603, got {report}");
}

#[test]
fn declared_inst_arity_is_checked() {
    let src = r#"
target = "evm-ethereum-london"

func public %bad_gep(v0.*i32) -> *i32 {
    block0:
        v1.*i32 = gep v0 0.i32;
        return v1;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let module = parsed.module;
    let func_ref = module.funcs()[0];

    module.func_store.modify(func_ref, |func| {
        let block = func.layout.entry_block().expect("entry block must exist");
        let inst = func
            .layout
            .first_inst_of(block)
            .expect("first instruction must exist");
        let inst_set = func.inst_set();
        let inst_data = func.dfg.inst_mut(inst);
        let gep = <&mut Gep as InstDowncastMut>::downcast_mut(inst_set, inst_data).expect("gep");
        gep.values_mut().truncate(1);
    });

    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&module, &cfg);

    assert!(has_code(&report, "IR0600"), "expected IR0600, got {report}");
}

#[test]
fn phi_position_is_checked() {
    let src = r#"
target = "evm-ethereum-london"

func public %bad_phi(v0.i1, v1.i32) -> i32 {
    block0:
        br v0 block1 block2;

    block1:
        jump block3;

    block2:
        jump block3;

    block3:
        v2.i32 = add v1 1.i32;
        v3.i32 = phi (v1 block1) (v1 block2);
        return v3;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(has_code(&report, "IR0400"), "expected IR0400, got {report}");
}

#[test]
fn users_mismatch_is_reported() {
    let src = r#"
target = "evm-ethereum-london"

func public %users() -> i32 {
    block0:
        v0.i32 = add 1.i32 2.i32;
        return v0;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let module = parsed.module;
    let func_ref = module.funcs()[0];

    module.func_store.modify(func_ref, |func| {
        let block = func.layout.entry_block().expect("entry block must exist");
        let inst = func
            .layout
            .first_inst_of(block)
            .expect("first instruction must exist");

        let replacement = func.dfg.make_imm_value(99i32);
        let inst_set = func.inst_set();
        let inst_data = func.dfg.inst_mut(inst);
        let add = <&mut Add as InstDowncastMut>::downcast_mut(inst_set, inst_data)
            .expect("first instruction should be add");
        *add.lhs_mut() = replacement;
    });

    let cfg = VerifierConfig::for_level(VerificationLevel::Full);
    let report = verify_module(&module, &cfg);

    assert!(has_code(&report, "IR0700"), "expected IR0700, got {report}");
}

#[test]
fn non_terminator_at_end_is_reported() {
    let src = r#"
target = "evm-ethereum-london"

func public %bad_tail() -> unit {
    block0:
        jump block1;
        v0.i32 = add 1.i32 2.i32;

    block1:
        return;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(has_code(&report, "IR0203"), "expected IR0203, got {report}");
}

#[test]
fn zero_max_diagnostics_keeps_reporting() {
    let src = r#"
target = "evm-ethereum-london"

func public %missing_term() -> unit {
    block0:
        v0.i32 = add 1.i32 2.i32;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let mut cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    cfg.max_diagnostics = 0;
    let report = verify_module(&parsed.module, &cfg);

    assert!(
        !report.diagnostics.is_empty(),
        "expected diagnostics with max=0"
    );
    assert!(has_code(&report, "IR0201"), "expected IR0201, got {report}");
}

#[test]
fn interpreter_gep_fixture_verifies() {
    let src = include_str!("../../interpreter/test_files/gep.sntn");

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Full);
    let report = verify_module(&parsed.module, &cfg);

    assert!(report.is_ok(), "expected no verifier errors, got {report}");
}

#[test]
fn gep_type_computation_matches_codegen_semantics() {
    let src = r#"
target = "evm-ethereum-london"

type @s = {i32, i64};

func public %ptr_scalar(v0.*i32) -> *i32 {
    block0:
        v1.*i32 = gep v0 3.i32;
        return v1;
}

func public %ptr_struct(v0.*@s) -> *i64 {
    block0:
        v1.*i64 = gep v0 0.i32 1.i32;
        return v1;
}

func public %ptr_array(v0.*[i16; 4]) -> *i16 {
    block0:
        v1.*i16 = gep v0 0.i32 2.i32;
        return v1;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(report.is_ok(), "expected no verifier errors, got {report}");
}

#[test]
fn gep_missing_leading_zero_is_rejected() {
    let src = r#"
target = "evm-ethereum-london"

type @s = {i32, i64};

func public %bad_gep(v0.*@s) -> *i64 {
    block0:
        v1.*i64 = gep v0 1.i32;
        return v1;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(has_code(&report, "IR0601"), "expected IR0601, got {report}");
}

#[test]
fn negative_aggregate_indices_are_rejected() {
    let src = r#"
target = "evm-ethereum-london"

type @s = {i32, i64};

func public %bad_gep(v0.*@s) -> unit {
    block0:
        v1.*i64 = gep v0 0.i32 -1.i32;
        return;
}

func public %bad_insert() -> unit {
    block0:
        v0.@s = insert_value zero.@s -1.i32 1.i32;
        return;
}

func public %bad_extract() -> unit {
    block0:
        v0.i32 = extract_value zero.@s -1.i32;
        return;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(has_code(&report, "IR0606"), "expected IR0606, got {report}");
    assert!(has_code(&report, "IR0608"), "expected IR0608, got {report}");
    assert!(has_code(&report, "IR0607"), "expected IR0607, got {report}");
}

#[test]
fn agg_make_builds_structs_and_arrays() {
    let src = r#"
target = "evm-ethereum-london"

type @s = {i32, i64};
type @nested = {@s, [i8; 2]};
type @empty = {};

func public %f(v0.i32) -> @nested {
    block0:
        v1.@s = agg.make @s v0 0.i64;
        v2.[i8; 2] = agg.make [i8; 2] 1.i8 2.i8;
        v3.@nested = agg.make @nested v1 v2;
        v4.@empty = agg.make @empty;
        v5.[i8; 0] = agg.make [i8; 0];
        return v3;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let report = verify_module(
        &parsed.module,
        &VerifierConfig::for_level(VerificationLevel::Full),
    );
    assert!(!report.has_errors(), "{report}");
}

#[test]
fn agg_make_operands_must_match_fields() {
    let src = r#"
target = "evm-ethereum-london"

type @s = {i32, i64};
type @e = enum { #A, #B(i32) };

func public %too_few(v0.i32) -> unit {
    block0:
        v1.@s = agg.make @s v0;
        return;
}

func public %wrong_field(v0.i32) -> unit {
    block0:
        v1.@s = agg.make @s v0 v0;
        return;
}

func public %wrong_element(v0.i32) -> unit {
    block0:
        v1.[i8; 2] = agg.make [i8; 2] 1.i8 v0;
        return;
}

func public %enum_type() -> unit {
    block0:
        v1.@e = agg.make @e;
        return;
}

func public %wrong_result(v0.i32) -> unit {
    block0:
        v1.[i32; 1] = agg.make [i64; 1] 1.i64;
        return;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let report = verify_module(
        &parsed.module,
        &VerifierConfig::for_level(VerificationLevel::Standard),
    );
    for message in [
        "agg.make operand count does not match the type's fields",
        "agg.make operand type does not match its field type",
        "agg.make type must be a struct or array",
        "instruction result types do not match expected types",
    ] {
        assert!(
            has_message(&report, message),
            "expected `{message}`, got {report}"
        );
    }
    assert_eq!(
        report
            .diagnostics
            .iter()
            .filter(|diagnostic| diagnostic.message
                == "agg.make operand type does not match its field type")
            .count(),
        2,
        "{report}"
    );
}

#[test]
fn agg_make_fields_keep_enum_variant_proofs() {
    let src = |variant: &str| {
        format!(
            r#"
target = "evm-ethereum-osaka"
type @E = enum {{ #None, #Some(i256) }};
type @W = {{ @E, i256 }};
func public %f(v0.i256) -> i256 {{
block0:
 v1.@E = enum.make @E {variant};
 v2.@W = agg.make @W v1 5.i256;
 v3.@E = extract_value v2 0.i32;
 v4.i256 = enum.extract v3 #Some 0.i8;
 return v4;
}}
"#
        )
    };
    let cfg = VerifierConfig::for_level(VerificationLevel::Full);
    let proved = parse_module(&src("#Some (v0)")).expect("module should parse");
    let report = verify_module(&proved.module, &cfg);
    assert!(!report.has_errors(), "{report}");

    let unproved = parse_module(&src("#None ()")).expect("module should parse");
    let report = verify_module(&unproved.module, &cfg);
    assert!(
        has_message(
            &report,
            "enum.extract requires a proven active variant at the use site"
        ),
        "{report}"
    );
}

#[test]
fn negative_const_and_object_indices_are_rejected() {
    let src = r#"
target = "evm-ethereum-london"

global private const [i32; 2] $arr = [1, 2];

func private %bad_const() -> unit {
    block0:
        v0.constref<[i32; 2]> = const.ref $arr;
        v1.constref<i32> = const.index v0 -1.i32;
        return;
}

func private %bad_obj() -> unit {
    block0:
        v0.objref<[i32; 2]> = obj.alloc [i32; 2];
        v1.objref<i32> = obj.index v0 -1.i32;
        return;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(
        has_message(&report, "const.index index must be non-negative"),
        "expected const.index negativity error, got {report}"
    );
    assert!(
        has_message(&report, "obj.index index must be non-negative"),
        "expected obj.index negativity error, got {report}"
    );
}

#[test]
fn constant_oob_const_and_object_indices_are_rejected() {
    let src = r#"
target = "evm-ethereum-london"

global private const [i32; 2] $arr = [1, 2];

func private %bad_const() -> unit {
    block0:
        v0.constref<[i32; 2]> = const.ref $arr;
        v1.constref<i32> = const.index v0 2.i32;
        return;
}

func private %bad_obj() -> unit {
    block0:
        v0.objref<[i32; 2]> = obj.alloc [i32; 2];
        v1.objref<i32> = obj.index v0 2.i32;
        return;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(
        has_message(&report, "const.index index is out of bounds"),
        "expected const.index bounds error, got {report}"
    );
    assert!(
        has_message(&report, "obj.index index is out of bounds"),
        "expected obj.index bounds error, got {report}"
    );
}

#[test]
fn array_projection_ops_are_rejected() {
    let src = r#"
target = "evm-ethereum-london"

global private const [i32; 2] $arr = [1, 2];

func private %bad_const() -> unit {
    block0:
        v0.constref<[i32; 2]> = const.ref $arr;
        v1.constref<i32> = const.proj v0 0.i32;
        return;
}

func private %bad_obj() -> unit {
    block0:
        v0.objref<[i32; 2]> = obj.alloc [i32; 2];
        v1.objref<i32> = obj.proj v0 0.i32;
        return;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(
        has_message(
            &report,
            "const.proj does not support array indexing; use const.index"
        ),
        "expected const.proj array rejection, got {report}"
    );
    assert!(
        has_message(
            &report,
            "obj.proj does not support array indexing; use obj.index"
        ),
        "expected obj.proj array rejection, got {report}"
    );
}

#[test]
fn oversized_positive_indices_are_rejected() {
    let src = r#"
target = "evm-ethereum-osaka"

type @s = {i32, i64};
type @OptionI32 = enum {
    #None,
    #Some(i32),
};

func private %bad_gep(v0.*@s) -> unit {
    block0:
        v1.*i64 = gep v0 0.i32 1606938044258990275541962092341162602522202993782792835301376.i256;
        return;
}

func private %bad_insert() -> unit {
    block0:
        v0.[i32; 2] = insert_value zero.[i32; 2] 1606938044258990275541962092341162602522202993782792835301376.i256 1.i32;
        return;
}

func private %bad_extract() -> unit {
    block0:
        v0.i32 = extract_value zero.[i32; 2] 1606938044258990275541962092341162602522202993782792835301376.i256;
        return;
}

func private %bad_proj(v0.objref<@s>) -> unit {
    block0:
        v1.objref<i64> = obj.proj v0 1606938044258990275541962092341162602522202993782792835301376.i256;
        return;
}

func private %bad_enum(v0.objref<@OptionI32>) -> unit {
    block0:
        v1.objref<@OptionI32> = enum.assert_variant_ref v0 #Some;
        v2.objref<i32> = enum.proj v1 #Some 1606938044258990275541962092341162602522202993782792835301376.i256;
        return;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(
        has_message(
            &report,
            "struct gep indices must be non-negative immediate values"
        ),
        "expected oversized gep rejection, got {report}"
    );
    assert!(
        has_message(&report, "aggregate index is out of bounds"),
        "expected oversized aggregate index rejection, got {report}"
    );
    assert!(
        has_message(
            &report,
            "obj.proj index must be a non-negative immediate value"
        ),
        "expected oversized obj.proj rejection, got {report}"
    );
    assert!(
        has_message(
            &report,
            "enum.proj field index is out of bounds for the selected variant"
        ),
        "expected oversized enum.proj rejection, got {report}"
    );
}

#[test]
fn dynamic_const_and_object_indices_still_verify() {
    let src = r#"
target = "evm-ethereum-london"

global private const [i32; 2] $arr = [1, 2];

func private %ok_const(v0.i32) -> i32 {
    block0:
        v1.constref<[i32; 2]> = const.ref $arr;
        v2.constref<i32> = const.index v1 v0;
        v3.i32 = const.load v2;
        return v3;
}

func private %ok_obj(v0.i32) -> unit {
    block0:
        v1.objref<[i32; 2]> = obj.alloc [i32; 2];
        v2.objref<i32> = obj.index v1 v0;
        obj.store v2 1.i32;
        return;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(
        report.is_ok(),
        "expected dynamic indices to verify, got {report}"
    );
}

#[test]
fn aggregate_const_loads_verify() {
    let src = r#"
target = "evm-ethereum-osaka"

type @pair = { i8, [i256; 2] };

global private const [@pair; 2] $pairs = [{1, [2, 3]}, {4, [5, 6]}];

func private %whole(v0.i256) -> i256 {
    block0:
        v1.constref<[@pair; 2]> = const.ref $pairs;
        v2.[@pair; 2] = const.load v1;
        v3.constref<@pair> = const.index v1 v0;
        v4.@pair = const.load v3;
        v5.[i256; 2] = extract_value v4 1.i256;
        v6.i256 = extract_value v5 0.i256;
        return v6;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Full);
    let report = verify_module(&parsed.module, &cfg);

    assert!(
        report.is_ok(),
        "expected aggregate const loads to verify, got {report}"
    );
}

#[test]
fn function_pointer_types_and_get_function_ptr_verify() {
    let src = r#"
target = "evm-ethereum-london"

func public %callee(v0.i32) -> i32 {
    block0:
        return v0;
}

func public %caller(v0.*(i32, i32) -> i32) -> unit {
    block0:
        v1.*(i32) -> i32 = get_function_ptr %callee;
        return;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Full);
    let report = verify_module(&parsed.module, &cfg);

    assert!(report.is_ok(), "expected no verifier errors, got {report}");
}

#[test]
fn function_pointer_return_type_list_mismatch_is_rejected() {
    let src = r#"
target = "evm-ethereum-london"

func public %callee(v0.i32) -> (i32, i1) {
    block0:
        return (v0, 0.i1);
}

func public %caller() -> unit {
    block0:
        v0.*(i32) -> i32 = get_function_ptr %callee;
        return;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Full);
    let report = verify_module(&parsed.module, &cfg);

    assert!(has_code(&report, "IR0601"), "expected IR0601, got {report}");
}

#[test]
fn black_box_accepts_each_integer_width() {
    let cfg = VerifierConfig::for_level(VerificationLevel::Full);
    for ty in ["i1", "i8", "i16", "i32", "i64", "i128", "i256"] {
        let src = format!(
            "target = \"evm-ethereum-osaka\"\nfunc public %identity(v0.{ty}) -> {ty} {{\nblock0:\nv1.{ty} = black_box v0;\nreturn v1;\n}}"
        );
        parse_and_verify_module(&src, &cfg)
            .unwrap_or_else(|err| panic!("black_box should accept {ty}: {err:?}"));
    }
}

#[test]
fn black_box_rejects_noninteger_operands_and_mismatched_results() {
    let cfg = VerifierConfig::for_level(VerificationLevel::Full);
    for (arg_ty, result_ty, code) in [("*i8", "*i8", "IR0600"), ("i32", "i64", "IR0601")] {
        let src = format!(
            "target = \"evm-ethereum-osaka\"\nfunc public %invalid(v0.{arg_ty}) -> {result_ty} {{\nblock0:\nv1.{result_ty} = black_box v0;\nreturn v1;\n}}"
        );
        let parsed = parse_module(&src).expect("module should parse");
        let report = verify_module(&parsed.module, &cfg);
        assert!(has_code(&report, code), "expected {code}, got {report}");
    }
}

#[test]
fn shift_operand_width_mismatch_is_rejected() {
    let src = r#"
target = "evm-ethereum-london"

func public %bad_shift() -> i32 {
    block0:
        v0.i32 = shl 1.i8 1.i32;
        return v0;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(has_code(&report, "IR0600"), "expected IR0600, got {report}");
}

#[test]
fn by_value_recursive_types_are_rejected_without_layout_recursion() {
    let src = r#"
target = "evm-ethereum-london"

type @node = {i32};

func public %ok() -> unit {
    block0:
        return;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let module = parsed.module;

    module.ctx.with_ty_store_mut(|store| {
        let node_ref = store.lookup_struct("node").expect("node type must exist");
        let node_ty = Type::Compound(node_ref);
        store.update_struct_fields("node", &[node_ty]);
    });

    let cfg = VerifierConfig::for_level(VerificationLevel::Full);
    let report = verify_module(&module, &cfg);

    assert!(has_code(&report, "IR0004"), "expected IR0004, got {report}");
}

#[test]
fn cache_diagnostics_order_is_deterministic() {
    let src = r#"
target = "evm-ethereum-london"

global private i32 $G0 = 0;
global private i32 $G1 = 1;

func public %cache() -> i32 {
    block0:
        v0.i32 = add 10.i32 20.i32;
        v1.i32 = ptr_to_int $G0 i32;
        v2.i32 = ptr_to_int $G1 i32;
        v3.i32 = add v0 v1;
        v4.i32 = add v3 v2;
        v5.i32 = add v4 zero.i32;
        return v5;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let module = parsed.module;
    let func_ref = module.funcs()[0];

    module.func_store.modify(func_ref, |func| {
        let zero = func.dfg.zeros[&Type::I32];
        func.dfg.make_value(Value::Zero { ty: Type::I32 });
        func.dfg.zeros.insert(Type::I64, zero);

        let imm10 = 10i32.into();
        let imm20 = 20i32.into();
        let val10 = *func
            .dfg
            .immediates
            .get(&imm10)
            .expect("10 immediate value must exist");
        let val20 = *func
            .dfg
            .immediates
            .get(&imm20)
            .expect("20 immediate value must exist");
        func.dfg.immediates.insert(imm10, val20);
        func.dfg.immediates.insert(imm20, val10);
        let missing_value = ValueId::from_u32(func.dfg.values.len() as u32 + 1000);
        func.dfg.immediates.insert(123i32.into(), missing_value);

        let mut globals: Vec<_> = func
            .dfg
            .globals
            .iter()
            .map(|(gv, value_id)| (*gv, *value_id))
            .collect();
        globals.sort_by_key(|(gv, _)| gv.as_u32());
        let (gv0, val0) = globals[0];
        let (gv1, val1) = globals[1];
        func.dfg.globals.insert(gv0, val1);
        func.dfg.globals.insert(gv1, val0);
        let missing_global = sonatina_ir::GlobalVariableRef::from_u32(900_000);
        let missing_global_value = ValueId::from_u32(func.dfg.values.len() as u32 + 1001);
        func.dfg
            .globals
            .insert(missing_global, missing_global_value);
    });

    let cfg = VerifierConfig::for_level(VerificationLevel::Full);
    let report1 = verify_module(&module, &cfg);
    let report2 = verify_module(&module, &cfg);

    assert!(
        has_code(&report1, "IR0702"),
        "expected IR0702, got {report1}"
    );
    assert!(
        has_code(&report1, "IR0703"),
        "expected IR0703, got {report1}"
    );
    assert!(
        has_code(&report1, "IR0704"),
        "expected IR0704, got {report1}"
    );
    assert_eq!(
        diagnostic_fingerprint(&report1),
        diagnostic_fingerprint(&report2),
        "diagnostic ordering should be deterministic"
    );
}

#[test]
fn object_data_directive_rejects_non_const_global() {
    let src = r#"
target = "evm-ethereum-london"

global private i32 $G = 1;

func public %entry() -> unit {
    block0:
        return;
}

object @Contract {
  section runtime {
    entry %entry;
    data $G;
  }
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(has_code(&report, "IR0611"), "expected IR0611, got {report}");
}

#[test]
fn object_data_directive_requires_initializer() {
    let src = r#"
target = "evm-ethereum-london"

global private const i32 $G;

func public %entry() -> unit {
    block0:
        return;
}

object @Contract {
  section runtime {
    entry %entry;
    data $G;
  }
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(has_code(&report, "IR0611"), "expected IR0611, got {report}");
}

#[test]
fn object_data_directive_rejects_pointer_type() {
    let src = r#"
target = "evm-ethereum-london"

global private const *i32 $G = 0;

func public %entry() -> unit {
    block0:
        return;
}

object @Contract {
  section runtime {
    entry %entry;
    data $G;
  }
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(has_code(&report, "IR0611"), "expected IR0611, got {report}");
}

#[test]
fn embed_symbols_must_be_declared_in_same_section() {
    let src = r#"
target = "evm-ethereum-london"

func public %init() -> unit {
    block0:
        v0.i256 = sym_addr &runtime;
        return;
}

func public %runtime() -> unit {
    block0:
        return;
}

object @Contract {
  section init {
    entry %init;
  }
  section runtime {
    entry %runtime;
    embed .init as &runtime;
  }
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(has_code(&report, "IR0611"), "expected IR0611, got {report}");
}

#[test]
fn embed_symbols_declared_in_same_section_are_accepted() {
    let src = r#"
target = "evm-ethereum-london"

func public %entry() -> unit {
    block0:
        return;
}

func public %init() -> unit {
    block0:
        v0.i256 = sym_addr &runtime;
        v1.i256 = sym_size &runtime;
        return;
}

object @Contract {
  section init {
    entry %init;
    embed .runtime as &runtime;
  }
  section runtime {
    entry %entry;
  }
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(report.is_ok(), "expected no verifier errors, got {report}");
}

#[test]
fn current_section_symbols_are_accepted_without_embed_declaration() {
    let src = r#"
target = "evm-ethereum-london"

func public %entry() -> unit {
    block0:
        v0.i256 = sym_addr .;
        v1.i256 = sym_size .;
        return;
}

object @Contract {
  section runtime {
    entry %entry;
  }
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(report.is_ok(), "expected no verifier errors, got {report}");
}

#[test]
fn undeclared_embed_symbols_are_rejected_even_without_objects() {
    let src = r#"
target = "evm-ethereum-london"

func public %entry() -> unit {
    block0:
        v0.i256 = sym_addr &missing_embed;
        return;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(has_code(&report, "IR0611"), "expected IR0611, got {report}");
}

#[test]
fn by_value_function_type_in_signature_is_rejected() {
    let src = r#"
target = "evm-ethereum-london"

declare external %bad((i32) -> i32) -> unit;
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Full);
    let report = verify_module(&parsed.module, &cfg);

    assert!(has_code(&report, "IR0610"), "expected IR0610, got {report}");
}

#[test]
fn invalid_declared_signature_type_is_rejected() {
    let src = r#"
target = "evm-ethereum-london"

type @node = {i32};
declare external %takes(@node) -> unit;
"#;

    let parsed = parse_module(src).expect("module should parse");
    let module = parsed.module;

    module.ctx.with_ty_store_mut(|store| {
        let node_ref = store.lookup_struct("node").expect("node type must exist");
        let node_ty = Type::Compound(node_ref);
        store.update_struct_fields("node", &[node_ty]);
    });

    let cfg = VerifierConfig::for_level(VerificationLevel::Full);
    let report = verify_module(&module, &cfg);

    assert!(has_code(&report, "IR0004"), "expected IR0004, got {report}");
}

#[test]
fn dangling_enum_tag_in_public_signature_is_still_rejected() {
    let src = r#"
target = "evm-ethereum-osaka"

type @OptionI256 = enum {
    #None,
    #Some(i256),
};

declare external %bad(enumtag(@OptionI256)) -> unit;
"#;

    let parsed = parse_module(src).expect("module should parse");
    let module = parsed.module;
    let func_ref = module.funcs()[0];
    let missing_enum_ref = next_missing_compound_ref(&module);

    module.ctx.declared_funcs.insert(
        func_ref,
        Signature::new(
            "bad",
            Linkage::External,
            &[Type::EnumTag(missing_enum_ref)],
            &[],
        ),
    );

    let cfg = VerifierConfig::for_level(VerificationLevel::Full);
    let report = verify_module_invariants(&module, &cfg);

    assert!(has_code(&report, "IR0004"), "expected IR0004, got {report}");
    assert!(has_code(&report, "IR0610"), "expected IR0610, got {report}");
}

#[test]
fn dangling_enum_tag_argument_value_is_rejected() {
    let src = r#"
target = "evm-ethereum-osaka"

type @OptionI256 = enum {
    #None,
    #Some(i256),
};

func private %bad(v0.enumtag(@OptionI256)) -> unit {
block0:
    return;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let module = parsed.module;
    let func_ref = module.funcs()[0];
    let missing_enum_ref = next_missing_compound_ref(&module);
    let arg_value = module.func_store.view(func_ref, |func| func.arg_values[0]);

    module.func_store.modify(func_ref, |func| {
        let Value::Arg { ty, .. } = &mut func.dfg.values[arg_value] else {
            panic!("function argument must remain an arg value");
        };
        *ty = Type::EnumTag(missing_enum_ref);
    });

    let cfg = VerifierConfig::for_level(VerificationLevel::Full);
    let report = verify_module(&module, &cfg);

    assert!(has_code(&report, "IR0004"), "expected IR0004, got {report}");
}

#[test]
fn enum_tag_immediates_of_non_enums_are_rejected() {
    let src = r#"
target = "evm-ethereum-osaka"

type @pair = { i256, i256 };

func private %f() -> unit {
block0:
    return;
}
"#;

    let module = parse_module(src).expect("module should parse").module;
    let func_ref = module.funcs()[0];
    let pair = module
        .ctx
        .with_ty_store(|store| store.lookup_struct("pair"))
        .unwrap();
    for enum_ty in [pair, next_missing_compound_ref(&module)] {
        module.func_store.modify(func_ref, |func| {
            func.dfg.make_imm_value(Immediate::EnumTag {
                enum_ty,
                value: I256::zero(),
            })
        });
    }

    let report = verify_module(&module, &VerifierConfig::for_level(VerificationLevel::Fast));
    let invalid = report
        .diagnostics
        .iter()
        .filter(|diagnostic| diagnostic.code == DiagnosticCode::InvalidTypeRef)
        .count();
    assert_eq!(invalid, 2, "{report}");
}

#[test]
fn detached_dfg_block_is_reported_when_disallowed() {
    let src = r#"
target = "evm-ethereum-london"

func public %entry() -> unit {
    block0:
        return;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let module = parsed.module;
    let func_ref = module.funcs()[0];
    module.func_store.modify(func_ref, |func| {
        let _ = func.dfg.make_block();
    });

    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&module, &cfg);

    assert!(has_code(&report, "IR0103"), "expected IR0103, got {report}");
}

#[test]
fn detached_dfg_block_is_allowed_when_enabled() {
    let src = r#"
target = "evm-ethereum-london"

func public %entry() -> unit {
    block0:
        return;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let module = parsed.module;
    let func_ref = module.funcs()[0];
    module.func_store.modify(func_ref, |func| {
        let _ = func.dfg.make_block();
    });

    let cfg = VerifierConfig::for_level(VerificationLevel::Fast);
    let report = verify_module(&module, &cfg);

    assert!(report.is_ok(), "expected no verifier errors, got {report}");
}

#[test]
fn deleted_result_used_by_live_inst_is_reported() {
    let src = r#"
target = "evm-ethereum-london"

func public %entry(v0.i32, v1.i32) -> i32 {
    block0:
        v2.i32 = add v0 v1;
        return v0;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let module = parsed.module;
    let func_ref = module.funcs()[0];
    let deleted_value = parsed.debug.value(func_ref, "v2").expect("v2 should exist");

    module.func_store.modify(func_ref, |func| {
        let deleted_inst = func
            .dfg
            .value_inst(deleted_value)
            .expect("v2 should be defined by an instruction");
        let block = func.layout.entry_block().expect("entry block should exist");
        let ret_inst = func
            .layout
            .last_inst_of(block)
            .expect("return should exist");

        func.layout.remove_inst(deleted_inst);
        func.erase_inst(deleted_inst);

        func.dfg.untrack_inst(ret_inst);
        func.dfg
            .inst_mut(ret_inst)
            .for_each_value_mut(&mut |value| {
                *value = deleted_value;
            });
        func.dfg.attach_user(ret_inst);
    });

    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&module, &cfg);

    assert!(has_code(&report, "IR0001"), "expected IR0001, got {report}");
}

/// Verifies, at `Standard` and at `Full`, an EVM module with the `header`
/// lines whose `%entry(v0.i256)` runs `body`, after `edit` has changed the
/// first instruction of `body`.
fn verify_edited_evm_entry(
    header: &str,
    body: &str,
    edit: impl FnOnce(&mut Function, InstId),
) -> [(VerificationLevel, VerificationReport); 2] {
    let src = format!(
        r#"
target = "evm-ethereum-osaka"
{header}
func public %entry(v0.i256) {{
    block0:
        {body}
}}
"#
    );
    let module = parse_module(&src).expect("module should parse").module;
    module.func_store.modify(module.funcs()[0], |func| {
        let block = func.layout.entry_block().expect("entry block should exist");
        let inst = func.layout.first_inst_of(block).expect("body should exist");
        edit(func, inst);
    });
    [VerificationLevel::Standard, VerificationLevel::Full].map(|level| {
        (
            level,
            verify_module(&module, &VerifierConfig::for_level(level)),
        )
    })
}

/// Gives the `mload` or `mstore` `inst` a function type, which has no size.
fn set_function_type(func: &mut Function, inst: InstId) {
    let func_ty = func
        .ctx()
        .with_ty_store_mut(|store| store.make_func(&[], &[]));
    let is = func.inst_set();
    if let Some(load) = <&mut Mload as InstDowncastMut>::downcast_mut(is, func.dfg.inst_mut(inst)) {
        *load.ty_mut() = func_ty;
    } else {
        let store = <&mut Mstore as InstDowncastMut>::downcast_mut(is, func.dfg.inst_mut(inst))
            .expect("the instruction should be mload or mstore");
        *store.ty_mut() = func_ty;
    }
}

const EVM_REGION_HEADERS: [&str; 2] = ["", "evm_fixed_memory_limit = 0x400"];

#[test]
fn evm_region_check_tolerates_missing_operands() {
    for header in EVM_REGION_HEADERS {
        // The operand at `index` becomes a value outside the DFG.
        for (body, index) in [
            ("evm_return 0.i256 32.i256;", 0),
            ("evm_revert 0.i256 32.i256;", 1),
            ("evm_mcopy 0.i256 32.i256 32.i256;\n        return;", 2),
            ("memcopy 0.i256 32.i256 32.i256;\n        return;", 2),
            (
                "v1.i256 = evm_mload_bytes 0.i256 32.i256;\n        return;",
                1,
            ),
        ] {
            let reports = verify_edited_evm_entry(header, body, |func, inst| {
                let missing = ValueId::from_u32(func.dfg.values.len() as u32 + 1000);
                let mut operand = 0;
                func.dfg.inst_mut(inst).for_each_value_mut(&mut |value| {
                    if operand == index {
                        *value = missing;
                    }
                    operand += 1;
                });
            });
            for (level, report) in reports {
                assert!(
                    has_code(&report, "IR0001"),
                    "{level:?} `{header}` `{body}`: expected IR0001, got {report}"
                );
            }
        }
    }
}

#[test]
fn evm_region_check_tolerates_deleted_results() {
    for header in EVM_REGION_HEADERS {
        for body in [
            "v1.i256 = evm_calldata_load 0.i256;\n        return;",
            "v1.i256 = evm_calldata_load 0.i256;\n        evm_return 0.i256 32.i256;",
        ] {
            let reports = verify_edited_evm_entry(header, body, |func, inst| {
                let result = func
                    .dfg
                    .inst_result(inst)
                    .expect("evm_calldata_load should have a result");
                func.dfg.delete_value(result);
            });
            for (level, report) in reports {
                assert!(
                    has_code(&report, "IR0701"),
                    "{level:?} `{header}` `{body}`: expected IR0701, got {report}"
                );
            }
        }
    }
}

#[test]
fn evm_region_check_tolerates_unstorable_memory_types() {
    for header in EVM_REGION_HEADERS {
        for body in [
            "v1.i256 = mload 0.i256 i256;\n        return;",
            "mstore 0.i256 v0 i256;\n        evm_return 0.i256 32.i256;",
        ] {
            for (level, report) in verify_edited_evm_entry(header, body, set_function_type) {
                assert!(
                    has_code(&report, "IR0605"),
                    "{level:?} `{header}` `{body}`: expected IR0605, got {report}"
                );
            }
        }
    }
}

/// Both instructions leave the region, and the `mload`, of a function type,
/// fails its type rules. A module that declares a limit skips only the
/// `mload`; one that declares none skips the function, since the payload
/// classifier reads whole halt blocks.
#[test]
fn evm_region_check_skips_ill_typed_instructions() {
    let body =
        "v1.i256 = mload 2048.i256 i256;\n        mstore 2048.i256 v0 i256;\n        return;";
    for (header, expected) in [("evm_fixed_memory_limit = 0x400", 1), ("", 0)] {
        for (level, report) in verify_edited_evm_entry(header, body, set_function_type) {
            let fixed_memory = report
                .diagnostics
                .iter()
                .filter(|d| d.code == DiagnosticCode::EvmFixedMemoryOutOfBounds)
                .count();
            assert!(
                has_code(&report, "IR0605") && fixed_memory == expected,
                "{level:?} `{header}`: expected IR0605 and {expected} IR0612, got {report}"
            );
        }
    }
}

/// The deleted `evm_calldata_load` result skips the region check even when
/// the `mload` type error has filled the report.
#[test]
fn evm_region_check_counts_errors_past_max_diagnostics() {
    let src = r#"
target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x400
func public %entry() {
    block0:
        v0.i256 = mload 2048.i256 i256;
        v1.i256 = evm_calldata_load 0.i256;
        return;
}
"#;
    let module = parse_module(src).expect("module should parse").module;
    module.func_store.modify(module.funcs()[0], |func| {
        let block = func.layout.entry_block().expect("entry block should exist");
        let load = func
            .layout
            .first_inst_of(block)
            .expect("mload should exist");
        set_function_type(func, load);
        let calldata_load = func
            .layout
            .next_inst_of(load)
            .expect("evm_calldata_load should exist");
        let result = func
            .dfg
            .inst_result(calldata_load)
            .expect("result should exist");
        func.dfg.delete_value(result);
    });
    let mut cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    cfg.max_diagnostics = 1;
    let report = verify_module(&module, &cfg);
    assert!(has_code(&report, "IR0605"), "expected IR0605, got {report}");
}

#[test]
fn inst_diagnostic_includes_function_name_and_opcode_context() {
    let src = r#"
target = "evm-ethereum-london"

func public %bad_malloc() -> unit {
    block0:
        v0.i256 = evm_malloc 32.i256;
        return;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(has_code(&report, "IR0601"), "expected IR0601, got {report}");

    let diagnostic = report
        .diagnostics
        .iter()
        .find(|diagnostic| diagnostic.code.as_str() == "IR0601")
        .expect("IR0601 diagnostic must exist");
    let context = diagnostic
        .context
        .as_ref()
        .expect("instruction diagnostic should include context");

    assert_eq!(context.function_name.as_deref(), Some("%bad_malloc"));
    assert!(
        context
            .inst_text
            .as_deref()
            .is_some_and(|inst_text| inst_text.contains("evm_malloc")),
        "expected inst text to mention evm_malloc, got {:?}",
        context.inst_text
    );

    let rendered = format!("{report}");
    assert!(
        rendered.contains("%bad_malloc"),
        "expected rendered diagnostic to include function name, got {rendered}"
    );
    assert!(
        rendered.contains("evm_malloc"),
        "expected rendered diagnostic to include opcode text, got {rendered}"
    );
}

#[test]
fn evm_no_result_instruction_rejects_result_value() {
    let src = r#"
target = "evm-ethereum-london"

func public %bad_evm_return_result() -> unit {
    block0:
        v0.i256 = evm_return 0.i256 0.i256;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(has_code(&report, "IR0601"), "expected IR0601, got {report}");
}

#[test]
fn enum_proofs_invalidate_raw_writes_and_saved_tags() {
    for (operation, preserves) in [
        ("", true),
        ("v8.i256 = mload v3 i256;", true),
        ("evm_sstore 0.i256 42.i256;", true),
        ("mstore v3 0.i256 i256;", false),
        ("memzero v3 64.i256;", false),
        (
            "v8.i256 = ptr_to_int v3 i256;\n    evm_mstore v8 0.i256;",
            false,
        ),
        (
            "v8.i256 = ptr_to_int v3 i256;\n    evm_mcopy v8 0.i256 64.i256;",
            false,
        ),
    ] {
        for mode in ["direct", "saved_tag", "fresh_tag", "reassert"] {
            let continuation = match mode {
                "direct" => "v6.i256 = obj.load v2;\n    return v6;".to_owned(),
                "reassert" => "v5.objref<@Choice> = enum.assert_variant_ref v0 #Some;\n    v6.i256 = obj.load v2;\n    return v6;".to_owned(),
                _ => {
                    let refresh = if mode == "fresh_tag" { "v5.enumtag(@Choice) = enum.get_tag v0;" } else { "" };
                    let tag = if mode == "fresh_tag" { "v5" } else { "v4" };
                    format!("obj.store v2 17.i256;\n    {refresh}\n    br_table {tag} block2 (1.enumtag(@Choice) block1);\nblock1:\n    v6.i256 = obj.load v2;\n    return v6;\nblock2:\n    return 0.i256;")
                }
            };
            let source = format!(
                r#"
target = "evm-ethereum-osaka"
type @Choice = enum {{ #None, #Some(i256) }};
func private %entry(v0.objref<@Choice>) -> i256 {{
block0:
v1.objref<@Choice> = enum.assert_variant_ref v0 #Some;
v2.objref<i256> = enum.proj v0 #Some 0.i8;
v3.*@Choice = obj.materialize.stack v0;
v4.enumtag(@Choice) = enum.get_tag v0;
{operation}
{continuation}
}}
"#
            );
            let parsed = parse_module(&source).expect("parse");
            let report = verify_module(
                &parsed.module,
                &VerifierConfig::for_level(VerificationLevel::Full),
            );
            let valid = preserves || matches!(mode, "fresh_tag" | "reassert");
            assert_eq!(!report.has_errors(), valid, "{operation}, {mode}: {report}");
            if !valid {
                assert_eq!(report.errors().count(), 1, "{report}");
                assert!(has_code(&report, "IR0600"), "{report}");
            }
        }
    }
}

#[test]
fn enum_complete_nested_writes_preserve_outer_initialization() {
    for (field_ty, projection, write, whole) in [
        ("@Inner", "", "enum.write_variant v2 #Some (22.i256);", true),
        (
            "@Pair",
            "v3.objref<@Inner> = obj.proj v2 0.i8;",
            "enum.write_variant v3 #Some (22.i256);",
            false,
        ),
        (
            "@Pair",
            "v3.objref<i256> = obj.proj v2 1.i8;",
            "obj.store v3 22.i256;",
            false,
        ),
    ] {
        for initialized in [true, false] {
            let init = if initialized {
                "v1.objref<@Outer> = enum.assert_variant_ref v0 #Some;"
            } else {
                "enum.set_tag v0 #Some;"
            };
            let source = format!(
                r#"
target = "evm-ethereum-osaka"
type @Inner = enum {{ #None, #Some(i256) }};
type @Pair = {{ @Inner, i256 }};
type @Outer = enum {{ #None, #Some({field_ty}) }};
func private %entry(v0.objref<@Outer>) -> {field_ty} {{
block0:
    {init}
    v2.objref<{field_ty}> = enum.proj v0 #Some 0.i8;
    {projection}
    {write}
    jump block1;
block1:
    v4.{field_ty} = obj.load v2;
    return v4;
}}
"#
            );
            let parsed = parse_module(&source).expect("parse");
            let report = verify_module(
                &parsed.module,
                &VerifierConfig::for_level(VerificationLevel::Full),
            );
            assert_eq!(
                !report.has_errors(),
                initialized || whole,
                "{field_ty}, {initialized}: {report}"
            );
            if report.has_errors() {
                assert_eq!(report.errors().count(), 1, "{report}");
                assert!(has_code(&report, "IR0600"), "{report}");
            }
        }
    }
}

#[test]
fn enum_proofs_analyze_disconnected_components_from_empty_entries() {
    for (body, valid) in [
        (
            "block1:\n    v2.objref<@Choice> = enum.assert_variant_ref v0 #Some;\n    v3.objref<i256> = enum.proj v0 #Some 0.i8;\n    v4.i256 = obj.load v3;\n    return v4;",
            true,
        ),
        (
            "block1:\n    v2.objref<@Choice> = enum.assert_variant_ref v0 #Some;\n    v3.objref<i256> = enum.proj v0 #Some 0.i8;\n    jump block2;\nblock2:\n    v4.i256 = obj.load v3;\n    br v1 block2 block3;\nblock3:\n    return v4;",
            true,
        ),
        (
            "block1:\n    v3.objref<i256> = enum.proj v0 #Some 0.i8;\n    v4.i256 = obj.load v3;\n    jump block1;",
            false,
        ),
        (
            "block1:\n    enum.set_tag v0 #Some;\n    v3.objref<i256> = enum.proj v0 #Some 0.i8;\n    obj.store v3 17.i256;\n    v5.enumtag(@Choice) = enum.get_tag v0;\n    br_table v5 block3 (1.enumtag(@Choice) block2);\nblock2:\n    v4.i256 = obj.load v3;\n    return v4;\nblock3:\n    return 0.i256;",
            true,
        ),
        (
            "block1:\n    v2.objref<@Choice> = enum.assert_variant_ref v0 #Some;\n    v3.objref<i256> = enum.proj v0 #Some 0.i8;\n    enum.set_tag v0 #None;\n    v4.i256 = obj.load v3;\n    return v4;",
            false,
        ),
    ] {
        let source = format!(
            r#"
target = "evm-ethereum-osaka"
type @Choice = enum {{ #None, #Some(i256) }};
func private %entry(v0.objref<@Choice>, v1.i1) -> i256 {{
block0:
    return 0.i256;
{body}
}}
"#
        );
        let parsed = parse_module(&source).expect("parse");
        for level in [VerificationLevel::Standard, VerificationLevel::Full] {
            let report = verify_module(&parsed.module, &VerifierConfig::for_level(level));
            assert_eq!(!report.has_errors(), valid, "{body}: {report}");
            if !valid {
                assert_eq!(report.errors().count(), 1, "{report}");
                assert!(has_code(&report, "IR0600"), "{report}");
            }
        }
    }
}

#[test]
fn enum_field_proofs_preserve_disjoint_payload_writes() {
    for write in [
        "obj.store v3 42.i256;",
        "v5.constref<i256> = const.ref $word;\n    v6.i256 = const.load v5;\n    obj.store v3 v6;",
        "v5.objref<@Choice> = enum.assert_variant_ref v1 #Some;\n    v6.objref<i256> = enum.proj v5 #Some 1.i256;\n    obj.store v6 42.i256;",
    ] {
        let source = format!(
            r#"
target = "evm-ethereum-osaka"
type @Choice = enum {{ #None, #Some(i256,i256) }};
global private const i256 $word = 42;
func private %entry(v0.objref<@Choice>) -> i256 {{
block0:
    v1.objref<@Choice> = enum.assert_variant_ref v0 #Some;
    v2.objref<i256> = enum.proj v0 #Some 0.i8;
    v3.objref<i256> = enum.proj v0 #Some 1.i8;
    {write}
    jump block1;
block1:
    v4.i256 = obj.load v2;
    return v4;
}}
"#
        );
        let parsed = parse_module(&source).expect("parse");
        let report = verify_module(
            &parsed.module,
            &VerifierConfig::for_level(VerificationLevel::Full),
        );
        assert!(!report.has_errors(), "{write}: {report}");
    }
}

#[test]
fn enum_field_proofs_preserve_nested_sibling_writes() {
    let source = r#"
target = "evm-ethereum-osaka"
type @Pair = { i256, i256 };
type @Choice = enum { #None, #Some(i256,@Pair) };
func private %entry(v0.objref<@Choice>) -> i256 {
block0:
    v1.objref<@Choice> = enum.assert_variant_ref v0 #Some;
    v2.objref<i256> = enum.proj v0 #Some 0.i8;
    v3.objref<@Pair> = enum.proj v0 #Some 1.i8;
    v4.objref<i256> = obj.proj v3 0.i8;
    obj.store v4 42.i256;
    v5.i256 = obj.load v2;
    return v5;
}
"#;
    let parsed = parse_module(source).expect("parse");
    let report = verify_module(
        &parsed.module,
        &VerifierConfig::for_level(VerificationLevel::Full),
    );
    assert!(!report.has_errors(), "{report}");
}

#[test]
fn enum_initialization_proofs_distinguish_objects_and_fields() {
    for (object, field, proven) in [(0, 0, true), (0, 1, false), (1, 0, false), (1, 1, false)] {
        for initialize in [
            "obj.store v2 42.i256;",
            "v6.constref<i256> = const.ref $word;\n    v7.i256 = const.load v6;\n    obj.store v2 v7;",
        ] {
            let source = format!(
                r#"
target = "evm-ethereum-osaka"
type @Choice = enum {{ #None, #Some(i256,i256) }};
global private const i256 $word = 42;
func private %entry() -> i256 {{
block0:
    v0.objref<@Choice> = obj.alloc @Choice;
    v1.objref<@Choice> = obj.alloc @Choice;
    enum.set_tag v0 #Some;
    enum.set_tag v1 #Some;
    v2.objref<i256> = enum.proj v0 #Some 0.i8;
    {initialize}
    v3.i256 = obj.load v2;
    v4.objref<i256> = enum.proj v{object} #Some {field}.i256;
    v5.i256 = obj.load v4;
    return v5;
}}
"#
            );
            let parsed = parse_module(&source).expect("parse");
            let report = verify_module(
                &parsed.module,
                &VerifierConfig::for_level(VerificationLevel::Full),
            );
            assert_eq!(
                !report.has_errors(),
                proven,
                "object {object}, field {field}, {initialize}: {report}"
            );
            if !proven {
                assert!(has_code(&report, "IR0600"), "{report}");
            }
        }
    }
}

#[test]
fn enum_field_proofs_follow_non_topological_block_layout() {
    for write in ["obj.store v3 42.i256;", "enum.set_tag v0 #None;"] {
        let source = format!(
            r#"
target = "evm-ethereum-osaka"
type @Choice = enum {{ #None, #Some(i256,i256) }};
func private %entry(v0.objref<@Choice>) -> i256 {{
block0:
    jump block2;
block1:
    v4.i256 = obj.load v2;
    return v4;
block2:
    v1.objref<@Choice> = enum.assert_variant_ref v0 #Some;
    v2.objref<i256> = enum.proj v0 #Some 0.i8;
    v3.objref<i256> = enum.proj v0 #Some 1.i8;
    {write}
    jump block1;
}}
"#
        );
        let parsed = parse_module(&source).expect("parse");
        let report = verify_module(
            &parsed.module,
            &VerifierConfig::for_level(VerificationLevel::Full),
        );
        assert_eq!(
            !report.has_errors(),
            write.starts_with("obj.store"),
            "{write}: {report}"
        );
    }
}

#[test]
fn shared_enum_field_analysis_keeps_program_points_distinct() {
    let source = r#"
target = "evm-ethereum-osaka"
type @Choice = enum { #None, #Some(i256) };
func private %entry(v0.objref<@Choice>) -> i256 {
block0:
    v1.objref<@Choice> = enum.assert_variant_ref v0 #Some;
    v2.objref<i256> = enum.proj v0 #Some 0.i8;
    v3.i256 = obj.load v2;
    enum.set_tag v0 #None;
    v4.i256 = obj.load v2;
    v5.objref<@Choice> = enum.assert_variant_ref v0 #Some;
    v6.objref<i256> = enum.proj v5 #Some 0.i256;
    v7.i256 = obj.load v6;
    return v7;
}
"#;
    let parsed = parse_module(source).expect("parse");
    let report = verify_module(
        &parsed.module,
        &VerifierConfig::for_level(VerificationLevel::Full),
    );
    assert_eq!(report.errors().count(), 1, "{report}");
    assert!(has_code(&report, "IR0600"), "{report}");
}

#[test]
fn enum_field_load_proofs_follow_all_control_flow_paths() {
    let cases = [
        (
            "unconditional edge",
            true,
            r#"
block0:
    v2.objref<@OptionI256> = enum.assert_variant_ref v0 #Some;
    v3.objref<i256> = enum.proj v0 #Some 0.i8;
    jump block1;
block1:
    v4.i256 = obj.load v3;
    return v4;
"#,
        ),
        (
            "diamond preserves dominating assertion",
            true,
            r#"
block0:
    v2.objref<@OptionI256> = enum.assert_variant_ref v0 #Some;
    v3.objref<i256> = enum.proj v0 #Some 0.i8;
    br v1 block1 block2;
block1:
    jump block3;
block2:
    jump block3;
block3:
    v4.i256 = obj.load v3;
    return v4;
"#,
        ),
        (
            "each incoming path proves initialization",
            true,
            r#"
block0:
    v3.objref<i256> = enum.proj v0 #Some 0.i8;
    br v1 block1 block2;
block1:
    v2.objref<@OptionI256> = enum.assert_variant_ref v0 #Some;
    jump block3;
block2:
    enum.write_variant v0 #Some (17.i256);
    jump block3;
block3:
    v4.i256 = obj.load v3;
    return v4;
"#,
        ),
        (
            "one incoming path lacks initialization",
            false,
            r#"
block0:
    v3.objref<i256> = enum.proj v0 #Some 0.i8;
    br v1 block1 block2;
block1:
    v2.objref<@OptionI256> = enum.assert_variant_ref v0 #Some;
    jump block3;
block2:
    enum.set_tag v0 #Some;
    jump block3;
block3:
    v4.i256 = obj.load v3;
    return v4;
"#,
        ),
        (
            "tag and field initialization in separate blocks",
            true,
            r#"
block0:
    enum.set_tag v0 #Some;
    v3.objref<i256> = enum.proj v0 #Some 0.i8;
    jump block1;
block1:
    obj.store v3 17.i256;
    jump block2;
block2:
    v4.i256 = obj.load v3;
    return v4;
"#,
        ),
        (
            "loop preserves preheader proof",
            true,
            r#"
block0:
    v2.objref<@OptionI256> = enum.assert_variant_ref v0 #Some;
    v3.objref<i256> = enum.proj v0 #Some 0.i8;
    jump block1;
block1:
    v4.i256 = obj.load v3;
    br v1 block1 block2;
block2:
    return v4;
"#,
        ),
        (
            "loop cannot invent initialization",
            false,
            r#"
block0:
    v3.objref<i256> = enum.proj v0 #Some 0.i8;
    jump block1;
block1:
    v4.i256 = obj.load v3;
    br v1 block1 block2;
block2:
    return v4;
"#,
        ),
        (
            "backedge invalidates preheader proof",
            false,
            r#"
block0:
    v2.objref<@OptionI256> = enum.assert_variant_ref v0 #Some;
    v3.objref<i256> = enum.proj v0 #Some 0.i8;
    jump block1;
block1:
    v4.i256 = obj.load v3;
    br v1 block2 block3;
block2:
    enum.set_tag v0 #None;
    jump block1;
block3:
    return v4;
"#,
        ),
        (
            "write through asserted alias invalidates proof",
            false,
            r#"
block0:
    v2.objref<@OptionI256> = enum.assert_variant_ref v0 #Some;
    v3.objref<i256> = enum.proj v0 #Some 0.i8;
    jump block1;
block1:
    enum.set_tag v2 #None;
    jump block2;
block2:
    v4.i256 = obj.load v3;
    return v4;
"#,
        ),
        (
            "call on one incoming path invalidates proof",
            false,
            r#"
block0:
    v2.objref<@OptionI256> = enum.assert_variant_ref v0 #Some;
    v3.objref<i256> = enum.proj v0 #Some 0.i8;
    br v1 block1 block2;
block1:
    call %retag v0;
    jump block3;
block2:
    jump block3;
block3:
    v4.i256 = obj.load v3;
    return v4;
"#,
        ),
        (
            "reassertion after mutation restores proof",
            true,
            r#"
block0:
    v2.objref<@OptionI256> = enum.assert_variant_ref v0 #Some;
    v3.objref<i256> = enum.proj v0 #Some 0.i8;
    jump block1;
block1:
    call %retag v0;
    v5.objref<@OptionI256> = enum.assert_variant_ref v2 #Some;
    jump block2;
block2:
    v4.i256 = obj.load v3;
    return v4;
"#,
        ),
    ];
    for (name, valid, blocks) in cases {
        let src = format!(
            r#"
target = "evm-ethereum-osaka"
type @OptionI256 = enum {{ #None, #Some(i256), }};
func private %retag(v0.objref<@OptionI256>) -> unit {{
block0:
    enum.set_tag v0 #None;
    return;
}}
func private %check(v0.objref<@OptionI256>, v1.i1) -> i256 {{
{blocks}
}}
"#
        );
        let parsed = parse_module(&src).unwrap_or_else(|err| panic!("{name}: {err:?}"));
        let cfg = VerifierConfig::for_level(VerificationLevel::Full);
        let report = verify_module(&parsed.module, &cfg);
        if valid {
            assert!(report.is_ok(), "{name}: expected valid IR, got {report}");
        } else {
            assert!(
                has_code(&report, "IR0600"),
                "{name}: expected missing enum field proof, got {report}"
            );
        }
    }
}

#[test]
fn enum_branch_proof_includes_every_case_and_default_reaching_a_destination() {
    let cases = [
        (
            "shared case and default",
            "block1 (1.enumtag(@OptionI256) block1)",
            false,
        ),
        (
            "distinct case and default",
            "block2 (1.enumtag(@OptionI256) block1)",
            true,
        ),
        (
            "single remaining default variant",
            "block1 (0.enumtag(@OptionI256) block2)",
            true,
        ),
        (
            "two cases share destination",
            "block2 (0.enumtag(@OptionI256) block1) (1.enumtag(@OptionI256) block1)",
            false,
        ),
        (
            "exhaustive cases leave default unreachable",
            "block1 (0.enumtag(@OptionI256) block2) (1.enumtag(@OptionI256) block1)",
            true,
        ),
    ];
    for (name, targets, valid) in cases {
        let src = format!(
            r#"
target = "evm-ethereum-osaka"
type @OptionI256 = enum {{ #None, #Some(i256), }};
func private %check(v0.objref<@OptionI256>) -> i256 {{
block0:
    v1.objref<i256> = enum.proj v0 #Some 0.i8;
    obj.store v1 17.i256;
    v2.enumtag(@OptionI256) = enum.get_tag v0;
    br_table v2 {targets};
block1:
    v3.i256 = obj.load v1;
    return v3;
block2:
    return 0.i256;
}}
"#
        );
        let parsed = parse_module(&src).unwrap_or_else(|err| panic!("{name}: {err:?}"));
        let cfg = VerifierConfig::for_level(VerificationLevel::Full);
        let report = verify_module(&parsed.module, &cfg);
        if valid {
            assert!(report.is_ok(), "{name}: expected valid IR, got {report}");
        } else {
            assert!(
                has_code(&report, "IR0600"),
                "{name}: expected missing enum variant proof, got {report}"
            );
        }
    }
}

#[test]
fn enum_branch_proofs_require_a_current_tag_observation() {
    let cases = [
        ("payload store preserves tag", true, "", "v4"),
        (
            "retag invalidates observation",
            false,
            "enum.set_tag v0 #None;",
            "v4",
        ),
        (
            "asserted alias retag invalidates observation",
            false,
            r#"
    v5.objref<@OptionI256> = enum.assert_variant_ref v0 #Some;
    enum.set_tag v5 #None;
"#,
            "v4",
        ),
        (
            "unknown parameter alias invalidates observation",
            false,
            "enum.set_tag v2 #None;",
            "v4",
        ),
        (
            "call invalidates observation",
            false,
            "call %retag v0;",
            "v4",
        ),
        (
            "whole object store invalidates observation",
            false,
            r#"
    v5.@OptionI256 = enum.make @OptionI256 #None;
    obj.store v0 v5;
"#,
            "v4",
        ),
        (
            "variant write invalidates observation",
            false,
            "enum.write_variant v0 #None;",
            "v4",
        ),
        (
            "unconditional edge preserves observation",
            true,
            r#"
    jump block1;
block1:
"#,
            "v4",
        ),
        (
            "diamond preserves observation",
            true,
            r#"
    br v1 block4 block5;
block4:
    jump block1;
block5:
    jump block1;
block1:
"#,
            "v4",
        ),
        (
            "mutation on one incoming path invalidates observation",
            false,
            r#"
    br v1 block4 block5;
block4:
    enum.set_tag v0 #None;
    jump block1;
block5:
    jump block1;
block1:
"#,
            "v4",
        ),
        (
            "phi alias mutation invalidates observation",
            false,
            r#"
    br v1 block4 block5;
block4:
    jump block1;
block5:
    jump block1;
block1:
    v5.objref<@OptionI256> = phi (v0 block4) (v0 block5);
    enum.set_tag v5 #None;
"#,
            "v4",
        ),
        (
            "read-only loop preserves observation",
            true,
            r#"
    jump block4;
block4:
    br v1 block4 block1;
block1:
"#,
            "v4",
        ),
        (
            "loop mutation invalidates observation",
            false,
            r#"
    jump block4;
block4:
    enum.set_tag v0 #None;
    br v1 block4 block1;
block1:
"#,
            "v4",
        ),
        (
            "loop rereads after mutation",
            true,
            r#"
    jump block4;
block4:
    enum.set_tag v0 #None;
    v9.enumtag(@OptionI256) = enum.get_tag v0;
    br v1 block4 block1;
block1:
"#,
            "v9",
        ),
        (
            "fresh observation after retag",
            true,
            r#"
    enum.set_tag v0 #None;
    v9.enumtag(@OptionI256) = enum.get_tag v0;
"#,
            "v9",
        ),
        (
            "fresh observation after call",
            true,
            r#"
    call %retag v0;
    v9.enumtag(@OptionI256) = enum.get_tag v0;
"#,
            "v9",
        ),
        (
            "explicit current variant needs no saved observation",
            true,
            "enum.set_tag v0 #Some;",
            "v4",
        ),
    ];
    for (name, valid, transition, scrutinee) in cases {
        let unused_block = if transition.contains("block1:") {
            ""
        } else {
            "block1:\n    unreachable;"
        };
        let src = format!(
            r#"
target = "evm-ethereum-osaka"
type @OptionI256 = enum {{ #None, #Some(i256), }};
func private %retag(v0.objref<@OptionI256>) -> unit {{
block0:
    enum.set_tag v0 #None;
    return;
}}
func private %check(v0.objref<@OptionI256>, v1.i1, v2.objref<@OptionI256>) -> i256 {{
block0:
    v3.objref<i256> = enum.proj v0 #Some 0.i8;
    v4.enumtag(@OptionI256) = enum.get_tag v0;
    {transition}
    obj.store v3 17.i256;
    br_table {scrutinee} block3 (1.enumtag(@OptionI256) block2);
block2:
    v6.i256 = obj.load v3;
    return v6;
block3:
    return 0.i256;
{unused_block}
}}
"#
        );
        let parsed = parse_module(&src).unwrap_or_else(|err| panic!("{name}: {err:?}"));
        let cfg = VerifierConfig::for_level(VerificationLevel::Full);
        let report = verify_module(&parsed.module, &cfg);
        if valid {
            assert!(report.is_ok(), "{name}: expected valid IR, got {report}");
        } else {
            assert!(
                has_code(&report, "IR0600"),
                "{name}: expected missing current variant proof, got {report}"
            );
        }
    }
}

#[test]
fn noalias_is_only_valid_on_object_reference_arguments() {
    let source = |arg: &str| {
        format!(
            r#"
target = "evm-ethereum-osaka"
func private %f(noalias v0.{arg}) {{
block0:
    return;
}}
"#
        )
    };
    let config = VerifierConfig::for_level(VerificationLevel::Full);
    let valid = parse_module(&source("objref<i256>")).unwrap();
    assert!(!verify_module(&valid.module, &config).has_errors());
    let invalid = parse_module(&source("i256")).unwrap();
    let report = verify_module(&invalid.module, &config);
    assert!(
        has_message(&report, "only an object reference argument can be noalias"),
        "{report}"
    );
}

#[test]
fn nocapture_is_only_valid_on_object_reference_arguments() {
    let source = |arg: &str| {
        format!(
            r#"
target = "evm-ethereum-osaka"
func private %f(noalias nocapture v0.{arg}) {{
block0:
    return;
}}
"#
        )
    };
    let config = VerifierConfig::for_level(VerificationLevel::Full);
    let valid = parse_module(&source("objref<i256>")).unwrap();
    assert!(!verify_module(&valid.module, &config).has_errors());
    let text = ModuleWriter::new(&valid.module).dump_string();
    assert!(
        text.contains("%f(noalias nocapture v0.objref<i256>)"),
        "{text}"
    );
    // A declaration has no object references, so no valid `nocapture` mark.
    let invalid =
        source("i256").replace("\nfunc", "\ndeclare external %g(i1, nocapture i256);\nfunc");
    let invalid = parse_module(&invalid).unwrap();
    let text = ModuleWriter::new(&invalid.module).dump_string();
    assert!(text.contains("%g(i1, nocapture i256)"), "{text}");
    let report = verify_module(&invalid.module, &config);
    assert_eq!(
        report
            .errors()
            .filter(|diagnostic| diagnostic.message
                == "only an object reference argument can be nocapture")
            .count(),
        2,
        "{report}"
    );
}

#[test]
fn readonly_arguments_are_unwritten_object_references() {
    let source = |arg: &str, body: &str| {
        format!(
            r#"
target = "evm-ethereum-osaka"
type @Pair = {{i256, i256}};
func private %f(noalias nocapture readonly v0.{arg}) {{
block0:
{body}
    return;
}}
"#
        )
    };
    let config = VerifierConfig::for_level(VerificationLevel::Full);
    let errors = |source: &str, message: &str| {
        let parsed = parse_module(source).unwrap();
        let report = verify_module(&parsed.module, &config);
        report
            .errors()
            .filter(|diagnostic| diagnostic.message == message)
            .count()
    };
    let read = "    v1.objref<i256> = obj.proj v0 1.i8;\n    v2.i256 = obj.load v1;";
    let valid = parse_module(&source("objref<@Pair>", read)).unwrap();
    assert!(!verify_module(&valid.module, &config).has_errors());
    // A declaration has no object references, so no valid `readonly` mark.
    let invalid =
        source("i256", "").replace("\nfunc", "\ndeclare external %g(i1, readonly i256);\nfunc");
    assert_eq!(
        errors(
            &invalid,
            "only an object reference argument can be readonly"
        ),
        2
    );
    // Stores into the object, whole or through a projection, break the mark.
    let writes = "    v1.@Pair = obj.load v0;\n    obj.store v0 v1;\n    v2.objref<i256> = obj.proj v0 1.i8;\n    obj.store v2 0.i256;";
    assert_eq!(
        errors(
            &source("objref<@Pair>", writes),
            "a readonly argument's object cannot be written"
        ),
        2
    );
}

#[test]
fn selects_accept_integers_and_pointers_of_one_type() {
    let src = r#"
target = "evm-ethereum-london"

func public %selects(v0.i1, v1.i8, v2.i8, v3.i256, v4.i256, v5.*i32, v6.*i32) -> unit {
    block0:
        v7.i8 = select v0 v1 v2;
        v8.i256 = select v0 v3 v4;
        v9.*i32 = select v0 v5 v6;
        return;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(!report.has_errors(), "unexpected errors: {report}");
}

#[test]
fn selects_reject_wide_conditions_and_mixed_types() {
    let src = r#"
target = "evm-ethereum-london"

func public %wide_condition(v0.i8, v1.i8, v2.i8) -> unit {
    block0:
        v3.i8 = select v0 v1 v2;
        return;
}

func public %mixed(v0.i1, v1.i8, v2.i16) -> unit {
    block0:
        v3.i8 = select v0 v1 v2;
        return;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(
        has_message(&report, "select condition type must be i1"),
        "expected the condition rejection, got {report}"
    );
    assert!(
        has_message(
            &report,
            "select values must have one integral or pointer type"
        ),
        "expected the type rejection, got {report}"
    );
}

#[test]
fn sha256_compress_takes_eight_and_sixteen_words() {
    let src = r#"
target = "x86_64-unknown-native"

func public %good(v0.*[i32; 8], v1.*[i32; 16]) -> unit {
    block0:
        v2.[i32; 8] = mload v0 [i32; 8];
        v3.[i32; 16] = mload v1 [i32; 16];
        v4.[i32; 8] = sha256_compress v2 v3;
        return;
}

func public %bad(v0.*[i32; 8], v1.*[i64; 8]) -> unit {
    block0:
        v2.[i32; 8] = mload v0 [i32; 8];
        v3.[i64; 8] = mload v1 [i64; 8];
        v4.[i32; 16] = sha256_compress v2 v3;
        return;
}
"#;

    let parsed = parse_module(src).expect("module should parse");
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let report = verify_module(&parsed.module, &cfg);

    assert!(
        has_message(&report, "sha256_compress block must be [i32; 16]"),
        "expected the block rejection, got {report}"
    );
    assert!(
        has_message(&report, "sha256_compress result must be [i32; 8]"),
        "expected the result rejection, got {report}"
    );
    assert!(
        !has_message(&report, "sha256_compress state must be [i32; 8]"),
        "the state is well typed, got {report}"
    );
    assert_eq!(
        report.diagnostics.len(),
        2,
        "only %bad's operands are wrong, got {report}"
    );
}

#[test]
fn zero_values_need_a_zero_of_their_type() {
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    let ok = r#"
target = "evm-ethereum-london"
type @pair = {i32, [i8; 2]};
type @flag = enum { #A(i8), #B };
func private %pair() -> @pair {
    block0:
        return zero.@pair;
}
func private %flag() -> @flag {
    block0:
        return zero.@flag;
}
func private %null() -> *i8 {
    block0:
        return zero.*i8;
}
"#;
    if let Err(err) = parse_and_verify_module(ok, &cfg) {
        panic!("zero values of inhabited types should verify: {err:?}");
    }
    // An enum without variants has no value, so no zero either, nor does an
    // aggregate holding one.
    for (ty, decls) in [
        ("@never", "type @never = enum {};"),
        (
            "@holder",
            "type @never = enum {};\ntype @holder = {i8, @never};",
        ),
    ] {
        let src = format!(
            "target = \"evm-ethereum-london\"\n{decls}\nfunc private %f() -> {ty} {{\n    block0:\n        return zero.{ty};\n}}\n"
        );
        let Err(ParseVerifyError::Verify(report)) = parse_and_verify_module(&src, &cfg) else {
            panic!("zero.{ty} should fail verification");
        };
        assert!(
            has_message(
                &report,
                "zero value of a type with no zero: an enum without variants or a function"
            ),
            "{report}"
        );
    }
}

#[test]
fn uninhabited_types_rejected_in_signatures_and_ssa_values() {
    let cfg = VerifierConfig::for_level(VerificationLevel::Full);

    // Inhabited containers and pointers to uninhabited types are allowed.
    let ok = r#"
target = "evm-ethereum-osaka"
type @empty = enum {};
type @flipped = enum { #Err(@empty), #Ok(i256) };
type @opt = enum { #None, #Some(@empty) };
func private %ptr(v0.*@empty) -> *@empty {
    block0:
        return v0;
}
func private %empty_arr(v0.[@empty; 0]) -> [@empty; 0] {
    block0:
        return v0;
}
func private %flipped(v0.i256) -> @flipped {
    block0:
        v1.@flipped = enum.make @flipped #Ok (v0);
        return v1;
}
func private %opt_none() -> @opt {
    block0:
        return zero.@opt;
}
"#;
    if let Err(err) = parse_and_verify_module(ok, &cfg) {
        panic!("inhabited containers/pointers of uninhabited types should verify: {err:?}");
    }

    // `zero.@flipped` is still rejected because variant 0 is uninhabited.
    let bad_zero = r#"
target = "evm-ethereum-osaka"
type @empty = enum {};
type @flipped = enum { #Err(@empty), #Ok(i256) };
func private %f() -> @flipped {
    block0:
        return zero.@flipped;
}
"#;
    let Err(ParseVerifyError::Verify(report)) = parse_and_verify_module(bad_zero, &cfg) else {
        panic!("zero.@flipped should fail verification");
    };
    assert!(
        has_message(
            &report,
            "zero value of a type with no zero: an enum without variants or a function"
        ),
        "{report}"
    );

    // Uninhabited parameters, returns, and SSA values are rejected (V4).
    for (name, src) in [
        (
            "empty_enum_param",
            r#"
target = "evm-ethereum-osaka"
type @empty = enum {};
func private %f(v0.@empty) {
    block0:
        unreachable;
}
"#,
        ),
        (
            "all_empty_enum_ret",
            r#"
target = "evm-ethereum-osaka"
type @empty = enum {};
type @all_empty = enum { #A(@empty), #B(i256, @empty) };
func private %f() -> @all_empty {
    block0:
        unreachable;
}
"#,
        ),
        (
            "struct_with_empty_param",
            r#"
target = "evm-ethereum-osaka"
type @empty = enum {};
type @mixed = { i256, @empty };
func private %f(v0.@mixed) {
    block0:
        unreachable;
}
"#,
        ),
        (
            "nonempty_array_of_empty_ssa",
            r#"
target = "evm-ethereum-osaka"
type @empty = enum {};
func private %f(v0.*[@empty; 3]) {
    block0:
        v1.[@empty; 3] = mload v0 [@empty; 3];
        return;
}
"#,
        ),
        (
            "uninhabited_enum_tag_ssa",
            r#"
target = "evm-ethereum-osaka"
type @empty = enum {};
func private %f(v0.objref<@empty>) {
    block0:
        v1.enumtag(@empty) = enum.get_tag v0;
        return;
}
"#,
        ),
    ] {
        let Err(ParseVerifyError::Verify(report)) = parse_and_verify_module(src, &cfg) else {
            panic!("{name} should fail V4 verification");
        };
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.message.contains("uninhabited type")),
            "{name} expected uninhabited-type diagnostic, got:\n{report}"
        );
    }
}

#[test]
fn default_less_br_table_requires_exhaustive_enum_tag() {
    let cfg = VerifierConfig::for_level(VerificationLevel::Standard);

    let ok_enum = r#"
target = "evm-ethereum-osaka"
type @E = enum { #A, #B, #C };
func private %f(v0.enumtag(@E)) -> i256 {
    block0:
        br_table v0 (0.enumtag(@E) block1) (1.enumtag(@E) block2) (2.enumtag(@E) block3);
    block1:
        return 1.i256;
    block2:
        return 2.i256;
    block3:
        return 3.i256;
}
"#;
    assert!(parse_and_verify_module(ok_enum, &cfg).is_ok());

    let bad_non_exhaustive_enum = r#"
target = "evm-ethereum-osaka"
type @E = enum { #A, #B, #C };
func private %f(v0.enumtag(@E)) -> i256 {
    block0:
        br_table v0 (0.enumtag(@E) block1) (1.enumtag(@E) block2);
    block1:
        return 1.i256;
    block2:
        return 2.i256;
}
"#;
    let Err(ParseVerifyError::Verify(report)) =
        parse_and_verify_module(bad_non_exhaustive_enum, &cfg)
    else {
        panic!("non-exhaustive default-less enum br_table must fail");
    };
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.code == DiagnosticCode::NonExhaustiveBrTable
                && d.message.contains("must cover every variant")),
        "{report}"
    );

    let bad_int = r#"
target = "evm-ethereum-osaka"
func private %f(v0.i256) -> i256 {
    block0:
        br_table v0 (0.i256 block1) (1.i256 block2);
    block1:
        return 1.i256;
    block2:
        return 2.i256;
}
"#;
    let Err(ParseVerifyError::Verify(report)) = parse_and_verify_module(bad_int, &cfg) else {
        panic!("default-less integer br_table must fail");
    };
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.code == DiagnosticCode::NonExhaustiveBrTable
                && d.message.contains("exhaustive enum tag scrutinee")),
        "{report}"
    );
}

#[test]
fn evm_mload_bytes_rejects_constant_length_above_32() {
    let cfg = VerifierConfig::for_level(VerificationLevel::Full);
    let source = |len: &str| {
        format!(
            r#"
target = "evm-ethereum-osaka"
func public %f(v0.*i8, v1.i256) -> i256 {{
    block0:
        v2.i256 = evm_mload_bytes v0 {len};
        return v2;
}}
"#
        )
    };
    for len in ["0.i256", "32.i256", "v1"] {
        let result = parse_and_verify_module(&source(len), &cfg);
        assert!(result.is_ok(), "length {len} must verify");
    }
    for len in ["33.i256", "-1.i256"] {
        let Err(ParseVerifyError::Verify(report)) = parse_and_verify_module(&source(len), &cfg)
        else {
            panic!("length {len} must be rejected");
        };
        assert!(
            has_code(&report, "IR0614"),
            "length {len} expected IR0614, got:\n{report}"
        );
    }
}

#[test]
fn enum_tag_immediates_must_be_variant_indices() {
    // Enum lowering truncates a tag to its enum's tag type, so `2.enumtag(@E)`
    // would become a second `0.i1` key.
    let cfg = VerifierConfig::for_level(VerificationLevel::Fast);
    let source = |tag: &str| {
        format!(
            r#"
target = "evm-ethereum-osaka"
type @E = enum {{ #A, #B }};
func private %f(v0.enumtag(@E)) -> i256 {{
    block0:
        br_table v0 block3 (0.enumtag(@E) block1) ({tag}.enumtag(@E) block2);
    block1:
        return 1.i256;
    block2:
        return 2.i256;
    block3:
        return 3.i256;
}}
"#
        )
    };
    assert!(parse_and_verify_module(&source("1"), &cfg).is_ok());
    for tag in ["2", "-1"] {
        let Err(ParseVerifyError::Verify(report)) = parse_and_verify_module(&source(tag), &cfg)
        else {
            panic!("tag {tag} must be rejected");
        };
        assert!(
            has_code(&report, "IR0615"),
            "tag {tag} expected IR0615, got:\n{report}"
        );
    }

    let module = parse_module(&source("1")).unwrap().module;
    let enum_ty = module
        .ctx
        .with_ty_store(|store| store.lookup_enum("E"))
        .unwrap();
    module.ctx.with_gv_store_mut(|store| {
        store.make_gv(GlobalVariableData::constant(
            "tag".to_string(),
            Type::EnumTag(enum_ty),
            Linkage::Private,
            GvInitializer::Immediate(Immediate::EnumTag {
                enum_ty,
                value: I256::from(2),
            }),
        ))
    });
    let report = verify_module(&module, &cfg);
    assert!(has_code(&report, "IR0615"), "{report}");
}

#[test]
fn evm_fixed_memory_limit_rejects_backend_slots_and_out_of_bounds_scratch() {
    let cfg = VerifierConfig::for_level(VerificationLevel::Full);

    let ok_scratch = r#"
target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x40
func public %ok(v0.i256) {
    block0:
        mstore 0.i256 v0 i256;
        v1.i256 = mload 32.i256 i256;
        v2.*i8 = evm_malloc 32.i256;
        mstore v2 v1 i256;
        evm_revert 0.i256 36.i256;
}
"#;
    assert!(parse_and_verify_module(ok_scratch, &cfg).is_ok());

    for (name, src, needle) in [
        (
            "free_ptr_slot",
            r#"
target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x40
func public %bad() -> i256 {
    block0:
        v0.i256 = mload 64.i256 i256;
        return v0;
}
"#,
            "backend-owned slot",
        ),
        (
            "free_ptr_slot_via_int_to_ptr",
            r#"
target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x40
func public %bad() -> i256 {
    block0:
        v0.*i256 = int_to_ptr 64.i256 *i256;
        v1.i256 = mload v0 i256;
        return v1;
}
"#,
            "backend-owned slot",
        ),
        (
            "dyn_sp_slot",
            r#"
target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x40
func public %bad(v0.i256) {
    block0:
        mstore 128.i256 v0 i256;
        return;
}
"#,
            "backend-owned slot",
        ),
        (
            "past_declared_limit",
            r#"
target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x40
func public %bad() -> i256 {
    block0:
        v0.i256 = mload 96.i256 i256;
        return v0;
}
"#,
            "exceeds declared fixed scratch bounds",
        ),
    ] {
        let Err(ParseVerifyError::Verify(report)) = parse_and_verify_module(src, &cfg) else {
            panic!("{name} should fail E2 verification");
        };
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.code == DiagnosticCode::EvmFixedMemoryOutOfBounds
                    && d.message.contains(needle)),
            "{name} expected `{needle}`, got:\n{report}"
        );
    }
}

#[test]
fn evm_fixed_memory_limit_defaults_to_0xa0_and_keeps_the_free_pointer_when_undeclared() {
    let cfg = VerifierConfig::for_level(VerificationLevel::Full);
    let source = |header: &str, access: &str| {
        format!(
            r#"
target = "evm-ethereum-osaka"
{header}
func public %f(v0.i256) {{
    block0:
        mstore 64.i256 v0 i256;
        {access}
        return;
}}
"#
        )
    };
    let rejections = |source: &str| match parse_and_verify_module(source, &cfg) {
        Ok(_) => 0,
        Err(ParseVerifyError::Verify(report)) => report
            .diagnostics
            .iter()
            .filter(|d| d.code == DiagnosticCode::EvmFixedMemoryOutOfBounds)
            .count(),
        Err(err) => panic!("{err:?}"),
    };
    // A module that declares no limit shares the free pointer and gets
    // `[0, 0xa0)` less the dynamic stack pointer slot.
    for (access, rejected) in [
        ("mstore 96.i256 v0 i256;", 0),
        // solcore-rs reads its zero slot at `0x60`, the last word below the
        // dynamic stack pointer slot.
        ("v1.i256 = mload 96.i256 i256;", 0),
        ("v1.i256 = mload 97.i256 i256;", 1),
        ("mstore 128.i256 v0 i256;", 1),
        ("mstore 144.i256 v0 i256;", 1),
        ("mstore 160.i256 v0 i256;", 1),
        ("mstore 512.i256 v0 i256;", 1),
    ] {
        assert_eq!(rejections(&source("", access)), rejected, "{access}");
    }
    // A declared limit covers the high access but rejects the free-pointer
    // slot.
    assert_eq!(
        rejections(&source(
            "evm_fixed_memory_limit = 0x400",
            "mstore 512.i256 v0 i256;"
        )),
        1
    );
}

#[test]
fn evm_halt_payload_may_leave_the_default_region_when_undeclared() {
    let cfg = VerifierConfig::for_level(VerificationLevel::Full);
    let rejections = |body: &str| {
        let source = format!(
            r#"
target = "evm-ethereum-osaka"
func private %g() {{
    block0:
        return;
}}
func public %f(v0.i256) {{
    block0:
        {body}
}}
"#
        );
        match parse_and_verify_module(&source, &cfg) {
            Ok(_) => 0,
            Err(ParseVerifyError::Verify(report)) => report
                .diagnostics
                .iter()
                .filter(|d| d.code == DiagnosticCode::EvmFixedMemoryOutOfBounds)
                .count(),
            Err(err) => panic!("{err:?}"),
        }
    };
    // The payload of the halt that follows, and the halt's own read, may lie
    // anywhere; the same write is checked when something else runs between.
    for (body, rejected) in [
        (
            "mstore 128.i256 v0 i256;\n        evm_return 128.i256 32.i256;",
            0,
        ),
        (
            "mstore 512.i256 v0 i256;\n        evm_revert 512.i256 32.i256;",
            0,
        ),
        (
            "mstore 128.i256 v0 i256;\n        v1.i256 = mload 128.i256 i256;\n        evm_return 128.i256 32.i256;",
            3,
        ),
        (
            "mstore 128.i256 v0 i256;\n        call %g;\n        evm_return 128.i256 32.i256;",
            2,
        ),
        (
            "mstore 128.i256 v0 i256;\n        v1.i256 = mload 0.i256 i256;\n        evm_return 128.i256 32.i256;",
            2,
        ),
        (
            "mstore 128.i256 v0 i256;\n        v1.i256 = mload 128.i256 i256;\n        mstore 0.i256 v1 i256;\n        evm_return 0.i256 32.i256;",
            2,
        ),
    ] {
        assert_eq!(rejections(body), rejected, "{body}");
    }
}

#[test]
fn evm_fixed_memory_limit_zero_rejects_every_fixed_access_but_memory_free_terminals() {
    let cfg = VerifierConfig::for_level(VerificationLevel::Full);
    let module = |body: &str| {
        format!(
            "target = \"evm-ethereum-osaka\"\nevm_fixed_memory_limit = 0\nfunc public %f(v0.i256) {{\n    block0:\n        {body}\n}}\n"
        )
    };
    for body in [
        "evm_revert 0.i256 0.i256;",
        "evm_return 0.i256 0.i256;",
        "evm_return_code 0.i256 v0;",
        "evm_revert_word 1.i256 v0;",
    ] {
        let result = parse_and_verify_module(&module(body), &cfg);
        assert!(result.is_ok(), "{body}: {:?}", result.err());
    }
    for body in [
        "mstore 0.i256 v0 i256;\n        return;",
        // A dynamic-length payload at a literal address is not bounded by the
        // region, even right before its `evm_return`.
        "evm_code_copy 0.i256 0.i256 v0;\n        evm_return 0.i256 v0;",
    ] {
        let Err(ParseVerifyError::Verify(report)) = parse_and_verify_module(&module(body), &cfg)
        else {
            panic!("{body}: a declared empty region rejects it");
        };
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.code == DiagnosticCode::EvmFixedMemoryOutOfBounds),
            "{body}: {report}"
        );
    }
}

#[test]
fn evm_fixed_memory_limit_must_fit_its_target() {
    let cfg = VerifierConfig::for_level(VerificationLevel::Full);
    let evm = Evm::new(TargetTriple::parse("evm-ethereum-osaka").unwrap());
    let wasm = Wasm32::new(TargetTriple::parse("wasm32-unknown-native").unwrap());
    for (ctx, needle) in [
        (
            ModuleCtx::new(&evm).with_evm_fixed_memory_limit(u32::MAX),
            "does not end within a 32-bit word",
        ),
        (
            ModuleCtx::new(&wasm).with_evm_fixed_memory_limit(0),
            "non-EVM target",
        ),
    ] {
        let report = verify_module(&ModuleBuilder::new(ctx).build(), &cfg);
        assert!(
            report
                .diagnostics
                .iter()
                .any(|d| d.code == DiagnosticCode::EvmFixedMemoryOutOfBounds
                    && d.message.contains(needle)),
            "{needle}: {report}"
        );
    }
    let ctx = ModuleCtx::new(&evm).with_evm_fixed_memory_limit(0xffff_ffe0);
    assert!(verify_module(&ModuleBuilder::new(ctx).build(), &cfg).is_ok());
}

fn trailer_module(runtime_body: &str, directives: &str) -> String {
    format!(
        r#"
target = "evm-ethereum-osaka"

global public const [i8; 4] $meta = [1, 2, 3, 4];

func public %runtime() {{
    block0:
{runtime_body}
        evm_return 0.i256 0.i256;
}}

object @Contract {{
  section runtime {{
    entry %runtime;
{directives}
  }}
}}
"#
    )
}

#[test]
fn a_trailer_is_verified() {
    let cfg = VerifierConfig::for_level(VerificationLevel::Full);
    let report_for = |body: &str, directives: &str| {
        let parsed = parse_module(&trailer_module(body, directives)).expect("module should parse");
        verify_module(&parsed.module, &cfg)
    };

    let report = report_for("", "    trailer $meta;");
    assert!(report.is_ok(), "expected no verifier errors, got {report}");

    let report = report_for("", "    trailer $meta;\n    trailer $meta;");
    assert!(
        has_message(&report, "section has multiple trailer directives"),
        "{report}"
    );

    // The trailer's bytes have no address, so code can't address its global.
    let addressed = "section addresses the global of its trailer";
    let report = report_for("        v0.i256 = sym_addr $meta;", "    trailer $meta;");
    assert!(has_message(&report, addressed), "{report}");
    let report = report_for("        v0.i256 = sym_size $meta;", "    trailer $meta;");
    assert!(has_message(&report, addressed), "{report}");
    let report = report_for("", "    trailer $meta;\n    data $meta;");
    assert!(has_message(&report, addressed), "{report}");
}
