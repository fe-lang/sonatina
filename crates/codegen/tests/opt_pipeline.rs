mod common;

use dir_test::{Fixture, dir_test};
use sonatina_codegen::{
    OptLevel,
    domtree::DomTree,
    loop_analysis::LoopTree,
    optim::{
        Pass, Step, gvn::GvnSolver, licm::LicmSolver, pipeline::Pipeline,
        scalar_canonicalize::ScalarCanonicalize, sccp::SccpSolver,
    },
};
use sonatina_ir::{
    ControlFlowGraph, Module,
    ir_writer::{FuncWriter, ModuleWriter},
    module::FuncRef,
};
use sonatina_parser::parse_module;
use sonatina_verifier::{VerificationLevel, VerifierConfig, verify_module, verify_module_or_panic};

#[dir_test(
    dir: "$CARGO_MANIFEST_DIR/test_files/opt_pipeline/",
    glob: "*.sntn"
)]
fn test_opt_pipeline(fixture: Fixture<&str>) {
    let mut parsed = common::parse_module(fixture.path());
    let verifier_cfg = VerifierConfig::for_level(VerificationLevel::Full);
    verify_module_or_panic(&parsed.module, &verifier_cfg);
    Pipeline::size().run(&mut parsed.module);
    verify_module_or_panic(&parsed.module, &verifier_cfg);

    let mut writer = ModuleWriter::with_debug_provider(&parsed.module, &parsed.debug);
    snap_test!(writer.dump_string(), fixture.path());
}

#[test]
fn native_pipelines_inline_helpers_with_many_call_sites() {
    // EVM tuning keeps a helper with many call sites out of line to save
    // bytecode; native code inlines it.
    let calls: String = (0..8)
        .map(|i| format!("        call %push v0 {i}.i64;\n"))
        .collect();
    let source = format!(
        r#"
target = "x86_64-unknown-native"

declare external %fault(*i64);

func private %push(v0.*i64, v1.i64) {{
    block0:
        v2.i64 = mload v0 i64;
        v3.i1 = lt v2 1024.i64;
        br v3 block1 block2;
    block1:
        v4.i64 = mul v1 v2;
        v5.i64 = xor v4 v1;
        v6.i64 = add v5 v2;
        v7.i64 = add v2 1.i64;
        mstore v0 v7 i64;
        v8.i64 = ptr_to_int v0 i64;
        v9.i64 = add v8 8.i64;
        v10.*i64 = int_to_ptr v9 *i64;
        mstore v10 v6 i64;
        return;
    block2:
        call %fault v0;
        return;
}}

func public %entry(v0.*i64) {{
    block0:
{calls}        return;
}}
"#
    );
    let optimized = |pipeline: Pipeline| {
        let mut parsed = parse_module(&source).unwrap();
        pipeline.run(&mut parsed.module);
        verify_module_or_panic(
            &parsed.module,
            &VerifierConfig::for_level(VerificationLevel::Full),
        );
        ModuleWriter::new(&parsed.module).dump_string()
    };
    let speed = optimized(Pipeline::speed());
    assert!(speed.contains("call %push"), "{speed}");
    for level in [OptLevel::O1, OptLevel::O2] {
        let native = optimized(Pipeline::native(level));
        assert!(!native.contains("call %push"), "{level:?}\n{native}");
    }
}

#[test]
fn speed_pipeline_inlines_multi_use_helpers_called_in_loops() {
    // `%mix` has 26 instructions and two calls, both in the loop. Size code
    // keeps it out of line for the second copy; speed code inlines a call
    // in a loop, which pays its overhead on every iteration.
    let steps: String = (2..27)
        .map(|v| {
            let op = ["xor", "mul", "add"][v % 3];
            format!("        v{v}.i256 = {op} v{} v{};\n", v - 1, v - 2)
        })
        .collect();
    let source = format!(
        r#"
target = "evm-ethereum-osaka"

func private %mix(v0.i256, v1.i256) -> i256 {{
    block0:
{steps}        return v26;
}}

func public %entry(v0.i256, v1.i256) -> i256 {{
    block0:
        jump block1;
    block1:
        v2.i256 = phi (0.i256 block0) (v7 block1);
        v3.i256 = phi (v0 block0) (v6 block1);
        v4.i256 = call %mix v3 v2;
        v5.i256 = add v2 1.i256;
        v6.i256 = call %mix v4 v5;
        v7.i256 = add v2 2.i256;
        v8.i1 = lt v7 v1;
        br v8 block1 block2;
    block2:
        return v6;
}}
"#
    );
    let optimized = |pipeline: Pipeline| {
        let mut parsed = parse_module(&source).unwrap();
        pipeline.run(&mut parsed.module);
        verify_module_or_panic(
            &parsed.module,
            &VerifierConfig::for_level(VerificationLevel::Full),
        );
        ModuleWriter::new(&parsed.module).dump_string()
    };
    let speed = optimized(Pipeline::speed());
    assert!(!speed.contains("call %mix"), "{speed}");
    let size = optimized(Pipeline::size());
    assert!(size.contains("call %mix"), "{size}");
    let mut charged = Pipeline::speed();
    charged.inliner_config.loop_calls_skip_multi_use_penalty = false;
    let charged = optimized(charged);
    assert!(charged.contains("call %mix"), "{charged}");
}

#[test]
fn native_pipelines_keep_arguments_of_recursive_tail_callees() {
    // `halt` ignores what `step` passes it, but `step`'s calls in tail
    // position keep one signature for native code to dispatch through.
    let source = r#"
target = "x86_64-unknown-native"

func private %step(v0.i64, v1.i64) -> i64 {
    block0:
        br_table v0 block2 (0.i64 block1);
    block1:
        v2.i64 = call %halt v0 v1;
        return v2;
    block2:
        v3.i64 = sub v0 1.i64;
        v4.i64 = call %step v3 v1;
        return v4;
}

func inline(never) private %halt(v0.i64, v1.i64) -> i64 {
    block0:
        return 7.i64;
}

func public %run(v0.i64, v1.i64) -> i64 {
    block0:
        v2.i64 = call %step v0 v1;
        return v2;
}
"#;
    let halt_signature = |pipeline: Pipeline| {
        let mut parsed = parse_module(source).unwrap();
        pipeline.run(&mut parsed.module);
        let optimized = ModuleWriter::new(&parsed.module).dump_string();
        optimized
            .lines()
            .find(|line| line.contains("private %halt"))
            .map(str::to_string)
            .unwrap_or_else(|| panic!("`halt` was inlined:\n{optimized}"))
    };
    for level in [OptLevel::O2, OptLevel::Os] {
        let native = halt_signature(Pipeline::native(level));
        assert!(
            native.contains("%halt(v0.i64, v1.i64)"),
            "{level:?}: {native}"
        );
    }
    let speed = halt_signature(Pipeline::speed());
    assert!(!speed.contains("v1.i64"), "{speed}");
}

#[test]
fn native_pipelines_do_not_unroll_recursion_into_callers() {
    // `dispatch` and its arms call each other. `run`, outside the cycle, may
    // inline each member once along a chain, not the members those bodies
    // call in turn.
    let source = r#"
target = "x86_64-unknown-native"

func private %dispatch(v0.i64, v1.i64) -> i64 {
    block0:
        v2.i1 = eq v0 0.i64;
        br v2 block4 block1;
    block1:
        v3.i64 = and v0 1.i64;
        br_table v3 block3 (0.i64 block2);
    block2:
        v4.i64 = call %even v0 v1;
        jump block5;
    block3:
        v5.i64 = call %odd v0 v1;
        jump block5;
    block4:
        jump block5;
    block5:
        v6.i64 = phi (v4 block2) (v5 block3) (v1 block4);
        return v6;
}

func private %even(v0.i64, v1.i64) -> i64 {
    block0:
        v2.i64 = sub v0 1.i64;
        v3.i64 = add v1 1.i64;
        v4.i64 = call %dispatch v2 v3;
        return v4;
}

func private %odd(v0.i64, v1.i64) -> i64 {
    block0:
        v2.i64 = sub v0 1.i64;
        v3.i64 = add v1 2.i64;
        v4.i64 = call %dispatch v2 v3;
        return v4;
}

func public %run(v0.i64) -> i64 {
    block0:
        v1.i64 = call %dispatch v0 0.i64;
        return v1;
}
"#;
    let mut parsed = parse_module(source).unwrap();
    Pipeline::native(OptLevel::O2).run(&mut parsed.module);
    verify_module_or_panic(
        &parsed.module,
        &VerifierConfig::for_level(VerificationLevel::Full),
    );
    let optimized = ModuleWriter::new(&parsed.module).dump_string();
    let calls = optimized.matches("call %dispatch").count();
    assert!(calls <= 4, "{calls} calls of `dispatch`:\n{optimized}");
}

#[test]
fn native_pipelines_inline_helpers_with_slow_path_calls() {
    // Like a vector push: a bounds check, an out-of-line grow and a fault
    // flag, called from many sites. The call does not make it cold.
    let calls: String = (0..8)
        .map(|i| {
            let value = i + 2;
            format!("        v{value}.i64 = add v1 {i}.i64;\n        call %push v0 v{value};\n")
        })
        .collect();
    // The stored value's computation sizes the helper between the native
    // cold threshold and the native threshold.
    let mix: String = (100..110)
        .map(|v| format!("        v{}.i64 = add v{v} 3.i64;\n", v + 1))
        .collect();
    let source = format!(
        r#"
target = "x86_64-unknown-native"

declare external %grow(*i64) -> i1;

func private %push(v0.*i64, v1.i64) {{
    block0:
        v2.i64 = mload v0 i64;
        v3.i1 = lt v2 1024.i64;
        br v3 block2 block1;
    block1:
        mstore v0 11.i64 i64;
        return;
    block2:
        v4.i64 = ptr_to_int v0 i64;
        v5.i64 = add v4 8.i64;
        v6.*i64 = int_to_ptr v5 *i64;
        v7.i64 = mload v6 i64;
        v8.i1 = eq v2 v7;
        br v8 block3 block5;
    block3:
        v9.i1 = call %grow v0;
        br v9 block5 block4;
    block4:
        mstore v0 21.i64 i64;
        return;
    block5:
        v100.i64 = add v1 1.i64;
{mix}        v10.i64 = add v4 16.i64;
        v11.*i64 = int_to_ptr v10 *i64;
        v12.i64 = mload v11 i64;
        v13.i64 = mload v0 i64;
        v14.i64 = shl 3.i64 v13;
        v15.i64 = add v12 v14;
        v16.*i64 = int_to_ptr v15 *i64;
        mstore v16 v110 i64;
        v17.i64 = add v13 1.i64;
        mstore v0 v17 i64;
        return;
}}

func public %entry(v0.*i64, v1.i64) {{
    block0:
{calls}        return;
}}
"#
    );
    for level in [OptLevel::O1, OptLevel::O2] {
        let mut parsed = parse_module(&source).unwrap();
        Pipeline::native(level).run(&mut parsed.module);
        verify_module_or_panic(
            &parsed.module,
            &VerifierConfig::for_level(VerificationLevel::Full),
        );
        let native = ModuleWriter::new(&parsed.module).dump_string();
        assert!(!native.contains("call %push"), "{level:?}\n{native}");
    }
}

#[test]
fn optimized_ir_roundtrips_with_debug_names_after_inlining() {
    let source = r#"
target = "evm-ethereum-osaka"

func inline(always) private %checked_add(v0.i256, v1.i256) -> i256 {
    block0:
        (v2.i256, v3.i1) = uaddo v0 v1;
        br v3 block1 block2;
    block1:
        evm_revert 0.i256 0.i256;
    block2:
        return v2;
}

func public %entry(v3.i256, v4.i256) -> i256 {
    block0:
        v5.i256 = call %checked_add v3 v4;
        return v5;
}
"#;
    for pipeline in [Pipeline::size(), Pipeline::speed()] {
        let mut parsed = parse_module(source).unwrap();
        pipeline.run(&mut parsed.module);
        let text = ModuleWriter::with_debug_provider(&parsed.module, &parsed.debug).dump_string();
        assert!(!text.contains("call %checked_add"), "{text}");
        assert!(text.contains("uaddo"), "{text}");
        let reparsed = parse_module(&text)
            .unwrap_or_else(|errors| panic!("optimized output should parse: {errors:?}\n{text}"));
        let cfg = VerifierConfig::for_level(VerificationLevel::Full);
        assert!(verify_module(&parsed.module, &cfg).is_ok());
        assert!(verify_module(&reparsed.module, &cfg).is_ok());
        let canonical = parse_module(&ModuleWriter::new(&parsed.module).dump_string()).unwrap();
        assert_eq!(
            ModuleWriter::new(&reparsed.module).dump_string(),
            ModuleWriter::new(&canonical.module).dump_string()
        );
        assert_eq!(
            ModuleWriter::with_debug_provider(&reparsed.module, &reparsed.debug).dump_string(),
            text
        );
    }
}

#[test]
fn enum_extract_keeps_its_variant_proof() {
    // LICM must not hoist the guarded payload read out of the loop.
    let loop_source = r#"
target = "evm-ethereum-osaka"

type @OptionI64 = enum {
    #None,
    #Some(i64),
};

func inline(never) private %sum(v0.@OptionI64, v1.i64) -> i64 {
    block0:
        jump block1;

    block1:
        v2.i64 = phi (0.i64 block0) (v8 block3);
        v3.i64 = phi (0.i64 block0) (v7 block3);
        v4.i1 = lt v2 v1;
        br v4 block2 block5;

    block2:
        v5.i1 = enum.is_variant v0 #Some;
        br v5 block3 block4;

    block3:
        enum.assert_variant v0 #Some;
        v6.i64 = enum.extract v0 #Some 0.i8;
        v7.i64 = add v3 v6;
        v8.i64 = add v2 1.i64;
        jump block1;

    block4:
        return v3;

    block5:
        return v3;
}

func public %entry(v0.i1, v1.i64, v2.i64) -> i64 {
    block0:
        br v0 block1 block2;
    block1:
        v3.@OptionI64 = enum.make @OptionI64 #Some (v1);
        jump block3;
    block2:
        v4.@OptionI64 = enum.make @OptionI64 #None;
        jump block3;
    block3:
        v5.@OptionI64 = phi (v3 block1) (v4 block2);
        v6.i64 = call %sum v5 v2;
        return v6;
}
"#;
    // Jump threading must not recompute the payload read in `block5`, ahead
    // of the branch whose `block1` edge has not proven the variant yet.
    let join_source = r#"
target = "evm-ethereum-osaka"

type @Res = enum {
    #Err(i256),
    #Ok(i256),
};

func inline(never) private %guarded(v0.@Res, v1.i1, v2.i256, v3.i1) -> i256 {
    block0:
        br v1 block5 block6;

    block5:
        v4.i1 = enum.is_variant v0 #Ok;
        br v4 block2 block1;

    block1:
        enum.assert_variant v0 #Ok;
        jump block2;

    block2:
        v5.i1 = phi (1.i1 block5) (0.i1 block1);
        v6.i256 = enum.extract v0 #Ok 0.i256;
        br v5 block3 block4;

    block6:
        br v3 block3 block4;

    block3:
        v7.i256 = phi (v6 block2) (v2 block6);
        return v7;

    block4:
        v8.i256 = phi (v6 block2) (0.i256 block6);
        v9.i256 = add v8 1.i256;
        return v9;
}

func public %entry(v0.i1, v1.i256, v2.i1, v3.i1) -> i256 {
    block0:
        br v0 block1 block2;
    block1:
        v4.@Res = enum.make @Res #Ok (v1);
        jump block3;
    block2:
        v5.@Res = enum.make @Res #Err (v1);
        jump block3;
    block3:
        v6.@Res = phi (v4 block1) (v5 block2);
        v7.i256 = call %guarded v6 v2 v1 v3;
        return v7;
}
"#;
    let config = VerifierConfig::for_level(VerificationLevel::Full);
    for (source, pass) in [(loop_source, Pass::Licm), (join_source, Pass::JumpThread)] {
        let mut single = Pipeline::new();
        single.add_step(Step::FuncPasses(vec![pass]));
        for pipeline in [single, Pipeline::size(), Pipeline::speed()] {
            let mut parsed = parse_module(source).unwrap();
            verify_module_or_panic(&parsed.module, &config);
            pipeline.run(&mut parsed.module);
            verify_module_or_panic(&parsed.module, &config);
        }
    }
}

#[test]
fn sccp_folds_constant_uaddo_results() {
    let (module, func_ref) = parse_test_module(
        r#"
target = "evm-ethereum-osaka"

func public %entry() -> i256 {
    block0:
        (v0.i256, v1.i1) = uaddo 1.i256 2.i256;
        br v1 block1 block2;

    block1:
        return 99.i256;

    block2:
        return v0;
}
"#,
    );
    module.func_store.modify(func_ref, |func| {
        let mut cfg = ControlFlowGraph::new();
        SccpSolver::new().run(func, &mut cfg);
    });
    assert_func_not_contains(&module, func_ref, "uaddo");
    assert_fast_verified(&module);
}

#[test]
fn sccp_folds_uaddo_zero_identities() {
    let (module, func_ref) = parse_test_module(
        r#"
target = "evm-ethereum-osaka"

func public %entry(v0.i256) -> i256 {
    block0:
        (v1.i256, v2.i1) = uaddo v0 0.i256;
        br v2 block1 block2;

    block1:
        return 99.i256;

    block2:
        return v1;
}
"#,
    );
    module.func_store.modify(func_ref, |func| {
        let mut cfg = ControlFlowGraph::new();
        SccpSolver::new().run(func, &mut cfg);
    });
    assert_func_not_contains(&module, func_ref, "uaddo");
    assert_fast_verified(&module);
}

#[test]
fn sccp_removes_uaddo_when_other_result_is_dead() {
    let (module, func_ref) = parse_test_module(
        r#"
target = "evm-ethereum-osaka"

func public %entry(v0.i256) -> i256 {
    block0:
        (v1.i256, v2.i1) = uaddo v0 0.i256;
        return v1;
}
"#,
    );
    module.func_store.modify(func_ref, |func| {
        let mut cfg = ControlFlowGraph::new();
        SccpSolver::new().run(func, &mut cfg);
    });
    assert_func_not_contains(&module, func_ref, "uaddo");
    assert_fast_verified(&module);
}

#[test]
fn checked_arith_elim_folds_constant_malloc_offset() {
    let (mut module, func_ref) = parse_test_module(
        r#"
target = "evm-ethereum-osaka"

func public %entry() -> i256 {
    block0:
        v0.*i8 = evm_malloc 64.i256;
        v1.i256 = ptr_to_int v0 i256;
        (v2.i256, v3.i1) = uaddo v1 32.i256;
        br v3 block1 block2;

    block1:
        return 99.i256;

    block2:
        return v2;
}
"#,
    );
    Pipeline::size().run(&mut module);
    assert_func_not_contains(&module, func_ref, "uaddo");
    assert_func_not_contains(&module, func_ref, "return 99.i256");
    assert_fast_verified(&module);
}

#[test]
fn checked_arith_elim_keeps_malloc_offset_past_alloc_size() {
    let (mut module, func_ref) = parse_test_module(
        r#"
target = "evm-ethereum-osaka"

func public %entry() -> i256 {
    block0:
        v0.*i8 = evm_malloc 64.i256;
        v1.i256 = ptr_to_int v0 i256;
        (v2.i256, v3.i1) = uaddo v1 96.i256;
        br v3 block1 block2;

    block1:
        return 99.i256;

    block2:
        return v2;
}
"#,
    );
    Pipeline::size().run(&mut module);
    assert_func_contains(&module, func_ref, "uaddo");
    assert_fast_verified(&module);
}

#[test]
fn checked_arith_elim_keeps_dynamic_malloc_offset() {
    let (mut module, func_ref) = parse_test_module(
        r#"
target = "evm-ethereum-osaka"

func public %entry(v0.i256) -> i256 {
    block0:
        v1.*i8 = evm_malloc v0;
        v2.i256 = ptr_to_int v1 i256;
        (v3.i256, v4.i1) = uaddo v2 32.i256;
        br v4 block1 block2;

    block1:
        return 99.i256;

    block2:
        return v3;
}
"#,
    );
    Pipeline::size().run(&mut module);
    assert_func_contains(&module, func_ref, "uaddo");
    assert_fast_verified(&module);
}

#[test]
fn checked_arith_elim_keeps_non_malloc_pointer_offset() {
    let (mut module, func_ref) = parse_test_module(
        r#"
target = "evm-ethereum-osaka"

func public %entry(v0.*i8) -> i256 {
    block0:
        v1.i256 = ptr_to_int v0 i256;
        (v2.i256, v3.i1) = uaddo v1 32.i256;
        br v3 block1 block2;

    block1:
        return 99.i256;

    block2:
        return v2;
}
"#,
    );
    Pipeline::size().run(&mut module);
    assert_func_contains(&module, func_ref, "uaddo");
    assert_fast_verified(&module);
}

#[test]
fn sccp_folds_checked_overflow_identities() {
    let (module, func_ref) = parse_test_module(
        r#"
target = "evm-ethereum-osaka"

func public %entry(v0.i256) -> i256 {
    block0:
        (v1.i256, v2.i1) = usubo v0 0.i256;
        (v3.i256, v4.i1) = umulo v1 1.i256;
        (v5.i256, v6.i1) = evm_udivo v3 1.i256;
        (v7.i256, v8.i1) = evm_umodo v5 1.i256;
        br v8 block1 block2;

    block1:
        return v7;

    block2:
        return v5;
}
"#,
    );
    module.func_store.modify(func_ref, |func| {
        let mut cfg = ControlFlowGraph::new();
        SccpSolver::new().run(func, &mut cfg);
    });
    for needle in ["usubo", "umulo", "evm_udivo", "evm_umodo"] {
        assert_func_not_contains(&module, func_ref, needle);
    }
    assert_fast_verified(&module);
}

#[test]
fn sccp_folds_width_sensitive_evm_saturating_constants() {
    let (module, func_ref) = parse_test_module(
        r#"
target = "evm-ethereum-osaka"

func public %entry() -> i256 {
    block0:
        v0.i256 = evm_uaddsat 255.i256 1.i256 i8;
        v1.i1 = eq v0 255.i256;
        br v1 block1 block2;

    block1:
        return v0;

    block2:
        return 0.i256;
}
"#,
    );
    module.func_store.modify(func_ref, |func| {
        let mut cfg = ControlFlowGraph::new();
        SccpSolver::new().run(func, &mut cfg);
    });
    assert_func_not_contains(&module, func_ref, "evm_uaddsat");
    assert_fast_verified(&module);
}

#[test]
fn sccp_folds_one_sided_evm_peepholes() {
    let (module, func_ref) = parse_test_module(
        r#"
target = "evm-ethereum-osaka"

func public %entry(v0.i256, v1.i256) -> i256 {
    block0:
        v2.i256 = evm_add_mod v0 v1 0.i256;
        v3.i256 = evm_mul_mod v0 v1 0.i256;
        v4.i256 = evm_exp v0 0.i256;
        v5.i256 = evm_exp 1.i256 v1;
        v6.i256 = evm_byte v0 0.i256;
        v7.i256 = clz 0.i256;
        v8.i256 = add v2 v3;
        v9.i256 = add v8 v4;
        v10.i256 = add v9 v5;
        v11.i256 = add v10 v6;
        v12.i256 = add v11 v7;
        return v12;
}
"#,
    );
    module.func_store.modify(func_ref, |func| {
        let mut cfg = ControlFlowGraph::new();
        SccpSolver::new().run(func, &mut cfg);
    });
    let dumped = module.func_store.view(func_ref, |func| {
        FuncWriter::new(func_ref, func).dump_string()
    });
    assert!(
        dumped.contains("return 258.i256;"),
        "unexpected SCCP output:\n{dumped}"
    );
    for needle in ["evm_add_mod", "evm_mul_mod", "evm_exp", "evm_byte", "clz"] {
        assert!(
            !dumped.contains(needle),
            "expected {needle} to fold away:\n{dumped}"
        );
    }
    assert_fast_verified(&module);
}

#[test]
fn sccp_folds_snego_zero_identity() {
    let (module, func_ref) = parse_test_module(
        r#"
target = "evm-ethereum-osaka"

func public %entry() -> i256 {
    block0:
        (v0.i256, v1.i1) = snego 0.i256;
        br v1 block1 block2;

    block1:
        return 99.i256;

    block2:
        return v0;
}
"#,
    );
    module.func_store.modify(func_ref, |func| {
        let mut cfg = ControlFlowGraph::new();
        SccpSolver::new().run(func, &mut cfg);
    });
    assert_func_not_contains(&module, func_ref, "snego");
    assert_fast_verified(&module);
}

#[test]
fn sccp_folds_const_load_from_const_ref() {
    let (module, func_ref) = parse_test_module(
        r#"
target = "evm-ethereum-osaka"

global private const i256 $value = 77;

func public %entry() -> i256 {
    block0:
        v0.constref<i256> = const.ref $value;
        v1.i256 = const.load v0;
        return v1;
}
"#,
    );
    module.func_store.modify(func_ref, |func| {
        let mut cfg = ControlFlowGraph::new();
        SccpSolver::new().run(func, &mut cfg);
    });
    assert_func_not_contains(&module, func_ref, "const.load");
    let dumped = module.func_store.view(func_ref, |func| {
        FuncWriter::new(func_ref, func).dump_string()
    });
    assert!(
        dumped.contains("return 77.i256;"),
        "const.load(const.ref) should fold to an immediate:\n{dumped}"
    );
    assert_fast_verified(&module);
}

#[test]
fn sccp_folds_const_load_through_const_proj() {
    let (module, func_ref) = parse_test_module(
        r#"
target = "evm-ethereum-osaka"

type @pair = { i256, i256 };

global private const @pair $pair = {10, 20};

func public %entry() -> i256 {
    block0:
        v0.constref<@pair> = const.ref $pair;
        v1.constref<i256> = const.proj v0 1.i8;
        v2.i256 = const.load v1;
        return v2;
}
"#,
    );
    module.func_store.modify(func_ref, |func| {
        let mut cfg = ControlFlowGraph::new();
        SccpSolver::new().run(func, &mut cfg);
    });
    assert_func_not_contains(&module, func_ref, "const.load");
    let dumped = module.func_store.view(func_ref, |func| {
        FuncWriter::new(func_ref, func).dump_string()
    });
    assert!(
        dumped.contains("return 20.i256;"),
        "const.load(const.proj(const.ref ...)) should fold to an immediate:\n{dumped}"
    );
    assert_fast_verified(&module);
}

#[test]
fn sccp_folds_const_load_with_proven_constant_dynamic_index() {
    let (module, func_ref) = parse_test_module(
        r#"
target = "evm-ethereum-osaka"

global private const [i256; 4] $arr = [11, 22, 33, 44];

func public %entry() -> i256 {
    block0:
        v0.i8 = add 0.i8 1.i8;
        v1.constref<[i256; 4]> = const.ref $arr;
        v2.constref<i256> = const.index v1 v0;
        v3.i256 = const.load v2;
        return v3;
}
"#,
    );
    module.func_store.modify(func_ref, |func| {
        let mut cfg = ControlFlowGraph::new();
        SccpSolver::new().run(func, &mut cfg);
    });
    assert_func_not_contains(&module, func_ref, "const.load");
    let dumped = module.func_store.view(func_ref, |func| {
        FuncWriter::new(func_ref, func).dump_string()
    });
    assert!(
        dumped.contains("return 22.i256;"),
        "const.load with an SCCP-proven dynamic index should fold to an immediate:\n{dumped}"
    );
    assert_fast_verified(&module);
}

#[test]
fn sccp_does_not_materialize_negative_const_index_immediate() {
    let (module, func_ref) = parse_test_module(
        r#"
target = "evm-ethereum-osaka"

global private const [i32; 2] $arr = [11, 22];

func public %entry() -> i32 {
    block0:
        v0.i32 = sub 0.i32 1.i32;
        v1.constref<[i32; 2]> = const.ref $arr;
        v2.constref<i32> = const.index v1 v0;
        v3.i32 = const.load v2;
        return v3;
}
"#,
    );
    module.func_store.modify(func_ref, |func| {
        let mut cfg = ControlFlowGraph::new();
        SccpSolver::new().run(func, &mut cfg);
    });
    let dumped = module.func_store.view(func_ref, |func| {
        FuncWriter::new(func_ref, func).dump_string()
    });
    assert!(
        dumped.contains("const.index v1 v0"),
        "SCCP should keep an invalid proven constant index in dynamic form:\n{dumped}"
    );
    assert!(
        !dumped.contains("const.index v1 -1.i32"),
        "SCCP must not materialize a negative const.index immediate:\n{dumped}"
    );
    assert_fast_verified(&module);
}

#[test]
fn sccp_does_not_materialize_oob_obj_index_immediate() {
    let (module, func_ref) = parse_test_module(
        r#"
target = "evm-ethereum-osaka"

func public %entry() -> unit {
    block0:
        v0.i32 = add 2.i32 0.i32;
        v1.objref<[i32; 2]> = obj.alloc [i32; 2];
        v2.objref<i32> = obj.index v1 v0;
        obj.store v2 1.i32;
        return;
}
"#,
    );
    module.func_store.modify(func_ref, |func| {
        let mut cfg = ControlFlowGraph::new();
        SccpSolver::new().run(func, &mut cfg);
    });
    let dumped = module.func_store.view(func_ref, |func| {
        FuncWriter::new(func_ref, func).dump_string()
    });
    assert!(
        dumped.contains("obj.index v1 v0"),
        "SCCP should keep an out-of-bounds proven constant index in dynamic form:\n{dumped}"
    );
    assert!(
        !dumped.contains("obj.index v1 2.i32"),
        "SCCP must not materialize an out-of-bounds obj.index immediate:\n{dumped}"
    );
    assert_fast_verified(&module);
}

#[test]
fn sccp_folds_const_load_through_same_path_phi() {
    let (module, func_ref) = parse_test_module(
        r#"
target = "evm-ethereum-osaka"

type @pair = { i256, i256 };

global private const @pair $pair = {10, 20};

func public %entry(v0.i1) -> i256 {
    block0:
        br v0 block1 block2;

    block1:
        v1.constref<@pair> = const.ref $pair;
        v2.constref<i256> = const.proj v1 1.i8;
        jump block3;

    block2:
        v3.constref<@pair> = const.ref $pair;
        v4.constref<i256> = const.proj v3 1.i8;
        jump block3;

    block3:
        v5.constref<i256> = phi (v2 block1) (v4 block2);
        v6.i256 = const.load v5;
        return v6;
}
"#,
    );
    module.func_store.modify(func_ref, |func| {
        let mut cfg = ControlFlowGraph::new();
        SccpSolver::new().run(func, &mut cfg);
    });
    assert_func_not_contains(&module, func_ref, "const.load");
    let dumped = module.func_store.view(func_ref, |func| {
        FuncWriter::new(func_ref, func).dump_string()
    });
    assert!(
        dumped.contains("return 20.i256;"),
        "const.load through a phi of identical paths should fold to an immediate:\n{dumped}"
    );
    assert_fast_verified(&module);
}

#[test]
fn sccp_keeps_const_load_with_unknown_dynamic_index() {
    let (module, func_ref) = parse_test_module(
        r#"
target = "evm-ethereum-osaka"

global private const [i256; 4] $arr = [11, 22, 33, 44];

func public %entry(v0.i8) -> i256 {
    block0:
        v1.constref<[i256; 4]> = const.ref $arr;
        v2.constref<i256> = const.index v1 v0;
        v3.i256 = const.load v2;
        return v3;
}
"#,
    );
    module.func_store.modify(func_ref, |func| {
        let mut cfg = ControlFlowGraph::new();
        SccpSolver::new().run(func, &mut cfg);
    });
    assert_func_contains(&module, func_ref, "const.load");
    assert_fast_verified(&module);
}

#[test]
fn sccp_keeps_const_load_with_loop_varying_index_phi() {
    let (module, func_ref) = parse_test_module(
        r#"
target = "evm-ethereum-osaka"

global private const [i256; 4] $arr = [11, 22, 33, 44];

func public %entry() -> i256 {
    block0:
        jump block1;

    block1:
        v0.i256 = phi (0.i256 block0) (v5 block3);
        v1.i256 = phi (0.i256 block0) (v4 block3);
        v2.i1 = lt v0 4.i256;
        br v2 block2 block4;

    block2:
        v3.constref<[i256; 4]> = const.ref $arr;
        v6.constref<i256> = const.index v3 v0;
        v7.i256 = const.load v6;
        v4.i256 = add v1 v7;
        jump block3;

    block3:
        v5.i256 = add v0 1.i256;
        jump block1;

    block4:
        return v1;
}
"#,
    );
    module.func_store.modify(func_ref, |func| {
        let mut cfg = ControlFlowGraph::new();
        SccpSolver::new().run(func, &mut cfg);
    });
    let dumped = module.func_store.view(func_ref, |func| {
        FuncWriter::new(func_ref, func).dump_string()
    });
    assert!(
        dumped.contains("const.load"),
        "loop-varying const.load index should not fold to a single immediate:\n{dumped}"
    );
    assert_fast_verified(&module);
}

#[test]
fn sccp_keeps_const_load_with_reused_dynamic_index_value() {
    let (module, func_ref) = parse_test_module(
        r#"
target = "evm-ethereum-osaka"

global private const [[i256; 2]; 2] $arr = [[11, 22], [33, 44]];

func public %entry() -> i256 {
    block0:
        jump block1;

    block1:
        v0.i256 = phi (0.i256 block0) (v5 block3);
        v1.i256 = phi (0.i256 block0) (v4 block3);
        v2.i1 = lt v0 2.i256;
        br v2 block2 block4;

    block2:
        v3.constref<[[i256; 2]; 2]> = const.ref $arr;
        v6.constref<[i256; 2]> = const.index v3 v0;
        v7.constref<i256> = const.index v6 v0;
        v8.i256 = const.load v7;
        v4.i256 = add v1 v8;
        jump block3;

    block3:
        v5.i256 = add v0 1.i256;
        jump block1;

    block4:
        return v1;
}
"#,
    );
    module.func_store.modify(func_ref, |func| {
        let mut cfg = ControlFlowGraph::new();
        SccpSolver::new().run(func, &mut cfg);
    });
    let dumped = module.func_store.view(func_ref, |func| {
        FuncWriter::new(func_ref, func).dump_string()
    });
    assert!(
        dumped.contains("const.load"),
        "reused loop-varying index should not fold to a single immediate:\n{dumped}"
    );
    assert_fast_verified(&module);
}

#[test]
fn sccp_folds_maybe_zero_saturating_zero_identities() {
    let (module, func_ref) = parse_test_module(
        r#"
target = "evm-ethereum-osaka"

func public %entry(v0.i1) -> i8 {
    block0:
        br v0 block1 block2;

    block1:
        jump block3;

    block2:
        jump block3;

    block3:
        v1.i8 = phi (0.i8 block1) (7.i8 block2);
        v2.i8 = usubsat 0.i8 v1;
        v3.i8 = umulsat v1 0.i8;
        v4.i8 = add v2 v3;
        return v4;
}
"#,
    );
    module.func_store.modify(func_ref, |func| {
        let mut cfg = ControlFlowGraph::new();
        SccpSolver::new().run(func, &mut cfg);
    });
    let dumped = module.func_store.view(func_ref, |func| {
        FuncWriter::new(func_ref, func).dump_string()
    });
    assert!(
        !dumped.contains("usubsat") && !dumped.contains("umulsat"),
        "saturating zero identities fold whatever the other operand:\n{dumped}"
    );
    assert_fast_verified(&module);
}

#[test]
fn sccp_folds_maybe_zero_one_sided_evm_folds() {
    let (module, func_ref) = parse_test_module(
        r#"
target = "evm-ethereum-osaka"

func public %entry(v0.i1) -> i256 {
    block0:
        br v0 block1 block2;

    block1:
        jump block3;

    block2:
        jump block3;

    block3:
        v1.i256 = phi (0.i256 block1) (7.i256 block2);
        v2.i256 = evm_add_mod v1 3.i256 0.i256;
        v3.i256 = evm_exp v1 0.i256;
        v4.i256 = evm_exp 1.i256 v1;
        v5.i256 = evm_byte v1 0.i256;
        v6.i256 = add v2 v3;
        v7.i256 = add v4 v5;
        v8.i256 = add v6 v7;
        return v8;
}
"#,
    );
    module.func_store.modify(func_ref, |func| {
        let mut cfg = ControlFlowGraph::new();
        SccpSolver::new().run(func, &mut cfg);
    });
    let dumped = module.func_store.view(func_ref, |func| {
        FuncWriter::new(func_ref, func).dump_string()
    });
    assert_eq!(
        dumped.matches("evm_add_mod").count(),
        0,
        "unexpected SCCP output:\n{dumped}"
    );
    assert_eq!(
        dumped.matches("evm_exp").count(),
        0,
        "unexpected SCCP output:\n{dumped}"
    );
    assert_eq!(
        dumped.matches("evm_byte").count(),
        0,
        "unexpected SCCP output:\n{dumped}"
    );
    assert_fast_verified(&module);
}

#[test]
fn sccp_prunes_complex_loop_without_adce_block_delete_panic() {
    let (module, func_ref) = parse_test_module(
        r#"
target = "evm-ethereum-osaka"

func public %complex_loop() -> i8 {
    block0:
        v0.i8 = add 1.i8 0.i8;
        v1.i8 = add v0 0.i8;
        v2.i8 = sub v0 1.i8;
        jump block1;

    block1:
        v3.i8 = phi (v9 block6) (v0 block0);
        v4.i8 = phi (v10 block6) (v2 block0);
        v5.i1 = lt v4 100.i8;
        br v5 block2 block3;

    block2:
        v6.i1 = lt v3 20.i8;
        br v6 block4 block5;

    block3:
        return v3;

    block4:
        v7.i8 = add 1.i8 v4;
        jump block6;

    block5:
        v8.i8 = add v4 2.i8;
        jump block6;

    block6:
        v9.i8 = phi (v0 block4) (v4 block5);
        v10.i8 = phi (v7 block4) (v8 block5);
        jump block1;
}
"#,
    );
    module.func_store.modify(func_ref, |func| {
        let mut cfg = ControlFlowGraph::new();
        SccpSolver::new().run(func, &mut cfg);
    });
    let dumped = module.func_store.view(func_ref, |func| {
        FuncWriter::new(func_ref, func).dump_string()
    });
    assert!(
        dumped.contains("return 1.i8;"),
        "complex loop should fold to a constant return:\n{dumped}"
    );
    assert_fast_verified(&module);
}

#[test]
fn function_passes_scalarize_enum_bearing_products_without_lowering_enums() {
    let (module, func_ref) = parse_test_module(
        r#"
target = "evm-ethereum-osaka"

type @option_i256 = enum {
    #None,
    #Some(i256),
};

type @wrapper = {@option_i256, i256};

func private %entry(v0.i256) -> i256 {
    block0:
        v1.@option_i256 = enum.make @option_i256 #Some (v0);
        v3.@wrapper = agg.make @wrapper v1 1.i256;
        v4.@option_i256 = extract_value v3 0.i8;
        v5.i1 = enum.is_variant v4 #Some;
        br v5 block1 block2;

    block1:
        v6.i256 = enum.extract v4 #Some 0.i8;
        v7.i256 = extract_value v3 1.i8;
        v8.i256 = add v6 v7;
        return v8;

    block2:
        return 0.i256;
}
"#,
    );
    let mut pipeline = Pipeline::new();
    pipeline.add_step(Step::FuncPasses(vec![
        Pass::CfgCleanup,
        Pass::AggregateCombine,
        Pass::AggregateScalarize,
        Pass::CfgCleanup,
    ]));
    let mut module = module;
    pipeline.run(&mut module);
    let dumped = module.func_store.view(func_ref, |func| {
        FuncWriter::new(func_ref, func).dump_string()
    });
    assert!(
        !dumped.contains("@wrapper") && !dumped.contains("__enum_lowered"),
        "enum-bearing product should scalarize without erasing enum semantics:\n{dumped}"
    );
    assert_fast_verified(&module);
}

#[test]
fn function_passes_use_object_effect_summaries_across_private_calls() {
    let mut parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"

type @pair = { i256, i256 };

func private %peek(v0.objref<@pair>) {
    block0:
        v1.objref<i256> = obj.proj v0 0.i8;
        v2.i256 = obj.load v1;
        return;
}

func private %entry(v0.i256) -> i256 {
    block0:
        v1.objref<@pair> = obj.alloc @pair;
        v2.objref<i256> = obj.proj v1 0.i8;
        obj.store v2 v0;
        call %peek v1;
        v3.i256 = obj.load v2;
        return v3;
}
"#,
    )
    .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let entry = find_func_by_name(&parsed.module, "entry");

    let mut pipeline = Pipeline::new();
    pipeline.add_step(Step::FuncPasses(vec![
        Pass::AggregateCombine,
        Pass::ObjectLoadStore,
        Pass::CfgCleanup,
    ]));
    pipeline.run(&mut parsed.module);

    let dumped = parsed
        .module
        .func_store
        .view(entry, |func| FuncWriter::new(entry, func).dump_string());
    assert!(
        dumped.contains("call %peek v1;"),
        "read-only helper call should remain visible:\n{dumped}"
    );
    assert!(
        !dumped.contains("obj.load"),
        "summary-aware object load/store should forward across the call:\n{dumped}"
    );
    assert!(
        dumped.contains("return v0;"),
        "entry should return the stored value after the read-only call:\n{dumped}"
    );
    assert_fast_verified(&parsed.module);
}

#[test]
fn pipeline_inlines_multi_use_object_helper_family_before_object_cleanup() {
    let mut parsed = parse_module(
        r#"
target = "evm-ethereum-osaka"

type @triple = { i256, i256, i256 };

func private %write(v0.objref<@triple>, v1.i256, v2.i256, v3.i256) {
    block0:
        v4.objref<i256> = obj.proj v0 0.i8;
        v5.objref<i256> = obj.proj v0 1.i8;
        v6.objref<i256> = obj.proj v0 2.i8;
        obj.store v4 v1;
        obj.store v5 v2;
        obj.store v6 v3;
        return;
}

func public %entry(v0.i256, v1.i256, v2.i256, v3.i256, v4.i256, v5.i256) -> i256 {
    block0:
        v6.objref<@triple> = obj.alloc @triple;
        call %write v6 v0 v1 v2;
        call %write v6 v3 v4 v5;
        v7.objref<i256> = obj.proj v6 0.i8;
        v8.i256 = obj.load v7;
        return v8;
}
"#,
    )
    .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let entry = find_func_by_name(&parsed.module, "entry");

    Pipeline::size().run(&mut parsed.module);

    let dumped = parsed
        .module
        .func_store
        .view(entry, |func| FuncWriter::new(entry, func).dump_string());
    assert!(
        !dumped.contains("call %write"),
        "object-aware inline budget should inline the multi-use helper:\n{dumped}"
    );
    assert!(
        dumped.contains("return v3;"),
        "later object cleanup should forward the final stored value:\n{dumped}"
    );
    assert_fast_verified(&parsed.module);
}

#[test]
fn sccp_deletes_unreachable_region_with_cross_block_uses() {
    let (module, func_ref) = parse_test_module(
        r#"
target = "evm-ethereum-osaka"

func public %entry() -> i256 {
    block0:
        v0.i1 = eq 0.i256 1.i256;
        br v0 block1 block2;

    block1:
        v1.i256 = add 40.i256 2.i256;
        jump block3;

    block2:
        return 7.i256;

    block3:
        return v1;
}
"#,
    );
    module.func_store.modify(func_ref, |func| {
        let mut cfg = ControlFlowGraph::new();
        SccpSolver::new().run(func, &mut cfg);
    });
    let dumped = module.func_store.view(func_ref, |func| {
        FuncWriter::new(func_ref, func).dump_string()
    });
    assert!(
        dumped.contains("return 7.i256;"),
        "unreachable region should be pruned without leaving live users:\n{dumped}"
    );
    assert_fast_verified(&module);
}

#[test]
fn gvn_deletes_unreachable_region_with_cross_block_uses() {
    let (module, func_ref) = parse_test_module(
        r#"
target = "evm-ethereum-osaka"

func public %entry() -> i256 {
    block0:
        v0.i1 = eq 0.i256 1.i256;
        br v0 block1 block2;

    block1:
        v1.i256 = add 40.i256 2.i256;
        jump block3;

    block2:
        return 7.i256;

    block3:
        return v1;
}
"#,
    );
    module.func_store.modify(func_ref, |func| {
        let mut cfg = ControlFlowGraph::new();
        let mut domtree = DomTree::new();
        GvnSolver::new().run(func, &mut cfg, &mut domtree);
    });
    let dumped = module.func_store.view(func_ref, |func| {
        FuncWriter::new(func_ref, func).dump_string()
    });
    assert!(
        dumped.contains("return 7.i256;"),
        "unreachable region should be pruned without leaving live users:\n{dumped}"
    );
    assert_fast_verified(&module);
}

#[test]
fn gvn_deletes_unreachable_region_with_ptr_to_int_cross_block_use() {
    let (module, func_ref) = parse_test_module(
        r#"
target = "evm-ethereum-osaka"

global private i32 $G0 = 0;

func public %entry() -> i256 {
    block0:
        v0.i1 = eq 0.i256 1.i256;
        br v0 block1 block2;

    block1:
        v1.i256 = ptr_to_int $G0 i256;
        jump block3;

    block2:
        return 7.i256;

    block3:
        v2.i256 = add v1 1.i256;
        return v2;
}
"#,
    );
    module.func_store.modify(func_ref, |func| {
        let mut cfg = ControlFlowGraph::new();
        let mut domtree = DomTree::new();
        GvnSolver::new().run(func, &mut cfg, &mut domtree);
    });
    let dumped = module.func_store.view(func_ref, |func| {
        FuncWriter::new(func_ref, func).dump_string()
    });
    assert!(
        dumped.contains("return 7.i256;"),
        "dead ptr_to_int region should be pruned without leaving live users:\n{dumped}"
    );
    assert_fast_verified(&module);
}

#[test]
fn gvn_eliminates_redundant_checked_overflow_ops() {
    let (module, func_ref) = parse_test_module(
        r#"
target = "evm-ethereum-osaka"

func public %entry(v0.i256, v1.i256) -> i256 {
    block0:
        (v2.i256, v3.i1) = umulo v0 v1;
        (v4.i256, v5.i1) = umulo v0 v1;
        v6.i1 = or v3 v5;
        (v7.i256, v8.i1) = evm_udivo v2 v1;
        (v9.i256, v10.i1) = evm_udivo v4 v1;
        v11.i1 = or v6 v8;
        v12.i1 = or v11 v10;
        br v12 block1 block2;

    block1:
        return v9;

    block2:
        return v7;
}
"#,
    );
    module.func_store.modify(func_ref, |func| {
        let mut cfg = ControlFlowGraph::new();
        let mut domtree = DomTree::new();
        GvnSolver::new().run(func, &mut cfg, &mut domtree);
    });
    let dumped = module.func_store.view(func_ref, |func| {
        FuncWriter::new(func_ref, func).dump_string()
    });
    assert_eq!(
        dumped.matches("umulo").count(),
        1,
        "unexpected GVN output:\n{dumped}"
    );
    assert_eq!(
        dumped.matches("evm_udivo").count(),
        1,
        "unexpected GVN output:\n{dumped}"
    );
    assert_fast_verified(&module);
}

#[test]
fn gvn_folds_width_sensitive_evm_saturating_constants() {
    let (module, func_ref) = parse_test_module(
        r#"
target = "evm-ethereum-osaka"

func public %entry() -> i256 {
    block0:
        v0.i256 = evm_umulsat 200.i256 2.i256 i8;
        v1.i256 = evm_ssubsat -128.i256 1.i256 i8;
        v2.i256 = add v0 v1;
        return v2;
}
"#,
    );
    module.func_store.modify(func_ref, |func| {
        let mut cfg = ControlFlowGraph::new();
        let mut domtree = DomTree::new();
        GvnSolver::new().run(func, &mut cfg, &mut domtree);
    });
    let dumped = module.func_store.view(func_ref, |func| {
        FuncWriter::new(func_ref, func).dump_string()
    });
    assert!(
        dumped.contains("return 127.i256;"),
        "unexpected GVN output:\n{dumped}"
    );
    assert_eq!(
        dumped.matches("evm_umulsat").count(),
        0,
        "unexpected GVN output:\n{dumped}"
    );
    assert_eq!(
        dumped.matches("evm_ssubsat").count(),
        0,
        "unexpected GVN output:\n{dumped}"
    );
    assert_fast_verified(&module);
}

#[test]
fn gvn_cses_commutative_evm_saturating_ops() {
    let (module, func_ref) = parse_test_module(
        r#"
target = "evm-ethereum-osaka"

func public %entry(v0.i256, v1.i256) -> i256 {
    block0:
        v2.i256 = evm_uaddsat v0 v1 i8;
        v3.i256 = evm_uaddsat v1 v0 i8;
        v4.i256 = evm_umulsat v0 v1 i8;
        v5.i256 = evm_umulsat v1 v0 i8;
        v6.i256 = add v2 v3;
        v7.i256 = add v4 v5;
        v8.i256 = add v6 v7;
        return v8;
}
"#,
    );
    module.func_store.modify(func_ref, |func| {
        let mut cfg = ControlFlowGraph::new();
        let mut domtree = DomTree::new();
        GvnSolver::new().run(func, &mut cfg, &mut domtree);
    });
    let dumped = module.func_store.view(func_ref, |func| {
        FuncWriter::new(func_ref, func).dump_string()
    });
    assert_eq!(
        dumped.matches("evm_uaddsat").count(),
        1,
        "unexpected GVN output:\n{dumped}"
    );
    assert_eq!(
        dumped.matches("evm_umulsat").count(),
        1,
        "unexpected GVN output:\n{dumped}"
    );
    assert_fast_verified(&module);
}

#[test]
fn gvn_folds_maybe_zero_saturating_zero_identities() {
    let (module, func_ref) = parse_test_module(
        r#"
target = "evm-ethereum-osaka"

func public %entry(v0.i1) -> i8 {
    block0:
        br v0 block1 block2;

    block1:
        jump block3;

    block2:
        jump block3;

    block3:
        v1.i8 = phi (0.i8 block1) (7.i8 block2);
        v2.i8 = usubsat 0.i8 v1;
        v3.i8 = umulsat v1 0.i8;
        v4.i8 = add v2 v3;
        return v4;
}
"#,
    );
    module.func_store.modify(func_ref, |func| {
        let mut cfg = ControlFlowGraph::new();
        let mut domtree = DomTree::new();
        GvnSolver::new().run(func, &mut cfg, &mut domtree);
    });
    let dumped = module.func_store.view(func_ref, |func| {
        FuncWriter::new(func_ref, func).dump_string()
    });
    assert!(
        !dumped.contains("usubsat") && !dumped.contains("umulsat"),
        "saturating zero identities fold whatever the other operand:\n{dumped}"
    );
    assert_fast_verified(&module);
}

#[test]
fn gvn_folds_maybe_zero_one_sided_evm_folds() {
    let (module, func_ref) = parse_test_module(
        r#"
target = "evm-ethereum-osaka"

func public %entry(v0.i1) -> i256 {
    block0:
        br v0 block1 block2;

    block1:
        jump block3;

    block2:
        jump block3;

    block3:
        v1.i256 = phi (0.i256 block1) (7.i256 block2);
        v2.i256 = evm_add_mod v1 3.i256 0.i256;
        v3.i256 = evm_exp v1 0.i256;
        v4.i256 = evm_exp 1.i256 v1;
        v5.i256 = evm_byte v1 0.i256;
        v6.i256 = add v2 v3;
        v7.i256 = add v4 v5;
        v8.i256 = add v6 v7;
        return v8;
}
"#,
    );
    module.func_store.modify(func_ref, |func| {
        let mut cfg = ControlFlowGraph::new();
        let mut domtree = DomTree::new();
        GvnSolver::new().run(func, &mut cfg, &mut domtree);
    });
    let dumped = module.func_store.view(func_ref, |func| {
        FuncWriter::new(func_ref, func).dump_string()
    });
    assert_eq!(
        dumped.matches("evm_add_mod").count(),
        0,
        "unexpected GVN output:\n{dumped}"
    );
    assert_eq!(
        dumped.matches("evm_exp").count(),
        0,
        "unexpected GVN output:\n{dumped}"
    );
    assert_eq!(
        dumped.matches("evm_byte").count(),
        0,
        "unexpected GVN output:\n{dumped}"
    );
    assert_fast_verified(&module);
}

#[test]
fn gvn_folds_one_sided_evm_peepholes() {
    let (module, func_ref) = parse_test_module(
        r#"
target = "evm-ethereum-osaka"

func public %entry(v0.i256, v1.i256) -> i256 {
    block0:
        v2.i256 = evm_add_mod v0 v1 0.i256;
        v3.i256 = evm_mul_mod v0 v1 0.i256;
        v4.i256 = evm_exp v0 0.i256;
        v5.i256 = evm_exp 1.i256 v1;
        v6.i256 = evm_byte v0 0.i256;
        v7.i256 = clz 0.i256;
        v8.i256 = add v2 v3;
        v9.i256 = add v8 v4;
        v10.i256 = add v9 v5;
        v11.i256 = add v10 v6;
        v12.i256 = add v11 v7;
        return v12;
}
"#,
    );
    module.func_store.modify(func_ref, |func| {
        let mut cfg = ControlFlowGraph::new();
        let mut domtree = DomTree::new();
        GvnSolver::new().run(func, &mut cfg, &mut domtree);
    });
    let dumped = module.func_store.view(func_ref, |func| {
        FuncWriter::new(func_ref, func).dump_string()
    });
    assert!(
        dumped.contains("return 258.i256;"),
        "unexpected GVN output:\n{dumped}"
    );
    for needle in ["evm_add_mod", "evm_mul_mod", "evm_exp", "evm_byte", "clz"] {
        assert!(
            !dumped.contains(needle),
            "expected {needle} to fold away:\n{dumped}"
        );
    }
    assert_fast_verified(&module);
}

#[test]
fn gvn_cses_eq_zero_with_is_zero() {
    let (module, func_ref) = parse_test_module(
        r#"
target = "evm-ethereum-osaka"

func public %entry(v0.i256) -> i256 {
    block0:
        v1.i1 = eq v0 0.i256;
        v2.i1 = is_zero v0;
        v3.i256 = zext v1 i256;
        v4.i256 = zext v2 i256;
        v5.i256 = add v3 v4;
        return v5;
}
"#,
    );
    module.func_store.modify(func_ref, |func| {
        let mut cfg = ControlFlowGraph::new();
        let mut domtree = DomTree::new();
        GvnSolver::new().run(func, &mut cfg, &mut domtree);
    });
    let dumped = module.func_store.view(func_ref, |func| {
        FuncWriter::new(func_ref, func).dump_string()
    });
    assert_eq!(
        dumped.matches(" = eq ").count() + dumped.matches(" = is_zero ").count(),
        1,
        "expected eq-zero and is_zero to CSE:\n{dumped}"
    );
    assert_fast_verified(&module);
}

#[test]
fn scalar_canonicalize_rewrites_eq_zero_to_is_zero() {
    let (module, func_ref) = parse_test_module(
        r#"
target = "evm-ethereum-osaka"

func public %entry(v0.i256) -> i256 {
    block0:
        v1.i1 = eq v0 0.i256;
        v2.i256 = zext v1 i256;
        return v2;
}
"#,
    );
    module.func_store.modify(func_ref, |func| {
        assert!(ScalarCanonicalize::new().run(func));
    });
    let dumped = module.func_store.view(func_ref, |func| {
        FuncWriter::new(func_ref, func).dump_string()
    });
    assert!(
        dumped.contains(" = is_zero "),
        "expected eq-zero to rewrite to is_zero:\n{dumped}"
    );
    assert!(
        !dumped.contains(" = eq "),
        "expected eq-zero rewrite to remove eq:\n{dumped}"
    );
    assert_fast_verified(&module);
}

#[test]
fn gvn_cses_mul_by_two_with_shl_one() {
    let (module, func_ref) = parse_test_module(
        r#"
target = "evm-ethereum-osaka"

func public %entry(v0.i256) -> i256 {
    block0:
        v1.i256 = mul v0 2.i256;
        v2.i256 = shl 1.i256 v0;
        v3.i256 = add v1 v2;
        return v3;
}
"#,
    );
    module.func_store.modify(func_ref, |func| {
        let mut cfg = ControlFlowGraph::new();
        let mut domtree = DomTree::new();
        GvnSolver::new().run(func, &mut cfg, &mut domtree);
    });
    let dumped = module.func_store.view(func_ref, |func| {
        FuncWriter::new(func_ref, func).dump_string()
    });
    assert_eq!(
        dumped.matches(" = mul ").count() + dumped.matches(" = shl ").count(),
        1,
        "expected mul-by-two and shl-one to CSE:\n{dumped}"
    );
    assert_fast_verified(&module);
}

#[test]
fn scalar_canonicalize_rewrites_mul_by_pow2_to_shl() {
    let (module, func_ref) = parse_test_module(
        r#"
target = "evm-ethereum-osaka"

func public %entry(v0.i256) -> i256 {
    block0:
        v1.i256 = mul v0 8.i256;
        return v1;
}
"#,
    );
    module.func_store.modify(func_ref, |func| {
        assert!(ScalarCanonicalize::new().run(func));
    });
    let dumped = module.func_store.view(func_ref, |func| {
        FuncWriter::new(func_ref, func).dump_string()
    });
    assert!(
        dumped.contains(" = shl 3.i256 "),
        "expected mul-by-pow2 to rewrite to shl:\n{dumped}"
    );
    assert!(
        !dumped.contains(" = mul "),
        "expected mul-by-pow2 rewrite to remove mul:\n{dumped}"
    );
    assert_fast_verified(&module);
}

#[test]
fn gvn_cses_add_neg_with_sub() {
    let (module, func_ref) = parse_test_module(
        r#"
target = "evm-ethereum-osaka"

func public %entry(v0.i256, v1.i256) -> i256 {
    block0:
        v2.i256 = neg v1;
        v3.i256 = add v0 v2;
        v4.i256 = sub v0 v1;
        v5.i256 = add v3 v4;
        return v5;
}
"#,
    );
    module.func_store.modify(func_ref, |func| {
        let mut cfg = ControlFlowGraph::new();
        let mut domtree = DomTree::new();
        GvnSolver::new().run(func, &mut cfg, &mut domtree);
    });
    let dumped = module.func_store.view(func_ref, |func| {
        FuncWriter::new(func_ref, func).dump_string()
    });
    assert_eq!(
        dumped.matches(" = add ").count() + dumped.matches(" = sub ").count(),
        2,
        "expected add-neg and sub to CSE, leaving only one producer plus the final add:\n{dumped}"
    );
    assert_fast_verified(&module);
}

#[test]
fn scalar_canonicalize_rewrites_add_neg_to_sub() {
    let (module, func_ref) = parse_test_module(
        r#"
target = "evm-ethereum-osaka"

func public %entry(v0.i256, v1.i256) -> i256 {
    block0:
        v2.i256 = neg v1;
        v3.i256 = add v0 v2;
        return v3;
}
"#,
    );
    module.func_store.modify(func_ref, |func| {
        assert!(ScalarCanonicalize::new().run(func));
    });
    let dumped = module.func_store.view(func_ref, |func| {
        FuncWriter::new(func_ref, func).dump_string()
    });
    assert!(
        dumped.contains(" = sub v0 v1;"),
        "expected add-neg to rewrite to sub:\n{dumped}"
    );
    assert!(
        !dumped.contains(" = add v0 v2;"),
        "expected add-neg rewrite to remove add-neg form:\n{dumped}"
    );
    assert_fast_verified(&module);
}

#[test]
fn standalone_function_passes_support_live_multi_result_input() {
    let (sccp_module, sccp_func) = parse_test_module(STANDALONE_MULTI_RESULT_SRC);
    sccp_module.func_store.modify(sccp_func, |func| {
        let mut cfg = ControlFlowGraph::new();
        SccpSolver::new().run(func, &mut cfg);
    });
    assert_func_contains(&sccp_module, sccp_func, "uaddo");
    assert_fast_verified(&sccp_module);

    let (gvn_module, gvn_func) = parse_test_module(STANDALONE_MULTI_RESULT_SRC);
    gvn_module.func_store.modify(gvn_func, |func| {
        let mut cfg = ControlFlowGraph::new();
        let mut domtree = DomTree::new();
        GvnSolver::new().run(func, &mut cfg, &mut domtree);
    });
    assert_func_contains(&gvn_module, gvn_func, "uaddo");
    assert_fast_verified(&gvn_module);

    let (licm_module, licm_func) = parse_test_module(STANDALONE_MULTI_RESULT_LOOP_SRC);
    licm_module.func_store.modify(licm_func, |func| {
        let mut cfg = ControlFlowGraph::new();
        let mut lpt = LoopTree::new();
        LicmSolver::new().run(func, &mut cfg, &mut lpt);
    });
    assert_func_contains(&licm_module, licm_func, "uaddo");
    assert_fast_verified(&licm_module);
}

#[test]
fn gvn_tolerates_live_multi_result_calls() {
    let (module, _) = parse_test_module(
        r#"
target = "evm-ethereum-osaka"

declare external %pair() -> (i256, i1);

func public %entry() -> i256 {
    block0:
        (v0.i256, v1.i1) = call %pair;
        br v1 block1 block2;

    block1:
        return 0.i256;

    block2:
        return v0;
}
"#,
    );
    let func_ref = find_func_by_name(&module, "entry");
    module.func_store.modify(func_ref, |func| {
        let mut cfg = ControlFlowGraph::new();
        let mut domtree = DomTree::new();
        GvnSolver::new().run(func, &mut cfg, &mut domtree);
    });
    assert_func_contains(&module, func_ref, "call %pair");
    assert_fast_verified(&module);
}

#[test]
fn balanced_pipeline_preserves_live_multi_result_ir_until_lowering() {
    let (mut module, func_ref) = parse_test_module(STANDALONE_MULTI_RESULT_SRC);
    Pipeline::size().run(&mut module);
    assert_func_contains(&module, func_ref, "uaddo");
    assert_fast_verified(&module);
}

const STANDALONE_MULTI_RESULT_SRC: &str = r#"
target = "evm-ethereum-osaka"

func public %entry(v0.i256, v1.i256) -> i256 {
    block0:
        (v2.i256, v3.i1) = uaddo v0 v1;
        br v3 block1 block2;

    block1:
        return v2;

    block2:
        return v0;
}
"#;

const STANDALONE_MULTI_RESULT_LOOP_SRC: &str = r#"
target = "evm-ethereum-osaka"

func public %entry(v0.i256, v1.i256, v2.i1) -> i256 {
    block0:
        jump block1;

    block1:
        (v3.i256, v4.i1) = uaddo v0 v1;
        br v2 block2 block3;

    block2:
        jump block1;

    block3:
        return v3;
}
"#;

fn parse_test_module(src: &str) -> (Module, FuncRef) {
    let parsed = parse_module(src).unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let func_ref = parsed
        .module
        .funcs()
        .into_iter()
        .next()
        .expect("test module must contain a function");
    (parsed.module, func_ref)
}

fn find_func_by_name(module: &Module, name: &str) -> FuncRef {
    module
        .funcs()
        .into_iter()
        .find(|&func_ref| module.ctx.func_sig(func_ref, |sig| sig.name() == name))
        .unwrap_or_else(|| panic!("function `{name}` should exist"))
}

fn assert_func_not_contains(module: &Module, func_ref: FuncRef, needle: &str) {
    let dumped = module.func_store.view(func_ref, |func| {
        FuncWriter::new(func_ref, func).dump_string()
    });
    assert!(
        !dumped.contains(needle),
        "function still contains `{needle}`:\n{dumped}"
    );
}

fn assert_func_contains(module: &Module, func_ref: FuncRef, needle: &str) {
    let dumped = module.func_store.view(func_ref, |func| {
        FuncWriter::new(func_ref, func).dump_string()
    });
    assert!(
        dumped.contains(needle),
        "function did not contain `{needle}`:\n{dumped}"
    );
}

fn assert_fast_verified(module: &Module) {
    let report = verify_module(module, &VerifierConfig::for_level(VerificationLevel::Fast));
    assert!(report.is_ok(), "module failed verification: {report:?}");
}

#[test]
fn undefined_reference_merges_verify_after_passes() {
    // A merge of a null reference with a defined one, dispatched on a correlated
    // site tag, must still verify after the passes that thread or merge the
    // dispatch. The object comes in as an argument so it stays an object.
    // Constant tags let threading send each arm to its own case; a dynamic tag
    // on the undefined arm keeps the merge for the read.
    let shape = |undefined_arm: &str,
                 defined_arm: &str,
                 ty: &str,
                 defined: &str,
                 read: &str,
                 undefined_tag: &str| {
        format!(
            r#"
target = "evm-ethereum-osaka"
type @E = enum {{ #None, #Some(i256) }};
func inline(never) private %shape(v100.i1, v0.objref<@E>, v101.i8) -> i256 {{
block0:
 br v100 block1 block2;
block1:
{undefined_arm}
 jump block3;
block2:
{defined_arm}
 jump block3;
block3:
 v2.{ty} = phi (zero.{ty} block1) ({defined} block2);
 v3.i8 = phi ({undefined_tag} block1) (1.i8 block2);
 br_table v3 block5 (1.i8 block4);
block4:
{read}
block5:
 return 0.i256;
}}
func public %entry(v100.i1, v101.i8) -> i256 {{
block0:
 v0.objref<@E> = obj.alloc @E;
 enum.set_tag v0 #None;
 v1.i256 = call %shape v100 v0 v101;
 return v1;
}}
"#
        )
    };
    let cases = [
        // A guarded read through the merge.
        (
            "",
            " enum.write_variant v0 #Some (17.i256);",
            "objref<@E>",
            "v0",
            " v4.objref<i256> = enum.proj v2 #Some 0.i8;\n v5.i256 = obj.load v4;\n return v5;",
        ),
        // A strong write through the merge, read back through the object.
        (
            "",
            "",
            "objref<@E>",
            "v0",
            " enum.write_variant v2 #Some (17.i256);\n v4.objref<i256> = enum.proj v0 #Some 0.i8;\n v5.i256 = obj.load v4;\n return v5;",
        ),
        // A guarded payload view through the merge.
        (
            " enum.set_tag v0 #None;",
            " enum.write_variant v0 #Some (17.i256);\n v1.objref<i256> = enum.proj v0 #Some 0.i8;",
            "objref<i256>",
            "v1",
            " v4.i256 = obj.load v2;\n return v4;",
        ),
    ];
    let config = VerifierConfig::for_level(VerificationLevel::Full);
    for (undefined_arm, defined_arm, ty, defined, read) in cases {
        for (undefined_tag, merged) in [("0.i8", false), ("v101", true)] {
            let source = shape(undefined_arm, defined_arm, ty, defined, read, undefined_tag);
            let mut single = Pipeline::new();
            single.add_step(Step::FuncPasses(vec![Pass::JumpThread]));
            for pipeline in [single, Pipeline::size(), Pipeline::speed()] {
                let mut parsed = parse_module(&source).unwrap();
                verify_module_or_panic(&parsed.module, &config);
                pipeline.run(&mut parsed.module);
                verify_module_or_panic(&parsed.module, &config);
                // With a dynamic tag the merge and its read survive, so the
                // check is not vacuous.
                let text = ModuleWriter::new(&parsed.module).dump_string();
                assert!(
                    !merged || text.contains("phi (zero.objref") && text.contains("obj.load"),
                    "{text}"
                );
            }
        }
    }
}

#[test]
fn gvn_merges_object_reads_after_a_call_that_writes_the_object() {
    // After `%bump` may have written field 0, its contents are not proven
    // defined, but two reads with nothing between them read the same bits.
    let source = r#"
target = "x86_64-unknown-native"

type @vm = {i64, i64};

func inline(never) private %bump(v0.objref<@vm>) {
    block0:
        v1.objref<i64> = obj.proj v0 0.i256;
        v2.i64 = obj.load v1;
        v3.i64 = add v2 1.i64;
        obj.store v1 v3;
        return;
}

func inline(never) private %reads_after_call(v0.objref<@vm>) -> i64 {
    block0:
        v1.objref<i64> = obj.proj v0 0.i256;
        call %bump v0;
        v3.i64 = obj.load v1;
        v4.i64 = obj.load v1;
        v5.i64 = mul v3 v4;
        return v5;
}

func public %entry(v0.i64) -> i64 {
    block0:
        v1.objref<@vm> = obj.alloc @vm;
        v2.objref<i64> = obj.proj v1 0.i256;
        obj.store v2 v0;
        v3.objref<i64> = obj.proj v1 1.i256;
        obj.store v3 v0;
        v4.i64 = call %reads_after_call v1;
        return v4;
}
"#;
    let mut parsed = parse_module(source).unwrap();
    Pipeline::native(OptLevel::O2).run(&mut parsed.module);
    verify_module_or_panic(
        &parsed.module,
        &VerifierConfig::for_level(VerificationLevel::Full),
    );
    let ir = ModuleWriter::new(&parsed.module).dump_string();
    let body = ir
        .split("func inline(never) private %reads_after_call")
        .nth(1)
        .and_then(|rest| rest.split("\n}").next())
        .unwrap_or_else(|| panic!("{ir}"));
    assert_eq!(body.matches("obj.load").count(), 1, "{ir}");
}

/// A call result may be an unspecified reference too, even from a callee
/// that returns a fresh object, so a read through one that nothing accesses
/// before the loop stays in it.
#[test]
fn licm_keeps_reads_through_a_call_result_the_loop_alone_accesses() {
    let source = r#"
target = "x86_64-unknown-native"

type @code = { i64, i64 };

func private %make(v0.i64) -> objref<@code> {
    block0:
        v1.objref<@code> = obj.alloc @code;
        v2.objref<i64> = obj.proj v1 0.i64;
        obj.store v2 v0;
        v3.objref<i64> = obj.proj v1 1.i64;
        obj.store v3 v0;
        return v1;
}

func public %run(v0.i64, v1.i64) -> i64 {
    block0:
        v2.objref<@code> = call %make v0;
        v3.objref<i64> = obj.proj v2 1.i64;
        jump block1;
    block1:
        v4.i64 = phi (0.i64 block0) (v7 block2);
        v5.i64 = obj.load v3;
        v6.i1 = lt v4 v5;
        br v6 block2 block3;
    block2:
        v7.i64 = add v4 v1;
        jump block1;
    block3:
        return v4;
}
"#;
    let mut parsed = parse_module(source).unwrap();
    verify_module_or_panic(
        &parsed.module,
        &VerifierConfig::for_level(VerificationLevel::Full),
    );
    let mut pipeline = Pipeline::new();
    pipeline.add_step(Step::FuncPasses(vec![Pass::Licm]));
    pipeline.run(&mut parsed.module);
    let text = ModuleWriter::new(&parsed.module).dump_string();
    let run = text.split("func public %run").nth(1).unwrap();
    let header = run.split("block1:").nth(1).unwrap();
    assert!(header.contains("obj.load v3"), "{text}");
}

/// A parameter may be unspecified, and a preheader read runs where the loop
/// may never read, so a read through a parameter that nothing accesses
/// before the loop stays in it.
#[test]
fn licm_keeps_reads_through_a_parameter_the_loop_alone_accesses() {
    let source = r#"
target = "x86_64-unknown-native"

type @code = { i64, i64 };

func private %run(noalias v0.objref<@code>, v1.i64) -> i64 {
    block0:
        v2.objref<i64> = obj.proj v0 1.i64;
        jump block1;
    block1:
        v3.i64 = phi (0.i64 block0) (v6 block2);
        v4.i64 = obj.load v2;
        v5.i1 = lt v3 v4;
        br v5 block2 block3;
    block2:
        v6.i64 = add v3 v1;
        jump block1;
    block3:
        return v3;
}
"#;
    let mut parsed = parse_module(source).unwrap();
    verify_module_or_panic(
        &parsed.module,
        &VerifierConfig::for_level(VerificationLevel::Full),
    );
    let mut pipeline = Pipeline::new();
    pipeline.add_step(Step::FuncPasses(vec![Pass::Licm]));
    pipeline.run(&mut parsed.module);
    let text = ModuleWriter::new(&parsed.module).dump_string();
    let header = text.split("block1:").nth(1).unwrap();
    assert!(header.contains("obj.load v2"), "{text}");
}

#[test]
fn licm_hoists_reads_of_an_argument_another_noalias_argument_cannot_write() {
    // The loop writes `pc` through `v0` and reads `len` through `v1`. Only a
    // `noalias` `v0` rules out that the write changes `len`. The read of `len`
    // before the loop shows `v1` specified in the preheader.
    for noalias in [false, true] {
        let marker = if noalias { "noalias " } else { "" };
        let source = format!(
            r#"
target = "x86_64-unknown-native"

type @vm = {{ i64, i64 }};
type @code = {{ i64, i64 }};

func private %run({marker}v0.objref<@vm>, v1.objref<@code>) -> i64 {{
    block0:
        v2.objref<i64> = obj.proj v0 0.i64;
        v3.objref<i64> = obj.proj v1 1.i64;
        v8.i64 = obj.load v3;
        jump block1;
    block1:
        v4.i64 = obj.load v2;
        v5.i64 = obj.load v3;
        v6.i1 = lt v4 v5;
        br v6 block2 block3;
    block2:
        v7.i64 = add v4 1.i64;
        obj.store v2 v7;
        jump block1;
    block3:
        return v4;
}}
"#
        );
        let mut parsed = parse_module(&source).unwrap();
        verify_module_or_panic(
            &parsed.module,
            &VerifierConfig::for_level(VerificationLevel::Full),
        );
        let mut pipeline = Pipeline::new();
        pipeline.add_step(Step::FuncPasses(vec![Pass::Licm]));
        pipeline.run(&mut parsed.module);
        let text = ModuleWriter::new(&parsed.module).dump_string();
        let header = text.split("block1:").nth(1).unwrap();
        assert_eq!(header.contains("obj.load v3"), !noalias, "{text}");
        assert!(
            text.contains(&format!("%run({marker}v0.objref<@vm>")),
            "{text}"
        );
    }
}

#[test]
fn object_load_store_forwards_noalias_arguments_across_opaque_calls() {
    // An opaque call reaches a caller's object unless it is `noalias` and
    // not passed on.
    for noalias in [false, true] {
        let marker = if noalias { "noalias " } else { "" };
        let source = format!(
            r#"
target = "x86_64-unknown-native"

declare external %opaque();

func private %f({marker}v0.objref<i64>) -> i64 {{
    block0:
        obj.store v0 7.i64;
        call %opaque;
        v1.i64 = obj.load v0;
        return v1;
}}
"#
        );
        let mut parsed = parse_module(&source).unwrap();
        let mut pipeline = Pipeline::new();
        pipeline.add_step(Step::FuncPasses(vec![Pass::ObjectLoadStore]));
        pipeline.run(&mut parsed.module);
        let text = ModuleWriter::new(&parsed.module).dump_string();
        assert_eq!(text.contains("return 7.i64"), noalias, "{text}");
    }
}

#[test]
fn object_load_store_keeps_final_stores_to_noalias_arguments() {
    // Nothing else reaches a `noalias` argument during the call, but its
    // caller reads the object afterwards.
    let source = r#"
target = "x86_64-unknown-native"

func private %f(noalias v0.objref<i64>) {
    block0:
        obj.store v0 7.i64;
        obj.store v0 8.i64;
        return;
}
"#;
    let mut parsed = parse_module(source).unwrap();
    let mut pipeline = Pipeline::new();
    pipeline.add_step(Step::FuncPasses(vec![Pass::ObjectLoadStore]));
    pipeline.run(&mut parsed.module);
    let text = ModuleWriter::new(&parsed.module).dump_string();
    assert!(text.contains("obj.store v0 8.i64"), "{text}");
    assert!(!text.contains("obj.store v0 7.i64"), "{text}");
}

#[test]
fn pipelines_read_words_of_assembled_pairs() {
    // `(hi << 64 | lo) >> 64` is `hi`, and the high word of that pair shifted
    // right by 13 is `hi >> 13`.
    for target in ["x86_64-unknown-native", "evm-ethereum-osaka"] {
        let source = format!(
            r#"
target = "{target}"

func public %high(v0.i64, v1.i64) -> i64 {{
    block0:
        v2.i128 = zext v1 i128;
        v3.i128 = shl 64.i128 v2;
        v4.i128 = zext v0 i128;
        v5.i128 = or v3 v4;
        v6.i128 = shr 64.i128 v5;
        v7.i64 = trunc v6 i64;
        return v7;
}}

func public %shifted_high(v0.i64, v1.i64) -> i64 {{
    block0:
        v2.i128 = zext v1 i128;
        v3.i128 = shl 64.i128 v2;
        v4.i128 = zext v0 i128;
        v5.i128 = or v3 v4;
        v6.i128 = shr 13.i128 v5;
        v7.i128 = shr 64.i128 v6;
        v8.i64 = trunc v7 i64;
        return v8;
}}
"#
        );
        let pipeline = if target.starts_with("evm") {
            Pipeline::speed()
        } else {
            Pipeline::native(OptLevel::O2)
        };
        let mut parsed = parse_module(&source).unwrap();
        pipeline.run(&mut parsed.module);
        verify_module_or_panic(
            &parsed.module,
            &VerifierConfig::for_level(VerificationLevel::Full),
        );
        let optimized = ModuleWriter::new(&parsed.module).dump_string();
        let high = optimized.split("func public %shifted_high").next().unwrap();
        assert!(high.contains("return v1;"), "{target}\n{optimized}");
        let shifted = optimized.split("func public %shifted_high").nth(1).unwrap();
        assert!(!shifted.contains(" or "), "{target}\n{optimized}");
        // The low word falls out and the two remaining shifts, 64 left
        // and 77 right, become one right shift of the high word.
        assert!(!shifted.contains(" shl "), "{target}\n{optimized}");
        assert_eq!(shifted.matches(" shr ").count(), 1, "{target}\n{optimized}");
        assert!(shifted.contains(" = shr 13."), "{target}\n{optimized}");
    }
}

#[test]
fn speed_pipeline_drops_checks_of_counters_against_their_start() {
    // `for i in start..3` tests `start > i` before `i < 3`, and a counter
    // stepping up from `start` under `i < 3` stays at least `start`: only
    // `i < 3` remains. In `while i < end { acc ^= i - start; i += 1 }` the
    // checked `i - start` cannot wrap for the same reason.
    let source = r#"
target = "evm-ethereum-osaka"

func public %range_from(v0.i256, v1.i256) -> i256 {
    block0:
        v2.i256 = and v1 3.i256;
        jump block1;
    block1:
        v3.i256 = phi (v0 block0) (v8 block6);
        v4.i256 = phi (v2 block0) (v10 block6);
        v5.i1 = gt v2 v4;
        br v5 block7 block2;
    block2:
        v6.i1 = lt v4 3.i256;
        br v6 block3 block7;
    block3:
        (v7.i256, v11.i1) = umulo v3 31.i256;
        br v11 block4 block5;
    block4:
        evm_revert 0.i256 0.i256;
    block5:
        (v8.i256, v9.i1) = uaddo v7 v4;
        br v9 block4 block6;
    block6:
        v10.i256 = add v4 1.i256;
        jump block1;
    block7:
        return v3;
}

func public %while_minus_start(v0.i256, v1.i256, v2.i256) -> i256 {
    block0:
        jump block1;
    block1:
        v3.i256 = phi (v0 block0) (v7 block3);
        v4.i256 = phi (v1 block0) (v8 block3);
        v5.i1 = lt v4 v2;
        br v5 block2 block5;
    block2:
        (v6.i256, v9.i1) = usubo v4 v1;
        br v9 block4 block3;
    block3:
        v7.i256 = xor v3 v6;
        (v8.i256, v10.i1) = uaddo v4 1.i256;
        br v10 block4 block1;
    block4:
        evm_revert 0.i256 0.i256;
    block5:
        return v3;
}
"#;
    let mut parsed = parse_module(source).unwrap();
    Pipeline::speed().run(&mut parsed.module);
    verify_module_or_panic(
        &parsed.module,
        &VerifierConfig::for_level(VerificationLevel::Full),
    );
    let optimized = ModuleWriter::new(&parsed.module).dump_string();
    assert!(!optimized.contains(" gt "), "{optimized}");
    assert!(!optimized.contains("usubo"), "{optimized}");
}

#[test]
fn native_calls_inline_callees_their_immediates_reduce_to_small_helpers() {
    // With a zero capacity `%with_capacity` is the empty vector: its
    // allocation and failure paths go once the constant propagates. Called
    // with a variable it stays a call, as its body is too large to inline.
    let source = r#"
target = "x86_64-unknown-native"
type @vec = {*i8, i64, i64};
declare external %abort();
declare external %malloc(i64) -> *i8;
declare external %report(*i8, i64);

func private %fail(v0.i256) {
    block0:
        v1.*i8 = call %malloc 36.i64;
        v2.i64 = ptr_to_int v1 i64;
        v3.i1 = is_zero v2;
        br v3 block1 block2;
    block1:
        call %abort;
        unreachable;
    block2:
        mstore v1 1903904846.i256 i256;
        v4.*i8 = gep v1 4.i64;
        mstore v4 v0 i256;
        call %report v1 36.i64;
        unreachable;
}

func private %with_capacity(v0.i64) -> @vec {
    block0:
        (v1.i64, v2.i1) = umulo v0 32.i64;
        br v2 block1 block2;
    block1:
        v20.*i8 = call %malloc 36.i64;
        v21.i64 = ptr_to_int v20 i64;
        v22.i1 = is_zero v21;
        br v22 block8 block9;
    block8:
        call %abort;
        unreachable;
    block9:
        mstore v20 1903904846.i256 i256;
        v23.*i8 = gep v20 4.i64;
        mstore v23 65.i256 i256;
        call %report v20 36.i64;
        unreachable;
    block2:
        v3.i1 = is_zero v1;
        br v3 block3 block4;
    block3:
        v4.*i8 = int_to_ptr 16.i64 *i8;
        jump block5;
    block4:
        v5.*i8 = call %malloc v1;
        jump block5;
    block5:
        v6.*i8 = phi (v4 block3) (v5 block4);
        v9.@vec = agg.make @vec v6 0.i64 v0;
        v10.i64 = ptr_to_int v6 i64;
        v11.i1 = is_zero v10;
        br v11 block6 block7;
    block6:
        v30.*i8 = call %malloc 36.i64;
        v31.i64 = ptr_to_int v30 i64;
        v32.i1 = is_zero v31;
        br v32 block10 block11;
    block10:
        call %abort;
        unreachable;
    block11:
        mstore v30 1903904846.i256 i256;
        v33.*i8 = gep v30 4.i64;
        mstore v33 66.i256 i256;
        call %report v30 36.i64;
        unreachable;
    block7:
        return v9;
}

func public %empty(v0.*@vec) {
    block0:
        v1.@vec = call %with_capacity 0.i64;
        mstore v0 v1 @vec;
        return;
}

func public %sized(v0.*@vec, v1.i64) {
    block0:
        v2.@vec = call %with_capacity v1;
        mstore v0 v2 @vec;
        return;
}

func public %sized_again(v0.*@vec, v1.i64) {
    block0:
        v2.i64 = add v1 1.i64;
        v3.@vec = call %with_capacity v2;
        mstore v0 v3 @vec;
        return;
}
"#;
    let mut parsed = parse_module(source).unwrap();
    Pipeline::native(OptLevel::O2).run(&mut parsed.module);
    verify_module_or_panic(
        &parsed.module,
        &VerifierConfig::for_level(VerificationLevel::Full),
    );
    let module = &parsed.module;
    let body = |name: &str| {
        let func_ref = find_func_by_name(module, name);
        module.func_store.view(func_ref, |func| {
            FuncWriter::new(func_ref, func).dump_string()
        })
    };
    let empty = body("empty");
    assert!(!empty.contains("call"), "{empty}");
    for name in ["sized", "sized_again"] {
        let sized = body(name);
        assert!(sized.contains("call %with_capacity"), "{sized}");
    }
}

#[test]
fn repeated_length_checks_keep_the_strongest_bound() {
    for op in ["evm_calldata_size", "evm_code_size"] {
        let source = format!(
            r#"
target = "evm-ethereum-osaka"
func public %f() -> i256 {{
    block0:
        v0.i256 = {op};
        v1.i64 = trunc v0 i64;
        v2.i256 = zext v1 i256;
        v3.i256 = sub v2 4.i256;
        v4.i1 = slt v3 160.i256;
        br v4 block4 block1;
    block1:
        v5.i256 = {op};
        v6.i64 = trunc v5 i64;
        v7.i256 = zext v6 i256;
        v8.i1 = gt 36.i256 v7;
        br v8 block4 block2;
    block2:
        v9.i256 = {op};
        v10.i64 = trunc v9 i64;
        v11.i256 = zext v10 i256;
        v12.i1 = gt v7 v11;
        br v12 block4 block3;
    block3:
        return v7;
    block4:
        evm_revert 0.i256 0.i256;
}}
"#
        );
        let mut module = parse_module(&source).unwrap().module;
        Pipeline::speed().run(&mut module);
        verify_module_or_panic(&module, &VerifierConfig::for_level(VerificationLevel::Full));
        let out = ModuleWriter::new(&module).dump_string();
        assert_eq!(out.matches("br ").count(), 1, "{out}");
        assert!(out.contains("164.i256"), "{out}");
    }
}

#[test]
fn bounded_remainder_removes_only_the_weaker_length_limit() {
    let source = r#"
target = "evm-ethereum-osaka"
func public %f(v0.i256, v1.i256) -> i256 {
    block0:
        v2.i256 = evm_calldata_size;
        v3.i1 = gt 36.i256 v2;
        v4.i256 = sub v2 36.i256;
        v5.i1 = gt v0 v4;
        v6.i1 = or v3 v5;
        br v6 block3 block1;
    block1:
        v7.i256 = add 4.i256 v0;
        v8.i256 = add v7 32.i256;
        v9.i256 = sub v2 v8;
        v10.i1 = gt v1 v9;
        v11.i1 = gt v1 18446744073709551552.i256;
        v12.i1 = or v10 v11;
        br v12 block3 block2;
    block2:
        return v1;
    block3:
        evm_revert 0.i256 0.i256;
}
"#;
    let run = |source: &str| {
        let mut module = parse_module(source).unwrap().module;
        Pipeline::speed().run(&mut module);
        verify_module_or_panic(&module, &VerifierConfig::for_level(VerificationLevel::Full));
        ModuleWriter::new(&module).dump_string()
    };
    let cap = "18446744073709551552";
    assert!(!run(&source.replace("or v3 v5", "or v5 v3")).contains(cap));
    let out = run(source);
    assert!(!out.contains(cap), "{out}");
    assert!(
        out.contains("sub ") && out.matches("br ").count() == 2,
        "{out}"
    );
    // A previous size check makes the first disjunct redundant. Removing
    // it must still allow the downstream length limit to be simplified.
    let guarded = source.replace(
        "v3.i1 = gt 36.i256 v2;",
        "v13.i1 = gt 100.i256 v2;\n        br v13 block3 block4;
    block4:
        v3.i1 = gt 36.i256 v2;",
    );
    let out = run(&guarded);
    assert!(!out.contains(cap) && !out.contains("or "), "{out}");

    // Split header and offset checks are equivalent to a false OR edge.
    // A header one byte too short still allows the subtraction to wrap.
    let split = source.replace(
        "v6.i1 = or v3 v5;\n        br v6 block3 block1;",
        "br v3 block3 block4;\n    block4:\n        br v5 block3 block1;",
    );
    assert_ne!(source, split);
    let shorter = split.replace("gt 36.i256 v2;", "gt 35.i256 v2;");
    let reversed = split.replace(
        "br v3 block3 block4;\n    block4:\n        br v5 block3 block1;",
        "br v3 block4 block3;\n    block4:\n        br v5 block3 block1;",
    );
    for variant in [&shorter, &reversed] {
        let out = run(variant);
        assert!(out.contains(cap), "misapplied split proof: {out}");
    }
    let offset_first = split.replace(
        "br v3 block3 block4;\n    block4:\n        br v5 block3 block1;",
        "br v5 block3 block4;\n    block4:\n        br v3 block3 block1;",
    );
    assert_ne!(split, offset_first);
    for variant in [&split, &offset_first] {
        for bound in [36, 68] {
            let variant = variant.replace("gt 36.i256 v2;", &format!("gt {bound}.i256 v2;"));
            let out = run(&variant);
            assert!(!out.contains(cap), "no split proof: {out}");
        }
    }

    // No proof for a wrapping subtraction, a longer header, an unrelated
    // input, or an unbounded length.
    for variant in [
        source.replace("br v6", "br v5"),
        source.replace("v7 32.i256", "v7 33.i256"),
        source.replace("gt v1 1844", "gt v0 1844"),
        source.replace("evm_calldata_size", "evm_calldata_load 0.i256"),
        source.replace("or v3 v5", "and v3 v5"),
    ] {
        let out = run(&variant);
        assert!(out.contains(cap), "{out}");
    }
}

#[test]
fn range_branch_uses_boolean_identities_only_on_the_proven_path() {
    for (op, cmp) in [("or", "gt"), ("and", "le")] {
        for operands in ["v3 v1", "v1 v3"] {
            let source = format!(
                r#"
target = "evm-ethereum-osaka"
func public %f(v0.i256, v1.i1) -> i1 {{
    block0:
        v2.i1 = gt 100.i256 v0;
        v3.i1 = {cmp} 36.i256 v0;
        v4.i1 = {op} {operands};
        br v2 block1 block2;
    block1:
        br v4 block3 block4;
    block2:
        br v4 block4 block3;
    block3:
        return v4;
    block4:
        v5.i1 = eq v0 123.i256;
        return v5;
}}
"#
            );
            let mut module = parse_module(&source).unwrap().module;
            let mut pipeline = Pipeline::new();
            pipeline.add_step(Step::FuncPasses(vec![Pass::RangeBranchSimplify; 2]));
            pipeline.run(&mut module);
            verify_module_or_panic(&module, &VerifierConfig::for_level(VerificationLevel::Full));
            let out = ModuleWriter::new(&module).dump_string();
            assert!(out.contains("br v4 block3 block4"), "{out}");
            assert!(out.contains("br v1 block4 block3"), "{out}");
            assert!(out.contains("return v4"), "{out}");
        }
    }
}
