mod common;

use dir_test::{Fixture, dir_test};
use sonatina_codegen::{
    OptLevel,
    analysis::func_behavior,
    optim::{
        Pass, Pipeline, Step,
        inliner::{Inliner, InlinerConfig},
    },
};
use sonatina_ir::{InlineHint, Module, ir_writer::FuncWriter, module::FuncHints};
use sonatina_parser::ParsedModule;
use sonatina_verifier::{VerificationLevel, VerifierConfig, verify_module};

#[dir_test(
    dir: "$CARGO_MANIFEST_DIR/test_files/inliner/",
    glob: "*.sntn",
    loader: common::parse_module,
)]
fn test(fixture: Fixture<ParsedModule>) {
    let fixture_path = fixture.path();
    let mut parsed = fixture.into_content();
    let module = &mut parsed.module;

    let mut inliner = Inliner::new(InlinerConfig::default());
    inliner.run(module);

    let mut result = String::new();
    for func_ref in module.funcs() {
        module.func_store.view(func_ref, |func| {
            result.push_str(&FuncWriter::new(func_ref, func).dump_string());
        });
        result.push_str("\n\n");
    }

    snap_test!(result, fixture_path);
}

#[dir_test(
    dir: "$CARGO_MANIFEST_DIR/test_files/inliner_full/",
    glob: "*.sntn",
    loader: common::parse_module,
)]
fn test_full(fixture: Fixture<ParsedModule>) {
    let fixture_path = fixture.path();
    let mut parsed = fixture.into_content();
    let module = &mut parsed.module;

    let mut inliner = Inliner::new(full_inliner_test_config());
    let stats = inliner.run(module);
    assert!(
        stats.full_calls_inlined > 0,
        "expected at least one full-inline in {}",
        fixture_path
    );
    assert_module_verified(module);

    let mut result = String::new();
    for func_ref in module.funcs() {
        module.func_store.view(func_ref, |func| {
            result.push_str(&FuncWriter::new(func_ref, func).dump_string());
        });
        result.push_str("\n\n");
    }

    snap_test!(result, fixture_path);
}

#[dir_test(
    dir: "$CARGO_MANIFEST_DIR/test_files/inliner_full_cost/",
    glob: "*.sntn",
    loader: common::parse_module,
)]
fn test_full_cost(fixture: Fixture<ParsedModule>) {
    let fixture_path = fixture.path();
    let mut parsed = fixture.into_content();
    let module = &mut parsed.module;

    let mut inliner = Inliner::new(object_aware_full_inliner_test_config());
    let stats = inliner.run(module);
    assert!(
        stats.full_calls_inlined > 0,
        "expected at least one full-inline in {}",
        fixture_path
    );
    assert_module_verified(module);

    let mut result = String::new();
    for func_ref in module.funcs() {
        module.func_store.view(func_ref, |func| {
            result.push_str(&FuncWriter::new(func_ref, func).dump_string());
        });
        result.push_str("\n\n");
    }

    snap_test!(result, fixture_path);
}

#[test]
fn no_op_rewrite_self_wrapper_is_not_counted_as_rewrite() {
    let source = r#"
target = "evm-ethereum-london"

func private %foo(v0.i32) -> i32 {
    block0:
        v1.i32 = call %foo v0;
        return v1;
}

func public %caller(v0.i32) -> i32 {
    block0:
        v1.i32 = call %foo v0;
        return v1;
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;
    let before = dump_module(module);

    let mut inliner = Inliner::new(InlinerConfig::default());
    let stats = inliner.run(module);

    assert!(!stats.changed);
    assert_eq!(stats.calls_rewritten, 0);
    assert_eq!(before, dump_module(module));
}

#[test]
fn trivial_inlining_sets_changed_flag() {
    let source = r#"
target = "evm-ethereum-london"

func private %id(v0.i32) -> i32 {
    block0:
        return v0;
}

func public %caller(v0.i32) -> i32 {
    block0:
        v1.i32 = call %id v0;
        return v1;
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;

    let mut inliner = Inliner::new(InlinerConfig::default());
    let stats = inliner.run(module);

    assert!(stats.changed);
    assert!(stats.calls_removed > 0 || stats.calls_rewritten > 0 || stats.calls_spliced > 0);
    assert!(!dump_module(module).contains("call %id"));
}

#[test]
fn terminating_splice_skips_deleted_callsites() {
    let source = r#"
target = "evm-ethereum-london"

func private %abort() {
    block0:
        evm_revert 0.i256 0.i256;
}

func public %main() {
    block0:
        call %abort;
        call %abort;
        return;
}
"#;

    for enable_full_inliner in [false, true] {
        let mut module = sonatina_parser::parse_module(source).unwrap().module;
        let verifier_cfg = VerifierConfig::for_level(VerificationLevel::Full);
        let report = verify_module(&module, &verifier_cfg);
        assert!(!report.has_errors(), "{report}");

        let mut inliner = Inliner::new(InlinerConfig {
            enable_full_inliner,
            ..Default::default()
        });
        let stats = inliner.run(&mut module);

        assert_eq!(stats.calls_spliced, 1);
        let report = verify_module(&module, &verifier_cfg);
        assert!(!report.has_errors(), "{report}");

        let caller_ref = find_func(&module, "main");
        module.func_store.view(caller_ref, |caller| {
            let inst_count = caller
                .layout
                .iter_block()
                .map(|block| caller.layout.iter_inst(block).count())
                .sum::<usize>();
            assert_eq!(inst_count, 1);
            let dumped = FuncWriter::new(caller_ref, caller).dump_string();
            assert!(dumped.contains("evm_revert 0.i256 0.i256;"), "{dumped}");
        });
    }
}

#[test]
fn noinline_blocks_trivial_inlining() {
    let source = r#"
target = "evm-ethereum-london"

func private %id(v0.i32) -> i32 {
    block0:
        return v0;
}

func public %caller(v0.i32) -> i32 {
    block0:
        v1.i32 = call %id v0;
        return v1;
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;
    let id_ref = find_func(module, "id");
    module.ctx.set_func_hints(id_ref, FuncHints::NOINLINE);

    let mut inliner = Inliner::new(InlinerConfig::default());
    let stats = inliner.run(module);

    let dumped = dump_module(module);
    assert!(!stats.changed);
    assert!(
        dumped.contains("call %id"),
        "NOINLINE callee should not be trivially inlined:\n{dumped}"
    );
    assert_eq!(stats.calls_removed, 0);
    assert_eq!(stats.calls_rewritten, 0);
    assert_eq!(stats.calls_spliced, 0);
    assert!(stats.skipped_noinline_hint > 0);
}

#[test]
fn full_inliner_does_not_mutate_caller_on_malformed_callee() {
    let source = r#"
target = "evm-ethereum-london"

func private %bad() -> i32 {
    block0:
        v0.i32 = add v1 1.i32;
        v1.i32 = add 2.i32 3.i32;
        return v0;
}

func public %caller() -> i32 {
    block0:
        v0.i32 = call %bad;
        return v0;
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;

    let caller_ref = find_func(module, "caller");
    let before = module.func_store.view(caller_ref, |func| {
        FuncWriter::new(caller_ref, func).dump_string()
    });

    let mut inliner = Inliner::new(full_only_inliner_test_config());
    let stats = inliner.run(module);

    let after = module.func_store.view(caller_ref, |func| {
        FuncWriter::new(caller_ref, func).dump_string()
    });

    assert_eq!(
        before, after,
        "caller should not be mutated when full inlining fails"
    );
    assert_eq!(stats.full_calls_inlined, 0);
    assert_eq!(stats.skipped_cost, 0);
    assert_eq!(
        stats.skipped_inlinee_size
            + stats.skipped_depth
            + stats.skipped_caller_growth
            + stats.skipped_module_growth,
        0
    );
    assert_eq!(stats.skipped_no_body, 0);
    assert_eq!(stats.skipped_recursive_scc, 0);
    assert_eq!(stats.skipped_sig_mismatch, 0);
    assert_eq!(stats.skipped_callsite_unreachable, 0);
    assert!(after.contains("call %bad"));
}

#[test]
fn full_inliner_does_not_mutate_caller_on_malformed_return() {
    let source = r#"
target = "evm-ethereum-london"

func private %bad(v0.i1) -> i32 {
    block0:
        br v0 block1 block2;

    block1:
        return v1;

    block2:
        v1.i32 = add 2.i32 3.i32;
        return v1;
}

func public %caller(v0.i1) -> i32 {
    block0:
        v1.i32 = call %bad v0;
        return v1;
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;

    let caller_ref = find_func(module, "caller");
    let before = module.func_store.view(caller_ref, |func| {
        FuncWriter::new(caller_ref, func).dump_string()
    });

    let mut inliner = Inliner::new(full_only_inliner_test_config());
    let stats = inliner.run(module);

    let after = module.func_store.view(caller_ref, |func| {
        FuncWriter::new(caller_ref, func).dump_string()
    });

    assert_eq!(
        before, after,
        "caller should not be mutated when full inlining sees a malformed return"
    );
    assert_eq!(stats.full_calls_inlined, 0);
    assert!(after.contains("call %bad"));
}

#[test]
fn full_inliner_does_not_mutate_caller_on_unresolved_phi_ref() {
    let source = r#"
target = "evm-ethereum-london"

func private %bad(v0.i1) -> i32 {
    block0:
        br v0 block1 block2;

    block1:
        jump block3;

    block2:
        jump block3;

    block3:
        v1.i32 = phi (v2 block1) (3.i32 block2);
        return v1;

    block4:
        v2.i32 = add 1.i32 2.i32;
        jump block3;
}

func public %caller(v0.i1) -> i32 {
    block0:
        v1.i32 = call %bad v0;
        return v1;
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;

    let caller_ref = find_func(module, "caller");
    let before = module.func_store.view(caller_ref, |func| {
        FuncWriter::new(caller_ref, func).dump_string()
    });

    let stats = Inliner::new(full_only_inliner_test_config()).run(module);

    let after = module.func_store.view(caller_ref, |func| {
        FuncWriter::new(caller_ref, func).dump_string()
    });

    assert_eq!(
        before, after,
        "caller should not be mutated when a callee phi refers to an unreachable definition"
    );
    assert_eq!(stats.full_calls_inlined, 0);
}

#[test]
fn full_inliner_clones_multi_result_body_and_returns() {
    let source = r#"
target = "evm-ethereum-osaka"

func private %pair_helper(v0.i256, v1.i256, v2.i1) -> (i256, i1) {
    block0:
        (v3.i256, v4.i1) = uaddo v0 v1;
        br v2 block1 block2;

    block1:
        return (v3, v4);

    block2:
        return (v1, v4);
}

func public %caller(v0.i256, v1.i256, v2.i1) -> (i256, i1) {
    block0:
        (v3.i256, v4.i1) = call %pair_helper v0 v1 v2;
        return (v3, v4);
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;

    let mut inliner = Inliner::new(full_only_inliner_test_config());
    let stats = inliner.run(module);
    let dumped = dump_module(module);

    assert!(
        !dumped.contains("call %pair_helper"),
        "full inliner should eliminate the multi-return callsite:\n{dumped}"
    );
    assert!(
        dumped.contains("uaddo"),
        "full inliner should preserve multi-result body instructions:\n{dumped}"
    );
    assert!(
        stats.full_calls_inlined > 0,
        "expected full inline:\n{dumped}"
    );
    assert_module_verified(module);
}

#[test]
fn splice_require_pure_allows_proven_pure_calls() {
    let source = r#"
target = "evm-ethereum-london"

func private %leaf(v0.i32) -> i32 {
    block0:
        v1.i32 = add v0 1.i32;
        return v1;
}

func private %wrapper(v0.i32) -> i32 {
    block0:
        v1.i32 = call %leaf v0;
        v2.i32 = mul v1 2.i32;
        return v2;
}

func public %caller(v0.i32) -> i32 {
    block0:
        v1.i32 = call %wrapper v0;
        return v1;
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;
    func_behavior::analyze_module(module);

    let cfg = InlinerConfig {
        splice_require_pure: true,
        ..Default::default()
    };
    let mut inliner = Inliner::new(cfg);
    let stats = inliner.run(module);

    let dumped = dump_module(module);
    assert!(
        stats.calls_spliced > 0,
        "pure call body should be spliceable in pure mode:\n{dumped}"
    );
    assert!(
        !dumped.contains("call %wrapper"),
        "wrapper call should be eliminated:\n{dumped}"
    );
}

#[test]
fn splice_require_pure_allows_mem_read_calls() {
    let source = r#"
target = "evm-ethereum-london"

func private %read_mem(v0.*i32) -> i32 {
    block0:
        v1.i32 = mload v0 i32;
        return v1;
}

func private %wrapper(v0.*i32) -> i32 {
    block0:
        v1.i32 = call %read_mem v0;
        v2.i32 = add v1 1.i32;
        return v2;
}

func public %caller(v0.*i32) -> i32 {
    block0:
        v1.i32 = call %wrapper v0;
        return v1;
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;
    func_behavior::analyze_module(module);

    let cfg = InlinerConfig {
        splice_require_pure: true,
        ..Default::default()
    };
    let mut inliner = Inliner::new(cfg);
    let stats = inliner.run(module);

    let dumped = dump_module(module);
    assert!(
        stats.calls_spliced > 0,
        "mem-read call body should be spliceable in pure mode:\n{dumped}"
    );
    assert!(
        !dumped.contains("call %wrapper"),
        "wrapper call should be eliminated when body contains mem-read call:\n{dumped}"
    );
}

#[test]
fn splice_require_pure_rejects_mem_write_and_noreturn_calls() {
    let source = r#"
target = "evm-ethereum-london"

func private %write_mem(v0.*i32) {
    block0:
        mstore v0 1.i32 i32;
        return;
}

func private %spin() {
    block0:
        jump block0;
}

func private %wrapper_write(v0.*i32) -> i32 {
    block0:
        call %write_mem v0;
        return 7.i32;
}

func private %wrapper_noreturn() {
    block0:
        call %spin;
        unreachable;
}

func public %caller_write(v0.*i32) -> i32 {
    block0:
        v1.i32 = call %wrapper_write v0;
        return v1;
}

func public %caller_noreturn() {
    block0:
        call %wrapper_noreturn;
        return;
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;
    func_behavior::analyze_module(module);

    let cfg = InlinerConfig {
        splice_require_pure: true,
        ..Default::default()
    };
    let mut inliner = Inliner::new(cfg);
    let stats = inliner.run(module);

    let dumped = dump_module(module);
    assert_eq!(
        stats.calls_spliced, 0,
        "unexpected splice in pure mode:\n{dumped}"
    );
    assert!(
        dumped.contains("call %wrapper_write"),
        "mem-write wrapper call should remain:\n{dumped}"
    );
    assert!(
        dumped.contains("call %wrapper_noreturn"),
        "noreturn wrapper call should remain:\n{dumped}"
    );
    assert!(stats.skipped_not_pure > 0);
}

#[test]
fn full_inliner_rejects_return_of_wrong_arity() {
    let source = r#"
target = "evm-ethereum-london"

func private %bad(v0.i32) -> i32 {
    block0:
        return;
}

func public %caller(v0.i32) -> i32 {
    block0:
        v1.i32 = call %bad v0;
        return v1;
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;
    func_behavior::analyze_module(module);

    let stats = Inliner::new(full_inliner_test_config()).run(module);

    let dumped = dump_module(module);
    assert_eq!(stats.full_calls_inlined, 0, "{dumped}");
    assert!(dumped.contains("call %bad"), "{dumped}");
}

#[test]
fn single_callsite_splices_large_single_block_even_with_tight_cap() {
    let source = r#"
target = "evm-ethereum-london"

func private %large(v0.i32) -> i32 {
    block0:
        v1.i32 = add v0 1.i32;
        v2.i32 = add v1 2.i32;
        v3.i32 = add v2 3.i32;
        v4.i32 = add v3 4.i32;
        v5.i32 = add v4 5.i32;
        v6.i32 = add v5 6.i32;
        v7.i32 = add v6 7.i32;
        v8.i32 = add v7 8.i32;
        return v8;
}

func public %caller(v0.i32) -> i32 {
    block0:
        v2.i32 = call %large v0;
        return v2;
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;

    let cfg = InlinerConfig {
        splice_max_insts: 1,
        ..Default::default()
    };
    let mut inliner = Inliner::new(cfg);
    let stats = inliner.run(module);

    let dumped = dump_module(module);
    assert!(
        stats.calls_spliced >= 1,
        "single callsite should splice even when cap is tight:\n{dumped}"
    );
    assert!(
        !dumped.contains("call %large"),
        "single callsite should inline large callee:\n{dumped}"
    );
}

#[test]
fn multi_callsite_splice_uses_configurable_size_cap() {
    let source = r#"
target = "evm-ethereum-london"

func private %large(v0.i32) -> i32 {
    block0:
        v1.i32 = add v0 1.i32;
        v2.i32 = add v1 2.i32;
        v3.i32 = add v2 3.i32;
        v4.i32 = add v3 4.i32;
        v5.i32 = add v4 5.i32;
        return v5;
}

func public %caller(v0.i32, v1.i32) -> i32 {
    block0:
        v2.i32 = call %large v0;
        v3.i32 = call %large v1;
        v4.i32 = add v2 v3;
        return v4;
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;

    let mut inliner = Inliner::new(InlinerConfig {
        splice_max_insts: 2,
        ..Default::default()
    });
    let stats = inliner.run(module);
    let dumped = dump_module(module);

    assert_eq!(
        stats.calls_spliced, 0,
        "large multi-callsite callee should be capped"
    );
    assert!(
        dumped.contains("call %large"),
        "tight multi-callsite cap should keep calls:\n{dumped}"
    );

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;

    let mut inliner = Inliner::new(InlinerConfig {
        splice_max_insts: 8,
        ..Default::default()
    });
    let stats = inliner.run(module);
    let dumped = dump_module(module);

    assert!(
        stats.calls_spliced >= 2,
        "looser multi-callsite cap should allow splicing:\n{dumped}"
    );
    assert!(
        !dumped.contains("call %large"),
        "large callee should inline when multi-callsite cap is raised:\n{dumped}"
    );
}

#[test]
fn terminating_splice_counts_revert_word_as_its_expansion() {
    // `%fail` adds five values and reverts with the last: spelled with
    // `evm_revert_word` or with the two stores and `evm_revert` it stands
    // for, its body weighs 7 against the cap.
    let tail = [
        "evm_revert_word 1313373041.i32 v5;",
        "mstore 0.i256 35408467139433450592217433187231851964531694900788300625387963629091585785856.i256 i256;\n        mstore 4.i256 v5 i256;\n        evm_revert 0.i256 36.i256;",
    ];
    for tail in tail {
        let source = format!(
            r#"
target = "evm-ethereum-osaka"

func private %fail(v0.i256) {{
    block0:
        v1.i256 = add v0 1.i256;
        v2.i256 = add v1 2.i256;
        v3.i256 = add v2 3.i256;
        v4.i256 = add v3 4.i256;
        v5.i256 = add v4 5.i256;
        {tail}
}}

func public %caller(v0.i1, v1.i256, v2.i256) {{
    block0:
        br v0 block1 block2;

    block1:
        call %fail v1;
        return;

    block2:
        call %fail v2;
        return;
}}
"#
        );
        for (cap, spliced) in [(6, 0), (7, 2)] {
            let mut parsed = sonatina_parser::parse_module(&source)
                .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
            let stats = Inliner::new(InlinerConfig {
                splice_max_insts: cap,
                ..Default::default()
            })
            .run(&mut parsed.module);
            assert_module_verified(&parsed.module);
            assert_eq!(
                stats.calls_spliced,
                spliced,
                "cap {cap}, tail `{tail}`:\n{}",
                dump_module(&parsed.module)
            );
        }
    }
}

#[test]
fn inliner_splices_multi_result_callees_without_legalizing_them() {
    let source = r#"
target = "evm-ethereum-osaka"

func private %leaf(v0.i256, v1.i256) -> i256 {
    block0:
        (v2.i256, v3.i1) = uaddo v0 v1;
        return v2;
}

func public %caller(v0.i256, v1.i256) -> i256 {
    block0:
        v2.i256 = call %leaf v0 v1;
        return v2;
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;

    let mut inliner = Inliner::new(InlinerConfig::default());
    let stats = inliner.run(module);

    let dumped = dump_module(module);
    assert!(
        !dumped.contains("call %leaf"),
        "inliner should splice the callsite:\n{dumped}"
    );
    assert!(
        dumped.contains("uaddo"),
        "inliner should preserve multi-result instructions until lowering:\n{dumped}"
    );
    assert!(
        stats.calls_spliced >= 1,
        "expected the callsite to be spliced:\n{dumped}"
    );
    let report = verify_module(module, &VerifierConfig::for_level(VerificationLevel::Fast));
    assert!(report.is_ok(), "module failed verification: {report:?}");
}

#[test]
fn inliner_splices_multi_return_callees() {
    let source = r#"
target = "evm-ethereum-osaka"

func private %pair_leaf(v0.i256, v1.i256) -> (i256, i1) {
    block0:
        (v2.i256, v3.i1) = uaddo v0 v1;
        return (v2, v3);
}

func public %caller(v0.i256, v1.i256) -> (i256, i1) {
    block0:
        (v2.i256, v3.i1) = call %pair_leaf v0 v1;
        return (v2, v3);
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;

    let mut inliner = Inliner::new(InlinerConfig::default());
    let stats = inliner.run(module);

    let dumped = dump_module(module);
    assert!(
        !dumped.contains("call %pair_leaf"),
        "inliner should splice the multi-return callsite:\n{dumped}"
    );
    assert!(
        dumped.contains("uaddo"),
        "spliced body should preserve multi-result instructions:\n{dumped}"
    );
    assert!(stats.calls_spliced >= 1, "expected splice:\n{dumped}");
    let report = verify_module(module, &VerifierConfig::for_level(VerificationLevel::Fast));
    assert!(report.is_ok(), "module failed verification: {report:?}");
}

#[test]
fn inliner_rewrites_multi_return_wrappers() {
    let source = r#"
target = "evm-ethereum-osaka"

func private %leaf(v0.i256, v1.i256) -> (i256, i1) {
    block0:
        (v2.i256, v3.i1) = uaddo v0 v1;
        return (v2, v3);
}

func private %wrapper(v0.i256, v1.i256) -> (i256, i1) {
    block0:
        (v2.i256, v3.i1) = call %leaf v0 v1;
        return (v2, v3);
}

func public %caller(v0.i256, v1.i256) -> (i256, i1) {
    block0:
        (v2.i256, v3.i1) = call %wrapper v0 v1;
        return (v2, v3);
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;

    let mut inliner = Inliner::new(InlinerConfig {
        enable_single_block_splice: false,
        ..Default::default()
    });
    let stats = inliner.run(module);

    let dumped = dump_module(module);
    assert!(
        !dumped.contains("call %wrapper"),
        "wrapper call should be rewritten:\n{dumped}"
    );
    assert!(
        dumped.contains("call %leaf"),
        "rewritten call should target leaf directly:\n{dumped}"
    );
    assert!(stats.calls_rewritten >= 1, "expected rewrite:\n{dumped}");
    let report = verify_module(module, &VerifierConfig::for_level(VerificationLevel::Fast));
    assert!(report.is_ok(), "module failed verification: {report:?}");
}

#[test]
fn inliner_rewrites_wrappers_that_reorder_differently_typed_args() {
    let source = r#"
target = "evm-ethereum-osaka"

func private %leaf(v0.*i8, v1.i256) {
    block0:
        mstore v0 v1 i256;
        return;
}

func private %wrapper(v0.i256, v1.*i8) {
    block0:
        call %leaf v1 v0;
        return;
}

func public %caller(v0.i256, v1.*i8) {
    block0:
        call %wrapper v0 v1;
        return;
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;

    let mut inliner = Inliner::new(InlinerConfig {
        enable_single_block_splice: false,
        ..Default::default()
    });
    let stats = inliner.run(module);

    let dumped = dump_module(module);
    assert!(
        !dumped.contains("call %wrapper"),
        "wrapper call should be rewritten:\n{dumped}"
    );
    assert!(
        dumped.contains("call %leaf v1 v0"),
        "rewritten call should preserve reordered args:\n{dumped}"
    );
    assert!(stats.calls_rewritten >= 1, "expected rewrite:\n{dumped}");
    let report = verify_module(module, &VerifierConfig::for_level(VerificationLevel::Fast));
    assert!(report.is_ok(), "module failed verification: {report:?}");
}

#[test]
fn inliner_removes_multi_return_return_only_calls() {
    let source = r#"
target = "evm-ethereum-osaka"

func private %forward(v0.i256, v1.i1) -> (i256, i1) {
    block0:
        return (v0, v1);
}

func public %caller(v0.i256, v1.i1) -> (i256, i1) {
    block0:
        (v2.i256, v3.i1) = call %forward v0 v1;
        return (v2, v3);
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;

    let mut inliner = Inliner::new(InlinerConfig::default());
    let stats = inliner.run(module);

    let dumped = dump_module(module);
    assert!(
        !dumped.contains("call %forward"),
        "return-only multi-return call should be removed:\n{dumped}"
    );
    assert!(
        dumped.contains("return (v0, v1);"),
        "call results should alias elementwise:\n{dumped}"
    );
    assert!(stats.calls_removed >= 1, "expected removal:\n{dumped}");
    let report = verify_module(module, &VerifierConfig::for_level(VerificationLevel::Fast));
    assert!(report.is_ok(), "module failed verification: {report:?}");
}

#[test]
fn full_inliner_respects_growth_budget() {
    let source = r#"
target = "evm-ethereum-london"

func private %multi(v0.i1) -> i32 {
    block0:
        br v0 block1 block2;

    block1:
        return 1.i32;

    block2:
        return 2.i32;
}

func public %caller(v0.i1) -> i32 {
    block0:
        v1.i32 = call %multi v0;
        return v1;
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;

    let cfg = InlinerConfig {
        enable_full_inliner: true,
        max_single_use_caller_insts: 0,
        max_growth_per_caller: 1,
        max_inlinee_blocks: 64,
        max_inlinee_insts: 256,
        inline_threshold: 1000,
        inline_threshold_cold: 1000,
        ..Default::default()
    };
    let mut inliner = Inliner::new(cfg);
    let stats = inliner.run(module);
    assert_module_verified(module);

    let dumped = dump_module(module);
    assert!(
        dumped.contains("call %multi"),
        "growth budget should keep the call:\n{dumped}"
    );
    assert!(stats.skipped_caller_growth > 0);
}

#[test]
fn full_inliner_counts_the_narrowest_limit_that_skips_a_call() {
    let source = r#"
target = "evm-ethereum-london"

func private %leaf(v0.i1, v1.i32) -> i32 {
    block0:
        br v0 block1 block2;

    block1:
        v2.i32 = add v1 1.i32;
        return v2;

    block2:
        v3.i32 = mul v1 3.i32;
        return v3;
}

func private %mid(v0.i1, v1.i32) -> i32 {
    block0:
        v2.i32 = call %leaf v0 v1;
        v3.i32 = xor v2 5.i32;
        return v3;
}

func public %top(v0.i1, v1.i32) -> i32 {
    block0:
        v2.i32 = call %mid v0 v1;
        v3.i32 = call %leaf v0 v2;
        return v3;
}
"#;
    let base = InlinerConfig {
        enable_noop: false,
        enable_return_alias: false,
        enable_wrapper_rewrite: false,
        enable_single_block_splice: false,
        enable_full_inliner: true,
        max_single_use_caller_insts: 0,
        inline_threshold: 1000,
        inline_threshold_cold: 1000,
        ..Default::default()
    };
    let stats = |config| {
        let mut parsed = sonatina_parser::parse_module(source)
            .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
        let stats = Inliner::new(config).run(&mut parsed.module);
        assert_module_verified(&parsed.module);
        [
            stats.skipped_inlinee_size,
            stats.skipped_depth,
            stats.skipped_caller_growth,
            stats.skipped_module_growth,
        ]
    };

    // `%leaf` has three blocks and grows a caller by six instructions, with
    // its merge phi, and `%mid` by three; once `%leaf` is inlined into
    // `%mid`, `%mid` is at depth one and grows a caller by nine. A call that
    // exceeds several limits counts against the narrowest.
    let [size, depth, caller, module] = [0, 1, 2, 3];
    for (limit, config) in [
        (
            caller,
            InlinerConfig {
                max_growth_per_caller: 4,
                ..base
            },
        ),
        (
            module,
            InlinerConfig {
                max_total_growth: 4,
                ..base
            },
        ),
        (
            depth,
            InlinerConfig {
                max_inline_depth: 1,
                ..base
            },
        ),
        (
            size,
            InlinerConfig {
                max_inlinee_insts: 4,
                ..base
            },
        ),
        (
            size,
            InlinerConfig {
                max_inlinee_blocks: 2,
                ..base
            },
        ),
        (
            size,
            InlinerConfig {
                max_inlinee_insts: 4,
                max_growth_per_caller: 4,
                ..base
            },
        ),
        (
            depth,
            InlinerConfig {
                max_inline_depth: 1,
                max_growth_per_caller: 7,
                ..base
            },
        ),
        (
            caller,
            InlinerConfig {
                max_growth_per_caller: 4,
                max_total_growth: 4,
                ..base
            },
        ),
    ] {
        let counts = stats(config);
        assert!(
            counts
                .iter()
                .enumerate()
                .all(|(reason, &count)| (count > 0) == (reason == limit)),
            "limit {limit}: {counts:?}"
        );
    }
}

#[test]
fn full_inliner_forced_inlines_leave_growth_budget_for_other_calls() {
    let source = r#"
target = "evm-ethereum-london"

func inline(always) private %forced(v0.i1, v1.i32) -> i32 {
    block0:
        br v0 block1 block2;

    block1:
        v2.i32 = add v1 1.i32;
        v3.i32 = mul v2 3.i32;
        v4.i32 = xor v3 5.i32;
        return v4;

    block2:
        v5.i32 = sub v1 1.i32;
        v6.i32 = mul v5 7.i32;
        v7.i32 = xor v6 9.i32;
        return v7;
}

func private %multi(v0.i1) -> i32 {
    block0:
        br v0 block1 block2;

    block1:
        return 1.i32;

    block2:
        return 2.i32;
}

func public %caller(v0.i1, v1.i32) -> i32 {
    block0:
        v2.i32 = call %forced v0 v1;
        v3.i32 = call %multi v0;
        v4.i32 = add v2 v3;
        return v4;
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;

    // Enough for `%multi`'s growth, not for `%forced`'s too.
    let cfg = InlinerConfig {
        enable_full_inliner: true,
        max_single_use_caller_insts: 0,
        max_total_growth: 6,
        max_inlinee_blocks: 64,
        max_inlinee_insts: 256,
        inline_threshold: 1000,
        inline_threshold_cold: 1000,
        ..Default::default()
    };
    let stats = Inliner::new(cfg).run(module);
    assert_module_verified(module);

    let dumped = dump_module(module);
    assert!(
        !dumped.contains("call %forced") && !dumped.contains("call %multi"),
        "the forced inline should leave the budget for %multi:\n{dumped}"
    );
    assert_eq!(
        stats.skipped_inlinee_size
            + stats.skipped_depth
            + stats.skipped_caller_growth
            + stats.skipped_module_growth,
        0
    );
}

/// `%forced` is inlined into `%mid`, then `%mid` into `%top`; with
/// `%forced` calling `%leaf`, `%leaf` is inlined into `%forced` first.
fn forced_depth_module(forced_calls_leaf: bool) -> String {
    let forced_body = if forced_calls_leaf {
        "v1.i32 = call %leaf v0;"
    } else {
        "v1.i32 = add v0 1.i32;"
    };
    format!(
        r#"
target = "evm-ethereum-london"

func private %leaf(v0.i32) -> i32 {{
    block0:
        v1.i32 = add v0 1.i32;
        return v1;
}}

func inline(always) private %forced(v0.i32) -> i32 {{
    block0:
        {forced_body}
        return v1;
}}

func private %mid(v0.i32) -> i32 {{
    block0:
        v1.i32 = call %forced v0;
        v2.i32 = mul v1 3.i32;
        return v2;
}}

func public %top(v0.i32) -> i32 {{
    block0:
        v1.i32 = call %mid v0;
        return v1;
}}
"#
    )
}

#[test]
fn full_inliner_forced_inlines_add_no_inline_depth() {
    let mut parsed = sonatina_parser::parse_module(&forced_depth_module(false))
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;

    let cfg = InlinerConfig {
        max_inline_depth: 1,
        ..full_only_inliner_test_config()
    };
    Inliner::new(cfg).run(module);
    assert_module_verified(module);

    let dumped = dump_module(module);
    assert!(
        !dumped.contains("call %forced") && !dumped.contains("call %mid"),
        "inlining %forced should leave %mid within the depth limit:\n{dumped}"
    );
}

#[test]
fn full_inliner_forced_inlines_carry_their_callees_depth() {
    let mut parsed = sonatina_parser::parse_module(&forced_depth_module(true))
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;

    let cfg = InlinerConfig {
        max_inline_depth: 1,
        ..full_only_inliner_test_config()
    };
    Inliner::new(cfg).run(module);
    assert_module_verified(module);

    let dumped = dump_module(module);
    assert!(
        !dumped.contains("call %leaf") && !dumped.contains("call %forced"),
        "%leaf and %forced should be inlined:\n{dumped}"
    );
    assert!(
        dumped.contains("call %mid"),
        "%mid holds %leaf's level through %forced, at the depth limit:\n{dumped}"
    );
}

#[test]
fn full_inliner_forced_inlines_between_ordinary_ones_keep_the_cap() {
    let source = r#"
target = "evm-ethereum-london"

func private %leaf(v0.i32) -> i32 {
    block0:
        v1.i32 = add v0 1.i32;
        return v1;
}

func inline(always) private %f2(v0.i32) -> i32 {
    block0:
        v1.i32 = call %leaf v0;
        return v1;
}

func private %m2(v0.i32) -> i32 {
    block0:
        v1.i32 = call %f2 v0;
        v2.i32 = mul v1 3.i32;
        return v2;
}

func inline(always) private %f1(v0.i32) -> i32 {
    block0:
        v1.i32 = call %m2 v0;
        return v1;
}

func private %m1(v0.i32) -> i32 {
    block0:
        v1.i32 = call %f1 v0;
        v2.i32 = mul v1 5.i32;
        return v2;
}

func public %top(v0.i32) -> i32 {
    block0:
        v1.i32 = call %m1 v0;
        return v1;
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;

    let cfg = InlinerConfig {
        max_inline_depth: 2,
        ..full_only_inliner_test_config()
    };
    Inliner::new(cfg).run(module);
    assert_module_verified(module);

    // `%leaf` and `%m2` are the two ordinary levels the limit allows; `%m1`
    // would be a third.
    let dumped = dump_module(module);
    assert!(
        ["leaf", "f2", "m2", "f1"]
            .iter()
            .all(|name| !dumped.contains(&format!("call %{name} "))),
        "every call below %m1 should be inlined:\n{dumped}"
    );
    assert!(
        dumped.contains("call %m1"),
        "%m1 holds two ordinary levels, at the depth limit:\n{dumped}"
    );
}

#[test]
fn full_inliner_forced_inlines_keep_a_deeper_callers_depth() {
    let source = r#"
target = "evm-ethereum-london"

func private %leaf(v0.i32) -> i32 {
    block0:
        v1.i32 = add v0 1.i32;
        return v1;
}

func private %deep(v0.i32) -> i32 {
    block0:
        v1.i32 = call %leaf v0;
        v2.i32 = mul v1 3.i32;
        return v2;
}

func inline(always) private %forced(v0.i32) -> i32 {
    block0:
        v1.i32 = add v0 7.i32;
        return v1;
}

func private %mid(v0.i32) -> i32 {
    block0:
        v1.i32 = call %deep v0;
        v2.i32 = call %forced v1;
        return v2;
}

func public %top(v0.i32) -> i32 {
    block0:
        v1.i32 = call %mid v0;
        return v1;
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;

    let cfg = InlinerConfig {
        max_inline_depth: 2,
        ..full_only_inliner_test_config()
    };
    Inliner::new(cfg).run(module);
    assert_module_verified(module);

    let dumped = dump_module(module);
    assert!(
        !dumped.contains("call %leaf")
            && !dumped.contains("call %deep")
            && !dumped.contains("call %forced"),
        "%leaf, %deep and %forced should be inlined:\n{dumped}"
    );
    assert!(
        dumped.contains("call %mid"),
        "inlining the shallower %forced after %deep should leave %mid at the limit:\n{dumped}"
    );
}

#[test]
fn full_inliner_credits_the_call_sequence_against_growth() {
    let source = r#"
target = "evm-ethereum-london"

func private %multi(v0.i1) -> i32 {
    block0:
        br v0 block1 block2;

    block1:
        return 1.i32;

    block2:
        return 2.i32;
}

func public %caller(v0.i1, v1.i1, v2.i1) -> i32 {
    block0:
        v3.i32 = call %multi v0;
        v4.i32 = call %multi v1;
        v5.i32 = call %multi v2;
        v6.i32 = add v3 v4;
        v7.i32 = add v6 v5;
        return v7;
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;

    // `%multi` and its merge phi are no larger than the call sequence, so
    // inlining it spends none of a budget that fits nothing else.
    let cfg = InlinerConfig {
        enable_full_inliner: true,
        max_single_use_caller_insts: 0,
        max_growth_per_caller: 1,
        max_total_growth: 1,
        call_site_insts: 4,
        max_inlinee_blocks: 64,
        max_inlinee_insts: 256,
        inline_threshold: 1000,
        inline_threshold_cold: 1000,
        ..Default::default()
    };
    let stats = Inliner::new(cfg).run(module);
    assert_module_verified(module);

    let dumped = dump_module(module);
    assert!(
        !dumped.contains("call %multi"),
        "a call-sized callee should not spend the budget:\n{dumped}"
    );
    assert_eq!(stats.skipped_caller_growth + stats.skipped_module_growth, 0);
}

#[test]
fn native_inliner_caps_growth_per_caller_not_per_module() {
    // Each inline grows its caller by 201 instructions.
    let body: String = (0..200)
        .map(|index| format!("        v{}.i32 = add v{index} 1.i32;\n", index + 1))
        .collect();
    let remaining_calls = |callers: usize, call_count: usize| {
        let mut source = format!(
            "target = \"evm-ethereum-london\"\n\nfunc private %grow(v0.i32) -> i32 {{\n    block0:\n{body}        return v200;\n}}\n"
        );
        let calls: String = (0..call_count)
            .map(|index| format!("        v{}.i32 = call %grow v{index};\n", index + 1))
            .collect();
        for caller in 0..callers {
            source.push_str(&format!(
                "\nfunc public %caller{caller}(v0.i32) -> i32 {{\n    block0:\n{calls}        return v{call_count};\n}}\n"
            ));
        }
        let mut parsed = sonatina_parser::parse_module(&source)
            .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
        let module = &mut parsed.module;
        let grow = find_func(module, "grow");
        module.ctx.set_inline_hint(grow, InlineHint::Inline);
        Inliner::new(Pipeline::native(OptLevel::O2).inliner_config).run(module);
        assert_module_verified(module);
        dump_module(module).matches("call %grow").count()
    };

    // 80,400 instructions in all: a module cap would leave the later
    // callers' calls.
    assert_eq!(remaining_calls(400, 1), 0);
    // One caller's 4,096-instruction cap affords 20 of its 32 calls.
    assert_eq!(remaining_calls(1, 32), 12);
}

#[test]
fn speed_inliner_has_no_module_growth_cap() {
    let mut source = String::from(
        r#"
target = "evm-ethereum-london"

func private %grow(v0.i1, v1.i32) -> i32 {
    block0:
        br v0 block1 block2;

    block1:
        v2.i32 = add v1 1.i32;
        v3.i32 = mul v2 3.i32;
        v4.i32 = xor v3 5.i32;
        v5.i32 = add v4 7.i32;
        v6.i32 = mul v5 9.i32;
        v7.i32 = xor v6 11.i32;
        return v7;

    block2:
        v8.i32 = sub v1 1.i32;
        v9.i32 = mul v8 13.i32;
        v10.i32 = xor v9 15.i32;
        v11.i32 = sub v10 17.i32;
        v12.i32 = mul v11 19.i32;
        v13.i32 = xor v12 21.i32;
        return v13;
}
"#,
    );
    // Each inline grows its caller by 12 instructions, 360 in all.
    for index in 0..30 {
        source.push_str(&format!(
            r#"
func public %caller{index}(v0.i1, v1.i32) -> i32 {{
    block0:
        v2.i32 = call %grow v0 v1;
        return v2;
}}
"#
        ));
    }
    let inline = |config: InlinerConfig| {
        let mut parsed = sonatina_parser::parse_module(&source)
            .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
        let module = &mut parsed.module;
        let grow = find_func(module, "grow");
        module.ctx.set_inline_hint(grow, InlineHint::Inline);
        let stats = Inliner::new(config).run(module);
        assert_module_verified(module);
        (dump_module(module).matches("call %grow").count(), stats)
    };

    let speed = Pipeline::speed().inliner_config;
    let (calls, stats) = inline(speed);
    assert_eq!(calls, 0);
    assert_eq!(
        stats.skipped_inlinee_size
            + stats.skipped_depth
            + stats.skipped_caller_growth
            + stats.skipped_module_growth,
        0
    );

    // A 256-instruction module cap would leave the later callers' calls.
    let (calls, _) = inline(InlinerConfig {
        max_total_growth: 256,
        ..speed
    });
    assert!(calls > 0);
}

#[test]
fn full_inliner_skips_recursive_scc_when_disabled() {
    let source = r#"
target = "evm-ethereum-london"

func private %self(v0.i1, v1.i32) -> i32 {
    block0:
        br v0 block1 block2;

    block1:
        return v1;

    block2:
        v2.i32 = call %self v0 v1;
        return v2;
}

func public %caller(v0.i1, v1.i32) -> i32 {
    block0:
        v2.i32 = call %self v0 v1;
        return v2;
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;

    let mut inliner = Inliner::new(InlinerConfig {
        enable_full_inliner: true,
        max_inlinee_blocks: 64,
        max_inlinee_insts: 256,
        inline_threshold: 1000,
        inline_threshold_cold: 1000,
        ..Default::default()
    });
    let stats = inliner.run(module);
    assert_module_verified(module);

    assert!(stats.skipped_recursive_scc > 0);
}

#[test]
fn full_inliner_allows_direct_self_recursion_when_enabled() {
    let source = r#"
target = "evm-ethereum-london"

func public %self(v0.i1, v1.i32) -> i32 {
    block0:
        br v0 block1 block2;

    block1:
        return v1;

    block2:
        v2.i32 = call %self v0 v1;
        return v2;
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;
    let before = dump_module(module);

    let mut inliner = Inliner::new(InlinerConfig {
        enable_full_inliner: true,
        allow_inline_recursive: true,
        max_inlinee_blocks: 64,
        max_inlinee_insts: 256,
        max_growth_per_caller: 64,
        max_total_growth: 64,
        max_inline_depth: 1,
        inline_threshold: 1000,
        inline_threshold_cold: 1000,
        ..Default::default()
    });
    let stats = inliner.run(module);
    assert_module_verified(module);

    assert_eq!(stats.full_calls_inlined, 1);
    assert_eq!(stats.skipped_recursive_scc, 0);
    assert_ne!(before, dump_module(module));
}

#[test]
fn full_inliner_uses_iteration_snapshot_for_recursive_self_calls() {
    let source = r#"
target = "evm-ethereum-london"

func public %self(v0.i1, v1.i1, v2.i32) -> i32 {
    block0:
        br v0 block1 block2;

    block1:
        v3.i32 = call %self v1 0.i1 v2;
        return v3;

    block2:
        v4.i32 = call %self 0.i1 v1 v2;
        return v4;
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;

    let mut cfg = full_only_inliner_test_config();
    cfg.allow_inline_recursive = true;
    cfg.max_inline_depth = 1;
    cfg.max_growth_per_caller = 12;
    cfg.max_total_growth = 64;

    let mut inliner = Inliner::new(cfg);
    let stats = inliner.run(module);
    assert_module_verified(module);

    let dumped = dump_module(module);
    assert_eq!(stats.full_calls_inlined, 2);
    assert_eq!(
        stats.full_insts_cloned, 12,
        "recursive self-call cloning should use the frozen iteration snapshot:\n{dumped}"
    );
    assert!(
        dumped.contains("call %self"),
        "depth cap should leave the next recursive generation in place:\n{dumped}"
    );
}

#[test]
fn full_inliner_alwaysinline_recursive_calls_expand_once_per_generation() {
    let source = r#"
target = "evm-ethereum-london"

func public %self(v0.i1, v1.i1, v2.i32) -> i32 {
    block0:
        br v0 block1 block2;

    block1:
        v3.i32 = call %self v1 0.i1 v2;
        return v3;

    block2:
        v4.i32 = call %self 0.i1 v1 v2;
        return v4;
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;
    let self_ref = find_func(module, "self");
    module.ctx.set_func_hints(self_ref, FuncHints::ALWAYSINLINE);

    let mut cfg = full_only_inliner_test_config();
    cfg.max_inlinee_blocks = 1;
    cfg.max_inlinee_insts = 1;
    cfg.max_growth_per_caller = 1;
    cfg.max_total_growth = 1;
    cfg.max_inline_depth = 1;
    cfg.inline_threshold = -1000;
    cfg.inline_threshold_cold = -1000;

    let mut inliner = Inliner::new(cfg);
    let stats = inliner.run(module);
    assert_module_verified(module);

    let dumped = dump_module(module);
    assert_eq!(stats.full_calls_inlined, 2);
    assert!(stats.skipped_recursive_guard > 0);
    assert!(
        dumped.contains("call %self"),
        "forced recursive inlining should stop after expanding the original generation:\n{dumped}"
    );
}

#[test]
fn full_inliner_honors_noinline_and_alwaysinline_hints() {
    let source = r#"
target = "evm-ethereum-london"

func private %forced(v0.i1, v1.i32) -> i32 {
    block0:
        br v0 block1 block2;

    block1:
        return v1;

    block2:
        v2.i32 = add v1 1.i32;
        return v2;
}

func private %blocked(v0.i1, v1.i32) -> i32 {
    block0:
        br v0 block1 block2;

    block1:
        return v1;

    block2:
        v2.i32 = add v1 2.i32;
        return v2;
}

func public %caller(v0.i1, v1.i32) -> i32 {
    block0:
        v2.i32 = call %forced v0 v1;
        v3.i32 = call %blocked v0 v2;
        return v3;
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;

    let forced = find_func(module, "forced");
    let blocked = find_func(module, "blocked");
    module.ctx.set_func_hints(forced, FuncHints::ALWAYSINLINE);
    module.ctx.set_func_hints(blocked, FuncHints::NOINLINE);

    let mut inliner = Inliner::new(InlinerConfig {
        enable_full_inliner: true,
        max_inlinee_blocks: 1,
        max_inlinee_insts: 1,
        max_growth_per_caller: 1,
        max_total_growth: 1,
        inline_threshold: -1000,
        inline_threshold_cold: -1000,
        ..Default::default()
    });
    let stats = inliner.run(module);
    assert_module_verified(module);

    let dumped = dump_module(module);
    assert!(
        !dumped.contains("call %forced"),
        "alwaysinline call should be inlined:\n{dumped}"
    );
    assert!(
        dumped.contains("call %blocked"),
        "noinline call should remain:\n{dumped}"
    );
    assert!(stats.full_calls_inlined > 0);
}

#[test]
fn cold_callees_inline_only_into_cold_callers() {
    let source = r#"
target = "evm-ethereum-london"

func cold private %id(v0.i32) -> i32 {
    block0:
        return v0;
}

func cold private %slow(v0.i1, v1.i32) -> i32 {
    block0:
        br v0 block1 block2;

    block1:
        return v1;

    block2:
        v2.i32 = add v1 1.i32;
        return v2;
}

func public %hot(v0.i1, v1.i32) -> i32 {
    block0:
        v2.i32 = call %id v1;
        v3.i32 = call %slow v0 v2;
        return v3;
}

func cold public %fail(v0.i1, v1.i32) -> i32 {
    block0:
        v2.i32 = call %id v1;
        v3.i32 = call %slow v0 v2;
        return v3;
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;

    let stats = Inliner::new(full_inliner_test_config()).run(module);
    assert_module_verified(module);

    let dump = |name| {
        let func_ref = find_func(module, name);
        module.func_store.view(func_ref, |func| {
            FuncWriter::new(func_ref, func).dump_string()
        })
    };
    let hot = dump("hot");
    assert!(
        hot.contains("call %id") && hot.contains("call %slow"),
        "cold callees should stay out of a caller that is not cold:\n{hot}"
    );
    let fail = dump("fail");
    assert!(
        !fail.contains("call"),
        "a cold caller should inline cold callees:\n{fail}"
    );
    assert!(stats.skipped_cold_callee > 0);
    assert!(stats.full_calls_inlined > 0);
}

#[test]
fn alwaysinline_overrides_cold_and_cold_overrides_inlinehint() {
    let source = r#"
target = "evm-ethereum-london"

func inline(always) cold private %forced(v0.i1, v1.i32) -> i32 {
    block0:
        br v0 block1 block2;

    block1:
        return v1;

    block2:
        v2.i32 = add v1 1.i32;
        return v2;
}

func inline cold private %hinted(v0.i1, v1.i32) -> i32 {
    block0:
        br v0 block1 block2;

    block1:
        return v1;

    block2:
        v2.i32 = sub v1 1.i32;
        return v2;
}

func public %caller(v0.i1, v1.i32) -> i32 {
    block0:
        v2.i32 = call %forced v0 v1;
        v3.i32 = call %hinted v0 v2;
        return v3;
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;

    let stats = Inliner::new(full_inliner_test_config()).run(module);
    assert_module_verified(module);

    let dumped = dump_module(module);
    assert!(
        !dumped.contains("call %forced"),
        "an alwaysinline cold callee should be inlined:\n{dumped}"
    );
    assert!(
        dumped.contains("call %hinted"),
        "an inline hint should not inline a cold callee:\n{dumped}"
    );
    assert!(stats.skipped_cold_callee > 0);
}

#[test]
fn full_inliner_keeps_outer_alwaysinline_callee_verifier_clean_after_nested_inline() {
    let source = r#"
target = "evm-ethereum-london"

func private %inner(v0.i1, v1.i32) -> i32 {
    block0:
        br v0 block1 block2;

    block1:
        return v1;

    block2:
        v2.i32 = add v1 1.i32;
        return v2;
}

func private %outer(v0.i1, v1.i32) -> i32 {
    block0:
        v2.i32 = call %inner v0 v1;
        return v2;
}

func public %caller(v0.i1, v1.i32) -> i32 {
    block0:
        v2.i32 = call %outer v0 v1;
        return v2;
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;

    let outer = find_func(module, "outer");
    module.ctx.set_func_hints(outer, FuncHints::ALWAYSINLINE);

    let mut inliner = Inliner::new(full_only_inliner_test_config());
    let stats = inliner.run(module);

    let report = verify_module(module, &VerifierConfig::default());
    assert!(!report.has_errors(), "{report}");

    let dumped = dump_module(module);
    assert!(
        !dumped.contains("call %outer"),
        "outer should remain eligible for forced inlining after its nested call is inlined:\n{dumped}"
    );
    assert!(
        stats.full_calls_inlined >= 2,
        "expected both nested and outer callsites to inline:\n{dumped}"
    );
}

#[test]
fn full_inliner_treats_inlinehint_as_strong_but_budgeted() {
    let source = r#"
target = "evm-ethereum-london"

func private %costly(v0.i1, v1.i32) -> i32 {
    block0:
        br v0 block1 block2;

    block1:
        return v1;

    block2:
        v2.i32 = add v1 1.i32;
        return v2;
}

func public %caller(v0.i1, v1.i32) -> i32 {
    block0:
        v2.i32 = call %costly v0 v1;
        v3.i32 = call %costly v0 v2;
        return v3;
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;
    let costly = find_func(module, "costly");

    let cfg = InlinerConfig {
        enable_full_inliner: true,
        max_single_use_caller_insts: 0,
        max_inlinee_blocks: 8,
        max_inlinee_insts: 32,
        max_growth_per_caller: 64,
        max_total_growth: 64,
        inline_threshold: 4,
        inline_threshold_cold: 4,
        call_overhead_bonus: 0,
        ..Default::default()
    };

    let mut baseline_inliner = Inliner::new(cfg);
    let baseline_stats = baseline_inliner.run(module);
    let baseline_dumped = dump_module(module);
    assert!(
        baseline_dumped.contains("call %costly"),
        "costly helper should not inline without an explicit hint:\n{baseline_dumped}"
    );
    assert_eq!(baseline_stats.full_calls_inlined, 0);

    module.ctx.set_inline_hint(costly, InlineHint::Inline);

    let mut hinted_inliner = Inliner::new(cfg);
    let hinted_stats = hinted_inliner.run(module);
    assert_module_verified(module);

    let hinted_dumped = dump_module(module);
    assert!(
        !hinted_dumped.contains("call %costly"),
        "inline hint should bypass heuristic cost:\n{hinted_dumped}"
    );
    assert!(hinted_stats.full_calls_inlined > 0);

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;
    let costly = find_func(module, "costly");
    module.ctx.set_inline_hint(costly, InlineHint::Inline);

    let mut budgeted_inliner = Inliner::new(InlinerConfig {
        enable_full_inliner: true,
        max_single_use_caller_insts: 0,
        max_inlinee_blocks: 8,
        max_inlinee_insts: 32,
        max_growth_per_caller: 1,
        max_total_growth: 64,
        inline_threshold: 4,
        inline_threshold_cold: 4,
        ..Default::default()
    });
    let budgeted_stats = budgeted_inliner.run(module);
    assert_module_verified(module);

    let budgeted_dumped = dump_module(module);
    assert!(
        budgeted_dumped.contains("call %costly"),
        "inline hint should still respect hard growth budgets:\n{budgeted_dumped}"
    );
    assert_eq!(budgeted_stats.full_calls_inlined, 0);
    assert!(budgeted_stats.skipped_caller_growth > 0);
}

#[test]
fn full_inliner_always_inlines_single_use_when_enabled() {
    let source = r#"
target = "evm-ethereum-london"

func private %once(v0.i1, v1.i32) -> i32 {
    block0:
        br v0 block1 block2;

    block1:
        return v1;

    block2:
        v2.i32 = add v1 7.i32;
        return v2;
}

func public %caller(v0.i1, v1.i32) -> i32 {
    block0:
        v2.i32 = call %once v0 v1;
        return v2;
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;

    let mut cfg = full_only_inliner_test_config();
    cfg.inline_threshold = -1000;
    cfg.inline_threshold_cold = -1000;

    let mut inliner = Inliner::new(cfg);
    let stats = inliner.run(module);
    assert_module_verified(module);

    let dumped = dump_module(module);
    assert!(
        !dumped.contains("call %once"),
        "single-use callee should inline even with strict thresholds:\n{dumped}"
    );
    assert!(stats.full_calls_inlined > 0);
}

#[test]
fn large_loop_nest_in_a_loop_uses_normal_inline_limits() {
    let source = r#"
target = "evm-ethereum-london"
func private %nest(v0.i32) -> i32 {
block0:
    jump block1;
block1:
    v1.i32 = phi (v0 block0) (v3 block3);
    jump block2;
block2:
    v2.i32 = phi (v1 block1) (v3 block2);
    v3.i32 = add v2 1.i32;
    v4.i1 = lt v3 4.i32;
    br v4 block2 block3;
block3:
    v5.i1 = lt v3 8.i32;
    br v5 block1 block4;
block4:
    return v3;
}

func public %caller(v0.i32) -> i32 {
block0:
    jump block1;
block1:
    v1.i32 = phi (v0 block0) (v2 block1);
    v2.i32 = call %nest v1;
    v3.i1 = lt v2 16.i32;
    br v3 block1 block2;
block2:
    return v2;
}
"#;
    let run = |text: &str, cap| {
        let mut module = sonatina_parser::parse_module(text).unwrap().module;
        let cfg = InlinerConfig {
            max_inlinee_insts: cap,
            ..full_only_inliner_test_config()
        };
        let stats = Inliner::new(cfg).run(&mut module);
        assert_module_verified(&module);
        stats.full_calls_inlined
    };
    assert_eq!(run(source, 1), 0);
    assert_eq!(run(source, 0), 1);
    assert_eq!(run(source, 32), 1);
    assert_eq!(
        run(
            &source.replace("func private", "func inline(always) private"),
            1
        ),
        1
    );
    // A plain inline hint still needs the single-use removal credit to
    // fit the caller's growth budget.
    let hinted = source.replace("func private", "func inline private");
    let mut module = sonatina_parser::parse_module(&hinted).unwrap().module;
    let cfg = InlinerConfig {
        max_inlinee_insts: 1,
        max_growth_per_caller: 1,
        ..full_only_inliner_test_config()
    };
    let stats = Inliner::new(cfg).run(&mut module);
    assert_module_verified(&module);
    assert_eq!(stats.full_calls_inlined, 1);

    let helper = source.split_once("func public").unwrap().0;
    let straight_line = format!(
        "{helper}func public %caller(v0.i32) -> i32 {{
block0:
    v1.i32 = call %nest v0;
    return v1;
}}"
    );
    assert_eq!(run(&straight_line, 1), 1);
    // Without the inner backedge the helper still has a loop.
    assert_eq!(
        run(
            &source
                .replace("br v4 block2 block3;", "jump block3;")
                .replace(" (v3 block2)", ""),
            1
        ),
        1
    );
}

#[test]
fn single_use_in_an_unroll_hinted_loop_accounts_for_duplication() {
    use sonatina_ir::LoopUnrollHint::{Always, Auto, Never};

    // %once has 12 instructions. One copy plus the caller fits in 23,
    // while two copies of %once alone need 24.
    let source = r#"
target = "evm-ethereum-london"
func private %once(v0.i1, v1.i32) -> i32 {
block0:
    br v0 block1 block2;
block1:
    return v1;
block2:
    v2.i32 = add v1 2.i32;
    v3.i32 = mul v2 3.i32;
    v4.i32 = add v3 4.i32;
    v5.i32 = mul v4 5.i32;
    v6.i32 = add v5 6.i32;
    v7.i32 = mul v6 7.i32;
    v8.i32 = add v7 8.i32;
    v9.i32 = mul v8 9.i32;
    v10.i32 = add v9 10.i32;
    return v10;
}

func public %caller(v0.i1) -> i32 {
block0:
    jump block1;
block1:
    v1.i32 = phi (0.i32 block0) (v4 block3);
    jump block2;
block2:
    v2.i32 = phi (v1 block1) (v3 block2);
    v3.i32 = call %once v0 v2;
    br v0 block3 block2;
block3:
    v4.i32 = add v1 1.i32;
    v5.i1 = lt v4 3.i32;
    br v5 block1 block4;
block4:
    return v3;
}
"#;

    let run = |outer, inner, cfg| {
        let mut module = sonatina_parser::parse_module(source).unwrap().module;
        let caller = find_func(&module, "caller");
        module.func_store.modify(caller, |func| {
            let blocks: Vec<_> = func.layout.iter_block().collect();
            func.set_loop_unroll_hint(blocks[1], outer);
            func.set_loop_unroll_hint(blocks[2], inner);
        });
        let stats = Inliner::new(cfg).run(&mut module);
        assert_module_verified(&module);
        stats
    };

    for (outer, inner, cap, expected) in [
        (Auto, Auto, 23, 1),
        (Auto, Never, 23, 1),
        (Auto, Always, 23, 0),
        (Always, Never, 23, 0),
        (Always, Auto, 24, 1),
    ] {
        let mut cfg = full_only_inliner_test_config();
        cfg.max_single_use_caller_insts = cap;
        cfg.max_inlinee_insts = 1;
        let stats = run(outer, inner, cfg);
        assert_eq!(
            stats.full_calls_inlined, expected,
            "{outer:?} {inner:?}, cap {cap}"
        );
    }

    // The normal path can still inline but must pay the full growth.
    let config = || InlinerConfig {
        max_single_use_caller_insts: 23,
        ..full_only_inliner_test_config()
    };
    assert_eq!(run(Always, Auto, config()).full_calls_inlined, 1);
    let mut cfg = config();
    cfg.max_growth_per_caller = 1;
    assert!(run(Always, Auto, cfg).skipped_caller_growth > 0);
    let mut cfg = config();
    cfg.max_total_growth = 1;
    assert!(run(Always, Auto, cfg).skipped_module_growth > 0);
}

#[test]
fn unroll_budget_also_limits_single_block_splicing() {
    use sonatina_ir::LoopUnrollHint::{Always, Auto};

    let source = r#"
target = "evm-ethereum-london"
type @pair = {i32, i32};
func private %once(v0.i32) -> i32 {
block0:
    v1.@pair = agg.make @pair v0 1.i32;
    v2.i32 = extract_value v1 0.i8;
    return v2;
}

func public %caller(v0.i32) -> i32 {
block0:
    jump block1;
block1:
    v1.i32 = phi (v0 block0) (v2 block1);
    v2.i32 = call %once v1;
    v3.i1 = lt v2 128.i32;
    br v3 block1 block2;
block2:
    return v2;
}
"#;
    // The two-field pack costs two instructions. Splicing counts three
    // with the extract. The unroll check also counts the return.
    for (hint, cap, splice_limit, forced, expected) in [
        (Auto, 7, 1, false, 1),
        (Always, 0, 1, false, 0),
        (Always, 7, 1, false, 0),
        (Always, 8, 1, false, 1),
        (Always, 7, 3, false, 1),
        (Always, 7, 1, true, 1),
    ] {
        let mut module = sonatina_parser::parse_module(source).unwrap().module;
        if forced {
            module
                .ctx
                .set_func_hints(find_func(&module, "once"), FuncHints::ALWAYSINLINE);
        }
        let caller = find_func(&module, "caller");
        module.func_store.modify(caller, |func| {
            let header = func.layout.iter_block().nth(1).unwrap();
            func.set_loop_unroll_hint(header, hint);
        });
        let cfg = InlinerConfig {
            enable_single_block_splice: true,
            max_single_use_caller_insts: cap,
            splice_max_insts: splice_limit,
            ..full_only_inliner_test_config()
        };
        let stats = Inliner::new(cfg).run(&mut module);
        assert_module_verified(&module);
        // Declining the fast path still permits an ordinary full inline.
        assert_eq!(stats.full_calls_inlined, 1 - expected);
        assert_eq!(
            stats.calls_spliced, expected,
            "{hint:?}, cap {cap}, limit {splice_limit}, forced {forced}"
        );
    }
}

#[test]
fn full_inliner_single_use_multi_block_respects_caller_size_cap() {
    let source = r#"
target = "evm-ethereum-london"

func private %once(v0.i1, v1.i32) -> i32 {
    block0:
        br v0 block1 block2;

    block1:
        return v1;

    block2:
        v2.i32 = add v1 7.i32;
        return v2;
}

func public %caller(v0.i1, v1.i32) -> i32 {
    block0:
        v2.i32 = call %once v0 v1;
        return v2;
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;

    let mut cfg = full_only_inliner_test_config();
    cfg.max_single_use_caller_insts = 1;
    cfg.max_inlinee_blocks = 1;
    cfg.max_inlinee_insts = 1;
    cfg.max_growth_per_caller = 1;
    cfg.max_total_growth = 1;
    cfg.inline_threshold = -1000;
    cfg.inline_threshold_cold = -1000;

    let mut inliner = Inliner::new(cfg);
    let stats = inliner.run(module);
    assert_module_verified(module);

    let dumped = dump_module(module);
    assert!(
        dumped.contains("call %once"),
        "single-use multi-block callee should respect the caller size cap:\n{dumped}"
    );
    assert_eq!(stats.full_calls_inlined, 0);
    // Not inlined as a single use, the callee is over the size caps.
    assert!(stats.skipped_inlinee_size > 0);
}

/// A multi-block `%helper` whose one call is in a forced `%wrapper`, which
/// `callers` public functions `%c0`, `%c1`, ... call.
fn forced_wrapper_module(callers: usize) -> String {
    let callers: String = (0..callers)
        .map(|i| {
            format!(
                r#"
func public %c{i}(v0.i1, v1.i32) -> i32 {{
    block0:
        v2.i32 = call %wrapper v0 v1;
        return v2;
}}
"#
            )
        })
        .collect();
    format!(
        r#"
target = "evm-ethereum-london"

func private %helper(v0.i1, v1.i32) -> i32 {{
    block0:
        br v0 block1 block2;

    block1:
        v2.i32 = mul v1 3.i32;
        return v2;

    block2:
        v3.i32 = add v1 7.i32;
        return v3;
}}

func inline(always) private %wrapper(v0.i1, v1.i32) -> i32 {{
    block0:
        v2.i32 = call %helper v0 v1;
        return v2;
}}
{callers}"#
    )
}

/// Caps and thresholds that no ordinary inline of `%helper` meets.
fn helper_over_caps_config() -> InlinerConfig {
    InlinerConfig {
        max_inlinee_blocks: 1,
        inline_threshold: -1000,
        inline_threshold_cold: -1000,
        ..full_only_inliner_test_config()
    }
}

#[test]
fn full_inliner_single_use_in_forced_caller_is_not_removable() {
    let mut parsed = sonatina_parser::parse_module(&forced_wrapper_module(3))
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;

    Inliner::new(helper_over_caps_config()).run(module);
    assert_module_verified(module);

    let dumped = dump_module(module);
    for name in ["c0", "c1", "c2"] {
        let func_ref = find_func(module, name);
        let caller = module.func_store.view(func_ref, |func| {
            FuncWriter::new(func_ref, func).dump_string()
        });
        assert!(
            caller.contains("call %helper"),
            "%helper over the caps should stay a call in each of %wrapper's callers:\n{dumped}"
        );
    }
}

#[test]
fn full_inliner_single_use_inlines_after_its_forced_caller() {
    let mut parsed = sonatina_parser::parse_module(&forced_wrapper_module(1))
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;

    let mut pipeline = Pipeline::new();
    pipeline.inliner_config = helper_over_caps_config();
    pipeline
        .add_step(Step::Inline)
        .add_step(Step::DeadFuncElim)
        .add_step(Step::Inline);
    pipeline.run(module);
    assert_module_verified(module);

    let dumped = dump_module(module);
    assert!(
        !dumped.contains("call %wrapper") && !dumped.contains("call %helper"),
        "%helper should inline as a single use once %wrapper is inlined and removed:\n{dumped}"
    );
}

#[test]
fn full_inliner_multi_use_keeps_non_tiny_callee() {
    let source = r#"
target = "evm-ethereum-london"

func private %multi(v0.i1, v1.i32) -> i32 {
    block0:
        br v0 block1 block2;

    block1:
        return v1;

    block2:
        v2.i32 = add v1 1.i32;
        v3.i32 = add v2 1.i32;
        v4.i32 = add v3 1.i32;
        v5.i32 = add v4 1.i32;
        v6.i32 = add v5 1.i32;
        v7.i32 = add v6 1.i32;
        v8.i32 = add v7 1.i32;
        v9.i32 = add v8 1.i32;
        v10.i32 = add v9 1.i32;
        v11.i32 = add v10 1.i32;
        return v11;
}

func public %caller(v0.i1, v1.i32, v2.i32) -> i32 {
    block0:
        v3.i32 = call %multi v0 v1;
        v4.i32 = call %multi v0 v2;
        v5.i32 = add v3 v4;
        return v5;
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;

    let mut cfg = full_only_inliner_test_config();
    cfg.inline_threshold = 8;
    cfg.inline_threshold_cold = 4;

    let mut inliner = Inliner::new(cfg);
    let stats = inliner.run(module);
    assert_module_verified(module);

    let dumped = dump_module(module);
    assert!(
        dumped.contains("call %multi"),
        "multi-use non-tiny callee should remain:\n{dumped}"
    );
    assert_eq!(stats.full_calls_inlined, 0);
    assert!(stats.skipped_cost > 0);
}

#[test]
fn full_inliner_multi_block_multi_use_can_inline_with_loose_score() {
    let source = r#"
target = "evm-ethereum-london"

func private %multi(v0.i1, v1.i32) -> i32 {
    block0:
        br v0 block1 block2;

    block1:
        return v1;

    block2:
        v2.i32 = add v1 1.i32;
        return v2;
}

func public %caller(v0.i1, v1.i32, v2.i32) -> i32 {
    block0:
        v3.i32 = call %multi v0 v1;
        v4.i32 = call %multi v0 v2;
        v5.i32 = add v3 v4;
        return v5;
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;

    let mut cfg = full_only_inliner_test_config();
    cfg.inline_threshold_cold = 1000;

    let mut inliner = Inliner::new(cfg);
    let stats = inliner.run(module);
    assert_module_verified(module);

    let dumped = dump_module(module);
    assert!(
        !dumped.contains("call %multi"),
        "loose score settings should allow multi-use multi-block inline:\n{dumped}"
    );
    assert!(stats.full_calls_inlined >= 2);
}

#[test]
fn full_inliner_multi_use_allows_tiny_leaf_callee() {
    let source = r#"
target = "evm-ethereum-london"

func private %tiny(v0.i32) -> i32 {
    block0:
        v1.i32 = add v0 1.i32;
        return v1;
}

func public %caller(v0.i32, v1.i32) -> i32 {
    block0:
        v2.i32 = call %tiny v0;
        v3.i32 = call %tiny v1;
        v4.i32 = add v2 v3;
        return v4;
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;

    let mut inliner = Inliner::new(full_only_inliner_test_config());
    let stats = inliner.run(module);
    assert_module_verified(module);

    let dumped = dump_module(module);
    assert!(
        !dumped.contains("call %tiny"),
        "tiny multi-use callee should inline:\n{dumped}"
    );
    assert!(stats.full_calls_inlined >= 2);
}

#[test]
fn checked_offset_specialization_keeps_dynamic_guards_and_growth_limits() {
    // The two overflow edges fold with a known offset. The two calldata
    // checks must stay. A second call with an unknown offset keeps the body.
    let source = r#"
target = "evm-ethereum-london"

func private %end(v0.i256, v1.i256) -> i256 {
    block0:
        (v2.i256, v3.i1) = uaddo v1 32.i256;
        br v3 block6 block1;
    block1:
        v4.i1 = eq v0 v2;
        br v4 block2 block4;
    block2:
        (v5.i256, v6.i1) = uaddo v2 64.i256;
        br v6 block6 block3;
    block3:
        v7.i256 = evm_calldata_load v5;
        v8.i1 = is_zero v7;
        br v8 block5 block7;
    block4:
        evm_revert 0.i256 0.i256;
    block5:
        return v5;
    block6:
        evm_revert 0.i256 32.i256;
    block7:
        evm_revert 0.i256 0.i256;
}

func public %caller(v0.i256, v1.i256) -> i256 {
    block0:
        v2.i256 = call %end v0 100.i256;
        v3.i256 = call %end v0 v1;
        v4.i256 = add v2 v3;
        return v4;
}
"#;
    let config = InlinerConfig {
        max_inlinee_blocks: 6,
        max_single_use_caller_insts: 0,
        ..Pipeline::speed().inliner_config
    };
    let run = |input: &str, config| {
        let mut parsed = sonatina_parser::parse_module(input).unwrap();
        let stats = Inliner::new(config).run(&mut parsed.module);
        assert_module_verified(&parsed.module);
        (dump_module(&parsed.module), stats)
    };
    let (dump, stats) = run(source, config);
    assert_eq!(stats.full_calls_inlined, 1, "{dump}");
    assert_eq!(dump.matches("call %end").count(), 1);
    assert_eq!(dump.matches("evm_calldata_load").count(), 2);
    // The raw block cap still applies when the small-helper cap is looser.
    // A callee that already fits the raw cap can also expose a constant.
    for settings in [
        InlinerConfig {
            small_function_block_limit: 0,
            ..config
        },
        InlinerConfig {
            max_inlinee_blocks: 8,
            inline_threshold: -1000,
            ..config
        },
    ] {
        assert_eq!(run(source, settings).1.full_calls_inlined, 1);
    }
    for (from, to) in [
        ("return v5;", "return v7;"),
        ("return v5;", "return 196.i256;"),
        ("add v2 v3", "add v1 v3"),
        ("return v4;", "evm_revert 0.i256 0.i256;"),
    ] {
        assert_eq!(
            run(&source.replace(from, to), config).1.full_calls_inlined,
            0,
            "{to}"
        );
    }

    // Inlining a read into the helper first consumes one level of depth.
    let nested = source
        .replace("evm_calldata_load v5", "call %read v5")
        .replace(
            "func private %end",
            r#"func private %read(v0.i256) -> i256 {
    block0:
        v1.i256 = evm_calldata_load v0;
        return v1;
}

func private %end"#,
        );
    let nested_config = InlinerConfig {
        enable_single_block_splice: false,
        max_inline_depth: 1,
        ..config
    };
    let (shallow, stats) = run(&nested, nested_config);
    assert!(stats.skipped_depth > 0, "{shallow}");
    assert_eq!(shallow.matches("call %end").count(), 2);
    let (deep, _) = run(
        &nested,
        InlinerConfig {
            max_inline_depth: 2,
            ..nested_config
        },
    );
    assert_eq!(deep.matches("call %end").count(), 1, "{deep}");

    // A constant argument returned through unchanged guards saves no work.
    let unchanged = source
        .replace("uaddo v1", "uaddo v0")
        .replace("return v5;", "return v1;");
    let size = InlinerConfig {
        max_single_use_caller_insts: 0,
        inline_threshold: -1000,
        ..Pipeline::size().inliner_config
    };
    assert_eq!(run(source, size).1.full_calls_inlined, 1);
    assert_eq!(run(&unchanged, size).1.full_calls_inlined, 0);

    // Without specialization the raw block cap rejects both calls first.
    let disabled = InlinerConfig {
        small_function_inst_limit: 0,
        max_growth_per_caller: 1,
        ..config
    };
    let (_, stats) = run(source, disabled);
    assert!(stats.skipped_inlinee_size >= 2);
    assert_eq!(stats.skipped_caller_growth, 0);

    for config in [
        InlinerConfig {
            max_inlinee_insts: 0,
            ..config
        },
        InlinerConfig {
            max_inlinee_insts: 8,
            ..config
        },
        InlinerConfig {
            max_growth_per_caller: 1,
            ..config
        },
        InlinerConfig {
            max_total_growth: 1,
            ..config
        },
        InlinerConfig {
            max_inlinee_blocks: 3,
            small_function_block_limit: 6,
            ..config
        },
    ] {
        assert_eq!(run(source, config).1.full_calls_inlined, 0);
    }
}

/// A small bounds-checked read, called twice from `%caller`'s `BODY`.
const BOUNDED_READ: &str = r#"
target = "evm-ethereum-london"

func private %at(v0.i256, v1.i256, v2.i256) -> i8 {
    block0:
        v3.i1 = lt v2 v1;
        br v3 block1 block2;

    block1:
        v4.i256 = add v0 v2;
        v5.i256 = mload v4 i256;
        v6.i256 = shr 248.i256 v5;
        v7.i8 = trunc v6 i8;
        return v7;

    block2:
        evm_revert 0.i256 0.i256;
}

func public %caller(v0.i256, v1.i256, v2.i256) -> i256 {
BODY
}
"#;

const LOOP_BODY: &str = "    block0:
        jump block1;

    block1:
        v3.i256 = phi (0.i256 block0) (v8 block1);
        v4.i8 = call %at v0 v1 v3;
        v5.i256 = add v3 1.i256;
        v6.i8 = call %at v0 v1 v5;
        v7.i8 = add v4 v6;
        v8.i256 = add v3 2.i256;
        v9.i1 = lt v8 v2;
        br v9 block1 block2;

    block2:
        v10.i256 = zext v7 i256;
        return v10;";

const STRAIGHT_BODY: &str = "    block0:
        v3.i8 = call %at v0 v1 v2;
        v4.i256 = add v2 1.i256;
        v5.i8 = call %at v0 v1 v4;
        v6.i8 = add v3 v5;
        v7.i256 = zext v6 i256;
        return v7;";

/// A one-block `%at` of 14 instructions, for `LOOP_BODY` and
/// `STRAIGHT_BODY`: its second call site charges 9 for the copy.
const MIXED_READ: &str = r#"
target = "evm-ethereum-london"

func private %at(v0.i256, v1.i256, v2.i256) -> i8 {
    block0:
        v3.i256 = add v0 v2;
        v4.i256 = mul v3 v1;
        v5.i256 = xor v4 v3;
        v6.i256 = add v5 v4;
        v7.i256 = mul v6 v5;
        v8.i256 = xor v7 v6;
        v9.i256 = add v8 v7;
        v10.i256 = mul v9 v8;
        v11.i256 = xor v10 v9;
        v12.i256 = add v11 v10;
        v13.i256 = mul v12 v11;
        v14.i256 = xor v13 v12;
        v15.i8 = trunc v14 i8;
        return v15;
}

func public %caller(v0.i256, v1.i256, v2.i256) -> i256 {
BODY
}
"#;

#[test]
fn native_inliner_sizes_multi_limb_casts_as_free() {
    // A six-limb modular doubling as multi-limb arithmetic lowers: each limb
    // widens, adds the carry in, narrows and shifts the carry out, and the
    // modulus is subtracted the same way. Half its instructions are casts.
    let mut insts = Vec::new();
    let push = |insts: &mut Vec<String>, ty: &str, inst: String| {
        let value = format!("v{}", insts.len() + 6);
        insts.push(format!("        {value}.{ty} = {inst};\n"));
        value
    };
    let (mut sums, mut carry) = (Vec::new(), None);
    for limb in 0..6 {
        let wide = push(&mut insts, "i128", format!("zext v{limb} i128"));
        let mut sum = push(&mut insts, "i128", format!("add {wide} {wide}"));
        if let Some(carry) = carry {
            let carry = push(&mut insts, "i128", format!("zext {carry} i128"));
            sum = push(&mut insts, "i128", format!("add {sum} {carry}"));
        }
        sums.push(push(&mut insts, "i64", format!("trunc {sum} i64")));
        let high = push(&mut insts, "i128", format!("shr 64.i128 {sum}"));
        carry = Some(push(&mut insts, "i64", format!("trunc {high} i64")));
    }
    let (mut differences, mut borrow) = (Vec::new(), None);
    for (limb, sum) in sums.iter().enumerate() {
        let wide = push(&mut insts, "i128", format!("zext {sum} i128"));
        let modulus = 1000 + limb;
        let mut difference = push(&mut insts, "i128", format!("sub {wide} {modulus}.i128"));
        if let Some(borrow) = borrow {
            let borrow = push(&mut insts, "i128", format!("zext {borrow} i128"));
            difference = push(&mut insts, "i128", format!("sub {difference} {borrow}"));
        }
        differences.push(push(&mut insts, "i64", format!("trunc {difference} i64")));
        let high = push(&mut insts, "i128", format!("shr 127.i128 {difference}"));
        borrow = Some(push(&mut insts, "i64", format!("trunc {high} i64")));
    }
    let borrow = borrow.unwrap();
    let keep = push(&mut insts, "i1", format!("eq {borrow} 1.i64"));
    let mut fold = None;
    for (sum, difference) in sums.iter().zip(&differences) {
        let limb = push(
            &mut insts,
            "i64",
            format!("select {keep} {sum} {difference}"),
        );
        fold = Some(match fold {
            Some(fold) => push(&mut insts, "i64", format!("xor {fold} {limb}")),
            None => limb,
        });
    }
    let (body, fold) = (insts.concat(), fold.unwrap());
    let source = |target| {
        format!(
            r#"
target = "{target}"

func private %double(v0.i64, v1.i64, v2.i64, v3.i64, v4.i64, v5.i64) -> i64 {{
    block0:
{body}        return {fold};
}}

func public %caller(v0.i64, v1.i64, v2.i64, v3.i64, v4.i64, v5.i64) -> i64 {{
    block0:
        v6.i64 = call %double v0 v1 v2 v3 v4 v5;
        v7.i64 = call %double v6 v1 v2 v3 v4 v5;
        return v7;
}}
"#
        )
    };
    let inline = |target, config| {
        let mut parsed = sonatina_parser::parse_module(&source(target))
            .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
        Inliner::new(config).run(&mut parsed.module);
        assert_module_verified(&parsed.module);
        dump_module(&parsed.module).matches("call %double").count()
    };

    let native = Pipeline::native(OptLevel::O2).inliner_config;
    // wasm32 too lowers these casts to nothing.
    for target in ["x86_64-unknown-native", "wasm32-unknown-native"] {
        assert_eq!(inline(target, native), 0, "{target}");
    }
    // Counting its casts, the cost model keeps both calls.
    assert_eq!(
        inline(
            "x86_64-unknown-native",
            InlinerConfig {
                free_casts: false,
                ..native
            }
        ),
        2
    );
    // The EVM configs count every cast.
    for pipeline in [
        Pipeline::speed(),
        Pipeline::size(),
        Pipeline::native(OptLevel::Os),
    ] {
        assert!(!pipeline.inliner_config.free_casts);
    }
}

/// The calls left after the native inliner runs on a module for `target`
/// whose `%caller` makes `call_count` chained calls to `%casts`, a function
/// of one `ty` that runs `insts` and returns the last one's result.
fn native_calls_left(target: &str, ty: &str, insts: &[String], call_count: usize) -> usize {
    let body: String = insts
        .iter()
        .map(|inst| format!("        {inst};\n"))
        .collect();
    let result = insts
        .last()
        .and_then(|inst| inst.split('.').next())
        .unwrap();
    let calls: String = (0..call_count)
        .map(|index| format!("        v{}.{ty} = call %casts v{index};\n", index + 1))
        .collect();
    let source = format!(
        r#"
target = "{target}"

func private %casts(v0.{ty}) -> {ty} {{
    block0:
{body}        return {result};
}}

func public %caller(v0.{ty}) -> {ty} {{
    block0:
{calls}        return v{call_count};
}}
"#
    );
    let mut parsed = sonatina_parser::parse_module(&source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    Inliner::new(Pipeline::native(OptLevel::O2).inliner_config).run(&mut parsed.module);
    assert_module_verified(&parsed.module);
    dump_module(&parsed.module).matches("call %casts").count()
}

#[test]
fn native_inliner_sizes_casts_that_lower_to_code() {
    // Each round goes through memory and back and sign- and zero-extends to
    // i256, four casts that lower to code, and truncates twice, which does
    // not: 160 instructions, over the 128-instruction cap.
    let insts: Vec<_> = (0..40)
        .flat_map(|round| {
            let [from, bytes, word, low, signed, high, to] =
                [0, 1, 2, 3, 4, 5, 6].map(|index| 6 * round + index);
            [
                format!("v{bytes}.[i8; 32] = bitcast v{from} [i8; 32]"),
                format!("v{word}.i256 = bitcast v{bytes} i256"),
                format!("v{low}.i64 = trunc v{word} i64"),
                format!("v{signed}.i256 = sext v{low} i256"),
                format!("v{high}.i64 = trunc v{signed} i64"),
                format!("v{to}.i256 = zext v{high} i256"),
            ]
        })
        .collect();
    assert_eq!(
        native_calls_left("x86_64-unknown-native", "i256", &insts, 2),
        2
    );
}

#[test]
fn native_inliner_sizes_casts_for_the_target() {
    // An address's round trip through an i64, 140 casts: nothing on a
    // 64-bit target, a bounds check and an extension on wasm32.
    let insts: Vec<_> = (0..70)
        .flat_map(|round| {
            let [from, pointer, to] = [0, 1, 2].map(|index| 2 * round + index);
            [
                format!("v{pointer}.*i8 = int_to_ptr v{from} *i8"),
                format!("v{to}.i64 = ptr_to_int v{pointer} i64"),
            ]
        })
        .collect();
    assert_eq!(
        native_calls_left("x86_64-unknown-native", "i64", &insts, 2),
        0
    );
    assert_eq!(
        native_calls_left("wasm32-unknown-native", "i64", &insts, 2),
        2
    );
}

#[test]
fn native_inliner_charges_free_casts_to_growth() {
    // 1,000 casts that lower to nothing: one instruction to the size caps
    // and the cost model, 1,001 to the caller's growth budget, of which
    // 4,096 affords four.
    let insts: Vec<_> = (0..500)
        .flat_map(|round| {
            let [from, wide, to] = [0, 1, 2].map(|index| 2 * round + index);
            [
                format!("v{wide}.i128 = zext v{from} i128"),
                format!("v{to}.i64 = trunc v{wide} i64"),
            ]
        })
        .collect();
    assert_eq!(
        native_calls_left("x86_64-unknown-native", "i64", &insts, 8),
        4
    );
}

#[test]
fn full_inliner_credits_call_overhead_per_loop_iteration() {
    for (body, scale, inlined) in [
        (LOOP_BODY, 0, false),
        (LOOP_BODY, 1, true),
        (STRAIGHT_BODY, 1, false),
    ] {
        let source = BOUNDED_READ.replace("BODY", body);
        let mut parsed = sonatina_parser::parse_module(&source)
            .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
        let module = &mut parsed.module;

        let mut cfg = full_only_inliner_test_config();
        cfg.inline_threshold = 8;
        cfg.inline_threshold_cold = 4;
        cfg.loop_call_overhead_scale = scale;
        Inliner::new(cfg).run(module);
        assert_module_verified(module);

        let dumped = dump_module(module);
        assert_eq!(
            !dumped.contains("call %at"),
            inlined,
            "scale {scale}:\n{dumped}"
        );
    }
}

#[test]
fn full_inliner_skips_multi_use_penalty_in_loops() {
    for (body, skip, inlined) in [
        (LOOP_BODY, false, false),
        (LOOP_BODY, true, true),
        (STRAIGHT_BODY, true, false),
    ] {
        let source = MIXED_READ.replace("BODY", body);
        let mut parsed = sonatina_parser::parse_module(&source)
            .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
        let module = &mut parsed.module;

        let mut cfg = full_only_inliner_test_config();
        cfg.inline_threshold = 8;
        cfg.inline_threshold_cold = 4;
        cfg.loop_calls_skip_multi_use_penalty = skip;
        let stats = Inliner::new(cfg).run(module);
        assert_module_verified(module);

        let dumped = dump_module(module);
        assert_eq!(
            !dumped.contains("call %at"),
            inlined,
            "skip {skip}:\n{dumped}"
        );
        assert_eq!(stats.skipped_cost > 0, !inlined, "skip {skip}:\n{dumped}");
    }
}

#[test]
fn full_inliner_multi_use_object_helper_can_inline_by_cost() {
    let source = r#"
target = "evm-ethereum-london"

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

func private %caller(v0.objref<@triple>, v1.i256, v2.i256, v3.i256, v4.i256, v5.i256, v6.i256) {
    block0:
        call %write v0 v1 v2 v3;
        call %write v0 v4 v5 v6;
        return;
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;

    let mut inliner = Inliner::new(object_aware_full_inliner_test_config());
    let stats = inliner.run(module);
    assert_module_verified(module);

    let dumped = dump_module(module);
    assert!(
        !dumped.contains("call %write"),
        "object helper should inline when object bonuses make it profitable:\n{dumped}"
    );
    assert!(stats.full_calls_inlined >= 2);
}

#[test]
fn full_inliner_multi_use_non_object_helper_still_uses_cost_model() {
    let source = r#"
target = "evm-ethereum-london"

func private %calc(v0.i256, v1.i256, v2.i256) -> i256 {
    block0:
        v3.i256 = add v0 v1;
        v4.i256 = mul v3 v2;
        v5.i256 = sub v4 1.i256;
        v6.i256 = add v5 v1;
        v7.i256 = xor v6 v0;
        v8.i256 = add v7 v2;
        return v8;
}

func public %caller(v0.i256, v1.i256, v2.i256, v3.i256, v4.i256, v5.i256) -> i256 {
    block0:
        v6.i256 = call %calc v0 v1 v2;
        v7.i256 = call %calc v3 v4 v5;
        v8.i256 = add v6 v7;
        return v8;
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;

    let mut inliner = Inliner::new(object_aware_full_inliner_test_config());
    let stats = inliner.run(module);
    assert_module_verified(module);

    let dumped = dump_module(module);
    assert!(
        dumped.contains("call %calc"),
        "non-object helper should stay outlined when costed above threshold:\n{dumped}"
    );
    assert_eq!(stats.full_calls_inlined, 0);
    assert!(stats.skipped_cost > 0);
}

#[test]
fn full_inliner_growth_budget_limits_widely_shared_helpers() {
    let source = r#"
target = "evm-ethereum-london"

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

func private %caller(v0.objref<@triple>, v1.i256, v2.i256, v3.i256) {
    block0:
        call %write v0 v1 v2 v3;
        call %write v0 v1 v2 v3;
        call %write v0 v1 v2 v3;
        call %write v0 v1 v2 v3;
        call %write v0 v1 v2 v3;
        return;
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;

    let mut cfg = object_aware_full_inliner_test_config();
    cfg.max_total_growth = 1;
    let mut inliner = Inliner::new(cfg);
    let stats = inliner.run(module);
    assert_module_verified(module);

    let dumped = dump_module(module);
    assert!(
        dumped.contains("call %write"),
        "widely shared helper should stay outlined once the global growth budget trips:\n{dumped}"
    );
    assert_eq!(stats.full_calls_inlined, 0);
    assert!(stats.skipped_module_growth > 0);
}

#[test]
fn full_inliner_growth_cap_blocks_full_flattening() {
    let source = r#"
target = "evm-ethereum-london"

func public %caller(v0.i1, v1.i32) -> i32 {
    block0:
        v2.i32 = call %mid v0 v1;
        return v2;
}

func private %mid(v0.i1, v1.i32) -> i32 {
    block0:
        v2.i32 = call %leaf v0 v1;
        jump block1;

    block1:
        return v2;
}

func private %leaf(v0.i1, v1.i32) -> i32 {
    block0:
        br v0 block1 block2;

    block1:
        return v1;

    block2:
        v2.i32 = add v1 1.i32;
        return v2;
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;

    let mut cfg = full_only_inliner_test_config();
    cfg.max_single_use_caller_insts = 0;
    cfg.max_growth_per_caller = 5;
    cfg.max_total_growth = 64;
    cfg.inline_threshold = 1000;
    cfg.inline_threshold_cold = 1000;

    let mut inliner = Inliner::new(cfg);
    let stats = inliner.run(module);
    assert_module_verified(module);

    let dumped = dump_module(module);
    let caller_ref = find_func(module, "caller");
    let caller_dump = module.func_store.view(caller_ref, |func| {
        FuncWriter::new(caller_ref, func).dump_string()
    });
    let mid_ref = find_func(module, "mid");
    let mid_dump = module
        .func_store
        .view(mid_ref, |func| FuncWriter::new(mid_ref, func).dump_string());
    assert!(
        !mid_dump.contains("call %leaf"),
        "bottom-up processing should inline %leaf into %mid first:\n{dumped}"
    );
    assert!(
        caller_dump.contains("call %mid") || caller_dump.contains("call %leaf"),
        "caller growth cap should prevent full flattening:\n{dumped}"
    );
    assert!(stats.skipped_caller_growth > 0);
}

#[test]
fn full_inliner_growth_prediction_accounts_for_merge_phi() {
    let source = r#"
target = "evm-ethereum-london"

func private %multi_ret(v0.i1, v1.i32) -> i32 {
    block0:
        br v0 block1 block2;

    block1:
        return v1;

    block2:
        v2.i32 = add v1 1.i32;
        return v2;
}

func public %caller(v0.i1, v1.i32) -> i32 {
    block0:
        v2.i32 = call %multi_ret v0 v1;
        return v2;
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;

    let mut cfg = full_only_inliner_test_config();
    cfg.max_single_use_caller_insts = 0;
    cfg.max_growth_per_caller = 3;
    cfg.max_total_growth = 64;
    cfg.inline_threshold = 1000;
    cfg.inline_threshold_cold = 1000;

    let mut inliner = Inliner::new(cfg);
    let stats = inliner.run(module);
    assert_module_verified(module);

    let dumped = dump_module(module);
    assert!(
        dumped.contains("call %multi_ret"),
        "merge-phi growth should be budgeted and block this inline:\n{dumped}"
    );
    assert_eq!(stats.full_calls_inlined, 0);
    assert!(stats.skipped_caller_growth > 0);
}

#[test]
fn full_inliner_growth_prediction_accounts_for_split_jump() {
    let source = r#"
target = "evm-ethereum-london"

func private %single_ret(v0.i1, v1.i32) -> i32 {
    block0:
        br v0 block1 block2;

    block1:
        return v1;

    block2:
        v2.i32 = add v1 1.i32;
        return v2;
}

func public %caller(v0.i1, v1.i32) -> i32 {
    block0:
        v2.i32 = call %single_ret v0 v1;
        return v2;
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;

    let mut cfg = full_only_inliner_test_config();
    cfg.max_single_use_caller_insts = 0;
    cfg.max_growth_per_caller = 3;
    cfg.max_total_growth = 64;
    cfg.inline_threshold = 1000;
    cfg.inline_threshold_cold = 1000;

    let mut inliner = Inliner::new(cfg);
    let stats = inliner.run(module);
    assert_module_verified(module);

    let dumped = dump_module(module);
    assert!(
        dumped.contains("call %single_ret"),
        "split jump growth should be budgeted and block this inline:\n{dumped}"
    );
    assert_eq!(stats.full_calls_inlined, 0);
    assert!(stats.skipped_caller_growth > 0);
}

#[test]
fn full_inliner_net_growth_accounts_for_split_jump() {
    let source = r#"
target = "evm-ethereum-london"

func private %left(v0.i1, v1.i32) -> i32 {
    block0:
        br v0 block1 block2;

    block1:
        return v1;

    block2:
        v2.i32 = add v1 1.i32;
        return v2;
}

func private %right(v0.i1, v1.i32) -> i32 {
    block0:
        br v0 block1 block2;

    block1:
        return v1;

    block2:
        v2.i32 = add v1 2.i32;
        return v2;
}

func public %caller(v0.i1, v1.i32, v2.i32) -> i32 {
    block0:
        v3.i32 = call %left v0 v1;
        v4.i32 = call %right v0 v2;
        v5.i32 = add v3 v4;
        return v5;
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;

    let mut cfg = full_only_inliner_test_config();
    cfg.max_single_use_caller_insts = 0;
    cfg.max_growth_per_caller = 7;
    cfg.max_total_growth = 64;
    cfg.inline_threshold = 1000;
    cfg.inline_threshold_cold = 1000;

    let mut inliner = Inliner::new(cfg);
    let stats = inliner.run(module);
    assert_module_verified(module);

    let dumped = dump_module(module);
    assert_eq!(stats.full_calls_inlined, 1);
    assert!(
        dumped.contains("call %left") ^ dumped.contains("call %right"),
        "one call should remain once the caller growth cap is reached:\n{dumped}"
    );
    assert!(stats.skipped_caller_growth > 0);
}

#[test]
fn full_inliner_net_growth_counts_revert_word_as_its_expansion() {
    // Each callee adds a branch, an `evm_revert_word` (two stores and a
    // revert), an add and a jump: 6 by `inst_size`. A cap of 11 fits one.
    let source = r#"
target = "evm-ethereum-osaka"

func private %left(v0.i1, v1.i32) -> i32 {
    block0:
        br v0 block1 block2;

    block1:
        evm_revert_word 1313373041.i32 17.i256;

    block2:
        v2.i32 = add v1 1.i32;
        return v2;
}

func private %right(v0.i1, v1.i32) -> i32 {
    block0:
        br v0 block1 block2;

    block1:
        evm_revert_word 1313373041.i32 17.i256;

    block2:
        v2.i32 = add v1 2.i32;
        return v2;
}

func public %caller(v0.i1, v1.i32, v2.i32) -> i32 {
    block0:
        v3.i32 = call %left v0 v1;
        v4.i32 = call %right v0 v2;
        v5.i32 = add v3 v4;
        return v5;
}
"#;

    let mut parsed = sonatina_parser::parse_module(source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;

    let mut cfg = full_only_inliner_test_config();
    cfg.max_single_use_caller_insts = 0;
    cfg.max_growth_per_caller = 11;
    cfg.max_total_growth = 64;
    cfg.inline_threshold = 1000;
    cfg.inline_threshold_cold = 1000;

    let mut inliner = Inliner::new(cfg);
    let stats = inliner.run(module);
    assert_module_verified(module);

    let dumped = dump_module(module);
    assert_eq!(stats.full_calls_inlined, 1);
    assert!(
        dumped.contains("call %left") ^ dumped.contains("call %right"),
        "one call should remain once the caller growth cap is reached:\n{dumped}"
    );
    assert!(stats.skipped_caller_growth > 0);
}

#[test]
fn full_inliner_reachability_cache_tracks_split_continuations() {
    let call_count = 10usize;
    let mut source = String::from(
        r#"
target = "evm-ethereum-london"

func private %multi(v0.i1, v1.i32) -> i32 {
    block0:
        br v0 block1 block2;

    block1:
        return v1;

    block2:
        v2.i32 = add v1 1.i32;
        return v2;
}

func public %caller(v0.i1, v1.i32) -> i32 {
    block0:
"#,
    );

    let mut prev = "v1".to_string();
    for i in 0..call_count {
        let next = format!("v{}", i + 2);
        source.push_str(&format!("        {next}.i32 = call %multi v0 {prev};\n"));
        prev = next;
    }
    source.push_str(&format!(
        "        return {prev};
}}
"
    ));

    let mut parsed = sonatina_parser::parse_module(&source)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"));
    let module = &mut parsed.module;

    let mut inliner = Inliner::new(full_only_inliner_test_config());
    let stats = inliner.run(module);
    assert_module_verified(module);

    let dumped = dump_module(module);
    assert!(
        !dumped.contains("call %multi"),
        "all moved continuation callsites should be inlined in one run:\n{dumped}"
    );
    assert!(stats.full_calls_inlined >= call_count);
}

const ZERO_PARTS: &str = r#"
target = "evm-ethereum-osaka"

type @pair = {i256, i256};
type @nested = {i256, @pair};
type @opt = enum {
    #None,
    #Some(i256),
};
type @empty = {};
type @result = enum {
    #Ok(@empty),
    #Err(i256),
};

func private %pass_nested(v0.@nested) -> @nested {
    block0:
        return v0;
}

func private %partial_pair(v0.i256) -> @pair {
    block0:
        v1.@pair = agg.make @pair v0 0.i256;
        return v1;
}

func private %pass_opt(v0.@opt) -> @opt {
    block0:
        return v0;
}

func private %zero_opt() -> @opt {
    block0:
        return zero.@opt;
}

func private %some_opt(v0.i256) -> @opt {
    block0:
        v1.@opt = enum.make @opt #Some (v0);
        return v1;
}

func private %ok() -> @result {
    block0:
        v0.@result = enum.make @result #Ok (zero.@empty);
        return v0;
}

func public %empty_payload_result() -> i1 {
    block0:
        v0.@result = call %ok;
        v1.i1 = enum.is_variant v0 #Ok;
        return v1;
}

func public %nested_argument(v0.i256) -> i256 {
    block0:
        v1.@pair = agg.make @pair v0 0.i256;
        v3.@nested = agg.make @nested v0 v1;
        v4.@nested = call %pass_nested v3;
        v5.@pair = extract_value v4 1.i8;
        v6.i256 = extract_value v5 1.i8;
        return v6;
}

func public %partial_result(v0.i256) -> i256 {
    block0:
        v1.@pair = call %partial_pair v0;
        v2.i256 = extract_value v1 1.i8;
        return v2;
}

func public %enum_argument() -> i256 {
    block0:
        v0.@opt = enum.make @opt #Some (0.i256);
        v1.@opt = call %pass_opt v0;
        enum.assert_variant v1 #Some;
        v2.i256 = enum.extract v1 #Some 0.i8;
        return v2;
}

func public %enum_result() -> i256 {
    block0:
        v0.@opt = call %zero_opt;
        enum.assert_variant v0 #Some;
        v1.i256 = enum.extract v0 #Some 0.i8;
        return v1;
}

func public %defined_enums(v0.i256) -> i256 {
    block0:
        v1.@opt = enum.make @opt #Some (v0);
        v2.@opt = call %pass_opt v1;
        enum.assert_variant v2 #Some;
        v3.i256 = enum.extract v2 #Some 0.i8;
        v4.@opt = call %some_opt v3;
        enum.assert_variant v4 #Some;
        v5.i256 = enum.extract v4 #Some 0.i8;
        return v5;
}
"#;

/// A call passes arguments and results on unchanged, zero parts included,
/// so every call inlines.
#[test]
fn inlining_passes_zero_parts_of_arguments_and_results() {
    for config in [InlinerConfig::default(), full_only_inliner_test_config()] {
        let mut module = sonatina_parser::parse_module(ZERO_PARTS)
            .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"))
            .module;
        Inliner::new(config).run(&mut module);
        assert_module_verified(&module);

        let dump = |name: &str| {
            let func_ref = find_func(&module, name);
            module.func_store.view(func_ref, |func| {
                FuncWriter::new(func_ref, func).dump_string()
            })
        };
        for name in [
            "nested_argument",
            "partial_result",
            "enum_argument",
            "enum_result",
            "defined_enums",
            "empty_payload_result",
        ] {
            let text = dump(name);
            assert!(!text.contains("call"), "{text}");
        }
    }
}

const DIVISION_RESULTS: &str = r#"
target = "evm-ethereum-osaka"

type @opt = enum {
    #None,
    #Some(i256),
};

func private %checked_quotient(v0.i256, v1.i256) -> @opt {
    block0:
        v2.i1 = is_zero v1;
        br v2 block1 block2;

    block1:
        v3.@opt = enum.make @opt #None;
        return v3;

    block2:
        v4.i256 = udiv v0 v1;
        v5.@opt = enum.make @opt #Some (v4);
        return v5;
}

func private %unchecked_quotient(v0.i256, v1.i256) -> @opt {
    block0:
        v2.i256 = udiv v0 v1;
        v3.@opt = enum.make @opt #Some (v2);
        return v3;
}

func public %checked(v0.i256, v1.i256) -> i256 {
    block0:
        v2.@opt = call %checked_quotient v0 v1;
        enum.assert_variant v2 #Some;
        v3.i256 = enum.extract v2 #Some 0.i8;
        return v3;
}

func public %unchecked(v0.i256, v1.i256) -> i256 {
    block0:
        v2.@opt = call %unchecked_quotient v0 v1;
        enum.assert_variant v2 #Some;
        v3.i256 = enum.extract v2 #Some 0.i8;
        return v3;
}
"#;

/// An enum returning a quotient inlines whether or not a branch checked the
/// divisor: the call gives the caller whatever the division gives.
#[test]
fn inlining_returns_enums_of_quotients() {
    for config in [full_inliner_test_config(), full_only_inliner_test_config()] {
        let mut module = sonatina_parser::parse_module(DIVISION_RESULTS)
            .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"))
            .module;
        Inliner::new(config).run(&mut module);
        assert_module_verified(&module);

        let dump = |name: &str| {
            let func_ref = find_func(&module, name);
            module.func_store.view(func_ref, |func| {
                FuncWriter::new(func_ref, func).dump_string()
            })
        };
        for name in ["checked", "unchecked"] {
            assert!(!dump(name).contains("call"), "{}", dump(name));
        }
    }
}

fn dump_module(module: &sonatina_ir::Module) -> String {
    let mut result = String::new();
    for func_ref in module.funcs() {
        module.func_store.view(func_ref, |func| {
            result.push_str(&FuncWriter::new(func_ref, func).dump_string());
        });
        result.push_str("\n\n");
    }
    result
}

fn assert_module_verified(module: &sonatina_ir::Module) {
    let mut cfg = VerifierConfig::for_level(VerificationLevel::Standard);
    cfg.allow_detached_entities = true;
    let report = verify_module(module, &cfg);
    assert!(!report.has_errors(), "{report}");
}

fn full_inliner_test_config() -> InlinerConfig {
    InlinerConfig {
        enable_full_inliner: true,
        max_inlinee_blocks: 64,
        max_inlinee_insts: 1024,
        max_growth_per_caller: 4096,
        max_total_growth: 1 << 20,
        max_inline_depth: 1,
        allow_inline_recursive: true,
        inline_threshold: 1000,
        inline_threshold_cold: 1000,
        ..Default::default()
    }
}

fn full_only_inliner_test_config() -> InlinerConfig {
    InlinerConfig {
        enable_noop: false,
        enable_return_alias: false,
        enable_wrapper_rewrite: false,
        enable_single_block_splice: false,
        enable_full_inliner: true,
        max_inlinee_blocks: 64,
        max_inlinee_insts: 1024,
        max_growth_per_caller: 4096,
        max_total_growth: 1 << 20,
        inline_threshold: 1000,
        inline_threshold_cold: 1000,
        ..Default::default()
    }
}

fn object_aware_full_inliner_test_config() -> InlinerConfig {
    InlinerConfig {
        enable_noop: false,
        enable_return_alias: false,
        enable_wrapper_rewrite: false,
        enable_single_block_splice: false,
        enable_full_inliner: true,
        max_single_use_caller_insts: 0,
        max_inlinee_blocks: 64,
        max_inlinee_insts: 1024,
        max_growth_per_caller: 4096,
        max_total_growth: 1 << 20,
        inline_threshold: 6,
        inline_threshold_cold: 4,
        leaf_bonus: 0,
        call_overhead_bonus: 0,
        scalarization_bonus_cap: 10,
        scalarization_helper_cluster_bonus: 4,
        ..Default::default()
    }
}

fn find_func(module: &sonatina_ir::Module, name: &str) -> sonatina_ir::module::FuncRef {
    module
        .funcs()
        .into_iter()
        .find(|func_ref| module.ctx.func_sig(*func_ref, |sig| sig.name() == name))
        .unwrap_or_else(|| panic!("function %{name} not found"))
}

/// The size profile with thresholds at which `%read` inlines only when the
/// loaded-reconstruction discount applies, independent of pipeline tuning.
fn discount_bound_size_config() -> InlinerConfig {
    InlinerConfig {
        enable_single_block_splice: false,
        inline_threshold: 10,
        inline_threshold_cold: 5,
        ..Pipeline::size().inliner_config
    }
}

fn loaded_triple_module() -> String {
    let mut source = String::from(
        r#"
target = "evm-ethereum-london"

type @triple = { i256, i256, i256 };

func private %read(v0.objref<@triple>) -> @triple {
    block0:
        v1.objref<i256> = obj.proj v0 0.i8;
        v2.i256 = obj.load v1;
        v3.objref<i256> = obj.proj v0 1.i8;
        v4.i256 = obj.load v3;
        v5.objref<i256> = obj.proj v0 2.i8;
        v6.i256 = obj.load v5;
        v9.@triple = agg.make @triple v2 v4 v6;
        return v9;
}
"#,
    );
    for index in 0..7 {
        source.push_str(&format!(
            r#"
func private %caller{index}(v0.objref<@triple>, v1.i256) -> i256 {{
    block0:
        v2.@triple = call %read v0;
        v3.objref<i256> = obj.proj v0 0.i8;
        obj.store v3 v1;
        v4.i256 = extract_value v2 0.i8;
        return v4;
}}
"#
        ));
    }
    source
}

#[test]
fn loaded_aggregate_reconstruction_inlines_in_trivial_and_full_modes() {
    for config in [InlinerConfig::default(), discount_bound_size_config()] {
        let mut parsed = sonatina_parser::parse_module(&loaded_triple_module()).unwrap();
        assert_module_verified(&parsed.module);
        func_behavior::analyze_module(&parsed.module);
        let stats = Inliner::new(config).run(&mut parsed.module);
        assert_module_verified(&parsed.module);
        let dumped = dump_module(&parsed.module);
        assert!(!dumped.contains("call %read"), "{dumped}");
        assert_eq!(stats.calls_spliced + stats.full_calls_inlined, 7);
        for index in 0..7 {
            let caller = find_func(&parsed.module, &format!("caller{index}"));
            let body = parsed
                .module
                .func_store
                .view(caller, |func| FuncWriter::new(caller, func).dump_string());
            assert_eq!(body.matches("obj.load").count(), 3, "{body}");
            assert!(
                body.rfind("obj.load").unwrap() < body.find("obj.store").unwrap(),
                "{body}"
            );
        }
        assert_reconstruction_cleanup(&mut parsed.module);
    }
}

#[test]
fn loaded_aggregate_reconstruction_preserves_full_growth_limits() {
    let mut parsed = sonatina_parser::parse_module(&loaded_triple_module()).unwrap();
    // `%read` grows each caller by 6 instructions after the call credit; its
    // reconstruction discount must not bring that under the cap.
    let config = InlinerConfig {
        enable_single_block_splice: false,
        max_growth_per_caller: 5,
        ..Pipeline::size().inliner_config
    };
    let stats = Inliner::new(config).run(&mut parsed.module);
    assert_module_verified(&parsed.module);
    assert_eq!(stats.full_calls_inlined, 0);
    assert_eq!(stats.skipped_caller_growth, 7);
    assert_eq!(dump_module(&parsed.module).matches("call %read").count(), 7);
}

#[test]
fn loaded_aggregate_reconstruction_only_discounts_distinct_matching_scalar_loads() {
    let source = loaded_triple_module();
    // The loads written over a destination one field at a time.
    let inserts = |dest: &str| {
        format!(
            "v7.@triple = insert_value {dest} 0.i256 v2;\n        \
             v8.@triple = insert_value v7 1.i256 v4;\n        \
             v9.@triple = insert_value v8 2.i256 v6;"
        )
    };
    let make = "v9.@triple = agg.make @triple v2 v4 v6;";
    for (name, source) in [
        (
            "aggregate argument destination",
            source
                .replace(
                    "%read(v0.objref<@triple>)",
                    "%read(v0.objref<@triple>, v10.@triple)",
                )
                .replace(make, &inserts("v10"))
                .replace("call %read v0;", "call %read v0 zero.@triple;"),
        ),
        (
            "aggregate call destination",
            source
                .replace(
                    "func private %read",
                    "declare external %unknown() -> @triple;\nfunc private %read",
                )
                .replace(
                    make,
                    &format!("v10.@triple = call %unknown;\n        {}", inserts("v10")),
                ),
        ),
        (
            "different field",
            source.replace(make, "v9.@triple = agg.make @triple v6 v4 0.i256;"),
        ),
        (
            "repeated load",
            source.replace(
                "return v9;",
                "v10.@triple = insert_value v9 2.i256 v6;\n        return v10;",
            ),
        ),
        (
            "different aggregate",
            source
                .replace(
                    "type @triple = { i256, i256, i256 };",
                    "type @triple = { i256, i256, i256 };\ntype @other = { i256, i256, i256 };",
                )
                .replace("objref<@triple>", "objref<@other>"),
        ),
        (
            "aggregate load",
            source
                .replace(
                    "type @triple = { i256, i256, i256 };",
                    "type @triple = { [i256; 2], [i256; 2], [i256; 2] };",
                )
                .replace("objref<i256>", "objref<[i256; 2]>")
                .replace(".i256 = obj.load", ".[i256; 2] = obj.load")
                .replace("v1.i256) -> i256", "v1.[i256; 2]) -> [i256; 2]")
                .replace("v4.i256 = extract_value", "v4.[i256; 2] = extract_value"),
        ),
    ] {
        let mut parsed = sonatina_parser::parse_module(&source).unwrap();
        assert_module_verified(&parsed.module);
        let stats = Inliner::new(InlinerConfig::default()).run(&mut parsed.module);
        assert_module_verified(&parsed.module);
        assert_eq!(stats.calls_spliced, 0, "{name}");
        assert_eq!(
            dump_module(&parsed.module).matches("call %read").count(),
            7,
            "{name}"
        );
    }
}

#[test]
fn loaded_reconstruction_discounts_require_scalarizable_callsite_uses() {
    let source = loaded_triple_module();
    for source in [
        source.replace(
            "v4.i256 = extract_value v2 0.i8;",
            "v4.i256 = call %consume v2;",
        ),
        source.replace(
            "v4.i256 = extract_value v2 0.i8;",
            "v5.@triple = insert_value v2 1.i8 v1;\n        v4.i256 = call %consume v5;",
        ),
        source
            .replace("v1.i256) -> i256", "v1.i256) -> @triple")
            .replace("v4.i256 = extract_value v2 0.i8;", "")
            .replace("return v4;", "return v2;"),
        source
            .replace("type @triple = { i256, i256, i256 };", "type @triple = { i256, i256, i256 };\ntype @pair = { @triple, @triple };")
            .replace("%read(v0.objref<@triple>) -> @triple", "%read(v0.objref<@triple>, v10.@triple) -> (@triple, @triple)")
            .replace("return v9;", "return (v9, v10);")
            .replace("v1.i256) -> i256", "v1.i256, v5.@triple) -> i256")
            .replace("v2.@triple = call %read v0;", "(v2.@triple, v6.@triple) = call %read v0 v5;")
            .replace("v4.i256 = extract_value v2 0.i8;", "v8.@pair = agg.make @pair v2 v6;\n        v9.@triple = extract_value v8 0.i8;\n        v4.i256 = extract_value v9 0.i8;"),
    ] {
        let source = source.replace(
            "func private %read",
            "declare external %consume(@triple) -> i256;\nfunc private %read",
        );
        for config in [InlinerConfig::default(), discount_bound_size_config()] {
            let mut parsed = sonatina_parser::parse_module(&source).unwrap();
            assert_module_verified(&parsed.module);
            func_behavior::analyze_module(&parsed.module);
            let stats = Inliner::new(config).run(&mut parsed.module);
            assert_module_verified(&parsed.module);
            assert_eq!(stats.calls_spliced + stats.full_calls_inlined, 0);
            assert_eq!(dump_module(&parsed.module).matches("call %read").count(), 7);
        }
    }
}

#[test]
fn reconstruction_scalarizes_with_live_scalar_arithmetic_users() {
    let source = loaded_triple_module()
        .replace(
            "%read(v0.objref<@triple>) -> @triple",
            "%read(v0.objref<@triple>) -> (@triple, i256)",
        )
        .replace(
            "return v9;",
            "v10.i256 = add v2 v4;\n        return (v9, v10);",
        )
        .replace(
            "v2.@triple = call %read v0;",
            "(v2.@triple, v5.i256) = call %read v0;",
        )
        .replace("return v4;", "v6.i256 = add v4 v5;\n        return v6;");
    let mut parsed = sonatina_parser::parse_module(&source).unwrap();
    assert_module_verified(&parsed.module);
    let config = InlinerConfig {
        splice_max_insts: 7,
        ..Default::default()
    };
    assert_eq!(
        Inliner::new(config).run(&mut parsed.module).calls_spliced,
        7
    );
    assert_reconstruction_cleanup(&mut parsed.module);
    for index in 0..7 {
        let caller = find_func(&parsed.module, &format!("caller{index}"));
        parsed.module.func_store.view(caller, |func| {
            let text = FuncWriter::new(caller, func).dump_string();
            assert!(text.contains(" = add "), "{text}");
        });
    }
}

fn assert_reconstruction_cleanup(module: &mut Module) {
    let mut pipeline = Pipeline::new();
    pipeline.add_step(Step::FuncPasses(vec![
        Pass::CfgCleanup,
        Pass::AggregateScalarize,
    ]));
    pipeline.run(module);
    assert_module_verified(module);
    for index in 0..7 {
        let caller = find_func(module, &format!("caller{index}"));
        module.func_store.view(caller, |func| {
            let text = FuncWriter::new(caller, func).dump_string();
            assert!(!text.contains("agg.make"), "{text}");
        });
    }
}

/// `%read` loads the three fields of a `@triple` and returns `build`'s `v9`,
/// for seven callers.
fn triple_reader_module(build: &str) -> String {
    let mut source = format!(
        r#"
target = "evm-ethereum-london"

type @triple = {{ i256, i256, i256 }};

func private %read(v0.objref<@triple>) -> @triple {{
    block0:
        v1.objref<i256> = obj.proj v0 0.i8;
        v2.i256 = obj.load v1;
        v3.objref<i256> = obj.proj v0 1.i8;
        v4.i256 = obj.load v3;
        v5.objref<i256> = obj.proj v0 2.i8;
        v6.i256 = obj.load v5;
        {build}
        return v9;
}}
"#
    );
    for index in 0..7 {
        source.push_str(&format!(
            r#"
func private %caller{index}(v0.objref<@triple>, v1.i256) -> i256 {{
    block0:
        v2.@triple = call %read v0;
        v3.objref<i256> = obj.proj v0 0.i8;
        obj.store v3 v1;
        v4.i256 = extract_value v2 0.i8;
        return v4;
}}
"#
        ));
    }
    source
}

#[test]
fn agg_make_splices_like_its_insert_chain() {
    // Each pair builds the same value; the splicer weighs an `agg.make` as
    // the chain it replaces, one per operand.
    for (chain, make, spliced) in [
        (
            "v7.@triple = insert_value zero.@triple 0.i256 v2;\n        \
             v8.@triple = insert_value v7 1.i256 v4;\n        \
             v9.@triple = insert_value v8 2.i256 v6;",
            "v9.@triple = agg.make @triple v2 v4 v6;",
            7,
        ),
        (
            "v7.@triple = insert_value zero.@triple 0.i256 v2;\n        \
             v8.@triple = insert_value v7 1.i256 v4;\n        \
             v9.@triple = insert_value v8 0.i256 v6;",
            "v9.@triple = agg.make @triple v6 v4 0.i256;",
            0,
        ),
        (
            "v7.@triple = insert_value zero.@triple 0.i256 v2;\n        \
             v8.@triple = insert_value v7 1.i256 v4;\n        \
             v10.@triple = insert_value v8 2.i256 v6;\n        \
             v9.@triple = insert_value v10 2.i256 v6;",
            "v10.@triple = agg.make @triple v2 v4 v6;\n        \
             v9.@triple = insert_value v10 2.i256 v6;",
            0,
        ),
    ] {
        for build in [chain, make] {
            let mut parsed = sonatina_parser::parse_module(&triple_reader_module(build)).unwrap();
            let stats = Inliner::new(InlinerConfig::default()).run(&mut parsed.module);
            assert_eq!(stats.calls_spliced, spliced, "{build}");
        }
    }
}

#[test]
fn projected_constructor_splice_charges_for_field_computations() {
    let source = r#"
target = "evm-ethereum-london"

type @path = { i256, i256, i256 };

func private %path(v0.i256, v1.i256) -> @path {
    block0:
        v2.i256 = shl v1 1.i256;
        v3.i256 = sub v2 1.i256;
        v4.i256 = and v0 v3;
        v5.@path = agg.make @path v4 v1 0.i256;
        return v5;
}

func public %caller(v0.i256, v1.i256) -> i256 {
    block0:
        v2.@path = call %path v0 10.i256;
        v3.i256 = extract_value v2 0.i256;
        v4.@path = call %path v1 5.i256;
        v5.i256 = extract_value v4 0.i256;
        v6.i256 = add v3 v5;
        return v6;
}
"#;
    let run = |source: &str, cap| {
        let mut parsed = sonatina_parser::parse_module(source).unwrap();
        let mut inliner = Inliner::new(InlinerConfig {
            splice_max_insts: cap,
            ..Default::default()
        });
        let stats = inliner.run(&mut parsed.module);
        let report = verify_module(
            &parsed.module,
            &VerifierConfig::for_level(VerificationLevel::Full),
        );
        assert!(!report.has_errors(), "{report}");
        if stats.calls_spliced != 0 {
            let mut pipeline = Pipeline::new();
            pipeline.add_step(Step::FuncPasses(vec![Pass::Sccp]));
            pipeline.run(&mut parsed.module);
            assert_module_verified(&parsed.module);
            let caller = find_func(&parsed.module, "caller");
            parsed.module.func_store.view(caller, |func| {
                let text = FuncWriter::new(caller, func).dump_string();
                assert!(!text.contains("agg.make"), "{text}");
                assert!(!text.contains("extract_value"), "{text}");
            });
        }
        stats.calls_spliced
    };

    assert_eq!(run(source, 4), 2);
    assert_eq!(run(source, 3), 0);
    let dynamic = source
        .replace("v0 10.i256", "v0 v1")
        .replace("v1 5.i256", "v1 v0");
    assert_eq!(run(&dynamic, 4), 0);
    let escapes = source.replace(
        "func private %path",
        "declare external %consume(@path) -> i256;\nfunc private %path",
    );
    let mixed = escapes.replace(
        "return v6;",
        "v7.i256 = call %consume v2;\n        v8.i256 = call %consume v4;\n        return v6;",
    );
    assert_eq!(run(&mixed, 4), 0);
    let escapes = escapes
        .replace("extract_value v2 0.i256", "call %consume v2")
        .replace("extract_value v4 0.i256", "call %consume v4");
    assert_eq!(run(&escapes, 4), 0);

    let array = source
        .replace("type @path = { i256, i256, i256 };", "")
        .replace("@path", "[i256; 3]");
    assert_eq!(run(&array, 4), 2);
    let indexed = array
        .replace("extract_value v2 0.i256", "extract_value v2 v0")
        .replace("extract_value v4 0.i256", "extract_value v4 v1");
    assert_eq!(run(&indexed, 4), 0);

    // Allow one more instruction so the second use alone rules out the credit.
    let shared = source.replace(
        "return v5;",
        "v6.i256 = extract_value v5 0.i256;\n        return v5;",
    );
    assert_ne!(shared, source);
    assert_eq!(run(&shared, 5), 0);
    let wide = source
        .replace("{ i256, i256, i256 }", "{ i256, i256, i256, i256, i256 }")
        .replace("v4 v1 0.i256;", "v4 v1 0.i256 1.i256 2.i256;");
    assert_eq!(run(&wide, 4), 0);
    let projections = source.replace(
        "return v6;",
        "v7.i256 = extract_value v2 1.i256;\n        v8.i256 = add v6 v7;\n        return v8;",
    );
    assert_ne!(projections, source);
    assert_eq!(run(&projections, 4), 2);
}

#[test]
fn splice_charges_for_residual_work_in_a_borrowed_cursor() {
    let source = r#"
target = "evm-ethereum-osaka"
type @base = { i256 };
type @cursor = { @base, i256 };

func private %read(noalias nocapture v0.objref<@cursor>) -> @base {
block0:
    v1.objref<i256> = obj.proj v0 1.i256;
    v2.i256 = obj.load v1;
    v3.objref<@base> = obj.proj v0 0.i256;
    v4.@base = obj.load v3;
    v5.i256 = extract_value v4 0.i256;
    v6.i256 = add v5 v2;
    v7.i256 = evm_calldata_load v6;
    v8.@base = agg.make @base v7;
    v9.i256 = add v2 16.i256;
    obj.store v1 v9;
    return v8;
}

func private %caller(v0.objref<@cursor>) -> @base {
block0:
    v1.@base = call %read v0;
    v2.@base = call %read v0;
    return v2;
}
"#;
    let count = |src: &str, limit, bonus| {
        let mut parsed = sonatina_parser::parse_module(src).unwrap();
        let mut inliner = Inliner::new(InlinerConfig {
            enable_full_inliner: true,
            // Isolate the splice decision while computing object effects.
            max_inlinee_insts: 1,
            splice_max_insts: limit,
            scalarization_bonus_cap: bonus,
            ..Default::default()
        });
        inliner.run(&mut parsed.module);
        assert_module_verified(&parsed.module);
        dump_module(&parsed.module).matches("call %read").count()
    };
    assert_eq!(count(source, 6, 10), 0);
    assert_eq!(count(source, 5, 10), 2);
    assert_eq!(count(source, 6, 0), 2);
    let repeated = source.replace(
        "v9.i256 = add v2",
        "v10.i256 = obj.load v1;\n    v9.i256 = add v10",
    );
    assert_eq!(count(&repeated, 6, 10), 2);
}
