use sonatina_interpreter::Machine;
use sonatina_ir::{
    ControlFlowGraph, Function, Immediate, Module, Type, interpret::EvalValue, module::FuncRef,
};
use sonatina_parser::parse_module;
use sonatina_verifier::{VerificationLevel, VerifierConfig, verify_module_or_panic};

use super::{general::func_emitted_inst_size, *};
use crate::{domtree::DomTree, loop_analysis::LoopTree};

fn parse(src: &str) -> Module {
    parse_module(src)
        .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"))
        .module
}

fn find_func(module: &Module, name: &str) -> FuncRef {
    module
        .funcs()
        .into_iter()
        .find(|&f| module.ctx.func_sig(f, |sig| sig.name() == name))
        .unwrap_or_else(|| panic!("missing function %{name}"))
}

fn count_loops(module: &Module, func_ref: FuncRef) -> usize {
    module.func_store.view(func_ref, |func| {
        let mut cfg = ControlFlowGraph::new();
        let mut domtree = DomTree::new();
        let mut lpt = LoopTree::new();
        cfg.compute(func);
        domtree.compute(&cfg);
        lpt.compute(&cfg, &domtree);
        lpt.loop_num()
    })
}

/// Repeatedly unrolls any natural loop in `func` accepted by `plan_general`
/// (up to 8 rounds, innermost/outermost until fixed point).
fn unroll_all_general(func: &mut Function) -> bool {
    let mut changed = false;
    let mut cfg = ControlFlowGraph::new();
    let mut domtree = DomTree::new();
    let mut lpt = LoopTree::new();

    for _ in 0..8 {
        cfg.compute(func);
        domtree.compute(&cfg);
        lpt.compute(&cfg, &domtree);

        let headers: Vec<_> = lpt.loops().rev().map(|lp| lpt.loop_header(lp)).collect();
        let mut round_changed = false;
        let mut stale = false;

        for header in headers {
            if !func.layout.is_block_inserted(header) {
                continue;
            }
            if stale {
                cfg.compute(func);
                domtree.compute(&cfg);
                lpt.compute(&cfg, &domtree);
                stale = false;
            }
            let Some(lp) = lpt
                .loop_of_block(header)
                .filter(|&lp| lpt.loop_header(lp) == header)
            else {
                continue;
            };
            if let Ok(plan) = plan_general(
                func,
                &cfg,
                &domtree,
                &lpt,
                lp,
                MAX_GENERAL_TRIPS,
                MAX_GENERAL_UNROLLED_INSTS,
                MAX_GENERAL_FUNC_INSTS,
            ) {
                unroll_general(func, &plan);
                changed = true;
                round_changed = true;
                stale = true;
            }
        }

        if !round_changed {
            break;
        }
    }

    changed
}

fn plan_first_loop(
    module: &Module,
    name: &str,
    max_trips: usize,
    max_unrolled_insts: usize,
    max_func_insts: usize,
) -> Result<(), GeneralUnrollError> {
    let f = find_func(module, name);
    module.func_store.view(f, |func| {
        let mut cfg = ControlFlowGraph::new();
        let mut domtree = DomTree::new();
        let mut lpt = LoopTree::new();
        cfg.compute(func);
        domtree.compute(&cfg);
        lpt.compute(&cfg, &domtree);
        let lp = lpt.loops().next().expect("expected at least one loop");
        plan_general(
            func,
            &cfg,
            &domtree,
            &lpt,
            lp,
            max_trips,
            max_unrolled_insts,
            max_func_insts,
        )
        .map(|_| ())
    })
}

fn assert_general_unroll_equiv(
    src: &str,
    name: &str,
    inputs: &[&[i64]],
    expected_loops_after: usize,
) {
    let baseline = parse(src);
    let unrolled = parse(src);
    let f_unrolled = find_func(&unrolled, name);
    unrolled.func_store.modify(f_unrolled, |func| {
        assert!(
            unroll_all_general(func),
            "expected %{name} to be transformed"
        );
    });
    verify_module_or_panic(
        &unrolled,
        &VerifierConfig::for_level(VerificationLevel::Full),
    );
    assert_eq!(
        count_loops(&unrolled, f_unrolled),
        expected_loops_after,
        "unexpected remaining loop count in %{name}"
    );

    let mut base_machine = Machine::new(baseline);
    let mut opt_machine = Machine::new(unrolled);
    let f_base = base_machine
        .funcs
        .keys()
        .copied()
        .find(|&f| {
            base_machine
                .module_ctx
                .func_sig(f, |sig| sig.name() == name)
        })
        .unwrap();
    let f_opt = opt_machine
        .funcs
        .keys()
        .copied()
        .find(|&f| opt_machine.module_ctx.func_sig(f, |sig| sig.name() == name))
        .unwrap();

    for &args in inputs {
        base_machine.clear_state();
        opt_machine.clear_state();
        let eval_args: Vec<_> = args
            .iter()
            .map(|&v| EvalValue::Imm(Immediate::I64(v)))
            .collect();
        let expected = base_machine.run(f_base, eval_args.clone());
        let actual = opt_machine.run(f_opt, eval_args);
        assert_eq!(
            actual, expected,
            "mismatch for %{name} on args {args:?}: unrolled={actual:?}, rolled={expected:?}"
        );
    }
}

#[test]
fn exec_general_internal_branches() {
    let src = r#"
target = "evm-ethereum-osaka"

func public %diamond(v0.i64, v1.i64) -> i64 {
block0:
jump block1;

block1:
v2.i64 = phi (0.i64 block0) (v12 block7);
v3.i64 = phi (0.i64 block0) (v11 block7);
v4.i1 = lt v2 5.i64;
br v4 block2 block8;

block2:
v5.i1 = eq v2 v0;
br v5 block3 block4;

block3:
v6.i64 = add v3 100.i64;
jump block5;

block4:
v7.i1 = eq v2 2.i64;
br v7 block6 block9;

block6:
v8.i64 = add v3 v1;
jump block5;

block9:
v9.i64 = add v3 v2;
jump block5;

block5:
v11.i64 = phi (v6 block3) (v8 block6) (v9 block9);
jump block7;

block7:
v12.i64 = add v2 1.i64;
jump block1;

block8:
return v3;
}
"#;
    assert_general_unroll_equiv(
        src,
        "diamond",
        &[&[0, 7], &[1, 7], &[2, 7], &[4, 13], &[9, 5]],
        0,
    );
}

#[test]
fn exec_general_early_exit_break_and_return() {
    let src = r#"
target = "evm-ethereum-osaka"

func public %early_exits(v0.i64, v1.i64) -> i64 {
block0:
jump block1;

block1:
v2.i64 = phi (0.i64 block0) (v9 block4);
v3.i64 = phi (10.i64 block0) (v8 block4);
v4.i1 = lt v2 6.i64;
br v4 block2 block5;

block2:
v5.i1 = eq v2 v0;
br v5 block6 block3;

block3:
v6.i1 = eq v2 v1;
br v6 block7 block4;

block4:
v7.i64 = mul v2 3.i64;
v8.i64 = add v3 v7;
v9.i64 = add v2 1.i64;
jump block1;

block6:
v10.i64 = add v3 v2;
return v10;

block7:
jump block5;

block5:
v11.i64 = phi (v3 block1) (v3 block7);
v12.i64 = add v11 v2;
return v12;
}
"#;
    assert_general_unroll_equiv(
        src,
        "early_exits",
        &[&[0, 5], &[2, 4], &[4, 2], &[9, 3], &[9, 9]],
        0,
    );
}

#[test]
fn exec_general_nested_and_dynamic_inner_loops() {
    // Nested loops where inner bound depends on outer induction variable.
    let nested_both = r#"
target = "evm-ethereum-osaka"

func public %nested_both(v0.i64) -> i64 {
block0:
jump block1;

block1:
v1.i64 = phi (0.i64 block0) (v10 block4);
v2.i64 = phi (0.i64 block0) (v6 block4);
v3.i1 = lt v1 4.i64;
br v3 block2 block5;

block2:
v4.i64 = add v1 1.i64;
jump block3;

block3:
v5.i64 = phi (0.i64 block2) (v9 block6);
v6.i64 = phi (v2 block2) (v8 block6);
v7.i1 = lt v5 v4;
br v7 block6 block4;

block6:
v11.i64 = add v5 v0;
v8.i64 = add v6 v11;
v9.i64 = add v5 1.i64;
jump block3;

block4:
v10.i64 = add v1 1.i64;
jump block1;

block5:
return v2;
}
"#;
    assert_general_unroll_equiv(nested_both, "nested_both", &[&[0], &[3], &[11]], 0);

    // Outer loop constant (3 trips), inner loop has dynamic bound.
    let nested_dynamic_inner = r#"
target = "evm-ethereum-osaka"

func public %outer_only(v0.i64) -> i64 {
block0:
jump block1;

block1:
v1.i64 = phi (0.i64 block0) (v10 block4);
v2.i64 = phi (0.i64 block0) (v6 block4);
v3.i1 = lt v1 3.i64;
br v3 block2 block5;

block2:
jump block3;

block3:
v5.i64 = phi (0.i64 block2) (v9 block6);
v6.i64 = phi (v2 block2) (v8 block6);
v7.i1 = lt v5 v0;
br v7 block6 block4;

block6:
v11.i64 = add v1 v5;
v8.i64 = add v6 v11;
v9.i64 = add v5 1.i64;
jump block3;

block4:
v10.i64 = add v1 1.i64;
jump block1;

block5:
return v2;
}
"#;
    assert_general_unroll_equiv(
        nested_dynamic_inner,
        "outer_only",
        &[&[0], &[1], &[4], &[7]],
        3,
    );
}

#[test]
fn exec_general_checked_arith_uaddo_and_zero_trips() {
    let src = r#"
target = "evm-ethereum-osaka"

func public %uaddo_sum(v0.i64) -> i64 {
block0:
jump block1;

block1:
v1.i64 = phi (0.i64 block0) (v5 block3);
v2.i64 = phi (0.i64 block0) (v4 block3);
v3.i1 = lt v1 4.i64;
br v3 block2 block5;

block2:
v4.i64 = add v2 v0;
(v5.i64, v6.i1) = uaddo v1 1.i64;
br v6 block4 block3;

block3:
jump block1;

block4:
unreachable;

block5:
return v2;
}

func public %zero_trips(v0.i64) -> i64 {
block0:
jump block1;

block1:
v1.i64 = phi (0.i64 block0) (v4 block2);
v2.i64 = phi (v0 block0) (v3 block2);
v5.i1 = lt v1 0.i64;
br v5 block2 block3;

block2:
v3.i64 = add v2 1.i64;
v4.i64 = add v1 1.i64;
jump block1;

block3:
return v2;
}
"#;
    assert_general_unroll_equiv(src, "uaddo_sum", &[&[0], &[5], &[42]], 0);
    assert_general_unroll_equiv(src, "zero_trips", &[&[0], &[99]], 0);
}

#[test]
fn exec_general_inner_loop_ptr_int_roundtrip() {
    // Regression test for transitive dependency tracking in `simulate_iteration`
    // (`ptr_to_int(int_to_ptr(v4))` when `v4` widens to Overdefined).
    let src = r#"
target = "evm-ethereum-london"

func public %bad(v0.i256) -> i256 {
block0:
jump block1;

block1:
v1.i256 = phi (0.i256 block0) (v9 block5);
v2.i256 = phi (0.i256 block0) (v5 block5);
v3.i1 = lt v1 2.i256;
br v3 block2 block6;

block2:
jump block3;

block3:
v4.i256 = phi (0.i256 block2) (v7 block4);
v5.i256 = phi (v2 block2) (v8 block4);
v10.*i256 = int_to_ptr v4 *i256;
v6.i1 = lt v4 v0;
br v6 block4 block5;

block4:
v11.i256 = ptr_to_int v10 i256;
v8.i256 = add v5 v11;
v7.i256 = add v4 1.i256;
jump block3;

block5:
v9.i256 = add v1 1.i256;
jump block1;

block6:
return v2;
}
"#;
    let baseline = parse(src);
    let unrolled = parse(src);
    let f_unrolled = find_func(&unrolled, "bad");
    unrolled.func_store.modify(f_unrolled, |func| {
        assert!(unroll_all_general(func));
    });
    verify_module_or_panic(
        &unrolled,
        &VerifierConfig::for_level(VerificationLevel::Full),
    );
    assert_eq!(count_loops(&unrolled, f_unrolled), 2);

    let mut base_machine = Machine::new(baseline);
    let mut opt_machine = Machine::new(unrolled);
    let f_base = base_machine
        .funcs
        .keys()
        .copied()
        .find(|&f| {
            base_machine
                .module_ctx
                .func_sig(f, |sig| sig.name() == "bad")
        })
        .unwrap();
    let f_opt = opt_machine
        .funcs
        .keys()
        .copied()
        .find(|&f| {
            opt_machine
                .module_ctx
                .func_sig(f, |sig| sig.name() == "bad")
        })
        .unwrap();

    for input in [0i64, 1, 4, 7] {
        base_machine.clear_state();
        opt_machine.clear_state();
        let arg = EvalValue::Imm(Immediate::from_i256(
            sonatina_ir::I256::from(input),
            Type::I256,
        ));
        let expected = base_machine.run(f_base, vec![arg.clone()]);
        let actual = opt_machine.run(f_opt, vec![arg]);
        assert_eq!(
            actual, expected,
            "mismatch for %bad({input}): unrolled={actual:?}, rolled={expected:?}"
        );
    }
}

#[test]
fn general_unroll_enforces_per_function_size_cap() {
    // Outer loop runs 4 trips; inner loop bound depends on outer IV (100 + i)
    // with ~200 non-folding insts/iter (~20,000 insts/inner loop <= 32,768),
    // so 4 copies would exceed MAX_GENERAL_FUNC_INSTS (65,536).
    let mut inner_body = String::new();
    for idx in 0..100 {
        let addr = format!("v{}", 20 + idx);
        inner_body.push_str(&format!("    {addr}.i256 = add v0 v4;\n"));
        inner_body.push_str(&format!("    mstore {addr} v1 i256;\n"));
    }
    let src = format!(
        r#"
target = "evm-ethereum-osaka"

func public %nested_cap(v0.i256) {{
block0:
jump block1;

block1:
v1.i256 = phi (0.i256 block0) (v9 block5);
v2.i1 = lt v1 4.i256;
br v2 block2 block6;

block2:
v3.i256 = add v1 100.i256;
jump block3;

block3:
v4.i256 = phi (0.i256 block2) (v6 block4);
v5.i1 = lt v4 v3;
br v5 block4 block5;

block4:
{inner_body}    v6.i256 = add v4 1.i256;
jump block3;

block5:
v9.i256 = add v1 1.i256;
jump block1;

block6:
return;
}}
"#
    );
    let module = parse(&src);
    let f = find_func(&module, "nested_cap");
    module.func_store.modify(f, |func| {
        assert!(unroll_all_general(func));
        assert!(
            func_emitted_inst_size(func) <= MAX_GENERAL_FUNC_INSTS,
            "function grew beyond MAX_GENERAL_FUNC_INSTS"
        );
    });
    // At least one cloned inner loop remained rolled and fails with the per-function cap.
    assert!(count_loops(&module, f) > 0);
    let err = plan_first_loop(
        &module,
        "nested_cap",
        MAX_GENERAL_TRIPS,
        MAX_GENERAL_UNROLLED_INSTS,
        MAX_GENERAL_FUNC_INSTS,
    )
    .expect_err("remaining inner loop should exceed per-function size cap");
    assert_eq!(
        err,
        GeneralUnrollError::SizeExceedsCap {
            max_insts: MAX_GENERAL_FUNC_INSTS,
        }
    );
}

#[test]
fn general_trip_cap_boundaries_exact_across_loop_shapes() {
    // 1. Single-block latch-tested loop: 256 trips accepted, 257 rejected.
    let single_block = |n: usize| {
        format!(
            r#"
target = "evm-ethereum-osaka"

func public %single_{n}(v0.i64) -> i64 {{
block0:
jump block1;

block1:
v1.i64 = phi (0.i64 block0) (v3 block1);
v2.i64 = phi (v0 block0) (v4 block1);
v4.i64 = add v2 1.i64;
v3.i64 = add v1 1.i64;
v5.i1 = lt v3 {n}.i64;
br v5 block1 block2;

block2:
return v4;
}}
"#
        )
    };
    assert_general_unroll_equiv(&single_block(256), "single_256", &[&[0], &[7]], 0);
    let module = parse(&single_block(257));
    assert_eq!(
        plan_first_loop(
            &module,
            "single_257",
            MAX_GENERAL_TRIPS,
            MAX_GENERAL_UNROLLED_INSTS,
            MAX_GENERAL_FUNC_INSTS,
        ),
        Err(GeneralUnrollError::TripCountExceedsCap {
            max_trips: MAX_GENERAL_TRIPS
        })
    );

    // 2. Single-block header-tested loop: 256 trips accepted, 257 rejected.
    let header_tested = |n: usize| {
        format!(
            r#"
target = "evm-ethereum-osaka"

func public %hdr_{n}(v0.i64) -> i64 {{
block0:
jump block1;

block1:
v1.i64 = phi (0.i64 block0) (v4 block2);
v2.i64 = phi (v0 block0) (v3 block2);
v5.i1 = lt v1 {n}.i64;
br v5 block2 block3;

block2:
v3.i64 = add v2 1.i64;
v4.i64 = add v1 1.i64;
jump block1;

block3:
return v2;
}}
"#
        )
    };
    assert_general_unroll_equiv(&header_tested(256), "hdr_256", &[&[0], &[7]], 0);
    let module = parse(&header_tested(257));
    assert_eq!(
        plan_first_loop(
            &module,
            "hdr_257",
            MAX_GENERAL_TRIPS,
            MAX_GENERAL_UNROLLED_INSTS,
            MAX_GENERAL_FUNC_INSTS,
        ),
        Err(GeneralUnrollError::TripCountExceedsCap {
            max_trips: MAX_GENERAL_TRIPS
        })
    );

    // 3. Two-block short-circuit header test (`v0 != 0 && i < n`):
    //    256 trips accepted, 257 rejected.
    let two_block_header = |n: usize| {
        format!(
            r#"
target = "evm-ethereum-osaka"

func public %hdr2_{n}(v0.i64) -> i64 {{
block0:
jump block1;

block1:
v1.i64 = phi (0.i64 block0) (v4 block3);
v2.i64 = phi (0.i64 block0) (v3 block3);
v6.i1 = ne v0 0.i64;
br v6 block2 block4;

block2:
v5.i1 = lt v1 {n}.i64;
br v5 block3 block4;

block3:
v3.i64 = add v2 v0;
v4.i64 = add v1 1.i64;
jump block1;

block4:
v7.i64 = phi (v2 block1) (v2 block2);
return v7;
}}
"#
        )
    };
    assert_general_unroll_equiv(&two_block_header(256), "hdr2_256", &[&[0], &[3]], 0);
    let module = parse(&two_block_header(257));
    assert_eq!(
        plan_first_loop(
            &module,
            "hdr2_257",
            MAX_GENERAL_TRIPS,
            MAX_GENERAL_UNROLLED_INSTS,
            MAX_GENERAL_FUNC_INSTS,
        ),
        Err(GeneralUnrollError::TripCountExceedsCap {
            max_trips: MAX_GENERAL_TRIPS
        })
    );
}

#[test]
fn general_failure_reasons_distinguish_non_constant_and_cap_exceeded() {
    // 1. Dynamic exit branch inside an intermediate body block reports NonConstantTripCount.
    let mid_dynamic = r#"
target = "evm-ethereum-osaka"

func public %mid_dyn(v0.i64) -> i64 {
block0:
jump block1;

block1:
v1.i64 = phi (0.i64 block0) (v4 block3);
jump block2;

block2:
v2.i1 = lt v1 v0;
br v2 block3 block4;

block3:
v4.i64 = add v1 1.i64;
jump block1;

block4:
return v1;
}
"#;
    let module = parse(mid_dynamic);
    assert_eq!(
        plan_first_loop(
            &module,
            "mid_dyn",
            MAX_GENERAL_TRIPS,
            MAX_GENERAL_UNROLLED_INSTS,
            MAX_GENERAL_FUNC_INSTS,
        ),
        Err(GeneralUnrollError::NonConstantTripCount)
    );

    // 2. Constant 300-trip loop with runtime early break in header reports TripCountExceedsCap.
    let cap_with_header_break = r#"
target = "evm-ethereum-osaka"

func public %cap_break_hdr(v0.i1) -> i64 {
block0:
jump block1;

block1:
v1.i64 = phi (0.i64 block0) (v4 block3);
br v0 block4 block2;

block2:
v2.i1 = lt v1 300.i64;
br v2 block3 block4;

block3:
v4.i64 = add v1 1.i64;
jump block1;

block4:
return v1;
}
"#;
    let module = parse(cap_with_header_break);
    assert_eq!(
        plan_first_loop(
            &module,
            "cap_break_hdr",
            MAX_GENERAL_TRIPS,
            MAX_GENERAL_UNROLLED_INSTS,
            MAX_GENERAL_FUNC_INSTS,
        ),
        Err(GeneralUnrollError::TripCountExceedsCap {
            max_trips: MAX_GENERAL_TRIPS
        })
    );

    // 3. Constant 300-trip loop with runtime early break in latch reports TripCountExceedsCap.
    let cap_with_latch_break = r#"
target = "evm-ethereum-osaka"

func public %cap_break_latch(v0.i1) -> i64 {
block0:
jump block1;

block1:
v1.i64 = phi (0.i64 block0) (v4 block2);
v2.i1 = lt v1 300.i64;
br v2 block2 block3;

block2:
v4.i64 = add v1 1.i64;
br v0 block3 block1;

block3:
return v1;
}
"#;
    let module = parse(cap_with_latch_break);
    assert_eq!(
        plan_first_loop(
            &module,
            "cap_break_latch",
            MAX_GENERAL_TRIPS,
            MAX_GENERAL_UNROLLED_INSTS,
            MAX_GENERAL_FUNC_INSTS,
        ),
        Err(GeneralUnrollError::TripCountExceedsCap {
            max_trips: MAX_GENERAL_TRIPS
        })
    );

    // 4. Per-loop emitted instruction cap reports SizeExceedsCap.
    let size_cap_src = r#"
target = "evm-ethereum-osaka"

func public %size_cap(v0.i256) {
block0:
jump block1;

block1:
v1.i256 = phi (0.i256 block0) (v3 block1);
v2.i256 = add v0 v1;
mstore v2 v1 i256;
v3.i256 = add v1 1.i256;
v4.i1 = lt v3 10.i256;
br v4 block1 block2;

block2:
return;
}
"#;
    let module = parse(size_cap_src);
    assert_eq!(
        plan_first_loop(
            &module,
            "size_cap",
            MAX_GENERAL_TRIPS,
            8,
            MAX_GENERAL_FUNC_INSTS
        ),
        Err(GeneralUnrollError::SizeExceedsCap { max_insts: 8 })
    );

    // 5. Loop whose header is the function entry block reports UnsupportedShape.
    let entry_header_src = r#"
target = "evm-ethereum-osaka"

func public %entry_loop(v0.i1) -> i64 {
block0:
br v0 block0 block1;

block1:
return 0.i64;
}
"#;
    let module = parse(entry_header_src);
    assert!(matches!(
        plan_first_loop(
            &module,
            "entry_loop",
            MAX_GENERAL_TRIPS,
            MAX_GENERAL_UNROLLED_INSTS,
            MAX_GENERAL_FUNC_INSTS,
        ),
        Err(GeneralUnrollError::UnsupportedShape(_))
    ));
}

#[test]
fn exec_general_memory_effects_and_early_halts() {
    // 1. mstore/mload accumulation with early return after side effects.
    let mem_src = r#"
target = "evm-ethereum-osaka"

func public %mem_loop(v0.i64, v1.i64) -> i64 {
block0:
    v2.*i64 = alloca i64;
    mstore v2 v0 i64;
    jump block1;

block1:
    v3.i64 = phi (0.i64 block0) (v9 block4);
    v4.i1 = lt v3 5.i64;
    br v4 block2 block5;

block2:
    v5.i64 = mload v2 i64;
    v6.i64 = add v5 v3;
    mstore v2 v6 i64;
    v7.i1 = eq v3 v1;
    br v7 block3 block4;

block3:
    v8.i64 = mload v2 i64;
    return v8;

block4:
    v9.i64 = add v3 1.i64;
    jump block1;

block5:
    v10.i64 = mload v2 i64;
    return v10;
}
"#;
    assert_general_unroll_equiv(
        mem_src,
        "mem_loop",
        &[&[10, 0], &[10, 2], &[10, 4], &[10, 9]],
        0,
    );

    // 2. evm_revert early halt after mstore side effects stays intact per iteration.
    let revert_src = r#"
target = "evm-ethereum-osaka"

func public %mem_revert(v0.i256, v1.i256) {
block0:
    jump block1;

block1:
    v2.i256 = phi (0.i256 block0) (v6 block4);
    v3.i1 = lt v2 3.i256;
    br v3 block2 block5;

block2:
    v4.i256 = add v0 v2;
    mstore v4 v2 i256;
    v5.i1 = eq v2 v1;
    br v5 block3 block4;

block3:
    evm_revert 0.i256 0.i256;

block4:
    v6.i256 = add v2 1.i256;
    jump block1;

block5:
    return;
}
"#;
    let module = parse(revert_src);
    let f = find_func(&module, "mem_revert");
    module.func_store.modify(f, |func| {
        assert!(unroll_all_general(func));
    });
    verify_module_or_panic(&module, &VerifierConfig::for_level(VerificationLevel::Full));
    assert_eq!(count_loops(&module, f), 0);
    let dumped = sonatina_ir::ir_writer::ModuleWriter::new(&module).dump_string();
    assert_eq!(dumped.matches("mstore ").count(), 3);
    assert_eq!(dumped.matches("evm_revert ").count(), 1);
    assert_eq!(dumped.matches("br ").count(), 3);
}

#[test]
fn exec_general_br_table_and_select() {
    let src = r#"
target = "evm-ethereum-osaka"

func public %switch_select(v0.i64, v1.i64) -> i64 {
block0:
    jump block1;

block1:
    v2.i64 = phi (0.i64 block0) (v12 block7);
    v3.i64 = phi (0.i64 block0) (v11 block7);
    v4.i1 = lt v2 4.i64;
    br v4 block2 block8;

block2:
    br_table v2 block5 (0.i64 block3) (1.i64 block4);

block3:
    v5.i64 = add v3 10.i64;
    jump block6;

block4:
    v6.i64 = add v3 v0;
    jump block6;

block5:
    v7.i1 = eq v2 v1;
    v8.i64 = select v7 100.i64 v2;
    v9.i64 = add v3 v8;
    jump block6;

block6:
    v10.i64 = phi (v5 block3) (v6 block4) (v9 block5);
    v13.i1 = eq v2 0.i64;
    v11.i64 = select v13 v10 v10;
    jump block7;

block7:
    v12.i64 = add v2 1.i64;
    jump block1;

block8:
    return v3;
}
"#;
    assert_general_unroll_equiv(
        src,
        "switch_select",
        &[&[5, 0], &[5, 2], &[5, 3], &[13, 9]],
        0,
    );

    let dyn_and_unmatched = r#"
target = "evm-ethereum-osaka"

func public %br_table_cases(v0.i64) -> i64 {
block0:
    jump block1;

block1:
    v1.i64 = phi (0.i64 block0) (v11 block8);
    v2.i64 = phi (0.i64 block0) (v10 block8);
    v3.i1 = lt v1 3.i64;
    br v3 block2 block9;

block2:
    v4.i64 = add v0 v1;
    br_table v4 block5 (1.i64 block3) (2.i64 block4);

block3:
    v5.i64 = add v2 7.i64;
    jump block6;

block4:
    v6.i64 = add v2 19.i64;
    jump block6;

block5:
    v7.i64 = add v2 1.i64;
    jump block6;

block6:
    v8.i64 = phi (v5 block3) (v6 block4) (v7 block5);
    v9.i1 = lt v1 3.i64;
    br v9 block8 block7;

block7:
    br_table v1 (99.i64 block8);

block8:
    v10.i64 = phi (v8 block6) (v8 block7);
    v11.i64 = add v1 1.i64;
    jump block1;

block9:
    return v2;
}
"#;
    assert_general_unroll_equiv(
        dyn_and_unmatched,
        "br_table_cases",
        &[&[0], &[1], &[2], &[5]],
        0,
    );
}

#[test]
fn exec_general_multi_entry_multi_latch_and_one_trip() {
    let multi_src = r#"
target = "evm-ethereum-osaka"

func public %multi_entry_latch(v0.i64, v1.i64) -> i64 {
block0:
    v2.i1 = eq v0 0.i64;
    br v2 block1 block2;

block1:
    jump block3;

block2:
    jump block3;

block3:
    v3.i64 = phi (0.i64 block1) (0.i64 block2) (v8 block5) (v9 block6);
    v4.i64 = phi (10.i64 block1) (20.i64 block2) (v10 block5) (v11 block6);
    v5.i1 = lt v3 3.i64;
    br v5 block4 block7;

block4:
    v6.i1 = eq v3 v1;
    br v6 block5 block6;

block5:
    v10.i64 = add v4 100.i64;
    v8.i64 = add v3 1.i64;
    jump block3;

block6:
    v11.i64 = add v4 1.i64;
    v9.i64 = add v3 1.i64;
    jump block3;

block7:
    return v4;
}
"#;
    assert_general_unroll_equiv(
        multi_src,
        "multi_entry_latch",
        &[&[0, 0], &[0, 1], &[0, 5], &[1, 2], &[1, 9]],
        0,
    );

    let one_trip_src = r#"
target = "evm-ethereum-osaka"

func public %one_trip(v0.i64) -> i64 {
block0:
    jump block1;

block1:
    v1.i64 = phi (0.i64 block0) (v4 block2);
    v2.i64 = phi (v0 block0) (v3 block2);
    v5.i1 = lt v1 1.i64;
    br v5 block2 block3;

block2:
    v3.i64 = add v2 41.i64;
    v4.i64 = add v1 1.i64;
    jump block1;

block3:
    return v2;
}
"#;
    assert_general_unroll_equiv(one_trip_src, "one_trip", &[&[0], &[1], &[100]], 0);
}

#[test]
fn auto_unannotated_matches_baseline() {
    // 1. Nested loops laid out outer-before-inner: single automatic pass
    //    must unroll only the inner loop (outer visited first in layout order).
    let nested_auto = r#"
target = "evm-ethereum-london"

func public %nested_auto(v0.i64) -> i64 {
block0:
jump block1;

block1:
v1.i64 = phi (0.i64 block0) (v7 block3);
v2.i64 = phi (v0 block0) (v5 block3);
jump block2;

block2:
v3.i64 = phi (0.i64 block1) (v6 block2);
v4.i64 = phi (v2 block1) (v5 block2);
v5.i64 = add v4 1.i64;
v6.i64 = add v3 1.i64;
v8.i1 = lt v6 2.i64;
br v8 block2 block3;

block3:
v7.i64 = add v1 1.i64;
v9.i1 = lt v7 2.i64;
br v9 block1 block4;

block4:
return v5;
}
"#;
    let module = parse(nested_auto);
    let f = find_func(&module, "nested_auto");
    module.func_store.modify(f, |func| {
        assert!(LoopUnroll::default().run(func));
    });
    verify_module_or_panic(&module, &VerifierConfig::for_level(VerificationLevel::Full));
    assert_eq!(
        count_loops(&module, f),
        1,
        "single automatic pass must leave outer loop rolled"
    );

    // 2. Checked-arithmetic loop (multi-result uaddo) stays rolled in default mode.
    let auto_uaddo = r#"
target = "evm-ethereum-london"

func public %auto_uaddo() -> i64 {
block0:
jump block1;

block1:
v0.i64 = phi (0.i64 block0) (v1 block1);
(v1.i64, v2.i1) = uaddo v0 1.i64;
v3.i1 = lt v1 3.i64;
br v3 block1 block2;

block2:
return v1;
}
"#;
    let module = parse(auto_uaddo);
    let f = find_func(&module, "auto_uaddo");
    module.func_store.modify(f, |func| {
        assert!(
            !LoopUnroll::default().run(func),
            "automatic unroller must not change behavior on multi-result uaddo loop"
        );
    });
    assert_eq!(count_loops(&module, f), 1);
}

#[test]
fn hint_always_unrolls_uaddo_and_nested_loops_and_never_suppresses_auto() {
    use sonatina_ir::LoopUnrollHint;

    // 1. Multi-result uaddo loop stays rolled under Auto, unrolls under Always.
    let auto_uaddo = r#"
target = "evm-ethereum-london"

func public %uaddo_hint() -> i64 {
block0:
jump block1;

block1:
v0.i64 = phi (0.i64 block0) (v1 block1);
(v1.i64, v2.i1) = uaddo v0 1.i64;
v3.i1 = lt v1 4.i64;
br v3 block1 block2;

block2:
return v1;
}
"#;
    let module = parse(auto_uaddo);
    let f = find_func(&module, "uaddo_hint");
    module.func_store.modify(f, |func| {
        let header = func.layout.iter_block().nth(1).unwrap();
        func.set_loop_unroll_hint(header, LoopUnrollHint::Always);
        assert!(LoopUnroll::default().run(func));
    });
    verify_module_or_panic(&module, &VerifierConfig::for_level(VerificationLevel::Full));
    assert_eq!(count_loops(&module, f), 0);

    // 2. Simple auto-unrollable loop stays rolled under Never.
    let simple_loop = r#"
target = "evm-ethereum-london"

func public %never_unroll(v0.i64) -> i64 {
block0:
jump block1;

block1:
v1.i64 = phi (0.i64 block0) (v4 block1);
v2.i64 = phi (v0 block0) (v3 block1);
v3.i64 = add v2 1.i64;
v4.i64 = add v1 1.i64;
v5.i1 = lt v4 3.i64;
br v5 block1 block2;

block2:
return v3;
}
"#;
    let module = parse(simple_loop);
    let f = find_func(&module, "never_unroll");
    module.func_store.modify(f, |func| {
        let header = func.layout.iter_block().nth(1).unwrap();
        func.set_loop_unroll_hint(header, LoopUnrollHint::Never);
        assert!(!LoopUnroll::default().run(func));
    });
    assert_eq!(count_loops(&module, f), 1);

    // 3. Always hint survives LoopRotate before LoopUnroll.
    let rotatable = r#"
target = "evm-ethereum-london"

func public %rot_hint() -> i64 {
block0:
jump block1;

block1:
v0.i64 = phi (0.i64 block0) (v2 block2);
v1.i1 = lt v0 4.i64;
br v1 block2 block3;

block2:
(v2.i64, v3.i1) = uaddo v0 1.i64;
jump block1;

block3:
return v0;
}
"#;
    let module = parse(rotatable);
    let f = find_func(&module, "rot_hint");
    module.func_store.modify(f, |func| {
        let header = func.layout.iter_block().nth(1).unwrap();
        func.set_loop_unroll_hint(header, LoopUnrollHint::Always);
        assert!(crate::optim::loop_rotate::LoopRotate.run(func));
        assert!(LoopUnroll::default().run(func));
    });
    verify_module_or_panic(&module, &VerifierConfig::for_level(VerificationLevel::Full));
    assert_eq!(count_loops(&module, f), 0);
}

#[test]
fn stale_inner_hint_does_not_override_outer_loop_across_cfg_cleanup_and_rotate() {
    let src = r#"
target = "evm-ethereum-london"

func public %stale_hint(v0.i64) -> i64 {
block0:
    jump block1;

block1:
    v1.i64 = phi (0.i64 block0) (v5 block3);
    v2.i64 = phi (v0 block0) (v4 block3);
    v3.i1 = lt v1 4.i64;
    br v3 block2 block4;

block2:
    jump block3;

block3:
    v4.i64 = xor v2 v1;
    v5.i64 = add v1 1.i64;
    jump block1;

block4:
    return v2;
}
"#;
    let module = parse(src);
    let f = find_func(&module, "stale_hint");
    module.func_store.modify(f, |func| {
        let blocks: Vec<_> = func.layout.iter_block().collect();
        let outer_header = blocks[1];
        let collapsed_inner_header = blocks[2];
        let body = blocks[3];
        // Outer loop is Never; collapsed single-pred inner block and body carry stale Always.
        func.set_loop_unroll_hint(outer_header, LoopUnrollHint::Never);
        func.set_loop_unroll_hint(collapsed_inner_header, LoopUnrollHint::Always);
        func.set_loop_unroll_hint(body, LoopUnrollHint::Always);

        crate::optim::cfg_cleanup::CfgCleanup::new().run(func);
        assert!(crate::optim::loop_rotate::LoopRotate.run(func));
        assert!(!LoopUnroll::default().run(func));
    });
    verify_module_or_panic(&module, &VerifierConfig::for_level(VerificationLevel::Full));
    assert_eq!(count_loops(&module, f), 1);
}

#[test]
fn early_exit_loop_decays_back_edge_survival_probability() {
    use sonatina_ir::module::FuncHints;

    let unconditional_src = r#"
target = "evm-ethereum-osaka"

func public %f(v0.i256) -> i256 {
block0:
    jump block1;
block1:
    v1.i256 = phi (0.i256 block0) (v3 block1);
    v2.i256 = phi (v0 block0) (v4 block1);
    v4.i256 = add v2 v1;
    v3.i256 = add v1 1.i256;
    v5.i1 = lt v3 32.i256;
    br v5 block1 block2;
block2:
    return v4;
}
"#;
    let early_break_src = r#"
target = "evm-ethereum-osaka"

func public %f(v0.i256) -> i256 {
block0:
    jump block1;
block1:
    v1.i256 = phi (0.i256 block0) (v3 block3);
    v2.i256 = phi (v0 block0) (v4 block3);
    v4.i256 = add v2 v1;
    v6.i1 = is_zero v4;
    br v6 block2 block3;
block3:
    v3.i256 = add v1 1.i256;
    v5.i1 = lt v3 32.i256;
    br v5 block1 block2;
block2:
    return v4;
}
"#;

    let uncond_mod = parse(unconditional_src);
    let uncond_f = find_func(&uncond_mod, "f");
    let uncond_est = uncond_mod.func_store.view(uncond_f, |f| {
        super::estimate_loop_unroll_costs(f, FuncHints::empty())
    })[0]
        .1;

    let break_mod = parse(early_break_src);
    let break_f = find_func(&break_mod, "f");
    let break_est = break_mod.func_store.view(break_f, |f| {
        super::estimate_loop_unroll_costs(f, FuncHints::empty())
    })[0]
        .1;

    assert!(
        break_est.gas_saved_per_entry * 4 < uncond_est.gas_saved_per_entry,
        "50%-per-iter dynamic early exit must decay survival probability (early={}, uncond={})",
        break_est.gas_saved_per_entry,
        uncond_est.gas_saved_per_entry
    );
}

#[test]
fn cold_func_raises_unroll_breakeven_by_16x_not_256x() {
    use sonatina_ir::module::FuncHints;

    use crate::isa::evm::{EvmCostPolicy, RunsTarget};

    let src = r#"
target = "evm-ethereum-osaka"

func private %work(v0.i256) -> i256 {
block0:
    jump block1;
block1:
    v1.i256 = phi (0.i256 block0) (v4 block1);
    v2.i256 = phi (v0 block0) (v3 block1);
    mstore 0.i256 v2 i256;
    v3.i256 = evm_keccak256 0.i256 32.i256;
    v4.i256 = add v1 1.i256;
    v5.i1 = lt v4 8.i256;
    br v5 block1 block2;
block2:
    return v3;
}

func public %entry() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = call %work v0;
    mstore 0.i256 v1 i256;
    evm_return 0.i256 32.i256;
}

object @Contract {
  section runtime {
    entry %entry;
  }
}
"#;
    let unrolls_at = |cold: bool, runs: u64| -> bool {
        let module = parse(src);
        let work = find_func(&module, "work");
        if cold {
            module.ctx.set_func_hints(work, FuncHints::COLD);
        }
        let stats = run_loop_unroll_for_policy(
            &module,
            EvmCostPolicy::for_target(RunsTarget::Finite(runs)),
            &RuntimeSizeBudget::uniform(20_000),
        );
        stats.unrolled_loops > 0
    };

    // Binary search breakeven runs for normal vs COLD helper.
    let find_breakeven = |cold: bool| -> u64 {
        let mut lo = 1u64;
        let mut hi = 50_000u64;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if unrolls_at(cold, mid) {
                hi = mid;
            } else {
                lo = mid + 1;
            }
        }
        lo
    };

    let normal_be = find_breakeven(false);
    let cold_be = find_breakeven(true);
    let ratio = cold_be as f64 / normal_be as f64;
    assert!(
        (14.0..=18.0).contains(&ratio),
        "COLD must scale unroll breakeven by ~16x, got normal={normal_be}, cold={cold_be} ({ratio:.1}x)"
    );
}

#[test]
fn shared_helper_ranking_accounts_for_all_deployed_copies() {
    use crate::{
        isa::evm::{EvmCostPolicy, RunsTarget},
        optim::evm_cost::{collect_runtime_sections, estimate_function_bytes},
    };

    // Two runtime sections (ContractA and ContractB) each have:
    // - a section-local hot loop (%local_a, %local_b) executed at freq 1.0
    // - a shared helper (%shared) emitted in BOTH sections (2 deployed copies),
    //   called under a 3-way br_table in ContractA (freq 1/3) and ContractB
    //   (freq 1/3) -> total freq = 2/3, so gas_saved_total = (2/3) * G across
    //   2 * B total deployed bytes -> gas/total_byte = (1/3) * G / B.
    //   Wait: even stronger, put %shared in 2-arm br_table in each section ->
    //   total freq = 0.5 + 0.5 = 1.0 across 2 * B deployed bytes -> (0.5) * G / B,
    //   whereas %local_a and %local_b each have freq 0.75? Or simply:
    //   %local_a and %local_b run at freq 1.0 (G / B each), while %shared runs
    //   under a 3-arm br_table in each section (total freq = 2/3, or 2-arm ->
    //   total freq = 1.0 -> with 1-copy bytes it tied/beat local, with 2-copy
    //   bytes it has half the gas/byte of local!).
    //   With 3-way dispatch for %local (Wait: make %shared called in BOTH
    //   sections under a 2-arm switch + extra call, say freq 0.75 in each ->
    //   total freq = 1.5 > 1.0!).
    //   - Old bug (dividing by 1-copy B): %shared scored 1.5 * G / B > 1.0 * G / B
    //     for %local_a and %local_b, so %shared unrolled FIRST and consumed both
    //     sections' tight budgets!
    //   - Fixed (dividing by 2-copy 2*B): %shared scores 1.5 * G / (2 * B) =
    //     0.75 * G / B < 1.0 * G / B, so %local_a and %local_b unroll FIRST!
    let src = r#"
target = "evm-ethereum-osaka"

func private %shared(v0.i256) -> i256 {
block0:
    jump block1;
block1:
    v1.i256 = phi (0.i256 block0) (v4 block1);
    v2.i256 = phi (v0 block0) (v3 block1);
    mstore 0.i256 v2 i256;
    v3.i256 = evm_keccak256 0.i256 32.i256;
    v4.i256 = add v1 1.i256;
    v5.i1 = lt v4 8.i256;
    br v5 block1 block2;
block2:
    return v3;
}

func private %local_a(v0.i256) -> i256 {
block0:
    jump block1;
block1:
    v1.i256 = phi (0.i256 block0) (v4 block1);
    v2.i256 = phi (v0 block0) (v3 block1);
    mstore 0.i256 v2 i256;
    v3.i256 = evm_keccak256 0.i256 32.i256;
    v4.i256 = add v1 1.i256;
    v5.i1 = lt v4 8.i256;
    br v5 block1 block2;
block2:
    return v3;
}

func private %local_b(v0.i256) -> i256 {
block0:
    jump block1;
block1:
    v1.i256 = phi (0.i256 block0) (v4 block1);
    v2.i256 = phi (v0 block0) (v3 block1);
    mstore 0.i256 v2 i256;
    v3.i256 = evm_keccak256 0.i256 32.i256;
    v4.i256 = add v1 1.i256;
    v5.i1 = lt v4 8.i256;
    br v5 block1 block2;
block2:
    return v3;
}

func public %rt_a() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = call %local_a v0;
    br_table v0 block4 (0.i256 block1) (1.i256 block2) (2.i256 block3);
block1:
    v2.i256 = call %shared v1;
    mstore 0.i256 v2 i256;
    evm_return 0.i256 32.i256;
block2:
    v3.i256 = call %shared v1;
    mstore 0.i256 v3 i256;
    evm_return 0.i256 32.i256;
block3:
    mstore 0.i256 v1 i256;
    evm_return 0.i256 32.i256;
block4:
    evm_revert 0.i256 0.i256;
}

func public %rt_b() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = call %local_b v0;
    br_table v0 block4 (0.i256 block1) (1.i256 block2) (2.i256 block3);
block1:
    v2.i256 = call %shared v1;
    mstore 0.i256 v2 i256;
    evm_return 0.i256 32.i256;
block2:
    v3.i256 = call %shared v1;
    mstore 0.i256 v3 i256;
    evm_return 0.i256 32.i256;
block3:
    mstore 0.i256 v1 i256;
    evm_return 0.i256 32.i256;
block4:
    evm_revert 0.i256 0.i256;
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
    // Each contract calls %shared in 2 of 3 switch arms -> freq = 2/3 per
    // contract -> total freq = 4/3 (> 1.0 for %local_a / %local_b!), across
    // 2 deployed copies -> effective gas/byte = (4/3)/2 = 2/3 < 1.0.
    // Give each section just enough headroom for ONE unrolled loop (not two).
    let module = parse(src);
    let shared = find_func(&module, "shared");
    let local_a = find_func(&module, "local_a");
    let local_b = find_func(&module, "local_b");

    let one_unroll_bytes = module.func_store.view(local_a, |f| {
        super::estimate_loop_unroll_costs(f, sonatina_ir::module::FuncHints::empty())[0]
            .1
            .bytes_added as usize
    });
    let sections = collect_runtime_sections(&module);
    let base_sec_bytes: usize = sections[0]
        .funcs
        .iter()
        .map(|&f| {
            module.func_store.view(f, |func| {
                estimate_function_bytes(func, RunsTarget::MaxRuntime)
            })
        })
        .sum();
    // Budget allows 1 unroll per section, not 2.
    let tight_budget = base_sec_bytes + one_unroll_bytes + one_unroll_bytes / 2;

    run_loop_unroll_for_policy(
        &module,
        EvmCostPolicy::max_runtime(),
        &RuntimeSizeBudget::uniform(tight_budget),
    );

    assert_eq!(
        count_loops(&module, local_a),
        0,
        "section-local hot loop %local_a (1.0 gas/byte) must unroll before 2-copy %shared (0.67 gas/byte)"
    );
    assert_eq!(
        count_loops(&module, local_b),
        0,
        "section-local hot loop %local_b (1.0 gas/byte) must unroll before 2-copy %shared (0.67 gas/byte)"
    );
    assert_eq!(
        count_loops(&module, shared),
        1,
        "2-copy %shared must remain rolled when tight per-section budgets are better spent on local loops"
    );
}

#[test]
fn runs_policy_honors_never_unroll_hint() {
    use crate::{
        isa::evm::EvmCostPolicy,
        optim::loop_unroll::{RuntimeSizeBudget, run_loop_unroll_for_policy},
    };
    use sonatina_ir::{LoopUnrollHint, cfg::ControlFlowGraph};

    let src = r#"
target = "evm-ethereum-osaka"

func public %entry() -> i256 {
block0:
    jump block1;
block1:
    v0.i256 = phi (0.i256 block0) (v2 block1);
    v1.i256 = phi (0.i256 block0) (v3 block1);
    v2.i256 = add v0 1.i256;
    v3.i256 = add v1 v2;
    v4.i1 = lt v2 4.i256;
    br v4 block1 block2;
block2:
    return v3;
}

object @Contract {
  section runtime {
    entry %entry;
  }
}
"#;
    let parsed = parse_module(src).expect("module parses");
    let entry = parsed
        .module
        .funcs()
        .into_iter()
        .find(|&f| parsed.module.ctx.func_sig(f, |s| s.name() == "entry"))
        .unwrap();
    parsed.module.func_store.modify(entry, |func| {
        let mut cfg = ControlFlowGraph::new();
        cfg.compute(func);
        let mut dom = DomTree::new();
        dom.compute(&cfg);
        let mut lpt = LoopTree::new();
        lpt.compute(&cfg, &dom);
        let lp = lpt.loops().next().expect("loop exists");
        let header = lpt.loop_header(lp);
        func.set_loop_unroll_hint(header, LoopUnrollHint::Never);
    });

    run_loop_unroll_for_policy(
        &parsed.module,
        EvmCostPolicy::max_runtime(),
        &RuntimeSizeBudget::uniform(24_576),
    );
    assert_eq!(
        count_loops(&parsed.module, entry),
        1,
        "LoopUnrollHint::Never must prevent policy-driven unrolling"
    );
}
