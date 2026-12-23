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

fn plan_and_unroll_bounded(func: &mut Function) -> Option<BoundedPlan> {
    let mut cfg = ControlFlowGraph::new();
    let mut domtree = DomTree::new();
    let mut lpt = LoopTree::new();
    cfg.compute(func);
    domtree.compute(&cfg);
    lpt.compute(&cfg, &domtree);
    let lp = lpt.loops().next()?;
    let plan = plan_bounded(
        func,
        &cfg,
        &domtree,
        &lpt,
        lp,
        MAX_GENERAL_UNROLLED_INSTS,
        MAX_GENERAL_FUNC_INSTS,
    )?;
    unroll_bounded(func, &plan);
    Some(plan)
}

fn assert_bounded_equiv_imms(src: &str, name: &str, cases: &[Vec<Immediate>]) -> BoundedPlan {
    let baseline = parse(src);
    let unrolled = parse(src);
    let f_unrolled = find_func(&unrolled, name);
    let plan = unrolled.func_store.modify(f_unrolled, |func| {
        plan_and_unroll_bounded(func).unwrap_or_else(|| panic!("expected %{name} to plan bounded"))
    });
    verify_module_or_panic(
        &unrolled,
        &VerifierConfig::for_level(VerificationLevel::Full),
    );
    assert_eq!(
        count_loops(&unrolled, f_unrolled),
        0,
        "expected no remaining loops in %{name}"
    );

    // Verify the emitted BrTable has explicit keys `0..=(end - 2)` and a default.
    unrolled.func_store.view(f_unrolled, |func| {
        use sonatina_ir::inst::control_flow::BranchKind;
        let br_tables: Vec<_> = func
            .layout
            .iter_block()
            .filter_map(|b| {
                let term = func.layout.last_inst_of(b)?;
                let BranchKind::BrTable(t) = func.dfg.branch_info(term)?.branch_kind() else {
                    return None;
                };
                Some((t.table().len(), t.default().is_some()))
            })
            .collect();
        assert_eq!(
            br_tables,
            vec![(plan.end - 1, true)],
            "expected one BrTable with end-1 explicit keys + default in %{name}"
        );
    });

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

    for args in cases {
        base_machine.clear_state();
        opt_machine.clear_state();
        let eval_args: Vec<_> = args.iter().copied().map(EvalValue::Imm).collect();
        let expected = base_machine.run(f_base, eval_args.clone());
        let actual = opt_machine.run(f_opt, eval_args);
        assert_eq!(
            actual, expected,
            "mismatch for %{name} on args {args:?}: unrolled={actual:?}, rolled={expected:?}"
        );
    }

    plan
}

fn bounded_loop_with_setup_src(end: usize) -> String {
    format!(
        r#"
target = "evm-ethereum-osaka"

func public %ladder(v0.i256, v1.i256) -> i256 {{
block0:
    v2.i1 = lt v0 {end}.i256;
    br v2 block1 block4;

block1:
    v10.i256 = add v1 1000.i256;
    jump block2;

block2:
    v3.i256 = phi (v0 block1) (v6 block3);
    v4.i256 = phi (v10 block1) (v5 block3);
    v7.i256 = mul v4 3.i256;
    v5.i256 = add v7 v3;
    v6.i256 = add v3 1.i256;
    v8.i1 = lt v6 {end}.i256;
    br v8 block3 block4;

block3:
    jump block2;

block4:
    v9.i256 = phi (v1 block0) (v5 block2);
    return v9;
}}
"#
    )
}

#[test]
fn exec_bounded_ends_2_3_4_15_16_and_reject_17() {
    use sonatina_ir::{I256, U256};

    for end in [2usize, 3, 4, 15, 16] {
        let src = bounded_loop_with_setup_src(end);
        let starts = [
            U256::from(0u64),
            U256::from(1u64),
            U256::from((end - 1) as u64),
            U256::from(end as u64),
            U256::from((end + 1) as u64),
            U256::MAX,
        ];
        let cases: Vec<Vec<Immediate>> = starts
            .into_iter()
            .map(|s| {
                vec![
                    Immediate::I256(I256::from_u256(s)),
                    Immediate::I256(I256::from(17u64)),
                ]
            })
            .collect();
        let plan = assert_bounded_equiv_imms(&src, "ladder", &cases);
        assert_eq!(plan.end, end);
        assert!(!plan.dispatch_needs_split);
        assert!(plan.backedge.is_some());
    }

    // Negative boundary checks: end = 17 and end = 1 must be rejected.
    for bad_end in [1usize, 17] {
        let src = bounded_loop_with_setup_src(bad_end);
        let module = parse(&src);
        let f = find_func(&module, "ladder");
        module.func_store.modify(f, |func| {
            assert!(
                plan_and_unroll_bounded(func).is_none(),
                "end = {bad_end} must be rejected by plan_bounded"
            );
        });
    }
}

#[test]
fn exec_bounded_direct_guard_split_self_loop_and_narrow_i8() {
    // 1. Direct `guard -> header` without separate setup block (`dispatch_needs_split == true`)
    //    and self-loop (`backedge == None`), plus `gt(end, start)` and narrow `i8` IV.
    let src = r#"
target = "evm-ethereum-osaka"

func public %narrow(v0.i8, v1.i64) -> i64 {
block0:
    v2.i1 = gt 15.i8 v0;
    br v2 block1 block2;

block1:
    v3.i8 = phi (v0 block0) (v6 block1);
    v4.i64 = phi (v1 block0) (v5 block1);
    v7.i64 = zext v3 i64;
    v8.i64 = mul v4 5.i64;
    v5.i64 = add v8 v7;
    v6.i8 = add v3 1.i8;
    v9.i1 = lt v6 15.i8;
    br v9 block1 block2;

block2:
    v10.i64 = phi (v1 block0) (v5 block1);
    return v10;
}
"#;
    let starts: [u8; 6] = [0, 1, 14, 15, 16, 255];
    let cases: Vec<Vec<Immediate>> = starts
        .into_iter()
        .map(|s| vec![Immediate::I8(s as i8), Immediate::I64(9)])
        .collect();
    let plan = assert_bounded_equiv_imms(src, "narrow", &cases);
    assert_eq!(plan.end, 15);
    assert!(plan.dispatch_needs_split);
    assert!(plan.backedge.is_none());
}

#[test]
fn bounded_ladder_keeps_a_distinct_skip_path() {
    use sonatina_ir::I256;

    // The start fits a compact table, but its default cannot jump to
    // the exit: a zero-trip call must still compute the other result.
    let src = r#"
target = "evm-ethereum-osaka"
func public %f(v0.i256) -> i256 {
block0:
    v1.i256 = and v0 15.i256;
    v2.i1 = lt v1 14.i256;
    br v2 block1 block2;
block1:
    v3.i256 = phi (v1 block0) (v4 block1);
    v4.i256 = add v3 1.i256;
    v5.i1 = lt v4 14.i256;
    br v5 block1 block3;
block2:
    v6.i256 = add v0 100.i256;
    jump block3;
block3:
    v7.i256 = phi (v4 block1) (v6 block2);
    return v7;
}
"#;
    let cases = [0u64, 13, 14, 15, 31].map(|x| vec![Immediate::I256(I256::from(x))]);
    let plan = assert_bounded_equiv_imms(src, "f", &cases);
    assert!(plan.dispatch_needs_split);

    // With the last step as default, 9 steps give the 8 keys needed
    // for a compact table. At 8 steps size mode uses linear dispatch.
    use crate::{
        isa::evm::{ABS16_DISPATCH_BYTES, RunsTarget},
        optim::evm_cost::{BR_BYTES, JUMP_BYTES, JUMPDEST_BYTES},
    };
    // Six DUPs, PUSH0, six PUSH1s, seven tests and the default jump.
    let linear = 6 + 1 + 6 * 2 + 7 * (1 + BR_BYTES) + JUMP_BYTES;
    for (end, expected) in [(8, linear), (9, ABS16_DISPATCH_BYTES)] {
        let module = parse(&src.replace("14.i256", &format!("{end}.i256")));
        module.func_store.modify(find_func(&module, "f"), |func| {
            let plan = plan_and_unroll_bounded(func).unwrap();
            assert!(plan.dispatch_needs_split);
            let bytes = runs::estimated_dispatch_bytes(func, &plan, RunsTarget::Finite(0));
            assert_eq!(bytes, JUMPDEST_BYTES + expected, "end = {end}");
        });
    }
}

#[test]
fn exec_bounded_taken_only_setup_not_executed_on_skip_and_overlapping_stores() {
    use sonatina_ir::{I256, U256};

    // Taken-only setup writes a marker `0xaa` at ptr+0; the loop writes overlapping
    // bytes/words at ptr+1..ptr+8 and ptr+0..ptr+8; skip must leave ptr+0 untouched (0).
    let src = r#"
target = "evm-ethereum-osaka"

func public %mem_ladder(v0.i256, v1.i64) -> i64 {
block0:
    v2.*i64 = alloca i64;
    mstore v2 0.i64 i64;
    v3.i1 = lt v0 4.i256;
    br v3 block1 block4;

block1:
    mstore v2 77.i64 i64;
    jump block2;

block2:
    v4.i256 = phi (v0 block1) (v8 block3);
    v5.i64 = phi (v1 block1) (v7 block3);
    v6.i64 = mload v2 i64;
    v11.i64 = trunc v4 i64;
    v12.i64 = add v6 v5;
    v7.i64 = add v12 v11;
    mstore v2 v7 i64;
    v8.i256 = add v4 1.i256;
    v9.i1 = lt v8 4.i256;
    br v9 block3 block4;

block3:
    jump block2;

block4:
    v10.i64 = mload v2 i64;
    return v10;
}
"#;
    let starts = [
        U256::from(0u64),
        U256::from(1u64),
        U256::from(3u64),
        U256::from(4u64),
        U256::from(5u64),
        U256::MAX,
    ];
    let cases: Vec<Vec<Immediate>> = starts
        .into_iter()
        .map(|s| vec![Immediate::I256(I256::from_u256(s)), Immediate::I64(10)])
        .collect();
    assert_bounded_equiv_imms(src, "mem_ladder", &cases);
}

#[test]
fn exec_bounded_simultaneous_swapped_and_shadowed_carries_and_live_outs() {
    use sonatina_ir::{I256, U256};

    // Simultaneous swap between `a` and `b`, shadowed `prev_iv` carrying previous `iv`,
    // unrelated third exit predecessor, and live-out `iv`, `next`, pre-step `a`, and
    // post-step `b_next` all distinguished in exit phis!
    let src = r#"
target = "evm-ethereum-osaka"

func public %multi(v0.i256, v1.i256, v2.i256, v3.i1) -> i256 {
block0:
    br v3 block5 block1;

block5:
    jump block4;

block1:
    v4.i1 = lt v0 4.i256;
    br v4 block2 block4;

block2:
    jump block3;

block3:
    v10.i256 = phi (v0 block2) (v15 block3);
    v11.i256 = phi (v1 block2) (v12 block3);
    v12.i256 = phi (v2 block2) (v14 block3);
    v13.i256 = phi (99.i256 block2) (v10 block3);
    v16.i256 = add v11 v10;
    v14.i256 = add v16 v13;
    v15.i256 = add v10 1.i256;
    v17.i1 = lt v15 4.i256;
    br v17 block3 block4;

block4:
    v20.i256 = phi (v0 block1) (v10 block3) (777.i256 block5);
    v21.i256 = phi (v0 block1) (v15 block3) (888.i256 block5);
    v22.i256 = phi (v1 block1) (v11 block3) (111.i256 block5);
    v23.i256 = phi (v2 block1) (v14 block3) (222.i256 block5);
    v24.i256 = phi (99.i256 block1) (v13 block3) (333.i256 block5);
    v25.i256 = mul v20 100000.i256;
    v26.i256 = mul v21 10000.i256;
    v27.i256 = mul v22 100.i256;
    v28.i256 = add v25 v26;
    v29.i256 = add v28 v27;
    v30.i256 = add v29 v23;
    v31.i256 = add v30 v24;
    return v31;
}
"#;
    // Note: `sonatina-interpreter` evaluates a block's phis sequentially rather than
    // simultaneously, so on a self-loop where phi `v13` reads earlier phi `v10`, we
    // verify the unrolled IR directly against exact SSA reference semantics here (and
    // cross-check rolled vs unrolled simultaneous swaps end-to-end in REVM).
    let unrolled = parse(src);
    let f_unrolled = find_func(&unrolled, "multi");
    let plan = unrolled.func_store.modify(f_unrolled, |func| {
        plan_and_unroll_bounded(func).expect("expected %multi to plan bounded")
    });
    assert_eq!(plan.carries.len(), 3);
    assert_eq!(plan.exit_inputs.len(), 5);
    verify_module_or_panic(
        &unrolled,
        &VerifierConfig::for_level(VerificationLevel::Full),
    );
    assert_eq!(count_loops(&unrolled, f_unrolled), 0);

    let mut opt_machine = Machine::new(unrolled);
    let f_opt = opt_machine
        .funcs
        .keys()
        .copied()
        .find(|&f| {
            opt_machine
                .module_ctx
                .func_sig(f, |sig| sig.name() == "multi")
        })
        .unwrap();

    for &flag in &[false, true] {
        for s in [
            U256::from(0u64),
            U256::from(1u64),
            U256::from(3u64),
            U256::from(4u64),
            U256::from(5u64),
            U256::MAX,
        ] {
            let expected = if flag {
                let v20 = U256::from(777u64);
                let v21 = U256::from(888u64);
                let v22 = U256::from(111u64);
                let v23 = U256::from(222u64);
                let v24 = U256::from(333u64);
                v20.overflowing_mul(U256::from(100_000u64))
                    .0
                    .overflowing_add(v21.overflowing_mul(U256::from(10_000u64)).0)
                    .0
                    .overflowing_add(v22.overflowing_mul(U256::from(100u64)).0)
                    .0
                    .overflowing_add(v23)
                    .0
                    .overflowing_add(v24)
                    .0
            } else if s >= U256::from(4u64) {
                let v20 = s;
                let v21 = s;
                let v22 = U256::from(3u64);
                let v23 = U256::from(7u64);
                let v24 = U256::from(99u64);
                v20.overflowing_mul(U256::from(100_000u64))
                    .0
                    .overflowing_add(v21.overflowing_mul(U256::from(10_000u64)).0)
                    .0
                    .overflowing_add(v22.overflowing_mul(U256::from(100u64)).0)
                    .0
                    .overflowing_add(v23)
                    .0
                    .overflowing_add(v24)
                    .0
            } else {
                let mut iv = s.as_u64();
                let mut a = 3u64;
                let mut b = 7u64;
                let mut prev_iv = 99u64;
                loop {
                    let b_next = a + iv + prev_iv;
                    let next_iv = iv + 1;
                    if next_iv < 4 {
                        // Simultaneous phi updates:
                        let (new_iv, new_a, new_b, new_prev_iv) = (next_iv, b, b_next, iv);
                        iv = new_iv;
                        a = new_a;
                        b = new_b;
                        prev_iv = new_prev_iv;
                    } else {
                        break U256::from(
                            iv * 100_000 + next_iv * 10_000 + a * 100 + b_next + prev_iv,
                        );
                    }
                }
            };

            opt_machine.clear_state();
            let actual = opt_machine.run(
                f_opt,
                vec![
                    EvalValue::Imm(Immediate::I256(I256::from_u256(s))),
                    EvalValue::Imm(Immediate::I256(I256::from(3u64))),
                    EvalValue::Imm(Immediate::I256(I256::from(7u64))),
                    EvalValue::Imm(Immediate::I1(flag)),
                ],
            );
            assert_eq!(
                actual,
                EvalValue::Imm(Immediate::I256(I256::from_u256(expected))),
                "mismatch for %multi (flag={flag}, start={s})"
            );
        }
    }
}

#[test]
fn exec_bounded_trapping_step_zero_does_not_trap_on_later_start_or_skip() {
    // `udiv v1 v_iv` traps if step 0 executes (`iv == 0`), but must NOT trap when
    // `start >= 1` or on skip (`start >= 4`).
    let src = r#"
target = "evm-ethereum-osaka"

func public %div_loop(v0.i64, v1.i64) -> i64 {
block0:
    v2.i1 = lt v0 4.i64;
    br v2 block1 block2;

block1:
    v3.i64 = phi (v0 block0) (v6 block1);
    v4.i64 = phi (v1 block0) (v5 block1);
    v7.i64 = udiv v4 v3;
    v5.i64 = add v4 v7;
    v6.i64 = add v3 1.i64;
    v8.i1 = lt v6 4.i64;
    br v8 block1 block2;

block2:
    v9.i64 = phi (v1 block0) (v5 block1);
    return v9;
}
"#;
    let cases: Vec<Vec<Immediate>> = [1i64, 2, 3, 4, 5, i64::MAX, -1]
        .into_iter()
        .map(|s| vec![Immediate::I64(s), Immediate::I64(120)])
        .collect();
    assert_bounded_equiv_imms(src, "div_loop", &cases);
}

#[test]
fn exec_bounded_direct_non_phi_exit_use() {
    use sonatina_ir::{I256, U256};

    // Guard skips to `block3`; `block2` has `block1` as its sole predecessor and uses
    // loop-defined `v4`, `v6`, `v5` directly without phis.
    let src = r#"
target = "evm-ethereum-osaka"

func public %direct_exit(v0.i256, v1.i256) -> i256 {
block0:
    v2.i1 = lt v0 4.i256;
    br v2 block1 block3;

block1:
    v4.i256 = phi (v0 block0) (v6 block1);
    v5.i256 = phi (v1 block0) (v7 block1);
    v7.i256 = add v5 v4;
    v6.i256 = add v4 1.i256;
    v8.i1 = lt v6 4.i256;
    br v8 block1 block2;

block2:
    v9.i256 = add v7 v4;
    v10.i256 = add v9 v6;
    return v10;

block3:
    return v1;
}
"#;
    let cases: Vec<Vec<Immediate>> = [0u64, 1, 3, 4, 5]
        .into_iter()
        .map(|s| {
            vec![
                Immediate::I256(I256::from(s)),
                Immediate::I256(I256::from(11u64)),
            ]
        })
        .chain(std::iter::once(vec![
            Immediate::I256(I256::from_u256(U256::MAX)),
            Immediate::I256(I256::from(11u64)),
        ]))
        .collect();
    assert_bounded_equiv_imms(src, "direct_exit", &cases);
}

#[test]
fn bounded_rejects_unsafe_shapes() {
    let cases = [
        (
            "unchecked_do_while_no_entry_guard",
            r#"
target = "evm-ethereum-osaka"
func public %f(v0.i256, v1.i256) -> i256 {
block0:
    jump block1;
block1:
    v2.i256 = phi (v0 block0) (v4 block1);
    v3.i256 = phi (v1 block0) (v5 block1);
    v5.i256 = add v3 v2;
    v4.i256 = add v2 1.i256;
    v6.i1 = lt v4 4.i256;
    br v6 block1 block2;
block2:
    return v5;
}
"#,
        ),
        (
            "guard_end_mismatch",
            r#"
target = "evm-ethereum-osaka"
func public %f(v0.i256, v1.i256) -> i256 {
block0:
    v9.i1 = lt v0 5.i256;
    br v9 block1 block2;
block1:
    v2.i256 = phi (v0 block0) (v4 block1);
    v3.i256 = phi (v1 block0) (v5 block1);
    v5.i256 = add v3 v2;
    v4.i256 = add v2 1.i256;
    v6.i1 = lt v4 4.i256;
    br v6 block1 block2;
block2:
    v7.i256 = phi (v1 block0) (v5 block1);
    return v7;
}
"#,
        ),
        (
            "guard_ne_instead_of_lt",
            r#"
target = "evm-ethereum-osaka"
func public %f(v0.i256, v1.i256) -> i256 {
block0:
    v9.i1 = ne v0 4.i256;
    br v9 block1 block2;
block1:
    v2.i256 = phi (v0 block0) (v4 block1);
    v3.i256 = phi (v1 block0) (v5 block1);
    v5.i256 = add v3 v2;
    v4.i256 = add v2 1.i256;
    v6.i1 = lt v4 4.i256;
    br v6 block1 block2;
block2:
    v7.i256 = phi (v1 block0) (v5 block1);
    return v7;
}
"#,
        ),
        (
            "guard_signed_slt",
            r#"
target = "evm-ethereum-osaka"
func public %f(v0.i256, v1.i256) -> i256 {
block0:
    v9.i1 = slt v0 4.i256;
    br v9 block1 block2;
block1:
    v2.i256 = phi (v0 block0) (v4 block1);
    v3.i256 = phi (v1 block0) (v5 block1);
    v5.i256 = add v3 v2;
    v4.i256 = add v2 1.i256;
    v6.i1 = lt v4 4.i256;
    br v6 block1 block2;
block2:
    v7.i256 = phi (v1 block0) (v5 block1);
    return v7;
}
"#,
        ),
        (
            "checked_uaddo_iv",
            r#"
target = "evm-ethereum-osaka"
func public %f(v0.i256, v1.i256) -> i256 {
block0:
    v9.i1 = lt v0 4.i256;
    br v9 block1 block2;
block1:
    v2.i256 = phi (v0 block0) (v4 block1);
    v3.i256 = phi (v1 block0) (v5 block1);
    v5.i256 = add v3 v2;
    (v4.i256, v10.i1) = uaddo v2 1.i256;
    v6.i1 = lt v4 4.i256;
    br v6 block1 block2;
block2:
    v7.i256 = phi (v1 block0) (v5 block1);
    return v7;
}
"#,
        ),
        (
            "stride_two_iv",
            r#"
target = "evm-ethereum-osaka"
func public %f(v0.i256, v1.i256) -> i256 {
block0:
    v9.i1 = lt v0 4.i256;
    br v9 block1 block2;
block1:
    v2.i256 = phi (v0 block0) (v4 block1);
    v3.i256 = phi (v1 block0) (v5 block1);
    v5.i256 = add v3 v2;
    v4.i256 = add v2 2.i256;
    v6.i1 = lt v4 4.i256;
    br v6 block1 block2;
block2:
    v7.i256 = phi (v1 block0) (v5 block1);
    return v7;
}
"#,
        ),
        (
            "loop_local_alloca",
            r#"
target = "evm-ethereum-osaka"
func public %f(v0.i256, v1.i256) -> i256 {
block0:
    v9.i1 = lt v0 4.i256;
    br v9 block1 block2;
block1:
    v2.i256 = phi (v0 block0) (v4 block1);
    v3.i256 = phi (v1 block0) (v5 block1);
    v11.*i256 = alloca i256;
    mstore v11 v3 i256;
    v5.i256 = mload v11 i256;
    v4.i256 = add v2 1.i256;
    v6.i1 = lt v4 4.i256;
    br v6 block1 block2;
block2:
    v7.i256 = phi (v1 block0) (v5 block1);
    return v7;
}
"#,
        ),
        (
            "internal_diamond",
            r#"
target = "evm-ethereum-osaka"
func public %f(v0.i256, v1.i256) -> i256 {
block0:
    v9.i1 = lt v0 4.i256;
    br v9 block1 block5;
block1:
    v2.i256 = phi (v0 block0) (v4 block4);
    v3.i256 = phi (v1 block0) (v5 block4);
    v10.i1 = eq v2 1.i256;
    br v10 block2 block3;
block2:
    v11.i256 = add v3 10.i256;
    jump block4;
block3:
    v12.i256 = add v3 20.i256;
    jump block4;
block4:
    v5.i256 = phi (v11 block2) (v12 block3);
    v4.i256 = add v2 1.i256;
    v6.i1 = lt v4 4.i256;
    br v6 block1 block5;
block5:
    v7.i256 = phi (v1 block0) (v5 block4);
    return v7;
}
"#,
        ),
        (
            "non_empty_backedge_block",
            r#"
target = "evm-ethereum-osaka"
func public %f(v0.i256, v1.i256) -> i256 {
block0:
    v9.i1 = lt v0 4.i256;
    br v9 block1 block3;
block1:
    v2.i256 = phi (v0 block0) (v4 block2);
    v3.i256 = phi (v1 block0) (v5 block2);
    v4.i256 = add v2 1.i256;
    v6.i1 = lt v4 4.i256;
    br v6 block2 block3;
block2:
    v5.i256 = add v3 v2;
    jump block1;
block3:
    v7.i256 = phi (v1 block0) (v3 block1);
    return v7;
}
"#,
        ),
    ];

    for (name, src) in cases {
        let module = parse(src);
        let f = find_func(&module, "f");
        module.func_store.modify(f, |func| {
            assert!(
                plan_and_unroll_bounded(func).is_none(),
                "expected bounded recognizer to reject {name}"
            );
        });
    }
}

#[test]
fn bounded_policy_hints_idempotence_and_non_policy_unchanged() {
    use crate::isa::evm::{EvmCostPolicy, RunsTarget};
    use sonatina_ir::LoopUnrollHint;

    let src = r#"
target = "evm-ethereum-osaka"

func public %entry() {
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
    v4.i256 = phi (v1 block1) (v7 block3);
    v5.i256 = phi (v2 block1) (v8 block3);
    v6.i8 = trunc v5 i8;
    evm_mstore8 39.i256 v6;
    mstore 64.i256 v4 i256;
    v7.i256 = evm_keccak256 0.i256 96.i256;
    v8.i256 = add v5 1.i256;
    v9.i1 = lt v8 15.i256;
    br v9 block3 block4;
block3:
    jump block2;
block4:
    v10.i256 = phi (v1 block0) (v7 block2);
    mstore 0.i256 v10 i256;
    evm_return 0.i256 32.i256;
}

object @Contract {
  section runtime {
    entry %entry;
  }
}
"#;

    // 1. Non-policy `LoopUnroll::default()` (O2 / pre-growth) and `LoopUnroll::small()` (Os)
    //    must leave runtime-start bounded loops untouched, even with `LoopUnrollHint::Always`!
    for small in [false, true] {
        let module = parse(src);
        let entry = find_func(&module, "entry");
        module.func_store.modify(entry, |func| {
            let mut cfg = ControlFlowGraph::new();
            let mut dom = DomTree::new();
            let mut lpt = LoopTree::new();
            cfg.compute(func);
            dom.compute(&cfg);
            lpt.compute(&cfg, &dom);
            let header = lpt.loop_header(lpt.loops().next().unwrap());
            func.set_loop_unroll_hint(header, LoopUnrollHint::Always);
            let mut pass = if small {
                LoopUnroll::small()
            } else {
                LoopUnroll::default()
            };
            assert!(
                !pass.run(func),
                "non-policy LoopUnroll(small={small}) must not transform bounded ladder"
            );
        });
        assert_eq!(count_loops(&module, entry), 1);
    }

    // 1b. Native O2 and size pipelines must leave runtime-start bounded loops untouched.
    {
        use crate::{compile::OptLevel, optim::pipeline::Pipeline};
        for pipeline in [Pipeline::native(OptLevel::O2), Pipeline::size()] {
            let mut module = parse(src);
            let entry = find_func(&module, "entry");
            pipeline.run(&mut module);
            assert_eq!(
                count_loops(&module, entry),
                1,
                "native/size pipeline must leave runtime-start bounded loop untouched"
            );
        }
    }

    // 2. `LoopUnrollHint::Never` blocks policy-driven bounded unrolling even at MaxRuntime.
    {
        let module = parse(src);
        let entry = find_func(&module, "entry");
        module.func_store.modify(entry, |func| {
            let mut cfg = ControlFlowGraph::new();
            let mut dom = DomTree::new();
            let mut lpt = LoopTree::new();
            cfg.compute(func);
            dom.compute(&cfg);
            lpt.compute(&cfg, &dom);
            let header = lpt.loop_header(lpt.loops().next().unwrap());
            func.set_loop_unroll_hint(header, LoopUnrollHint::Never);
        });
        let stats = run_loop_unroll_for_policy(
            &module,
            EvmCostPolicy::max_runtime(),
            &RuntimeSizeBudget::uniform(24_576),
        );
        assert_eq!(stats.unrolled_loops, 0);
        assert_eq!(count_loops(&module, entry), 1);
    }

    // 3. `LoopUnrollHint::Always` prioritizes eligible bounded loop under Finite(50),
    //    clears consumed hint, respects RuntimeSizeBudget, and never forces Finite(0).
    {
        // Tight budget rejects even with `Always`.
        let module = parse(src);
        let entry = find_func(&module, "entry");
        module.func_store.modify(entry, |func| {
            let mut cfg = ControlFlowGraph::new();
            let mut dom = DomTree::new();
            let mut lpt = LoopTree::new();
            cfg.compute(func);
            dom.compute(&cfg);
            lpt.compute(&cfg, &dom);
            let header = lpt.loop_header(lpt.loops().next().unwrap());
            func.set_loop_unroll_hint(header, LoopUnrollHint::Always);
        });
        let tight_stats = run_loop_unroll_for_policy(
            &module,
            EvmCostPolicy::for_target(RunsTarget::Finite(50)),
            &RuntimeSizeBudget::uniform(10),
        );
        assert_eq!(tight_stats.unrolled_loops, 0);
        assert_eq!(count_loops(&module, entry), 1);

        // Min-size policy `Finite(0)` never grows even with `Always`.
        let min_stats = run_loop_unroll_for_policy(
            &module,
            EvmCostPolicy::for_target(RunsTarget::Finite(0)),
            &RuntimeSizeBudget::uniform(24_576),
        );
        assert_eq!(min_stats.unrolled_loops, 0);
        assert_eq!(count_loops(&module, entry), 1);

        // Generous budget at Finite(50) unrolls because of `Always`, clears hint,
        // and a repeated pass is idempotent.
        let ok_stats = run_loop_unroll_for_policy(
            &module,
            EvmCostPolicy::for_target(RunsTarget::Finite(50)),
            &RuntimeSizeBudget::uniform(24_576),
        );
        assert_eq!(ok_stats.unrolled_loops, 1);
        assert_eq!(count_loops(&module, entry), 0);
        verify_module_or_panic(&module, &VerifierConfig::for_level(VerificationLevel::Full));
        module.func_store.view(entry, |func| {
            assert!(
                !func.has_loop_unroll_hints(),
                "consumed LoopUnrollHint::Always must be cleared after bounded unroll"
            );
        });

        let repeat_stats = run_loop_unroll_for_policy(
            &module,
            EvmCostPolicy::max_runtime(),
            &RuntimeSizeBudget::uniform(24_576),
        );
        assert!(!repeat_stats.changed);
        assert_eq!(repeat_stats.unrolled_loops, 0);
    }
}

#[test]
fn bounded_ladders_share_the_section_budget_at_packed_table_cost() {
    use crate::{
        isa::evm::{EvmCostPolicy, RunsTarget},
        optim::evm_cost::estimate_function_bytes,
    };
    use sonatina_ir::module::FuncHints;

    // The first table must still be priced as one dispatch when the
    // section is remeasured before selecting the second loop.
    let module = parse(
        r#"
target = "evm-ethereum-osaka"
func public %entry() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = and v0 15.i256;
    v2.i1 = lt v1 15.i256;
    br v2 block1 block2;
block1:
    v3.i256 = phi (v1 block0) (v4 block1);
    mstore 0.i256 v3 i256;
    v4.i256 = add v3 1.i256;
    v5.i1 = lt v4 15.i256;
    br v5 block1 block2;
block2:
    v6.i256 = evm_calldata_load 32.i256;
    v12.i256 = evm_byte 0.i256 v6;
    v7.i256 = shr 4.i256 v12;
    v8.i1 = lt v7 15.i256;
    br v8 block3 block4;
block3:
    v9.i256 = phi (v7 block2) (v10 block3);
    mstore 32.i256 v9 i256;
    v10.i256 = add v9 1.i256;
    v11.i1 = lt v10 15.i256;
    br v11 block3 block4;
block4:
    evm_return 0.i256 64.i256;
}
object @Contract {
    section runtime {
        entry %entry;
    }
}
"#,
    );
    let entry = find_func(&module, "entry");
    let policy = EvmCostPolicy::for_runs(200);
    let (base, growth) = module.func_store.view(entry, |func| {
        let costs = estimate_loop_unroll_costs(func, FuncHints::empty());
        assert_eq!(costs.len(), 2);
        let growth = costs
            .iter()
            .map(|(_, cost)| usize::try_from(cost.bytes_added).unwrap())
            .sum::<usize>();
        (
            estimate_function_bytes(func, RunsTarget::Finite(200)),
            growth,
        )
    });
    let tight = run_loop_unroll_for_policy(&module, policy, &RuntimeSizeBudget::uniform(base));
    assert_eq!(tight.unrolled_loops, 0);
    let stats =
        run_loop_unroll_for_policy(&module, policy, &RuntimeSizeBudget::uniform(base + growth));
    assert_eq!(stats.unrolled_loops, 2, "{stats:?}");
    assert_eq!(count_loops(&module, entry), 0);
    module.func_store.view(entry, |func| {
        use sonatina_ir::inst::control_flow::BranchKind;
        let mut tables = 0;
        for block in func.layout.iter_block() {
            let term = func.layout.last_inst_of(block).unwrap();
            if let Some(branch) = func.dfg.branch_info(term) {
                match branch.branch_kind() {
                    BranchKind::Br(_) => panic!("unexpected separate entry guard"),
                    BranchKind::BrTable(table) => {
                        assert_eq!(table.table().len(), 15);
                        tables += 1;
                    }
                    BranchKind::Jump(_) => {}
                }
            }
        }
        assert_eq!(tables, 2);
    });
    verify_module_or_panic(&module, &VerifierConfig::for_level(VerificationLevel::Full));
}

#[test]
fn bounded_cold_func_and_shared_section_copies_cost_controls() {
    use crate::{
        isa::evm::{EvmCostPolicy, RunsTarget},
        optim::evm_cost::{collect_runtime_sections, estimate_function_bytes},
    };
    use sonatina_ir::module::FuncHints;

    // 1. COLD discount applies once (~16x breakeven shift, not 256x).
    let cold_src = r#"
target = "evm-ethereum-osaka"

func private %chain(v0.i256, v1.i256) -> i256 {
block0:
    v2.i256 = shr 252.i256 v0;
    v3.i1 = lt v2 15.i256;
    br v3 block1 block4;
block1:
    evm_mstore8 35.i256 0.i8;
    jump block2;
block2:
    v4.i256 = phi (v1 block1) (v7 block3);
    v5.i256 = phi (v2 block1) (v8 block3);
    v6.i8 = trunc v5 i8;
    evm_mstore8 39.i256 v6;
    mstore 64.i256 v4 i256;
    v7.i256 = evm_keccak256 0.i256 96.i256;
    v8.i256 = add v5 1.i256;
    v9.i1 = lt v8 15.i256;
    br v9 block3 block4;
block3:
    jump block2;
block4:
    v10.i256 = phi (v1 block0) (v7 block2);
    return v10;
}

func public %entry() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = evm_calldata_load 32.i256;
    v2.i256 = call %chain v0 v1;
    mstore 0.i256 v2 i256;
    evm_return 0.i256 32.i256;
}

object @Contract {
  section runtime {
    entry %entry;
  }
}
"#;
    let unrolls_at = |cold: bool, runs: u64| -> bool {
        let module = parse(cold_src);
        let chain = find_func(&module, "chain");
        if cold {
            module.ctx.set_func_hints(chain, FuncHints::COLD);
        }
        let stats = run_loop_unroll_for_policy(
            &module,
            EvmCostPolicy::for_target(RunsTarget::Finite(runs)),
            &RuntimeSizeBudget::uniform(20_000),
        );
        stats.unrolled_loops > 0
    };
    let find_be = |cold: bool| -> u64 {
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
    let normal_be = find_be(false);
    let cold_be = find_be(true);
    let ratio = cold_be as f64 / normal_be as f64;
    assert!(
        (14.0..=18.0).contains(&ratio),
        "COLD must scale bounded-ladder breakeven by ~16x, got normal={normal_be}, cold={cold_be} ({ratio:.1}x)"
    );

    // 2. Shared bounded helper across two sections accounts for both deployed copies.
    let shared_src = r#"
target = "evm-ethereum-osaka"

func private %shared(v0.i256, v1.i256) -> i256 {
block0:
    v2.i256 = shr 252.i256 v0;
    v3.i1 = lt v2 15.i256;
    br v3 block1 block4;
block1:
    evm_mstore8 35.i256 0.i8;
    jump block2;
block2:
    v4.i256 = phi (v1 block1) (v7 block3);
    v5.i256 = phi (v2 block1) (v8 block3);
    v6.i8 = trunc v5 i8;
    evm_mstore8 39.i256 v6;
    mstore 64.i256 v4 i256;
    v7.i256 = evm_keccak256 0.i256 96.i256;
    v8.i256 = add v5 1.i256;
    v9.i1 = lt v8 15.i256;
    br v9 block3 block4;
block3:
    jump block2;
block4:
    v10.i256 = phi (v1 block0) (v7 block2);
    return v10;
}

func private %local_a(v0.i256, v1.i256) -> i256 {
block0:
    v2.i256 = shr 252.i256 v0;
    v3.i1 = lt v2 15.i256;
    br v3 block1 block4;
block1:
    evm_mstore8 35.i256 0.i8;
    jump block2;
block2:
    v4.i256 = phi (v1 block1) (v7 block3);
    v5.i256 = phi (v2 block1) (v8 block3);
    v6.i8 = trunc v5 i8;
    evm_mstore8 39.i256 v6;
    mstore 64.i256 v4 i256;
    v7.i256 = evm_keccak256 0.i256 96.i256;
    v8.i256 = add v5 1.i256;
    v9.i1 = lt v8 15.i256;
    br v9 block3 block4;
block3:
    jump block2;
block4:
    v10.i256 = phi (v1 block0) (v7 block2);
    return v10;
}

func private %local_b(v0.i256, v1.i256) -> i256 {
block0:
    v2.i256 = shr 252.i256 v0;
    v3.i1 = lt v2 15.i256;
    br v3 block1 block4;
block1:
    evm_mstore8 35.i256 0.i8;
    jump block2;
block2:
    v4.i256 = phi (v1 block1) (v7 block3);
    v5.i256 = phi (v2 block1) (v8 block3);
    v6.i8 = trunc v5 i8;
    evm_mstore8 39.i256 v6;
    mstore 64.i256 v4 i256;
    v7.i256 = evm_keccak256 0.i256 96.i256;
    v8.i256 = add v5 1.i256;
    v9.i1 = lt v8 15.i256;
    br v9 block3 block4;
block3:
    jump block2;
block4:
    v10.i256 = phi (v1 block0) (v7 block2);
    return v10;
}

func public %rt_a() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = evm_calldata_load 32.i256;
    v2.i256 = call %local_a v0 v1;
    br_table v0 block4 (0.i256 block1) (1.i256 block2) (2.i256 block3);
block1:
    v3.i256 = call %shared v0 v2;
    mstore 0.i256 v3 i256;
    evm_return 0.i256 32.i256;
block2:
    v4.i256 = call %shared v0 v2;
    mstore 0.i256 v4 i256;
    evm_return 0.i256 32.i256;
block3:
    mstore 0.i256 v2 i256;
    evm_return 0.i256 32.i256;
block4:
    evm_revert 0.i256 0.i256;
}

func public %rt_b() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = evm_calldata_load 32.i256;
    v2.i256 = call %local_b v0 v1;
    br_table v0 block4 (0.i256 block1) (1.i256 block2) (2.i256 block3);
block1:
    v3.i256 = call %shared v0 v2;
    mstore 0.i256 v3 i256;
    evm_return 0.i256 32.i256;
block2:
    v4.i256 = call %shared v0 v2;
    mstore 0.i256 v4 i256;
    evm_return 0.i256 32.i256;
block3:
    mstore 0.i256 v2 i256;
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
    let module = parse(shared_src);
    let shared = find_func(&module, "shared");
    let local_a = find_func(&module, "local_a");
    let local_b = find_func(&module, "local_b");

    let one_unroll_bytes = module.func_store.view(local_a, |f| {
        super::estimate_loop_unroll_costs(f, FuncHints::empty())[0]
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
    let tight_budget = base_sec_bytes + one_unroll_bytes + one_unroll_bytes / 2;

    run_loop_unroll_for_policy(
        &module,
        EvmCostPolicy::max_runtime(),
        &RuntimeSizeBudget::uniform(tight_budget),
    );
    assert_eq!(count_loops(&module, local_a), 0);
    assert_eq!(count_loops(&module, local_b), 0);
    assert_eq!(count_loops(&module, shared), 1);
}

#[test]
fn ladder_start_can_depend_on_high_level_instructions() {
    // Zext has no EVM machine opcode. A high-level range query must treat
    // it as unknown, while retaining the mask on its user.
    let module = parse(
        r#"
target = "evm-ethereum-osaka"
func public %masked(v0.i8) -> i256 {
block0:
    v1.i256 = zext v0 i256;
    v2.i256 = and v1 15.i256;
    return v2;
}
"#,
    );
    module
        .func_store
        .view(find_func(&module, "masked"), |func| {
            let mut values = func
                .layout
                .iter_all_insts()
                .filter_map(|i| func.dfg.inst_result(i));
            let wide = values.next().unwrap();
            let masked = values.next().unwrap();
            assert_eq!(crate::isa::evm::known_u64_upper_bound(func, wide, 4), None);
            assert_eq!(
                crate::isa::evm::known_u64_upper_bound(func, masked, 4),
                Some(15)
            );
        });
}

#[test]
fn declined_ladders_keep_the_original_header_and_hint() {
    use sonatina_ir::ir_writer::FuncWriter;

    // A narrow IV is outside the EVM word heuristic. The second loop
    // qualifies for rotation but exceeds the expansion budget afterwards.
    for (ty, stores) in [("i8", 1), ("i256", 32)] {
        let source = format!(
            r#"
target = "evm-ethereum-osaka"
func public %bounded(v0.{ty}) -> {ty} {{
block0:
    v1.{ty} = and v0 15.{ty};
    jump block1;
block1:
    v2.{ty} = phi (v1 block0) (v4 block2);
    v3.i1 = lt v2 15.{ty};
    br v3 block2 block3;
block2:
    {}
    v4.{ty} = add v2 1.{ty};
    jump block1;
block3:
    return v2;
}}
"#,
            "mstore 0.i256 0.i256 i256;
"
            .repeat(stores)
        );
        let module = parse(&source);
        let f = find_func(&module, "bounded");
        module.func_store.modify(f, |func| {
            let header = func.layout.iter_block().nth(1).unwrap();
            func.set_loop_unroll_hint(header, LoopUnrollHint::Always);
            let before = FuncWriter::new(f, func).dump_string();
            assert!(!run_hinted_ladders(func));
            assert_eq!(before, FuncWriter::new(f, func).dump_string());
            assert_eq!(func.loop_unroll_hint(header), LoopUnrollHint::Always);
        });
    }
}

#[test]
fn hinted_ladder_keeps_a_stricter_entry_guard() {
    let module = parse(
        r#"
target = "evm-ethereum-osaka"
func public %guarded(v0.i256) -> i256 {
block0:
    v1.i256 = and v0 15.i256;
    v2.i1 = lt v1 14.i256;
    br v2 block1 block2;
block1:
    v3.i256 = phi (v1 block0) (v4 block1);
    mstore 0.i256 v3 i256;
    v4.i256 = add v3 1.i256;
    v5.i1 = lt v4 15.i256;
    br v5 block1 block2;
block2:
    v6.i256 = phi (v1 block0) (v4 block1);
    return v6;
}
"#,
    );
    module
        .func_store
        .modify(find_func(&module, "guarded"), |func| {
            let header = func.layout.iter_block().nth(1).unwrap();
            func.set_loop_unroll_hint(header, LoopUnrollHint::Always);
            assert!(!run_hinted_ladders(func));
        });
}

#[test]
fn partial_unroll_pairs_only_within_budget_and_preserves_loop_state() {
    use crate::{
        isa::evm::{EvmCostPolicy, RunsTarget},
        optim::evm_cost::estimate_function_bytes,
    };
    let src = r#"
target = "evm-ethereum-osaka"

func public %entry(v0.i64) -> i64 {
block0:
    jump block1;
block1:
    v1.i64 = phi (0.i64 block0) (v7 block4);
    v2.i64 = phi (v0 block0) (v6 block4);
    v3.i1 = eq v1 v0;
    br v3 block2 block3;
block2:
    v4.i64 = sub v2 7.i64;
    jump block4;
block3:
    v5.i64 = add v2 v1;
    jump block4;
block4:
    v6.i64 = phi (v4 block2) (v5 block3);
    v7.i64 = add v1 1.i64;
    v8.i1 = lt v7 30.i64;
    br v8 block1 block5;
block5:
    return v6;
}

object @Contract {
  section runtime {
    entry %entry;
  }
}
"#;
    let original = parse(src);
    let entry = find_func(&original, "entry");
    let base = original.func_store.view(entry, |func| {
        estimate_function_bytes(func, RunsTarget::MaxRuntime)
    });
    let run = |module: &Module, bytes| {
        run_loop_unroll_for_policy(
            module,
            EvmCostPolicy::max_runtime(),
            &RuntimeSizeBudget::uniform(bytes),
        )
    };
    let paired = parse(src);
    assert!(!run(&paired, base).changed);
    // Space for two copies plus the growth margin, far short of thirty.
    let budget = base * 3;
    assert_eq!(run(&paired, budget).unrolled_loops, 1);
    verify_module_or_panic(&paired, &VerifierConfig::for_level(VerificationLevel::Full));
    let paired_entry = find_func(&paired, "entry");
    assert_eq!(count_loops(&paired, paired_entry), 1);
    let mut before = Machine::new(original);
    let mut after = Machine::new(paired);
    for input in [0, 1, 2, 15, 28, 29, 30] {
        before.clear_state();
        after.clear_state();
        let args = vec![EvalValue::Imm(Immediate::I64(input))];
        assert_eq!(
            before.run(entry, args.clone()),
            after.run(paired_entry, args)
        );
    }

    let odd = parse(&src.replace("30.i64", "31.i64"));
    assert!(!run(&odd, budget).changed);
}
