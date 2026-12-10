use sonatina_interpreter::Machine;
use sonatina_ir::{
    ControlFlowGraph, Function, Immediate, Module, Type,
    interpret::EvalValue,
    module::{FuncHints, FuncRef},
};
use sonatina_parser::parse_module;
use sonatina_verifier::{VerificationLevel, VerifierConfig, verify_module_or_panic};

use super::{general::func_emitted_inst_size, *};
use crate::{
    domtree::DomTree,
    loop_analysis::LoopTree,
    optim::evm_cost::{FREQ_SCALE, breakeven_runs},
};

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

fn eval_i64(module: Module, name: &str, args: &[i64]) -> i64 {
    let func_ref = find_func(&module, name);
    let mut machine = Machine::new(module);
    let eval_args = args
        .iter()
        .map(|&v| EvalValue::Imm(Immediate::I64(v)))
        .collect();
    match machine.run(func_ref, eval_args) {
        EvalValue::Imm(Immediate::I64(v)) => v,
        other => panic!("expected i64 result from %{name}, got {other:?}"),
    }
}

fn build_body_loop(trips: usize, extra_ops: usize) -> String {
    let mut body = String::new();
    let mut prev = "v2".to_string();
    for idx in 0..extra_ops {
        let next = format!("v{}", 100 + idx);
        let k = (idx % 7) + 3;
        body.push_str(&format!("    {next}.i256 = mul {prev} {k}.i256;\n"));
        prev = next;
    }
    format!(
        r#"
target = "evm-ethereum-osaka"

func public %loop_fn(v0.i256) -> i256 {{
block0:
    jump block1;

block1:
    v1.i256 = phi (0.i256 block0) (v4 block1);
    v2.i256 = phi (v0 block0) (v3 block1);
{body}    v3.i256 = add {prev} v1;
    v4.i256 = add v1 1.i256;
    v5.i1 = lt v4 {trips}.i256;
    br v5 block1 block2;

block2:
    return v3;
}}
"#
    )
}

#[test]
fn optimize_runs_threshold_moves_as_model_predicts() {
    let small_src = build_body_loop(8, 2);
    let large_src = build_body_loop(8, 12);

    let inspect = |src: &str| {
        let m = parse(src);
        let f = find_func(&m, "loop_fn");
        let costs = m.func_store.view(f, |func| {
            estimate_loop_unroll_costs(func, FuncHints::empty())
        });
        assert_eq!(costs.len(), 1);
        costs[0].1
    };

    let small_est = inspect(&small_src);
    let large_est = inspect(&large_src);
    let small_be = breakeven_runs(small_est.gas_saved_total, small_est.bytes_added)
        .expect("small loop should have a finite breakeven");
    let large_be = breakeven_runs(large_est.gas_saved_total, large_est.bytes_added)
        .expect("large loop should have a finite breakeven");

    assert!(
        large_est.bytes_added > small_est.bytes_added,
        "larger body must add more bytes: small={small_est:?}, large={large_est:?}"
    );
    assert!(
        large_be > small_be && small_be > 1,
        "larger body must move breakeven threshold upward: small_be={small_be}, large_be={large_be}"
    );

    let run_at = |src: &str, runs: u64| -> usize {
        let m = parse(src);
        let f = find_func(&m, "loop_fn");
        m.func_store.modify(f, |func| {
            LoopUnroll::for_runs(runs, crate::optim::INITIAL_RUNTIME_BUDGET).run(func);
        });
        verify_module_or_panic(&m, &VerifierConfig::for_level(VerificationLevel::Full));
        count_loops(&m, f)
    };

    // Just below breakeven: stays rolled; at breakeven: unrolls.
    assert_eq!(run_at(&small_src, small_be - 1), 1);
    assert_eq!(run_at(&small_src, small_be), 0);

    assert_eq!(run_at(&large_src, large_be - 1), 1);
    assert_eq!(run_at(&large_src, large_be), 0);

    // At an intermediate runs value between the two thresholds, only the
    // smaller-body loop unrolls.
    assert_eq!(run_at(&small_src, small_be), 0);
    assert_eq!(run_at(&large_src, small_be), 1);
}

#[test]
fn optimize_runs_nested_frequency_lowers_inner_threshold() {
    let nested_src = r#"
target = "evm-ethereum-osaka"

func public %nested(v0.i256) -> i256 {
block0:
    jump block1;

block1:
    v1.i256 = phi (0.i256 block0) (v9 block3);
    v2.i256 = phi (v0 block0) (v8 block3);
    jump block2;

block2:
    v3.i256 = phi (0.i256 block1) (v7 block2);
    v4.i256 = phi (v2 block1) (v8 block2);
    v5.i256 = mul v4 3.i256;
    v6.i256 = xor v5 7.i256;
    v8.i256 = add v6 v3;
    v7.i256 = add v3 1.i256;
    v10.i1 = lt v7 8.i256;
    br v10 block2 block3;

block3:
    v9.i256 = add v1 1.i256;
    v11.i1 = lt v9 16.i256;
    br v11 block1 block4;

block4:
    return v8;
}
"#;
    let standalone_src = r#"
target = "evm-ethereum-osaka"

func public %standalone(v0.i256) -> i256 {
block0:
    jump block2;

block2:
    v3.i256 = phi (0.i256 block0) (v7 block2);
    v4.i256 = phi (v0 block0) (v8 block2);
    v5.i256 = mul v4 3.i256;
    v6.i256 = xor v5 7.i256;
    v8.i256 = add v6 v3;
    v7.i256 = add v3 1.i256;
    v10.i1 = lt v7 8.i256;
    br v10 block2 block4;

block4:
    return v8;
}
"#;
    let nested = parse(nested_src);
    let standalone = parse(standalone_src);
    let f_nested = find_func(&nested, "nested");
    let f_standalone = find_func(&standalone, "standalone");

    let nested_costs = nested.func_store.view(f_nested, |func| {
        estimate_loop_unroll_costs(func, FuncHints::empty())
    });
    let standalone_costs = standalone.func_store.view(f_standalone, |func| {
        estimate_loop_unroll_costs(func, FuncHints::empty())
    });

    let inner_est = nested_costs
        .iter()
        .find(|(b, _)| *b == BlockId(2))
        .expect("inner loop estimate")
        .1;
    let solo_est = standalone_costs[0].1;

    assert_eq!(inner_est.freq_x1024, 16 * FREQ_SCALE);
    assert_eq!(solo_est.freq_x1024, FREQ_SCALE);
    assert_eq!(inner_est.gas_saved_total, 16 * solo_est.gas_saved_total);

    let inner_be = breakeven_runs(inner_est.gas_saved_total, inner_est.bytes_added).unwrap();
    let solo_be = breakeven_runs(solo_est.gas_saved_total, solo_est.bytes_added).unwrap();
    assert!(
        inner_be < solo_be,
        "inner loop in 16-trip outer loop must unroll earlier: inner_be={inner_be}, solo_be={solo_be}"
    );

    // At inner_be (well below solo_be): inner unrolls, outer stays rolled, standalone stays rolled.
    nested.func_store.modify(f_nested, |func| {
        LoopUnroll::for_runs(inner_be, crate::optim::INITIAL_RUNTIME_BUDGET).run(func);
    });
    standalone.func_store.modify(f_standalone, |func| {
        LoopUnroll::for_runs(inner_be, crate::optim::INITIAL_RUNTIME_BUDGET).run(func);
    });
    assert_eq!(
        count_loops(&nested, f_nested),
        1,
        "inner unrolled, outer rolled"
    );
    assert_eq!(
        count_loops(&standalone, f_standalone),
        1,
        "standalone stays rolled"
    );
}

#[test]
fn optimize_runs_respects_cold_paths_and_cold_func_hint() {
    // 1. Revert-only loop has freq == 0 and stays rolled even at runs = 10^9,
    //    while normal-path loop unrolls at high runs.
    let src = r#"
target = "evm-ethereum-osaka"

func public %hot_and_revert(v0.i1, v1.i256) -> i256 {
block0:
    br v0 block1 block4;

block1:
    v2.i256 = phi (0.i256 block0) (v5 block1);
    v3.i256 = phi (v1 block0) (v4 block1);
    v10.i256 = mul v3 3.i256;
    v11.i256 = mul v10 5.i256;
    v12.i256 = mul v11 7.i256;
    v4.i256 = add v12 v2;
    v5.i256 = add v2 1.i256;
    v6.i1 = lt v5 6.i256;
    br v6 block1 block3;

block3:
    return v4;

block4:
    jump block5;

block5:
    v30.i256 = phi (0.i256 block4) (v32 block5);
    v31.i256 = phi (v1 block4) (v33 block5);
    v33.i256 = mul v31 3.i256;
    mstore 0.i256 v33 i256;
    v32.i256 = add v30 1.i256;
    v34.i1 = lt v32 8.i256;
    br v34 block5 block6;

block6:
    evm_revert 0.i256 32.i256;
}
"#;
    let m = parse(src);
    let f = find_func(&m, "hot_and_revert");
    let costs = m.func_store.view(f, |func| {
        estimate_loop_unroll_costs(func, FuncHints::empty())
    });
    let revert_est = costs
        .iter()
        .find(|(b, _)| *b == BlockId(5))
        .expect("revert loop estimate")
        .1;
    assert_eq!(revert_est.freq_x1024, 0);
    assert_eq!(revert_est.gas_saved_total, 0);

    // At runs = 10^9: normal-path loop (block1) unrolls, revert-only loop (block5) stays rolled.
    let high = parse(src);
    let f_high = find_func(&high, "hot_and_revert");
    high.func_store.modify(f_high, |func| {
        LoopUnroll::for_runs(1_000_000_000, crate::optim::INITIAL_RUNTIME_BUDGET).run(func);
    });
    verify_module_or_panic(&high, &VerifierConfig::for_level(VerificationLevel::Full));
    assert_eq!(count_loops(&high, f_high), 1);

    // 2. FuncHints::COLD scales frequency down by 1/16, raising breakeven runs ~16x.
    let cold_src = build_body_loop(8, 3);
    let m_cold = parse(&cold_src);
    let f_cold = find_func(&m_cold, "loop_fn");
    let normal_est = m_cold.func_store.view(f_cold, |func| {
        estimate_loop_unroll_costs(func, FuncHints::empty())
    })[0]
        .1;
    let cold_est = m_cold.func_store.view(f_cold, |func| {
        estimate_loop_unroll_costs(func, FuncHints::COLD)
    })[0]
        .1;
    assert_eq!(cold_est.freq_x1024, normal_est.freq_x1024 / 16);
    let normal_be = breakeven_runs(normal_est.gas_saved_total, normal_est.bytes_added).unwrap();
    let cold_be = breakeven_runs(cold_est.gas_saved_total, cold_est.bytes_added).unwrap();
    assert!(
        cold_be >= normal_be * 10,
        "cold function must require much higher runs: normal_be={normal_be}, cold_be={cold_be}"
    );
}

#[test]
fn exec_optimize_runs_diamond_loop_preserves_semantics() {
    let src = r#"
target = "evm-ethereum-osaka"

func public %diamond_runs(v0.i64, v1.i64) -> i64 {
block0:
    jump block1;

block1:
    v2.i64 = phi (0.i64 block0) (v10 block5);
    v3.i64 = phi (v1 block0) (v9 block5);
    v4.i64 = and v2 1.i64;
    v5.i1 = is_zero v4;
    br v5 block2 block3;

block2:
    v6.i64 = add v3 v0;
    v7.i64 = mul v6 3.i64;
    jump block4;

block3:
    v8.i64 = xor v3 v2;
    jump block4;

block4:
    v9.i64 = phi (v7 block2) (v8 block3);
    jump block5;

block5:
    v10.i64 = add v2 1.i64;
    v11.i1 = lt v10 10.i64;
    br v11 block1 block6;

block6:
    return v9;
}
"#;
    let rolled = parse(src);
    let unrolled = parse(src);
    let f_rolled = find_func(&rolled, "diamond_runs");
    let f_unrolled = find_func(&unrolled, "diamond_runs");

    rolled.func_store.modify(f_rolled, |func| {
        LoopUnroll::for_runs(1, crate::optim::INITIAL_RUNTIME_BUDGET).run(func);
    });
    unrolled.func_store.modify(f_unrolled, |func| {
        LoopUnroll::for_runs(10_000, crate::optim::INITIAL_RUNTIME_BUDGET).run(func);
    });
    verify_module_or_panic(&rolled, &VerifierConfig::for_level(VerificationLevel::Full));
    verify_module_or_panic(
        &unrolled,
        &VerifierConfig::for_level(VerificationLevel::Full),
    );

    assert_eq!(
        count_loops(&rolled, f_rolled),
        1,
        "runs=1 keeps loop rolled"
    );
    assert_eq!(
        count_loops(&unrolled, f_unrolled),
        0,
        "runs=10_000 unrolls loop"
    );

    for &(a, b) in &[(0, 0), (1, 5), (7, 13), (-3, 42), (100, -17)] {
        let expected = eval_i64(parse(src), "diamond_runs", &[a, b]);
        let got_rolled = eval_i64(
            rolled.clone_for_funcs(&rolled.funcs()),
            "diamond_runs",
            &[a, b],
        );
        let got_unrolled = eval_i64(
            unrolled.clone_for_funcs(&unrolled.funcs()),
            "diamond_runs",
            &[a, b],
        );
        assert_eq!(got_rolled, expected, "rolled mismatch on ({a}, {b})");
        assert_eq!(got_unrolled, expected, "unrolled mismatch on ({a}, {b})");
    }
}

#[test]
fn dynamic_counted_loop_exits_early_before_size_cap() {
    // Standard dynamic loop `for i in 0..n` with a 20-inst body: simulating all
    // 257 iterations would exceed MAX_GENERAL_UNROLLED_INSTS (1024) and return
    // SizeExceedsCap; early dynamic probing must reject with NonConstantTripCount.
    let mut body = String::new();
    let mut prev = "v2".to_string();
    for idx in 0..20 {
        let next = format!("v{}", 100 + idx);
        let k = idx + 3;
        body.push_str(&format!("    {next}.i256 = mul {prev} {k}.i256;\n"));
        prev = next;
    }
    let src = format!(
        r#"
target = "evm-ethereum-osaka"

func public %dyn_loop(v0.i256) -> i256 {{
block0:
    jump block1;
block1:
    v1.i256 = phi (0.i256 block0) (v3 block1);
    v2.i256 = phi (1.i256 block0) ({prev} block1);
{body}    v3.i256 = add v1 1.i256;
    v4.i1 = lt v3 v0;
    br v4 block1 block2;
block2:
    return {prev};
}}
"#
    );
    let module = parse(&src);
    assert_eq!(
        plan_first_loop(
            &module,
            "dyn_loop",
            MAX_GENERAL_TRIPS,
            MAX_GENERAL_UNROLLED_INSTS,
            MAX_GENERAL_FUNC_INSTS,
        ),
        Err(GeneralUnrollError::NonConstantTripCount)
    );
}

#[test]
fn constant_internal_branch_before_constant_exit_still_unrolls() {
    // Runs 12 iterations where iterations 0..10 take an internal constant branch
    // before exiting at iteration 12; must not be rejected by dynamic probing.
    let src = r#"
target = "evm-ethereum-osaka"

func public %phased(v0.i64) -> i64 {
block0:
    jump block1;
block1:
    v1.i64 = phi (0.i64 block0) (v7 block4);
    v2.i64 = phi (v0 block0) (v6 block4);
    v3.i1 = lt v1 10.i64;
    br v3 block2 block3;
block2:
    v4.i64 = add v2 1.i64;
    jump block4;
block3:
    v5.i64 = add v2 10.i64;
    jump block4;
block4:
    v6.i64 = phi (v4 block2) (v5 block3);
    v7.i64 = add v1 1.i64;
    v8.i1 = lt v7 12.i64;
    br v8 block1 block5;
block5:
    return v6;
}
"#;
    let module = parse(src);
    let expected = eval_i64(parse(src), "phased", &[5]);
    let f = find_func(&module, "phased");
    let unrolled = module.func_store.modify(f, |func| {
        let mut cfg = ControlFlowGraph::new();
        let mut domtree = DomTree::new();
        let mut lpt = LoopTree::new();
        cfg.compute(func);
        domtree.compute(&cfg);
        lpt.compute(&cfg, &domtree);
        let lp = lpt.loops().next().unwrap();
        let plan = plan_general(
            func,
            &cfg,
            &domtree,
            &lpt,
            lp,
            MAX_GENERAL_TRIPS,
            MAX_GENERAL_UNROLLED_INSTS,
            MAX_GENERAL_FUNC_INSTS,
        )
        .expect("phased loop should plan");
        unroll_general(func, &plan);
        true
    });
    assert!(unrolled);
    verify_module_or_panic(&module, &VerifierConfig::for_level(VerificationLevel::Full));
    assert_eq!(count_loops(&module, f), 0);
    assert_eq!(eval_i64(module, "phased", &[5]), expected);
}
