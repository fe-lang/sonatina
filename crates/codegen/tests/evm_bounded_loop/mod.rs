use sonatina_codegen::{
    compile::{EvmCompile, OptLevel},
    domtree::DomTree,
    isa::evm::RunsTarget,
    loop_analysis::LoopTree,
};
use sonatina_ir::{ControlFlowGraph, LoopUnrollHint, U256, inst::control_flow::BranchKind};

use super::{
    EvmHarness, ExecutionResult, Output, execution_gas_used, initial_tx_gas_for_call, parse_sona,
};

/// Decodes EVM bytecode into opcodes while skipping `PUSH1..=PUSH32` immediate
/// payload bytes so opcode-sequence assertions never match literal data.
fn decode_opcodes(bytes: &[u8]) -> Vec<u8> {
    let mut ops = Vec::with_capacity(bytes.len());
    let mut pc = 0usize;
    while pc < bytes.len() {
        let op = bytes[pc];
        ops.push(op);
        pc += 1;
        if (0x60..=0x7f).contains(&op) {
            pc += usize::from(op - 0x5f);
        }
    }
    ops
}

fn has_rel8_jump_table(bytes: &[u8]) -> bool {
    // BYTE(0x1a) PC(0x58) ADD(0x01) JUMP(0x56)
    decode_opcodes(bytes)
        .windows(4)
        .any(|w| w == [0x1a, 0x58, 0x01, 0x56])
}

fn compile_runtime(
    source: &str,
    level: OptLevel,
    runs: Option<RunsTarget>,
    record_lowering: bool,
) -> (Vec<u8>, usize, usize) {
    compile_with_hint(source, level, runs, record_lowering, LoopUnrollHint::Auto)
}

fn compile_with_hint(
    source: &str,
    level: OptLevel,
    runs: Option<RunsTarget>,
    record_lowering: bool,
    hint: LoopUnrollHint,
) -> (Vec<u8>, usize, usize) {
    let module = parse_sona(source).module;
    if hint != LoopUnrollHint::Auto {
        for f in module.funcs() {
            module.func_store.modify(f, |func| {
                let mut cfg = ControlFlowGraph::new();
                let mut dom = DomTree::new();
                let mut lpt = LoopTree::new();
                cfg.compute(func);
                dom.compute(&cfg);
                lpt.compute(&cfg, &dom);
                for lp in lpt.loops() {
                    func.set_loop_unroll_hint(lpt.loop_header(lp), hint);
                }
            });
        }
    }
    let mut compiler = EvmCompile::new(module)
        .with_opt_level(level)
        .with_optimize_runs(runs)
        .with_lowering_record(record_lowering);
    let optimized = compiler.optimize();

    let mut total_loops = 0usize;
    let mut total_br_tables = 0usize;
    for func_ref in optimized.funcs() {
        optimized.func_store.view(func_ref, |func| {
            if func.layout.entry_block().is_none() {
                return;
            }
            let mut cfg = ControlFlowGraph::new();
            let mut dom = DomTree::new();
            let mut lpt = LoopTree::new();
            cfg.compute(func);
            dom.compute(&cfg);
            lpt.compute(&cfg, &dom);
            total_loops += lpt.loop_num();
            for block in func.layout.iter_block() {
                if let Some(term) = func.layout.last_inst_of(block)
                    && let Some(bi) = func.dfg.branch_info(term)
                    && matches!(bi.branch_kind(), BranchKind::BrTable(_))
                {
                    total_br_tables += 1;
                }
            }
        });
    }

    let artifacts = compiler.compile().expect("EVM compilation should succeed");
    assert_eq!(artifacts.len(), 1);
    let runtime = artifacts[0]
        .sections
        .iter()
        .find(|(name, _)| name.0 == "runtime")
        .expect("runtime section present")
        .1
        .bytes
        .clone();
    (runtime, total_loops, total_br_tables)
}

fn call_and_measure(harness: &mut EvmHarness, calldata: &[u8]) -> (Vec<u8>, u64) {
    let result = harness.call(calldata);
    let ExecutionResult::Success {
        output: Output::Call(actual),
        ..
    } = &result
    else {
        panic!("call failed for calldata={calldata:?}: {result:?}");
    };
    let gas = execution_gas_used(&result) - initial_tx_gas_for_call(calldata);
    (actual.to_vec(), gas)
}

fn calldata_2words(a: U256, b: U256) -> Vec<u8> {
    let mut out = Vec::with_capacity(64);
    out.extend_from_slice(&a.to_big_endian());
    out.extend_from_slice(&b.to_big_endian());
    out
}

/// Builds a contract with a guarded, rotated runtime-start bounded loop
/// matching the upstream Fe WOTS chain shape (taken-only `evm_mstore8`,
/// `trunc`, `evm_mstore8`, overlapping `mstore`, `evm_keccak256`, empty
/// backedge trampoline, exit join phi). Also returns the setup marker word
/// alongside the hash output so tests verify setup never executes on skip!
fn wots_like_source(end: usize, shift_bits: Option<usize>) -> String {
    let start_expr = match shift_bits {
        Some(shift) => format!("v2.i256 = shr {shift}.i256 v0;"),
        None => "v2.i256 = add v0 0.i256;".to_string(),
    };
    format!(
        r#"
target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 320

func public %entry() {{
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = evm_calldata_load 32.i256;
    mstore 160.i256 0.i256 i256;
    mstore 192.i256 0.i256 i256;
    {start_expr}
    v3.i1 = lt v2 {end}.i256;
    br v3 block1 block4;

block1:
    evm_mstore8 163.i256 171.i8;
    jump block2;

block2:
    v4.i256 = phi (v1 block1) (v7 block3);
    v5.i256 = phi (v2 block1) (v8 block3);
    v6.i8 = trunc v5 i8;
    evm_mstore8 167.i256 v6;
    mstore 168.i256 v4 i256;
    v7.i256 = evm_keccak256 160.i256 58.i256;
    v8.i256 = add v5 1.i256;
    v9.i1 = lt v8 {end}.i256;
    br v9 block3 block4;

block3:
    jump block2;

block4:
    v10.i256 = phi (v1 block0) (v7 block2);
    v11.i256 = mload 160.i256 i256;
    mstore 224.i256 v10 i256;
    mstore 256.i256 v11 i256;
    evm_return 224.i256 64.i256;
}}

object @Contract {{
  section runtime {{
    entry %entry;
  }}
}}
"#
    )
}

#[test]
fn revm_bounded_ends_2_3_4_15_16_equivalence_and_reject_17() {
    let seed = U256::from(0x1234_5678_9abc_def0u64);

    for end in [2usize, 3, 4, 15, 16] {
        let src = wots_like_source(end, None);
        let (rolled_bytes, rolled_loops, _) =
            compile_runtime(&src, OptLevel::O2, Some(RunsTarget::Finite(0)), false);
        let (opt_bytes, opt_loops, opt_tables) = compile_runtime(
            &src,
            OptLevel::O2,
            Some(RunsTarget::Finite(1_000_000)),
            false,
        );
        let (rec_bytes, _, _) = compile_runtime(
            &src,
            OptLevel::O2,
            Some(RunsTarget::Finite(1_000_000)),
            true,
        );

        assert_eq!(rolled_loops, 1, "end={end}: runs=0 must stay rolled");
        assert_eq!(
            opt_loops, 0,
            "end={end}: runs=1M must unroll bounded ladder"
        );
        assert_eq!(
            opt_tables, 1,
            "end={end}: runs=1M must emit one br_table ladder"
        );
        assert_eq!(
            opt_bytes, rec_bytes,
            "end={end}: record_lowering on/off must emit identical runtime bytes"
        );

        let mut rolled_harness = EvmHarness::from_runtime(&rolled_bytes);
        let mut opt_harness = EvmHarness::from_runtime(&opt_bytes);

        let starts = [
            U256::from(0u64),
            U256::from(1u64),
            U256::from((end - 1) as u64),
            U256::from(end as u64),
            U256::from((end + 1) as u64),
            U256::MAX,
        ];
        for start in starts {
            let cd = calldata_2words(start, seed);
            let (expected, _) = call_and_measure(&mut rolled_harness, &cd);
            let (actual, _) = call_and_measure(&mut opt_harness, &cd);
            assert_eq!(
                actual, expected,
                "REVM output mismatch for end={end}, start={start}"
            );
            // Verify taken-only setup store (0xab at byte 163 = byte 3 of second word)
            // did NOT execute on skip (`start >= end`) and DID execute on taken (`start < end`).
            let marker_byte = actual[32 + 3];
            if start >= U256::from(end as u64) {
                assert_eq!(
                    marker_byte, 0,
                    "end={end}, start={start}: taken-only setup must NOT execute on skip"
                );
            } else {
                assert_eq!(
                    marker_byte, 0xab,
                    "end={end}, start={start}: taken-only setup must execute when taken"
                );
            }
        }
    }

    // Negative check: end = 17 must remain rolled even at runs = 1_000_000.
    let src17 = wots_like_source(17, None);
    let (_, loops17, tables17) = compile_runtime(
        &src17,
        OptLevel::O2,
        Some(RunsTarget::Finite(1_000_000)),
        false,
    );
    assert_eq!(
        loops17, 1,
        "end=17 must not be transformed by bounded ladder"
    );
    assert_eq!(tables17, 0);
}

#[test]
fn revm_upstream_wots_end15_end4_end3_emit_rel8_and_save_gas() {
    let seed = U256::from(0xdead_beef_cafe_babeu64);

    // 1. Upstream-like WOTS `end = 15` (`shr 252`, ub = 15):
    //    must lower to a br_table ladder AND emit a Rel8 (`BYTE + PC + ADD + JUMP`)
    //    jump table with significant gas savings in REVM across all digits 0..=15.
    {
        let src = wots_like_source(15, Some(252));
        let (rolled_bytes, rolled_loops, _) =
            compile_runtime(&src, OptLevel::O2, Some(RunsTarget::Finite(0)), false);
        let (opt_bytes, opt_loops, opt_tables) = compile_runtime(
            &src,
            OptLevel::O2,
            Some(RunsTarget::Finite(1_000_000)),
            false,
        );
        // Non-policy O2, Os, and O0 must leave the loop rolled.
        for level in [OptLevel::O0, OptLevel::Os, OptLevel::O2] {
            let (_, loops, _) = compile_runtime(&src, level, None, false);
            assert_eq!(
                loops, 1,
                "non-policy {level:?} must leave runtime-start bounded loop rolled"
            );
        }

        assert_eq!(rolled_loops, 1);
        assert_eq!(opt_loops, 0);
        assert_eq!(opt_tables, 1);
        assert!(
            has_rel8_jump_table(&opt_bytes),
            "WOTS end=15 bounded ladder at runs=1M must emit Rel8 (BYTE+PC+ADD+JUMP) jump table"
        );

        let mut rolled_h = EvmHarness::from_runtime(&rolled_bytes);
        let mut opt_h = EvmHarness::from_runtime(&opt_bytes);
        let mut rolled_total_gas = 0u64;
        let mut opt_total_gas = 0u64;
        for digit in 0u64..16 {
            let word0 = U256::from(digit) << 252;
            let cd = calldata_2words(word0, seed);
            let (exp, rg) = call_and_measure(&mut rolled_h, &cd);
            let (act, og) = call_and_measure(&mut opt_h, &cd);
            assert_eq!(act, exp, "WOTS end=15 mismatch at digit={digit}");
            rolled_total_gas += rg;
            opt_total_gas += og;
        }
        assert!(
            opt_total_gas + 1500 < rolled_total_gas,
            "WOTS end=15 ladder must achieve significant gas savings over 0..=15 (rolled={rolled_total_gas}, opt={opt_total_gas})"
        );
    }

    // 2. Bounded 4-target (`end = 4`, `shr 254`, ub = 3, stacking on PR S):
    //    must lower to a 4-target br_table ladder AND emit Rel8 jump table with gas savings.
    {
        let src = wots_like_source(4, Some(254));
        let (rolled_bytes, _, _) =
            compile_runtime(&src, OptLevel::O2, Some(RunsTarget::Finite(0)), false);
        let (opt_bytes, opt_loops, opt_tables) = compile_runtime(
            &src,
            OptLevel::O2,
            Some(RunsTarget::Finite(1_000_000)),
            false,
        );
        assert_eq!(opt_loops, 0);
        assert_eq!(opt_tables, 1);
        assert!(
            has_rel8_jump_table(&opt_bytes),
            "bounded end=4 (ub=3) ladder at runs=1M must emit PR S Rel8 (BYTE+PC+ADD+JUMP) jump table"
        );

        let mut rolled_h = EvmHarness::from_runtime(&rolled_bytes);
        let mut opt_h = EvmHarness::from_runtime(&opt_bytes);
        let mut rolled_total_gas = 0u64;
        let mut opt_total_gas = 0u64;
        for digit in 0u64..4 {
            let word0 = U256::from(digit) << 254;
            let cd = calldata_2words(word0, seed);
            let (exp, rg) = call_and_measure(&mut rolled_h, &cd);
            let (act, og) = call_and_measure(&mut opt_h, &cd);
            assert_eq!(act, exp, "WOTS end=4 mismatch at digit={digit}");
            rolled_total_gas += rg;
            opt_total_gas += og;
        }
        assert!(
            opt_total_gas < rolled_total_gas,
            "WOTS end=4 ladder must save gas over 0..=3 (rolled={rolled_total_gas}, opt={opt_total_gas})"
        );
    }

    // 3. Upstream XMSS-like WOTS `end = 3` (`shr 254`, ub = 3):
    //    must lower to a br_table ladder in IR and save gas in REVM across digits 0..=3.
    {
        let src = wots_like_source(3, Some(254));
        let (rolled_bytes, _, _) =
            compile_runtime(&src, OptLevel::O2, Some(RunsTarget::Finite(0)), false);
        let (opt_bytes, opt_loops, opt_tables) = compile_runtime(
            &src,
            OptLevel::O2,
            Some(RunsTarget::Finite(1_000_000)),
            false,
        );
        assert_eq!(opt_loops, 0);
        assert_eq!(opt_tables, 1);

        let mut rolled_h = EvmHarness::from_runtime(&rolled_bytes);
        let mut opt_h = EvmHarness::from_runtime(&opt_bytes);
        let mut rolled_total_gas = 0u64;
        let mut opt_total_gas = 0u64;
        for digit in 0u64..4 {
            let word0 = U256::from(digit) << 254;
            let cd = calldata_2words(word0, seed);
            let (exp, rg) = call_and_measure(&mut rolled_h, &cd);
            let (act, og) = call_and_measure(&mut opt_h, &cd);
            assert_eq!(act, exp, "XMSS end=3 mismatch at digit={digit}");
            rolled_total_gas += rg;
            opt_total_gas += og;
        }
        assert!(
            opt_total_gas < rolled_total_gas,
            "XMSS end=3 ladder must save gas over 0..=3 (rolled={rolled_total_gas}, opt={opt_total_gas})"
        );
    }
}

#[test]
fn revm_bounded_simultaneous_swapped_and_shadowed_carries_match_rolled() {
    let src = r#"
target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 320

func public %entry() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = evm_calldata_load 32.i256;
    v2.i256 = add v1 5.i256;
    v3.i1 = lt v0 4.i256;
    br v3 block1 block3;

block1:
    jump block2;

block2:
    v10.i256 = phi (v0 block1) (v15 block2);
    v11.i256 = phi (v1 block1) (v12 block2);
    v12.i256 = phi (v2 block1) (v14 block2);
    v13.i256 = phi (99.i256 block1) (v10 block2);
    v16.i256 = add v11 v10;
    v14.i256 = add v16 v13;
    v15.i256 = add v10 1.i256;
    v17.i1 = lt v15 4.i256;
    br v17 block2 block3;

block3:
    v20.i256 = phi (v0 block0) (v10 block2);
    v21.i256 = phi (v0 block0) (v15 block2);
    v22.i256 = phi (v1 block0) (v11 block2);
    v23.i256 = phi (v2 block0) (v14 block2);
    v24.i256 = phi (99.i256 block0) (v13 block2);
    mstore 160.i256 v20 i256;
    mstore 192.i256 v21 i256;
    mstore 224.i256 v22 i256;
    v25.i256 = add v23 v24;
    mstore 256.i256 v25 i256;
    evm_return 160.i256 128.i256;
}

object @Contract {
  section runtime {
    entry %entry;
  }
}
"#;
    let (rolled_bytes, rolled_loops, _) =
        compile_runtime(src, OptLevel::O2, Some(RunsTarget::Finite(0)), false);
    let (opt_bytes, opt_loops, opt_tables) = compile_runtime(
        src,
        OptLevel::O2,
        Some(RunsTarget::Finite(1_000_000)),
        false,
    );
    assert_eq!(rolled_loops, 1);
    assert_eq!(opt_loops, 0);
    assert_eq!(opt_tables, 1);

    let mut rolled_h = EvmHarness::from_runtime(&rolled_bytes);
    let mut opt_h = EvmHarness::from_runtime(&opt_bytes);
    for start in [
        U256::from(0u64),
        U256::from(1u64),
        U256::from(2u64),
        U256::from(3u64),
        U256::from(4u64),
        U256::from(5u64),
        U256::MAX,
    ] {
        let cd = calldata_2words(start, U256::from(3u64));
        let (exp, _) = call_and_measure(&mut rolled_h, &cd);
        let (act, _) = call_and_measure(&mut opt_h, &cd);
        assert_eq!(
            act, exp,
            "REVM simultaneous/shadowed carry mismatch at start={start}"
        );
    }
}

#[test]
fn revm_rejects_post_loop_backedge_to_entry_as_dominating_guard() {
    let src = r#"
target = "evm-ethereum-osaka"

func public %run() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    jump block1;

block1:
    v1.i256 = phi (v0 block0) (v2 block1);
    v2.i256 = add v1 1.i256;
    v3.i1 = lt v2 4.i256;
    br v3 block1 block2;

block2:
    v4.i1 = lt v0 4.i256;
    br v4 block0 block3;

block3:
    mstore 0.i256 v1 i256;
    evm_return 0.i256 32.i256;
}

object @Contract {
  section runtime {
    entry %run;
  }
}
"#;
    let (rolled_bytes, _, _) =
        compile_runtime(src, OptLevel::O2, Some(RunsTarget::Finite(0)), false);
    let (opt_bytes, opt_loops, opt_tables) = compile_runtime(
        src,
        OptLevel::O2,
        Some(RunsTarget::Finite(1_000_000)),
        false,
    );
    assert!(
        opt_loops >= 1,
        "unguarded loop with backedge into function entry must not be bounded-unrolled"
    );
    assert_eq!(opt_tables, 0);

    let mut rolled_h = EvmHarness::from_runtime(&rolled_bytes);
    let mut opt_h = EvmHarness::from_runtime(&opt_bytes);
    for (start, expected) in [
        (U256::from(4u64), U256::from(4u64)),
        (U256::from(7u64), U256::from(7u64)),
        (U256::MAX, U256::from(3u64)),
    ] {
        let cd = start.to_big_endian().to_vec();
        let (exp, _) = call_and_measure(&mut rolled_h, &cd);
        let (act, _) = call_and_measure(&mut opt_h, &cd);
        assert_eq!(act, exp, "output mismatch for start={start}");
        assert_eq!(act, expected.to_big_endian().to_vec());
    }
}

#[test]
fn revm_wide_masked_domain_does_not_overprice_at_low_runs() {
    let src = r#"
target = "evm-ethereum-osaka"

func public %run() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = and v0 255.i256;
    v2.i1 = lt v1 4.i256;
    br v2 block1 block3;

block1:
    v3.i256 = phi (v1 block0) (v5 block1);
    v4.i256 = phi (0.i256 block0) (v6 block1);
    v6.i256 = add v4 v3;
    v5.i256 = add v3 1.i256;
    v7.i1 = lt v5 4.i256;
    br v7 block1 block3;

block3:
    v8.i256 = phi (0.i256 block0) (v6 block1);
    mstore 0.i256 v8 i256;
    evm_return 0.i256 32.i256;
}

object @Contract {
  section runtime {
    entry %run;
  }
}
"#;
    let (_, opt_loops, opt_tables) =
        compile_runtime(src, OptLevel::O2, Some(RunsTarget::Finite(1_000)), false);
    assert_eq!(
        opt_loops, 1,
        "256-value domain with end=4 (1.56% taken) must not unroll at runs=1000"
    );
    assert_eq!(opt_tables, 0);
}

/// Both loops start at runtime. The second seed is the first loop's live-out,
/// including when either or both loops take the zero-trip edge.
const HINTED_LOOPS: &str = r#"
target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 256

func public %entry() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = evm_calldata_load 32.i256;
    v2.i256 = and v0 15.i256;
    v3.i256 = and v1 15.i256;
    jump block1;
block1:
    v4.i256 = phi (v2 block0) (v9 block2);
    v5.i256 = phi (v0 block0) (v8 block2);
    v6.i1 = lt v4 15.i256;
    br v6 block2 block3;
block2:
    v7.i8 = trunc v4 i8;
    evm_mstore8 191.i256 v7;
    mstore 192.i256 v5 i256;
    v8.i256 = evm_keccak256 160.i256 64.i256;
    v9.i256 = add v4 1.i256;
    jump block1;
block3:
    jump block4;
block4:
    v10.i256 = phi (v3 block3) (v15 block5);
    v11.i256 = phi (v5 block3) (v14 block5);
    v12.i1 = lt v10 14.i256;
    br v12 block5 block6;
block5:
    v13.i8 = trunc v10 i8;
    evm_mstore8 191.i256 v13;
    mstore 192.i256 v11 i256;
    v14.i256 = evm_keccak256 160.i256 64.i256;
    v15.i256 = add v10 1.i256;
    jump block4;
block6:
    mstore 224.i256 v11 i256;
    evm_return 160.i256 96.i256;
}

object @Contract {
  section runtime {
    entry %entry;
  }
}
"#;

#[test]
fn hinted_ladders_dispatch_every_start_and_preserve_skipped_steps() {
    for (level, runs) in [
        (OptLevel::O2, None),
        (OptLevel::Os, None),
        (OptLevel::O2, Some(RunsTarget::Finite(200))),
        (OptLevel::O2, Some(RunsTarget::MaxRuntime)),
    ] {
        let (rolled, loops, tables) = compile_runtime(HINTED_LOOPS, level, None, false);
        assert_eq!((loops, tables), (2, 0));
        let (bytes, loops, tables) =
            compile_with_hint(HINTED_LOOPS, level, runs, false, LoopUnrollHint::Always);
        assert_eq!((loops, tables), (0, 2), "{level:?} {runs:?}");
        assert!(has_rel8_jump_table(&bytes));
        // Both zero-trip edges belong in the tables. A separate JUMPI
        // also prevents the backend from sharing the adjacent ladders.
        assert!(
            !decode_opcodes(&bytes).contains(&0x57),
            "{level:?} {runs:?}"
        );
        let mut reference = EvmHarness::from_runtime(&rolled);
        let mut actual = EvmHarness::from_runtime(&bytes);
        let mut total = 0;
        let mut baseline = 0;
        for a in 0u64..16 {
            for b in 0u64..16 {
                let data = calldata_2words(U256::from(256 + a), U256::from(b));
                let (expected, rg) = call_and_measure(&mut reference, &data);
                let (result, gas) = call_and_measure(&mut actual, &data);
                assert_eq!(expected, result, "{level:?} {runs:?} {a} {b}");
                total += gas;
                baseline += rg;
            }
        }
        assert!(total < baseline);
    }
}

#[test]
fn hinted_ladders_respect_profile_and_dispatch_limits() {
    use LoopUnrollHint::{Always, Never};
    for (level, runs, hint) in [
        (OptLevel::O0, None, Always),
        (OptLevel::O2, None, Never),
        (OptLevel::Os, None, Never),
        (OptLevel::O2, Some(RunsTarget::MaxRuntime), Never),
        (OptLevel::O2, Some(RunsTarget::Finite(0)), Always),
    ] {
        let (_, loops, tables) = compile_with_hint(HINTED_LOOPS, level, runs, false, hint);
        assert_eq!((loops, tables), (2, 0), "{level:?} {runs:?} {hint:?}");
    }

    // Too few keys, a domain wider than a packed table, or code that
    // must execute only on the taken edge.
    for (source, expected) in [
        (
            HINTED_LOOPS
                .replace("lt v4 15.", "lt v4 6.")
                .replace("lt v10 14.", "lt v10 6."),
            2,
        ),
        (
            HINTED_LOOPS
                .replace("and v0 15.", "and v0 31.")
                .replace("and v1 15.", "and v1 31."),
            2,
        ),
        (wots_like_source(15, Some(252)), 1),
    ] {
        for level in [OptLevel::O2, OptLevel::Os] {
            let (rolled, _, _) = compile_runtime(&source, level, None, false);
            let (bytes, loops, tables) = compile_with_hint(&source, level, None, false, Always);
            assert_eq!((loops, tables), (expected, 0), "{level:?} {source}");
            assert_eq!(
                bytes, rolled,
                "declined ladder changed the code for {level:?}"
            );
        }
    }
}

#[test]
fn size_keeps_a_valid_ladder_beside_an_oversized_loop() {
    // Each extra keccak feeds the next, so the body stays over budget.
    // Exercise both orders to catch dropping a previous success on rollback.
    for input in [5, 11] {
        let mut chain = String::new();
        let mut prev = input;
        for out in 20..48 {
            chain.push_str(&format!(
                "mstore 192.i256 v{prev} i256;\nv{out}.i256 = evm_keccak256 160.i256 64.i256;\n"
            ));
            prev = out;
        }
        chain.push_str(&format!("mstore 192.i256 v{prev} i256;"));
        // Keep the first exit distinct from the next loop header. Otherwise
        // rotating the first loop can require rotating its successor first.
        let source = HINTED_LOOPS
            .replace(
                "block3:\n    jump",
                "block3:\n    mstore 160.i256 v5 i256;\n    jump",
            )
            .replace(&format!("mstore 192.i256 v{input} i256;"), &chain);
        let (_, loops, tables) =
            compile_with_hint(&source, OptLevel::Os, None, false, LoopUnrollHint::Always);
        assert_eq!(
            (loops, tables),
            (1, 1),
            "oversized loop starts with v{input}"
        );
    }
}
