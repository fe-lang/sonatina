use std::fmt::Write;

use revm::primitives::{AccountInfo, Address, Bytes, Env, TransactTo, U256 as EvmU256, keccak256};
use sonatina_codegen::{
    compile::{EvmCompile, OptLevel},
    isa::evm::{
        EvmBackend, EvmCostPolicy, ImmediateMaterializationMode, LateCleanupProfile, RunsTarget,
        SwitchLoweringStrategy,
    },
    object::{CompileOptions, ObjectArtifact, compile_all_objects},
    stackalloc::StackifySearchProfile,
};
use sonatina_ir::{U256, isa::evm::Evm};

use super::{
    EvmHarness, ExecutionResult, Output, execution_gas_used, initial_tx_gas_for_call, parse_sona,
};

fn compile_switch(source: &str, strategy: SwitchLoweringStrategy, level: OptLevel) -> Vec<u8> {
    let mut compiler = EvmCompile::new(parse_sona(source).module).with_opt_level(level);
    let module = compiler.optimize();
    // Configure the override using the complete public optimization profile, and
    // cross-check Auto against EvmCompile below so profile drift fails the tests.
    let (profile, search, mode) = match level {
        OptLevel::O0 => (
            LateCleanupProfile::Off,
            StackifySearchProfile::Fast,
            ImmediateMaterializationMode::Balanced,
        ),
        OptLevel::O1 => (
            LateCleanupProfile::Speed,
            StackifySearchProfile::GreedyWide,
            ImmediateMaterializationMode::Balanced,
        ),
        OptLevel::O2 => (
            LateCleanupProfile::Speed,
            StackifySearchProfile::Exact,
            ImmediateMaterializationMode::Balanced,
        ),
        OptLevel::Os => (
            LateCleanupProfile::Size,
            StackifySearchProfile::Exact,
            ImmediateMaterializationMode::Size,
        ),
    };
    let backend = EvmBackend::new(Evm::new(module.ctx.triple))
        .with_late_cleanup_profile(profile)
        .with_stackify_search_profile(search)
        .with_immediate_materialization_mode(mode)
        .with_switch_lowering_strategy(strategy);
    let artifacts = compile_all_objects(module, &backend, &CompileOptions::default())
        .expect("switch should compile");
    if strategy == SwitchLoweringStrategy::Auto {
        let public = compiler.compile().expect("public compiler should succeed");
        assert_eq!(artifacts.len(), public.len());
        assert_eq!(artifacts[0].sections.len(), public[0].sections.len());
        for ((name, manual), (public_name, public_section)) in
            artifacts[0].sections.iter().zip(&public[0].sections)
        {
            assert_eq!(name, public_name);
            assert_eq!(manual.bytes, public_section.bytes);
        }
    }
    assert_eq!(artifacts.len(), 1);
    let artifact = artifacts.into_iter().next().unwrap();
    artifact
        .sections
        .into_iter()
        .find(|(name, _)| name.0 == "runtime")
        .unwrap()
        .1
        .bytes
}

fn switch_source(keys: &[U256], bits: usize) -> String {
    let mut source = String::from(
        "target = \"evm-ethereum-osaka\"\n\
         func public %entry() {\nblock0:\n\
         v0.i256 = evm_calldata_load 0.i256;\n",
    );
    let scrutinee = if bits == 256 {
        "v0"
    } else {
        writeln!(source, "v1.i{bits} = trunc v0 i{bits};").unwrap();
        "v1"
    };
    write!(source, "br_table {scrutinee} block1").unwrap();
    for (index, key) in keys.iter().enumerate() {
        write!(source, " (0x{key:x}.i{bits} block{})", index + 2).unwrap();
    }
    source.push_str(";\nblock1:\nmstore 0.i256 0.i256 i256;\nevm_return 0.i256 32.i256;\n");
    for (index, _) in keys.iter().enumerate() {
        writeln!(
            source,
            "block{}:\nmstore 0.i256 {}.i256 i256;\nevm_return 0.i256 32.i256;",
            index + 2,
            index + 1
        )
        .unwrap();
    }
    source.push_str("}\nobject @Contract { section runtime { entry %entry; } }\n");
    source
}

fn check_call(harness: &mut EvmHarness, calldata: &[u8], expected: U256) -> u64 {
    let result = harness.call(calldata);
    let ExecutionResult::Success {
        output: Output::Call(actual),
        ..
    } = &result
    else {
        panic!("calldata={calldata:?}: {result:?}");
    };
    assert_eq!(
        actual.as_ref(),
        expected.to_big_endian(),
        "calldata={calldata:?}"
    );
    execution_gas_used(&result) - initial_tx_gas_for_call(calldata)
}

#[test]
fn switch_lowering_scaling() {
    let mut measurements =
        String::from("cases strategy bytes min_gas mean_gas max_gas max_default_gas\n");
    for count in [1, 2, 4, 5, 6, 8, 16, 32, 64, 128] {
        // Spread selectors across both halves of the unsigned 32-bit domain, and
        // deliberately present them out of numeric order.
        let keys: Vec<_> = (0..count)
            .map(|index| {
                U256::from(
                    (index as u32)
                        .wrapping_mul(0x9e3779b9)
                        .wrapping_add(0x10203040),
                )
            })
            .collect();
        let source = switch_source(&keys, 32);
        let mut means = Vec::new();
        for strategy in [SwitchLoweringStrategy::Linear, SwitchLoweringStrategy::Tree] {
            let bytes = compile_switch(&source, strategy, OptLevel::O2);
            let mut harness = EvmHarness::from_runtime(&bytes);
            let gas: Vec<_> = keys
                .iter()
                .enumerate()
                .map(|(index, &key)| {
                    check_call(&mut harness, &key.to_big_endian(), (index + 1).into())
                })
                .collect();
            let unknown: Vec<_> = keys
                .iter()
                .map(|key| key + U256::one())
                .chain([U256::zero(), u32::MAX.into()])
                .collect();
            let default_gas = unknown
                .into_iter()
                .map(|key| check_call(&mut harness, &key.to_big_endian(), U256::zero()))
                .max()
                .unwrap();
            let sum: u64 = gas.iter().sum();
            means.push(sum);
            writeln!(
                measurements,
                "{count:3} {strategy:?} {} {} {:.1} {} {default_gas}",
                bytes.len(),
                gas.iter().min().unwrap(),
                sum as f64 / count as f64,
                gas.iter().max().unwrap()
            )
            .unwrap();
        }
        if count >= 8 {
            assert!(
                means[1] < means[0],
                "tree should reduce average gas for {count} cases"
            );
        }
    }
    println!("{measurements}");
    insta::assert_snapshot!("switch_lowering_scaling", measurements);
}

#[test]
fn switch_lowering_unsigned_words_and_narrow_values() {
    for bits in [8, 16, 32, 64, 128, 256] {
        let max = U256::MAX >> (256 - bits);
        let high = U256::one() << (bits - 1);
        let keys = [
            max,
            7.into(),
            high,
            U256::zero(),
            high - U256::one(),
            2.into(),
            max - U256::one(),
        ];
        let source = switch_source(&keys, bits);
        for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2, OptLevel::Os] {
            for strategy in [SwitchLoweringStrategy::Linear, SwitchLoweringStrategy::Tree] {
                let bytes = compile_switch(&source, strategy, level);
                let mut harness = EvmHarness::from_runtime(&bytes);
                let inputs = keys.iter().copied().chain([
                    1.into(),
                    3.into(),
                    6.into(),
                    high + U256::one(),
                    max - U256::from(2),
                ]);
                for input in inputs {
                    let expected = keys
                        .iter()
                        .position(|&key| key == input)
                        .map_or(0, |index| index + 1);
                    check_call(&mut harness, &input.to_big_endian(), expected.into());
                    if bits < 256 {
                        check_call(
                            &mut harness,
                            &(input | (U256::one() << bits)).to_big_endian(),
                            expected.into(),
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn switch_lowering_automatic_profile_selection() {
    // Sparse, unbounded switches still stay linear under Os.
    let keys: Vec<_> = (0..16).map(|index| U256::from(index * 3)).collect();
    let source = switch_source(&keys, 256);
    let (minimum, _) = compile_switch_with_policy(
        &source,
        SwitchLoweringStrategy::Auto,
        OptLevel::Os,
        Some(EvmCostPolicy::min_size()),
        true,
        false,
    );
    assert_eq!(
        minimum,
        compile_switch(&source, SwitchLoweringStrategy::Linear, OptLevel::Os)
    );
    for (level, expected) in [
        (OptLevel::O0, SwitchLoweringStrategy::Linear),
        (OptLevel::Os, SwitchLoweringStrategy::Linear),
        (OptLevel::O1, SwitchLoweringStrategy::Tree),
        (OptLevel::O2, SwitchLoweringStrategy::Tree),
    ] {
        assert_eq!(
            compile_switch(&source, SwitchLoweringStrategy::Auto, level),
            compile_switch(&source, expected, level)
        );
    }
}

#[test]
fn switch_lowering_keeps_linear_when_pivot_materialization_is_expensive() {
    let pivot = U256::one() << 200;
    let keys = [
        U256::one(),
        2.into(),
        pivot,
        pivot + U256::one(),
        pivot + U256::from(2),
    ];
    let source = switch_source(&keys, 256);
    let linear = compile_switch(&source, SwitchLoweringStrategy::Linear, OptLevel::O2);
    let tree = compile_switch(&source, SwitchLoweringStrategy::Tree, OptLevel::O2);
    assert_eq!(linear, tree);
    let mut harness = EvmHarness::from_runtime(&tree);
    for (index, key) in keys.into_iter().enumerate() {
        check_call(&mut harness, &key.to_big_endian(), (index + 1).into());
    }
}

#[test]
fn switch_lowering_fe_dispatch_64() {
    let source = include_str!("../fixtures/fe_dispatch_64.sntn");
    let mut measurements = String::from("strategy bytes min_gas mean_gas max_gas unknown_gas\n");
    for strategy in [SwitchLoweringStrategy::Linear, SwitchLoweringStrategy::Tree] {
        let bytes = compile_switch(source, strategy, OptLevel::O2);
        assert_eq!(bytes, compile_switch(source, strategy, OptLevel::O1));
        if strategy == SwitchLoweringStrategy::Tree {
            for level in [OptLevel::O1, OptLevel::O2] {
                assert_eq!(
                    bytes,
                    compile_switch(source, SwitchLoweringStrategy::Auto, level)
                );
            }
        }
        let mut harness = EvmHarness::from_runtime(&bytes);
        let gas: Vec<_> = (0..64)
            .map(|index| {
                let hash = keccak256(format!("f{index:03}()"));
                check_call(&mut harness, &hash[..4], U256::from(index))
            })
            .collect();
        let unknown = [0xde, 0xad, 0xbe, 0xef];
        let result = harness.call(&unknown);
        assert!(matches!(result, ExecutionResult::Revert { .. }));
        let unknown_gas = execution_gas_used(&result) - initial_tx_gas_for_call(&unknown);
        let setter = keccak256("setSink(uint256)");
        for calldata in [&[][..], &[0][..], &[0, 0][..], &[0, 0, 0][..], &setter[..4]] {
            assert!(matches!(
                harness.call(calldata),
                ExecutionResult::Revert { .. }
            ));
        }
        let setter_calldata = [&setter[..4], &U256::from(123).to_big_endian()].concat();
        check_call(&mut harness, &setter_calldata, 123.into());
        check_call(&mut harness, &keccak256("sink()")[..4], 123.into());

        // Enter a valid selector with value to verify that routing still reaches
        // Fe's generated nonpayable wrapper before executing the handler.
        let caller = Address::repeat_byte(0x34);
        harness.db.insert_account_info(
            caller,
            AccountInfo {
                balance: EvmU256::from(100),
                ..AccountInfo::default()
            },
        );
        let mut env = Env::default();
        env.tx.clear();
        env.tx.caller = caller;
        env.tx.transact_to = TransactTo::Call(harness.contract);
        env.tx.data = Bytes::copy_from_slice(&keccak256("f000()")[..4]);
        env.tx.value = EvmU256::from(1);
        let (result, _) = EvmHarness::run_tx(harness.db, env);
        assert!(matches!(result, ExecutionResult::Revert { .. }));
        writeln!(
            measurements,
            "{strategy:?} {} {} {:.1} {} {unknown_gas}",
            bytes.len(),
            gas.iter().min().unwrap(),
            gas.iter().sum::<u64>() as f64 / gas.len() as f64,
            gas.iter().max().unwrap()
        )
        .unwrap();
    }
    println!("{measurements}");
    insta::assert_snapshot!("switch_lowering_fe_dispatch_64", measurements);
}

#[test]
fn switch_lowering_under_stack_pressure() {
    // Each bit selects one of 18 independent calldata words, preserving the
    // distinct per-edge live sets from the cost-model regression reproducers.
    let mixed_keys = (0..7)
        .map(|index| {
            if index < 3 {
                (U256::one() << (120 + index)) - U256::one()
            } else {
                (U256::one() << 140) + U256::from(index)
            }
        })
        .collect::<Vec<_>>();
    let boundary_keys = (0..9)
        .rev()
        .map(|index| {
            if index < 4 {
                U256::from(index + 1)
            } else {
                (U256::one() << 200) - U256::one() + U256::from(index - 4)
            }
        })
        .collect::<Vec<_>>();
    let examples: [(&str, Vec<U256>, &[u32]); 4] = [
        (
            "six",
            (1..=6).map(U256::from).collect(),
            &[0x3b7cf, 0x3b7cf, 0x2f68c, 0x22625, 0x349f2, 0x2b00e],
        ),
        (
            "mixed",
            mixed_keys,
            &[
                0x39e34, 0x244ed, 0x26e29, 0x31317, 0x2a494, 0x2aa31, 0x35a83,
            ],
        ),
        (
            "subtree",
            boundary_keys,
            &[
                0x2b0f1, 0x3f972, 0x3f144, 0x24e52, 0x2c998, 0x3b870, 0x37db1, 0x37d29, 0x35bd3,
            ],
        ),
        (
            "large",
            (1..=32).map(U256::from).collect(),
            &[
                0x2727c, 0x2161c, 0x2c83c, 0x3b2b7, 0x3bc5e, 0x33512, 0x3c5d1, 0x29370, 0x37f38,
                0x2936c, 0x23546, 0x2384a, 0x3eb63, 0x25f81, 0x3249d, 0x3686b, 0x220cd, 0x3d440,
                0x23896, 0x2ec85, 0x2c7bf, 0x3284e, 0x26c62, 0x327aa, 0x35e8f, 0x2f762, 0x28c38,
                0x2f103, 0x32ee5, 0x28d30, 0x331af, 0x22ebb,
            ],
        ),
    ];
    let mut measurements = String::from("example level strategy bytes mean_gas max_gas\n");
    for (name, keys, masks) in examples {
        let mut source = String::from(
            "target = \"evm-ethereum-osaka\"\nfunc public %entry() {\nblock0:\n\
             v0.i256 = evm_calldata_load 0.i256;\n",
        );
        let payload: Vec<_> = (1..=18).map(|index| U256::from(index * 17)).collect();
        for (index, _) in payload.iter().enumerate() {
            writeln!(
                source,
                "v{}.i256 = evm_calldata_load {}.i256;",
                index + 1,
                (index + 1) * 32
            )
            .unwrap();
        }
        source.push_str("br_table v0 block1");
        for (index, key) in keys.iter().enumerate() {
            write!(source, " (0x{key:x}.i256 block{})", index + 2).unwrap();
        }
        source.push_str(";\nblock1:\nevm_revert 0.i256 0.i256;\n");
        let mut next_value = payload.len() + 1;
        for (index, mask) in masks.iter().enumerate() {
            writeln!(source, "block{}:", index + 2).unwrap();
            let mut sum = format!("{}.i256", index + 1);
            for (word, _) in payload.iter().enumerate() {
                if mask & (1 << word) != 0 {
                    writeln!(source, "v{next_value}.i256 = add {sum} v{};", word + 1).unwrap();
                    sum = format!("v{next_value}");
                    next_value += 1;
                }
            }
            writeln!(
                source,
                "mstore 0.i256 {sum} i256;\nevm_return 0.i256 32.i256;"
            )
            .unwrap();
        }
        source.push_str("}\nobject @Contract { section runtime { entry %entry; } }\n");
        for level in [OptLevel::O1, OptLevel::O2] {
            let linear = compile_switch(&source, SwitchLoweringStrategy::Linear, level);
            let auto = compile_switch(&source, SwitchLoweringStrategy::Auto, level);
            if keys.len() <= 8 {
                assert_eq!(auto, linear, "{name} {level:?} should remain linear");
            } else {
                assert_ne!(auto, linear, "{name} {level:?} should still split");
            }
            let mut total_gas = Vec::new();
            for (strategy, bytes) in [("Linear", linear), ("Auto", auto)] {
                let mut harness = EvmHarness::from_runtime(&bytes);
                let gas: Vec<_> = keys
                    .iter()
                    .zip(masks)
                    .enumerate()
                    .map(|(index, (key, mask))| {
                        let calldata: Vec<_> = [*key]
                            .iter()
                            .chain(&payload)
                            .flat_map(|word| word.to_big_endian())
                            .collect();
                        let expected = payload
                            .iter()
                            .enumerate()
                            .filter(|(word, _)| mask & (1 << word) != 0)
                            .fold(U256::from(index + 1), |sum, (_, value)| sum + value);
                        check_call(&mut harness, &calldata, expected)
                    })
                    .collect();
                for unknown in [U256::zero(), U256::MAX] {
                    assert!(matches!(
                        harness.call(&unknown.to_big_endian()),
                        ExecutionResult::Revert { .. }
                    ));
                }
                let sum: u64 = gas.iter().sum();
                total_gas.push(sum);
                writeln!(
                    measurements,
                    "{name} {level:?} {strategy} {} {:.2} {}",
                    bytes.len(),
                    sum as f64 / keys.len() as f64,
                    gas.iter().max().unwrap()
                )
                .unwrap();
            }
            assert!(total_gas[1] <= total_gas[0], "{name} {level:?}");
            if name == "large" {
                assert!(total_gas[1] * 3 < total_gas[0] * 2);
            }
        }
    }
    insta::assert_snapshot!("switch_lowering_under_stack_pressure", measurements);
}

#[test]
fn switch_lowering_preserves_shared_phi_edges_and_loops() {
    let source = r#"
target = "evm-ethereum-osaka"
func public %entry() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i1 = eq v0 0.i256;
    br v1 block3 block1;
block1:
    v2.i256 = phi (v0 block0) (v4 block1);
    v3.i256 = phi (7.i256 block0) (v5 block1);
    v4.i256 = sub v2 1.i256;
    v5.i256 = add v3 v2;
br_table v2 block3 (1.i256 block1) (2.i256 block1) (3.i256 block1) (4.i256 block1) (5.i256 block1) (6.i256 block1) (7.i256 block1) (8.i256 block1) (9.i256 block1) (10.i256 block1) (11.i256 block1) (12.i256 block1) (13.i256 block2) (14.i256 block2) (15.i256 block3) (16.i256 block3);
block2:
    v6.i256 = mul v2 100.i256;
    jump block3;
block3:
    v7.i256 = phi (99.i256 block0) (v3 block1) (v6 block2);
    mstore 0.i256 v7 i256;
    evm_return 0.i256 32.i256;
}
object @Contract { section runtime { entry %entry; } }
"#;
    for level in [OptLevel::O0, OptLevel::O1, OptLevel::O2] {
        for strategy in [
            SwitchLoweringStrategy::Auto,
            SwitchLoweringStrategy::Linear,
            SwitchLoweringStrategy::Tree,
        ] {
            let bytes = compile_switch(source, strategy, level);
            let mut harness = EvmHarness::from_runtime(&bytes);
            for input in 0..20 {
                let expected = match input {
                    0 => 99,
                    1..=12 => 7 + input * (input + 1) / 2,
                    13 | 14 => input * 100,
                    _ => 7,
                };
                check_call(
                    &mut harness,
                    &U256::from(input).to_big_endian(),
                    expected.into(),
                );
            }
        }
    }
}

fn masked_switch(keys: usize) -> String {
    let values = (0..keys).map(U256::from).collect::<Vec<_>>();
    switch_source(&values, 256).replace("br_table v0", "v1.i256 = and v0 15.i256;\nbr_table v1")
}

#[test]
fn size_dispatch_needs_enough_bounded_cases() {
    for (keys, packed) in [(7, false), (8, true)] {
        let source = masked_switch(keys);
        let bytes = compile_switch(&source, SwitchLoweringStrategy::Auto, OptLevel::Os);
        let linear = compile_switch(&source, SwitchLoweringStrategy::Linear, OptLevel::Os);
        assert_eq!(has_any_jump_table(&bytes), packed);
        if packed {
            assert!(bytes.len() < linear.len());
        } else {
            assert_eq!(bytes, linear);
        }
        let mut harness = EvmHarness::from_runtime(&bytes);
        for i in 0..16 {
            let expected = if i < keys { i + 1 } else { 0 };
            check_call(
                &mut harness,
                &U256::from(i).to_big_endian(),
                U256::from(expected),
            );
        }
    }
}

#[test]
fn size_dispatch_retries_linear_for_distant_targets() {
    // Keep the last arm beyond relative range, and put the whole switch
    // above 64 KiB. Uncapped section compilation must still succeed.
    let mut prefix = String::new();
    for i in 0..500 {
        let mut log = String::from("evm_log4 0.i256 0.i256");
        for j in 0..4 {
            write!(
                log,
                " 0x123456789abcdef0123456789abcdef0123456789abcdef0123456789abc{:04x}.i256",
                4 * i + j
            )
            .unwrap();
        }
        writeln!(prefix, "{log};").unwrap();
    }
    let mut source = masked_switch(16);
    for arm in 2..18 {
        let block = format!("block{arm}:");
        source = source.replace(
            &block,
            &format!(
                "{block}\nevm_log1 0.i256 0.i256 0x123456789abcdef0123456789abcdef0{arm:02x}.i256;"
            ),
        );
    }
    let auto = |src| {
        compile_switch_with_policy(
            src,
            SwitchLoweringStrategy::Auto,
            OptLevel::Os,
            None,
            true,
            false,
        )
        .0
    };
    let b = auto(&source);
    assert!(has_abs16_jump_table(&b));
    let large = source.replace(
        "v0.i256 = evm_calldata_load",
        &format!("{prefix}v0.i256 = evm_calldata_load"),
    );
    let result = auto(&large);
    assert!(result.len() > u16::MAX as usize);
    assert!(!has_any_jump_table(&result));
    assert_eq!(
        result,
        compile_switch_with_policy(
            &large,
            SwitchLoweringStrategy::Linear,
            OptLevel::Os,
            None,
            false,
            false
        )
        .0
    );
}

#[test]
fn switch_lowering_dense_jump_tables_revm() {
    // 1) Bounded 16-case switch (`and 15`) -> Rel8 jump table (BYTE + PC + ADD + JUMP).
    let mut bounded = String::from(
        "target = \"evm-ethereum-osaka\"\n\
         func public %entry() {\nblock0:\n\
         v0.i256 = evm_calldata_load 0.i256;\n\
         v1.i256 = and v0 15.i256;\n\
         br_table v1 block17",
    );
    for k in 0..16 {
        write!(bounded, " ({k}.i256 block{})", k + 1).unwrap();
    }
    bounded.push_str(";\n");
    for k in 0..16 {
        writeln!(
            bounded,
            "block{}:\nmstore 0.i256 {}.i256 i256;\nevm_return 0.i256 32.i256;",
            k + 1,
            k * 100 + 7
        )
        .unwrap();
    }
    bounded.push_str(
        "block17:\nmstore 0.i256 9999.i256 i256;\nevm_return 0.i256 32.i256;\n}\n\
         object @Contract { section runtime { entry %entry; } }\n",
    );
    let linear = compile_switch(&bounded, SwitchLoweringStrategy::Linear, OptLevel::Os);
    for policy in [None, Some(EvmCostPolicy::min_size())] {
        let (small, _) = compile_switch_with_policy(
            &bounded,
            SwitchLoweringStrategy::Auto,
            OptLevel::Os,
            policy,
            true,
            false,
        );
        assert!(has_any_jump_table(&small));
        assert!(small.len() < linear.len());
        let mut harness = EvmHarness::from_runtime(&small);
        for input in 0..32u64 {
            check_call(
                &mut harness,
                &U256::from(input).to_big_endian(),
                U256::from((input & 15) * 100 + 7),
            );
        }
    }
    let bytes = compile_switch(&bounded, SwitchLoweringStrategy::Auto, OptLevel::O2);
    // Verify Rel8 sequence `BYTE(0x1a) PC(0x58) ADD(0x01) JUMP(0x56)` (the
    // `SWAP1` before `BYTE` may be eliminated by hoisting `PUSH32` past the index).
    assert!(
        bytes.windows(4).any(|w| w == [0x1a, 0x58, 0x01, 0x56]),
        "bounded 16-case switch should lower to Rel8 jump table"
    );
    let mut harness = EvmHarness::from_runtime(&bytes);
    for input in [0u64, 1, 2, 7, 14, 15, 16, 31, 0x10005] {
        check_call(
            &mut harness,
            &U256::from(input).to_big_endian(),
            U256::from((input & 15) * 100 + 7),
        );
    }
    check_call(&mut harness, &U256::MAX.to_big_endian(), U256::from(1507));

    // 2) Unbounded 10-case switch with holes -> bounds-checked jump table.
    let mut unbounded = String::from(
        "target = \"evm-ethereum-osaka\"\n\
         func public %entry() {\nblock0:\n\
         v0.i256 = evm_calldata_load 0.i256;\n\
         br_table v0 block100",
    );
    let keys = [0u64, 1, 2, 4, 5, 7, 9, 10, 12, 14];
    for (idx, &k) in keys.iter().enumerate() {
        write!(unbounded, " ({k}.i256 block{})", idx + 1).unwrap();
    }
    unbounded.push_str(";\n");
    for (idx, &k) in keys.iter().enumerate() {
        writeln!(
            unbounded,
            "block{}:\nmstore 0.i256 {}.i256 i256;\nevm_return 0.i256 32.i256;",
            idx + 1,
            k * 10 + 1
        )
        .unwrap();
    }
    unbounded.push_str(
        "block100:\nmstore 0.i256 777.i256 i256;\nevm_return 0.i256 32.i256;\n}\n\
         object @Contract { section runtime { entry %entry; } }\n",
    );
    let ubytes = compile_switch(&unbounded, SwitchLoweringStrategy::Auto, OptLevel::O2);
    assert!(
        ubytes.windows(4).any(|w| w == [0x1a, 0x58, 0x01, 0x56])
            || ubytes.windows(4).any(|w| w == [0x1b, 0x60, 0xf0, 0x1c]),
        "unbounded 10-case switch should lower to a jump table"
    );
    let mut uharness = EvmHarness::from_runtime(&ubytes);
    let test_inputs = [
        U256::from(0),
        U256::from(1),
        U256::from(3), // hole -> default
        U256::from(6), // hole -> default
        U256::from(14),
        U256::from(15), // max+1 -> default
        U256::from(16),
        U256::one() << 16,
        U256::one() << 64,
        U256::MAX,
    ];
    for input in test_inputs {
        let expected = if input <= U256::from(14) && keys.contains(&input.as_u64()) {
            U256::from(input.as_u64() * 10 + 1)
        } else {
            U256::from(777)
        };
        check_call(&mut uharness, &input.to_big_endian(), expected);
    }
}

#[test]
fn switch_formation_respects_the_size_cutoff() {
    for (mask, level, packed) in [
        (7, OptLevel::O2, true),
        (7, OptLevel::Os, false),
        (15, OptLevel::Os, true),
    ] {
        let mut chain = format!(
            "target = \"evm-ethereum-osaka\"\n\
         func public %entry() {{\nblock0:\n\
         v0.i256 = evm_calldata_load 0.i256;\n\
         v1.i256 = and v0 {mask}.i256;\n\
         v2.i1 = eq v1 0.i256;\n\
         br v2 block20 block1;\n",
        );
        for k in 1..mask {
            let next = if k < mask - 1 {
                format!("block{}", k + 1)
            } else {
                format!("block{}", 20 + mask)
            };
            writeln!(
                chain,
                "block{k}:\nv{}.i1 = eq v1 {k}.i256;\nbr v{} block{} {next};",
                20 + k,
                20 + k,
                20 + k
            )
            .unwrap();
        }
        for k in 0..=mask {
            writeln!(
                chain,
                "block{}:\nmstore 0.i256 {}.i256 i256;\nevm_return 0.i256 32.i256;",
                20 + k,
                k * 11 + 3
            )
            .unwrap();
        }
        chain.push_str("}\nobject @Contract { section runtime { entry %entry; } }\n");
        let cbytes = compile_switch(&chain, SwitchLoweringStrategy::Auto, level);
        assert_eq!(has_any_jump_table(&cbytes), packed);
        let mut harness = EvmHarness::from_runtime(&cbytes);
        for k in 0..32u64 {
            check_call(
                &mut harness,
                &U256::from(k).to_big_endian(),
                U256::from((k & mask) * 11 + 3),
            );
        }
    }
}

fn has_rel8_jump_table(bytes: &[u8]) -> bool {
    bytes.windows(4).any(|w| w == [0x1a, 0x58, 0x01, 0x56])
}

fn has_abs16_jump_table(bytes: &[u8]) -> bool {
    bytes.windows(4).any(|w| w == [0x1b, 0x60, 0xf0, 0x1c])
}

fn has_any_jump_table(bytes: &[u8]) -> bool {
    has_rel8_jump_table(bytes) || has_abs16_jump_table(bytes)
}

fn compile_switch_with_policy(
    source: &str,
    strategy: SwitchLoweringStrategy,
    level: OptLevel,
    policy: Option<EvmCostPolicy>,
    record_lowering: bool,
    emit_geas: bool,
) -> (Vec<u8>, Vec<ObjectArtifact>) {
    let mut compiler = EvmCompile::new(parse_sona(source).module)
        .with_opt_level(level)
        .with_cost_policy(policy);
    let module = compiler.optimize();
    let (profile, imm_mode) = match (level, policy) {
        (OptLevel::O0, _) => (LateCleanupProfile::Off, ImmediateMaterializationMode::Gas),
        (_, Some(p)) => (
            if p.is_min_size() {
                LateCleanupProfile::Size
            } else {
                LateCleanupProfile::Speed
            },
            match p.target_runs {
                RunsTarget::Finite(0..=50) => ImmediateMaterializationMode::Size,
                RunsTarget::Finite(51..=1_000) => ImmediateMaterializationMode::Balanced,
                RunsTarget::Finite(_) | RunsTarget::MaxRuntime => ImmediateMaterializationMode::Gas,
            },
        ),
        (OptLevel::O1 | OptLevel::O2, None) => (
            LateCleanupProfile::Speed,
            ImmediateMaterializationMode::Balanced,
        ),
        (OptLevel::Os, None) => (LateCleanupProfile::Size, ImmediateMaterializationMode::Size),
    };
    let search = match level {
        OptLevel::O0 => StackifySearchProfile::Fast,
        OptLevel::O1 => StackifySearchProfile::GreedyWide,
        OptLevel::O2 | OptLevel::Os => StackifySearchProfile::Exact,
    };
    let mut backend = EvmBackend::new(Evm::new(module.ctx.triple))
        .with_late_cleanup_profile(profile)
        .with_stackify_search_profile(search)
        .with_immediate_materialization_mode(imm_mode)
        .with_switch_lowering_strategy(strategy)
        .with_lowering_record(record_lowering);
    if let Some(p) = policy {
        backend = backend.with_cost_policy(p);
    }
    let opts = CompileOptions {
        emit_geas,
        ..CompileOptions::default()
    };
    let artifacts = compile_all_objects(module, &backend, &opts).expect("switch should compile");
    let runtime = artifacts[0]
        .sections
        .iter()
        .find(|(name, _)| name.0 == "runtime")
        .unwrap()
        .1
        .bytes
        .clone();
    (runtime, artifacts)
}

#[test]
fn switch_lowering_four_target_decision_tree_revm() {
    let source = r#"
target = "evm-ethereum-osaka"

func public %entry() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = and v0 3.i256;
    v2.i1 = lt v1 3.i256;
    br v2 block1 block6;

block1:
    v3.i1 = lt v1 2.i256;
    br v3 block2 block5;

block2:
    v4.i1 = is_zero v1;
    br v4 block3 block4;

block3:
    mstore 0.i256 17.i256 i256;
    evm_return 0.i256 32.i256;

block4:
    mstore 0.i256 18.i256 i256;
    evm_return 0.i256 32.i256;

block5:
    mstore 0.i256 19.i256 i256;
    evm_return 0.i256 32.i256;

block6:
    mstore 0.i256 20.i256 i256;
    evm_return 0.i256 32.i256;
}

object @Contract {
    section runtime {
        entry %entry;
    }
}
"#;

    let inputs = [
        U256::from(0),
        U256::from(1),
        U256::from(2),
        U256::from(3),
        U256::from(4),
        U256::from(7),
        U256::MAX,
    ];
    let check_all = |bytes: &[u8]| -> Vec<u64> {
        let mut harness = EvmHarness::from_runtime(bytes);
        inputs
            .iter()
            .map(|&input| {
                let expected = U256::from(17 + (input & U256::from(3)).low_u64());
                check_call(&mut harness, &input.to_big_endian(), expected)
            })
            .collect()
    };

    // High runs (1M), MaxRuntime, and uncapped MaxRuntime all lower to Rel8 jump table.
    let (linear_bytes, _) = compile_switch_with_policy(
        source,
        SwitchLoweringStrategy::Linear,
        OptLevel::O2,
        Some(EvmCostPolicy::for_runs(1_000_000)),
        false,
        false,
    );
    assert!(!has_any_jump_table(&linear_bytes));
    let linear_gas = check_all(&linear_bytes);

    for (label, policy) in [
        ("runs_1m", EvmCostPolicy::for_runs(1_000_000)),
        ("max_runtime", EvmCostPolicy::max_runtime()),
        (
            "max_uncapped",
            EvmCostPolicy::max_runtime().with_max_runtime_bytes(None),
        ),
    ] {
        let (bytes, _) = compile_switch_with_policy(
            source,
            SwitchLoweringStrategy::Auto,
            OptLevel::O2,
            Some(policy),
            false,
            false,
        );
        assert!(
            has_rel8_jump_table(&bytes),
            "{label}: bounded 4-target tree should lower to Rel8 jump table"
        );
        let jt_gas = check_all(&bytes);
        let linear_sum: u64 = linear_gas[..4].iter().sum();
        let jt_sum: u64 = jt_gas[..4].iter().sum();
        assert!(
            jt_sum < linear_sum,
            "{label}: jump table gas ({jt_sum}) should beat linear tree ({linear_sum})"
        );

        // Record-on/off determinism and geas byte-exactness + round trip.
        let (recorded_bytes, _) = compile_switch_with_policy(
            source,
            SwitchLoweringStrategy::Auto,
            OptLevel::O2,
            Some(policy),
            true,
            false,
        );
        assert_eq!(bytes, recorded_bytes, "{label}: record-on/off determinism");

        let (geas_bytes, geas_arts) = compile_switch_with_policy(
            source,
            SwitchLoweringStrategy::Auto,
            OptLevel::O2,
            Some(policy),
            false,
            true,
        );
        assert_eq!(
            bytes, geas_bytes,
            "{label}: geas emission must not alter bytes"
        );
        assert!(geas_arts[0].sections[0].geas.is_some());
        super::evm_geas::check_artifacts(label, &geas_arts);
    }

    // Policy negatives: Os, min-size (Finite(0)), low runs (50), default O2 (no policy).
    for (label, level, policy) in [
        ("Os", OptLevel::Os, None),
        ("min_size", OptLevel::O2, Some(EvmCostPolicy::min_size())),
        ("low_runs", OptLevel::O2, Some(EvmCostPolicy::for_runs(50))),
        ("default_o2", OptLevel::O2, None),
    ] {
        let (bytes, _) = compile_switch_with_policy(
            source,
            SwitchLoweringStrategy::Auto,
            level,
            policy,
            false,
            false,
        );
        assert!(
            !has_any_jump_table(&bytes),
            "{label}: must NOT emit 4-target jump table"
        );
        check_all(&bytes);
    }

    // Cold helper under MaxRuntime gets scaled down to low effective runs -> stays tree.
    let cold_source = source.replace("func public %entry()", "func cold public %entry()");
    let (cold_bytes, _) = compile_switch_with_policy(
        &cold_source,
        SwitchLoweringStrategy::Auto,
        OptLevel::O2,
        Some(EvmCostPolicy::max_runtime()),
        false,
        false,
    );
    assert!(
        !has_any_jump_table(&cold_bytes),
        "cold function must NOT emit 4-target jump table even under MaxRuntime"
    );
    check_all(&cold_bytes);
}

#[test]
fn switch_lowering_four_target_direct_br_table_and_negatives_revm() {
    let high = Some(EvmCostPolicy::for_runs(1_000_000));
    let max_rt = Some(EvmCostPolicy::max_runtime());

    // 1) Direct IR 3-key + default on non-3 default lanes (lane 0 and lane 2), and
    //    direct IR with all 4 explicit keys `0..=3`.
    let direct_cases = [
        (
            "def_lane0",
            "br_table v1 block1 (1.i256 block2) (2.i256 block3) (3.i256 block4);",
        ),
        (
            "def_lane2",
            "br_table v1 block3 (0.i256 block1) (1.i256 block2) (3.i256 block4);",
        ),
        (
            "all_4_keys",
            "br_table v1 block5 (0.i256 block1) (1.i256 block2) (2.i256 block3) (3.i256 block4);",
        ),
    ];

    for (name, term) in direct_cases {
        let src = format!(
            r#"
target = "evm-ethereum-osaka"

func public %entry() {{
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = and v0 3.i256;
    {term}
block1:
    mstore 0.i256 101.i256 i256;
    evm_return 0.i256 32.i256;
block2:
    mstore 0.i256 102.i256 i256;
    evm_return 0.i256 32.i256;
block3:
    mstore 0.i256 103.i256 i256;
    evm_return 0.i256 32.i256;
block4:
    mstore 0.i256 104.i256 i256;
    evm_return 0.i256 32.i256;
block5:
    mstore 0.i256 999.i256 i256;
    evm_return 0.i256 32.i256;
}}

object @Contract {{
    section runtime {{
        entry %entry;
    }}
}}
"#
        );
        for policy in [high, max_rt] {
            let (bytes, _) = compile_switch_with_policy(
                &src,
                SwitchLoweringStrategy::Auto,
                OptLevel::O2,
                policy,
                false,
                false,
            );
            assert!(
                has_rel8_jump_table(&bytes),
                "{name}: direct 4-target br_table should emit Rel8 jump table"
            );
            let mut harness = EvmHarness::from_runtime(&bytes);
            for input in [0u64, 1, 2, 3, 4, 7] {
                check_call(
                    &mut harness,
                    &U256::from(input).to_big_endian(),
                    U256::from(101 + (input & 3)),
                );
            }
            check_call(&mut harness, &U256::MAX.to_big_endian(), U256::from(104));
        }

        // Low runs and Linear mode stay non-table.
        let (low_bytes, _) = compile_switch_with_policy(
            &src,
            SwitchLoweringStrategy::Auto,
            OptLevel::O2,
            Some(EvmCostPolicy::for_runs(50)),
            false,
            false,
        );
        assert!(
            !has_any_jump_table(&low_bytes),
            "{name}: low runs stays linear"
        );
    }

    // 2) Duplicate destination with 4 differing phi inputs forms a 4-target jump table
    //    and executes cleanly in REVM.
    let phi_diff_src = r#"
target = "evm-ethereum-osaka"

func public %entry() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = and v0 3.i256;
    v2.i1 = lt v1 3.i256;
    br v2 block1 block6;
block1:
    v3.i1 = lt v1 2.i256;
    br v3 block2 block5;
block2:
    v4.i1 = is_zero v1;
    br v4 block3 block4;
block3:
    v10.i256 = add v0 10.i256;
    jump block7;
block4:
    v11.i256 = add v0 20.i256;
    jump block7;
block5:
    v12.i256 = add v0 30.i256;
    jump block7;
block6:
    v13.i256 = add v0 40.i256;
    jump block7;
block7:
    v14.i256 = phi (v10 block3) (v11 block4) (v12 block5) (v13 block6);
    mstore 0.i256 v14 i256;
    evm_return 0.i256 32.i256;
}

object @Contract {
    section runtime {
        entry %entry;
    }
}
"#;
    let (phi_bytes, _) = compile_switch_with_policy(
        phi_diff_src,
        SwitchLoweringStrategy::Auto,
        OptLevel::O2,
        high,
        false,
        false,
    );
    assert!(
        has_rel8_jump_table(&phi_bytes),
        "4-target tree with 4 distinct arm computations into join phi should use Rel8 jump table"
    );
    let mut phi_harness = EvmHarness::from_runtime(&phi_bytes);
    for input in [0u64, 1, 2, 3, 4, 5, 6, 7] {
        let delta = ((input & 3) + 1) * 10;
        check_call(
            &mut phi_harness,
            &U256::from(input).to_big_endian(),
            U256::from(input + delta),
        );
    }

    // 3) Structural negatives at MaxRuntime: ub == 4, unbounded, duplicate target (3 outcomes).
    let neg_cases = [
        (
            "ub4",
            "v1.i256 = evm_umod v0 5.i256;\nbr_table v1 block4 (0.i256 block1) (1.i256 block2) (2.i256 block3);",
        ),
        (
            "unbounded",
            "br_table v0 block4 (0.i256 block1) (1.i256 block2) (2.i256 block3);",
        ),
        (
            "dup_target",
            "v1.i256 = and v0 3.i256;\nbr_table v1 block1 (0.i256 block1) (1.i256 block2) (2.i256 block3);",
        ),
    ];
    for (name, dispatch) in neg_cases {
        let src = format!(
            r#"
target = "evm-ethereum-osaka"

func public %entry() {{
block0:
    v0.i256 = evm_calldata_load 0.i256;
    {dispatch}
block1:
    mstore 0.i256 11.i256 i256;
    evm_return 0.i256 32.i256;
block2:
    mstore 0.i256 22.i256 i256;
    evm_return 0.i256 32.i256;
block3:
    mstore 0.i256 33.i256 i256;
    evm_return 0.i256 32.i256;
block4:
    mstore 0.i256 44.i256 i256;
    evm_return 0.i256 32.i256;
}}

object @Contract {{
    section runtime {{
        entry %entry;
    }}
}}
"#
        );
        let (bytes, _) = compile_switch_with_policy(
            &src,
            SwitchLoweringStrategy::Auto,
            OptLevel::O2,
            max_rt,
            false,
            false,
        );
        assert!(
            !has_any_jump_table(&bytes),
            "{name}: negative case must NOT emit a 4-target jump table"
        );
        let mut harness = EvmHarness::from_runtime(&bytes);
        for input in [0u64, 1, 2, 3, 4, 5] {
            let expected = match name {
                "ub4" => match input % 5 {
                    0 => 11,
                    1 => 22,
                    2 => 33,
                    _ => 44,
                },
                "unbounded" => match input {
                    0 => 11,
                    1 => 22,
                    2 => 33,
                    _ => 44,
                },
                "dup_target" => match input & 3 {
                    0 | 3 => 11,
                    1 => 22,
                    _ => 33,
                },
                _ => unreachable!(),
            };
            check_call(
                &mut harness,
                &U256::from(input).to_big_endian(),
                U256::from(expected),
            );
        }
    }
}

#[test]
fn switch_lowering_four_target_abs16_fallback_and_pressure_revm() {
    let max_rt = Some(EvmCostPolicy::max_runtime());

    // 1) Far targets (> 255 bytes apart) fall back to Abs16 and execute correctly in REVM.
    let mut far = String::from(
        r#"
target = "evm-ethereum-osaka"

func public %entry() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = and v0 3.i256;
    br_table v1 block4 (0.i256 block1) (1.i256 block2) (2.i256 block3);
"#,
    );
    let mut next_v = 10usize;
    for arm in 0..4usize {
        writeln!(far, "block{}:", arm + 1).unwrap();
        let mut acc = "v0".to_string();
        // Alternate non-reassociable ops (xor + add) with distinct 32-byte constants
        // on runtime input `v0` so arms stay > 300 bytes and exceed the 255-byte Rel8 window.
        for step in 0..10usize {
            let k_hi = ((arm as u128 + 1) << 96)
                | ((step as u128 + 1) << 64)
                | (0x1234_5678_9abc_def0u128 ^ ((arm * 31 + step * 7) as u128));
            let op = if step % 2 == 0 { "xor" } else { "add" };
            writeln!(
                far,
                "    v{next_v}.i256 = {op} {acc} 0x{k_hi:032x}00000000000000000000000000000001.i256;"
            )
            .unwrap();
            acc = format!("v{next_v}");
            next_v += 1;
        }
        writeln!(far, "    mstore 0.i256 {acc} i256;").unwrap();
        writeln!(far, "    evm_return 0.i256 32.i256;").unwrap();
    }
    far.push_str("}\nobject @Contract { section runtime { entry %entry; } }\n");

    let (far_bytes, _) = compile_switch_with_policy(
        &far,
        SwitchLoweringStrategy::Auto,
        OptLevel::O2,
        max_rt,
        false,
        false,
    );
    assert!(
        has_abs16_jump_table(&far_bytes) && !has_rel8_jump_table(&far_bytes),
        "far 4-target switch must keep Abs16 encoding"
    );
    let (far_linear, _) = compile_switch_with_policy(
        &far,
        SwitchLoweringStrategy::Linear,
        OptLevel::O2,
        max_rt,
        false,
        false,
    );
    let mut h_jt = EvmHarness::from_runtime(&far_bytes);
    let mut h_lin = EvmHarness::from_runtime(&far_linear);
    for input in [
        U256::from(0),
        U256::from(1),
        U256::from(2),
        U256::from(3),
        U256::MAX,
    ] {
        let data = input.to_big_endian();
        let r_jt = h_jt.call(&data);
        let r_lin = h_lin.call(&data);
        let (
            ExecutionResult::Success {
                output: Output::Call(out_jt),
                ..
            },
            ExecutionResult::Success {
                output: Output::Call(out_lin),
                ..
            },
        ) = (r_jt, r_lin)
        else {
            panic!("far 4-target switch execution failed for {input}");
        };
        assert_eq!(out_jt, out_lin);
    }

    // Geas & record-on/off check on Abs16 fallback.
    let (far_rec, _) = compile_switch_with_policy(
        &far,
        SwitchLoweringStrategy::Auto,
        OptLevel::O2,
        max_rt,
        true,
        false,
    );
    assert_eq!(far_bytes, far_rec, "Abs16 record-on/off determinism");
    let (far_geas_bytes, far_geas_arts) = compile_switch_with_policy(
        &far,
        SwitchLoweringStrategy::Auto,
        OptLevel::O2,
        max_rt,
        false,
        true,
    );
    assert_eq!(far_bytes, far_geas_bytes);
    super::evm_geas::check_artifacts("four_target_abs16", &far_geas_arts);

    // 2) Backward target inside a loop with a 4-target bounded switch.
    let loop_src = r#"
target = "evm-ethereum-osaka"

func public %entry() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    jump block1;

block1:
    v1.i256 = phi (v0 block0) (v5 block2) (v6 block3) (v7 block4);
    v2.i256 = phi (0.i256 block0) (v8 block2) (v9 block3) (v10 block4);
    v3.i256 = and v1 3.i256;
    br_table v3 block5 (0.i256 block2) (1.i256 block3) (2.i256 block4);

block2:
    v5.i256 = add v1 1.i256;
    v8.i256 = add v2 10.i256;
    jump block1;

block3:
    v6.i256 = add v1 1.i256;
    v9.i256 = add v2 20.i256;
    jump block1;

block4:
    v7.i256 = add v1 1.i256;
    v10.i256 = add v2 30.i256;
    jump block1;

block5:
    mstore 0.i256 v2 i256;
    evm_return 0.i256 32.i256;
}

object @Contract {
    section runtime {
        entry %entry;
    }
}
"#;
    let (loop_bytes, _) = compile_switch_with_policy(
        loop_src,
        SwitchLoweringStrategy::Auto,
        OptLevel::O2,
        max_rt,
        false,
        false,
    );
    assert!(
        has_any_jump_table(&loop_bytes),
        "loop 4-target switch should lower to a valid jump table"
    );
    let mut loop_harness = EvmHarness::from_runtime(&loop_bytes);
    check_call(
        &mut loop_harness,
        &U256::from(0).to_big_endian(),
        U256::from(60),
    );
    check_call(
        &mut loop_harness,
        &U256::from(1).to_big_endian(),
        U256::from(50),
    );
    check_call(
        &mut loop_harness,
        &U256::from(2).to_big_endian(),
        U256::from(30),
    );
    check_call(
        &mut loop_harness,
        &U256::from(3).to_big_endian(),
        U256::from(0),
    );

    // 3) Stack-pressured 4-target tree (18 live calldata words): tree stays non-table
    //    under pressure, while direct IR 4-target br_table spills cleanly and matches REVM.
    let build_pressured = |use_br_table: bool| {
        let mut s = String::from(
            "target = \"evm-ethereum-osaka\"\nfunc public %entry() {\nblock0:\n\
             v0.i256 = evm_calldata_load 0.i256;\n\
             v100.i256 = and v0 3.i256;\n",
        );
        for i in 1..=18 {
            writeln!(s, "v{i}.i256 = evm_calldata_load {}.i256;", i * 32).unwrap();
        }
        if use_br_table {
            s.push_str("br_table v100 block6 (0.i256 block3) (1.i256 block4) (2.i256 block5);\n");
        } else {
            s.push_str(
                "v101.i1 = lt v100 3.i256;\nbr v101 block1 block6;\n\
                 block1:\nv102.i1 = lt v100 2.i256;\nbr v102 block2 block5;\n\
                 block2:\nv103.i1 = is_zero v100;\nbr v103 block3 block4;\n",
            );
        }
        let masks = [0x3b7cf_u32, 0x2f68c, 0x22625, 0x349f2];
        let mut next = 200usize;
        for (idx, mask) in masks.iter().enumerate() {
            writeln!(s, "block{}:", idx + 3).unwrap();
            let mut sum = format!("{}.i256", idx + 1);
            for w in 0..18 {
                if mask & (1 << w) != 0 {
                    writeln!(s, "v{next}.i256 = add {sum} v{};", w + 1).unwrap();
                    sum = format!("v{next}");
                    next += 1;
                }
            }
            writeln!(s, "mstore 0.i256 {sum} i256;\nevm_return 0.i256 32.i256;").unwrap();
        }
        s.push_str("}\nobject @Contract { section runtime { entry %entry; } }\n");
        (s, masks)
    };

    let payload: Vec<_> = (1..=18).map(|i| U256::from(i * 13)).collect();
    let (tree_src, masks) = build_pressured(false);
    let (tree_bytes, _) = compile_switch_with_policy(
        &tree_src,
        SwitchLoweringStrategy::Auto,
        OptLevel::O2,
        max_rt,
        false,
        false,
    );
    assert!(
        !has_any_jump_table(&tree_bytes),
        "stack-pressured 4-target tree must skip jump-table formation"
    );
    let (direct_src, _) = build_pressured(true);
    let (direct_bytes, _) = compile_switch_with_policy(
        &direct_src,
        SwitchLoweringStrategy::Auto,
        OptLevel::O2,
        max_rt,
        false,
        false,
    );
    for bytes in [&tree_bytes, &direct_bytes] {
        let mut h = EvmHarness::from_runtime(bytes);
        for (lane, &mask) in masks.iter().enumerate() {
            let calldata: Vec<_> = [U256::from(lane)]
                .iter()
                .chain(&payload)
                .flat_map(|w| w.to_big_endian())
                .collect();
            let expected = payload
                .iter()
                .enumerate()
                .filter(|(w, _)| mask & (1 << w) != 0)
                .fold(U256::from(lane + 1), |acc, (_, v)| acc + *v);
            check_call(&mut h, &calldata, expected);
        }
    }
}

#[test]
fn dense_jump_tables_above_64k_fallback_and_execute() {
    let build_source = |case_count: usize, pad_blocks: bool| {
        let mut s = String::from("target = \"evm-ethereum-osaka\"\n");

        if pad_blocks {
            // Emit ~75 KiB of distinct non-deduplicable SSTORE instructions so
            // `%switch_fn` (visited after `%pad` in call-graph order) lands past PC 0x10000.
            s.push_str("func private %pad() {\nblock0:\n");
            for i in 0..2_000u32 {
                let key = 0x10_0000u32 + i;
                let hi = 0x1122_3344_5566_7788u64 + u64::from(i);
                writeln!(
                    s,
                    "evm_sstore 0x{key:x}.i256 0x{hi:016x}0123456789abcdef0123456789abcdef0123456789abcdef.i256;"
                )
                .unwrap();
            }
            s.push_str("return;\n}\n");
        }

        s.push_str("func private %switch_fn(v0.i256) -> i256 {\nblock0:\n");
        write!(s, "br_table v0 block{}", case_count + 1).unwrap();
        for k in 0..case_count {
            write!(s, " ({k}.i256 block{})", k + 1).unwrap();
        }
        s.push_str(";\n");
        // Make block1 exceed 255 bytes with distinct SSTOREs so Rel8 compression
        // cannot apply and Abs16 is required whenever dense jump tables are enabled.
        s.push_str("block1:\n");
        for j in 0..40u32 {
            let slot = 0x5000u32 + j;
            let val = 0x9988_7766_5544_3322u64 + u64::from(j);
            writeln!(s, "evm_sstore 0x{slot:x}.i256 0x{val:x}.i256;").unwrap();
        }
        s.push_str("return 100.i256;\n");
        for k in 1..case_count {
            writeln!(s, "block{}:\nreturn {}.i256;", k + 1, (k + 1) * 100).unwrap();
        }
        writeln!(s, "block{}:\nreturn 9999.i256;\n}}", case_count + 1).unwrap();

        if pad_blocks {
            s.push_str(
                "func public %entry() {\nblock0:\n\
                 v0.i256 = evm_calldata_load 0.i256;\n\
                 v1.i1 = eq v0 0xffff.i256;\n\
                 br v1 block1 block2;\n\
                 block1:\ncall %pad;\nmstore 0.i256 1.i256 i256;\nevm_return 0.i256 32.i256;\n\
                 block2:\nv2.i256 = call %switch_fn v0;\nmstore 0.i256 v2 i256;\nevm_return 0.i256 32.i256;\n}\n\
                 object @Contract { section runtime { entry %entry; } }\n",
            );
        } else {
            s.push_str(
                "func public %entry() {\nblock0:\n\
                 v0.i256 = evm_calldata_load 0.i256;\n\
                 v2.i256 = call %switch_fn v0;\n\
                 mstore 0.i256 v2 i256;\n\
                 evm_return 0.i256 32.i256;\n}\n\
                 object @Contract { section runtime { entry %entry; } }\n",
            );
        }
        s
    };

    let make_backend = |four_target: bool| {
        let mut backend = EvmBackend::new(Evm::new(
            parse_sona("target = \"evm-ethereum-osaka\"")
                .module
                .ctx
                .triple,
        ))
        .with_late_cleanup_profile(LateCleanupProfile::Speed)
        .with_switch_lowering_strategy(SwitchLoweringStrategy::Auto);
        if four_target {
            backend = backend.with_cost_policy(EvmCostPolicy::for_target(RunsTarget::MaxRuntime));
        }
        backend
    };

    for (case_count, four_target) in [(5, false), (4, true)] {
        let backend = make_backend(four_target);
        let opts = CompileOptions {
            emit_symtab: true,
            ..CompileOptions::default()
        };

        // Bound the scrutinee so Standard (5 cases, mask 7 -> ub 7 < 16) and
        // StandardWithFourTarget (4 cases, mask 3 -> ub 3) qualify for dense jump tables.
        let src_unpadded = build_source(case_count, false).replace(
            "br_table v0",
            if four_target {
                "v99.i256 = and v0 3.i256;\nbr_table v99"
            } else {
                "v99.i256 = and v0 7.i256;\nbr_table v99"
            },
        );
        let src_padded = build_source(case_count, true).replace(
            "br_table v0",
            if four_target {
                "v99.i256 = and v0 3.i256;\nbr_table v99"
            } else {
                "v99.i256 = and v0 7.i256;\nbr_table v99"
            },
        );

        let verify_cases = |bytes: &[u8]| {
            let mut harness = EvmHarness::from_runtime(bytes);
            for k in 0..case_count {
                check_call(
                    &mut harness,
                    &U256::from(k as u64).to_big_endian(),
                    U256::from(((k + 1) * 100) as u64),
                );
            }
            if !four_target {
                for oob in [5u64, 7] {
                    check_call(
                        &mut harness,
                        &U256::from(oob).to_big_endian(),
                        U256::from(9999u64),
                    );
                }
            }
        };

        // 1. Unpadded (<= 64 KiB): emits Abs16 dense jump table directly and executes.
        let mut unpadded_compiler = EvmCompile::new(parse_sona(&src_unpadded).module)
            .with_opt_level(OptLevel::O2)
            .with_cost_policy(backend.cost_policy());
        let unpadded_mod = unpadded_compiler.optimize();
        let unpadded_art = compile_all_objects(unpadded_mod, &backend, &opts)
            .expect("unpadded switch should compile");
        let unpadded_rt = &unpadded_art[0]
            .sections
            .iter()
            .find(|(n, _)| n.0 == "runtime")
            .unwrap()
            .1;
        assert!(
            unpadded_rt.bytes.len() <= 0x1_0000,
            "unpadded runtime unexpectedly > 64 KiB ({})",
            unpadded_rt.bytes.len()
        );
        assert!(
            has_abs16_jump_table(&unpadded_rt.bytes),
            "expected Abs16 jump table for case_count={case_count} when <= 64 KiB"
        );
        verify_cases(&unpadded_rt.bytes);

        // 2. Padded (> 64 KiB): Abs16 overflows, retries without dense jump tables, and executes.
        let mut padded_compiler = EvmCompile::new(parse_sona(&src_padded).module)
            .with_opt_level(OptLevel::O2)
            .with_cost_policy(backend.cost_policy());
        let padded_mod = padded_compiler.optimize();
        let switch_fn = padded_mod
            .funcs()
            .into_iter()
            .find(|&f| padded_mod.ctx.func_sig(f, |s| s.name() == "switch_fn"))
            .unwrap();
        let padded_art = compile_all_objects(padded_mod, &backend, &opts)
            .expect("padded >64KiB section with dense jump table must fall back and link cleanly");
        let padded_rt = &padded_art[0]
            .sections
            .iter()
            .find(|(n, _)| n.0 == "runtime")
            .unwrap()
            .1;
        assert!(
            padded_rt.bytes.len() > 0x1_0000,
            "expected > 64 KiB padded runtime, got {} bytes",
            padded_rt.bytes.len()
        );
        let has_func_past_64k = padded_rt.symtab.iter().any(|(id, def)| {
            matches!(id, sonatina_codegen::object::SymbolId::Func(_)) && def.offset > 0xFFFF
        });
        assert!(
            has_func_past_64k,
            "expected a function symbol placed past 0xFFFF in symtab: {:?}",
            padded_rt.symtab
        );
        assert!(
            !has_any_jump_table(&padded_rt.bytes),
            "fallback section must not contain dense jump tables"
        );
        if !four_target {
            let def = &padded_rt.symtab[&sonatina_codegen::object::SymbolId::Func(switch_fn)];
            let fn_bytes = &padded_rt.bytes[def.offset as usize..(def.offset + def.size) as usize];
            let mut has_comparison_tree_op = false;
            let mut pc = 0usize;
            while pc < fn_bytes.len() {
                let op = fn_bytes[pc];
                if (0x10..=0x13).contains(&op) {
                    has_comparison_tree_op = true;
                    break;
                }
                pc += 1 + match op {
                    0x60..=0x7f => usize::from(op - 0x5f),
                    _ => 0,
                };
            }
            assert!(
                has_comparison_tree_op,
                "expected 5-case Speed fallback to emit comparison-tree dispatch (LT/GT/SLT/SGT) in %switch_fn"
            );
        }
        verify_cases(&padded_rt.bytes);
    }
}
