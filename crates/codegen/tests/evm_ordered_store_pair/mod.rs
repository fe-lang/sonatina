use revm::primitives::{ExecutionResult, Output, keccak256};
use sonatina_codegen::{EvmCompile, OptLevel, isa::evm::opcode::OpCode};

use super::{EvmHarness, parse_sona};

fn compile_runtime_with_record(
    source: &str,
    opt: OptLevel,
    record: bool,
) -> (Vec<u8>, Option<String>) {
    let artifacts = EvmCompile::new(parse_sona(source).module)
        .with_opt_level(opt)
        .with_lowering_record(record)
        .compile()
        .expect("contract should compile");
    assert_eq!(artifacts.len(), 1);
    let (_, runtime) = artifacts[0]
        .sections
        .iter()
        .find(|(name, _)| name.0 == "runtime")
        .expect("missing runtime section");
    let source_ir = runtime.lowering.as_ref().map(|l| l.source_ir.clone());
    (runtime.bytes.clone(), source_ir)
}

fn compile_checked(source: &str, opt: OptLevel) -> (Vec<u8>, String) {
    let (without_record, _) = compile_runtime_with_record(source, opt, false);
    let (with_record, source_ir) = compile_runtime_with_record(source, opt, true);
    assert_eq!(
        without_record, with_record,
        "lowering record must not change emitted bytes"
    );
    (with_record, source_ir.expect("lowering record present"))
}

fn opcodes(bytes: &[u8]) -> impl Iterator<Item = u8> + '_ {
    let mut pc = 0;
    let push1 = OpCode::PUSH1 as u8;
    let push32 = OpCode::PUSH32 as u8;
    std::iter::from_fn(move || {
        let op = *bytes.get(pc)?;
        pc += 1 + if (push1..=push32).contains(&op) {
            usize::from(op - push1 + 1)
        } else {
            0
        };
        Some(op)
    })
}

fn count_opcode(bytes: &[u8], target: OpCode) -> usize {
    opcodes(bytes).filter(|&op| op == target as u8).count()
}

fn call_return_bytes(harness: &mut EvmHarness, calldata: &[u8]) -> Vec<u8> {
    match harness.call(calldata) {
        ExecutionResult::Success {
            output: Output::Call(bytes),
            ..
        } => bytes.to_vec(),
        other => panic!("expected successful call, got {other:?}"),
    }
}

fn word_bytes(seed: u8) -> [u8; 32] {
    let mut out = [0u8; 32];
    for (idx, byte) in out.iter_mut().enumerate() {
        *byte = seed.wrapping_add((idx as u8).wrapping_mul(7));
    }
    out
}

fn u64_word(value: u64) -> [u8; 32] {
    let mut out = [0u8; 32];
    out[24..].copy_from_slice(&value.to_be_bytes());
    out
}

/// Computes the exact 96-byte buffer (prefix + overlapping 32-byte writes at
/// offsets 40 and 58) and 76-byte keccak256 hash.
fn expected_overlapping_region_and_hash(
    prefix: [u8; 32],
    first: [u8; 32],
    second: [u8; 32],
) -> ([u8; 96], [u8; 32]) {
    let mut buf = [0u8; 96];
    buf[0..32].copy_from_slice(&prefix);
    // Offset 40..72 written first, then offset 58..90 overwrites bytes 58..72.
    buf[40..72].copy_from_slice(&first);
    buf[58..90].copy_from_slice(&second);
    let hash: [u8; 32] = keccak256(&buf[0..76]).into();
    (buf, hash)
}

#[test]
fn overlapping_swapped_store_pair_executes_identically_for_both_parities() {
    let source = r#"
target = "evm-ethereum-osaka"

func public %entry() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = evm_calldata_load 32.i256;
    v2.i256 = evm_calldata_load 64.i256;
    v3.i256 = evm_calldata_load 96.i256;
    v4.*[i256; 4] = alloca [i256; 4];
    v5.i256 = ptr_to_int v4 i256;
    mstore v5 v1 i256;
    v6.i256 = add v5 32.i256;
    mstore v6 0.i256 i256;
    v7.i256 = add v5 64.i256;
    mstore v7 0.i256 i256;
    v8.i256 = add v5 96.i256;
    mstore v8 0.i256 i256;
    v9.i256 = add v5 40.i256;
    v10.i256 = add v5 58.i256;
    v11.i1 = is_zero v0;
    br v11 block1 block2;

block1:
    mstore v9 v2 i256;
    mstore v10 v3 i256;
    jump block3;

block2:
    mstore v9 v3 i256;
    mstore v10 v2 i256;
    jump block3;

block3:
    v12.i256 = evm_keccak256 v5 76.i256;
    mstore v8 v12 i256;
    evm_return v5 128.i256;
}

object @Contract {
    section runtime {
        entry %entry;
    }
}
"#;

    let (o2_bytes, o2_source_ir) = compile_checked(source, OptLevel::O2);
    let (o0_bytes, _) = compile_checked(source, OptLevel::O0);

    // Sinking should reduce the diamond's 4 stores to 2 in pre-machine source IR
    // (leaving the two arms as empty jump blocks and 2 stores in block3 before keccak256).
    let join_section = o2_source_ir.split("block3:").nth(1).expect("block3");
    let hash_pos = join_section.find("evm_keccak256").expect("keccak256");
    assert_eq!(
        join_section[..hash_pos].matches("mstore ").count(),
        2,
        "{o2_source_ir}"
    );
    assert!(
        count_opcode(&o2_bytes, OpCode::MSTORE) < count_opcode(&o0_bytes, OpCode::MSTORE),
        "O2 should emit fewer static MSTORE opcodes than O0"
    );

    let mut o2_evm = EvmHarness::from_runtime(&o2_bytes);
    let mut o0_evm = EvmHarness::from_runtime(&o0_bytes);

    let prefix = word_bytes(0x11);
    let word_a = word_bytes(0x42);
    let word_b = word_bytes(0xA5);

    for bit in [0u64, 1u64] {
        let mut calldata = Vec::with_capacity(128);
        calldata.extend_from_slice(&u64_word(bit));
        calldata.extend_from_slice(&prefix);
        calldata.extend_from_slice(&word_a);
        calldata.extend_from_slice(&word_b);

        let (expected_buf, expected_hash) = if bit == 0 {
            expected_overlapping_region_and_hash(prefix, word_a, word_b)
        } else {
            expected_overlapping_region_and_hash(prefix, word_b, word_a)
        };
        let mut expected = Vec::with_capacity(128);
        expected.extend_from_slice(&expected_buf);
        expected.extend_from_slice(&expected_hash);

        let got_o2 = call_return_bytes(&mut o2_evm, &calldata);
        let got_o0 = call_return_bytes(&mut o0_evm, &calldata);
        assert_eq!(got_o2, expected, "O2 mismatch for bit={bit}");
        assert_eq!(got_o0, expected, "O0 mismatch for bit={bit}");
    }
}

#[test]
fn overlapping_swapped_store_pair_in_merkle_loop_executes_correctly() {
    let source = r#"
target = "evm-ethereum-osaka"

func inline(never) private %merkle_fold(v0.i256, v1.i256, v2.i256) -> i256 {
block0:
    v3.i256 = add v2 40.i256;
    v4.i256 = add v2 58.i256;
    jump block1;

block1:
    v5.i256 = phi (v0 block0) (v13 block4);
    v6.i256 = phi (v1 block0) (v8 block4);
    v7.i256 = phi (0.i256 block0) (v14 block4);
    v8.i256 = shr 1.i256 v6;
    v9.i256 = and v6 1.i256;
    v10.i1 = is_zero v9;
    v11.i256 = mul v7 32.i256;
    v12.i256 = add v11 96.i256;
    v16.i256 = evm_calldata_load v12;
    br v10 block2 block3;

block2:
    mstore v3 v5 i256;
    mstore v4 v16 i256;
    jump block4;

block3:
    mstore v3 v16 i256;
    mstore v4 v5 i256;
    jump block4;

block4:
    v13.i256 = evm_keccak256 v2 76.i256;
    v14.i256 = add v7 1.i256;
    v15.i1 = lt v14 4.i256;
    br v15 block1 block5;

block5:
    return v13;
}

func public %entry() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = evm_calldata_load 32.i256;
    v2.i256 = evm_calldata_load 64.i256;
    v3.*[i256; 3] = alloca [i256; 3];
    v4.i256 = ptr_to_int v3 i256;
    mstore v4 v2 i256;
    v5.i256 = add v4 32.i256;
    mstore v5 0.i256 i256;
    v6.i256 = add v4 64.i256;
    mstore v6 0.i256 i256;
    v7.i256 = call %merkle_fold v0 v1 v4;
    mstore 0.i256 v7 i256;
    evm_return 0.i256 32.i256;
}

object @Contract {
    section runtime {
        entry %entry;
    }
}
"#;

    let (o2_bytes, o2_source_ir) = compile_checked(source, OptLevel::O2);
    let (o0_bytes, _) = compile_checked(source, OptLevel::O0);

    // Inside %merkle_fold only 2 mstores should remain (sunk into the join).
    let helper_ir = o2_source_ir
        .split("%merkle_fold")
        .nth(1)
        .unwrap_or_else(|| panic!("helper in source_ir:\n{o2_source_ir}"))
        .split("\n}\n")
        .next()
        .expect("helper body");
    assert_eq!(helper_ir.matches("mstore ").count(), 2, "{helper_ir}");

    let mut o2_evm = EvmHarness::from_runtime(&o2_bytes);
    let mut o0_evm = EvmHarness::from_runtime(&o0_bytes);

    let leaf = word_bytes(0x33);
    let prefix = word_bytes(0x77);
    let siblings = [
        word_bytes(0x10),
        word_bytes(0x21),
        word_bytes(0x55),
        word_bytes(0x99),
    ];

    for mask in [0b0000u64, 0b0101u64, 0b1010u64, 0b1111u64] {
        let mut calldata = Vec::new();
        calldata.extend_from_slice(&leaf);
        calldata.extend_from_slice(&u64_word(mask));
        calldata.extend_from_slice(&prefix);
        for sib in &siblings {
            calldata.extend_from_slice(sib);
        }

        let mut acc = leaf;
        let mut bits = mask;
        for sib in &siblings {
            let (_, hash) = if bits & 1 == 0 {
                expected_overlapping_region_and_hash(prefix, acc, *sib)
            } else {
                expected_overlapping_region_and_hash(prefix, *sib, acc)
            };
            acc = hash;
            bits >>= 1;
        }

        let got_o2 = call_return_bytes(&mut o2_evm, &calldata);
        let got_o0 = call_return_bytes(&mut o0_evm, &calldata);
        assert_eq!(got_o2, acc.to_vec(), "O2 mismatch for mask={mask:#b}");
        assert_eq!(got_o0, acc.to_vec(), "O0 mismatch for mask={mask:#b}");
    }
}

#[test]
fn straight_line_repeated_diamonds_and_existing_join_phi_execute_correctly() {
    let source = r#"
target = "evm-ethereum-osaka"

func public %entry() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = evm_calldata_load 32.i256;
    v2.i256 = evm_calldata_load 64.i256;
    v3.i256 = evm_calldata_load 96.i256;
    v4.i256 = evm_calldata_load 128.i256;
    v5.*[i256; 3] = alloca [i256; 3];
    v6.i256 = ptr_to_int v5 i256;
    mstore v6 v4 i256;
    v7.i256 = add v6 32.i256;
    mstore v7 0.i256 i256;
    v8.i256 = add v6 64.i256;
    mstore v8 0.i256 i256;
    v9.i256 = add v6 40.i256;
    v10.i256 = add v6 58.i256;
    v11.i1 = is_zero v0;
    br v11 block1 block2;

block1:
    mstore v9 v2 i256;
    mstore v10 v3 i256;
    jump block3;

block2:
    mstore v9 v3 i256;
    mstore v10 v2 i256;
    jump block3;

block3:
    v12.i256 = phi (100.i256 block1) (200.i256 block2);
    v13.i256 = evm_keccak256 v6 76.i256;
    v14.i1 = is_zero v1;
    br v14 block4 block5;

block4:
    mstore v9 v13 i256;
    mstore v10 v12 i256;
    jump block6;

block5:
    mstore v9 v12 i256;
    mstore v10 v13 i256;
    jump block6;

block6:
    v15.i256 = evm_keccak256 v6 76.i256;
    mstore 0.i256 v15 i256;
    evm_return 0.i256 32.i256;
}

object @Contract {
    section runtime {
        entry %entry;
    }
}
"#;

    let (o2_bytes, o2_source_ir) = compile_checked(source, OptLevel::O2);
    let (o0_bytes, _) = compile_checked(source, OptLevel::O0);

    // Both diamonds should sink to 2 mstores each before their respective keccak256s.
    let join1 = o2_source_ir
        .split("block3:")
        .nth(1)
        .expect("block3")
        .split("evm_keccak256")
        .next()
        .expect("first keccak256");
    assert_eq!(join1.matches("mstore ").count(), 2, "{o2_source_ir}");
    let join2 = o2_source_ir
        .split("block6:")
        .nth(1)
        .expect("block6")
        .split("evm_keccak256")
        .next()
        .expect("second keccak256");
    assert_eq!(join2.matches("mstore ").count(), 2, "{o2_source_ir}");

    let mut o2_evm = EvmHarness::from_runtime(&o2_bytes);
    let mut o0_evm = EvmHarness::from_runtime(&o0_bytes);

    let word_a = word_bytes(0x24);
    let word_b = word_bytes(0xC9);
    let prefix = word_bytes(0x5A);

    for (b0, b1) in [(0u64, 0u64), (0, 1), (1, 0), (1, 1)] {
        let mut calldata = Vec::new();
        calldata.extend_from_slice(&u64_word(b0));
        calldata.extend_from_slice(&u64_word(b1));
        calldata.extend_from_slice(&word_a);
        calldata.extend_from_slice(&word_b);
        calldata.extend_from_slice(&prefix);

        let (_, h1) = if b0 == 0 {
            expected_overlapping_region_and_hash(prefix, word_a, word_b)
        } else {
            expected_overlapping_region_and_hash(prefix, word_b, word_a)
        };
        let tag = u64_word(if b0 == 0 { 100 } else { 200 });
        let (_, h2) = if b1 == 0 {
            expected_overlapping_region_and_hash(prefix, h1, tag)
        } else {
            expected_overlapping_region_and_hash(prefix, tag, h1)
        };

        let got_o2 = call_return_bytes(&mut o2_evm, &calldata);
        let got_o0 = call_return_bytes(&mut o0_evm, &calldata);
        assert_eq!(got_o2, h2.to_vec(), "O2 mismatch for ({b0}, {b1})");
        assert_eq!(got_o0, h2.to_vec(), "O0 mismatch for ({b0}, {b1})");
    }
}

#[test]
fn swapped_store_pair_preserves_live_copies_and_high_pressure_across_join() {
    let source = r#"
target = "evm-ethereum-osaka"

func public %entry() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = evm_calldata_load 32.i256;
    v2.i256 = evm_calldata_load 64.i256;
    v3.i256 = evm_calldata_load 96.i256;
    v20.i256 = evm_calldata_load 128.i256;
    v21.i256 = evm_calldata_load 160.i256;
    v22.i256 = evm_calldata_load 192.i256;
    v23.i256 = evm_calldata_load 224.i256;
    v24.i256 = evm_calldata_load 256.i256;
    v25.i256 = evm_calldata_load 288.i256;
    v26.i256 = evm_calldata_load 320.i256;
    v27.i256 = evm_calldata_load 352.i256;
    v4.*[i256; 3] = alloca [i256; 3];
    v5.i256 = ptr_to_int v4 i256;
    mstore v5 v1 i256;
    v6.i256 = add v5 32.i256;
    mstore v6 0.i256 i256;
    v7.i256 = add v5 64.i256;
    mstore v7 0.i256 i256;
    v9.i256 = add v5 40.i256;
    v10.i256 = add v5 58.i256;
    v11.i1 = is_zero v0;
    br v11 block1 block2;

block1:
    mstore v9 v2 i256;
    mstore v10 v3 i256;
    jump block3;

block2:
    mstore v9 v3 i256;
    mstore v10 v2 i256;
    jump block3;

block3:
    v12.i256 = evm_keccak256 v5 76.i256;
    v30.i256 = xor v12 v2;
    v31.i256 = xor v30 v3;
    v32.i256 = xor v31 v20;
    v33.i256 = xor v32 v21;
    v34.i256 = xor v33 v22;
    v35.i256 = xor v34 v23;
    v36.i256 = xor v35 v24;
    v37.i256 = xor v36 v25;
    v38.i256 = xor v37 v26;
    v39.i256 = xor v38 v27;
    mstore 0.i256 v39 i256;
    evm_return 0.i256 32.i256;
}

object @Contract {
    section runtime {
        entry %entry;
    }
}
"#;

    for opt in [OptLevel::O2, OptLevel::Os] {
        let (bytes, source_ir) = compile_checked(source, opt);
        let join_section = source_ir.split("block3:").nth(1).expect("block3");
        let hash_pos = join_section.find("evm_keccak256").expect("keccak256");
        let expected_join_stores = if matches!(opt, OptLevel::Os) { 2 } else { 0 };
        assert_eq!(
            join_section[..hash_pos].matches("mstore ").count(),
            expected_join_stores,
            "{opt:?}: {source_ir}"
        );

        let (o0_bytes, _) = compile_checked(source, OptLevel::O0);
        let mut opt_evm = EvmHarness::from_runtime(&bytes);
        let mut o0_evm = EvmHarness::from_runtime(&o0_bytes);

        let prefix = word_bytes(0x13);
        let word_a = word_bytes(0x61);
        let word_b = word_bytes(0xB4);
        let extras: Vec<[u8; 32]> = (0..8u8).map(|i| word_bytes(0x80 + i * 11)).collect();

        for bit in [0u64, 1u64] {
            let mut calldata = Vec::new();
            calldata.extend_from_slice(&u64_word(bit));
            calldata.extend_from_slice(&prefix);
            calldata.extend_from_slice(&word_a);
            calldata.extend_from_slice(&word_b);
            for w in &extras {
                calldata.extend_from_slice(w);
            }

            let (_, hash) = if bit == 0 {
                expected_overlapping_region_and_hash(prefix, word_a, word_b)
            } else {
                expected_overlapping_region_and_hash(prefix, word_b, word_a)
            };
            let mut expected = hash;
            for w in std::iter::once(&word_a)
                .chain(std::iter::once(&word_b))
                .chain(extras.iter())
            {
                for (dst, src) in expected.iter_mut().zip(w.iter()) {
                    *dst ^= *src;
                }
            }

            let got_opt = call_return_bytes(&mut opt_evm, &calldata);
            let got_o0 = call_return_bytes(&mut o0_evm, &calldata);
            assert_eq!(got_opt, expected.to_vec(), "{opt:?} mismatch for bit={bit}");
            assert_eq!(got_o0, expected.to_vec(), "O0 mismatch for bit={bit}");
        }
    }
}

// Without branch lookahead, preparing v3 with SWAP3 buries v0 below the
// carried v1. Both arms then need fixups and neither can alias the join.
#[test]
fn swapped_phi_diamond_preserves_carried_value_with_one_conditional_swap() {
    let source = r#"
target = "evm-ethereum-osaka"

func inline(never) private %pair(v0.i256, v1.i256, v2.i256, v3.i1) -> i256 {
block0:
    br v3 block1 block2;
block1:
    jump block3;
block2:
    jump block3;
block3:
    v4.i256 = phi (v0 block1) (v2 block2);
    v5.i256 = phi (v2 block1) (v0 block2);
    v6.i256 = sub v4 v5;
    v7.i256 = add v6 v1;
    return v7;
}

func public %entry() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = evm_calldata_load 32.i256;
    v2.i256 = evm_calldata_load 64.i256;
    v3.i256 = evm_calldata_load 96.i256;
    v4.i1 = is_zero v3;
    v5.i256 = call %pair v0 v1 v2 v4;
    mstore 0.i256 v5 i256;
    evm_return 0.i256 32.i256;
}

object @Contract {
    section runtime {
        entry %entry;
    }
}
"#;
    let (bytes, _) = compile_checked(source, OptLevel::O2);
    let mut evm = EvmHarness::from_runtime(&bytes);
    for (bit, result) in [(0, 25), (1, 15)] {
        let calldata = [9, 20, 4, bit].map(u64_word).concat();
        assert_eq!(call_return_bytes(&mut evm, &calldata), u64_word(result));
    }
    assert!(opcodes(&bytes).collect::<Vec<_>>().windows(3).any(|ops| ops
        == [
            OpCode::JUMPI as u8,
            OpCode::SWAP1 as u8,
            OpCode::JUMPDEST as u8
        ]));
}
