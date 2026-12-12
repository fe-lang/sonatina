use rustc_hash::FxHashMap;
use smallvec::SmallVec;
use sonatina_ir::{
    BlockId, Function, InstId, InstSetExt, U256, ValueId,
    inst::{control_flow::BranchKind, evm::machine_inst_set::EvmMachineInstKind},
    isa::{Isa, evm::EvmMachine},
};

use crate::machinst::vcode::{JumpTableFixup, Label, VCode, VCodeFixup, VCodeInst};

use super::{
    is_plain_inst,
    late_block_merge::{block_insts, inst_estimated_size, replace_block_insts},
    opcode::OpCode,
    referenced_insn_label_targets,
};

/// Minimum number of explicit cases before lowering a bounded `BrTable`
/// (no runtime bounds check) through a packed `PUSH32` jump table.
const MIN_BOUNDED_DENSE_CASES: usize = 5;
/// Minimum number of explicit cases before lowering an unbounded `BrTable`
/// (requires one `LT + JUMPI` guard) through a packed `PUSH32` jump table.
const MIN_UNBOUNDED_DENSE_CASES: usize = 9;
/// Maximum number of 2-byte target offsets packed into a single `PUSH32` word.
pub(crate) const MAX_DENSE_ENTRIES: usize = 16;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct DenseJumpTable {
    pub(crate) targets: SmallVec<[BlockId; MAX_DENSE_ENTRIES]>,
    pub(crate) needs_bounds_check: bool,
}

/// Returns `true` when `scrutinee` with `case_count` distinct keys in `0..16`
/// and `replaced_tests` comparisons meets the profitability threshold for a
/// packed `PUSH32` jump table.
pub(crate) fn qualifies_for_dense_jump_table(
    func: &Function,
    scrutinee: ValueId,
    case_count: usize,
    replaced_tests: usize,
    distinct_targets: usize,
) -> bool {
    if func.dfg.value_is_imm(scrutinee)
        || case_count > MAX_DENSE_ENTRIES
        || distinct_targets < MIN_BOUNDED_DENSE_CASES
    {
        return false;
    }
    match known_u64_upper_bound(func, scrutinee, 4) {
        Some(ub) if ub < MAX_DENSE_ENTRIES as u64 => {
            case_count >= MIN_BOUNDED_DENSE_CASES && replaced_tests >= MIN_BOUNDED_DENSE_CASES - 1
        }
        _ => {
            case_count >= MIN_UNBOUNDED_DENSE_CASES
                && replaced_tests >= MIN_UNBOUNDED_DENSE_CASES - 1
        }
    }
}

/// Returns a packed 2-byte jump-table plan when `inst` is a dense `BrTable`
/// over `0..N` (`N <= 16`).
pub(crate) fn dense_jump_table(func: &Function, inst: InstId) -> Option<DenseJumpTable> {
    let BranchKind::BrTable(table) = func.dfg.branch_info(inst)?.branch_kind() else {
        return None;
    };
    let default = (*table.default())?;
    let scrutinee = *table.scrutinee();
    if func.dfg.value_is_imm(scrutinee) {
        return None;
    }
    let cases = table.table();
    if cases.len() < MIN_BOUNDED_DENSE_CASES || cases.len() > MAX_DENSE_ENTRIES {
        return None;
    }

    let mut max_key: usize = 0;
    let mut seen_mask: u16 = 0;
    let mut entries: SmallVec<[(usize, BlockId); MAX_DENSE_ENTRIES]> =
        SmallVec::with_capacity(cases.len());
    for &(val, dest) in cases {
        let key_u256 = func.dfg.value_imm(val)?.as_i256().to_u256();
        if key_u256 >= U256::from(MAX_DENSE_ENTRIES) {
            return None;
        }
        let key = key_u256.as_usize();
        if (seen_mask & (1u16 << key)) != 0 {
            return None;
        }
        seen_mask |= 1u16 << key;
        max_key = max_key.max(key);
        entries.push((key, dest));
    }

    let ub = known_u64_upper_bound(func, scrutinee, 4);
    let (table_len, needs_bounds_check) = match ub {
        Some(ub) if ub < MAX_DENSE_ENTRIES as u64 => {
            let len = (ub as usize + 1).max(max_key + 1);
            (len, false)
        }
        _ => {
            if cases.len() < MIN_UNBOUNDED_DENSE_CASES {
                return None;
            }
            (max_key + 1, true)
        }
    };

    let mut targets: SmallVec<[BlockId; MAX_DENSE_ENTRIES]> = SmallVec::with_capacity(table_len);
    targets.resize(table_len, default);
    for (key, dest) in entries {
        targets[key] = dest;
    }

    Some(DenseJumpTable {
        targets,
        needs_bounds_check,
    })
}

/// Sound upper bound on the unsigned value of `value` in normalized 256-bit
/// EVM machine IR, when provably `<= u64::MAX`.
pub(crate) fn known_u64_upper_bound(func: &Function, value: ValueId, depth: u8) -> Option<u64> {
    if let Some(imm) = func.dfg.value_imm(value) {
        let u = imm.as_i256().to_u256();
        return (u <= U256::from(u64::MAX)).then(|| u.as_u64());
    }
    if depth == 0 {
        return None;
    }
    let inst = func.dfg.value_inst(value)?;
    let is = EvmMachine::new(func.ctx().triple).inst_set();
    match is.resolve_inst(func.dfg.inst(inst)) {
        EvmMachineInstKind::Shr(shr) => {
            let bits = func.dfg.value_imm(*shr.bits())?.as_i256().to_u256();
            if bits >= U256::from(256u16) {
                return Some(0);
            }
            let shift = bits.as_u32();
            if shift >= 192 {
                let rem = 256 - shift;
                let max = if rem == 64 {
                    u64::MAX
                } else {
                    (1u64 << rem) - 1
                };
                if let Some(src_ub) = known_u64_upper_bound(func, *shr.value(), depth - 1) {
                    return Some(max.min(src_ub.checked_shr(shift).unwrap_or(0)));
                }
                return Some(max);
            }
            known_u64_upper_bound(func, *shr.value(), depth - 1)
                .map(|src_ub| src_ub.checked_shr(shift).unwrap_or(0))
        }
        EvmMachineInstKind::And(and) => {
            let lhs = known_u64_upper_bound(func, *and.lhs(), depth - 1);
            let rhs = known_u64_upper_bound(func, *and.rhs(), depth - 1);
            match (lhs, rhs) {
                (Some(a), Some(b)) => Some(a.min(b)),
                (Some(a), None) => Some(a),
                (None, Some(b)) => Some(b),
                (None, None) => None,
            }
        }
        EvmMachineInstKind::EvmUmod(umod) => {
            let modulus = func.dfg.value_imm(*umod.rhs())?.as_i256().to_u256();
            if modulus.is_zero() {
                return Some(0);
            }
            let max = modulus - U256::one();
            (max <= U256::from(u64::MAX)).then(|| max.as_u64())
        }
        EvmMachineInstKind::EvmByte(_) => Some(u8::MAX as u64),
        _ => None,
    }
}

fn is_push_u8(vcode: &VCode<OpCode>, inst: VCodeInst, expected: u8) -> bool {
    (vcode.insts[inst] as u8) == (OpCode::PUSH1 as u8)
        && vcode.fixups.get(inst).is_none()
        && vcode
            .inst_imm_bytes
            .get(inst)
            .is_some_and(|(_, bytes)| bytes.as_slice() == [expected])
}

/// Compresses local forward `Abs16` `PUSH32` jump-table dispatches into 1-byte
/// PC-relative `Rel8` dispatches (`PUSH32; ...; BYTE; PC; ADD; JUMP`, 19 gas
/// vs 29 gas, 37 bytes vs 42 bytes after post-compression `SWAP1` hoisting)
/// whenever every target block is provably within `[pc_of_PC, pc_of_PC + 255]`
/// under conservative worst-case sizing.
pub(crate) fn compress_rel8_jump_tables(
    vcode: &mut VCode<OpCode>,
    block_order: &[BlockId],
) -> bool {
    if !vcode
        .fixups
        .values()
        .any(|(_, fixup)| matches!(fixup, VCodeFixup::JumpTable(JumpTableFixup::Abs16(_))))
    {
        return false;
    }

    let label_targets = referenced_insn_label_targets(vcode);
    let mut block_idx_of: FxHashMap<BlockId, usize> = FxHashMap::default();
    let mut upper_block_start: FxHashMap<BlockId, usize> = FxHashMap::default();
    let mut upper_block_end: FxHashMap<BlockId, usize> = FxHashMap::default();
    let mut cursor = 0usize;
    for (idx, &block) in block_order.iter().enumerate() {
        block_idx_of.insert(block, idx);
        upper_block_start.insert(block, cursor);
        for inst in vcode.block_insns(block) {
            cursor += inst_estimated_size(vcode, inst);
        }
        upper_block_end.insert(block, cursor);
    }

    let mut changed = false;
    for (cur_idx, &block) in block_order.iter().enumerate() {
        let insts = block_insts(vcode, block);
        if insts.len() < 8 {
            continue;
        }
        let mut rebuilt = Vec::with_capacity(insts.len());
        let mut block_changed = false;
        let mut i = 0usize;
        while i < insts.len() {
            if i + 8 <= insts.len() {
                let slice = &insts[i..i + 8];
                let push4 = slice[0];
                let shl1 = slice[1];
                let push_tbl = slice[2];
                let swap1 = slice[3];
                let shl2 = slice[4];
                let push240 = slice[5];
                let shr = slice[6];
                let jump = slice[7];

                let pattern_ok = !slice.iter().any(|inst| label_targets.contains(inst))
                    && is_push_u8(vcode, push4, 4)
                    && is_plain_inst(vcode, &label_targets, shl1)
                    && (vcode.insts[shl1] as u8) == (OpCode::SHL as u8)
                    && (vcode.insts[push_tbl] as u8) == (OpCode::PUSH32 as u8)
                    && is_plain_inst(vcode, &label_targets, swap1)
                    && (vcode.insts[swap1] as u8) == (OpCode::SWAP1 as u8)
                    && is_plain_inst(vcode, &label_targets, shl2)
                    && (vcode.insts[shl2] as u8) == (OpCode::SHL as u8)
                    && is_push_u8(vcode, push240, 240)
                    && is_plain_inst(vcode, &label_targets, shr)
                    && (vcode.insts[shr] as u8) == (OpCode::SHR as u8)
                    && is_plain_inst(vcode, &label_targets, jump)
                    && (vcode.insts[jump] as u8) == (OpCode::JUMP as u8);

                if pattern_ok
                    && let Some((_, VCodeFixup::JumpTable(JumpTableFixup::Abs16(labels)))) =
                        vcode.fixups.get(push_tbl)
                {
                    let tail_after_jump: usize = insts[i + 8..]
                        .iter()
                        .map(|&inst| inst_estimated_size(vcode, inst))
                        .sum();
                    let cur_end = upper_block_end[&block];
                    let fits_rel8 = labels.iter().all(|&lbl| {
                        let Label::Block(dest) = vcode.labels[lbl] else {
                            return false;
                        };
                        let Some(&dest_idx) = block_idx_of.get(&dest) else {
                            return false;
                        };
                        if dest_idx <= cur_idx {
                            return false;
                        }
                        let between = upper_block_start[&dest] - cur_end;
                        // New sequence ends with `PC (1) + ADD (1) + JUMP (1)` = 3 bytes.
                        3 + tail_after_jump + between <= usize::from(u8::MAX)
                    });

                    if fits_rel8 {
                        let labels = labels.clone();
                        let ir = vcode.inst_ir[push_tbl];

                        let byte_inst = vcode.insts.push(OpCode::BYTE);
                        vcode.inst_ir[byte_inst] = ir;
                        let pc_inst = vcode.insts.push(OpCode::PC);
                        vcode.inst_ir[pc_inst] = ir;
                        let add_inst = vcode.insts.push(OpCode::ADD);
                        vcode.inst_ir[add_inst] = ir;

                        vcode.fixups.insert((
                            push_tbl,
                            VCodeFixup::JumpTable(JumpTableFixup::Rel8 { pc_inst, labels }),
                        ));
                        vcode.inst_imm_bytes.remove(push4);
                        vcode.inst_imm_bytes.remove(push240);

                        rebuilt.extend_from_slice(&[
                            push_tbl, swap1, byte_inst, pc_inst, add_inst, jump,
                        ]);
                        block_changed = true;
                        i += 8;
                        continue;
                    }
                }
            }
            rebuilt.push(insts[i]);
            i += 1;
        }

        if block_changed {
            replace_block_insts(vcode, block, &rebuilt);
            changed = true;
        }
    }

    changed
}

#[cfg(test)]
mod tests {
    use smallvec::smallvec;
    use sonatina_ir::{
        BlockId, Immediate, Linkage, Signature, Type,
        builder::ModuleBuilder,
        func_cursor::InstInserter,
        inst::{
            arith::Shr,
            control_flow::{BrTable, Return},
            evm::{EvmByte, EvmUmod},
            logic::And,
        },
        isa::evm::EvmMachine,
        module::ModuleCtx,
    };

    use super::*;
    use crate::isa::evm::test_util::osaka_triple;

    fn machine_builder() -> ModuleBuilder {
        ModuleBuilder::new(ModuleCtx::new(&EvmMachine::new(osaka_triple())))
    }

    #[test]
    fn known_u64_upper_bound_handles_shr_and_umod_and_byte() {
        let mb = machine_builder();
        let f = mb
            .declare_function(Signature::new(
                "bounds",
                Linkage::Public,
                &[Type::I256],
                &[],
            ))
            .unwrap();
        let mut fb = mb.func_builder::<InstInserter>(f);
        let bb = fb.append_block();
        fb.switch_to_block(bb);
        let is = EvmMachine::new(osaka_triple()).inst_set();
        let arg = fb.args()[0];

        let c252 = fb.make_imm_value(Immediate::from(252u32));
        let shr252 = fb.insert_inst(Shr::new(is, c252, arg), Type::I256);
        let c256 = fb.make_imm_value(Immediate::from(256u32));
        let shr256 = fb.insert_inst(Shr::new(is, c256, arg), Type::I256);
        let c15 = fb.make_imm_value(Immediate::from(15u32));
        let and15 = fb.insert_inst(And::new(is, arg, c15), Type::I256);
        let c6 = fb.make_imm_value(Immediate::from(6u32));
        let umod6 = fb.insert_inst(EvmUmod::new(is, arg, c6), Type::I256);
        let c0 = fb.make_imm_value(Immediate::from(0u32));
        let umod0 = fb.insert_inst(EvmUmod::new(is, arg, c0), Type::I256);
        let byte = fb.insert_inst(EvmByte::new(is, c0, arg), Type::I256);
        fb.insert_inst_no_result(Return::new_unit(is));
        fb.seal_all();
        fb.finish();

        let module = mb.build();
        module.func_store.view(f, |func| {
            assert_eq!(known_u64_upper_bound(func, arg, 4), None);
            assert_eq!(known_u64_upper_bound(func, shr252, 4), Some(15));
            assert_eq!(known_u64_upper_bound(func, shr256, 4), Some(0));
            assert_eq!(known_u64_upper_bound(func, and15, 4), Some(15));
            assert_eq!(known_u64_upper_bound(func, umod6, 4), Some(5));
            assert_eq!(known_u64_upper_bound(func, umod0, 4), Some(0));
            assert_eq!(known_u64_upper_bound(func, byte, 4), Some(255));
        });
    }

    #[test]
    fn dense_jump_table_bounds_holes_and_duplicate_rejection() {
        let mb = machine_builder();
        let f = mb
            .declare_function(Signature::new("jt", Linkage::Public, &[Type::I256], &[]))
            .unwrap();
        let mut fb = mb.func_builder::<InstInserter>(f);
        let is = EvmMachine::new(osaka_triple()).inst_set();
        let entry = fb.append_block();
        let default = fb.append_block();
        let arms: Vec<_> = (0..9).map(|_| fb.append_block()).collect();

        // Bounded 5-case switch with a hole at key 2 -> accepted, no bounds check.
        fb.switch_to_block(entry);
        let arg = fb.args()[0];
        let c7 = fb.make_imm_value(Immediate::from(7u32));
        let masked = fb.insert_inst(And::new(is, arg, c7), Type::I256);
        let cases = vec![
            (fb.make_imm_value(Immediate::from(0u32)), arms[0]),
            (fb.make_imm_value(Immediate::from(1u32)), arms[1]),
            (fb.make_imm_value(Immediate::from(3u32)), arms[3]),
            (fb.make_imm_value(Immediate::from(4u32)), arms[4]),
            (fb.make_imm_value(Immediate::from(5u32)), arms[5]),
        ];
        fb.insert_inst_no_result(BrTable::new(is, masked, Some(default), cases));

        // Duplicate key switch -> rejected.
        fb.switch_to_block(arms[0]);
        let dup_cases = vec![
            (fb.make_imm_value(Immediate::from(0u32)), arms[1]),
            (fb.make_imm_value(Immediate::from(0u32)), arms[2]),
            (fb.make_imm_value(Immediate::from(1u32)), arms[3]),
            (fb.make_imm_value(Immediate::from(2u32)), arms[4]),
            (fb.make_imm_value(Immediate::from(3u32)), arms[5]),
        ];
        fb.insert_inst_no_result(BrTable::new(is, masked, Some(default), dup_cases));

        // Unbounded 8-case -> rejected; unbounded 9-case -> accepted with bounds check.
        fb.switch_to_block(arms[1]);
        let cases8: Vec<_> = (0..8)
            .map(|k| (fb.make_imm_value(Immediate::from(k as u32)), arms[k]))
            .collect();
        fb.insert_inst_no_result(BrTable::new(is, arg, Some(default), cases8));

        fb.switch_to_block(arms[2]);
        let cases9: Vec<_> = (0..9)
            .map(|k| (fb.make_imm_value(Immediate::from(k as u32)), arms[k]))
            .collect();
        fb.insert_inst_no_result(BrTable::new(is, arg, Some(default), cases9));

        for &b in arms[3..].iter().chain(std::iter::once(&default)) {
            fb.switch_to_block(b);
            fb.insert_inst_no_result(Return::new_unit(is));
        }
        fb.seal_all();
        fb.finish();

        let module = mb.build();
        module.func_store.view(f, |func| {
            let br_bounded = func.layout.last_inst_of(entry).unwrap();
            let br_dup = func.layout.last_inst_of(arms[0]).unwrap();
            let br_unbounded8 = func.layout.last_inst_of(arms[1]).unwrap();
            let br_unbounded9 = func.layout.last_inst_of(arms[2]).unwrap();
            let jt = dense_jump_table(func, br_bounded).expect("bounded 5-case qualifies");
            assert!(!jt.needs_bounds_check);
            assert_eq!(jt.targets.len(), 8);
            assert_eq!(jt.targets[0], arms[0]);
            assert_eq!(jt.targets[2], default);
            assert_eq!(jt.targets[6], default);
            assert_eq!(jt.targets[7], default);

            assert!(dense_jump_table(func, br_dup).is_none());
            assert!(dense_jump_table(func, br_unbounded8).is_none());

            let jt9 = dense_jump_table(func, br_unbounded9).expect("unbounded 9-case qualifies");
            assert!(jt9.needs_bounds_check);
            assert_eq!(jt9.targets.len(), 9);
        });
    }

    #[test]
    fn compress_rel8_jump_tables_handles_short_and_far_targets() {
        let mut vcode = VCode::<OpCode>::default();
        let entry = BlockId(0);
        let arm0 = BlockId(1);
        let arm1 = BlockId(2);
        let push4 = vcode.add_inst_to_block(OpCode::PUSH1, None, entry);
        vcode.inst_imm_bytes.insert((push4, smallvec![4]));
        vcode.add_inst_to_block(OpCode::SHL, None, entry);
        let push_tbl = vcode.add_inst_to_block(OpCode::PUSH32, None, entry);
        vcode.inst_imm_bytes.insert((push_tbl, smallvec![0u8; 32]));
        let l0 = vcode.labels.push(Label::Block(arm0));
        let l1 = vcode.labels.push(Label::Block(arm1));
        vcode.fixups.insert((
            push_tbl,
            VCodeFixup::JumpTable(JumpTableFixup::Abs16(smallvec![l0, l1])),
        ));
        vcode.add_inst_to_block(OpCode::SWAP1, None, entry);
        vcode.add_inst_to_block(OpCode::SHL, None, entry);
        let push240 = vcode.add_inst_to_block(OpCode::PUSH1, None, entry);
        vcode.inst_imm_bytes.insert((push240, smallvec![240]));
        vcode.add_inst_to_block(OpCode::SHR, None, entry);
        vcode.add_inst_to_block(OpCode::JUMP, None, entry);

        vcode.add_inst_to_block(OpCode::JUMPDEST, None, arm0);
        vcode.add_inst_to_block(OpCode::STOP, None, arm0);
        vcode.add_inst_to_block(OpCode::JUMPDEST, None, arm1);
        vcode.add_inst_to_block(OpCode::STOP, None, arm1);

        let block_order = vec![entry, arm0, arm1];
        assert!(compress_rel8_jump_tables(&mut vcode, &block_order));
        let ops: Vec<u8> = vcode
            .block_insns(entry)
            .map(|i| vcode.insts[i] as u8)
            .collect();
        assert_eq!(
            ops,
            vec![
                OpCode::PUSH32 as u8,
                OpCode::SWAP1 as u8,
                OpCode::BYTE as u8,
                OpCode::PC as u8,
                OpCode::ADD as u8,
                OpCode::JUMP as u8,
            ]
        );
        assert!(matches!(
            vcode.fixups.get(push_tbl),
            Some((_, VCodeFixup::JumpTable(JumpTableFixup::Rel8 { .. })))
        ));
        assert!(vcode.inst_imm_bytes.get(push4).is_none());
        assert!(vcode.inst_imm_bytes.get(push240).is_none());

        // Far target (> 255 bytes away) stays Abs16.
        let mut far = VCode::<OpCode>::default();
        let p4 = far.add_inst_to_block(OpCode::PUSH1, None, entry);
        far.inst_imm_bytes.insert((p4, smallvec![4]));
        far.add_inst_to_block(OpCode::SHL, None, entry);
        let pt = far.add_inst_to_block(OpCode::PUSH32, None, entry);
        far.inst_imm_bytes.insert((pt, smallvec![0u8; 32]));
        let fl0 = far.labels.push(Label::Block(arm0));
        let fl1 = far.labels.push(Label::Block(arm1));
        far.fixups.insert((
            pt,
            VCodeFixup::JumpTable(JumpTableFixup::Abs16(smallvec![fl0, fl1])),
        ));
        far.add_inst_to_block(OpCode::SWAP1, None, entry);
        far.add_inst_to_block(OpCode::SHL, None, entry);
        let p240 = far.add_inst_to_block(OpCode::PUSH1, None, entry);
        far.inst_imm_bytes.insert((p240, smallvec![240]));
        far.add_inst_to_block(OpCode::SHR, None, entry);
        far.add_inst_to_block(OpCode::JUMP, None, entry);
        far.add_inst_to_block(OpCode::JUMPDEST, None, arm0);
        for _ in 0..260 {
            far.add_inst_to_block(OpCode::STOP, None, arm0);
        }
        far.add_inst_to_block(OpCode::JUMPDEST, None, arm1);
        far.add_inst_to_block(OpCode::STOP, None, arm1);
        assert!(!compress_rel8_jump_tables(&mut far, &block_order));
        assert!(matches!(
            far.fixups.get(pt),
            Some((_, VCodeFixup::JumpTable(JumpTableFixup::Abs16(_))))
        ));
    }
}
