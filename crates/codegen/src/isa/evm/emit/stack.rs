use cranelift_entity::EntityList;
use rustc_hash::FxHashSet;
use smallvec::SmallVec;
use sonatina_ir::{BlockId, Immediate, Type, U256};

use crate::{
    machinst::{
        lower::Lower,
        vcode::{JumpTableFixup, Label, VCode, VCodeFixup, VCodeInst},
    },
    stackalloc::{Action, ActionSite, SpillPoint, SpillWord},
};

use super::super::{
    DYN_SP_SLOT, DynSpInitKind, DynamicFrameLayout, FREE_PTR_SLOT, FrameLocalWord,
    ImmediateMaterializationMode, ImmediateMaterializationPlan, OpCode, RunsTarget,
    immediate_materialization_plan_for_mode, immediate_materialization_plan_for_runs, u32_to_be,
    u256_to_be,
};

pub(crate) fn is_push_opcode(op: OpCode) -> bool {
    let byte = op as u8;
    byte == OpCode::PUSH0 as u8 || (OpCode::PUSH1 as u8..=OpCode::PUSH32 as u8).contains(&byte)
}

#[derive(Clone, Copy)]
enum StackPeepholeOp {
    Push,
    Dup(u8),
    Swap(u8),
    Pop,
}

#[derive(Clone, Copy)]
enum StackPeepholeInput {
    OpCode(OpCode),
    Action(Action),
}

const MAX_STACK_PEEPHOLE_WINDOW: usize = 24;

fn classify_stack_peephole_input(input: StackPeepholeInput) -> Option<StackPeepholeOp> {
    match input {
        StackPeepholeInput::OpCode(op) => {
            let byte = op as u8;
            if byte == OpCode::POP as u8 {
                return Some(StackPeepholeOp::Pop);
            }
            if (OpCode::DUP1 as u8..=OpCode::DUP16 as u8).contains(&byte) {
                return Some(StackPeepholeOp::Dup(byte - OpCode::DUP1 as u8 + 1));
            }
            if (OpCode::SWAP1 as u8..=OpCode::SWAP16 as u8).contains(&byte) {
                return Some(StackPeepholeOp::Swap(byte - OpCode::SWAP1 as u8 + 1));
            }
            is_push_opcode(op).then_some(StackPeepholeOp::Push)
        }
        StackPeepholeInput::Action(action) => match action {
            Action::Push(_) | Action::LoadCalldata(_) => Some(StackPeepholeOp::Push),
            Action::StackDup(depth) => (depth < 16).then_some(StackPeepholeOp::Dup(depth + 1)),
            Action::StackSwap(depth) => {
                ((1..=16).contains(&depth)).then_some(StackPeepholeOp::Swap(depth))
            }
            Action::Pop => Some(StackPeepholeOp::Pop),
            Action::PushContinuationOffset
            | Action::MemLoadAbs(_)
            | Action::MemLoadFrameSlot(_)
            | Action::MemStoreAbs(_)
            | Action::MemStoreFrameSlot(_)
            | Action::MaterializeLocalAddr { .. }
            | Action::PushFrameAddr { .. }
            | Action::SpillLoad(..)
            | Action::SpillStore(..) => None,
        },
    }
}

fn classify_stack_opcode_peephole_op(
    vcode: &VCode<OpCode>,
    label_targets: &FxHashSet<VCodeInst>,
    inst: VCodeInst,
) -> Option<StackPeepholeOp> {
    if label_targets.contains(&inst) || vcode.fixups.get(inst).is_some() {
        return None;
    }
    let op = vcode.insts[inst];
    if is_push_opcode(op) {
        if (op as u8) == (OpCode::PUSH0 as u8) {
            if vcode.inst_imm_bytes.get(inst).is_none() {
                return classify_stack_peephole_input(StackPeepholeInput::OpCode(op));
            }
            return None;
        }
        if vcode.inst_imm_bytes.get(inst).is_some() {
            return classify_stack_peephole_input(StackPeepholeInput::OpCode(op));
        }
        return None;
    }
    if vcode.inst_imm_bytes.get(inst).is_some() {
        return None;
    }
    classify_stack_peephole_input(StackPeepholeInput::OpCode(op))
}

fn classify_stack_action_peephole_op(action: Action) -> Option<StackPeepholeOp> {
    classify_stack_peephole_input(StackPeepholeInput::Action(action))
}

fn is_bool_producer_opcode(op: OpCode) -> bool {
    matches!(
        op,
        OpCode::LT
            | OpCode::GT
            | OpCode::SLT
            | OpCode::SGT
            | OpCode::EQ
            | OpCode::ISZERO
            | OpCode::CALL
            | OpCode::CALLCODE
            | OpCode::DELEGATECALL
            | OpCode::STATICCALL
    )
}

pub(crate) fn is_plain_inst(
    vcode: &VCode<OpCode>,
    label_targets: &FxHashSet<VCodeInst>,
    inst: VCodeInst,
) -> bool {
    !label_targets.contains(&inst)
        && vcode.fixups.get(inst).is_none()
        && vcode.inst_imm_bytes.get(inst).is_none()
}

pub(crate) fn push_immediate_u256(vcode: &VCode<OpCode>, inst: VCodeInst) -> Option<U256> {
    let op = vcode.insts[inst];
    if (op as u8) == (OpCode::PUSH0 as u8) {
        return Some(U256::zero());
    }
    if !is_push_opcode(op) || vcode.fixups.get(inst).is_some() {
        return None;
    }

    let (_, bytes) = vcode.inst_imm_bytes.get(inst)?;
    let mut be = [0u8; 32];
    be[32 - bytes.len()..].copy_from_slice(bytes);
    Some(U256::from_big_endian(&be))
}

fn is_unlabeled_literal_push(
    vcode: &VCode<OpCode>,
    label_targets: &FxHashSet<VCodeInst>,
    inst: VCodeInst,
) -> bool {
    !label_targets.contains(&inst) && push_immediate_u256(vcode, inst).is_some()
}

fn is_noop_stack_peephole_ops(ops: &[StackPeepholeOp]) -> bool {
    let mut stack: SmallVec<[u16; 64]> = (0..32).collect();
    let initial = stack.clone();
    let mut next_push_token: u16 = 1000;

    for &op in ops {
        match op {
            StackPeepholeOp::Push => {
                stack.push(next_push_token);
                next_push_token = next_push_token.wrapping_add(1);
            }
            StackPeepholeOp::Dup(depth) => {
                let depth = depth as usize;
                let len = stack.len();
                if len < depth {
                    return false;
                }
                let value = stack[len - depth];
                stack.push(value);
            }
            StackPeepholeOp::Swap(depth) => {
                let depth = depth as usize;
                let len = stack.len();
                if len <= depth {
                    return false;
                }
                stack.swap(len - 1, len - 1 - depth);
            }
            StackPeepholeOp::Pop => {
                if stack.pop().is_none() {
                    return false;
                }
            }
        }
    }

    stack == initial
}

fn collect_stack_peephole_ops<T: Copy>(
    items: &[T],
    mut classify: impl FnMut(T) -> Option<StackPeepholeOp>,
) -> Option<SmallVec<[StackPeepholeOp; 8]>> {
    let mut ops = SmallVec::<[StackPeepholeOp; 8]>::new();
    for item in items {
        ops.push(classify(*item)?);
    }
    Some(ops)
}

fn is_noop_stack_peephole_sequence(
    vcode: &VCode<OpCode>,
    label_targets: &FxHashSet<VCodeInst>,
    insts: &[VCodeInst],
) -> bool {
    collect_stack_peephole_ops(insts, |inst| {
        classify_stack_opcode_peephole_op(vcode, label_targets, inst)
    })
    .is_some_and(|ops| is_noop_stack_peephole_ops(ops.as_slice()))
}

fn is_noop_stack_action_sequence(actions: &[Action]) -> bool {
    collect_stack_peephole_ops(actions, classify_stack_action_peephole_op)
        .is_some_and(|ops| is_noop_stack_peephole_ops(ops.as_slice()))
}

pub(crate) fn prune_redundant_opcode_sequences(vcode: &mut VCode<OpCode>, block_order: &[BlockId]) {
    prune_redundant_opcode_sequences_impl(vcode, block_order, false);
}

pub(crate) fn prune_redundant_opcode_sequences_post_jump_tables(
    vcode: &mut VCode<OpCode>,
    block_order: &[BlockId],
) {
    prune_redundant_opcode_sequences_impl(vcode, block_order, true);
}

fn prune_redundant_opcode_sequences_impl(
    vcode: &mut VCode<OpCode>,
    block_order: &[BlockId],
    allow_abs16_hoist: bool,
) {
    let label_targets = super::layout::referenced_insn_label_targets(vcode);

    for block in block_order.iter().copied() {
        let mut insts: Vec<VCodeInst> = vcode.block_insns(block).collect();
        if insts.len() < 2 {
            continue;
        }

        let mut kept: Vec<VCodeInst> = Vec::with_capacity(insts.len());
        let mut remaining = insts.len();
        let mut i = 0usize;
        loop {
            // Every rewrite strictly shortens the block. Revisit the changed
            // suffix and the windows that can now reach it, even at block end.
            // Reuse the consumed input slots instead of shifting the tail or
            // repeatedly scanning a long, unchanged prefix.
            let len = kept.len() + (insts.len() - i);
            if len < remaining {
                const LOOKAHEAD: usize = MAX_STACK_PEEPHOLE_WINDOW + 2;
                const CHANGED_SUFFIX: usize = MAX_SWAP2_HOIST_WINDOW + 2;
                let rewind = kept.len().min(LOOKAHEAD + CHANGED_SUFFIX);
                insts[i - rewind..i].copy_from_slice(&kept[kept.len() - rewind..]);
                i -= rewind;
                kept.truncate(kept.len() - rewind);
                remaining = len;
            }
            if i == insts.len() {
                break;
            }
            // DUP2 SWAP1 maps [a,b,..] to [a,b,b,..]. If the third
            // word survives untouched until POP, keep the original pair.
            if matches!(vcode.insts[insts[i]], OpCode::DUP2)
                && i + 1 < insts.len()
                && matches!(vcode.insts[insts[i + 1]], OpCode::SWAP1)
                && is_plain_inst(vcode, &label_targets, insts[i])
                && is_plain_inst(vcode, &label_targets, insts[i + 1])
                && let Some(len) = drop_unused_copy(vcode, &label_targets, &insts[i + 2..])
            {
                // Bring the POP next to the two discarded instructions so
                // the remaining window still goes through the other rules.
                insts[i + 2..=i + 2 + len].rotate_right(1);
                i += 3;
                continue;
            }
            // Both 0 == x and unsigned 1 > x test whether x is zero.
            if i + 1 < insts.len() {
                let push = insts[i];
                let cmp = insts[i + 1];
                let zero_test_literal = match vcode.insts[cmp] {
                    OpCode::EQ => Some(U256::zero()),
                    OpCode::GT => Some(U256::one()),
                    _ => None,
                };
                if zero_test_literal.is_some()
                    && !label_targets.contains(&push)
                    && vcode.fixups.get(push).is_none()
                    && push_immediate_u256(vcode, push) == zero_test_literal
                    && is_plain_inst(vcode, &label_targets, cmp)
                {
                    if vcode.inst_ir[push] != vcode.inst_ir[cmp] {
                        vcode.inst_ir[cmp] = None.into();
                    }
                    vcode.insts[cmp] = OpCode::ISZERO;
                    kept.push(cmp);
                    i += 2;
                    continue;
                }
            }

            // With the top first, PUSH c; SWAP1; SWAP2 takes [a,b] to
            // [b,c,a]. SWAP1; PUSH c gives [c,b,a], so reverse the test.
            if let &[push, first, second, cmp, ..] = &insts[i..]
                && matches!(vcode.insts[first], OpCode::SWAP1)
                && matches!(vcode.insts[second], OpCode::SWAP2)
                && matches!(
                    classify_stack_opcode_peephole_op(vcode, &label_targets, push),
                    Some(StackPeepholeOp::Push)
                )
                && [first, second, cmp]
                    .into_iter()
                    .all(|inst| is_plain_inst(vcode, &label_targets, inst))
                && let Some(reversed) = match vcode.insts[cmp] {
                    OpCode::GT => Some(OpCode::LT),
                    OpCode::LT => Some(OpCode::GT),
                    OpCode::SGT => Some(OpCode::SLT),
                    OpCode::SLT => Some(OpCode::SGT),
                    OpCode::EQ => Some(OpCode::EQ),
                    _ => None,
                }
            {
                vcode.insts[cmp] = reversed;
                kept.extend([first, push, cmp]);
                i += 4;
                continue;
            }

            if i + 3 < insts.len() {
                let z0 = insts[i];
                let z1 = insts[i + 1];
                let push = insts[i + 2];
                let jumpi = insts[i + 3];
                if is_plain_inst(vcode, &label_targets, z0)
                    && is_plain_inst(vcode, &label_targets, z1)
                    && is_plain_inst(vcode, &label_targets, jumpi)
                    && (vcode.insts[z0] as u8) == (OpCode::ISZERO as u8)
                    && (vcode.insts[z1] as u8) == (OpCode::ISZERO as u8)
                    && is_push_opcode(vcode.insts[push])
                    && matches!(vcode.fixups.get(push), Some((_, VCodeFixup::Label(_))))
                    && (vcode.insts[jumpi] as u8) == (OpCode::JUMPI as u8)
                {
                    kept.push(push);
                    kept.push(jumpi);
                    i += 4;
                    continue;
                }
            }

            if i + 2 < insts.len() {
                let inst = insts[i];
                let push = insts[i + 1];
                let and = insts[i + 2];
                if is_plain_inst(vcode, &label_targets, inst)
                    && is_plain_inst(vcode, &label_targets, and)
                    && is_bool_producer_opcode(vcode.insts[inst])
                    && (vcode.insts[and] as u8) == (OpCode::AND as u8)
                    && !label_targets.contains(&push)
                    && push_immediate_u256(vcode, push) == Some(U256::one())
                {
                    kept.push(inst);
                    i += 3;
                    continue;
                }
            }

            if i + 2 < insts.len() {
                let inst = insts[i];
                if is_plain_inst(vcode, &label_targets, inst) {
                    let op = vcode.insts[inst];
                    if is_bool_producer_opcode(op) {
                        let mut j = i + 1;
                        while j < insts.len() {
                            let z = insts[j];
                            if label_targets.contains(&z)
                                || vcode.fixups.get(z).is_some()
                                || vcode.inst_imm_bytes.get(z).is_some()
                                || (vcode.insts[z] as u8) != (OpCode::ISZERO as u8)
                            {
                                break;
                            }
                            j += 1;
                        }

                        let run = j - (i + 1);
                        if run >= 2 {
                            kept.push(inst);
                            if run % 2 == 1 {
                                kept.push(insts[i + 1]);
                            }
                            i = j;
                            continue;
                        }
                    }
                }
            }

            if i + 4 < insts.len() {
                let addr_push = insts[i];
                let mload = insts[i + 1];
                let imm_push = insts[i + 2];
                let swap = insts[i + 3];
                let sub = insts[i + 4];
                // `PUSH addr; MLOAD; PUSH imm; SWAP1; SUB` and
                // `PUSH imm; PUSH addr; MLOAD; SUB` present the same stack to `SUB`.
                if is_unlabeled_literal_push(vcode, &label_targets, addr_push)
                    && is_plain_inst(vcode, &label_targets, mload)
                    && (vcode.insts[mload] as u8) == (OpCode::MLOAD as u8)
                    && is_unlabeled_literal_push(vcode, &label_targets, imm_push)
                    && is_plain_inst(vcode, &label_targets, swap)
                    && (vcode.insts[swap] as u8) == (OpCode::SWAP1 as u8)
                    && is_plain_inst(vcode, &label_targets, sub)
                    && (vcode.insts[sub] as u8) == (OpCode::SUB as u8)
                {
                    kept.push(imm_push);
                    kept.push(addr_push);
                    kept.push(mload);
                    kept.push(sub);
                    i += 5;
                    continue;
                }
            }

            let run_limit = (i + MAX_STACK_PEEPHOLE_WINDOW).min(insts.len());
            let mut run_end = i;
            while run_end < run_limit
                && classify_stack_opcode_peephole_op(vcode, &label_targets, insts[run_end])
                    .is_some()
            {
                run_end += 1;
            }

            let mut removed = false;
            if run_end >= i + 2 {
                for end in (i + 2..=run_end).rev() {
                    if is_noop_stack_peephole_sequence(vcode, &label_targets, &insts[i..end]) {
                        removed = true;
                        i = end;
                        break;
                    }
                }
            }
            if removed {
                continue;
            }

            // Simplify `SWAP1` against already-emitted `kept` instructions:
            // 1. `DUP1; SWAP1` -> `DUP1` (top two words are equal).
            // 2. `[pure +1 expr]; PUSH/DUP; SWAP1` -> `PUSH/DUP'; [pure +1 expr']`.
            if is_plain_inst(vcode, &label_targets, insts[i])
                && (vcode.insts[insts[i]] as u8) == (OpCode::SWAP1 as u8)
                && let Some(&last) = kept.last()
            {
                if is_plain_inst(vcode, &label_targets, last)
                    && (vcode.insts[last] as u8) == (OpCode::DUP1 as u8)
                {
                    i += 1;
                    continue;
                }
                if kept.len() >= 2 {
                    let hoist = kept.pop().unwrap();
                    if try_hoist_before_pure_expr(
                        vcode,
                        &label_targets,
                        &mut kept,
                        hoist,
                        allow_abs16_hoist,
                    ) {
                        i += 1;
                        continue;
                    }
                    kept.push(hoist);
                }
            }

            // E; constant; DUP1; SWAP2 -> constant; DUP1; E'. The two
            // copies are equal, so only E's reads of older words move.
            if matches!(vcode.insts[insts[i]], OpCode::SWAP2)
                && is_plain_inst(vcode, &label_targets, insts[i])
                && let [prefix @ .., dup] = kept.as_slice()
                && matches!(vcode.insts[*dup], OpCode::DUP1)
                && is_plain_inst(vcode, &label_targets, *dup)
                && let Some(width) = constant_suffix_len(vcode, &label_targets, prefix)
                && let Some(start) =
                    prepare_hoist(vcode, &label_targets, &prefix[..prefix.len() - width], 2)
            {
                kept[start..].rotate_right(width + 1);
                i += 1;
                continue;
            }

            // E; A; PUSH B; SWAP2 -> PUSH B; A; E'. A can also be a
            // DUP of the incoming stack: B replaces E's result above
            // its source, so the DUP depth stays the same. DUP1 reads E.
            if matches!(vcode.insts[insts[i]], OpCode::SWAP2)
                && is_plain_inst(vcode, &label_targets, insts[i])
                && let [expr @ .., a, b] = kept.as_slice()
                && matches!(
                    classify_stack_opcode_peephole_op(vcode, &label_targets, *a),
                    Some(StackPeepholeOp::Push | StackPeepholeOp::Dup(2..=16))
                )
                && matches!(
                    classify_stack_opcode_peephole_op(vcode, &label_targets, *b),
                    Some(StackPeepholeOp::Push)
                )
                && let Some(start) = prepare_hoist(vcode, &label_targets, expr, 2)
            {
                let end = kept.len();
                kept.swap(end - 2, end - 1);
                kept[start..].rotate_right(2);
                i += 1;
                continue;
            }

            kept.push(insts[i]);
            i += 1;
        }

        if kept.len() != insts.len() {
            let mut list: EntityList<VCodeInst> = Default::default();
            for inst in kept {
                list.push(inst, &mut vcode.insts_pool);
            }
            vcode.blocks[block] = list;
        }
    }
}

fn drop_unused_copy(
    code: &mut VCode<OpCode>,
    labels: &FxHashSet<VCodeInst>,
    suffix: &[VCodeInst],
) -> Option<usize> {
    use super::super::late_block_merge::{is_non_fallthrough_terminal, opcode_stack_summary};
    // Track the words above the redundant copy. A DUP may read
    // below it, but no other instruction may reach it. Commit the
    // depth adjustments only once we find the matching POP.
    let mut height = 2u16;
    let mut reads = SmallVec::<[(VCodeInst, u8); 4]>::new();
    for (n, &i) in suffix.iter().take(MAX_STACK_PEEPHOLE_WINDOW).enumerate() {
        let op = code.insts[i];
        // Stay within a straight-line region. Avoid changing the gas
        // spent between a GAS observation and the end of this window.
        if labels.contains(&i)
            || code.fixups.get(i).is_some()
            || is_non_fallthrough_terminal(op)
            || matches!(
                op,
                OpCode::JUMPDEST | OpCode::JUMPI | OpCode::PC | OpCode::GAS
            )
        {
            return None;
        }
        if height == 0 && matches!(op, OpCode::POP) {
            for (inst, depth) in reads {
                code.insts[inst] = dup_op(depth - 2);
            }
            return Some(n);
        }
        let effect = opcode_stack_summary(op);
        if effect.min_before > height {
            if effect.min_before == height + 1
                || !(OpCode::DUP1 as u8..=OpCode::DUP16 as u8).contains(&(op as u8))
            {
                return None;
            }
            reads.push((i, effect.min_before as u8));
        }
        height = height.checked_add_signed(effect.delta)?;
    }
    None
}

// Literal pushes may have been materialized with a shift.
fn constant_suffix_len(
    code: &VCode<OpCode>,
    labels: &FxHashSet<VCodeInst>,
    insts: &[VCodeInst],
) -> Option<usize> {
    let push = |i| {
        matches!(
            classify_stack_opcode_peephole_op(code, labels, i),
            Some(StackPeepholeOp::Push)
        )
    };
    match insts {
        [.., a] if push(*a) => Some(1),
        [.., a, b, op]
            if push(*a)
                && push(*b)
                && matches!(code.insts[*op], OpCode::SHL)
                && is_plain_inst(code, labels, *op) =>
        {
            Some(3)
        }
        _ => None,
    }
}

pub(crate) const MAX_SWAP1_HOIST_WINDOW: usize = 16;
// Copy destinations can span a hash, stores and offset arithmetic.
const MAX_SWAP2_HOIST_WINDOW: usize = 24;

/// Returns `(pops, pushes, dup_index)` for opcodes that can safely follow an
/// inserted pure `PUSH` or `DUP` without changing stack, memory, or PC-relative
/// semantics. Local memory stores (`MSTORE`/`MSTORE8`) are allowed because
/// `PUSH`/`DUP` neither reads nor writes memory and all operands of the window
/// remain in their original order. Only the SWAP2 rule
/// sets `allow_keccak`, leaving the SWAP1 expression set unchanged.
pub(crate) fn pure_hoistable_stack_effect(
    vcode: &VCode<OpCode>,
    label_targets: &FxHashSet<VCodeInst>,
    inst: VCodeInst,
    allow_keccak: bool,
) -> Option<(usize, usize, Option<u8>)> {
    if label_targets.contains(&inst) || vcode.fixups.get(inst).is_some() {
        return None;
    }
    let op = vcode.insts[inst];
    if is_unlabeled_literal_push(vcode, label_targets, inst) {
        return Some((0, 1, None));
    }
    if vcode.inst_imm_bytes.get(inst).is_some() {
        return None;
    }
    let byte = op as u8;
    if (OpCode::DUP1 as u8..=OpCode::DUP16 as u8).contains(&byte) {
        return Some((0, 1, Some(byte - OpCode::DUP1 as u8 + 1)));
    }
    match op {
        OpCode::CALLDATASIZE
        | OpCode::CALLVALUE
        | OpCode::ADDRESS
        | OpCode::ORIGIN
        | OpCode::CALLER
        | OpCode::CODESIZE
        | OpCode::GASPRICE
        | OpCode::RETURNDATASIZE
        | OpCode::CHAINID
        | OpCode::SELFBALANCE
        | OpCode::BASEFEE
        | OpCode::TIMESTAMP
        | OpCode::NUMBER
        | OpCode::COINBASE
        | OpCode::PREVRANDAO
        | OpCode::GASLIMIT
        | OpCode::BLOBBASEFEE => Some((0, 1, None)),
        OpCode::ISZERO | OpCode::NOT | OpCode::CALLDATALOAD | OpCode::MLOAD => Some((1, 1, None)),
        OpCode::ADD
        | OpCode::MUL
        | OpCode::SUB
        | OpCode::DIV
        | OpCode::SDIV
        | OpCode::MOD
        | OpCode::SMOD
        | OpCode::EXP
        | OpCode::SIGNEXTEND
        | OpCode::LT
        | OpCode::GT
        | OpCode::SLT
        | OpCode::SGT
        | OpCode::EQ
        | OpCode::AND
        | OpCode::OR
        | OpCode::XOR
        | OpCode::BYTE
        | OpCode::SHL
        | OpCode::SHR
        | OpCode::SAR => Some((2, 1, None)),
        OpCode::ADDMOD | OpCode::MULMOD => Some((3, 1, None)),
        // Only pushes and duplicates move across the hash. All reads and writes retain
        // their relative order, including memory expansion.
        OpCode::KECCAK256 if allow_keccak => Some((2, 1, None)),
        OpCode::MSTORE | OpCode::MSTORE8 => Some((2, 0, None)),
        _ => None,
    }
}

fn try_hoist_before_pure_expr(
    vcode: &mut VCode<OpCode>,
    label_targets: &FxHashSet<VCodeInst>,
    kept: &mut Vec<VCodeInst>,
    hoist: VCodeInst,
    allow_abs16_hoist: bool,
) -> bool {
    let hoist_dup = if !label_targets.contains(&hoist) && is_push_opcode(vcode.insts[hoist]) {
        if !allow_abs16_hoist
            && matches!(
                vcode.fixups.get(hoist),
                Some((_, VCodeFixup::JumpTable(JumpTableFixup::Abs16(_))))
            )
        {
            return false;
        }
        None
    } else if is_plain_inst(vcode, label_targets, hoist) {
        let byte = vcode.insts[hoist] as u8;
        if (OpCode::DUP2 as u8..=OpCode::DUP16 as u8).contains(&byte) {
            Some(byte - OpCode::DUP1 as u8 + 1)
        } else {
            return false;
        }
    } else {
        return false;
    };

    let Some(start) = prepare_hoist(vcode, label_targets, kept, 1) else {
        return false;
    };
    if let Some(k) = hoist_dup {
        vcode.insts[hoist] = dup_op(k - 2);
    }
    kept.insert(start, hoist);
    true
}

/// Find the shortest suffix producing one word from an empty local stack,
/// apart from DUPs of the incoming stack. Adjust those DUPs only on success.
/// Hoisting can temporarily add up to `words` slots inside the expression,
/// but no calls or control-flow boundaries can occur in the window.
fn prepare_hoist(
    vcode: &mut VCode<OpCode>,
    label_targets: &FxHashSet<VCodeInst>,
    expr: &[VCodeInst],
    words: u8,
) -> Option<usize> {
    let pair = words == 2;
    let limit = if pair {
        MAX_SWAP2_HOIST_WINDOW
    } else {
        MAX_SWAP1_HOIST_WINDOW
    };
    let mut bumped_dups: SmallVec<[(VCodeInst, u8); 4]> = SmallVec::new();
    // Walk backwards from the single result. The height before each
    // instruction is fixed even if we extend the suffix further left.
    let mut height = 1usize;
    for (start, &inst) in expr.iter().enumerate().rev().take(limit) {
        let (pops, pushes, dup_n) = pure_hoistable_stack_effect(vcode, label_targets, inst, pair)?;
        height = height.checked_sub(pushes)? + pops;
        if let Some(d) = dup_n
            && usize::from(d) > height
        {
            if d + words > 16 {
                return None;
            }
            bumped_dups.push((inst, d + words));
        }
        if height == 0 {
            for (dup, depth) in bumped_dups {
                vcode.insts[dup] = dup_op(depth - 1);
            }
            return Some(start);
        }
    }
    None
}

pub(crate) fn immediate_u32(imm: Immediate) -> Option<u32> {
    if imm.is_negative() {
        return None;
    }

    let u256 = imm.as_i256().to_u256();
    if u256 > U256::from(u32::MAX) {
        return None;
    }

    Some(u256.low_u32())
}

/// Splits a call's actions around its continuation push: the prefix runs
/// before the return address is pushed, the suffix after.
pub(crate) fn split_at_continuation(actions: &[Action]) -> Option<(&[Action], &[Action])> {
    let cont_pos = actions
        .iter()
        .position(|action| matches!(action, Action::PushContinuationOffset))?;
    Some((&actions[..cont_pos], &actions[cont_pos + 1..]))
}

pub(crate) fn fold_stack_actions(actions: &[Action]) -> SmallVec<[Action; 8]> {
    let mut out: SmallVec<[Action; 8]> = SmallVec::new();
    for &action in actions {
        out.push(action);
        loop {
            let len = out.len();
            let mut changed = false;
            let max_suffix_len = MAX_STACK_PEEPHOLE_WINDOW.min(len);
            for suffix_len in (2..=max_suffix_len).rev() {
                if is_noop_stack_action_sequence(&out[len - suffix_len..]) {
                    out.truncate(len - suffix_len);
                    changed = true;
                    break;
                }
            }

            if !changed {
                break;
            }
        }
    }
    out
}

pub(crate) fn emit_dyn_frame_addr(
    ctx: &mut Lower<OpCode>,
    frame_layout: DynamicFrameLayout,
    offset_words: FrameLocalWord,
) {
    let sp_relative_bytes = frame_layout.sp_relative_bytes(offset_words);
    push_bytes(ctx, &u32_to_be(sp_relative_bytes));
    push_bytes(ctx, &[DYN_SP_SLOT]);
    ctx.push(OpCode::MLOAD);
    ctx.push(OpCode::SUB);
}

fn dynamic_frame_layout(
    frame_layout: Option<DynamicFrameLayout>,
    context: &str,
) -> DynamicFrameLayout {
    frame_layout.unwrap_or_else(|| panic!("{context} requires an addressable dynamic frame layout"))
}

/// Emits `action`, one of the actions run at `site`.
pub(crate) fn perform_action(
    ctx: &mut Lower<OpCode>,
    action: Action,
    frame_layout: Option<DynamicFrameLayout>,
    site: ActionSite,
    imm_mode: ImmediateMaterializationMode,
    runs_target: Option<RunsTarget>,
) {
    let plan_imm = |imm: Immediate| match runs_target {
        Some(runs) => immediate_materialization_plan_for_runs(imm, runs),
        None => immediate_materialization_plan_for_mode(imm, imm_mode),
    };
    match action {
        Action::StackDup(slot) => {
            debug_assert!(slot < 16, "DUP out of range: {slot}");
            ctx.push(dup_op(slot));
        }
        Action::StackSwap(n) => {
            debug_assert!((1..=16).contains(&n), "SWAP out of range: {n}");
            ctx.push(swap_op(n));
        }
        Action::Push(imm) => {
            emit_immediate_materialization(ctx, plan_imm(imm));
        }
        Action::LoadCalldata(offset) => {
            emit_immediate_materialization(ctx, plan_imm(offset));
            ctx.push(OpCode::CALLDATALOAD);
        }
        Action::Pop => {
            ctx.push(OpCode::POP);
        }
        Action::MemLoadAbs(offset) => {
            push_bytes(ctx, &u32_to_be(offset));
            ctx.push(OpCode::MLOAD);
        }
        Action::MemLoadFrameSlot(offset) => {
            let frame_layout = dynamic_frame_layout(frame_layout, "frame load");
            emit_dyn_frame_addr(
                ctx,
                frame_layout,
                frame_layout.expect_local_word(offset, "load"),
            );
            ctx.push(OpCode::MLOAD);
        }
        Action::MemStoreAbs(offset) => {
            push_bytes(ctx, &u32_to_be(offset));
            ctx.push(OpCode::MSTORE);
        }
        Action::MemStoreFrameSlot(offset) => {
            let frame_layout = dynamic_frame_layout(frame_layout, "frame store");
            emit_dyn_frame_addr(
                ctx,
                frame_layout,
                frame_layout.expect_local_word(offset, "store"),
            );
            ctx.push(OpCode::MSTORE);
        }
        Action::PushFrameAddr {
            offset_words,
            extra_bytes,
        } => {
            let frame_layout = dynamic_frame_layout(frame_layout, "frame address");
            emit_dyn_frame_addr(
                ctx,
                frame_layout,
                frame_layout.expect_local_word(offset_words, "address"),
            );
            if extra_bytes > 0 {
                push_bytes(ctx, &u256_to_be(&(extra_bytes as u64).into()));
                ctx.push(OpCode::ADD);
            } else if extra_bytes < 0 {
                let abs = extra_bytes.unsigned_abs();
                push_bytes(ctx, &u256_to_be(&abs.into()));
                ctx.push(OpCode::SUB);
            }
        }
        Action::MaterializeLocalAddr { .. } => {
            panic!("unlowered MaterializeLocalAddr action");
        }
        Action::SpillLoad(value, word) | Action::SpillStore(value, word) => {
            let reload = matches!(action, Action::SpillLoad(..));
            ctx.record_spill_point(SpillPoint {
                value,
                reload,
                site,
            });
            let action = match (word, reload) {
                (SpillWord::Abs(addr), true) => Action::MemLoadAbs(addr),
                (SpillWord::Frame(slot), true) => Action::MemLoadFrameSlot(slot),
                (SpillWord::Abs(addr), false) => Action::MemStoreAbs(addr),
                (SpillWord::Frame(slot), false) => Action::MemStoreFrameSlot(slot),
                (SpillWord::Obj(_), _) => panic!("unplaced spill object"),
            };
            perform_action(ctx, action, frame_layout, site, imm_mode, runs_target);
        }
        Action::PushContinuationOffset => {
            panic!("handle PushContinuationOffset elsewhere");
        }
    }
}

pub(crate) fn perform_actions(
    ctx: &mut Lower<OpCode>,
    actions: &[Action],
    frame_layout: Option<DynamicFrameLayout>,
    site: ActionSite,
    imm_mode: ImmediateMaterializationMode,
    runs_target: Option<RunsTarget>,
) {
    let folded = fold_stack_actions(actions);
    for action in folded {
        perform_action(ctx, action, frame_layout, site, imm_mode, runs_target);
    }
}

pub(crate) fn push_bytes(ctx: &mut Lower<OpCode>, bytes: &[u8]) {
    assert!(!bytes.is_empty());
    if bytes == [0] {
        ctx.push(OpCode::PUSH0);
    } else {
        ctx.push_with_imm(push_op(bytes.len()), bytes);
    }
}

fn emit_immediate_materialization(ctx: &mut Lower<OpCode>, plan: ImmediateMaterializationPlan) {
    match plan {
        ImmediateMaterializationPlan::Plain(bytes) => push_bytes(ctx, &bytes),
        ImmediateMaterializationPlan::SignExtend(bytes) => {
            push_bytes(ctx, &bytes);
            push_bytes(ctx, &u32_to_be((bytes.len() - 1) as u32));
            ctx.push(OpCode::SIGNEXTEND);
        }
        ImmediateMaterializationPlan::Not(bytes) => {
            push_bytes(ctx, &bytes);
            ctx.push(OpCode::NOT);
        }
        ImmediateMaterializationPlan::LowMask { shift } => {
            push_bytes(ctx, &[0]);
            ctx.push(OpCode::NOT);
            push_bytes(ctx, &shift);
            ctx.push(OpCode::SHR);
        }
        ImmediateMaterializationPlan::Shl { value, shift } => {
            push_bytes(ctx, &value);
            push_bytes(ctx, &shift);
            ctx.push(OpCode::SHL);
        }
    }
}

pub(crate) fn scalar_bit_width(ty: Type, module: &sonatina_ir::module::ModuleCtx) -> Option<u16> {
    let bits = match ty {
        Type::I1 => 1,
        Type::I8 => 8,
        Type::I16 => 16,
        Type::I32 => 32,
        Type::I64 => 64,
        Type::I128 => 128,
        Type::I256 => 256,
        Type::EnumTag(_) | Type::F32 | Type::F64 => return None,
        Type::Unit => 0,
        Type::Compound(_) if ty.is_pointer(module) => 256,
        Type::Compound(_) => return None,
    };
    Some(bits)
}

pub(crate) fn low_bits_mask(bits: u16) -> Option<U256> {
    if bits >= 256 {
        None
    } else if bits == 0 {
        Some(U256::zero())
    } else {
        Some((U256::one() << (bits as usize)) - U256::one())
    }
}

fn emit_signextend_top(ctx: &mut Lower<OpCode>, bits: u16) {
    debug_assert!((8..256).contains(&bits) && bits.is_multiple_of(8));
    push_bytes(ctx, &[((bits / 8) - 1) as u8]);
    ctx.push(OpCode::SIGNEXTEND);
}

fn emit_signextend_top_two_operands(ctx: &mut Lower<OpCode>, bits: u16) {
    emit_signextend_top(ctx, bits);
    ctx.push(OpCode::SWAP1);
    emit_signextend_top(ctx, bits);
    ctx.push(OpCode::SWAP1);
}

pub(crate) fn emit_narrow_unsigned_saturating_binary(
    ctx: &mut Lower<OpCode>,
    op: OpCode,
    bits: u16,
    saturated: U256,
) {
    debug_assert!((8..256).contains(&bits));
    let mask = low_bits_mask(bits).unwrap();
    let limit = U256::one() << (bits as usize);

    push_bytes(ctx, &u256_to_be(&mask));
    ctx.push(OpCode::AND);
    ctx.push(OpCode::SWAP1);
    push_bytes(ctx, &u256_to_be(&mask));
    ctx.push(OpCode::AND);
    ctx.push(OpCode::SWAP1);

    ctx.push(op);
    ctx.push(OpCode::DUP1);
    push_bytes(ctx, &u256_to_be(&limit));
    ctx.push(OpCode::SWAP1);
    ctx.push(OpCode::LT);

    let keep_push = ctx.push(OpCode::PUSH1);
    ctx.push(OpCode::JUMPI);

    ctx.push(OpCode::POP);
    push_bytes(ctx, &u256_to_be(&saturated));

    let keep = ctx.push(OpCode::JUMPDEST);
    ctx.add_label_reference(keep_push, Label::Insn(keep));
}

pub(crate) fn emit_narrow_signed_saturating_binary(ctx: &mut Lower<OpCode>, op: OpCode, bits: u16) {
    debug_assert!((8..256).contains(&bits) && bits.is_multiple_of(8));
    let limit = U256::one() << (bits as usize);
    let sign = U256::one() << ((bits - 1) as usize);
    let smax = sign - U256::one();

    emit_signextend_top_two_operands(ctx, bits);
    ctx.push(op);
    ctx.push(OpCode::DUP1);
    push_bytes(ctx, &u256_to_be(&sign));
    ctx.push(OpCode::ADD);
    push_bytes(ctx, &u256_to_be(&limit));
    ctx.push(OpCode::SWAP1);
    ctx.push(OpCode::LT);

    let keep_push = ctx.push(OpCode::PUSH1);
    ctx.push(OpCode::JUMPI);

    ctx.push(OpCode::DUP1);
    push_bytes(ctx, &[0xff]);
    ctx.push(OpCode::SAR);
    push_bytes(ctx, &u256_to_be(&smax));
    ctx.push(OpCode::XOR);
    ctx.push(OpCode::SWAP1);
    ctx.push(OpCode::POP);

    let keep = ctx.push(OpCode::JUMPDEST);
    ctx.add_label_reference(keep_push, Label::Insn(keep));
}

fn emit_max_top_two(ctx: &mut Lower<OpCode>) {
    ctx.push(OpCode::DUP2);
    ctx.push(OpCode::DUP2);
    ctx.push(OpCode::LT);

    let keep_b_push = ctx.push(OpCode::PUSH1);
    ctx.push(OpCode::JUMPI);
    ctx.push(OpCode::SWAP1);

    let keep_b = ctx.push(OpCode::JUMPDEST);
    ctx.add_label_reference(keep_b_push, Label::Insn(keep_b));
    ctx.push(OpCode::POP);
}

/// Stores `value` to the backend slot at `slot`: always, or only while it
/// holds zero, for code that may run again after the slot is set.
pub(crate) fn init_slot(ctx: &mut Lower<OpCode>, slot: u8, value: u32, kind: DynSpInitKind) {
    let skip_init_push = (kind == DynSpInitKind::Checked).then(|| {
        push_bytes(ctx, &[slot]);
        ctx.push(OpCode::MLOAD);
        let skip_init_push = ctx.push(OpCode::PUSH1);
        ctx.push(OpCode::JUMPI);
        skip_init_push
    });

    push_bytes(ctx, &u32_to_be(value));
    push_bytes(ctx, &[slot]);
    ctx.push(OpCode::MSTORE);

    if let Some(skip_init_push) = skip_init_push {
        let skip_init = ctx.push(OpCode::JUMPDEST);
        ctx.add_label_reference(skip_init_push, Label::Insn(skip_init));
    }
}

/// Places the frame at `max(sp, free pointer)`. Where the module shares the
/// free pointer, the frame is allocated from it: storing the frame's top
/// there keeps every live frame below the free pointer, so the module's
/// allocations and scratch, which lie at or above it, never reach one. There
/// the free pointer is never below SP, so the frame starts at it: the section
/// entry starts it above the dynamic base, every SP is a frame top it was
/// raised to or the dynamic base, and nothing lowers it below a live frame.
pub(crate) fn enter_frame_initialized(
    ctx: &mut Lower<OpCode>,
    frame_layout: DynamicFrameLayout,
    shares_free_ptr: bool,
) {
    push_bytes(ctx, &[DYN_SP_SLOT]);
    ctx.push(OpCode::MLOAD);
    if !shares_free_ptr {
        ctx.push(OpCode::DUP1);
    }
    push_bytes(ctx, &[FREE_PTR_SLOT]);
    ctx.push(OpCode::MLOAD);
    if !shares_free_ptr {
        emit_max_top_two(ctx);
    }
    push_bytes(ctx, &u32_to_be(frame_layout.frame_bytes()));
    ctx.push(OpCode::ADD);

    // [caller_sp, new_sp]
    ctx.push(OpCode::DUP1);
    push_bytes(ctx, &[DYN_SP_SLOT]);
    ctx.push(OpCode::MSTORE);
    if shares_free_ptr {
        ctx.push(OpCode::DUP1);
        push_bytes(ctx, &[FREE_PTR_SLOT]);
        ctx.push(OpCode::MSTORE);
    }

    // Save the caller's SP in a hidden link slot at the top of the dynamic frame so
    // nested heap clamping cannot permanently shift the caller's local frame base.
    push_bytes(
        ctx,
        &u32_to_be(frame_layout.caller_link_sp_relative_bytes()),
    );
    ctx.push(OpCode::SWAP1);
    ctx.push(OpCode::SUB);
    ctx.push(OpCode::MSTORE);
}

/// Restores the caller's SP from the hidden link slot, so heap clamps inside
/// the callee cannot skew the caller's visible frame base on return. Where the
/// module shares the free pointer and it still holds the frame's end, nothing
/// was allocated above the frame, so the free pointer goes back to the
/// frame's base: `fp - (fp == sp) * frame_bytes`. The base is the free
/// pointer at entry, so this keeps every live frame below the free pointer
/// and returns it to its value before the call.
pub(crate) fn leave_frame(
    ctx: &mut Lower<OpCode>,
    frame_layout: DynamicFrameLayout,
    shares_free_ptr: bool,
) {
    push_bytes(
        ctx,
        &u32_to_be(frame_layout.caller_link_sp_relative_bytes()),
    );
    push_bytes(ctx, &[DYN_SP_SLOT]);
    ctx.push(OpCode::MLOAD);
    if shares_free_ptr {
        // [link_bytes, sp]
        push_bytes(ctx, &[FREE_PTR_SLOT]);
        ctx.push(OpCode::MLOAD);
        ctx.push(OpCode::DUP2);
        ctx.push(OpCode::DUP2);
        ctx.push(OpCode::EQ);
        push_bytes(ctx, &u32_to_be(frame_layout.frame_bytes()));
        ctx.push(OpCode::MUL);
        ctx.push(OpCode::SWAP1);
        ctx.push(OpCode::SUB);
        push_bytes(ctx, &[FREE_PTR_SLOT]);
        ctx.push(OpCode::MSTORE);
    }
    ctx.push(OpCode::SUB);
    ctx.push(OpCode::MLOAD);
    push_bytes(ctx, &[DYN_SP_SLOT]);
    ctx.push(OpCode::MSTORE);
}

pub(crate) fn dup_op(n: u8) -> OpCode {
    match n + 1 {
        1 => OpCode::DUP1,
        2 => OpCode::DUP2,
        3 => OpCode::DUP3,
        4 => OpCode::DUP4,
        5 => OpCode::DUP5,
        6 => OpCode::DUP6,
        7 => OpCode::DUP7,
        8 => OpCode::DUP8,
        9 => OpCode::DUP9,
        10 => OpCode::DUP10,
        11 => OpCode::DUP11,
        12 => OpCode::DUP12,
        13 => OpCode::DUP13,
        14 => OpCode::DUP14,
        15 => OpCode::DUP15,
        16 => OpCode::DUP16,
        _ => unreachable!(),
    }
}

pub(crate) fn swap_op(n: u8) -> OpCode {
    match n {
        1 => OpCode::SWAP1,
        2 => OpCode::SWAP2,
        3 => OpCode::SWAP3,
        4 => OpCode::SWAP4,
        5 => OpCode::SWAP5,
        6 => OpCode::SWAP6,
        7 => OpCode::SWAP7,
        8 => OpCode::SWAP8,
        9 => OpCode::SWAP9,
        10 => OpCode::SWAP10,
        11 => OpCode::SWAP11,
        12 => OpCode::SWAP12,
        13 => OpCode::SWAP13,
        14 => OpCode::SWAP14,
        15 => OpCode::SWAP15,
        16 => OpCode::SWAP16,
        _ => unreachable!(),
    }
}

pub(crate) fn push_op(bytes: usize) -> OpCode {
    match bytes {
        0 => OpCode::PUSH0,
        1 => OpCode::PUSH1,
        2 => OpCode::PUSH2,
        3 => OpCode::PUSH3,
        4 => OpCode::PUSH4,
        5 => OpCode::PUSH5,
        6 => OpCode::PUSH6,
        7 => OpCode::PUSH7,
        8 => OpCode::PUSH8,
        9 => OpCode::PUSH9,
        10 => OpCode::PUSH10,
        11 => OpCode::PUSH11,
        12 => OpCode::PUSH12,
        13 => OpCode::PUSH13,
        14 => OpCode::PUSH14,
        15 => OpCode::PUSH15,
        16 => OpCode::PUSH16,
        17 => OpCode::PUSH17,
        18 => OpCode::PUSH18,
        19 => OpCode::PUSH19,
        20 => OpCode::PUSH20,
        21 => OpCode::PUSH21,
        22 => OpCode::PUSH22,
        23 => OpCode::PUSH23,
        24 => OpCode::PUSH24,
        25 => OpCode::PUSH25,
        26 => OpCode::PUSH26,
        27 => OpCode::PUSH27,
        28 => OpCode::PUSH28,
        29 => OpCode::PUSH29,
        30 => OpCode::PUSH30,
        31 => OpCode::PUSH31,
        32 => OpCode::PUSH32,
        _ => unreachable!(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn push_imm(vcode: &mut VCode<OpCode>, block: BlockId, bytes: &[u8]) -> VCodeInst {
        let inst = vcode.add_inst_to_block(push_op(bytes.len()), None, block);
        if !bytes.is_empty() {
            vcode.inst_imm_bytes.insert((inst, bytes.into()));
        }
        inst
    }

    fn block_ops(vcode: &VCode<OpCode>, block: BlockId) -> Vec<u8> {
        vcode
            .block_insns(block)
            .map(|inst| vcode.insts[inst] as u8)
            .collect()
    }

    #[test]
    fn prune_revisits_a_rewritten_suffix_at_block_end() {
        for prefix in [0, 100] {
            let mut code = VCode::<OpCode>::default();
            let block = BlockId(0);
            for _ in 0..prefix {
                code.add_inst_to_block(OpCode::NOT, None, block);
            }
            // Each PUSH0 EQ becomes ISZERO. Three ISZEROs reduce to one.
            for _ in 0..9 {
                code.add_inst_to_block(OpCode::PUSH0, None, block);
                code.add_inst_to_block(OpCode::EQ, None, block);
            }
            prune_redundant_opcode_sequences(&mut code, &[block]);
            let once: Vec<_> = code.block_insns(block).collect();
            assert_eq!(once.len(), prefix + 1);
            assert!(matches!(code.insts[once[prefix]], OpCode::ISZERO));
            prune_redundant_opcode_sequences(&mut code, &[block]);
            assert_eq!(once, code.block_insns(block).collect::<Vec<_>>());
        }
    }

    #[test]
    fn revisiting_does_not_fold_symbolic_zero_or_remove_a_label_target() {
        let mut code = VCode::default();
        let b = BlockId(0);
        let push = code.add_inst_to_block(OpCode::PUSH0, None, b);
        code.add_inst_to_block(OpCode::EQ, None, b);
        code.add_inst_to_block(OpCode::PUSH0, None, b);
        code.add_inst_to_block(OpCode::EQ, None, b);
        let target = code.add_inst_to_block(OpCode::PUSH1, None, b);
        code.inst_imm_bytes.insert((target, vec![1].into()));
        code.add_inst_to_block(OpCode::AND, None, b);
        let label = code.labels.push(Label::Insn(target));
        code.fixups.insert((push, VCodeFixup::Label(label)));
        prune_redundant_opcode_sequences(&mut code, &[b]);
        assert_eq!(
            block_ops(&code, b),
            [
                OpCode::PUSH0,
                OpCode::EQ,
                OpCode::ISZERO,
                OpCode::PUSH1,
                OpCode::AND
            ]
            .map(|op| op as u8)
        );
    }

    #[test]
    fn prune_reorders_literal_mload_sub_to_drop_swap() {
        let mut vcode = VCode::<OpCode>::default();
        let block = BlockId(0);
        push_imm(&mut vcode, block, &[0x80]);
        vcode.add_inst_to_block(OpCode::MLOAD, None, block);
        push_imm(&mut vcode, block, &[0x40]);
        vcode.add_inst_to_block(OpCode::SWAP1, None, block);
        vcode.add_inst_to_block(OpCode::SUB, None, block);

        prune_redundant_opcode_sequences(&mut vcode, &[block]);

        let insts: Vec<_> = vcode.block_insns(block).collect();
        assert_eq!(
            block_ops(&vcode, block),
            vec![
                OpCode::PUSH1 as u8,
                OpCode::PUSH1 as u8,
                OpCode::MLOAD as u8,
                OpCode::SUB as u8
            ]
        );
        assert_eq!(
            push_immediate_u256(&vcode, insts[0]),
            Some(U256::from(0x40u8))
        );
        assert_eq!(
            push_immediate_u256(&vcode, insts[1]),
            Some(U256::from(0x80u8))
        );
    }

    #[test]
    fn prune_drops_noop_dup1_swap1_and_hoists_push_or_dup_past_pure_expr() {
        let mut vcode = VCode::<OpCode>::default();
        let block = BlockId(0);
        // `DUP1; SWAP1` -> `DUP1`
        vcode.add_inst_to_block(OpCode::DUP1, None, block);
        vcode.add_inst_to_block(OpCode::SWAP1, None, block);
        // `DUP6; PUSH1 1; AND; DUP5; SWAP1; BYTE` -> `DUP4; DUP7; PUSH1 1; AND; BYTE`
        vcode.add_inst_to_block(OpCode::DUP6, None, block);
        push_imm(&mut vcode, block, &[0x01]);
        vcode.add_inst_to_block(OpCode::AND, None, block);
        vcode.add_inst_to_block(OpCode::DUP5, None, block);
        vcode.add_inst_to_block(OpCode::SWAP1, None, block);
        vcode.add_inst_to_block(OpCode::BYTE, None, block);
        // `DUP2; PUSH1 4; SHR; PUSH1 0x0f; AND; PUSH1 0x77; SWAP1; ADD`
        // -> `PUSH1 0x77; DUP3; PUSH1 4; SHR; PUSH1 0x0f; AND; ADD`
        vcode.add_inst_to_block(OpCode::DUP2, None, block);
        push_imm(&mut vcode, block, &[0x04]);
        vcode.add_inst_to_block(OpCode::SHR, None, block);
        push_imm(&mut vcode, block, &[0x0f]);
        vcode.add_inst_to_block(OpCode::AND, None, block);
        push_imm(&mut vcode, block, &[0x77]);
        vcode.add_inst_to_block(OpCode::SWAP1, None, block);
        vcode.add_inst_to_block(OpCode::ADD, None, block);

        prune_redundant_opcode_sequences(&mut vcode, &[block]);

        assert_eq!(
            block_ops(&vcode, block),
            vec![
                OpCode::DUP1 as u8,
                OpCode::DUP4 as u8,
                OpCode::DUP7 as u8,
                OpCode::PUSH1 as u8,
                OpCode::AND as u8,
                OpCode::BYTE as u8,
                OpCode::PUSH1 as u8,
                OpCode::DUP3 as u8,
                OpCode::PUSH1 as u8,
                OpCode::SHR as u8,
                OpCode::PUSH1 as u8,
                OpCode::AND as u8,
                OpCode::ADD as u8,
            ]
        );
    }

    #[test]
    fn prune_hoist_respects_dup16_limit_and_pc() {
        // DUP16 inside the expression prevents hoisting below it.
        let mut vcode = VCode::<OpCode>::default();
        let block = BlockId(0);
        vcode.add_inst_to_block(OpCode::DUP16, None, block);
        push_imm(&mut vcode, block, &[0x01]);
        vcode.add_inst_to_block(OpCode::AND, None, block);
        vcode.add_inst_to_block(OpCode::DUP5, None, block);
        vcode.add_inst_to_block(OpCode::SWAP1, None, block);
        prune_redundant_opcode_sequences(&mut vcode, &[block]);
        assert_eq!(
            block_ops(&vcode, block),
            vec![
                OpCode::DUP16 as u8,
                OpCode::PUSH1 as u8,
                OpCode::AND as u8,
                OpCode::DUP5 as u8,
                OpCode::SWAP1 as u8,
            ]
        );

        // PC cannot be crossed by a hoisted PUSH.
        let mut vcode_pc = VCode::<OpCode>::default();
        vcode_pc.add_inst_to_block(OpCode::PC, None, block);
        push_imm(&mut vcode_pc, block, &[0x03]);
        vcode_pc.add_inst_to_block(OpCode::SWAP1, None, block);
        prune_redundant_opcode_sequences(&mut vcode_pc, &[block]);
        assert_eq!(
            block_ops(&vcode_pc, block),
            vec![OpCode::PC as u8, OpCode::PUSH1 as u8, OpCode::SWAP1 as u8]
        );

        // Abs16 jump table must not hoist before compress_rel8_jump_tables runs,
        // but hoists once post-jump-table pruning runs.
        let mut vcode_abs = VCode::<OpCode>::default();
        vcode_abs.add_inst_to_block(OpCode::DUP2, None, block);
        let jt = vcode_abs.add_inst_to_block(OpCode::PUSH32, None, block);
        vcode_abs.fixups.insert((
            jt,
            VCodeFixup::JumpTable(JumpTableFixup::Abs16(Default::default())),
        ));
        vcode_abs.add_inst_to_block(OpCode::SWAP1, None, block);
        prune_redundant_opcode_sequences(&mut vcode_abs, &[block]);
        assert_eq!(
            block_ops(&vcode_abs, block),
            vec![
                OpCode::DUP2 as u8,
                OpCode::PUSH32 as u8,
                OpCode::SWAP1 as u8,
            ]
        );
        prune_redundant_opcode_sequences_post_jump_tables(&mut vcode_abs, &[block]);
        assert_eq!(
            block_ops(&vcode_abs, block),
            vec![OpCode::PUSH32 as u8, OpCode::DUP3 as u8]
        );
    }

    #[test]
    fn prune_discarded_copy_updates_outer_reads_only_on_success() {
        use OpCode::*;
        let block = BlockId(0);
        for op in [DUP1, DUP2, DUP3, ADD, SWAP1, JUMPDEST, JUMP, JUMPI, PC, GAS] {
            let mut code = VCode::default();
            // After BYTE one result is above the word to be discarded.
            for step in [DUP2, SWAP1, BYTE, DUP4, ADD, op, ADD, POP, POP] {
                code.add_inst_to_block(step, None, block);
            }
            let before = block_ops(&code, block);
            prune_redundant_opcode_sequences(&mut code, &[block]);
            if matches!(op, DUP1 | DUP3) {
                let next = if matches!(op, DUP1) { DUP1 } else { DUP2 };
                assert_eq!(
                    block_ops(&code, block),
                    [BYTE, DUP3, ADD, next, ADD, POP].map(|v| v as u8)
                );
            } else {
                assert_eq!(block_ops(&code, block), before);
            }
        }
    }

    #[test]
    fn prune_discarded_copy_still_simplifies_the_inner_expression() {
        use OpCode::*;
        let b = BlockId(0);
        let mut code = VCode::default();
        for op in [DUP2, SWAP1, ADD, PUSH0, EQ, POP, POP] {
            code.add_inst_to_block(op, None, b);
        }
        prune_redundant_opcode_sequences(&mut code, &[b]);
        assert_eq!(block_ops(&code, b), [ADD, ISZERO, POP].map(|op| op as u8));
    }

    #[test]
    fn prune_discarded_copy_respects_search_window() {
        use OpCode::*;
        let b = BlockId(0);
        for extra in 0..=1 {
            let mut code = VCode::default();
            for op in [DUP2, SWAP1, ADD, DUP16, ADD] {
                code.add_inst_to_block(op, None, b);
            }
            // Three instructions above, then a string of NOTs and two POPs.
            for _ in 0..MAX_STACK_PEEPHOLE_WINDOW - 5 + extra {
                code.add_inst_to_block(NOT, None, b);
            }
            code.add_inst_to_block(POP, None, b);
            code.add_inst_to_block(POP, None, b);
            let before = block_ops(&code, b);
            prune_redundant_opcode_sequences(&mut code, &[b]);
            if extra == 0 {
                let mut expected = before[2..before.len() - 1].to_vec();
                expected[1] = DUP15 as u8;
                assert_eq!(block_ops(&code, b), expected);
            } else {
                assert_eq!(block_ops(&code, b), before);
            }
        }
    }

    #[test]
    fn prune_discarded_copy_keeps_targeted_instructions() {
        use OpCode::*;
        let b = BlockId(0);
        for target in 0..5 {
            let mut code = VCode::default();
            let insts = [DUP2, SWAP1, BYTE, POP, POP].map(|op| code.add_inst_to_block(op, None, b));
            let label = code.labels.push(Label::Insn(insts[target]));
            let push = code.add_inst_to_block(PUSH0, None, b);
            code.fixups.insert((push, VCodeFixup::Label(label)));
            let before = block_ops(&code, b);
            prune_redundant_opcode_sequences(&mut code, &[b]);
            assert_eq!(block_ops(&code, b), before);
        }
    }

    #[test]
    fn prune_reverses_comparison_after_literal_and_two_swaps() {
        use OpCode::*;
        let b = BlockId(0);
        for (op, reversed) in [(GT, LT), (LT, GT), (SGT, SLT), (SLT, SGT), (EQ, EQ)] {
            let mut code = VCode::default();
            let literal = push_imm(&mut code, b, &[0x12, 0x34]);
            let swap = code.add_inst_to_block(SWAP1, None, b);
            code.add_inst_to_block(SWAP2, None, b);
            let cmp = code.add_inst_to_block(op, None, b);
            prune_redundant_opcode_sequences(&mut code, &[b]);
            assert_eq!(
                code.block_insns(b).collect::<Vec<_>>(),
                [swap, literal, cmp]
            );
            assert_eq!(code.insts[cmp] as u8, reversed as u8);
        }
    }

    #[test]
    fn prune_folds_unsigned_one_greater_than_to_iszero() {
        use OpCode::*;
        let b = BlockId(0);
        let ops = |ops: &[OpCode]| ops.iter().map(|&op| op as u8).collect::<Vec<_>>();
        for (literal, tail, expected) in [
            (1, &[GT][..], &[ISZERO][..]),
            // x < 1 with the literal below x: the reversal exposes the fold.
            (1, &[SWAP1, SWAP2, LT], &[SWAP1, ISZERO]),
            (2, &[GT], &[PUSH1, GT]),
            // 1 < x is not a zero test, and signed 1 > x holds for negative x.
            (1, &[LT], &[PUSH1, LT]),
            (1, &[SGT], &[PUSH1, SGT]),
        ] {
            let mut code = VCode::default();
            push_imm(&mut code, b, &[literal]);
            for &op in tail {
                code.add_inst_to_block(op, None, b);
            }
            prune_redundant_opcode_sequences(&mut code, &[b]);
            assert_eq!(block_ops(&code, b), ops(expected));
        }
    }

    #[test]
    fn prune_keeps_labeled_one_greater_than() {
        let b = BlockId(0);
        for labeled in 0..2 {
            let mut code = VCode::default();
            let push = push_imm(&mut code, b, &[1]);
            let gt = code.add_inst_to_block(OpCode::GT, None, b);
            let label = code.labels.push(Label::Insn([push, gt][labeled]));
            let target = code.add_inst_to_block(OpCode::PUSH0, None, b);
            code.fixups.insert((target, VCodeFixup::Label(label)));
            let before = block_ops(&code, b);
            prune_redundant_opcode_sequences(&mut code, &[b]);
            assert_eq!(block_ops(&code, b), before);
        }
    }

    #[test]
    fn prune_keeps_labeled_comparisons_relocations_and_subtraction() {
        use OpCode::*;
        let b = BlockId(0);
        for case in 0..6 {
            let mut code = VCode::default();
            let op = if case == 5 { SUB } else { GT };
            let insts = [PUSH0, SWAP1, SWAP2, op].map(|op| code.add_inst_to_block(op, None, b));
            if case < 4 {
                let label = code.labels.push(Label::Insn(insts[case]));
                let push = code.add_inst_to_block(PUSH0, None, b);
                code.fixups.insert((push, VCodeFixup::Label(label)));
            } else if case == 4 {
                let label = code.labels.push(Label::Block(b));
                code.fixups.insert((insts[0], VCodeFixup::Label(label)));
            }
            let before = block_ops(&code, b);
            prune_redundant_opcode_sequences(&mut code, &[b]);
            assert_eq!(block_ops(&code, b), before);
        }
    }

    #[test]
    fn prune_swap2_can_move_both_copies_of_a_literal() {
        use OpCode::*;
        let b = BlockId(0);
        for shifted in [false, true] {
            for depth in [14, 15] {
                let mut code = VCode::default();
                let read = code.add_inst_to_block(dup_op(depth - 1), None, b);
                let mask = push_imm(&mut code, b, &[1]);
                let and = code.add_inst_to_block(AND, None, b);
                let mut literal = vec![push_imm(&mut code, b, &[42, 62])];
                if shifted {
                    literal.push(push_imm(&mut code, b, &[240]));
                    literal.push(code.add_inst_to_block(SHL, None, b));
                }
                literal.push(code.add_inst_to_block(DUP1, None, b));
                code.add_inst_to_block(SWAP2, None, b);
                let before = block_ops(&code, b);
                prune_redundant_opcode_sequences(&mut code, &[b]);
                if depth == 15 {
                    assert_eq!(block_ops(&code, b), before);
                } else {
                    literal.extend([read, mask, and]);
                    assert_eq!(code.block_insns(b).collect::<Vec<_>>(), literal);
                    assert_eq!(code.insts[read] as u8, DUP16 as u8);
                }
            }
        }
    }

    #[test]
    fn prune_swap2_keeps_duplicate_of_a_relocation() {
        use OpCode::*;
        let b = BlockId(0);
        let mut code = VCode::default();
        code.add_inst_to_block(DUP2, None, b);
        let push = code.add_inst_to_block(PUSH0, None, b);
        let label = code.labels.push(Label::Block(b));
        code.fixups.insert((push, VCodeFixup::Label(label)));
        code.add_inst_to_block(DUP1, None, b);
        code.add_inst_to_block(SWAP2, None, b);
        let before = block_ops(&code, b);
        prune_redundant_opcode_sequences(&mut code, &[b]);
        assert_eq!(block_ops(&code, b), before);
    }

    #[test]
    fn prune_swap2_hoists_copy_literals_across_hash_and_stores() {
        use OpCode::*;
        let mut code = VCode::<OpCode>::default();
        let block = BlockId(0);
        // Compute a sibling offset. The hash reads the first store and the
        // second store writes the computed node before the copy.
        let mut expr = Vec::new();
        for op in [
            DUP11, DUP2, PUSH1, SHR, DUP1, DUP14, OR, PUSH1, MSTORE, PUSH1, AND, BYTE, PUSH1,
            PUSH0, KECCAK256, DUP2, MSTORE, PUSH1, SUB,
        ] {
            expr.push(match op {
                PUSH1 => push_imm(&mut code, block, &[1]),
                _ => code.add_inst_to_block(op, None, block),
            });
        }
        let offset = push_imm(&mut code, block, &[1, 0x60]);
        let size = push_imm(&mut code, block, &[18]);
        code.add_inst_to_block(SWAP2, None, block);
        let copy = code.add_inst_to_block(CALLDATACOPY, None, block);
        prune_redundant_opcode_sequences(&mut code, &[block]);

        let mut expected = vec![size, offset];
        expected.extend_from_slice(&expr);
        expected.push(copy);
        assert_eq!(code.block_insns(block).collect::<Vec<_>>(), expected);
        // Only DUPs reaching below the expression need adjustment.
        assert_eq!(code.insts[expr[0]] as u8, DUP13 as u8);
        assert_eq!(code.insts[expr[1]] as u8, DUP4 as u8);
        assert_eq!(code.insts[expr[4]] as u8, DUP1 as u8);
        assert_eq!(code.insts[expr[5]] as u8, DUP16 as u8);
        assert_eq!(code.insts[expr[15]] as u8, DUP2 as u8);
    }

    #[test]
    fn prune_swap2_hoists_an_incoming_copy_source_at_the_same_depth() {
        use OpCode::*;
        let block = BlockId(0);
        for depth in 1..=16 {
            let mut code = VCode::<OpCode>::default();
            let input = code.add_inst_to_block(DUP14, None, block);
            let off = push_imm(&mut code, block, &[104]);
            let dest = code.add_inst_to_block(SUB, None, block);
            let src = code.add_inst_to_block(dup_op(depth - 1), None, block);
            let len = push_imm(&mut code, block, &[20]);
            let swap = code.add_inst_to_block(SWAP2, None, block);
            let copy = code.add_inst_to_block(CALLDATACOPY, None, block);
            prune_redundant_opcode_sequences(&mut code, &[block]);
            let after = code.block_insns(block).collect::<Vec<_>>();
            if depth == 1 {
                // The source is the computed destination itself.
                assert_eq!(after, [input, off, dest, src, len, swap, copy]);
                assert_eq!(code.insts[input] as u8, DUP14 as u8);
            } else {
                assert_eq!(after, [len, src, input, off, dest, copy]);
                assert_eq!(code.insts[input] as u8, DUP16 as u8);
            }
            assert_eq!(code.insts[src] as u8, dup_op(depth - 1) as u8);
        }
    }

    #[test]
    fn prune_swap2_rejects_unsafe_windows_without_changing_dups() {
        use OpCode::*;
        let block = BlockId(0);
        for op in [DUP15, DUP16, PC, GAS, MSIZE, JUMPDEST, SLOAD, ADD] {
            let mut code = VCode::<OpCode>::default();
            code.add_inst_to_block(op, None, block);
            code.add_inst_to_block(DUP4, None, block);
            code.add_inst_to_block(ADD, None, block);
            push_imm(&mut code, block, &[1]);
            push_imm(&mut code, block, &[2]);
            code.add_inst_to_block(SWAP2, None, block);
            let before = block_ops(&code, block);
            prune_redundant_opcode_sequences(&mut code, &[block]);
            assert_eq!(block_ops(&code, block), before);
        }
    }

    #[test]
    fn prune_swap_hoist_limits_expression_length() {
        for (len, pair, hoisted) in [
            (16, false, true),
            (17, false, false),
            (24, true, true),
            (25, true, false),
        ] {
            let mut code = VCode::<OpCode>::default();
            let block = BlockId(0);
            code.add_inst_to_block(OpCode::DUP1, None, block);
            for _ in 1..len {
                code.add_inst_to_block(OpCode::NOT, None, block);
            }
            if pair {
                push_imm(&mut code, block, &[]);
            }
            push_imm(&mut code, block, &[2]);
            let swap = if pair { OpCode::SWAP2 } else { OpCode::SWAP1 };
            let last = code.add_inst_to_block(swap, None, block);
            prune_redundant_opcode_sequences(&mut code, &[block]);
            assert_eq!(code.block_insns(block).last() != Some(last), hoisted);
        }
    }

    #[test]
    fn prune_swap1_still_stops_at_keccak() {
        let mut code = VCode::<OpCode>::default();
        let block = BlockId(0);
        push_imm(&mut code, block, &[32]);
        push_imm(&mut code, block, &[]);
        code.add_inst_to_block(OpCode::KECCAK256, None, block);
        push_imm(&mut code, block, &[1]);
        code.add_inst_to_block(OpCode::SWAP1, None, block);
        let before = block_ops(&code, block);
        prune_redundant_opcode_sequences(&mut code, &[block]);
        assert_eq!(block_ops(&code, block), before);
    }

    #[test]
    fn prune_swap2_rejects_symbolic_push_zero() {
        use crate::machinst::vcode::{SymFixup, SymFixupKind};
        use sonatina_ir::inst::data::SymbolRef;
        let block = BlockId(0);
        for target in 0..3 {
            let mut code = VCode::<OpCode>::default();
            let site = [0, 1, 2].map(|_| push_imm(&mut code, block, &[]));
            code.fixups.insert((
                site[target],
                VCodeFixup::Sym(SymFixup {
                    kind: SymFixupKind::Addr,
                    sym: SymbolRef::CurrentSection,
                }),
            ));
            code.add_inst_to_block(OpCode::SWAP2, None, block);
            let before = block_ops(&code, block);
            prune_redundant_opcode_sequences(&mut code, &[block]);
            assert_eq!(block_ops(&code, block), before);
        }
    }

    #[test]
    fn prune_swap2_respects_labels_and_fixups() {
        use OpCode::*;
        let block = BlockId(0);
        for target in 0..4 {
            let mut code = VCode::<OpCode>::default();
            let expr = code.add_inst_to_block(DUP1, None, block);
            let a = push_imm(&mut code, block, &[1]);
            let b = push_imm(&mut code, block, &[]);
            let swap = code.add_inst_to_block(SWAP2, None, block);
            let label = code.labels.push(Label::Insn([expr, a, b, swap][target]));
            let reference = code.add_inst_to_block(PUSH2, None, BlockId(1));
            code.fixups.insert((reference, VCodeFixup::Label(label)));
            let before = block_ops(&code, block);
            prune_redundant_opcode_sequences(&mut code, &[block]);
            assert_eq!(block_ops(&code, block), before);
        }
        let mut code = VCode::<OpCode>::default();
        code.add_inst_to_block(DUP1, None, block);
        let table = code.add_inst_to_block(PUSH32, None, block);
        code.fixups.insert((
            table,
            VCodeFixup::JumpTable(JumpTableFixup::Abs16(Default::default())),
        ));
        push_imm(&mut code, block, &[2]);
        code.add_inst_to_block(SWAP2, None, block);
        let before = block_ops(&code, block);
        prune_redundant_opcode_sequences_post_jump_tables(&mut code, &[block]);
        assert_eq!(block_ops(&code, block), before);
    }

    #[test]
    fn prune_hoists_dup_past_mstore_window() {
        let mut vcode = VCode::<OpCode>::default();
        let block = BlockId(0);
        // `DUP8; PUSH1 1; SHR; DUP1; DUP12; OR; PUSH1 8; MSTORE; PUSH1 1; AND; DUP4; SWAP1; BYTE`
        vcode.add_inst_to_block(OpCode::DUP8, None, block);
        push_imm(&mut vcode, block, &[0x01]);
        vcode.add_inst_to_block(OpCode::SHR, None, block);
        vcode.add_inst_to_block(OpCode::DUP1, None, block);
        vcode.add_inst_to_block(OpCode::DUP12, None, block);
        vcode.add_inst_to_block(OpCode::OR, None, block);
        push_imm(&mut vcode, block, &[0x08]);
        vcode.add_inst_to_block(OpCode::MSTORE, None, block);
        push_imm(&mut vcode, block, &[0x01]);
        vcode.add_inst_to_block(OpCode::AND, None, block);
        vcode.add_inst_to_block(OpCode::DUP4, None, block);
        vcode.add_inst_to_block(OpCode::SWAP1, None, block);
        vcode.add_inst_to_block(OpCode::BYTE, None, block);

        prune_redundant_opcode_sequences(&mut vcode, &[block]);

        assert_eq!(
            block_ops(&vcode, block),
            vec![
                OpCode::DUP3 as u8,
                OpCode::DUP9 as u8,
                OpCode::PUSH1 as u8,
                OpCode::SHR as u8,
                OpCode::DUP1 as u8,
                OpCode::DUP13 as u8,
                OpCode::OR as u8,
                OpCode::PUSH1 as u8,
                OpCode::MSTORE as u8,
                OpCode::PUSH1 as u8,
                OpCode::AND as u8,
                OpCode::BYTE as u8,
            ]
        );
    }
}
