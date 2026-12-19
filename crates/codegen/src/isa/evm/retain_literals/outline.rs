//! Outline identical fallthrough ladders within a region using a retained
//! jump table. Scan has already ruled out side entries, fixups in
//! the steps and branches out of the region.
use super::{Code, Edits, EntrySlot, Site, is_dup, relative};
use crate::{
    isa::evm::{
        OpCode, RunsTarget,
        emit::dup_op,
        late_block_merge::{create_inst, inst_estimated_size, opcode_stack_summary},
    },
    machinst::{
        lower::LoweredFunction,
        vcode::{JumpTableFixup, Label, VCodeFixup, VCodeInst},
    },
};
use rustc_hash::FxHashSet;
use sonatina_ir::BlockId;

struct Call {
    start: usize,
    pc: usize,
    continuation: usize,
}

impl Call {
    // Exclude the final JUMPDEST. It remains at the call site as the return PC.
    fn body(&self) -> std::ops::Range<usize> {
        self.pc + 3..self.continuation
    }
}

struct Outline {
    calls: Vec<Call>,
    lift: Vec<VCodeInst>,
    bytes: usize,
}

fn plan_outline(code: &Code, sites: &[Site], lanes: usize) -> Option<Outline> {
    use OpCode::*;
    let mut calls: Vec<Call> = Vec::new();
    let mut lift = Vec::new();
    let mut start = 0;
    let mut height = 0u16;
    let mut pc = None;
    let mut remaining = 0;
    let mut consuming = false;
    for (idx, &(_, inst)) in sites.iter().enumerate() {
        let op = code.insts[inst];
        if consuming && height == 0 {
            consuming = false;
            start = idx;
        }
        if matches!(op, PC) {
            // The caller keeps one result above the return address. The only
            // other live local here must be the relative offset.
            if consuming
                || height != 2
                || pc.is_some()
                || !matches!(code.insts[sites[idx - 1].1], BYTE)
            {
                return None;
            }
            pc = Some(idx);
            remaining = lanes;
        }
        if matches!(op, JUMPDEST) {
            remaining = remaining.checked_sub(1)?;
            if remaining == 0 {
                let call = Call {
                    start,
                    pc: pc.take()?,
                    continuation: idx,
                };
                if !matches!(code.insts[sites[call.pc + 3].1], JUMPDEST) {
                    return None;
                }
                if let Some(first) = calls.first() {
                    let a = &sites[first.body()];
                    let b = &sites[call.body()];
                    if a.len() != b.len()
                        || !a.iter().zip(b).all(|(&(_, x), &(_, y))| {
                            code.insts[x] as u8 == code.insts[y] as u8
                                && code.inst_imm_bytes.get(x).map(|(_, bytes)| bytes)
                                    == code.inst_imm_bytes.get(y).map(|(_, bytes)| bytes)
                        })
                    {
                        return None;
                    }
                }
                calls.push(call);
                consuming = true;
            }
        }
        // Place a return address below the locals. Raise only reads of
        // pre-existing words. Never move the return address into a SWAP.
        let summary = opcode_stack_summary(op);
        if !consuming && summary.min_before > height {
            if !is_dup(op) || matches!(op, DUP16) {
                return None;
            }
            lift.push(inst);
        }
        height = height.checked_add_signed(summary.delta)?;
    }
    if calls.len() < 2 || pc.is_some() {
        return None;
    }
    let bytes = sites[calls[0].body()]
        .iter()
        .map(|&(_, i)| inst_estimated_size(code, i))
        .sum();
    Some(Outline { calls, lift, bytes })
}

pub(super) fn outline(
    code: &mut Code,
    sites: &[Site],
    table: VCodeInst,
    runs: RunsTarget,
    edits: &mut Edits,
    removed: &mut FxHashSet<VCodeInst>,
    slot: &mut Option<EntrySlot<'_>>,
) {
    use OpCode::*;
    // Even a full one-byte displacement range cannot save more than
    // 255 bytes per call. Skip matching entirely for speed-oriented builds.
    if !runs.pays(-10, -255) {
        return;
    }
    let Some(JumpTableFixup::Rel8 { labels, .. }) = relative(code, table) else {
        return;
    };
    if labels.len() > 32
        || code
            .inst_imm_bytes
            .get(table)
            .is_none_or(|(_, bytes)| bytes.len() != 32)
    {
        return;
    }
    let Some(plan) = plan_outline(code, sites, labels.len()) else {
        return;
    };
    let first = &plan.calls[0];
    let base = labels[0];
    let placement = slot
        .as_ref()
        .and_then(|slot| entry_slot(slot.entry, plan.bytes + 3));
    let direct = placement.is_some();
    let count = plan.calls.len() as i64;
    // Return address, SWAP1 JUMP and a JUMPDEST cost 15 gas. A direct
    // dispatch removes PC and ADD (-5). A relative one replaces PC with
    // PUSH2 (+1). All sites execute once per region entry.
    let (gas, extra) = if direct { (10, 1) } else { (16, 5) };
    let saved = (count - 1) * plan.bytes as i64 - extra * count - 3;
    if !runs.pays(-gas * count, -saved) {
        return;
    }
    for i in plan.lift {
        code.insts[i] = dup_op(code.insts[i] as u8 - DUP1 as u8 + 1);
    }
    if let Some((block, pc)) = placement {
        let slot = slot.take().unwrap();
        if code.record_lowering {
            for call in &plan.calls {
                for &(b, i) in &sites[call.body()] {
                    if matches!(code.insts[i], JUMPDEST) {
                        slot.direct.moved.push((slot.caller, b));
                    }
                }
            }
        }
        place_at_entry(slot, block, pc, code, table, &sites[first.body()]);
    } else {
        let first_step = sites[first.body().start].1;
        // Use the first step as the table origin, so label relaxation at any
        // dispatch site cannot change a lane's displacement. The last lane
        // skips all steps and jumps straight to the shared return.
        let exit = create_inst(code, JUMPDEST);
        let exit_label = code.labels.push(Label::Insn(exit));
        let (_, VCodeFixup::JumpTable(JumpTableFixup::Rel8 { pc_inst, labels })) =
            code.fixups.get_mut(table).unwrap()
        else {
            unreachable!()
        };
        *pc_inst = first_step;
        *labels.last_mut().unwrap() = exit_label;
        let (block, last) = sites[first.continuation - 1];
        edits.entry((block, last, false)).or_default().extend([
            exit,
            create_inst(code, SWAP1),
            create_inst(code, JUMP),
        ]);
    }
    for (idx, call) in plan.calls.iter().enumerate() {
        let (block, begin) = sites[call.start];
        let ret = create_inst(code, PUSH0);
        let label = code.labels.push(Label::Block(sites[call.continuation].0));
        code.fixups.insert((ret, VCodeFixup::Label(label)));
        edits.entry((block, begin, true)).or_default().push(ret);
        let pc = sites[call.pc].1;
        if direct {
            removed.extend([pc, sites[call.pc + 1].1]);
        } else {
            code.insts[pc] = PUSH0;
            code.fixups.insert((pc, VCodeFixup::Label(base)));
        }
        if code.record_lowering && !direct && idx != 0 {
            for (&(old, i), &(new, _)) in sites[call.body()].iter().zip(&sites[first.body()]) {
                if matches!(code.insts[i], JUMPDEST) {
                    code.record_redirect(Label::Block(old), Label::Block(new));
                }
            }
        }
        if direct || idx != 0 {
            removed.extend(sites[call.body()].iter().map(|&(_, i)| i));
        }
    }
}

// The linker lays out the section entry at byte zero. A helper immediately
// after a terminating block costs nothing on the entry path. Require a
// fixed-width prefix: every relocation in it must point at the very next
// block and still fit PUSH1 after the insertion. In particular, never split
// an existing relative table or guess how a symbol reference will relax.
fn entry_slot(entry: &LoweredFunction<OpCode>, size: usize) -> Option<(BlockId, usize)> {
    let code = &entry.vcode;
    let mut pc = 0;
    let mut target = None;
    for (idx, &block) in entry.block_order.iter().enumerate() {
        for i in code.block_insns(block) {
            pc += match code.fixups.get(i) {
                None => inst_estimated_size(code, i),
                Some((_, VCodeFixup::Label(l))) => {
                    let Label::Block(b) = code.labels[*l] else {
                        return None;
                    };
                    if target.replace(b).is_some_and(|prior| prior != b) {
                        return None;
                    }
                    2
                }
                _ => return None,
            };
            if pc + size > u8::MAX as usize {
                return None;
            }
        }
        let last = code.block_insns(block).last()?;
        if matches!(
            code.insts[last],
            OpCode::REVERT | OpCode::RETURN | OpCode::STOP | OpCode::INVALID | OpCode::SELFDESTRUCT
        ) {
            if target.is_some() && target.as_ref() != entry.block_order.get(idx + 1) {
                return None;
            }
            return Some((block, pc));
        }
    }
    None
}

fn place_at_entry(
    slot: EntrySlot<'_>,
    block: BlockId,
    mut pc: usize,
    code: &mut Code,
    table: VCodeInst,
    body: &[Site],
) {
    // Steps are fixup-free and every JUMPDEST is a table lane, in order.
    // Use synthetic instructions, never IR references from another function.
    let dest = &mut slot.entry.vcode;
    for &(_, i) in body {
        let op = code.insts[i];
        let new = dest.add_inst_to_block(op, None, block);
        if matches!(op, OpCode::JUMPDEST) {
            slot.direct.targets.push((new, pc as u8));
        }
        if let Some((_, imm)) = code.inst_imm_bytes.get(i) {
            dest.inst_imm_bytes.insert((new, imm.clone()));
        }
        pc += inst_estimated_size(code, i);
    }
    let exit = dest.add_inst_to_block(OpCode::JUMPDEST, None, block);
    slot.direct.targets.push((exit, pc as u8));
    for op in [OpCode::SWAP1, OpCode::JUMP] {
        dest.add_inst_to_block(op, None, block);
    }
    code.fixups.remove(table);
    let bytes = &mut code.inst_imm_bytes.get_mut(table).unwrap().1;
    bytes.fill(0);
    for (lane, &(_, offset)) in slot.direct.targets.iter().enumerate() {
        bytes[lane] = offset;
    }
}
