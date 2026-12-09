//! The payload of an `evm_return` or `evm_revert` at a literal address: the
//! writes just before it that produce the bytes it returns, which nothing
//! else reads (`docs/memory.md`, E2). The verifier exempts them from the fixed
//! region of a module that declares no limit, and the backend reserves no
//! memory for them.

use rustc_hash::FxHashSet;

use crate::{
    AccessKind, AccessLoc, Function, Immediate, InstDowncast, InstId, MemoryAccess, ValueId,
    inst::evm::{EvmReturn, EvmRevert},
    isa::evm::space::MEMORY,
};

/// A terminal `evm_return`/`evm_revert` of `[start, start + len)` with a dynamic `len`,
/// whose payload is produced entirely by the immediately preceding instruction: a
/// single memory write of the same range, e.g. `evm_code_copy 0 off len` before
/// `evm_return 0 len`. Nothing executes between the write and the terminal, so the
/// write needs no layout reservation; the only value live across it is `len`.
pub struct DynamicTerminalPayload {
    pub write: InstId,
    pub start: u32,
    pub len: ValueId,
}

fn immediate_u32(imm: Immediate) -> Option<u32> {
    u32::try_from(imm.to_nonnegative_usize()?).ok()
}

fn value_imm_u32(function: &Function, value: ValueId) -> Option<u32> {
    immediate_u32(function.dfg.value_imm(value)?)
}

/// The address and length operands of the `evm_return` or `evm_revert` `inst`.
fn terminal_operands(function: &Function, inst: InstId) -> Option<(ValueId, ValueId)> {
    let is = function.inst_set();
    let data = function.dfg.inst(inst);
    match <&EvmReturn as InstDowncast>::downcast(is, data) {
        Some(ret) => Some((*ret.addr(), *ret.len())),
        None => {
            let revert = <&EvmRevert as InstDowncast>::downcast(is, data)?;
            Some((*revert.addr(), *revert.len()))
        }
    }
}

/// Recognizes a [`DynamicTerminalPayload`] ending at `terminal`. Works on both the
/// source and the machine instruction sets.
pub fn dynamic_terminal_payload(
    function: &Function,
    terminal: InstId,
) -> Option<DynamicTerminalPayload> {
    let (addr, len) = terminal_operands(function, terminal)?;
    let start = value_imm_u32(function, addr)?;
    if function.dfg.value_is_imm(len) {
        return None;
    }
    let write = function.layout.prev_inst_of(terminal)?;
    let effects = function.dfg.effects(write);
    let mut memory_accesses = effects
        .accesses
        .iter()
        .filter(|access| access.space == MEMORY);
    let access = memory_accesses.next()?;
    let covers = memory_accesses.next().is_none()
        && access.kind == AccessKind::Write
        && matches!(access.loc, AccessLoc::LinearRange { addr: write_addr, len: write_len }
            if write_len == len && value_imm_u32(function, write_addr) == Some(start));
    covers.then_some(DynamicTerminalPayload { write, start, len })
}

/// The byte range of a memory access at an immediate address with an
/// immediate length.
fn immediate_memory_access_range(function: &Function, access: &MemoryAccess) -> Option<(u32, u32)> {
    let (start, len) = match &access.loc {
        AccessLoc::LinearExact { addr, bytes, .. } => (value_imm_u32(function, *addr)?, *bytes),
        AccessLoc::LinearExactImm { addr, bytes, .. } => (immediate_u32(*addr)?, *bytes),
        AccessLoc::LinearRange { addr, len } => (
            value_imm_u32(function, *addr)?,
            value_imm_u32(function, *len)?,
        ),
        AccessLoc::WholeSpace | AccessLoc::Unknown | AccessLoc::KeyedExact { .. } => return None,
    };
    Some((start, start.checked_add(len)?))
}

fn ranges_cover(range_start: u32, range_end: u32, ranges: &mut [(u32, u32)]) -> bool {
    if range_start == range_end {
        return true;
    }

    ranges.sort_unstable();
    let mut covered_until = range_start;
    for &(start, end) in ranges.iter() {
        if end <= covered_until {
            continue;
        }
        if covered_until < start {
            return false;
        }
        covered_until = end;
        if range_end <= covered_until {
            return true;
        }
    }
    false
}

/// The instructions that write the payload of the `evm_return` or
/// `evm_revert` ending their block, with the terminator itself. A payload of
/// dynamic length is the one write just before the terminator. A payload of
/// constant length is the block's last effectful instructions, each writing
/// only memory at immediate ranges inside it, which together cover it.
pub fn terminal_payload_insts(function: &Function) -> FxHashSet<InstId> {
    let mut out = FxHashSet::default();
    for block in function.layout.iter_block() {
        let insts: Vec<_> = function.layout.iter_inst(block).collect();
        let Some(&terminal) = insts.last() else {
            continue;
        };
        if let Some(payload) = dynamic_terminal_payload(function, terminal) {
            out.extend([payload.write, terminal]);
            continue;
        }
        let Some((payload_start, payload_end)) =
            terminal_operands(function, terminal).and_then(|(addr, len)| {
                let start = value_imm_u32(function, addr)?;
                Some((start, start.checked_add(value_imm_u32(function, len)?)?))
            })
        else {
            continue;
        };

        let mut suffix_insts = vec![terminal];
        let mut write_ranges = Vec::new();
        for &inst in insts.iter().rev().skip(1) {
            let effects = function.dfg.effects(inst);
            if effects.accesses.is_empty() && effects.other.is_empty() {
                continue;
            }
            let inst_write_ranges: Option<Vec<_>> = effects
                .accesses
                .iter()
                .map(|access| {
                    (access.space == MEMORY && access.kind == AccessKind::Write)
                        .then(|| immediate_memory_access_range(function, access))
                        .flatten()
                        .filter(|&(start, end)| payload_start <= start && end <= payload_end)
                })
                .collect();
            let Some(inst_write_ranges) = inst_write_ranges.filter(|_| effects.other.is_empty())
            else {
                break;
            };
            suffix_insts.push(inst);
            write_ranges.extend(inst_write_ranges);
        }

        if ranges_cover(payload_start, payload_end, &mut write_ranges) {
            out.extend(suffix_insts);
        }
    }
    out
}
