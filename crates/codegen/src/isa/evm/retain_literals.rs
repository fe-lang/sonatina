//! Retain frequently pushed literals across consecutive fallthrough switches.
//!
//! Work after relative-table compression. Each switch has a straight-line
//! prefix and a ladder of independently reachable, stack-neutral steps.
//! Keep the cache below the operands produced inside the region. Deeper
//! inputs may be read with DUP but never consumed or exchanged.
use rustc_hash::{FxHashMap, FxHashSet};
use sonatina_ir::{BlockId, module::FuncRef};

use super::{
    EvmBackend, EvmPreparedSection, OpCode, RunsTarget,
    emit::dup_op,
    late_block_merge::{
        create_inst, is_non_fallthrough_terminal, opcode_stack_summary, replace_block_insts,
    },
};
use crate::{
    machinst::{
        lower::{LoweredFunction, SectionCodeUnit},
        vcode::{JumpTableFixup, Label, VCode, VCodeFixup, VCodeInst},
    },
    module_analysis::CallGraphSchedule,
};

// At most three literals and one packed jump table.
const LIMIT: usize = 4;

type Code = VCode<OpCode>;
type Site = (BlockId, VCodeInst);

// The default speed preset should keep its gas cost. With no explicit runs
// target, consider this trade only when the emitted code alone already
// exceeds the runtime budget, before resorting to size-only lowering.
fn budget(
    backend: &EvmBackend,
    funcs: &[(FuncRef, LoweredFunction<OpCode>)],
) -> Option<RunsTarget> {
    if let Some(policy) = backend.cost_policy() {
        return (!policy.target_runs.is_max_runtime()).then_some(policy.target_runs);
    }
    let limit = backend.max_runtime_bytes()?;
    let mut bytes = 0;
    for (_, f) in funcs {
        let code = &f.vcode;
        for &block in &f.block_order {
            for i in code.block_insns(block) {
                bytes += 1 + match code.fixups.get(i) {
                    Some((_, VCodeFixup::JumpTable(_))) => 32,
                    Some(_) => 0,
                    None => code.inst_imm_bytes.get(i).map_or(0, |(_, b)| b.len()),
                };
                if bytes > limit {
                    return Some(RunsTarget::Finite(0));
                }
            }
        }
    }
    None
}

pub(super) fn run(
    backend: &EvmBackend,
    prepared: &EvmPreparedSection,
    funcs: &mut [(FuncRef, LoweredFunction<OpCode>)],
    units: &[SectionCodeUnit<OpCode>],
) {
    if !funcs.iter().any(|(_, f)| candidate(&f.vcode)) {
        return;
    }
    let Some(runs) = budget(backend, funcs) else {
        return;
    };
    // An outlined terminal tail cannot lead back into a switch. Ignore
    // only tails with no control transfers to other code.
    if units.iter().any(|u| {
        u.vcode
            .insts
            .values()
            .any(|op| matches!(op, OpCode::JUMP | OpCode::JUMPI))
    }) || !has_headroom(prepared, funcs)
    {
        return;
    }
    for (func, f) in funcs {
        if candidate(&f.vcode) {
            let runs = runs.for_func_hints(prepared.module().ctx.func_hints(*func));
            retain_literals(&mut f.vcode, &f.block_order, runs);
        }
    }
}

fn relative(code: &Code, inst: VCodeInst) -> Option<&JumpTableFixup> {
    match code.fixups.get(inst)? {
        (_, VCodeFixup::JumpTable(table @ JumpTableFixup::Rel8 { .. })) => Some(table),
        _ => None,
    }
}

// Upper bound on the stack of the entire active call chain. Within one
// activation a repeated program point has the same height. Count positive
// net growth of every straight-line segment once, plus the largest local
// excursion. A completed internal call can add at most its result arity.
// Reject recursion so no function needs to be charged twice.
fn has_headroom(
    prepared: &EvmPreparedSection,
    funcs: &[(FuncRef, LoweredFunction<OpCode>)],
) -> bool {
    let module = prepared.module();
    let schedule = CallGraphSchedule::compute(module, prepared.funcs());
    if prepared.funcs().iter().any(|&f| schedule.is_recursive(f)) {
        return false;
    }
    let results = prepared
        .funcs()
        .iter()
        .map(|&f| module.ctx.func_sig(f, |s| s.ret_tys().len()))
        .max()
        .unwrap_or(0);
    let mut growth = 0;
    let mut peak = 0;
    for (_, f) in funcs {
        let code = &f.vcode;
        for &block in &f.block_order {
            let mut height = 0i32;
            for inst in code.block_insns(block) {
                let op = code.insts[inst];
                if matches!(op, OpCode::JUMPDEST) {
                    growth += height.max(0) as usize;
                    height = 0;
                }
                height += i32::from(opcode_stack_summary(op).delta);
                peak = peak.max(height.max(0) as usize);
                if matches!(op, OpCode::JUMP) {
                    growth += results;
                }
                if matches!(op, OpCode::JUMPI) || is_non_fallthrough_terminal(op) {
                    growth += height.max(0) as usize;
                    height = 0;
                }
            }
            growth += height.max(0) as usize;
        }
    }
    growth + peak + LIMIT <= 1024
}

fn candidate(code: &Code) -> bool {
    code.fixups
        .values()
        .filter(|(inst, _)| relative(code, *inst).is_some())
        .nth(1)
        .is_some()
}

struct Scan<'a> {
    code: &'a Code,
    sites: Vec<Site>,
    // A destination must have exactly one owner, the switch we are visiting.
    owners: FxHashMap<BlockId, Option<VCodeInst>>,
    protected: FxHashSet<VCodeInst>,
}

impl<'a> Scan<'a> {
    fn new(code: &'a Code, order: &[BlockId]) -> Self {
        let sites = order
            .iter()
            .flat_map(|&b| code.block_insns(b).map(move |i| (b, i)))
            .collect();
        let mut owners = FxHashMap::default();
        let mut protected = FxHashSet::default();
        for (inst, fixup) in code.fixups.values() {
            let labels = match fixup {
                VCodeFixup::Label(l) => std::slice::from_ref(l),
                VCodeFixup::JumpTable(t) => t.labels(),
                VCodeFixup::Sym(_) => continue,
            };
            for &l in labels {
                match code.labels[l] {
                    Label::Insn(i) => {
                        protected.insert(i);
                    }
                    Label::Block(b) => {
                        owners
                            .entry(b)
                            .and_modify(|e| *e = None)
                            .or_insert(Some(*inst));
                    }
                    _ => {}
                }
            }
        }
        Self {
            code,
            sites,
            owners,
            protected,
        }
    }

    // Find the shortest straight-line suffix that produces the value
    // threaded through the ladder. Earlier operands (e.g. a packed
    // selector used by later switches) must stay below the cache.
    fn start(&self, table: usize) -> usize {
        let mut height = 0;
        for idx in (table.saturating_sub(24)..table).rev() {
            let (_, i) = self.sites[idx];
            let op = self.code.insts[i];
            if self.protected.contains(&i)
                || self.code.fixups.get(i).is_some()
                || matches!(op, OpCode::JUMPDEST | OpCode::JUMPI | OpCode::PC)
                || is_non_fallthrough_terminal(op)
            {
                break;
            }
            height -= i32::from(opcode_stack_summary(op).delta);
            if height < 0 {
                return idx;
            }
        }
        table
    }

    // Walk one complete switch, from its input setup through consumption
    // of its result. All targets must be in layout order, with no side entry.
    fn switch(&self, start: usize, table: usize) -> Option<usize> {
        let push = self.sites[table].1;
        let JumpTableFixup::Rel8 { pc_inst, labels } = relative(self.code, push)? else {
            return None;
        };
        if labels.len() < 2 || start >= table || table - start > 24 {
            return None;
        }
        let mut next = 0;
        let mut join_height = None;
        let mut height = 0u16;
        let mut pc = None;
        for (idx, &(block, inst)) in self.sites.iter().enumerate().skip(start).take(320) {
            let op = self.code.insts[inst];
            if self.protected.contains(&inst)
                || (inst != push && self.code.fixups.get(inst).is_some())
            {
                return None;
            }
            match op {
                OpCode::PC if inst == *pc_inst && idx > table => pc = Some(idx),
                OpCode::JUMP
                    if pc == idx.checked_sub(2)
                        && pc.is_some()
                        && matches!(self.code.insts[self.sites[idx - 1].1], OpCode::ADD) =>
                {
                    join_height = height.checked_sub(1);
                }
                OpCode::JUMPDEST => {
                    if join_height != Some(height)
                        || self.owners.get(&block) != Some(&Some(push))
                        || self.code.labels[*labels.get(next)?] != Label::Block(block)
                        || self.code.block_insns(block).next() != Some(inst)
                    {
                        return None;
                    }
                    next += 1;
                }
                OpCode::PC | OpCode::JUMPI => return None,
                op if is_non_fallthrough_terminal(op) => return None,
                _ => {}
            }
            let summary = opcode_stack_summary(op);
            if !is_dup(op) && summary.min_before > height {
                return None;
            }
            height = height.checked_add_signed(summary.delta)?;
            if next == labels.len() && height == 0 {
                return Some(idx + 1);
            }
        }
        None
    }
}

fn is_dup(op: OpCode) -> bool {
    (OpCode::DUP1 as u8..=OpCode::DUP16 as u8).contains(&(op as u8))
}

struct Plan {
    start: usize,
    end: usize,
    literals: Vec<VCodeInst>,
    replacements: Vec<(VCodeInst, OpCode)>,
}

// Each PC-to-destination span has fixed widths: Scan rejects all symbol
// and label fixups and any second switch inside a ladder. Compare the
// displacement of every lane *after* the planned PUSH-to-DUP rewrites.
// An identical vector can use the first dispatch's ordinary Rel8 fixup.
// The layout before a PC is irrelevant to these local differences.
fn shared_table(
    code: &Code,
    sites: &[Site],
    depths: &FxHashMap<u8, usize>,
    runs: RunsTarget,
) -> Option<VCodeInst> {
    let mut first = None;
    let mut offsets = Vec::new();
    let mut count = 0;
    let mut lane = 0;
    let mut distance = 0usize;
    for &(_, inst) in sites {
        let op = code.insts[inst];
        if let Some(table) = relative(code, inst) {
            if count != 0 && table.labels().len() != offsets.len() {
                return None;
            }
            first.get_or_insert(inst);
            count += 1;
            lane = 0;
        }
        if matches!(op, OpCode::PC) {
            distance = 0;
        }
        if matches!(op, OpCode::JUMPDEST) {
            if count == 1 {
                offsets.push(distance);
            } else if *offsets.get(lane)? != distance {
                return None;
            }
            lane += 1;
        }
        distance += 1;
        if let Some((_, bytes)) = code.inst_imm_bytes.get(inst)
            && !(matches!(op, OpCode::PUSH1) && depths.contains_key(bytes.first()?))
        {
            distance += bytes.len();
        }
    }
    // Save 32 bytes per use, paying once for PUSH32 and POP.
    first.filter(|_| runs.pays(-5, 34 - 32 * count))
}

fn plan(code: &Code, sites: &[Site], start: usize, end: usize, runs: RunsTarget) -> Option<Plan> {
    // Limit ordinary candidates to PUSH1 so counting and ranking need at
    // most 256 entries. PUSH0 already takes one byte and costs less than DUP.
    let mut uses = FxHashMap::default();
    let mut height = 0u16;
    let mut room = LIMIT;
    for &(_, i) in &sites[start..end] {
        let op = code.insts[i];
        if matches!(op, OpCode::PUSH1) {
            let value = code.inst_imm_bytes.get(i)?.1[0];
            let (count, _) = uses.entry(value).or_insert((0usize, i));
            *count += 1;
        }
        if is_dup(op) {
            let depth = (op as u8 - OpCode::DUP1 as u8) as usize;
            if depth >= height as usize {
                room = room.min(15 - depth);
            }
        }
        height = height.checked_add_signed(opcode_stack_summary(op).delta)?;
        room = room.min(16usize.saturating_sub(height as usize));
    }
    let mut choices: Vec<_> = uses.into_iter().collect();
    choices.sort_unstable_by_key(|&(value, (count, _))| (std::cmp::Reverse(count), value));
    let mut literals = Vec::new();
    let mut depths = FxHashMap::default();
    for (value, (count, inst)) in choices.into_iter().take(room.min(LIMIT - 1)) {
        // One initial PUSH1 and a final POP per cached value.
        if !runs.pays(-5, 3 - count as i64) {
            break;
        }
        depths.insert(value, literals.len());
        literals.push(inst);
    }
    let table_depth = literals.len();
    if room > table_depth
        && let Some(table) = shared_table(code, &sites[start..end], &depths, runs)
    {
        literals.push(table);
    }
    if literals.is_empty() {
        return None;
    }
    debug_assert_eq!(height, 0);
    let mut replacements = Vec::new();
    for &(_, i) in &sites[start..end] {
        let op = code.insts[i];
        if matches!(op, OpCode::PUSH1) {
            if let Some(&depth) = depths.get(&code.inst_imm_bytes.get(i)?.1[0]) {
                replacements.push((i, dup_op((height as usize + depth) as u8)));
            }
        } else if table_depth < literals.len() && relative(code, i).is_some() {
            replacements.push((i, dup_op((height as usize + table_depth) as u8)));
        } else if is_dup(op) && op as u8 - OpCode::DUP1 as u8 >= height as u8 {
            replacements.push((
                i,
                dup_op(op as u8 - OpCode::DUP1 as u8 + literals.len() as u8),
            ));
        }
        height = height.checked_add_signed(opcode_stack_summary(op).delta)?;
    }
    Some(Plan {
        start,
        end,
        literals,
        replacements,
    })
}

fn retain_literals(code: &mut Code, order: &[BlockId], runs: RunsTarget) {
    let scan = Scan::new(code, order);
    let mut plans = Vec::new();
    let mut region: Option<(usize, usize)> = None;
    for (table, &(_, inst)) in scan.sites.iter().enumerate() {
        if relative(code, inst).is_none() {
            continue;
        }
        if let Some((_, end)) = &mut region
            && let Some(next) = scan.switch(*end, table)
        {
            *end = next;
            continue;
        }
        if let Some((start, end)) = region.take()
            && let Some(p) = plan(code, &scan.sites, start, end, runs)
        {
            plans.push(p);
        }
        let start = scan.start(table);
        if let Some(end) = scan.switch(start, table) {
            region = Some((start, end));
        }
    }
    if let Some((start, end)) = region
        && let Some(p) = plan(code, &scan.sites, start, end, runs)
    {
        plans.push(p);
    }
    if plans.is_empty() {
        return;
    }
    let sites = scan.sites;
    let mut edits = FxHashMap::<_, Vec<_>>::default();
    for p in plans {
        let (block, first) = sites[p.start];
        // Move one copy of each immediate into the prologue, including
        // its relocation when the immediate is the shared table.
        for lit in p.literals.iter().rev() {
            let new = create_inst(code, code.insts[*lit]);
            code.inst_imm_bytes
                .insert((new, code.inst_imm_bytes.get(*lit).unwrap().1.clone()));
            if let Some((_, fixup)) = code.fixups.remove(*lit) {
                code.fixups.insert((new, fixup));
            }
            edits.entry((block, first, true)).or_default().push(new);
        }
        for (i, op) in p.replacements {
            code.insts[i] = op;
            code.inst_imm_bytes.remove(i);
            code.fixups.remove(i);
        }
        let (block, last) = sites[p.end - 1];
        for _ in p.literals {
            edits
                .entry((block, last, false))
                .or_default()
                .push(create_inst(code, OpCode::POP));
        }
    }
    for &block in order {
        let mut new = Vec::new();
        for i in code.block_insns(block) {
            if let Some(ids) = edits.get(&(block, i, true)) {
                new.extend(ids);
            }
            new.push(i);
            if let Some(ids) = edits.get(&(block, i, false)) {
                new.extend(ids);
            }
        }
        if new.len() != code.blocks[block].len(&code.insts_pool) {
            replace_block_insts(code, block, &new);
        }
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use crate::machinst::assemble::ObjectLayout;
    use revm::primitives::{AccountInfo, Address, Bytecode, Bytes, TransactTo};
    use smallvec::smallvec;

    // Two switches add seven per remaining step to memory[0]. The digit
    // lives below the accumulator across every possible jump.
    fn fixture() -> (Code, Vec<BlockId>) {
        use OpCode::*;
        let mut v = Code::default();
        let mut b = BlockId(0);
        let mut order = vec![b];
        for op in [PUSH0, CALLDATALOAD, JUMPDEST] {
            v.add_inst_to_block(op, None, b);
        }
        for _ in 0..2 {
            for op in [PUSH0, MLOAD] {
                v.add_inst_to_block(op, None, b);
            }
            let push = v.add_inst_to_block(PUSH32, None, b);
            v.inst_imm_bytes.insert((push, smallvec![0;32]));
            v.add_inst_to_block(DUP3, None, b);
            v.add_inst_to_block(BYTE, None, b);
            let pc_inst = v.add_inst_to_block(PC, None, b);
            v.add_inst_to_block(ADD, None, b);
            v.add_inst_to_block(JUMP, None, b);
            let mut labels = smallvec![];
            for step in 0..16 {
                b = BlockId(order.len() as u32);
                order.push(b);
                labels.push(v.labels.push(Label::Block(b)));
                v.add_inst_to_block(JUMPDEST, None, b);
                if step != 15 {
                    let i = v.add_inst_to_block(PUSH1, None, b);
                    v.inst_imm_bytes.insert((i, smallvec![7]));
                    v.add_inst_to_block(ADD, None, b);
                }
            }
            v.fixups.insert((
                push,
                VCodeFixup::JumpTable(JumpTableFixup::Rel8 { pc_inst, labels }),
            ));
            for op in [PUSH0, MSTORE] {
                v.add_inst_to_block(op, None, b);
            }
        }
        let len = v.add_inst_to_block(PUSH1, None, b);
        v.inst_imm_bytes.insert((len, smallvec![32]));
        v.add_inst_to_block(PUSH0, None, b);
        v.add_inst_to_block(RETURN, None, b);
        (v, order)
    }

    fn assemble(v: Code, order: Vec<BlockId>) -> Vec<u8> {
        let mut obj = ObjectLayout::new(vec![(FuncRef::from_u32(0), v, order)], Vec::new(), 0);
        while obj
            .resize(&mut |_, _| smallvec![], &mut |_, _| {}, 0)
            .unwrap()
        {}
        obj.validate_jump_tables().unwrap();
        let mut bytes = Vec::new();
        obj.emit(
            &mut |op, b| b.push(*op as u8),
            &mut |imm, b| b.extend_from_slice(imm),
            &mut |_, _| unreachable!(),
            &mut bytes,
        );
        bytes
    }

    fn execute(code: &[u8], digit: u8) -> Vec<u8> {
        let addr = Address::repeat_byte(0x12);
        let mut db = revm::InMemoryDB::default();
        let bytecode = Bytecode::new_raw(Bytes::copy_from_slice(code));
        db.insert_account_info(
            addr,
            AccountInfo {
                code_hash: bytecode.hash_slow(),
                code: Some(bytecode),
                ..Default::default()
            },
        );
        let mut vm = revm::Evm::builder()
            .with_db(db)
            .modify_tx_env(|tx| {
                tx.transact_to = TransactTo::Call(addr);
                let mut input = [0; 32];
                input[31] = digit;
                tx.data = Bytes::copy_from_slice(&input);
            })
            .build();
        let result = vm.transact().unwrap().result;
        assert!(result.is_success(), "{result:?}");
        result.output().unwrap().to_vec()
    }

    #[test]
    fn executes_every_path_and_preserves_deeper_operands() {
        let (v, order) = fixture();
        let original = assemble(v, order);
        let (mut v, order) = fixture();
        retain_literals(&mut v, &order, RunsTarget::Finite(200));
        let compact = assemble(v, order);
        assert_eq!(original.len() - compact.len(), 27 + 30);
        for digit in 0..16 {
            let result = execute(&compact, digit);
            assert_eq!(result, execute(&original, digit));
            assert_eq!(result[31], (15 - digit) * 14);
        }
    }

    #[test]
    fn avoids_unprofitable_or_unsafe_changes() {
        for case in 0..5 {
            let (mut v, order) = fixture();
            for &b in &[order[0], order[16]] {
                let dup = v
                    .block_insns(b)
                    .find(|&i| matches!(v.insts[i], OpCode::DUP3))
                    .unwrap();
                let first = order[if b == order[0] { 1 } else { 17 }];
                let add = v.block_insns(first).last().unwrap();
                match case {
                    2 => v.insts[dup] = OpCode::DUP16,
                    3 => v.insts[add] = OpCode::MSTORE,
                    4 => {
                        let label = v.labels.push(Label::Block(first));
                        v.fixups.insert((dup, VCodeFixup::Label(label)));
                    }
                    _ => {}
                }
            }
            let runs = match case {
                0 => RunsTarget::MaxRuntime,
                1 => RunsTarget::Finite(1000000),
                _ => RunsTarget::Finite(1),
            };
            let before = v.insts.len();
            retain_literals(&mut v, &order, runs);
            assert_eq!(v.insts.len(), before, "case {case}");
        }
    }
    #[test]
    fn budgets_are_explicit_and_speed_wins_when_code_fits() {
        use crate::isa::evm::{EvmCostPolicy, test_util::osaka_backend};
        let (vcode, block_order) = fixture();
        let f = [(FuncRef::from_u32(0), LoweredFunction { vcode, block_order })];
        let fits = osaka_backend().with_max_runtime_bytes(Some(24576));
        assert_eq!(budget(&fits, &f), None);
        let tight = osaka_backend().with_max_runtime_bytes(Some(100));
        assert_eq!(budget(&tight, &f), Some(RunsTarget::Finite(0)));
        let priced = osaka_backend().with_cost_policy(EvmCostPolicy::for_runs(200));
        assert_eq!(budget(&priced, &f), Some(RunsTarget::Finite(200)));
        let max = osaka_backend()
            .with_cost_policy(EvmCostPolicy::for_target(RunsTarget::MaxRuntime))
            .with_max_runtime_bytes(Some(100));
        assert_eq!(budget(&max, &f), None);
    }

    #[test]
    fn different_lane_widths_keep_independent_relative_tables() {
        let (mut v, order) = fixture();
        // Same value as the other steps, but encoded in two bytes.
        let i = v.block_insns(order[17]).nth(1).unwrap();
        v.insts[i] = OpCode::PUSH2;
        v.inst_imm_bytes.insert((i, smallvec![0, 7]));
        retain_literals(&mut v, &order, RunsTarget::Finite(200));
        assert_eq!(v.fixups.values().count(), 2);
        let compact = assemble(v, order);
        for digit in 0..16 {
            assert_eq!(execute(&compact, digit)[31], (15 - digit) * 14);
        }
    }

    #[test]
    fn rejects_external_entry_and_nonlocal_exits() {
        for case in 0..5 {
            let (mut v, order) = fixture();
            let first = order[2];
            let dest = v.block_insns(first).next().unwrap();
            let op = v.block_insns(first).last().unwrap();
            let new = create_inst(&mut v, OpCode::PUSH2);
            match case {
                0 | 1 => {
                    let label = v.labels.push(if case == 0 {
                        Label::Block(first)
                    } else {
                        Label::Insn(dest)
                    });
                    v.fixups.insert((new, VCodeFixup::Label(label)));
                }
                2 => v.insts[op] = OpCode::JUMP,
                3 => v.insts[op] = OpCode::MLOAD,
                4 => v.insts[op] = OpCode::SWAP2,
                _ => unreachable!(),
            }
            let scan = Scan::new(&v, &order);
            let pos = scan
                .sites
                .iter()
                .position(|&(_, i)| relative(&v, i).is_some())
                .unwrap();
            assert_eq!(scan.switch(scan.start(pos), pos), None);
        }
    }

    #[test]
    fn rewrites_deepest_reachable_dup_and_declines_overflow() {
        let (mut v, order) = fixture();
        let dups: Vec<_> = v
            .insts
            .iter()
            .filter_map(|(i, &op)| matches!(op, OpCode::DUP3).then_some(i))
            .collect();
        for &i in &dups {
            v.insts[i] = OpCode::DUP15;
        }
        retain_literals(&mut v, &order, RunsTarget::Finite(200));
        for i in dups {
            assert!(matches!(v.insts[i], OpCode::DUP16));
        }
        assert_eq!(v.fixups.values().count(), 2);
    }
    // The two low nibbles independently select the starting steps of
    // two hash chains. Each fallthrough arm feeds a phi in the next step.
    #[test]
    fn repeated_switches_from_ir() {
        use crate::isa::evm::{LateCleanupProfile, test_util::osaka_backend};
        use std::fmt::Write;
        let mut src = String::from(
            r#"target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x100
func public %entry() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
"#,
        );
        for base in [0, 16] {
            let word = base * 4 + 1;
            let digit = word + 1;
            writeln!(
                src,
                "    v{word}.i256 = evm_calldata_load {}.i256;",
                32 + base * 2
            )
            .unwrap();
            let shifted = 200 + base;
            writeln!(src, "    v{shifted}.i256 = shr {}.i256 v0;", base / 4).unwrap();
            writeln!(src, "    v{digit}.i256 = and v{shifted} 15.i256;").unwrap();
            write!(src, "    br_table v{digit} block{}", base + 16).unwrap();
            for n in 0..15 {
                write!(src, " ({n}.i256 block{})", base + n + 1).unwrap();
            }
            src.push_str(";\n");
            for n in 0..16 {
                let block = base + n + 1;
                let mut value = word;
                writeln!(src, "block{block}:").unwrap();
                if n != 0 {
                    value = block * 4 - 1;
                    writeln!(
                        src,
                        "    v{value}.i256 = phi (v{word} block{base}) (v{} block{});",
                        block * 4 - 4,
                        block - 1
                    )
                    .unwrap();
                }
                if n == 15 {
                    writeln!(src, "    mstore {}.i256 v{value} i256;", base * 2 + 160).unwrap();
                    break;
                }
                writeln!(src, "    evm_mstore8 11.i256 {n}.i256;").unwrap();
                writeln!(src, "    mstore 12.i256 v{value} i256;").unwrap();
                writeln!(
                    src,
                    "    v{}.i256 = evm_keccak256 0.i256 32.i256;",
                    block * 4
                )
                .unwrap();
                writeln!(src, "    jump block{};", block + 1).unwrap();
            }
        }
        src.push_str("    mstore 224.i256 v0 i256;\n    evm_return 160.i256 96.i256;\n}\nobject @Contract { section runtime { entry %entry; } }\n");
        let compile = |limit| {
            let parsed = sonatina_parser::parse_module(&src).unwrap();
            let backend = osaka_backend()
                .with_late_cleanup_profile(LateCleanupProfile::Speed)
                .with_max_runtime_bytes(Some(limit));
            let art = crate::object::compile_object(
                &parsed.module,
                &backend,
                "Contract",
                &Default::default(),
            )
            .unwrap();
            art.sections
                .iter()
                .find(|(n, _)| n.0 == "runtime")
                .unwrap()
                .1
                .bytes
                .clone()
        };
        let full = compile(24576);
        // A single ladder alone cannot save enough to meet this budget.
        let limit = full.len() - 100;
        let compact = compile(limit);
        assert!(compact.len() <= limit);
        // Both dispatches still use PC + ADD + JUMP.
        assert_eq!(
            compact
                .windows(3)
                .filter(|w| *w == [0x58, 0x01, 0x56])
                .count(),
            2
        );
        for digit in 0..=255 {
            assert_eq!(execute(&compact, digit), execute(&full, digit));
        }
    }
}
