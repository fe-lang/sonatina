//! Retain literals in long basic blocks and across fallthrough switches.
//!
//! In straight-line code, move the last push of a repeated byte to the
//! start of a balanced region. Its last consumer takes the retained word.
//! Unlike caching across switches, this costs no setup or cleanup gas.
//!
//! Work after relative-table compression. Each switch has a straight-line
//! prefix and a ladder of independently reachable, stack-neutral steps.
//! Keep the cache below the operands produced inside the region. Deeper
//! inputs can be duplicated. A final-use SWAP1 in the prefix can also
//! read the next input by DUP if we defer its POP until region exit.
//! After caching, identical ladders may also share their executable steps
//! when the selected runs target pays for the extra return jumps.
use rustc_hash::{FxHashMap, FxHashSet};
use sonatina_ir::{
    BlockId, ControlFlowGraph, Function, Linkage,
    module::{FuncHints, FuncRef},
};

use super::{
    EvmBackend, EvmPreparedSection, LateCleanupProfile, OpCode, RunsTarget,
    emit::{
        MAX_SWAP1_HOIST_WINDOW, dup_op, prune_redundant_opcode_sequences_post_jump_tables,
        pure_hoistable_stack_effect,
    },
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

// Bound both the extra stack depth and the number of candidate sets.
const LIMIT: usize = 4;
// Inputs copied instead of consumed also occupy stack slots until exit.
const MAX_DEFERRED: usize = 4;

type Code = VCode<OpCode>;
type Site = (BlockId, VCodeInst);
type Edits = FxHashMap<(BlockId, VCodeInst, bool), Vec<VCodeInst>>;

mod outline;

/// At most one table per section can name byte addresses in the entry
/// function. Keep the predictions until the linker knows the real offsets.
#[derive(Default)]
pub(crate) struct DirectTable {
    pub targets: Vec<(VCodeInst, u8)>,
    // Source blocks whose code now lives at synthetic entry instructions.
    pub moved: Vec<(FuncRef, BlockId)>,
}

struct EntrySlot<'a> {
    entry: &'a mut LoweredFunction<OpCode>,
    caller: FuncRef,
    direct: &'a mut DirectTable,
}

// Use the runtime-focused end of RunsTarget's finite range when the
// speed profile has no explicit price. Each retained value costs five gas
// per region entry, so it must remove more than 250 bytes at this price.
// Explicit policies take precedence. The existing speed recovery retry
// clears its policy, so this price also applies to that retry.
const SPEED_PRICE: RunsTarget = RunsTarget::Finite(10_000);

pub(super) fn run(
    backend: &EvmBackend,
    prepared: &EvmPreparedSection,
    funcs: &mut [(FuncRef, LoweredFunction<OpCode>)],
    units: &[SectionCodeUnit<OpCode>],
    direct: Option<&mut DirectTable>,
) {
    let runs = match backend.cost_policy() {
        Some(policy) => policy.target_runs,
        None if backend.late_cleanup_profile == LateCleanupProfile::Size => RunsTarget::Finite(0),
        None => SPEED_PRICE,
    };
    // A smaller sequence at the same gas cost also wins at maximum runs.
    // Only switch caching has a runtime cost.
    let switches = !runs.is_max_runtime() && funcs.iter().any(|(_, f)| candidate(&f.vcode));
    if !switches && !funcs.iter().any(|(_, f)| straight_candidate(f)) {
        return;
    }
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
    for (_, f) in funcs.iter_mut() {
        if straight_candidate(f) {
            retain_straight(&mut f.vcode, &f.block_order);
        }
    }
    if !switches {
        return;
    }
    let module = prepared.module();
    // The fallback speed price is a heuristic, not a requested lifetime.
    let counts = if backend.cost_policy().is_some() && !runs.is_min_size() {
        module.func_store.view(funcs[0].0, sequential_calls)
    } else {
        FxHashMap::default()
    };
    retain_section(funcs, direct, |f| {
        helper_price(
            runs,
            module.ctx.func_linkage(f),
            module.ctx.func_hints(f),
            counts.get(&f).copied().unwrap_or(1),
        )
    });
}

fn helper_price(runs: RunsTarget, linkage: Linkage, hints: FuncHints, calls: u64) -> RunsTarget {
    if let RunsTarget::Finite(n) = runs
        && linkage == Linkage::Private
        && !hints.contains(FuncHints::COLD)
    {
        return RunsTarget::Finite(n.saturating_mul(calls));
    }
    runs.for_func_hints(hints)
}

/// Estimate direct calls on the path reaching the last site in this entry.
/// Earlier sites must dominate later ones. Early exits can skip a suffix.
/// Do not add up mutually exclusive sites or guess a loop trip count.
/// The headroom check already excludes recursive sections.
fn sequential_calls(entry: &Function) -> FxHashMap<FuncRef, u64> {
    let mut cfg = ControlFlowGraph::new();
    cfg.compute(entry);
    let mut dom = crate::domtree::DomTree::new();
    dom.compute(&cfg);
    let mut loops = crate::loop_analysis::LoopTree::new();
    loops.compute(&cfg, &dom);
    let mut sites = FxHashMap::default();
    for &block in dom.rpo() {
        for inst in entry.layout.iter_inst(block) {
            let Some(call) = entry.dfg.call_info(inst) else {
                continue;
            };
            let (prev, count) = sites.entry(call.callee()).or_insert((block, Some(0u64)));
            if loops.loop_of_block(block).is_some() || !dom.dominates(*prev, block) {
                *count = None;
            } else if let Some(n) = count {
                *n += 1;
            }
            *prev = block;
        }
    }
    sites
        .into_iter()
        .filter_map(|(f, (_, count))| Some((f, count.filter(|&n| n > 1)?)))
        .collect()
}

fn retain_section(
    funcs: &mut [(FuncRef, LoweredFunction<OpCode>)],
    direct: Option<&mut DirectTable>,
    price: impl Fn(FuncRef) -> RunsTarget,
) {
    let Some(((func, entry), rest)) = funcs.split_first_mut() else {
        return;
    };
    if candidate(&entry.vcode) {
        retain_literals(&mut entry.vcode, &entry.block_order, price(*func));
    }
    // Finish rewriting the entry before measuring its prefix. Only one
    // helper may use the short-address range in a section.
    let mut direct = direct;
    for (func, f) in rest {
        if candidate(&f.vcode) {
            let mut slot = direct
                .as_deref_mut()
                .filter(|d| d.targets.is_empty())
                .map(|direct| EntrySlot {
                    entry: &mut *entry,
                    caller: *func,
                    direct,
                });
            retain_region(&mut f.vcode, &f.block_order, price(*func), &mut slot);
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
    fits_stack(funcs, results)
}

fn fits_stack(funcs: &[(FuncRef, LoweredFunction<OpCode>)], results: usize) -> bool {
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
    // At most one more word for an outlined ladder return address.
    growth + peak + LIMIT + MAX_DEFERRED < 1024
}

fn candidate(code: &Code) -> bool {
    code.fixups
        .values()
        .filter(|(inst, _)| relative(code, *inst).is_some())
        .nth(1)
        .is_some()
}

// Avoid scanning short blocks and setting up a 256-entry count table
// for them. Target long sequences such as unrolled loops.
const MIN_BLOCK: usize = 128;

fn straight_candidate(f: &LoweredFunction<OpCode>) -> bool {
    let code = &f.vcode;
    code.insts.len() >= MIN_BLOCK
        && f.block_order.iter().any(|&b| code.blocks[b].len(&code.insts_pool) >= MIN_BLOCK)
        // Leave the displacements of compressed jump tables unchanged.
        && !code
            .fixups
            .values()
            .any(|(_, f)| matches!(f, VCodeFixup::JumpTable(_)))
}

// Choose one byte per region. Earlier pushes become DUPs (same gas, one
// byte shorter). Only move a final push at height zero, so the retained
// word is on top at its old position and the boundary stacks are unchanged.
fn retain_straight(code: &mut Code, order: &[BlockId]) {
    let protected: FxHashSet<_> = code
        .labels
        .values()
        .filter_map(|l| match l {
            Label::Insn(i) => Some(*i),
            _ => None,
        })
        .collect();
    for &block in order {
        if code.blocks[block].len(&code.insts_pool) < MIN_BLOCK {
            continue;
        }
        let mut insns: Vec<_> = code.block_insns(block).collect();
        // Tag each count by region start so a barrier needs no table reset.
        let mut counts = [(0usize, 0usize); 256];
        let mut intervals = Vec::new();
        let mut start = 0;
        let mut height = 0u16;
        let mut best = None;
        let mut savings = 0;
        for (pos, &inst) in insns.iter().enumerate() {
            let op = code.insts[inst];
            let stack = opcode_stack_summary(op);
            // Read-only access below the new word needs one deeper DUP.
            // A write there, a side entry, or a control transfer ends the region.
            if protected.contains(&inst)
                || code.fixups.get(inst).is_some()
                || matches!(
                    op,
                    OpCode::JUMPDEST
                        | OpCode::JUMPI
                        | OpCode::GAS
                        // SSTORE checks the remaining gas against the call stipend.
                        | OpCode::SSTORE
                        | OpCode::PC
                        | OpCode::CREATE
                        | OpCode::CREATE2
                        | OpCode::CALL
                        | OpCode::CALLCODE
                        | OpCode::DELEGATECALL
                        | OpCode::STATICCALL
                )
                || is_non_fallthrough_terminal(op)
                || (stack.min_before > height && (!is_dup(op) || stack.min_before == 16))
                || height >= 16
            {
                intervals.extend(best.take());
                savings = 0;
                height = 0;
                start = pos + 1;
                continue;
            }
            if matches!(op, OpCode::PUSH1) {
                let byte = code.inst_imm_bytes.get(inst).unwrap().1[0];
                let (region, count) = &mut counts[byte as usize];
                if *region != start {
                    *region = start;
                    *count = 0;
                }
                if height == 0 && *count > savings {
                    best = Some((start, pos, byte));
                    savings = *count;
                }
                *count += 1;
            }
            height = height.checked_add_signed(stack.delta).unwrap();
        }
        intervals.extend(best);
        if intervals.is_empty() {
            continue;
        }
        for (first, last, byte) in intervals {
            let mut height = 0u16;
            for &inst in &insns[first..last] {
                let op = code.insts[inst];
                let stack = opcode_stack_summary(op);
                if matches!(op, OpCode::PUSH1)
                    && code.inst_imm_bytes.get(inst).unwrap().1[0] == byte
                {
                    code.insts[inst] = dup_op(height as u8);
                    code.inst_imm_bytes.remove(inst);
                } else if is_dup(op) && stack.min_before > height {
                    code.insts[inst] = dup_op(stack.min_before as u8);
                }
                height = height.checked_add_signed(stack.delta).unwrap();
            }
            debug_assert_eq!(height, 0);
            insns[first..=last].rotate_right(1);
        }
        replace_block_insts(code, block, &insns);
    }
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

    // Replacing a final-use SWAP1 by a DUP can make the selector a
    // self-contained expression. The post-table peephole then moves the
    // table ahead of that expression and drops the dispatch SWAP1. Only
    // price same-block expressions built on this one input. DUPs of
    // other incoming words may depend on which literals are retained.
    fn hoists_table(&self, input: usize) -> bool {
        let block = self.sites[input].0;
        let mut height = 1usize;
        for pair in self.sites[input + 1..]
            .windows(2)
            .take(MAX_SWAP1_HOIST_WINDOW)
        {
            let (here, i) = pair[0];
            if here != block {
                return false;
            }
            if relative(self.code, i).is_some() {
                return height == 1
                    && pair[1].0 == block
                    && matches!(self.code.insts[pair[1].1], OpCode::SWAP1);
            }
            let Some((pops, pushes, dup)) =
                pure_hoistable_stack_effect(self.code, &self.protected, i, false)
            else {
                return false;
            };
            if height < pops || dup.is_some_and(|depth| usize::from(depth) > height) {
                return false;
            }
            // A cached PUSH1 must stay reachable below the expression,
            // the threaded accumulator and the hoisted table. Outlining
            // adds a return PC but needs one cache slot for the table.
            if matches!(self.code.insts[i], OpCode::PUSH1) && height + LIMIT + 2 > 16 {
                return false;
            }
            height = height - pops + pushes;
            if height == 0 {
                return false;
            }
        }
        false
    }

    // Walk one complete switch, from its input setup through consumption
    // of its result. All targets must be in layout order, with no side entry.
    fn switch(&self, start: usize, table: usize, mut deferred: usize) -> Option<(usize, usize)> {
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
            // Only the straight-line prefix executes for every selector.
            // A bypassable step must never consume an incoming word.
            let local = if idx < table {
                local_op(op, height)
            } else {
                op
            };
            let summary = opcode_stack_summary(local);
            // Stop before the first switch that would leave no room for
            // even one cached value. The next region has no deferred inputs.
            if summary.min_before > height
                && (!is_dup(local) || usize::from(summary.min_before) + deferred >= 16)
            {
                return None;
            }
            if matches!(op, OpCode::SWAP1) && is_dup(local) {
                deferred += 1;
                if deferred > MAX_DEFERRED {
                    return None;
                }
            }
            height = height.checked_add_signed(summary.delta)?;
            if next == labels.len() && height == 0 {
                return Some((idx + 1, deferred));
            }
        }
        None
    }
}

// With one local word, SWAP1 changes [value, input, rest] into
// [input, value, rest]. DUP2 gives the same two locals and leaves a
// dead copy of input below the cache. Skip it on subsequent outer DUPs.
fn local_op(op: OpCode, height: u16) -> OpCode {
    if height == 1 && matches!(op, OpCode::SWAP1) {
        OpCode::DUP2
    } else {
        op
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
    prefixes: Vec<BlockId>,
}

// Each PC-to-destination span has fixed widths: Scan rejects all symbol
// and label fixups and any second switch inside a ladder. Compare the
// displacement of every lane *after* the planned PUSH-to-DUP rewrites.
// An identical vector can use the first dispatch's ordinary Rel8 fixup.
// The layout before a PC is irrelevant to these local differences.
fn shared_table(code: &Code, sites: &[Site], cached: &[u8]) -> Option<(VCodeInst, i64)> {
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
            && !(matches!(op, OpCode::PUSH1) && cached.contains(bytes.first()?))
        {
            distance += bytes.len();
        }
    }
    // Save 32 bytes per use, paying once for PUSH32 and POP.
    Some((first?, 32 * count - 34))
}

fn plan(scan: &Scan<'_>, start: usize, end: usize, runs: RunsTarget) -> Option<Plan> {
    let code = scan.code;
    let sites = &scan.sites;
    let mut hoisted = 0;
    // Limit ordinary candidates to PUSH1 so counting and ranking need at
    // most 256 entries. PUSH0 already takes one byte and costs less than DUP.
    let mut uses = FxHashMap::default();
    let mut height = 0u16;
    let mut room = LIMIT;
    let mut prefixes = Vec::new();
    let mut outer_dups = Vec::new();
    for (offset, &(block, i)) in sites[start..end].iter().enumerate() {
        let op = local_op(code.insts[i], height);
        if matches!(op, OpCode::PUSH1) {
            let value = code.inst_imm_bytes.get(i)?.1[0];
            let (count, _) = uses.entry(value).or_insert((0usize, i));
            *count += 1;
        }
        if is_dup(op) {
            let depth = (op as u8 - OpCode::DUP1 as u8) as usize;
            if depth >= height as usize {
                let adjusted = depth + prefixes.len();
                room = room.min(15usize.checked_sub(adjusted)?);
                outer_dups.push((i, adjusted));
                if matches!(code.insts[i], OpCode::SWAP1) {
                    prefixes.push(block);
                    hoisted += i64::from(scan.hoists_table(start + offset));
                }
            }
        }
        height = height.checked_add_signed(opcode_stack_summary(op).delta)?;
        room = room.min(16usize.saturating_sub(height as usize));
    }
    let deferred = prefixes.len() as i64;
    let mut choices: Vec<_> = uses.into_iter().collect();
    choices.sort_unstable_by_key(|&(value, (count, _))| (std::cmp::Reverse(count), value));
    // For each prefix of the most frequent constants, price the table
    // after that prefix changes the layout. A table can be worth more
    // than a literal when there is only one spare stack slot.
    let mut cached = Vec::new();
    let mut saved = 0i64;
    let mut best = (0, None);
    let (mut best_gas, mut best_bytes) = (0, 0);
    for n in 0..=room.min(choices.len()) {
        if n > 0 {
            let (value, (count, _)) = choices[n - 1];
            cached.push(value);
            saved += count as i64 - 3; // one PUSH1 and one POP
        }
        let mut bytes = saved;
        let mut table = None;
        if n < room
            && let Some((inst, saving)) = shared_table(code, &sites[start..end], &cached)
            // The first retained item also unlocks the selector rewrite.
            && (n == 0 || runs.pays(-5, -saving))
        {
            table = Some(inst);
            bytes += saving;
        }
        if n == 0 && table.is_none() {
            continue;
        }
        // Every retained plan defers the same inputs. Charge the extra
        // POPs and credit the SWAP1s eliminated by the later peephole.
        bytes += hoisted - deferred;
        let gas = 5 * (n as i64 + i64::from(table.is_some())) + 2 * deferred - 3 * hoisted;
        if runs.pays(best_gas - gas, best_bytes - bytes) {
            best = (n, table);
            (best_gas, best_bytes) = (gas, bytes);
        }
    }
    let (table_depth, table) = best;
    cached.truncate(table_depth);
    let literals: Vec<_> = choices[..table_depth]
        .iter()
        .map(|&(_, (_, inst))| inst)
        .chain(table)
        .collect();
    if literals.is_empty() {
        return None;
    }
    debug_assert_eq!(height, 0);
    let mut replacements: Vec<_> = outer_dups
        .into_iter()
        .map(|(i, depth)| (i, dup_op((depth + literals.len()) as u8)))
        .collect();
    for &(_, i) in &sites[start..end] {
        let op = local_op(code.insts[i], height);
        if matches!(op, OpCode::PUSH1) {
            let value = code.inst_imm_bytes.get(i)?.1[0];
            if let Some(depth) = cached.iter().position(|&v| v == value) {
                replacements.push((i, dup_op((height as usize + depth) as u8)));
            }
        } else if table.is_some() && relative(code, i).is_some() {
            replacements.push((i, dup_op((height as usize + table_depth) as u8)));
        }
        height = height.checked_add_signed(opcode_stack_summary(op).delta)?;
    }
    Some(Plan {
        start,
        end,
        literals,
        replacements,
        prefixes,
    })
}

fn retain_literals(code: &mut Code, order: &[BlockId], runs: RunsTarget) {
    retain_region(code, order, runs, &mut None);
}

fn retain_region(
    code: &mut Code,
    order: &[BlockId],
    runs: RunsTarget,
    slot: &mut Option<EntrySlot<'_>>,
) {
    let scan = Scan::new(code, order);
    let mut plans = Vec::new();
    let mut region: Option<(usize, usize, usize)> = None;
    for (table, &(_, inst)) in scan.sites.iter().enumerate() {
        if relative(code, inst).is_none() {
            continue;
        }
        if let Some((start, end, deferred)) = region
            && let Some((next, count)) = scan.switch(end, table, deferred)
        {
            region = Some((start, next, count));
            continue;
        }
        if let Some((start, end, _)) = region.take()
            && let Some(p) = plan(&scan, start, end, runs)
        {
            plans.push(p);
        }
        let start = scan.start(table);
        if let Some((end, count)) = scan.switch(start, table, 0) {
            region = Some((start, end, count));
        }
    }
    if let Some((start, end, _)) = region
        && let Some(p) = plan(&scan, start, end, runs)
    {
        plans.push(p);
    }
    if plans.is_empty() {
        return;
    }
    let sites = scan.sites;
    let mut edits = Edits::default();
    let mut removed = FxHashSet::default();
    let mut cleanup = Vec::new();
    for p in plans {
        let (block, first) = sites[p.start];
        // Move one copy of each immediate into the prologue, including
        // its relocation when the immediate is the shared table.
        let mut table = None;
        for lit in p.literals.iter().rev() {
            let new = create_inst(code, code.insts[*lit]);
            code.inst_imm_bytes
                .insert((new, code.inst_imm_bytes.get(*lit).unwrap().1.clone()));
            if let Some((_, fixup)) = code.fixups.remove(*lit) {
                table = Some(new);
                code.fixups.insert((new, fixup));
            }
            edits.entry((block, first, true)).or_default().push(new);
        }
        for (i, op) in p.replacements {
            code.insts[i] = op;
            code.inst_imm_bytes.remove(i);
            code.fixups.remove(i);
        }
        if let Some(table) = table {
            outline::outline(
                code,
                &sites[p.start..p.end],
                table,
                runs,
                &mut edits,
                &mut removed,
                slot,
            );
        }
        let (block, last) = sites[p.end - 1];
        for _ in 0..p.literals.len() + p.prefixes.len() {
            edits
                .entry((block, last, false))
                .or_default()
                .push(create_inst(code, OpCode::POP));
        }
        cleanup.extend(p.prefixes);
    }
    for &block in order {
        let mut new = Vec::new();
        for i in code.block_insns(block) {
            if let Some(ids) = edits.get(&(block, i, true)) {
                new.extend(ids);
            }
            if !removed.contains(&i) {
                new.push(i);
            }
            if let Some(ids) = edits.get(&(block, i, false)) {
                new.extend(ids);
            }
        }
        if new.as_slice() != code.blocks[block].as_slice(&code.insts_pool) {
            replace_block_insts(code, block, &new);
        }
    }
    // DUP makes selector extraction a pure expression. Reuse the existing
    // SWAP1 hoist only before dispatch, never inside a shared PC-to-lane span.
    if !cleanup.is_empty() {
        cleanup.dedup();
        prune_redundant_opcode_sequences_post_jump_tables(code, &cleanup);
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
        switches(0)
    }

    fn switches(consumed: usize) -> (Code, Vec<BlockId>) {
        switches_with_mask(consumed, 255)
    }

    fn switches_with_mask(consumed: usize, mask: u8) -> (Code, Vec<BlockId>) {
        use OpCode::*;
        let consume = consumed > 0;
        let mut v = Code::default();
        let mut b = BlockId(0);
        let mut order = vec![b];
        if consume {
            push_byte(&mut v, b, 42); // sentinel below two independent selectors
        }
        for op in [PUSH0, CALLDATALOAD] {
            v.add_inst_to_block(op, None, b);
        }
        if consume {
            v.add_inst_to_block(DUP1, None, b);
            push_byte(&mut v, b, 4);
            v.add_inst_to_block(SHR, None, b);
            v.add_inst_to_block(SWAP1, None, b);
            push_byte(&mut v, b, 15);
            v.add_inst_to_block(AND, None, b);
            for _ in 2..consumed {
                v.add_inst_to_block(DUP1, None, b);
            }
        }
        v.add_inst_to_block(JUMPDEST, None, b);
        for index in 0..(1 + consumed.max(1)) {
            let last_use = consume && index > 0;
            for op in [PUSH0, MLOAD] {
                v.add_inst_to_block(op, None, b);
            }
            if last_use {
                v.add_inst_to_block(SWAP1, None, b);
                push_byte(&mut v, b, mask);
                v.add_inst_to_block(AND, None, b);
            }
            let push = v.add_inst_to_block(PUSH32, None, b);
            v.inst_imm_bytes.insert((push, smallvec![0;32]));
            v.add_inst_to_block(if last_use { SWAP1 } else { DUP3 }, None, b);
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
        if consume {
            for op in [PUSH0, MLOAD, ADD, PUSH0, MSTORE] {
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
        assemble_funcs(vec![(FuncRef::from_u32(0), v, order)], 0)
    }

    fn assemble_funcs(funcs: Vec<(FuncRef, Code, Vec<BlockId>)>, base: u32) -> Vec<u8> {
        let mut obj = ObjectLayout::new(funcs, Vec::new(), base);
        let backend = crate::isa::evm::test_util::osaka_backend();
        while obj
            .resize(
                &mut |op, pc| backend.update_opcode_with_label(op, pc),
                &mut |_, _| {},
                base,
            )
            .unwrap()
        {}
        obj.validate_jump_tables().unwrap();
        let mut bytes = Vec::new();
        obj.emit(
            &mut |op, b| b.push(*op as u8),
            &mut |imm, b| b.extend_from_slice(imm),
            &mut |addr, b| backend.emit_label(addr, b),
            &mut bytes,
        );
        bytes
    }

    fn execute(code: &[u8], digit: u8) -> Vec<u8> {
        execute_with_gas(code, digit).0
    }

    fn execute_with_gas(code: &[u8], digit: u8) -> (Vec<u8>, u64) {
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
        (result.output().unwrap().to_vec(), result.gas_used())
    }

    fn push_byte(v: &mut Code, b: BlockId, byte: u8) {
        let i = v.add_inst_to_block(OpCode::PUSH1, None, b);
        v.inst_imm_bytes.insert((i, smallvec![byte]));
    }

    fn straight_block(barrier: OpCode) -> (Code, Vec<BlockId>) {
        use OpCode::*;
        let mut v = Code::default();
        let b = BlockId(0);
        push_byte(&mut v, b, 42);
        for _ in 0..14 {
            v.add_inst_to_block(PUSH0, None, b);
        }
        // Begin a fresh region above fifteen live words.
        v.add_inst_to_block(JUMPDEST, None, b);
        for _ in 0..64 {
            v.add_inst_to_block(DUP15, None, b);
            push_byte(&mut v, b, 7);
            for op in [ADD, PUSH0, MSTORE] {
                v.add_inst_to_block(op, None, b);
            }
        }
        v.add_inst_to_block(barrier, None, b);
        v.add_inst_to_block(POP, None, b);
        push_byte(&mut v, b, 7);
        for op in [PUSH0, MLOAD, ADD, PUSH0, MSTORE] {
            v.add_inst_to_block(op, None, b);
        }
        push_byte(&mut v, b, 32);
        v.add_inst_to_block(PUSH0, None, b);
        v.add_inst_to_block(RETURN, None, b);
        (v, vec![b])
    }

    #[test]
    fn last_push_consumes_the_retained_word() {
        let (v, order) = straight_block(OpCode::DUP15);
        let before = assemble(v, order);
        let (mut v, order) = straight_block(OpCode::DUP15);
        retain_straight(&mut v, &order);
        let after = assemble(v, order);
        assert_eq!(before.len() - after.len(), 64);
        assert!(after.contains(&(OpCode::DUP16 as u8)));
        assert_eq!(execute_with_gas(&before, 0), execute_with_gas(&after, 0));
        assert_eq!(execute(&after, 0)[31], 56);
    }

    #[test]
    fn straight_line_cache_stops_at_deep_reads_or_side_entries() {
        for op in [
            OpCode::DUP16,
            OpCode::SWAP1,
            OpCode::JUMPDEST,
            OpCode::GAS,
            OpCode::PC,
        ] {
            let (mut v, order) = straight_block(op);
            retain_straight(&mut v, &order);
            assert!(
                !v.block_insns(order[0])
                    .any(|i| matches!(v.insts[i], OpCode::DUP2))
            );
        }
    }

    #[test]
    fn independent_regions_retain_their_own_last_push() {
        use OpCode::*;
        let b = BlockId(0);
        let make = || {
            let mut v = Code::default();
            for (byte, n) in [(7, 40), (7, 1), (9, 30)] {
                for _ in 0..n {
                    push_byte(&mut v, b, byte);
                    v.add_inst_to_block(PUSH0, None, b);
                    v.add_inst_to_block(MSTORE, None, b);
                }
                v.add_inst_to_block(JUMPDEST, None, b);
            }
            push_byte(&mut v, b, 32);
            v.add_inst_to_block(PUSH0, None, b);
            v.add_inst_to_block(RETURN, None, b);
            v
        };
        let before = assemble(make(), vec![b]);
        let mut v = make();
        retain_straight(&mut v, &[b]);
        let after = assemble(v, vec![b]);
        assert_eq!(before.len() - after.len(), 39 + 29);
        assert_eq!(execute_with_gas(&before, 0), execute_with_gas(&after, 0));
    }

    #[test]
    fn literal_motion_stops_at_storage_gas_check_labels_fixups_and_depth_limit() {
        use OpCode::*;
        let b = BlockId(0);
        for case in 0..4 {
            let mut v = Code::default();
            for _ in 0..MIN_BLOCK {
                v.add_inst_to_block(JUMPDEST, None, b);
            }
            push_byte(&mut v, b, 7);
            v.add_inst_to_block(POP, None, b);
            match case {
                0 => {
                    for op in [PUSH0, PUSH0, SSTORE] {
                        v.add_inst_to_block(op, None, b);
                    }
                }
                1 => {
                    let target = v.add_inst_to_block(PUSH0, None, b);
                    v.labels.push(Label::Insn(target));
                    v.add_inst_to_block(POP, None, b);
                }
                2 => {
                    let inst = v.add_inst_to_block(PUSH1, None, b);
                    let label = v.labels.push(Label::Block(b));
                    v.fixups.insert((inst, VCodeFixup::Label(label)));
                    v.add_inst_to_block(POP, None, b);
                }
                _ => {
                    for op in [PUSH0, POP] {
                        for _ in 0..16 {
                            v.add_inst_to_block(op, None, b);
                        }
                    }
                }
            }
            push_byte(&mut v, b, 7);
            let before: Vec<_> = v.block_insns(b).collect();
            retain_straight(&mut v, &[b]);
            assert!(v.block_insns(b).eq(before), "case {case}");
        }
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
    fn price_counts_the_swaps_removed_by_selector_hoisting() {
        // Each hoist replaces a dispatch SWAP1 with a deferred POP, saving
        // one gas and no bytes. Retaining one table costs five gas and saves
        // 32 bytes per switch less the initial PUSH32 and final POP.
        // Only positive net costs have a finite break-even point.
        for inputs in 0..=MAX_DEFERRED.min(4) {
            let tables = 1 + inputs.max(1);
            let saving = 32 * tables - 34;
            let gas = 5 - inputs;
            let boundary = (200 * saving).div_ceil(gas);
            for runs in [boundary - 1, boundary] {
                let (mut v, order) = switches(inputs);
                retain_literals(&mut v, &order, RunsTarget::Finite(runs as u64));
                let kept = runs < boundary;
                assert_eq!(
                    v.fixups.values().count(),
                    if kept { 1 } else { tables },
                    "inputs {inputs}, runs {runs}"
                );
                let (orig, original_order) = switches(inputs);
                let revised = assemble(v, order);
                let original = assemble(orig, original_order);
                assert_eq!(
                    original.len() - revised.len(),
                    if kept { saving } else { 0 }
                );
                for pair in [0, 8, 15] {
                    let (expected, before) = execute_with_gas(&original, pair);
                    let (actual, after) = execute_with_gas(&revised, pair);
                    assert_eq!(expected, actual);
                    assert_eq!(after - before, if kept { gas as u64 } else { 0 });
                }
            }
        }
    }

    #[test]
    fn selector_credit_obeys_the_peephole_window_and_block_boundary() {
        let (mut v, order) = switches(1);
        let local_dup = create_inst(&mut v, OpCode::DUP1);
        let pad = create_inst(&mut v, OpCode::ISZERO);
        let mut scan = Scan::new(&v, &order);
        let table = scan
            .sites
            .iter()
            .rposition(|&(_, i)| relative(&v, i).is_some())
            .unwrap();
        // Replace PUSH1 in SWAP1 PUSH1 AND by a DUP of the selector.
        let input = table - 3;
        let block = scan.sites[input].0;
        scan.sites[input + 1].1 = local_dup;
        scan.sites.splice(
            table..table,
            std::iter::repeat_n((block, pad), MAX_SWAP1_HOIST_WINDOW - 3),
        );
        assert!(scan.hoists_table(input));
        scan.sites[input].0 = order[0];
        assert!(!scan.hoists_table(input));
        scan.sites[input].0 = block;
        scan.sites.insert(table, (block, pad));
        assert!(!scan.hoists_table(input));
    }

    #[test]
    fn selector_credit_also_applies_when_only_a_literal_is_retained() {
        let build = || {
            let (mut v, order) = switches(2);
            // Different lane offsets rule out sharing the table itself.
            v.add_inst_to_block(OpCode::NOT, None, order[1]);
            (v, order)
        };
        let (v, order) = build();
        let original = assemble(v, order);
        // The 45 PUSH1s save 42 bytes after setup and cleanup. Two
        // eliminated SWAP1s leave a net cost of 3 gas, breaking even at 2800.
        for (runs, saved, cost) in [(2799, 42, 3), (2800, 0, 0)] {
            let (mut v, order) = build();
            retain_literals(&mut v, &order, RunsTarget::Finite(runs));
            assert_eq!(v.fixups.values().count(), 3);
            let revised = assemble(v, order);
            assert_eq!(original.len() - revised.len(), saved);
            let (expected, before) = execute_with_gas(&original, 0);
            let (actual, after) = execute_with_gas(&revised, 0);
            assert_eq!(actual, expected);
            assert_eq!(after, before + cost);
        }
    }

    #[test]
    fn price_does_not_count_swaps_across_non_hoistable_expressions() {
        // A hash still consumes two words and produces one, but the SWAP1
        // peephole does not cross it. With both swaps still present the
        // 60-byte saving cannot pay for nine gas at 2,000 runs.
        let (mut v, order) = switches(2);
        for &block in &order[1..] {
            let insts: Vec<_> = v.block_insns(block).collect();
            for i in insts {
                if matches!(v.insts[i], OpCode::AND) {
                    v.insts[i] = OpCode::KECCAK256;
                }
            }
        }
        retain_literals(&mut v, &order, RunsTarget::Finite(2000));
        assert_eq!(v.fixups.values().count(), 3);
    }

    #[test]
    fn consumes_two_selectors_and_restores_the_stack() {
        let (v, order) = switches(2);
        let original = assemble(v, order);
        let (mut v, order) = switches(2);
        retain_literals(&mut v, &order, RunsTarget::Finite(500));
        assert_eq!(v.fixups.values().count(), 1);
        // The new DUP lets the peephole hoist the table over both masks.
        assert_eq!(
            order
                .iter()
                .flat_map(|&b| v.block_insns(b))
                .filter(|&i| matches!(v.insts[i], OpCode::SWAP1))
                .count(),
            1
        );
        let compact = assemble(v, order);
        assert!(compact.len() < original.len());
        for pair in 0..=255 {
            assert_eq!(execute(&compact, pair), execute(&original, pair));
        }
    }

    #[test]
    fn outlined_switches_preserve_accumulator_and_consumed_selectors() {
        // The 7 mask is also the retained ladder literal. Its DUP must
        // reach over both the outlined return PC and the hoisted table.
        for mask in [255, 7] {
            let (v, order) = switches_with_mask(2, mask);
            let original = assemble(v, order);
            let (mut v, order) = switches_with_mask(2, mask);
            retain_literals(&mut v, &order, RunsTarget::Finite(200));
            // Three return PCs, three base labels, one retained table.
            assert_eq!(v.fixups.values().count(), 7);
            let outlined = assemble(v, order);
            for pair in 0..=255 {
                assert_eq!(execute(&outlined, pair), execute(&original, pair));
            }
        }
    }

    #[test]
    fn equal_width_different_steps_share_only_the_table() {
        for change_push in [false, true] {
            let (mut v, order) = fixture();
            let first = order[17];
            if change_push {
                let push = v.block_insns(first).nth(1).unwrap();
                v.inst_imm_bytes.get_mut(push).unwrap().1[0] = 13;
            } else {
                let add = v.block_insns(first).last().unwrap();
                v.insts[add] = OpCode::XOR;
            }
            retain_literals(&mut v, &order, RunsTarget::Finite(1));
            assert_eq!(v.fixups.values().count(), 1);
            let bytes = assemble(v, order);
            assert_eq!(
                execute(&bytes, 0)[31],
                if change_push { 216 } else { (105 ^ 7) + 98 }
            );
        }
    }

    #[test]
    fn direct_byte_targets_across_functions() {
        // An entry conditional jumps over the revert and the shared steps.
        // The next block falls through to the test function at layout time.
        use OpCode::*;
        let entry = |padding: usize| {
            let mut v = Code::default();
            let b = BlockId(0);
            for _ in 0..padding {
                v.add_inst_to_block(JUMPDEST, None, b);
            }
            v.add_inst_to_block(PUSH0, None, b);
            v.add_inst_to_block(ISZERO, None, b);
            let dest = v.add_inst_to_block(PUSH0, None, b);
            let label = v.labels.push(Label::Block(BlockId(1)));
            v.fixups.insert((dest, VCodeFixup::Label(label)));
            for op in [JUMPI, PUSH0, PUSH0, REVERT] {
                v.add_inst_to_block(op, None, b);
            }
            v.add_inst_to_block(JUMPDEST, None, BlockId(1));
            LoweredFunction {
                vcode: v,
                block_order: vec![b, BlockId(1)],
            }
        };
        let (v, order) = switches(2);
        let original = assemble(v, order);
        // 8 bytes through the REVERT plus 45 bytes of steps and a 3-byte
        // exit. The entry label at byte 255 is the last valid PUSH1.
        for (padding, base, direct) in [
            (0, Some(0), true),
            (199, Some(0), true),
            (200, Some(0), false),
            (1, None, false),
            (1, Some(256), false),
        ] {
            let (vcode, block_order) = switches(2);
            let mut funcs = vec![
                (FuncRef::from_u32(0), entry(padding)),
                (FuncRef::from_u32(1), LoweredFunction { vcode, block_order }),
            ];
            let mut placed = DirectTable::default();
            retain_section(&mut funcs, (base == Some(0)).then_some(&mut placed), |_| {
                RunsTarget::Finite(200)
            });
            assert_eq!(!placed.targets.is_empty(), direct);
            let has_table_fixup = funcs[1]
                .1
                .vcode
                .fixups
                .values()
                .any(|(_, f)| matches!(f, VCodeFixup::JumpTable(_)));
            assert_eq!(has_table_fixup, !direct);
            // A caller that gave no placement guarantee may relocate the
            // result. Start execution with a jump to its new entry address.
            let offset = base.unwrap_or(256);
            let mut bytes = Vec::new();
            if offset != 0 {
                bytes.extend([PUSH2 as u8, 1, 0, JUMP as u8]);
                bytes.resize(offset as usize, 0);
            }
            bytes.extend(assemble_funcs(
                funcs
                    .into_iter()
                    .map(|(f, c)| (f, c.vcode, c.block_order))
                    .collect(),
                offset,
            ));
            for pair in 0..=255 {
                assert_eq!(execute(&bytes, pair), execute(&original, pair));
            }
        }
    }

    #[test]
    fn direct_table_requires_a_stable_prefix_and_a_terminal() {
        use OpCode::*;
        for terminal in [STOP, JUMPDEST] {
            let (mut v, order) = switches(2);
            let mut entry = LoweredFunction {
                vcode: Code::default(),
                block_order: vec![BlockId(0)],
            };
            if matches!(terminal, STOP) {
                let push = entry.vcode.add_inst_to_block(PUSH0, None, BlockId(0));
                let label = entry
                    .vcode
                    .labels
                    .push(Label::Function(FuncRef::from_u32(1)));
                entry.vcode.fixups.insert((push, VCodeFixup::Label(label)));
            }
            entry.vcode.add_inst_to_block(terminal, None, BlockId(0));
            let mut placed = DirectTable::default();
            let mut slot = Some(EntrySlot {
                entry: &mut entry,
                caller: FuncRef::from_u32(1),
                direct: &mut placed,
            });
            retain_region(&mut v, &order, RunsTarget::Finite(200), &mut slot);
            assert!(slot.is_some());
            assert_eq!(v.fixups.values().count(), 7);
        }
    }

    #[test]
    fn outer_read_after_a_deferred_selector_respects_dup16() {
        for (read, tables) in [(OpCode::DUP14, 1), (OpCode::DUP15, 2)] {
            let (mut v, order) = switches(2);
            // Replace the third accumulator load's address with an outer
            // read. One selector has been deferred by the second dispatch.
            let load = v.block_insns(order[32]).nth(3).unwrap();
            assert!(matches!(v.insts[load], OpCode::PUSH0));
            v.insts[load] = read;
            retain_literals(&mut v, &order, RunsTarget::Finite(200));
            assert_eq!(v.fixups.values().count(), tables);
            assert!(matches!(v.insts[load], OpCode::DUP16));
        }
    }

    #[test]
    fn splits_before_an_excess_deferred_input() {
        let (v, order) = switches(5);
        let original = assemble(v, order);
        let (mut v, order) = switches(5);
        retain_literals(&mut v, &order, RunsTarget::Finite(200));
        // Five dispatches share a table, and the sixth uses its own.
        assert_eq!(
            v.fixups
                .values()
                .filter(|(_, f)| matches!(f, VCodeFixup::JumpTable(_)))
                .count(),
            2
        );
        let compact = assemble(v, order);
        for pair in [0, 0x03, 0x37, 0xf0, 0xff] {
            assert_eq!(execute(&compact, pair), execute(&original, pair));
        }
    }

    #[test]
    fn reserves_stack_for_constants_deferred_inputs_and_return_pc() {
        let fits = |words| {
            let mut vcode = Code::default();
            let block = BlockId(0);
            for _ in 0..words {
                vcode.add_inst_to_block(OpCode::PUSH0, None, block);
            }
            for _ in 0..words {
                vcode.add_inst_to_block(OpCode::POP, None, block);
            }
            let f = LoweredFunction {
                vcode,
                block_order: vec![block],
            };
            fits_stack(&[(FuncRef::from_u32(0), f)], 0)
        };
        let available = 1024 - LIMIT - MAX_DEFERRED - 1;
        assert!(fits(available));
        assert!(!fits(available + 1));
    }

    #[test]
    fn speed_price_requires_substantial_savings() {
        let (mut v, order) = fixture();
        let before = v.insts.len();
        retain_literals(&mut v, &order, SPEED_PRICE);
        assert_eq!(v.insts.len(), before);
        assert!(!SPEED_PRICE.pays(-5, -250));
        assert!(SPEED_PRICE.pays(-5, -251));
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
        for case in 0..6 {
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
                5 => {
                    let push = v.block_insns(first).nth(1).unwrap();
                    v.insts[push] = OpCode::SWAP1;
                    v.inst_imm_bytes.remove(push);
                }
                _ => unreachable!(),
            }
            let scan = Scan::new(&v, &order);
            let pos = scan
                .sites
                .iter()
                .position(|&(_, i)| relative(&v, i).is_some())
                .unwrap();
            assert_eq!(scan.switch(scan.start(pos), pos, 0), None);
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
        // With one spare slot the table saves 30 bytes vs 27 for the literal.
        assert_eq!(v.fixups.values().count(), 1);
    }

    #[test]
    fn count_only_sequential_entry_calls() {
        for (body, expected) in [
            ("call %helper; return;", None),
            ("call %helper; call %helper; call %helper; return;", Some(3)),
            (
                "call %helper; br v0 block1 block2; block1: call %helper; call %helper; return; block2: return;",
                Some(3),
            ),
            (
                "br v0 block1 block2; block1: call %helper; return; block2: call %helper; return;",
                None,
            ),
            (
                "call %helper; jump block1; block1: call %helper; br v0 block1 block2; block2: return;",
                None,
            ),
        ] {
            let body = body.replace("; ", ";\n    ").replace(": ", ":\n    ");
            let source = format!(
                r#"target = "evm-ethereum-osaka"
func private %helper() {{
block0:
    return;
}}
func public %entry(v0.i1) {{
block0:
    {body}
}}
"#
            );
            let module = sonatina_parser::parse_module(&source).unwrap().module;
            let entry = module
                .funcs()
                .into_iter()
                .find(|&f| module.ctx.func_sig(f, |s| s.name() == "entry"))
                .unwrap();
            let counts = module.func_store.view(entry, sequential_calls);
            assert_eq!(counts.values().next().copied(), expected, "{body}");
        }
    }

    #[test]
    fn price_runtime_only_for_repeated_hot_private_calls() {
        use RunsTarget::{Finite, MaxRuntime};
        let price = |runs, count| helper_price(runs, Linkage::Private, FuncHints::empty(), count);
        // Save 5768 bytes once at a cost of 400 gas per invocation.
        assert!(price(Finite(961), 3).pays(-400, -5768));
        assert!(!price(Finite(962), 3).pays(-400, -5768));
        assert!(price(Finite(962), 1).pays(-400, -5768));
        assert_eq!(price(Finite(0), 3), Finite(0));
        assert_eq!(price(MaxRuntime, 3), MaxRuntime);
        assert_eq!(price(Finite(u64::MAX), 3), Finite(u64::MAX));
        assert_eq!(
            helper_price(Finite(320), Linkage::Private, FuncHints::COLD, 3),
            Finite(20)
        );
        assert_eq!(
            helper_price(Finite(320), Linkage::Public, FuncHints::empty(), 3),
            Finite(320)
        );
    }

    fn compile_for(
        profile: LateCleanupProfile,
        source: &str,
        runs: Option<RunsTarget>,
        record: bool,
    ) -> crate::object::SectionArtifact {
        use crate::isa::evm::{EvmCostPolicy, test_util::osaka_backend};
        let parsed = sonatina_parser::parse_module(source).unwrap();
        let mut backend = osaka_backend()
            .with_late_cleanup_profile(profile)
            .with_lowering_record(record);
        if let Some(target) = runs {
            backend = backend.with_cost_policy(EvmCostPolicy::for_target(target));
        }
        let opts = crate::object::CompileOptions {
            emit_lowering: record,
            ..Default::default()
        };
        let art =
            crate::object::compile_object(&parsed.module, &backend, "Contract", &opts).unwrap();
        art.sections
            .into_iter()
            .find(|(n, _)| n.0 == "runtime")
            .unwrap()
            .1
    }

    #[test]
    fn straight_line_literals_from_ir() {
        use std::fmt::Write;

        let mut src = String::from(
            r#"target = "evm-ethereum-osaka"
evm_fixed_memory_limit = 0x100
func public %entry() {
block0:
"#,
        );
        for addr in 160..224 {
            writeln!(src, "    evm_mstore8 {addr}.i256 7.i256;").unwrap();
        }
        src.push_str(
            "    evm_return 160.i256 64.i256;
}
object @Contract { section runtime { entry %entry; } }
",
        );
        let original = compile_for(LateCleanupProfile::Off, &src, None, false).bytes;
        let expected = execute_with_gas(&original, 0);
        assert_eq!(expected.0, vec![7; 64]);
        for (profile, runs) in [
            (LateCleanupProfile::Speed, None),
            (LateCleanupProfile::Size, None),
            (LateCleanupProfile::Speed, Some(RunsTarget::MaxRuntime)),
        ] {
            let optimized = compile_for(profile, &src, runs, true).bytes;
            assert_eq!(execute_with_gas(&optimized, 0), expected);
            assert_eq!(optimized.len() + 63, original.len());
        }
    }

    // The two low nibbles independently select the starting steps of
    // two hash chains. Each fallthrough arm feeds a phi in the next step.
    #[test]
    fn repeated_switches_from_ir() {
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
        let compile = |source: &str, runs, record| {
            compile_for(LateCleanupProfile::Speed, source, runs, record)
        };
        let full = compile(&src, Some(RunsTarget::MaxRuntime), false).bytes;
        // Small ladders cannot justify setup at the default speed price.
        assert_eq!(compile(&src, None, false).bytes, full);
        let compact = compile(&src, Some(RunsTarget::Finite(1000)), false).bytes;
        let runs = Some(RunsTarget::Finite(200));
        let outlined = compile(&src, runs, false).bytes;
        // An early revert leaves room for a direct table in the entry.
        let wrapper = src.replace(
            "func public %entry() {",
            r#"func public %entry() {
block0:
    v0.i256 = evm_call_value;
    v1.i1 = eq v0 0.i256;
    br v1 block2 block1;
block1:
    evm_revert 0.i256 0.i256;
block2:
    call %chains;
    evm_stop;
}
func private %chains() {"#,
        );
        let direct = compile(&wrapper, runs, false).bytes;
        // Implicit size and zero runs should both outline the ladders.
        for (source, expected) in [(&src, &outlined), (&wrapper, &direct)] {
            for price in [None, Some(RunsTarget::Finite(0))] {
                let art = compile_for(LateCleanupProfile::Size, source, price, true);
                assert_eq!(&art.bytes, expected);
            }
        }
        use crate::object::lowering::CodeLabel;
        // Each ladder has 15 steps. Relative dispatch moves the second
        // ladder to the first. Direct dispatch moves both into the entry.
        for (source, bytes, owner, count) in [
            (&src, &outlined, "entry", 15),
            (&wrapper, &direct, "chains", 30),
        ] {
            let artifact = compile(source, runs, true);
            assert_eq!(&artifact.bytes, bytes);
            let record = artifact.lowering.unwrap();
            for (from, to) in &record.redirects {
                for label in [from, to] {
                    if let CodeLabel::Block { func, block } = label {
                        assert!(
                            record
                                .funcs
                                .iter()
                                .any(|f| &f.name == func
                                    && f.blocks.iter().any(|b| b.block == *block)),
                            "unknown block in {label:?}"
                        );
                    }
                }
            }
            let redirects = record
                .redirects
                .iter()
                .filter(|(from, to)| {
                    matches!(from, CodeLabel::Block { func, .. } if func == owner)
                        && matches!(
                            (owner, to),
                            ("chains", CodeLabel::Inst) | ("entry", CodeLabel::Block { .. })
                        )
                })
                .count();
            assert_eq!(redirects, count, "{:?}", record.redirects);
        }
        let tables = |bytes: &[u8]| {
            let mut pc = 0;
            let mut count = 0;
            while pc < bytes.len() {
                let op = bytes[pc];
                count += usize::from(op == OpCode::PUSH32 as u8);
                pc += 1 + if (0x60..=0x7f).contains(&op) {
                    usize::from(op - 0x5f)
                } else {
                    0
                };
            }
            count
        };
        assert_eq!(tables(&full), 2);
        assert_eq!(tables(&compact), 1);
        assert!(compact.len() + 100 <= full.len());
        // Without outlining, both dispatches still use PC + ADD + JUMP.
        assert_eq!(
            compact
                .windows(3)
                .filter(|w| *w == [0x58, 0x01, 0x56])
                .count(),
            2
        );
        assert_eq!(tables(&outlined), 1);
        assert!(outlined.len() + 100 <= compact.len());
        for digit in 0..=255 {
            let expected = execute(&full, digit);
            assert_eq!(execute(&compact, digit), expected);
            assert_eq!(execute(&outlined, digit), expected);
            assert_eq!(execute(&direct, digit), expected);
        }
    }
}
