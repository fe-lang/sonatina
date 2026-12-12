use std::iter;

use rustc_hash::{FxHashMap, FxHashSet};
use sonatina_ir::{
    BlockId, Function, InstId, InstSetExt, Module,
    cfg::ControlFlowGraph,
    inst::{control_flow::BranchKind, data::SymbolRef, evm::machine_inst_set::EvmMachineInstKind},
    isa::{Isa, evm::EvmMachine},
    module::FuncRef,
};

use crate::{
    domtree::DomTree,
    loop_analysis::LoopTree,
    machinst::vcode::{Label, VCode, VCodeFixup, VCodeInst},
    stackalloc::{Allocator, StackifyAlloc},
};
use cranelift_entity::{EntityList, SecondaryMap};

use super::super::{
    OpCode,
    machine::lazy_frame::{FrameSite, FrameSummary},
};

pub(crate) fn compute_function_entry_jump_targets(
    module: &Module,
    funcs: &[FuncRef],
) -> FxHashSet<FuncRef> {
    let funcs_set: FxHashSet<FuncRef> = funcs.iter().copied().collect();
    let mut targets = FxHashSet::default();
    let evm_inst_set = EvmMachine::new(module.ctx.triple).inst_set();

    for &func_ref in funcs {
        module.func_store.view(func_ref, |function| {
            for block in function.layout.iter_block() {
                for inst in function.layout.iter_inst(block) {
                    match evm_inst_set.resolve_inst(function.dfg.inst(inst)) {
                        EvmMachineInstKind::Call(call) => {
                            let callee = *call.callee();
                            if funcs_set.contains(&callee) {
                                targets.insert(callee);
                            }
                        }
                        EvmMachineInstKind::GetFunctionPtr(get_fn) => {
                            let func = *get_fn.func();
                            if funcs_set.contains(&func) {
                                targets.insert(func);
                            }
                        }
                        EvmMachineInstKind::SymAddr(sym_addr) => {
                            if let SymbolRef::Func(func) = sym_addr.sym()
                                && funcs_set.contains(func)
                            {
                                targets.insert(*func);
                            }
                        }
                        _ => {}
                    }
                }
            }
        });
    }

    targets
}

pub(crate) fn referenced_insn_label_targets(vcode: &VCode<OpCode>) -> FxHashSet<VCodeInst> {
    let mut targets = FxHashSet::default();
    for (_, fixup) in vcode.fixups.values() {
        match fixup {
            VCodeFixup::Label(label) => {
                if let Label::Insn(inst) = vcode.labels[*label] {
                    targets.insert(inst);
                }
            }
            VCodeFixup::JumpTable(jt) => {
                for &label in jt.labels() {
                    if let Label::Insn(inst) = vcode.labels[label] {
                        targets.insert(inst);
                    }
                }
            }
            VCodeFixup::Sym(_) => {}
        }
    }
    targets
}

fn referenced_block_label_targets(vcode: &VCode<OpCode>) -> FxHashSet<BlockId> {
    let mut targets = FxHashSet::default();
    for (_, fixup) in vcode.fixups.values() {
        match fixup {
            VCodeFixup::Label(label) => {
                if let Label::Block(block) = vcode.labels[*label] {
                    targets.insert(block);
                }
            }
            VCodeFixup::JumpTable(jt) => {
                for &label in jt.labels() {
                    if let Label::Block(block) = vcode.labels[label] {
                        targets.insert(block);
                    }
                }
            }
            VCodeFixup::Sym(_) => {}
        }
    }
    targets
}

fn prepend_block_inst(vcode: &mut VCode<OpCode>, block: BlockId, op: OpCode) -> VCodeInst {
    let inst = vcode.insts.push(op);
    vcode.inst_ir[inst] = None.into();

    let existing: Vec<_> = vcode.block_insns(block).collect();
    let mut list: EntityList<VCodeInst> = Default::default();
    list.push(inst, &mut vcode.insts_pool);
    for inst in existing {
        list.push(inst, &mut vcode.insts_pool);
    }
    vcode.blocks[block] = list;

    inst
}

fn ensure_block_starts_with_jumpdest(vcode: &mut VCode<OpCode>, block: BlockId) {
    if vcode
        .block_insns(block)
        .next()
        .is_some_and(|inst| (vcode.insts[inst] as u8) == (OpCode::JUMPDEST as u8))
    {
        return;
    }

    prepend_block_inst(vcode, block, OpCode::JUMPDEST);
}

pub(crate) fn materialize_jumpdests(
    vcode: &mut VCode<OpCode>,
    function: &Function,
    block_order: &[BlockId],
    function_entry_jumpdest: bool,
) {
    let jump_targets = referenced_block_label_targets(vcode);
    let entry = function.layout.entry_block();

    for &block in block_order {
        if jump_targets.contains(&block) || (Some(block) == entry && function_entry_jumpdest) {
            ensure_block_starts_with_jumpdest(vcode, block);
        }
    }
}

#[derive(Default)]
pub(crate) struct LateBlockAliasPlan {
    pub(crate) aliases: FxHashMap<BlockId, BlockId>,
    pub(crate) emitted_block_order: Vec<BlockId>,
}

pub(crate) fn compute_late_block_alias_plan(
    function: &Function,
    alloc: &StackifyAlloc,
    frame_summary: &FrameSummary,
    block_order: &[BlockId],
) -> LateBlockAliasPlan {
    let mut raw_alias_targets: SecondaryMap<BlockId, Option<BlockId>> = SecondaryMap::new();
    let entry = function.layout.entry_block();

    for &block in block_order {
        let Some(term) = block_trampoline_jump_inst(function, block) else {
            continue;
        };

        if Some(block) == entry
            || !alloc.pre_inst(term).is_empty()
            || !alloc.post_inst(term).is_empty()
            || lazy_frame_mentions_trampoline_site(frame_summary, block, term)
        {
            continue;
        }

        let dest = match function
            .dfg
            .branch_info(term)
            .expect("trampoline jump missing branch info")
            .branch_kind()
        {
            BranchKind::Jump(jump) => *jump.dest(),
            BranchKind::Br(_) | BranchKind::BrTable(_) => unreachable!("non-jump trampoline"),
        };
        raw_alias_targets[block] = Some(dest);
    }

    let mut aliases = FxHashMap::default();
    for &block in block_order {
        if raw_alias_targets[block].is_none() {
            continue;
        }

        let mut seen = FxHashSet::default();
        let mut cur = block;
        let canonical = loop {
            if !seen.insert(cur) {
                break None;
            }

            match raw_alias_targets[cur] {
                Some(next) => cur = next,
                None => break Some(cur),
            }
        };

        if let Some(canonical) = canonical
            && canonical != block
        {
            aliases.insert(block, canonical);
        }
    }

    let emitted_block_order = block_order
        .iter()
        .copied()
        .filter(|block| !aliases.contains_key(block))
        .collect();

    LateBlockAliasPlan {
        aliases,
        emitted_block_order,
    }
}

/// The order to emit `function`'s reachable blocks in: the reverse postorder
/// of [`ControlFlowGraph::post_order`]'s walk, except at a `br` whose nonzero
/// destination enters a loop nested directly in the branch's own loop (or an
/// outermost loop, for a branch in none), as the loop's header or a block
/// that jumps to it. The walk then takes that destination first, so the zero
/// destination follows the branch, where `JUMPI` falls through:
///
/// - For a guard around the nested loop, the zero destination skips it, and
///   the nested loop's blocks come before the code both reach, so the nested
///   loop's exit falls into that code instead of jumping past the skip.
/// - For a top-tested loop header whose body enters the nested loop, the zero
///   destination is the exit, and the header enters its body without
///   inverting its condition on every iteration.
///
/// Taken in block order, which follows the IR layout, either could go the
/// other way.
pub(crate) fn evm_emission_block_order(function: &Function) -> Vec<BlockId> {
    let mut cfg = ControlFlowGraph::new();
    cfg.compute(function);
    let mut dom = DomTree::new();
    dom.compute(&cfg);
    let mut loops = LoopTree::new();
    loops.compute(&cfg, &dom);
    let loop_entry = |block: BlockId| {
        let term = function.layout.last_inst_of(block)?;
        let BranchKind::Br(br) = function.dfg.branch_info(term)?.branch_kind() else {
            return None;
        };
        let dest = *br.nz_dest();
        let header = block_jump_dest(function, dest).unwrap_or(dest);
        let lp = loops.loop_of_block(header)?;
        (loops.loop_header(lp) == header && loops.parent_loop(lp) == loops.loop_of_block(block))
            .then_some(dest)
    };

    let Some(entry) = cfg.entry() else {
        return Vec::new();
    };
    // As in `CfgPostOrder`: 0 unvisited, 1 visited, 2 finished, and the walk
    // takes the successor pushed last first.
    let mut state: SecondaryMap<BlockId, u8> = SecondaryMap::new();
    let mut stack = vec![entry];
    let mut order = Vec::new();
    while let Some(&block) = stack.last() {
        if state[block] == 0 {
            state[block] = 1;
            let loop_dest = loop_entry(block);
            let unvisited = |succ: &BlockId| state[*succ] == 0;
            stack.extend(
                cfg.succs_of(block)
                    .copied()
                    .filter(|succ| unvisited(succ) && Some(*succ) != loop_dest),
            );
            stack.extend(loop_dest.filter(unvisited));
        } else {
            stack.pop();
            if state[block] == 1 {
                state[block] = 2;
                order.push(block);
            }
        }
    }
    order.reverse();
    order
}

pub(crate) fn rewrite_evm_local_fallthrough_layout(
    function: &Function,
    aliases: &FxHashMap<BlockId, BlockId>,
    mut emitted_block_order: Vec<BlockId>,
    prefer_speed: bool,
) -> Vec<BlockId> {
    if emitted_block_order.len() < 3 {
        return emitted_block_order;
    }

    let mut cfg = ControlFlowGraph::new();
    cfg.compute(function);

    let mut dom = DomTree::new();
    dom.compute(&cfg);

    let mut loops = LoopTree::new();
    loops.compute(&cfg, &dom);

    let mut idx = 0;
    while idx + 1 < emitted_block_order.len() {
        let header = emitted_block_order[idx];
        let second = emitted_block_order[idx + 1];
        let third = emitted_block_order.get(idx + 2).copied();
        if let Some(third) = third
            && (is_hot_loop_header_fallthrough_candidate(
                function, &cfg, &loops, aliases, header, second, third,
            ) || is_loop_header_no_invert_candidate(
                function, &cfg, &loops, aliases, header, second, third,
            ) || (!prefer_speed
                && is_local_diamond_no_invert_candidate(
                    function,
                    aliases,
                    &emitted_block_order,
                    idx,
                )))
        {
            tracing::trace!(
                header = header.0,
                second = second.0,
                third = third.0,
                "rewrote local EVM fallthrough layout"
            );
            emitted_block_order.swap(idx + 1, idx + 2);
            idx += 3;
        } else if prefer_speed
            && let Some(exit_region) = later_loop_header_no_invert_exit_region(
                function,
                &cfg,
                &loops,
                aliases,
                &emitted_block_order,
                idx,
            )
        {
            let exit = emitted_block_order[exit_region.start];
            let exit_blocks: Vec<_> = emitted_block_order.drain(exit_region).collect();
            tracing::trace!(
                header = header.0,
                body = second.0,
                exit = exit.0,
                "moved local EVM loop exit before loop body"
            );
            for (offset, block) in exit_blocks.into_iter().enumerate() {
                emitted_block_order.insert(idx + 1 + offset, block);
            }
            idx += 3;
        } else {
            idx += 1;
        }
    }

    if prefer_speed {
        place_loop_back_edge_trampolines(function, &loops, aliases, &mut emitted_block_order);
    }
    emitted_block_order
}

/// Moves a loop's back-edge trampoline to just before the loop header.
///
/// A bottom-tested loop's back edge is critical, so it is split into a block
/// that only jumps to the header. When the latch's stack needs reordering
/// for the header, the trampoline keeps that shuffle and is not aliased
/// away, and every iteration pays its `PUSH`/`JUMP`. Placed before the
/// header, it falls through instead. The header's old layout predecessor
/// then jumps to the header, which costs a jump once per loop entry rather
/// than once per iteration, so this is a speed-only rewrite.
fn place_loop_back_edge_trampolines(
    function: &Function,
    loops: &LoopTree,
    aliases: &FxHashMap<BlockId, BlockId>,
    emitted_block_order: &mut Vec<BlockId>,
) {
    let trampolines: Vec<_> = emitted_block_order
        .iter()
        .filter_map(|&block| {
            block_trampoline_jump_inst(function, block)?;
            let header = canonical_block_alias_target(aliases, block_jump_dest(function, block)?);
            let lp = loops.loop_of_block(header)?;
            // A block jumping to itself is an infinite loop, not a back edge
            // into another block.
            (header != block && loops.loop_header(lp) == header && loops.is_in_loop(block, lp))
                .then_some((block, header, lp))
        })
        .collect();

    // Link the order, so that each lookup and move takes constant time.
    let mut prev: SecondaryMap<BlockId, Option<BlockId>> = SecondaryMap::new();
    let mut next: SecondaryMap<BlockId, Option<BlockId>> = SecondaryMap::new();
    for pair in emitted_block_order.windows(2) {
        next[pair[0]] = Some(pair[1]);
        prev[pair[1]] = Some(pair[0]);
    }
    // A header can be fallen into from one trampoline only, and the function's
    // first block cannot be fallen into at all.
    let mut placed_headers: FxHashSet<_> = trampolines
        .iter()
        .filter(|&&(trampoline, header, _)| prev[header].is_none_or(|block| block == trampoline))
        .map(|&(_, header, _)| header)
        .collect();
    for (trampoline, header, lp) in trampolines {
        // The first block stays first.
        let Some(before) = prev[trampoline] else {
            continue;
        };
        let after = next[trampoline];
        // Moving a trampoline its layout predecessor falls into along the
        // trampoline's own edge gains nothing, since the predecessor then
        // jumps to it instead: a jump, a default `br_table` edge, or a
        // branch's zero edge, unless the branch's nonzero target becomes its
        // fallthrough. A trampoline on a branch's nonzero edge moves when the
        // zero edge leaves the loop: the branch jumps to the trampoline every
        // iteration either way, and only the exit may gain a jump. A zero
        // edge that stays in the loop would gain a jump every iteration, so
        // then the trampoline stays unless the zero target becomes the
        // fallthrough.
        let canonical = |block| canonical_block_alias_target(aliases, block);
        let breaks_fallthrough = function
            .layout
            .last_inst_of(before)
            .and_then(|term| function.dfg.branch_info(term))
            .is_some_and(|branch| match branch.branch_kind() {
                BranchKind::Jump(jump) => canonical(*jump.dest()) == trampoline,
                BranchKind::Br(br) => {
                    let (nz_dest, z_dest) = (canonical(*br.nz_dest()), canonical(*br.z_dest()));
                    (z_dest == trampoline && Some(nz_dest) != after)
                        || (nz_dest == trampoline
                            && Some(z_dest) != after
                            && loops.is_in_loop(z_dest, lp))
                }
                BranchKind::BrTable(table) => table
                    .default()
                    .is_some_and(|dest| canonical(dest) == trampoline),
            });
        if breaks_fallthrough || !placed_headers.insert(header) {
            continue;
        }
        next[before] = after;
        if let Some(after) = after {
            prev[after] = Some(before);
        }
        let header_prev = prev[header].expect("header is not the first block");
        next[header_prev] = Some(trampoline);
        prev[trampoline] = Some(header_prev);
        next[trampoline] = Some(header);
        prev[header] = Some(trampoline);
    }
    *emitted_block_order =
        iter::successors(Some(emitted_block_order[0]), |&block| next[block]).collect();
}

fn is_local_diamond_no_invert_candidate(
    function: &Function,
    aliases: &FxHashMap<BlockId, BlockId>,
    emitted_block_order: &[BlockId],
    header_idx: usize,
) -> bool {
    let Some((&header, rest)) = emitted_block_order[header_idx..].split_first() else {
        return false;
    };
    let [nz_fallthrough, z_fallthrough, continuation, ..] = rest else {
        return false;
    };

    if [header, *nz_fallthrough, *z_fallthrough, *continuation]
        .into_iter()
        .any(|block| canonical_block_alias_target(aliases, block) != block)
    {
        return false;
    }

    let Some(header_term) = function.layout.last_inst_of(header) else {
        return false;
    };
    let Some(header_branch) = function.dfg.branch_info(header_term) else {
        return false;
    };
    let BranchKind::Br(br) = header_branch.branch_kind() else {
        return false;
    };
    if *br.nz_dest() != *nz_fallthrough || *br.z_dest() != *z_fallthrough {
        return false;
    }

    block_jump_dest(function, *nz_fallthrough) == Some(*continuation)
        && block_jump_dest(function, *z_fallthrough) == Some(*continuation)
}

fn later_loop_header_no_invert_exit_region(
    function: &Function,
    cfg: &ControlFlowGraph,
    loops: &LoopTree,
    aliases: &FxHashMap<BlockId, BlockId>,
    emitted_block_order: &[BlockId],
    header_idx: usize,
) -> Option<std::ops::Range<usize>> {
    let header = emitted_block_order[header_idx];
    let body = emitted_block_order[header_idx + 1];
    if [header, body]
        .into_iter()
        .any(|block| canonical_block_alias_target(aliases, block) != block)
    {
        return None;
    }

    let lp = loops.loop_of_block(header)?;
    if loops.loop_header(lp) != header
        || !loops.is_in_loop(body, lp)
        || cfg.pred_num_of(body) != 1
        || cfg.preds_as_slice(body) != [header]
    {
        return None;
    }

    let header_term = function.layout.last_inst_of(header)?;
    let header_branch = function.dfg.branch_info(header_term)?;
    let BranchKind::Br(br) = header_branch.branch_kind() else {
        return None;
    };
    if canonical_block_alias_target(aliases, *br.nz_dest()) != body {
        return None;
    }
    let exit = canonical_block_alias_target(aliases, *br.z_dest());
    if loops.is_in_loop(exit, lp) {
        return None;
    }

    let exit_idx = emitted_block_order
        .iter()
        .enumerate()
        .skip(header_idx + 2)
        .find_map(|(idx, &block)| (block == exit).then_some(idx))?;

    let moved_region = &emitted_block_order[header_idx + 1..exit_idx];
    if moved_region
        .iter()
        .any(|&block| canonical_block_alias_target(aliases, block) != block)
        || moved_region
            .iter()
            .any(|&block| !loops.is_in_loop(block, lp) || block_branches_to(function, block, exit))
    {
        return None;
    }

    let mut exit_end = exit_idx + 1;
    if let Some(&next) = emitted_block_order.get(exit_end)
        && canonical_block_alias_target(aliases, next) == next
        && !loops.is_in_loop(next, lp)
        && block_branches_to(function, exit, next)
    {
        exit_end += 1;
    }

    Some(exit_idx..exit_end)
}

fn is_hot_loop_header_fallthrough_candidate(
    function: &Function,
    cfg: &ControlFlowGraph,
    loops: &LoopTree,
    aliases: &FxHashMap<BlockId, BlockId>,
    header: BlockId,
    exit: BlockId,
    body: BlockId,
) -> bool {
    if [header, exit, body]
        .into_iter()
        .any(|block| canonical_block_alias_target(aliases, block) != block)
    {
        return false;
    }

    let Some(lp) = loops.loop_of_block(header) else {
        return false;
    };
    if loops.loop_header(lp) != header
        || !loops.is_in_loop(body, lp)
        || loops.is_in_loop(exit, lp)
        || cfg.pred_num_of(body) != 1
        || cfg.preds_as_slice(body) != [header]
    {
        return false;
    }

    let Some(header_term) = function.layout.last_inst_of(header) else {
        return false;
    };
    let Some(body_term) = function.layout.last_inst_of(body) else {
        return false;
    };
    if function
        .layout
        .iter_inst(body)
        .any(|inst| function.dfg.is_phi(inst))
    {
        return false;
    }

    let Some(header_branch) = function.dfg.branch_info(header_term) else {
        return false;
    };
    let BranchKind::Br(br) = header_branch.branch_kind() else {
        return false;
    };
    if canonical_block_alias_target(aliases, *br.nz_dest()) != exit
        || canonical_block_alias_target(aliases, *br.z_dest()) != body
    {
        return false;
    }

    let Some(body_branch) = function.dfg.branch_info(body_term) else {
        return false;
    };
    let BranchKind::Jump(jump) = body_branch.branch_kind() else {
        return false;
    };

    canonical_block_alias_target(aliases, *jump.dest()) == header
}

fn is_loop_header_no_invert_candidate(
    function: &Function,
    cfg: &ControlFlowGraph,
    loops: &LoopTree,
    aliases: &FxHashMap<BlockId, BlockId>,
    header: BlockId,
    body: BlockId,
    exit: BlockId,
) -> bool {
    if [header, body, exit]
        .into_iter()
        .any(|block| canonical_block_alias_target(aliases, block) != block)
    {
        return false;
    }

    let Some(lp) = loops.loop_of_block(header) else {
        return false;
    };
    if loops.loop_header(lp) != header
        || !loops.is_in_loop(body, lp)
        || loops.is_in_loop(exit, lp)
        || cfg.pred_num_of(body) != 1
        || cfg.preds_as_slice(body) != [header]
    {
        return false;
    }

    let Some(header_term) = function.layout.last_inst_of(header) else {
        return false;
    };
    let Some(body_term) = function.layout.last_inst_of(body) else {
        return false;
    };
    if function
        .layout
        .iter_inst(body)
        .any(|inst| function.dfg.is_phi(inst))
    {
        return false;
    }

    let Some(header_branch) = function.dfg.branch_info(header_term) else {
        return false;
    };
    let BranchKind::Br(br) = header_branch.branch_kind() else {
        return false;
    };
    if canonical_block_alias_target(aliases, *br.nz_dest()) != body
        || canonical_block_alias_target(aliases, *br.z_dest()) != exit
    {
        return false;
    }

    let Some(body_branch) = function.dfg.branch_info(body_term) else {
        return false;
    };
    !body_branch.dests().contains(&exit)
}

fn block_branches_to(function: &Function, block: BlockId, dest: BlockId) -> bool {
    function
        .layout
        .last_inst_of(block)
        .and_then(|term| function.dfg.branch_info(term))
        .is_some_and(|branch| branch.dests().contains(&dest))
}

fn block_jump_dest(function: &Function, block: BlockId) -> Option<BlockId> {
    let branch = function
        .layout
        .last_inst_of(block)
        .and_then(|term| function.dfg.branch_info(term))?;
    let BranchKind::Jump(jump) = branch.branch_kind() else {
        return None;
    };
    Some(*jump.dest())
}

fn canonical_block_alias_target(aliases: &FxHashMap<BlockId, BlockId>, block: BlockId) -> BlockId {
    let mut block = block;
    while let Some(&next) = aliases.get(&block) {
        if next == block {
            break;
        }
        block = next;
    }
    block
}

fn block_trampoline_jump_inst(function: &Function, block: BlockId) -> Option<InstId> {
    let term = function.layout.last_inst_of(block)?;
    if !matches!(
        function.dfg.branch_info(term)?.branch_kind(),
        BranchKind::Jump(_)
    ) {
        return None;
    }
    if function
        .layout
        .iter_inst(block)
        .any(|inst| function.dfg.is_phi(inst))
    {
        return None;
    }
    if function
        .layout
        .iter_inst(block)
        .filter(|&inst| !function.dfg.is_phi(inst))
        .count()
        != 1
    {
        return None;
    }

    Some(term)
}

fn lazy_frame_mentions_trampoline_site(
    frame_summary: &FrameSummary,
    block: BlockId,
    term: InstId,
) -> bool {
    let Some(plan) = frame_summary.lowering.as_ref() else {
        return false;
    };

    [FrameSite::BlockEntry(block), FrameSite::PreInst(term)]
        .into_iter()
        .any(|site| {
            plan.enter_before_site(site)
                || plan.exit_before_site(site)
                || plan.exit_after_site(site)
        })
}
