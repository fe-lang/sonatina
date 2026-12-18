use cranelift_entity::SecondaryMap;
use sonatina_ir::{
    BlockId, ControlFlowGraph, Function, InstId, Value, ValueId,
    inst::{control_flow, downcast, evm},
};
use sonatina_triple::Architecture;

use crate::{bitset::BitSet, domtree::DomTree, loop_analysis::LoopTree};

#[derive(Debug, Default)]
pub struct CodeSink;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct SinkPlan {
    inst: InstId,
    before: InstId,
    /// Whether `inst` joins the condition chain of the block of `before`.
    chain: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct UseSite {
    block: BlockId,
    /// `None` for a `phi` incoming edge, which is an end-of-block use in `block`.
    anchor: Option<InstId>,
}

impl CodeSink {
    pub fn new() -> Self {
        Self
    }

    pub fn run(
        &mut self,
        func: &mut Function,
        cfg: &ControlFlowGraph,
        domtree: &DomTree,
        lpt: &LoopTree,
    ) -> bool {
        let mut use_sites = Vec::new();
        let mut facts = SinkFacts::compute(func, cfg, &mut use_sites);
        let mut worklist = SinkWorklist::new(func, &facts);

        let mut changed = false;
        while let Some(inst) = worklist.pop() {
            if !func.layout.is_inst_inserted(inst) {
                continue;
            }
            let Some(plan) = plan_sink_inst(func, cfg, domtree, lpt, &facts, inst, &mut use_sites)
            else {
                continue;
            };
            requeue_operand_defs(func, &facts, plan.inst, &mut worklist);
            if plan.chain {
                facts.chain_heads[func.layout.inst_block(plan.before)] = Some(plan.inst);
            }
            // A chain link can already be in place.
            if func.layout.next_inst_of(plan.inst) != Some(plan.before) {
                func.layout.remove_inst(plan.inst);
                func.layout.insert_inst_before(plan.inst, plan.before);
                changed = true;
            }
        }

        changed
    }
}

#[derive(Debug, Default)]
struct SinkFacts {
    normal_exit_reachable: BitSet<BlockId>,
    sink_candidates: BitSet<InstId>,
    /// On EVM, the first instruction of the condition chain of each block that
    /// ends in a `br` or `br_table`: the terminator, preceded by the
    /// instructions that only compute its condition from one value. The chain
    /// sits at the end of the block, so the condition is computed last and is
    /// on top of the stack at the branch, not under everything the block
    /// leaves for its successors.
    chain_heads: SecondaryMap<BlockId, Option<InstId>>,
}

impl SinkFacts {
    fn compute(func: &Function, cfg: &ControlFlowGraph, use_sites: &mut Vec<UseSite>) -> Self {
        let mut facts = Self::default();
        let mut worklist = Vec::new();

        for block in func.layout.iter_block() {
            if is_normal_exit_block(func, block) {
                facts.normal_exit_reachable.insert(block);
                worklist.push(block);
            }
        }

        for block in func.layout.iter_block() {
            for inst in func.layout.iter_inst(block) {
                // A sunk instruction runs only where its old position
                // dominates, so it needs value semantics, not speculation.
                if (func.dfg.has_value_semantics(inst) || is_constant_calldata_load(func, inst))
                    && !func.dfg.inst_results(inst).is_empty()
                {
                    facts.sink_candidates.insert(inst);
                }
            }
        }

        while let Some(block) = worklist.pop() {
            for &pred in cfg.preds_of(block) {
                if facts.normal_exit_reachable.insert(pred) {
                    worklist.push(pred);
                }
            }
        }

        if func.ctx().triple.architecture != Architecture::Evm {
            return facts;
        }
        for block in func.layout.iter_block() {
            let Some(mut head) = func.layout.last_inst_of(block).filter(|&term| {
                func.dfg.downcast::<&control_flow::Br>(term).is_some()
                    || func.dfg.downcast::<&control_flow::BrTable>(term).is_some()
            }) else {
                continue;
            };
            // Links already in place.
            while let Some(prev) = func.layout.prev_inst_of(head)
                && facts.is_sink_candidate(prev)
                && collect_use_sites(func, prev, use_sites)
                && is_chain_link(func, prev, head, use_sites)
            {
                head = prev;
            }
            facts.chain_heads[block] = Some(head);
        }

        facts
    }

    fn can_reach_normal_exit(&self, block: BlockId) -> bool {
        self.normal_exit_reachable.contains(block)
    }

    fn is_sink_candidate(&self, inst: InstId) -> bool {
        self.sink_candidates.contains(inst)
    }
}

#[derive(Debug, Default)]
struct SinkWorklist {
    insts: Vec<InstId>,
    queued: BitSet<InstId>,
}

impl SinkWorklist {
    fn new(func: &Function, facts: &SinkFacts) -> Self {
        let mut worklist = Self::default();
        for block in func.layout.iter_block() {
            for inst in func.layout.iter_inst(block) {
                if facts.is_sink_candidate(inst) {
                    worklist.push(inst);
                }
            }
        }
        worklist
    }

    fn push(&mut self, inst: InstId) {
        if self.queued.insert(inst) {
            self.insts.push(inst);
        }
    }

    fn pop(&mut self) -> Option<InstId> {
        let inst = self.insts.pop()?;
        self.queued.remove(inst);
        Some(inst)
    }
}

fn is_normal_exit_block(func: &Function, block: BlockId) -> bool {
    let Some(term) = func.layout.last_inst_of(block) else {
        return false;
    };
    let inst = func.dfg.inst(term);
    func.dfg.is_return(term)
        || downcast::<&evm::EvmReturn>(func.inst_set(), inst).is_some()
        || downcast::<&evm::EvmReturnCode>(func.inst_set(), inst).is_some()
        || downcast::<&evm::EvmStop>(func.inst_set(), inst).is_some()
        || downcast::<&evm::EvmSelfDestruct>(func.inst_set(), inst).is_some()
}

fn is_constant_calldata_load(func: &Function, inst: InstId) -> bool {
    func.dfg
        .downcast::<&evm::EvmCalldataLoad>(inst)
        .is_some_and(|load| func.dfg.value_is_imm(*load.data_offset()))
}

fn plan_sink_inst(
    func: &Function,
    cfg: &ControlFlowGraph,
    domtree: &DomTree,
    lpt: &LoopTree,
    facts: &SinkFacts,
    inst: InstId,
    use_sites: &mut Vec<UseSite>,
) -> Option<SinkPlan> {
    let source_block = func.layout.inst_block(inst);
    if !collect_use_sites(func, inst, use_sites) {
        return None;
    }
    let dest_block = domtree.common_dominator(use_sites.iter().map(|site| site.block))?;
    let chain_head =
        facts.chain_heads[dest_block].filter(|&head| is_chain_link(func, inst, head, use_sites));

    // Calldata is immutable and its loads do not trap on out-of-range offsets.
    // Constant offsets also avoid extending an address operand's live range.
    // Keep the read effect intact; other memory reads are not safe to move here.
    let calldata_load = is_constant_calldata_load(func, inst);
    if !domtree.dominates(source_block, dest_block)
        || lpt.loop_of_block(source_block) != lpt.loop_of_block(dest_block)
    {
        return None;
    }
    if !calldata_load {
        if dest_block == source_block {
            chain_head?;
        } else {
            let avoid_loops = lpt.loop_num() != 0
                && func.ctx().triple.architecture == Architecture::Evm
                && func.dfg.inst_results(inst).len() == 1
                && !has_at_most_one_input(func, inst);
            if crosses_sink_barrier(
                cfg,
                domtree,
                facts,
                source_block,
                dest_block,
                avoid_loops.then_some(lpt),
            ) {
                return None;
            }
        }
    }

    let mut before = chain_head.or_else(|| insertion_anchor(func, dest_block, facts, use_sites))?;
    if calldata_load && chain_head.is_none() {
        // Keep adjacent loads at a use in a stable order. Moving each one past
        // its neighbors would keep changing the layout on subsequent runs.
        while let Some(prev) = func.layout.prev_inst_of(before)
            && is_constant_calldata_load(func, prev)
        {
            if prev == inst {
                return None;
            }
            before = prev;
        }
    }
    // Moving down within a block keeps the operands available.
    (dest_block == source_block || operands_available_at(func, domtree, inst, dest_block, before))
        .then_some(SinkPlan {
            inst,
            before,
            chain: chain_head.is_some(),
        })
}

/// Source dominates dest and both belong to the same loop (or neither does).
fn crosses_sink_barrier(
    cfg: &ControlFlowGraph,
    domtree: &DomTree,
    facts: &SinkFacts,
    source: BlockId,
    dest: BlockId,
    avoid_loops: Option<&LoopTree>,
) -> bool {
    let normal_exit = facts.can_reach_normal_exit(dest);
    if !normal_exit && avoid_loops.is_none() {
        return false;
    }

    let mut child = dest;
    while let Some(parent) = domtree.idom_of(child) {
        // Only count loops whose header dominates the use. When a loop
        // can be bypassed, sinking may still save work on another path.
        // Carrying two inputs instead of one result through every iteration
        // can push hot EVM values beyond DUP16, even after unrolling.
        if let Some(lpt) = avoid_loops
            && lpt.loop_of_block(parent) != lpt.loop_of_block(source)
        {
            return true;
        }
        let succs = cfg.succs_as_slice(parent);
        if normal_exit && succs.len() > 1 {
            // Avoid moving work from before a guard into the normal continuation
            // when the only skipped paths are non-committing exits.
            let mut path_can_reach_normal_exit = false;
            let mut saw_off_path = false;
            let mut off_path_succs_are_cold = true;
            for &succ in succs {
                let is_path_succ = succ == child || succ == dest || domtree.dominates(succ, dest);
                if is_path_succ {
                    path_can_reach_normal_exit |= facts.can_reach_normal_exit(succ);
                } else {
                    saw_off_path = true;
                    off_path_succs_are_cold &= !facts.can_reach_normal_exit(succ);
                }
            }

            if path_can_reach_normal_exit && saw_off_path && off_path_succs_are_cold {
                return true;
            }
        }
        if parent == source {
            return false;
        }
        child = parent;
    }

    false
}

fn requeue_operand_defs(
    func: &Function,
    facts: &SinkFacts,
    inst: InstId,
    worklist: &mut SinkWorklist,
) {
    func.dfg.inst(inst).for_each_value(&mut |value| {
        if let Value::Inst { inst: def_inst, .. } = func.dfg.value(value)
            && *def_inst != inst
            && facts.is_sink_candidate(*def_inst)
            && func.layout.is_inst_inserted(*def_inst)
        {
            worklist.push(*def_inst);
        }
    });
}

fn collect_use_sites(func: &Function, inst: InstId, sites: &mut Vec<UseSite>) -> bool {
    sites.clear();
    for &result in func.dfg.inst_results(inst) {
        for &user in func.dfg.users(result) {
            if !func.dfg.has_inst(user) || !func.layout.is_inst_inserted(user) {
                continue;
            }
            if user == inst {
                return false;
            }

            if let Some(phi) = func.dfg.cast_phi(user) {
                for &(arg, pred) in phi.args() {
                    if arg == result {
                        if func.layout.last_inst_of(pred).is_none() {
                            return false;
                        }
                        sites.push(UseSite {
                            block: pred,
                            anchor: None,
                        });
                    }
                }
            } else {
                sites.push(UseSite {
                    block: func.layout.inst_block(user),
                    anchor: Some(user),
                });
            }
        }
    }

    !sites.is_empty()
}

/// Whether `inst`, whose uses are `use_sites`, extends the condition chain
/// that starts at `head`: `head` is its only user in the block, and it has at
/// most one operand that is not an immediate, so moving it down to `head`
/// keeps no more values on the stack than leaving it. A constant calldata
/// load that other blocks use is not a link: it keeps its place among the
/// loads at its first use.
fn is_chain_link(func: &Function, inst: InstId, head: InstId, use_sites: &[UseSite]) -> bool {
    let block = func.layout.inst_block(head);
    let by_head = |site: &UseSite| site.block == block && site.anchor == Some(head);
    let shared_load = is_constant_calldata_load(func, inst);
    if !use_sites.iter().any(by_head)
        || !use_sites.iter().all(|site| {
            by_head(site) || !(shared_load || site.block == block && site.anchor.is_some())
        })
    {
        return false;
    }
    has_at_most_one_input(func, inst)
}

/// Repeated uses of one value need only one stack slot. Literals can be rematerialized.
fn has_at_most_one_input(func: &Function, inst: InstId) -> bool {
    let mut operand = None;
    let mut unary = true;
    func.dfg.inst(inst).for_each_value(&mut |value| {
        if !matches!(
            func.dfg.value(value),
            Value::Immediate { .. } | Value::Zero { .. } | Value::Global { .. }
        ) {
            unary &= *operand.get_or_insert(value) == value;
        }
    });
    unary
}

fn insertion_anchor(
    func: &Function,
    block: BlockId,
    facts: &SinkFacts,
    use_sites: &[UseSite],
) -> Option<InstId> {
    if !use_sites
        .iter()
        .any(|site| site.block == block && site.anchor.is_some())
    {
        // Above the condition chain, which stays next to the terminator.
        return facts.chain_heads[block].or_else(|| func.layout.last_inst_of(block));
    }

    func.layout.iter_inst(block).find(|&inst| {
        use_sites
            .iter()
            .any(|site| site.block == block && site.anchor == Some(inst))
    })
}

fn operands_available_at(
    func: &Function,
    domtree: &DomTree,
    inst: InstId,
    block: BlockId,
    before: InstId,
) -> bool {
    let mut available = true;
    func.dfg.inst(inst).for_each_value(&mut |value| {
        available &= value_available_at(func, domtree, inst, value, block, before);
    });
    available
}

fn value_available_at(
    func: &Function,
    domtree: &DomTree,
    moving_inst: InstId,
    value: ValueId,
    block: BlockId,
    before: InstId,
) -> bool {
    match func.dfg.value(value) {
        Value::Inst { inst, .. } => {
            if *inst == moving_inst
                || !func.dfg.has_inst(*inst)
                || !func.layout.is_inst_inserted(*inst)
            {
                return false;
            }
            let def_block = func.layout.inst_block(*inst);
            if def_block == block {
                inst_strictly_precedes(func, *inst, before)
            } else {
                domtree.dominates(def_block, block)
            }
        }
        Value::Arg { .. } | Value::Immediate { .. } | Value::Global { .. } | Value::Zero { .. } => {
            true
        }
    }
}

fn inst_strictly_precedes(func: &Function, before: InstId, after: InstId) -> bool {
    if before == after || func.layout.inst_block(before) != func.layout.inst_block(after) {
        return false;
    }

    let block = func.layout.inst_block(before);
    let mut cursor = func.layout.first_inst_of(block);
    while let Some(inst) = cursor {
        if inst == before {
            return true;
        }
        if inst == after {
            return false;
        }
        cursor = func.layout.next_inst_of(inst);
    }

    false
}
