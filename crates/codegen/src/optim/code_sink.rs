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
        let is_evm = func.ctx().triple.architecture == Architecture::Evm;
        let facts = SinkFacts::compute(func, cfg);
        let mut use_sites = Vec::new();
        let mut changed = false;

        loop {
            let mut chains: SecondaryMap<BlockId, Option<InstId>> = SecondaryMap::new();
            let chain_moved =
                is_evm && sink_switch_scrutinee_chains(func, domtree, &mut use_sites, &mut chains);

            let mut worklist = SinkWorklist::new(func, &facts);
            let mut worklist_moved = false;
            while let Some(inst) = worklist.pop() {
                if !func.layout.is_inst_inserted(inst) {
                    continue;
                }
                let Some(plan) = plan_sink_inst(
                    func,
                    cfg,
                    domtree,
                    lpt,
                    &facts,
                    &chains,
                    inst,
                    &mut use_sites,
                ) else {
                    continue;
                };
                requeue_operand_defs(func, &facts, plan.inst, &mut worklist);
                func.layout.remove_inst(plan.inst);
                func.layout.insert_inst_before(plan.inst, plan.before);
                worklist_moved = true;
            }

            changed |= chain_moved || worklist_moved;
            if !is_evm || !worklist_moved {
                break;
            }
        }

        changed
    }
}

/// Sinks single-operand pure chains feeding a switch / multi-way dispatch
/// scrutinee directly before each block's terminator, recording each block's
/// chain head in `chains` so subsequent end-of-block sinks land before it.
fn sink_switch_scrutinee_chains(
    func: &mut Function,
    domtree: &DomTree,
    use_sites: &mut Vec<UseSite>,
    chains: &mut SecondaryMap<BlockId, Option<InstId>>,
) -> bool {
    let mut changed = false;
    let blocks: Vec<BlockId> = func.layout.iter_block().collect();

    for block in blocks {
        let Some(term) = func.layout.last_inst_of(block) else {
            continue;
        };
        let (is_br_table, mut target_val) =
            if let Some(br_table) = func.dfg.downcast::<&control_flow::BrTable>(term) {
                (true, *br_table.scrutinee())
            } else if let Some(br) = func.dfg.downcast::<&control_flow::Br>(term) {
                let cond = *br.cond();
                let Value::Inst { inst: cmp_inst, .. } = func.dfg.value(cond) else {
                    continue;
                };
                if !func.dfg.has_inst(*cmp_inst)
                    || !func.layout.is_inst_inserted(*cmp_inst)
                    || func.layout.inst_block(*cmp_inst) != block
                {
                    continue;
                }
                let Some(Some(scrutinee)) = single_non_imm_operand(func, *cmp_inst) else {
                    continue;
                };
                let reused_outside_block = func.dfg.users(scrutinee).any(|&user| {
                    func.dfg.has_inst(user)
                        && func.layout.is_inst_inserted(user)
                        && func.layout.inst_block(user) != block
                });
                if !reused_outside_block {
                    continue;
                }
                (false, cond)
            } else {
                continue;
            };

        let mut head = term;
        let mut allow_cross_block_uses = true;

        while let Value::Inst { inst: def, .. } = *func.dfg.value(target_val) {
            if def == head
                || !func.dfg.has_inst(def)
                || !func.layout.is_inst_inserted(def)
                || func.layout.inst_block(def) != block
                || func.dfg.is_phi(def)
                || !func.dfg.has_value_semantics(def)
                || func.dfg.inst_results(def).len() != 1
            {
                break;
            }

            let Some(next_operand) = single_non_imm_operand(func, def) else {
                break;
            };
            if !collect_use_sites(func, def, use_sites) {
                break;
            }

            // Everything after `head` is the chain itself, so any other user in this
            // block runs before `head` and pins `def` above it.
            if use_sites
                .iter()
                .any(|site| site.block == block && site.anchor.is_some_and(|user| user != head))
            {
                break;
            }

            let has_cross_block_uses = use_sites
                .iter()
                .any(|site| site.block != block || site.anchor.is_none());
            if has_cross_block_uses && !allow_cross_block_uses {
                break;
            }

            if func.layout.next_inst_of(def) != Some(head) {
                if !operands_available_at(func, domtree, def, block, head) {
                    break;
                }
                func.layout.remove_inst(def);
                func.layout.insert_inst_before(def, head);
                changed = true;
            }

            // Once we pass the switch scrutinee itself (which is consumed by the branch
            // cascade / jump table), never sink an upstream value that stays live
            // across the switch arms on top of arm operands.
            if is_br_table || has_cross_block_uses {
                allow_cross_block_uses = false;
            }
            head = def;
            let Some(next_val) = next_operand else {
                break;
            };
            target_val = next_val;
        }

        chains[block] = Some(head);
    }

    changed
}

/// Returns `Some(None)` if `inst` has zero non-immediate operands,
/// `Some(Some(v))` if it has a single unique non-immediate operand `v`,
/// or `None` if it has two or more distinct non-immediate operands.
fn single_non_imm_operand(func: &Function, inst: InstId) -> Option<Option<ValueId>> {
    let mut found: Option<ValueId> = None;
    let mut too_many = false;
    func.dfg.inst(inst).for_each_value(&mut |value| {
        if matches!(
            func.dfg.value(value),
            Value::Immediate { .. } | Value::Zero { .. } | Value::Global { .. }
        ) {
            return;
        }
        match found {
            None => found = Some(value),
            Some(prev) if prev == value => {}
            Some(_) => too_many = true,
        }
    });
    (!too_many).then_some(found)
}

#[derive(Debug, Default)]
struct SinkFacts {
    normal_exit_reachable: BitSet<BlockId>,
    sink_candidates: BitSet<InstId>,
}

impl SinkFacts {
    fn compute(func: &Function, cfg: &ControlFlowGraph) -> Self {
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

#[allow(clippy::too_many_arguments)]
fn plan_sink_inst(
    func: &Function,
    cfg: &ControlFlowGraph,
    domtree: &DomTree,
    lpt: &LoopTree,
    facts: &SinkFacts,
    chains: &SecondaryMap<BlockId, Option<InstId>>,
    inst: InstId,
    use_sites: &mut Vec<UseSite>,
) -> Option<SinkPlan> {
    let source_block = func.layout.inst_block(inst);
    if !collect_use_sites(func, inst, use_sites) {
        return None;
    }
    let dest_block = domtree.common_dominator(use_sites.iter().map(|site| site.block))?;

    // Calldata is immutable and its loads do not trap on out-of-range offsets.
    // Constant offsets also avoid extending an address operand's live range.
    // Keep the read effect intact; other memory reads are not safe to move here.
    let calldata_load = is_constant_calldata_load(func, inst);
    if !domtree.dominates(source_block, dest_block)
        || lpt.loop_of_block(source_block) != lpt.loop_of_block(dest_block)
        || (!calldata_load
            && (dest_block == source_block
                || crosses_cold_guard_to_hot_continuation(
                    cfg,
                    domtree,
                    facts,
                    source_block,
                    dest_block,
                )))
    {
        return None;
    }

    let mut before = insertion_anchor(func, dest_block, chains, use_sites)?;
    if calldata_load {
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
    if operands_available_at(func, domtree, inst, dest_block, before) {
        Some(SinkPlan { inst, before })
    } else {
        None
    }
}

fn crosses_cold_guard_to_hot_continuation(
    cfg: &ControlFlowGraph,
    domtree: &DomTree,
    facts: &SinkFacts,
    source: BlockId,
    dest: BlockId,
) -> bool {
    if !facts.can_reach_normal_exit(dest) {
        return false;
    }

    let mut child = dest;
    while let Some(parent) = domtree.idom_of(child) {
        let succs = cfg.succs_as_slice(parent);
        if succs.len() > 1 {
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

fn insertion_anchor(
    func: &Function,
    block: BlockId,
    chains: &SecondaryMap<BlockId, Option<InstId>>,
    use_sites: &[UseSite],
) -> Option<InstId> {
    if !use_sites
        .iter()
        .any(|site| site.block == block && site.anchor.is_some())
    {
        return chains[block].or_else(|| func.layout.last_inst_of(block));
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

#[cfg(test)]
mod tests {
    use sonatina_ir::{ControlFlowGraph, ir_writer::FuncWriter};
    use sonatina_parser::parse_module;

    use crate::{domtree::DomTree, loop_analysis::LoopTree};

    use super::CodeSink;

    fn run_code_sink(src: &str) -> String {
        let parsed = parse_module(src).expect("module parses");
        let func_ref = parsed.module.funcs()[0];
        let mut dumped = String::new();
        parsed.module.func_store.modify(func_ref, |func| {
            let mut cfg = ControlFlowGraph::new();
            cfg.compute(func);
            let mut dom = DomTree::new();
            dom.compute(&cfg);
            let mut lpt = LoopTree::new();
            lpt.compute(&cfg, &dom);
            CodeSink::new().run(func, &cfg, &dom, &lpt);
            dumped = FuncWriter::new(func_ref, func).dump_string();
        });
        dumped
    }

    #[test]
    fn sinks_switch_scrutinee_chain_without_moving_live_out_base() {
        let out = run_code_sink(
            r#"
target = "evm-ethereum-osaka"

func public %f(v0.i256, v1.i256) -> i256 {
block0:
    v2.i256 = evm_byte 1.i256 v0;
    v3.i256 = shr 4.i256 v2;
    v4.i256 = evm_calldata_load v1;
    br_table v3 block2 (0.i256 block1);

block1:
    v5.i256 = add v4 v2;
    return v5;

block2:
    return v4;
}
"#,
        );
        let byte_pos = out.find("evm_byte").expect("evm_byte present");
        let load_pos = out.find("evm_calldata_load").expect("load present");
        let shr_pos = out.find("shr 4.i256").expect("shr present");
        let br_pos = out.find("br_table").expect("br_table present");
        assert!(
            byte_pos < load_pos && load_pos < shr_pos && shr_pos < br_pos,
            "expected scrutinee `shr` to sink after load while live-out `evm_byte` stays before load:\n{out}"
        );
    }

    #[test]
    fn does_not_sink_single_block_diamond_condition() {
        let out = run_code_sink(
            r#"
target = "evm-ethereum-osaka"

func public %f(v0.i256, v1.i256) -> i256 {
block0:
    v2.i256 = and v0 1.i256;
    v3.i256 = evm_calldata_load v1;
    v4.i1 = is_zero v2;
    br v4 block1 block2;

block1:
    return v3;

block2:
    v5.i256 = add v3 1.i256;
    return v5;
}
"#,
        );
        let and_pos = out.find("and v0 1.i256").expect("and present");
        let load_pos = out.find("evm_calldata_load").expect("load present");
        assert!(
            and_pos < load_pos,
            "expected single-block diamond condition `and` to remain before load:\n{out}"
        );
    }

    #[test]
    fn code_sink_is_idempotent_with_shared_const_calldata_load() {
        let parsed = parse_module(
            r#"
target = "evm-ethereum-osaka"

func public %f(v0.i256) -> i256 {
block0:
    v1.i256 = evm_calldata_load 0.i256;
    v2.i256 = shr 4.i256 v0;
    v3.i1 = is_zero v2;
    br v3 block1 block2;

block1:
    return v1;

block2:
    v4.i1 = eq v2 1.i256;
    br v4 block3 block4;

block3:
    v5.i256 = add v1 1.i256;
    return v5;

block4:
    return v1;
}
"#,
        )
        .expect("module parses");
        let func_ref = parsed.module.funcs()[0];
        parsed.module.func_store.modify(func_ref, |func| {
            let mut cfg = ControlFlowGraph::new();
            cfg.compute(func);
            let mut dom = DomTree::new();
            dom.compute(&cfg);
            let mut lpt = LoopTree::new();
            lpt.compute(&cfg, &dom);

            let _ = CodeSink::new().run(func, &cfg, &dom, &lpt);
            let second_changed = CodeSink::new().run(func, &cfg, &dom, &lpt);
            assert!(
                !second_changed,
                "second CodeSink::run on stabilized block must report changed=false"
            );
        });
    }

    #[test]
    fn sinks_scrutinee_chain_and_feeding_calldata_load_in_one_run() {
        let parsed = parse_module(
            r#"
target = "evm-ethereum-osaka"

func public %entry() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = shr 4.i256 v0;
    evm_sstore 1.i256 2.i256;
    br_table v1 block2 (0.i256 block1);
block1:
    evm_stop;
block2:
    evm_revert 0.i256 0.i256;
}
"#,
        )
        .expect("module parses");
        let func_ref = parsed.module.funcs()[0];
        parsed.module.func_store.modify(func_ref, |func| {
            let mut cfg = ControlFlowGraph::new();
            cfg.compute(func);
            let mut dom = DomTree::new();
            dom.compute(&cfg);
            let mut lpt = LoopTree::new();
            lpt.compute(&cfg, &dom);

            assert!(CodeSink::new().run(func, &cfg, &dom, &lpt));
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            let sstore_pos = dumped.find("evm_sstore").expect("evm_sstore present");
            let load_pos = dumped.find("evm_calldata_load").expect("load present");
            let shr_pos = dumped.find("shr 4.i256").expect("shr present");
            let br_pos = dumped.find("br_table").expect("br_table present");
            assert!(
                sstore_pos < load_pos && load_pos < shr_pos && shr_pos < br_pos,
                "expected sstore, calldata_load, shr, br_table in one run:\n{dumped}"
            );
            assert!(
                !CodeSink::new().run(func, &cfg, &dom, &lpt),
                "second CodeSink::run must change nothing"
            );
        });
    }

    #[test]
    fn sinks_scrutinee_after_worklist_frees_earlier_in_block_use() {
        let parsed = parse_module(
            r#"
target = "evm-ethereum-osaka"

func public %entry(v0.i256) -> i256 {
block0:
    v1.i256 = and v0 255.i256;
    v2.i256 = add v1 1.i256;
    evm_sstore 1.i256 2.i256;
    br_table v1 block2 (0.i256 block1);
block1:
    return v2;
block2:
    return 0.i256;
}
"#,
        )
        .expect("module parses");
        let func_ref = parsed.module.funcs()[0];
        parsed.module.func_store.modify(func_ref, |func| {
            let mut cfg = ControlFlowGraph::new();
            cfg.compute(func);
            let mut dom = DomTree::new();
            dom.compute(&cfg);
            let mut lpt = LoopTree::new();
            lpt.compute(&cfg, &dom);

            assert!(CodeSink::new().run(func, &cfg, &dom, &lpt));
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            let sstore_pos = dumped.find("evm_sstore").expect("evm_sstore present");
            let and_pos = dumped.find("and v0 255.i256").expect("and present");
            let br_pos = dumped.find("br_table").expect("br_table present");
            assert!(
                sstore_pos < and_pos && and_pos < br_pos,
                "expected sstore before scrutinee `and` and `br_table` in one run:\n{dumped}"
            );
            assert!(
                !CodeSink::new().run(func, &cfg, &dom, &lpt),
                "second CodeSink::run must change nothing"
            );
        });
    }
}
