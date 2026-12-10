use std::collections::BTreeSet;

use cranelift_entity::SecondaryMap;
use rustc_hash::{FxHashMap, FxHashSet};
use sonatina_ir::{
    BlockId, ControlFlowGraph, FuncEffectSummary, Function, InstDowncast, Module, OtherEffects,
    inst::{
        control_flow,
        evm::{
            EvmApprove, EvmInvalid, EvmReturn, EvmReturnCode, EvmRevert, EvmRevertWord,
            EvmSelfDestruct, EvmSetSelfDelegate, EvmStop,
        },
    },
    module::FuncRef,
};

use crate::{
    cfg_scc::has_cycle,
    module_analysis::{CallGraph, CallGraphSccs, SccBuilder, SccRef},
    object::lowering::FuncSummary,
};

#[derive(Debug, Default, Clone)]
struct LocalFacts {
    /// The function's CFG, shared by the later per-function phases.
    cfg: ControlFlowGraph,
    local_effects: FuncEffectSummary,
    callees: Vec<FuncRef>,
    has_body: bool,
    cfg_has_cycle: bool,
    exits_all_return_like: bool,
    exits_all_terminate_like: bool,
    has_any_return_like_exit: bool,
}

pub fn analyze_module(module: &Module) {
    FuncBehaviorAnalyzer::new(module).analyze();
}

/// The summary of each function of `module` that passes read now, by id.
pub(crate) fn export(module: &Module) -> Vec<FuncSummary> {
    let mut funcs = module.func_store.funcs();
    funcs.sort_unstable_by_key(|func| func.as_u32());
    funcs
        .into_iter()
        .map(|func| {
            let effects = module.ctx.func_effects(func);
            FuncSummary {
                func: module.ctx.func_sig(func, |sig| sig.name().to_string()),
                noreturn: effects.noreturn,
                will_return: effects.will_return,
                reads: effects.may_observe_state(),
                writes: effects.may_write_memory(),
                mutates: effects.may_mutate_state(),
            }
        })
        .collect()
}

struct FuncBehaviorAnalyzer<'a> {
    module: &'a Module,
    is_external: SecondaryMap<FuncRef, bool>,
    locals: SecondaryMap<FuncRef, LocalFacts>,
    effects: SecondaryMap<FuncRef, FuncEffectSummary>,
    scc: CallGraphSccs,
    topo: Vec<SccRef>,
    succ_sccs: SecondaryMap<SccRef, Vec<SccRef>>,
}

impl<'a> FuncBehaviorAnalyzer<'a> {
    fn new(module: &'a Module) -> Self {
        let mut funcs = module.func_store.funcs();
        funcs.sort_unstable_by_key(|f| f.as_u32());
        let funcs_set: FxHashSet<FuncRef> = funcs.iter().copied().collect();

        let mut is_external = SecondaryMap::<FuncRef, bool>::new();
        let mut locals = SecondaryMap::<FuncRef, LocalFacts>::new();
        let mut effects = SecondaryMap::<FuncRef, FuncEffectSummary>::new();

        for &func_ref in &funcs {
            is_external[func_ref] = module.ctx.func_linkage(func_ref).is_external();
            locals[func_ref] = module.func_store.view(func_ref, compute_local_facts);

            let facts = &locals[func_ref];
            effects[func_ref] = if is_external[func_ref] || !facts.has_body {
                FuncEffectSummary::unknown_call()
            } else {
                FuncEffectSummary::default()
            };

            if !is_external[func_ref] && facts.has_body && !facts.has_any_return_like_exit {
                effects[func_ref].noreturn = true;
            }
        }

        // Aggregate legalization can introduce helper call refs that are not part of the
        // broader module-linkage analysis. Build only the call graph/SCC data we need here.
        let call_graph = CallGraph::build_graph(module);
        let mut all_funcs = funcs.clone();
        let mut all_funcs_set = funcs_set.clone();
        for &func_ref in &funcs {
            for &callee in call_graph.callee_of(func_ref) {
                if all_funcs_set.insert(callee) {
                    all_funcs.push(callee);
                }
            }
        }
        all_funcs.sort_unstable_by_key(|f| f.as_u32());

        for &func_ref in &all_funcs {
            if funcs_set.contains(&func_ref) {
                continue;
            }

            is_external[func_ref] = module
                .ctx
                .get_sig(func_ref)
                .is_none_or(|sig| sig.linkage().is_external());
            locals[func_ref] = LocalFacts::default();
            effects[func_ref] = FuncEffectSummary::unknown_call();
        }

        let scc = SccBuilder::default().compute_scc(&call_graph);

        let mut scc_refs: Vec<_> = all_funcs.iter().map(|&f| scc.scc_ref(f)).collect();
        scc_refs.sort_unstable_by_key(|s| s.as_u32());
        scc_refs.dedup();

        let mut succ_sccs = SecondaryMap::<SccRef, Vec<SccRef>>::new();
        for &func_ref in &all_funcs {
            let from_scc = scc.scc_ref(func_ref);
            for &callee in call_graph.callee_of(func_ref) {
                let to_scc = scc.scc_ref(callee);
                if from_scc != to_scc {
                    succ_sccs[from_scc].push(to_scc);
                }
            }
        }
        for &scc in &scc_refs {
            succ_sccs[scc].sort_unstable_by_key(|s| s.as_u32());
            succ_sccs[scc].dedup();
        }

        let topo = topo_sort_sccs(&scc_refs, &succ_sccs);

        Self {
            module,
            is_external,
            locals,
            effects,
            scc,
            topo,
            succ_sccs,
        }
    }

    fn analyze(mut self) {
        self.propagate_effects();
        self.propagate_terminal_behavior();
        self.propagate_may_commit_visible_writes();

        let mut effects = FxHashMap::default();
        for func_ref in self.module.func_store.funcs() {
            effects.insert(func_ref, self.effects[func_ref].clone());
        }
        self.module.ctx.set_all_func_effects(effects);
    }

    fn propagate_effects(&mut self) {
        let mut scc_effects = SecondaryMap::<SccRef, FuncEffectSummary>::new();
        for &scc in self.topo.iter().rev() {
            let scc_info = self.scc.scc_info(scc);
            let mut comps: Vec<_> = scc_info.components.iter().copied().collect();
            comps.sort_unstable_by_key(|f| f.as_u32());

            let mut summary = FuncEffectSummary::default();
            for &func_ref in &comps {
                let local = if self.is_external[func_ref] || !self.locals[func_ref].has_body {
                    FuncEffectSummary::unknown_call()
                } else {
                    self.locals[func_ref].local_effects.clone()
                };
                summary.union_with(&local);
            }
            for &succ in &self.succ_sccs[scc] {
                summary.union_with(&scc_effects[succ]);
            }

            scc_effects[scc] = summary.clone();
            for func_ref in comps {
                let mut merged = summary.clone();
                merged.noreturn = self.effects[func_ref].noreturn;
                merged.will_return = self.effects[func_ref].will_return;
                merged.will_terminate = self.effects[func_ref].will_terminate;
                self.effects[func_ref] = merged;
            }
        }
    }

    fn propagate_terminal_behavior(&mut self) {
        for &scc in self.topo.iter().rev() {
            let scc_info = self.scc.scc_info(scc);
            if scc_info.is_cycle {
                continue;
            }

            let mut comps: Vec<_> = scc_info.components.iter().copied().collect();
            comps.sort_unstable_by_key(|f| f.as_u32());

            for func_ref in comps {
                if self.is_external[func_ref] || !self.locals[func_ref].has_body {
                    continue;
                }

                let facts = &self.locals[func_ref];

                if !self.effects[func_ref].noreturn {
                    let effects = &self.effects;
                    let has_return = self.module.func_store.view(func_ref, |func| {
                        has_reachable_return(func, &facts.cfg, effects)
                    });
                    if !has_return {
                        self.effects[func_ref].noreturn = true;
                    }
                }

                if facts.cfg_has_cycle {
                    continue;
                }

                let mut can_terminate = facts.exits_all_terminate_like;
                let mut can_return = facts.exits_all_return_like;
                for &callee in &facts.callees {
                    can_terminate &= self.effects[callee].will_terminate;
                    can_return &= self.effects[callee].will_return;
                    if !can_terminate && !can_return {
                        break;
                    }
                }

                if can_return {
                    self.effects[func_ref].noreturn = false;
                    self.effects[func_ref].will_return = true;
                    self.effects[func_ref].will_terminate = true;
                } else if can_terminate {
                    self.effects[func_ref].will_terminate = true;
                }
            }
        }
    }

    fn propagate_may_commit_visible_writes(&mut self) {
        for &scc in self.topo.iter().rev() {
            let scc_info = self.scc.scc_info(scc);
            let mut comps: Vec<_> = scc_info.components.iter().copied().collect();
            comps.sort_unstable_by_key(|f| f.as_u32());

            let mut changed = true;
            while changed {
                changed = false;

                for &func_ref in &comps {
                    if self.is_external[func_ref] || !self.locals[func_ref].has_body {
                        continue;
                    }

                    let effects = &self.effects;
                    let cfg = &self.locals[func_ref].cfg;
                    let may_commit = self.module.func_store.view(func_ref, |func| {
                        has_reachable_committing_exit(func, cfg, effects)
                    });
                    if may_commit != self.effects[func_ref].may_commit_visible_writes {
                        self.effects[func_ref].may_commit_visible_writes = may_commit;
                        changed = true;
                    }
                }

                if !scc_info.is_cycle {
                    break;
                }
            }
        }
    }
}

fn has_reachable_committing_exit(
    func: &Function,
    cfg: &ControlFlowGraph,
    effects: &SecondaryMap<FuncRef, FuncEffectSummary>,
) -> bool {
    !blocks_that_may_reach_commit(func, cfg, |func_ref| effects[func_ref].clone()).is_empty()
}

/// `cfg` must be computed from `func`.
pub(crate) fn blocks_that_may_reach_commit(
    func: &Function,
    cfg: &ControlFlowGraph,
    effects: impl Fn(FuncRef) -> FuncEffectSummary,
) -> FxHashSet<BlockId> {
    let Some(entry) = func.layout.entry_block() else {
        return FxHashSet::default();
    };

    let reachable = cfg.reachable_blocks();
    let exit_blocks: FxHashSet<BlockId> = cfg.exits.iter().copied().collect();

    let mut committing_blocks = FxHashSet::default();
    let mut visited = FxHashSet::default();
    let mut stack = vec![entry];
    while let Some(block) = stack.pop() {
        if !visited.insert(block) {
            continue;
        }

        match block_commit_state(func, block, exit_blocks.contains(&block), &effects) {
            BlockCommitState::Commits => {
                committing_blocks.insert(block);
                continue;
            }
            BlockCommitState::StopsBeforeCommit => continue,
            BlockCommitState::Continues => {}
        }

        for &succ in cfg.succs_of(block) {
            if reachable[succ] {
                stack.push(succ);
            }
        }
    }

    let effectively_reachable = visited;
    let mut worklist: Vec<_> = committing_blocks.iter().copied().collect();
    while let Some(block) = worklist.pop() {
        for &pred in cfg.preds_of(block) {
            if effectively_reachable.contains(&pred)
                && block_commit_state(func, pred, exit_blocks.contains(&pred), &effects)
                    == BlockCommitState::Continues
                && committing_blocks.insert(pred)
            {
                worklist.push(pred);
            }
        }
    }

    committing_blocks
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum BlockCommitState {
    Commits,
    StopsBeforeCommit,
    Continues,
}

fn block_commit_state(
    func: &Function,
    block: BlockId,
    is_exit_block: bool,
    effects: &impl Fn(FuncRef) -> FuncEffectSummary,
) -> BlockCommitState {
    for inst in func.layout.iter_inst(block) {
        if let Some(call) = func.dfg.call_info(inst) {
            let effects = effects(call.callee());
            if effects.noreturn {
                return if effects.may_commit_visible_writes {
                    BlockCommitState::Commits
                } else {
                    BlockCommitState::StopsBeforeCommit
                };
            }
        }

        if func.dfg.is_terminator(inst) {
            break;
        }
    }

    if is_exit_block
        && func
            .layout
            .last_inst_of(block)
            .is_some_and(|term| is_committing_exit(func, term))
    {
        BlockCommitState::Commits
    } else {
        BlockCommitState::Continues
    }
}

fn has_reachable_return(
    func: &Function,
    cfg: &ControlFlowGraph,
    effects: &SecondaryMap<FuncRef, FuncEffectSummary>,
) -> bool {
    let Some(entry) = func.layout.entry_block() else {
        return false;
    };

    let mut visited = FxHashSet::default();
    let mut stack = vec![entry];
    while let Some(block) = stack.pop() {
        if !visited.insert(block) || has_noreturn_call(func, block, effects) {
            continue;
        }

        if func
            .layout
            .last_inst_of(block)
            .is_some_and(|term| is_return_like_exit(func, term))
        {
            return true;
        }

        for &succ in cfg.succs_of(block) {
            stack.push(succ);
        }
    }

    false
}

fn has_noreturn_call(
    func: &Function,
    block: BlockId,
    effects: &SecondaryMap<FuncRef, FuncEffectSummary>,
) -> bool {
    for inst in func.layout.iter_inst(block) {
        if func
            .dfg
            .call_info(inst)
            .is_some_and(|call| effects[call.callee()].noreturn)
        {
            return true;
        }

        if func.dfg.is_terminator(inst) {
            break;
        }
    }

    false
}

fn compute_local_facts(func: &Function) -> LocalFacts {
    if func.layout.entry_block().is_none() {
        return LocalFacts {
            has_body: false,
            ..Default::default()
        };
    }

    let mut cfg = ControlFlowGraph::new();
    cfg.compute(func);

    let reachable = cfg.reachable_blocks();

    let cfg_has_cycle = has_cycle(&cfg);

    let mut local_effects = FuncEffectSummary::default();
    let mut callees = FxHashSet::default();
    let mut exits_all_return_like = true;

    for block in func.layout.iter_block() {
        if !reachable[block] {
            continue;
        }

        for inst in func.layout.iter_inst(block) {
            if let Some(call_info) = func.dfg.call_info(inst) {
                callees.insert(call_info.callee());
                continue;
            }

            let effects = func.dfg.effects(inst);
            // Non-call control effects can halt before a return is reached.
            if effects.other.contains(OtherEffects::CONTROL) && !func.dfg.is_terminator(inst) {
                exits_all_return_like = false;
            }
            local_effects.summarize_inst_effects(&effects);
        }
    }

    let mut callees: Vec<_> = callees.into_iter().collect();
    callees.sort_unstable_by_key(|f| f.as_u32());

    let mut reachable_exit_count = 0;
    let mut exits_all_terminate_like = true;
    let mut has_any_return_like_exit = false;

    for &exit in &cfg.exits {
        if !reachable[exit] {
            continue;
        }
        reachable_exit_count += 1;

        let term = func
            .layout
            .last_inst_of(exit)
            .expect("exit block has no terminator");
        let is_return_like = is_return_like_exit(func, term);

        exits_all_return_like &= is_return_like;
        has_any_return_like_exit |= is_return_like;
    }

    if reachable_exit_count == 0 {
        exits_all_return_like = false;
        exits_all_terminate_like = false;
    }

    LocalFacts {
        cfg,
        local_effects,
        callees,
        has_body: true,
        cfg_has_cycle,
        exits_all_return_like,
        exits_all_terminate_like,
        has_any_return_like_exit,
    }
}

fn is_return_like_exit(func: &Function, inst: sonatina_ir::InstId) -> bool {
    let inst_data = func.dfg.inst(inst);
    let is = func.inst_set();
    <&control_flow::Return as InstDowncast>::downcast(is, inst_data).is_some()
}

pub(crate) fn is_explicit_committing_exit(func: &Function, inst: sonatina_ir::InstId) -> bool {
    let inst_data = func.dfg.inst(inst);
    let is = func.inst_set();

    func.dfg.is_return(inst)
        || <&EvmReturn as InstDowncast>::downcast(is, inst_data).is_some()
        || <&EvmReturnCode as InstDowncast>::downcast(is, inst_data).is_some()
        || <&EvmApprove as InstDowncast>::downcast(is, inst_data).is_some()
        || <&EvmSelfDestruct as InstDowncast>::downcast(is, inst_data).is_some()
        || <&EvmSetSelfDelegate as InstDowncast>::downcast(is, inst_data).is_some()
        || <&EvmStop as InstDowncast>::downcast(is, inst_data).is_some()
}

pub(crate) fn is_committing_exit(func: &Function, inst: sonatina_ir::InstId) -> bool {
    if is_explicit_committing_exit(func, inst) {
        return true;
    }

    let inst_data = func.dfg.inst(inst);
    let is = func.inst_set();
    <&EvmRevert as InstDowncast>::downcast(is, inst_data).is_none()
        && <&EvmRevertWord as InstDowncast>::downcast(is, inst_data).is_none()
        && <&EvmInvalid as InstDowncast>::downcast(is, inst_data).is_none()
        && <&control_flow::Unreachable as InstDowncast>::downcast(is, inst_data).is_none()
}

fn topo_sort_sccs(sccs: &[SccRef], succ_sccs: &SecondaryMap<SccRef, Vec<SccRef>>) -> Vec<SccRef> {
    let mut indegree = SecondaryMap::<SccRef, u32>::new();
    for &scc in sccs {
        indegree[scc] = 0;
    }
    for &scc in sccs {
        for &succ in &succ_sccs[scc] {
            indegree[succ] += 1;
        }
    }

    let mut ready = BTreeSet::new();
    for &scc in sccs {
        if indegree[scc] == 0 {
            ready.insert(scc);
        }
    }

    let mut topo = Vec::with_capacity(sccs.len());
    while let Some(scc) = ready.pop_first() {
        topo.push(scc);
        for &succ in &succ_sccs[scc] {
            indegree[succ] -= 1;
            if indegree[succ] == 0 {
                ready.insert(succ);
            }
        }
    }

    topo
}

#[cfg(test)]
mod tests {
    use super::*;
    use sonatina_ir::{
        OtherEffects,
        isa::evm::space::{MEMORY, RETURNDATA, STORAGE, TRANSIENT},
    };
    use sonatina_parser::parse_module;

    fn parse(src: &str) -> Module {
        parse_module(src)
            .unwrap_or_else(|errs| panic!("parse failed: {errs:?}"))
            .module
    }

    fn find_func(module: &Module, name: &str) -> FuncRef {
        module
            .func_store
            .funcs()
            .into_iter()
            .find(|func_ref| module.ctx.func_sig(*func_ref, |sig| sig.name() == name))
            .expect("function should exist")
    }

    #[test]
    fn halting_instruction_can_terminate_without_returning_through_a_call() {
        let module = parse(
            r#"
target = "evm-ethereum-bogota"

func private %check_frame() {
    block0:
        evm_frame_data_copy 0.i256 0.i256 0.i256 0.i256;
        return;
}

func private %caller() {
    block0:
        call %check_frame;
        return;
}
"#,
        );
        analyze_module(&module);

        for name in ["check_frame", "caller"] {
            let effects = module.ctx.func_effects(find_func(&module, name));
            assert!(effects.may_return_to_caller(), "{name}");
            assert!(!effects.always_returns(), "{name}");
            assert!(effects.always_terminates(), "{name}");
        }
    }

    #[test]
    fn propagates_storage_reads_through_internal_calls() {
        let module = parse(
            r#"
target = "evm-ethereum-osaka"

func private %read_storage() -> i256 {
    block0:
        v0.i256 = evm_sload 1.i256;
        return v0;
}

func private %caller() -> i256 {
    block0:
        v0.i256 = call %read_storage;
        return v0;
}
"#,
        );

        analyze_module(&module);

        let caller = find_func(&module, "caller");
        let effects = module.ctx.func_effects(caller);
        assert!(effects.may_read_spaces.contains(STORAGE));
        assert!(!effects.may_write_spaces.contains(STORAGE));
        assert!(!effects.noreturn);
    }

    #[test]
    fn evm_return_exit_marks_functions_as_noreturn() {
        let module = parse(
            r#"
target = "evm-ethereum-osaka"

func private %return_unit() {
    block0:
        evm_return 0.i256 0.i256;
}

func private %caller() {
    block0:
        call %return_unit;
        return;
}
"#,
        );

        analyze_module(&module);

        let callee = find_func(&module, "return_unit");
        let callee_effects = module.ctx.func_effects(callee);
        assert!(callee_effects.noreturn);
        assert!(!callee_effects.will_return);
        assert!(callee_effects.will_terminate);

        let caller = find_func(&module, "caller");
        let caller_effects = module.ctx.func_effects(caller);
        assert!(caller_effects.noreturn);
        assert!(!caller_effects.will_return);
        assert!(caller_effects.will_terminate);
        assert!(caller_effects.may_commit_visible_writes);
    }

    #[test]
    fn distinguishes_committing_noreturn_helpers_from_reverting_helpers() {
        let module = parse(
            r#"
target = "evm-ethereum-osaka"

func private %commit() {
    block0:
        evm_return 0.i256 0.i256;
}

func private %revert_now() {
    block0:
        evm_revert 0.i256 0.i256;
}

func private %caller_commit() {
    block0:
        call %commit;
        unreachable;
}

func private %caller_revert() {
    block0:
        call %revert_now;
        unreachable;
}
"#,
        );

        analyze_module(&module);

        let commit = find_func(&module, "commit");
        let commit_effects = module.ctx.func_effects(commit);
        assert!(commit_effects.noreturn);
        assert!(commit_effects.may_commit_visible_writes);

        let revert_now = find_func(&module, "revert_now");
        let revert_effects = module.ctx.func_effects(revert_now);
        assert!(revert_effects.noreturn);
        assert!(!revert_effects.may_commit_visible_writes);

        let caller_commit = find_func(&module, "caller_commit");
        let caller_commit_effects = module.ctx.func_effects(caller_commit);
        assert!(caller_commit_effects.noreturn);
        assert!(caller_commit_effects.may_commit_visible_writes);

        let caller_revert = find_func(&module, "caller_revert");
        let caller_revert_effects = module.ctx.func_effects(caller_revert);
        assert!(caller_revert_effects.noreturn);
        assert!(!caller_revert_effects.may_commit_visible_writes);
    }

    /// A function the analysis has not seen reads what `unknown_call` says, that it may
    /// do anything, and is exported as one that mutates; analyzed, a function mutates if
    /// it writes memory, changes other state or allocates, as the passes that elide a
    /// call read it.
    #[test]
    fn export_says_an_unanalyzed_function_mutates() {
        let module = parse(
            r#"
target = "evm-ethereum-osaka"

func private %pure(v0.i256) -> i256 {
    block0:
        v1.i256 = add v0 1.i256;
        return v1;
}

func private %memory(v0.i256) {
    block0:
        mstore 0.i256 v0 i256;
        return;
}

func private %storage(v0.i256) {
    block0:
        evm_sstore 1.i256 v0;
        return;
}
"#,
        );
        let summaries = |module: &Module| -> Vec<_> {
            let mut summaries: Vec<_> = export(module)
                .into_iter()
                .map(|summary| (summary.func.clone(), summary))
                .collect();
            summaries.sort_by(|a, b| a.0.cmp(&b.0));
            summaries
                .into_iter()
                .map(|(name, s)| {
                    (
                        name,
                        s.reads,
                        s.writes,
                        s.mutates,
                        s.noreturn,
                        s.will_return,
                    )
                })
                .collect()
        };
        assert_eq!(
            summaries(&module),
            [
                ("memory".to_string(), true, true, true, false, false),
                ("pure".to_string(), true, true, true, false, false),
                ("storage".to_string(), true, true, true, false, false),
            ]
        );
        analyze_module(&module);
        assert_eq!(
            summaries(&module),
            [
                ("memory".to_string(), false, true, true, false, true),
                ("pure".to_string(), false, false, false, false, true),
                ("storage".to_string(), false, true, true, false, true),
            ]
        );
    }

    #[test]
    fn committing_block_reachability_respects_noreturn_calls() {
        let module = parse(
            r#"
target = "evm-ethereum-osaka"

func private %commit() {
    block0:
        evm_return 0.i256 0.i256;
}

func private %revert_now() {
    block0:
        evm_revert 0.i256 0.i256;
}

func private %caller(v0.i1) {
    block0:
        br v0 block1 block2;

    block1:
        call %commit;
        unreachable;

    block2:
        call %revert_now;
        jump block1;
}
"#,
        );

        analyze_module(&module);

        let caller = find_func(&module, "caller");
        let commit = find_func(&module, "commit");
        let revert_now = find_func(&module, "revert_now");
        let (entry, commit_block, revert_block, committing_blocks) =
            module.func_store.view(caller, |func| {
                let find_call_block = |callee| {
                    func.layout
                        .iter_block()
                        .find(|&block| {
                            func.layout.iter_inst(block).any(|inst| {
                                func.dfg
                                    .call_info(inst)
                                    .is_some_and(|call| call.callee() == callee)
                            })
                        })
                        .expect("call block should exist")
                };
                let mut cfg = ControlFlowGraph::new();
                cfg.compute(func);

                (
                    func.layout
                        .entry_block()
                        .expect("caller has an entry block"),
                    find_call_block(commit),
                    find_call_block(revert_now),
                    blocks_that_may_reach_commit(func, &cfg, |func_ref| {
                        module.ctx.func_effects(func_ref)
                    }),
                )
            });

        assert!(committing_blocks.contains(&entry));
        assert!(committing_blocks.contains(&commit_block));
        assert!(!committing_blocks.contains(&revert_block));
        assert_eq!(committing_blocks.len(), 2);
    }

    #[test]
    fn internal_branches_do_not_mark_noreturn_loops_as_committing() {
        let module = parse(
            r#"
target = "evm-ethereum-osaka"

func private %spin(v0.i1) {
    block0:
        br v0 block1 block2;

    block1:
        jump block0;

    block2:
        jump block0;
}
"#,
        );

        analyze_module(&module);

        let spin = find_func(&module, "spin");
        let effects = module.ctx.func_effects(spin);
        assert!(effects.noreturn);
        assert!(!effects.may_commit_visible_writes);
    }

    #[test]
    fn propagates_create2_state_and_returndata_barriers_through_internal_calls() {
        let module = parse(
            r#"
target = "evm-ethereum-osaka"

func private %spawn(v0.i256, v1.i256) -> i256 {
    block0:
        v2.i256 = evm_create2 0.i256 v0 v1 0.i256;
        return v2;
}

func private %caller(v0.i256, v1.i256) -> i256 {
    block0:
        v2.i256 = call %spawn v0 v1;
        return v2;
}
"#,
        );

        analyze_module(&module);

        let caller = find_func(&module, "caller");
        let effects = module.ctx.func_effects(caller);
        assert!(effects.may_read_spaces.contains(STORAGE));
        assert!(effects.may_write_spaces.contains(STORAGE));
        assert!(effects.may_read_spaces.contains(TRANSIENT));
        assert!(effects.may_write_spaces.contains(TRANSIENT));
        assert!(effects.may_write_spaces.contains(RETURNDATA));
    }

    #[test]
    fn propagates_malloc_memory_barriers_through_internal_calls() {
        let module = parse(
            r#"
target = "evm-ethereum-osaka"

func private %alloc() -> *i8 {
    block0:
        v0.*i8 = evm_malloc 32.i256;
        return v0;
}

func private %caller() -> *i8 {
    block0:
        v0.*i8 = call %alloc;
        return v0;
}
"#,
        );

        analyze_module(&module);

        let caller = find_func(&module, "caller");
        let effects = module.ctx.func_effects(caller);
        assert!(effects.may_read_spaces.contains(MEMORY));
        assert!(effects.may_write_spaces.contains(MEMORY));
        assert!(effects.other.contains(OtherEffects::ALLOC));
    }

    #[test]
    fn propagates_unknown_effects_through_external_callees() {
        let module = parse(
            r#"
target = "evm-ethereum-osaka"

declare external %ext();

func private %caller() {
    block0:
        call %ext;
        return;
}
"#,
        );

        analyze_module(&module);

        let caller = find_func(&module, "caller");
        let effects = module.ctx.func_effects(caller);
        assert!(effects.may_read_unknown);
        assert!(effects.may_write_unknown);
        assert!(effects.may_commit_visible_writes);
        assert!(!effects.will_return);
        assert!(!effects.will_terminate);
    }
}
