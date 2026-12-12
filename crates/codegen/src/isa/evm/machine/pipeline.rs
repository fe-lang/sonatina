use rustc_hash::{FxHashMap, FxHashSet};
use sonatina_ir::{
    Function, I256, Immediate, Linkage, Module, U256, ValueId,
    inst::{BinaryInstKind, CastInstKind, InstClassKind, UnaryInstKind, control_flow, evm},
    module::FuncRef,
};
use tracing::debug_span;

use crate::{
    object::lowering::{MachinePassKind, StepFacts, StepKind},
    optim::{
        pipeline::{Pass, run_function_pass_round},
        simplify_expr::{ConstantFacts, SimplifiedResult, simplify_inst_with_facts},
        steps::{StepLog, StepRecorder},
        switch_formation::SwitchFormation,
    },
};

use super::{
    super::{
        EvmCostPolicy, ImmediateMaterializationMode, LateCleanupProfile, RunsTarget,
        SwitchLoweringStrategy, fixed_slots, immediate::ImmediateMaterializationCost,
        immediate_materialization_cost_i256_for_mode, immediate_materialization_cost_i256_for_runs,
    },
    branch::canonicalize_machine_branch_conditions,
    copy::coalesce_machine_copies,
    switch::{lower_switches, lower_switches_for_runs},
    verify::verify_machine_module,
};

const MACHINE_PASSES: &[Pass] = &[
    Pass::CfgCleanup,
    Pass::BranchCanonicalize,
    Pass::ScalarCanonicalize,
    Pass::KnownBitsSimplify,
    Pass::Sccp,
    Pass::Gvn,
    Pass::Adce,
    Pass::CfgCleanup,
];

#[cfg(test)]
pub(crate) fn run_machine_opt_pipeline(
    module: &Module,
    funcs: &[FuncRef],
    profile: LateCleanupProfile,
    switch_strategy: SwitchLoweringStrategy,
    imm_mode: ImmediateMaterializationMode,
    reach_depth: u8,
    recorder: Option<&mut StepRecorder>,
) -> Result<(), String> {
    run_machine_opt_pipeline_with_policy_and_const_arg_excluded(
        module,
        funcs,
        profile,
        switch_strategy,
        imm_mode,
        None,
        reach_depth,
        None,
        recorder,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn run_machine_opt_pipeline_with_policy_and_const_arg_excluded(
    module: &Module,
    funcs: &[FuncRef],
    profile: LateCleanupProfile,
    switch_strategy: SwitchLoweringStrategy,
    imm_mode: ImmediateMaterializationMode,
    cost_policy: Option<EvmCostPolicy>,
    reach_depth: u8,
    const_arg_excluded: Option<&FxHashSet<FuncRef>>,
    mut recorder: Option<&mut StepRecorder>,
) -> Result<(), String> {
    let _span = debug_span!(
        "sonatina.codegen.evm.machine.pipeline",
        funcs = funcs.len(),
        passes = MACHINE_PASSES.len()
    )
    .entered();
    if profile == LateCleanupProfile::Speed
        && let Some(excluded) = const_arg_excluded
    {
        propagate_uniform_const_call_args(
            module,
            funcs,
            excluded,
            imm_mode,
            cost_policy,
            recorder.as_deref_mut(),
        );
    }
    let mut func_behavior_dirty = true;
    run_function_pass_round(
        module,
        MACHINE_PASSES,
        &mut func_behavior_dirty,
        Some(funcs),
        recorder.as_deref_mut(),
    );
    match (switch_strategy, cost_policy) {
        (SwitchLoweringStrategy::Auto, Some(policy)) if !policy.is_min_size() => {
            let kind = (MachinePassKind::LowerSwitches, StepKind::LowerSwitches);
            StepRecorder::run_pass_with_ref(
                recorder.as_deref_mut(),
                module,
                funcs,
                kind,
                |func, function| {
                    let eff_runs = policy.effective_runs_for_hints(module.ctx.func_hints(func));
                    let use_jump_tables = !eff_runs.is_min_size();
                    if use_jump_tables {
                        SwitchFormation::new().run_evm_dense(function);
                    }
                    lower_switches_for_runs(
                        function,
                        reach_depth,
                        use_jump_tables,
                        imm_mode,
                        Some(eff_runs),
                    );
                },
            );
        }
        (SwitchLoweringStrategy::Auto, Some(_)) | (SwitchLoweringStrategy::Linear, _) => {}
        (SwitchLoweringStrategy::Auto, None) if profile != LateCleanupProfile::Speed => {}
        (SwitchLoweringStrategy::Auto, None) | (SwitchLoweringStrategy::Tree, _) => {
            let use_jump_tables = switch_strategy == SwitchLoweringStrategy::Auto
                && profile == LateCleanupProfile::Speed;
            let kind = (MachinePassKind::LowerSwitches, StepKind::LowerSwitches);
            StepRecorder::run_pass(recorder.as_deref_mut(), module, funcs, kind, |function| {
                if use_jump_tables {
                    SwitchFormation::new().run_evm_dense(function);
                }
                lower_switches(function, reach_depth, use_jump_tables, imm_mode);
            });
        }
    }
    let run_branch_conds =
        profile == LateCleanupProfile::Size || cost_policy.is_some_and(|p| p.is_min_size());
    if run_branch_conds {
        let kind = (
            MachinePassKind::BranchConditions,
            StepKind::BranchConditions,
        );
        StepRecorder::run_pass(recorder.as_deref_mut(), module, funcs, kind, |function| {
            canonicalize_machine_branch_conditions(function);
        });
    }
    let kind = (MachinePassKind::CoalesceCopies, StepKind::CoalesceCopies);
    StepRecorder::run_pass(recorder, module, funcs, kind, |function| {
        coalesce_machine_copies(function);
    });
    verify_machine_module(module, funcs)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ConstArgState {
    Unseen,
    Const(Immediate),
    Varying,
}

impl ConstArgState {
    fn merge(&mut self, imm: Option<Immediate>) {
        *self = match (*self, imm) {
            (Self::Unseen, Some(imm)) => Self::Const(imm),
            (Self::Const(prev), Some(imm)) if prev == imm => Self::Const(prev),
            _ => Self::Varying,
        };
    }
}

/// Propagates compile-time immediate arguments (notably lowered static `alloca`
/// and promoted `evm_malloc` addresses) into private callees whose call sites in
/// this section all pass the identical immediate for a given parameter.
///
/// Runs inside the machine optimization pipeline after `StepRecorder::new` so
/// per-function lowering snapshots (`MachineSteps::lowered`) stay purely
/// intraprocedural and every propagated `(arg_idx, imm)` is explicitly recorded
/// under `MachinePassKind::ConstCallArgs`.
fn propagate_uniform_const_call_args(
    module: &Module,
    funcs: &[FuncRef],
    source_excluded: &FxHashSet<FuncRef>,
    imm_mode: ImmediateMaterializationMode,
    cost_policy: Option<EvmCostPolicy>,
    mut recorder: Option<&mut StepRecorder>,
) {
    let mut excluded = source_excluded.clone();
    for &func_ref in funcs {
        module.func_store.view(func_ref, |func| {
            for block in func.layout.iter_block() {
                for inst in func.layout.iter_inst(block) {
                    if let Some(target) = fixed_slots::func_address_taken(func, inst) {
                        excluded.insert(target);
                    }
                }
            }
        });
    }

    let mut eligible_arity: FxHashMap<FuncRef, usize> = FxHashMap::default();
    let mut eligible: Vec<FuncRef> = Vec::new();
    for &func_ref in funcs {
        if excluded.contains(&func_ref)
            || !module
                .ctx
                .func_sig(func_ref, |sig| sig.linkage() == Linkage::Private)
        {
            continue;
        }
        let arity = module
            .func_store
            .view(func_ref, |func| func.arg_values.len());
        if arity > 0 {
            eligible_arity.insert(func_ref, arity);
            eligible.push(func_ref);
        }
    }
    if eligible.is_empty() {
        return;
    }

    // Precompute caller/callee adjacency among section functions so each
    // propagation round only inspects callers of callees that became dirty.
    let mut callers_of: FxHashMap<FuncRef, Vec<FuncRef>> = FxHashMap::default();
    let mut callees_of: FxHashMap<FuncRef, Vec<FuncRef>> = FxHashMap::default();
    for &caller in funcs {
        let mut seen_callees: FxHashSet<FuncRef> = FxHashSet::default();
        module.func_store.view(caller, |func| {
            for block in func.layout.iter_block() {
                for inst in func.layout.iter_inst(block) {
                    if let Some(call) = func.dfg.downcast::<&control_flow::Call>(inst) {
                        let callee = *call.callee();
                        if eligible_arity.contains_key(&callee) && seen_callees.insert(callee) {
                            callers_of.entry(callee).or_default().push(caller);
                            callees_of.entry(caller).or_default().push(callee);
                        }
                    }
                }
            }
        });
    }

    let func_pos: FxHashMap<FuncRef, usize> = funcs
        .iter()
        .enumerate()
        .map(|(idx, &func)| (func, idx))
        .collect();
    let mut logs = recorder
        .as_deref_mut()
        .map(|rec| rec.begin_pass(module, MachinePassKind::ConstCallArgs));

    let mut dirty: FxHashSet<FuncRef> = eligible
        .iter()
        .copied()
        .filter(|callee| callers_of.contains_key(callee))
        .collect();

    for _ in 0..eligible.len() {
        if dirty.is_empty() {
            break;
        }
        let mut next_dirty: FxHashSet<FuncRef> = FxHashSet::default();
        let mut changed = false;

        for &callee in &eligible {
            if !dirty.contains(&callee) {
                continue;
            }
            let Some(callers) = callers_of.get(&callee) else {
                continue;
            };
            let arity = eligible_arity[&callee];
            let mut callee_states = vec![ConstArgState::Unseen; arity];

            for &caller in callers {
                module.func_store.view(caller, |func| {
                    for block in func.layout.iter_block() {
                        for inst in func.layout.iter_inst(block) {
                            let Some(call) = func.dfg.downcast::<&control_flow::Call>(inst) else {
                                continue;
                            };
                            if *call.callee() != callee {
                                continue;
                            }
                            if call.args().len() != callee_states.len() {
                                callee_states.fill(ConstArgState::Varying);
                                continue;
                            }
                            for (idx, &arg_val) in call.args().iter().enumerate() {
                                if caller == callee && func.arg_values.get(idx) == Some(&arg_val) {
                                    continue;
                                }
                                callee_states[idx].merge(func.dfg.value_imm(arg_val));
                            }
                        }
                    }
                });
            }

            if !callee_states
                .iter()
                .any(|state| matches!(state, ConstArgState::Const(_)))
            {
                continue;
            }

            let runs_target =
                cost_policy.map(|p| p.effective_runs_for_hints(module.ctx.func_hints(callee)));
            let mut applied: Vec<(u32, Immediate)> = Vec::new();
            module.func_store.modify(callee, |func| {
                for (idx, &state) in callee_states.iter().enumerate() {
                    let ConstArgState::Const(imm) = state else {
                        continue;
                    };
                    let arg_val = func.arg_values[idx];
                    if func.dfg.users_num(arg_val) == 0
                        || func.dfg.value_ty(arg_val) != imm.ty()
                        || !const_arg_is_profitable(func, arg_val, imm, imm_mode, runs_target)
                    {
                        continue;
                    }
                    let imm_val = func.dfg.make_imm_value(imm);
                    func.dfg.change_to_alias(arg_val, imm_val);
                    applied.push((idx as u32, imm));
                }

                if !applied.is_empty()
                    && let Some(logs) = logs.as_mut()
                {
                    let mut log = Some(&mut logs[func_pos[&callee]]);
                    StepLog::step(
                        &mut log,
                        0,
                        StepKind::ConstCallArgs,
                        func,
                        Some(StepFacts {
                            const_args: applied.clone(),
                            ..Default::default()
                        }),
                    );
                }
            });

            if !applied.is_empty() {
                changed = true;
                if let Some(downstream) = callees_of.get(&callee) {
                    next_dirty.extend(downstream.iter().copied());
                }
            }
        }

        if !changed {
            break;
        }
        dirty = next_dirty;
    }

    if let (Some(rec), Some(logs)) = (recorder, logs) {
        rec.end_pass(logs);
    }
}

/// Since callee signatures are unchanged, callers still pass the argument on
/// stack and the callee must `POP` it. Only substitute `imm` when the net
/// runtime gas change across all uses (accounting for 2-gas `POP` disposal,
/// `(total_uses - 1) * 3` saved `DUP`s, folded-result rematerialization, and
/// non-folding immediate materializations) is strictly positive (or unlocks
/// control-flow folding), without scattering wide immediates or turning an
/// allocation pointer into a literal dynamic-length terminal payload address.
fn const_arg_is_profitable(
    func: &Function,
    arg_val: ValueId,
    imm: Immediate,
    imm_mode: ImmediateMaterializationMode,
    runs_target: Option<RunsTarget>,
) -> bool {
    const ARG_DISPOSAL_POP_GAS: i64 = 2;
    const ARG_DISPOSAL_POP_BYTES: i64 = 1;
    const DUP_GAS: i64 = 3;
    const DUP_BYTES: i64 = 1;

    if runs_target.is_some_and(RunsTarget::is_min_size)
        || feeds_dynamic_length_mem_op(func, arg_val)
    {
        return false;
    }

    let imm_cost = |val: I256| -> ImmediateMaterializationCost {
        match runs_target {
            Some(runs) => immediate_materialization_cost_i256_for_runs(val, runs),
            None => immediate_materialization_cost_i256_for_mode(val, imm_mode),
        }
    };
    let feeds_branch = |inst_id: sonatina_ir::InstId| -> bool {
        func.dfg.inst_results(inst_id).iter().any(|&res| {
            func.dfg.users(res).any(|&u| {
                func.dfg.has_inst(u)
                    && func.layout.is_inst_inserted(u)
                    && (func.dfg.downcast::<&control_flow::Br>(u).is_some()
                        || func.dfg.downcast::<&control_flow::BrTable>(u).is_some())
            })
        })
    };

    let baseline_facts = ConstantFacts {
        func,
        known: FxHashMap::default(),
    };
    let mut known = FxHashMap::default();
    known.insert(arg_val, imm);
    let facts = ConstantFacts { func, known };

    #[derive(Default)]
    struct BlockCostAcc {
        uses: i64,
        non_folding_uses: i64,
        fold_gas: i64,
        fold_bytes: i64,
    }

    let arg_mat = imm_cost(imm.as_i256());
    let is_wide = imm.as_i256().to_u256() > U256::from(u32::MAX);
    let entry_block = func.layout.entry_block();
    let mut total_uses = 0i64;
    let mut non_folding_uses = 0i64;
    let mut per_block: FxHashMap<sonatina_ir::BlockId, BlockCostAcc> = FxHashMap::default();
    let mut folds_control_flow = false;

    for &user in func.dfg.users(arg_val) {
        if !func.dfg.has_inst(user) || !func.layout.is_inst_inserted(user) {
            continue;
        }
        let user_block = func.layout.inst_block(user);
        let arg_occ = func
            .dfg
            .inst(user)
            .collect_values()
            .into_iter()
            .filter(|&op| op == arg_val)
            .count() as i64;
        if func.dfg.downcast::<&control_flow::Br>(user).is_some()
            || func.dfg.downcast::<&control_flow::BrTable>(user).is_some()
        {
            total_uses += arg_occ;
            per_block.entry(user_block).or_default().uses += arg_occ;
            folds_control_flow = true;
            continue;
        }

        // If earlier accepted bindings (or existing immediates) already
        // simplify `user` without needing `arg_val`, do not credit `user`
        // again as a folding win for `arg_val`.
        let baseline = simplify_inst_with_facts(func, user, &baseline_facts);
        let baseline_all_simplified = !baseline.results.is_empty()
            && baseline
                .results
                .iter()
                .all(|res| !matches!(res, SimplifiedResult::NoChange));
        if baseline_all_simplified {
            let baseline_keeps_arg = baseline
                .results
                .iter()
                .any(|res| matches!(res, SimplifiedResult::Copy(v) if *v == arg_val));
            if baseline_keeps_arg {
                total_uses += 1;
                non_folding_uses += 1;
                let acc = per_block.entry(user_block).or_default();
                acc.uses += 1;
                acc.non_folding_uses += 1;
            }
            continue;
        }

        let simplified = simplify_inst_with_facts(func, user, &facts);
        let all_simplified = !simplified.results.is_empty()
            && simplified
                .results
                .iter()
                .all(|res| !matches!(res, SimplifiedResult::NoChange));
        if !all_simplified {
            total_uses += arg_occ;
            non_folding_uses += arg_occ;
            let acc = per_block.entry(user_block).or_default();
            acc.uses += arg_occ;
            acc.non_folding_uses += arg_occ;
            continue;
        }

        total_uses += 1;
        if feeds_branch(user) {
            per_block.entry(user_block).or_default().uses += 1;
            folds_control_flow = true;
            continue;
        }

        let mut folded_gas = 0i64;
        let mut folded_bytes = 0i64;
        let mut result_dup_gas = 0i64;
        let mut result_dup_bytes = 0i64;
        for (&res_val, sim_res) in func
            .dfg
            .inst_results(user)
            .iter()
            .zip(simplified.results.iter())
        {
            let folded_imm = match sim_res {
                SimplifiedResult::Const(c) => Some(*c),
                SimplifiedResult::Copy(copied) => func.dfg.value_imm(*copied),
                SimplifiedResult::NoChange => None,
            };
            if let Some(c) = folded_imm {
                let mut total_res_uses = 0i64;
                let mut same_block_res_uses = 0i64;
                for &res_user in func.dfg.users(res_val) {
                    if !func.dfg.has_inst(res_user) || !func.layout.is_inst_inserted(res_user) {
                        continue;
                    }
                    let count = func
                        .dfg
                        .inst(res_user)
                        .collect_values()
                        .into_iter()
                        .filter(|&op| op == res_val)
                        .count() as i64;
                    total_res_uses += count;
                    if func.layout.inst_block(res_user) == user_block {
                        same_block_res_uses += count;
                    }
                }
                let cost = imm_cost(c.as_i256());
                folded_gas += total_res_uses * i64::from(cost.gas);
                folded_bytes += total_res_uses * i64::from(cost.bytes);
                let guaranteed_res_dups = (same_block_res_uses - 1).max(0);
                result_dup_gas += guaranteed_res_dups * DUP_GAS;
                result_dup_bytes += guaranteed_res_dups * DUP_BYTES;
            }
        }
        let (keep_gas, keep_bytes) = inst_keep_cost(func, user, arg_val, imm_cost);
        let acc = per_block.entry(user_block).or_default();
        acc.uses += 1;
        acc.fold_gas += i64::from(keep_gas) + result_dup_gas - folded_gas;
        acc.fold_bytes += i64::from(keep_bytes) + result_dup_bytes - folded_bytes;
    }

    if total_uses == 0 {
        return false;
    }
    if is_wide && non_folding_uses > 0 {
        return false;
    }
    if folds_control_flow {
        return true;
    }

    // Aggregate runtime gas conservatively along executable paths: entry-block
    // savings execute unconditionally, while non-entry blocks may be mutually
    // exclusive (e.g. switch arms), so credit at most one non-entry block's
    // positive gain while still charging any non-entry regressions. Static
    // bytecode size is summed across all emitted blocks.
    let mut entry_gas_saved = 0i64;
    let mut max_non_entry_gas_gain = 0i64;
    let mut non_entry_gas_loss = 0i64;
    let mut total_bytes_saved = -ARG_DISPOSAL_POP_BYTES;

    for (block, acc) in per_block {
        let block_dups = (acc.uses - 1).max(0);
        let block_gas =
            DUP_GAS * block_dups + acc.fold_gas - acc.non_folding_uses * i64::from(arg_mat.gas);
        let block_bytes = DUP_BYTES * block_dups + acc.fold_bytes
            - acc.non_folding_uses * i64::from(arg_mat.bytes);
        total_bytes_saved += block_bytes;

        if Some(block) == entry_block {
            entry_gas_saved += block_gas;
        } else if block_gas > 0 {
            max_non_entry_gas_gain = max_non_entry_gas_gain.max(block_gas);
        } else {
            non_entry_gas_loss += block_gas;
        }
    }

    let net_gas_saved =
        entry_gas_saved + max_non_entry_gas_gain + non_entry_gas_loss - ARG_DISPOSAL_POP_GAS;
    let bytes_added = -total_bytes_saved;

    match runs_target {
        Some(target) => target.pays(net_gas_saved, bytes_added),
        None => net_gas_saved > 0,
    }
}

fn inst_keep_cost(
    func: &Function,
    inst_id: sonatina_ir::InstId,
    arg_val: ValueId,
    imm_cost: impl Fn(I256) -> ImmediateMaterializationCost,
) -> (u32, u32) {
    let inst = func.dfg.inst(inst_id);
    match inst.kind() {
        InstClassKind::Unary(un_kind) => match un_kind {
            UnaryInstKind::Not | UnaryInstKind::IsZero => (3, 1),
            UnaryInstKind::Neg => (5, 2),
            UnaryInstKind::Clz => (5, 1),
            UnaryInstKind::Snego => (8, 3),
            UnaryInstKind::Bswap | UnaryInstKind::Ctz => (0, 0),
        },
        InstClassKind::Cast(cast_kind) => match cast_kind {
            CastInstKind::Bitcast | CastInstKind::IntToPtr | CastInstKind::PtrToInt => (0, 0),
            CastInstKind::Zext | CastInstKind::Trunc | CastInstKind::TruncNuw => (6, 2),
            CastInstKind::Sext => (8, 3),
        },
        InstClassKind::Binary(bin_kind) => {
            let (op_gas, op_bytes) = match bin_kind {
                BinaryInstKind::Mul
                | BinaryInstKind::Udiv
                | BinaryInstKind::Sdiv
                | BinaryInstKind::Umod
                | BinaryInstKind::Smod
                | BinaryInstKind::EvmUdiv
                | BinaryInstKind::EvmSdiv
                | BinaryInstKind::EvmUmod
                | BinaryInstKind::EvmSmod
                | BinaryInstKind::EvmSignExtend => (5, 1),
                BinaryInstKind::EvmExp => (10, 1),
                BinaryInstKind::Uaddo
                | BinaryInstKind::Saddo
                | BinaryInstKind::Usubo
                | BinaryInstKind::Ssubo
                | BinaryInstKind::Umulo
                | BinaryInstKind::Smulo
                | BinaryInstKind::EvmUdivo
                | BinaryInstKind::EvmSdivo
                | BinaryInstKind::EvmUmodo
                | BinaryInstKind::EvmSmodo
                | BinaryInstKind::Uaddsat
                | BinaryInstKind::Saddsat
                | BinaryInstKind::Usubsat
                | BinaryInstKind::Ssubsat
                | BinaryInstKind::Umulsat
                | BinaryInstKind::Smulsat
                | BinaryInstKind::EvmUaddsat
                | BinaryInstKind::EvmSaddsat
                | BinaryInstKind::EvmUsubsat
                | BinaryInstKind::EvmSsubsat
                | BinaryInstKind::EvmUmulsat
                | BinaryInstKind::EvmSmulsat => (8, 3),
                _ => (3, 1),
            };
            let operands = inst.collect_values();
            if let [lhs, rhs] = operands.as_slice() {
                let (extra_gas, extra_bytes) = if *lhs == arg_val && *rhs == arg_val {
                    // Self-binary op uses `DUP1` to supply both operands.
                    (3, 1)
                } else {
                    let other = if *lhs == arg_val { *rhs } else { *lhs };
                    func.dfg.value_imm(other).map_or((0, 0), |other_imm| {
                        let cost = imm_cost(other_imm.as_i256());
                        (cost.gas, cost.bytes)
                    })
                };
                (op_gas + extra_gas, op_bytes + extra_bytes)
            } else {
                (op_gas, op_bytes)
            }
        }
        _ => (0, 0),
    }
}

/// Avoid folding a constant argument into a literal if it (or a value derived
/// from it) feeds the address or length operand of a dynamic-length
/// copy/return/revert, OR controls a branch/switch in a function with any
/// dynamic-length copy/return/revert (where SCCP could remove an incoming edge
/// and fold an address phi to a literal or create a new terminal payload match,
/// which `validate_terminal_payload_spills` treats as an unbounded literal write).
fn feeds_dynamic_length_mem_op(func: &Function, root: ValueId) -> bool {
    let mut visited: FxHashSet<ValueId> = FxHashSet::default();
    let mut worklist = vec![root];
    let mut has_dyn_mem_op: Option<bool> = None;
    visited.insert(root);

    while let Some(val) = worklist.pop() {
        for &user in func.dfg.users(val) {
            if !func.dfg.has_inst(user) || !func.layout.is_inst_inserted(user) {
                continue;
            }
            if let Some((addr, len)) = dynamic_length_mem_operands(func, user)
                && (addr == val || len == val)
            {
                return true;
            }
            if func.dfg.is_terminator(user) {
                if *has_dyn_mem_op.get_or_insert_with(|| has_dynamic_length_mem_op(func)) {
                    return true;
                }
                continue;
            }
            let effects = func.dfg.effects(user);
            if func.dfg.is_phi(user)
                || (func.dfg.call_info(user).is_none()
                    && effects.accesses.is_empty()
                    && effects.other.is_empty())
            {
                for &res in func.dfg.inst_results(user) {
                    if visited.insert(res) {
                        worklist.push(res);
                    }
                }
            }
        }
    }
    false
}

fn has_dynamic_length_mem_op(func: &Function) -> bool {
    for block in func.layout.iter_block() {
        for inst in func.layout.iter_inst(block) {
            if dynamic_length_mem_operands(func, inst).is_some() {
                return true;
            }
        }
    }
    false
}

fn dynamic_length_mem_operands(
    func: &Function,
    inst: sonatina_ir::InstId,
) -> Option<(ValueId, ValueId)> {
    if let Some(op) = func.dfg.downcast::<&evm::EvmCalldataCopy>(inst) {
        return (!func.dfg.value_is_imm(*op.len())).then_some((*op.dst_addr(), *op.len()));
    }
    if let Some(op) = func.dfg.downcast::<&evm::EvmCodeCopy>(inst) {
        return (!func.dfg.value_is_imm(*op.len())).then_some((*op.dst_addr(), *op.len()));
    }
    if let Some(op) = func.dfg.downcast::<&evm::EvmExtCodeCopy>(inst) {
        return (!func.dfg.value_is_imm(*op.len())).then_some((*op.dst_addr(), *op.len()));
    }
    if let Some(op) = func.dfg.downcast::<&evm::EvmReturnDataCopy>(inst) {
        return (!func.dfg.value_is_imm(*op.len())).then_some((*op.dst_addr(), *op.len()));
    }
    if let Some(op) = func.dfg.downcast::<&evm::EvmMcopy>(inst) {
        return (!func.dfg.value_is_imm(*op.len())).then_some((*op.dest(), *op.len()));
    }
    if let Some(op) = func.dfg.downcast::<&evm::EvmReturn>(inst) {
        return (!func.dfg.value_is_imm(*op.len())).then_some((*op.addr(), *op.len()));
    }
    if let Some(op) = func.dfg.downcast::<&evm::EvmRevert>(inst) {
        return (!func.dfg.value_is_imm(*op.len())).then_some((*op.addr(), *op.len()));
    }
    None
}
