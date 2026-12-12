use rustc_hash::{FxHashMap, FxHashSet};
use sonatina_ir::{
    Function, Immediate, Linkage, Module, U256, ValueId,
    inst::{BinaryInstKind, InstClassKind, control_flow, evm},
    module::FuncRef,
};
use tracing::debug_span;

use crate::{
    object::lowering::{MachinePassKind, StepFacts, StepKind},
    optim::{
        pipeline::{Pass, run_function_pass_round},
        steps::{StepLog, StepRecorder},
    },
};

use super::{
    super::{LateCleanupProfile, SwitchLoweringStrategy, fixed_slots},
    branch::canonicalize_machine_branch_conditions,
    copy::coalesce_machine_copies,
    switch::lower_switches,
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
    reach_depth: u8,
    recorder: Option<&mut StepRecorder>,
) -> Result<(), String> {
    run_machine_opt_pipeline_with_const_arg_excluded(
        module,
        funcs,
        profile,
        switch_strategy,
        reach_depth,
        None,
        recorder,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn run_machine_opt_pipeline_with_const_arg_excluded(
    module: &Module,
    funcs: &[FuncRef],
    profile: LateCleanupProfile,
    switch_strategy: SwitchLoweringStrategy,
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
        propagate_uniform_const_call_args(module, funcs, excluded, recorder.as_deref_mut());
    }
    let mut func_behavior_dirty = true;
    run_function_pass_round(
        module,
        MACHINE_PASSES,
        &mut func_behavior_dirty,
        Some(funcs),
        recorder.as_deref_mut(),
    );
    let use_tree = match switch_strategy {
        SwitchLoweringStrategy::Auto => profile == LateCleanupProfile::Speed,
        SwitchLoweringStrategy::Linear => false,
        SwitchLoweringStrategy::Tree => true,
    };
    if use_tree {
        let kind = (MachinePassKind::LowerSwitches, StepKind::LowerSwitches);
        StepRecorder::run_pass(recorder.as_deref_mut(), module, funcs, kind, |function| {
            lower_switches(function, reach_depth)
        });
    }
    if profile == LateCleanupProfile::Size {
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

            let mut applied: Vec<(u32, Immediate)> = Vec::new();
            module.func_store.modify(callee, |func| {
                for (idx, &state) in callee_states.iter().enumerate() {
                    let ConstArgState::Const(imm) = state else {
                        continue;
                    };
                    let arg_val = func.arg_values[idx];
                    if func.dfg.users_num(arg_val) == 0
                        || func.dfg.value_ty(arg_val) != imm.ty()
                        || !const_arg_is_profitable(func, arg_val, imm)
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
/// stack and the callee must `POP` it. Only substitute `imm` when it enables
/// real constant folding, control-flow simplification, or repeated `PUSH0`
/// savings without scattering wide immediates or turning an allocation pointer
/// into a literal dynamic-length terminal payload address.
fn const_arg_is_profitable(func: &Function, arg_val: ValueId, imm: Immediate) -> bool {
    if feeds_dynamic_length_mem_op(func, arg_val) {
        return false;
    }

    let total_uses = func.dfg.users_num(arg_val);
    let is_wide = imm.as_i256().to_u256() > U256::from(u32::MAX);
    let mut folding_uses = 0usize;
    let mut non_folding_uses = 0usize;

    for &user in func.dfg.users(arg_val) {
        if !func.dfg.has_inst(user) || !func.layout.is_inst_inserted(user) {
            continue;
        }
        let inst = func.dfg.inst(user);
        let folds = if func.dfg.downcast::<&control_flow::Br>(user).is_some()
            || func.dfg.downcast::<&control_flow::BrTable>(user).is_some()
        {
            true
        } else {
            match inst.kind() {
                InstClassKind::Unary(_) | InstClassKind::Cast(_) => true,
                InstClassKind::Binary(bin_kind) => {
                    let operands = inst.collect_values();
                    operands
                        .iter()
                        .all(|&op| op == arg_val || func.dfg.value_is_imm(op))
                        || (imm.is_zero() && binary_folds_with_zero(bin_kind))
                        || (imm.is_one() && binary_folds_with_one(bin_kind))
                }
                _ => false,
            }
        };
        if folds {
            folding_uses += 1;
        } else {
            non_folding_uses += 1;
        }
    }

    (imm.is_zero() && total_uses >= 2) || (folding_uses >= 1 && (!is_wide || non_folding_uses == 0))
}

fn binary_folds_with_zero(kind: BinaryInstKind) -> bool {
    matches!(
        kind,
        BinaryInstKind::Add
            | BinaryInstKind::Sub
            | BinaryInstKind::Mul
            | BinaryInstKind::And
            | BinaryInstKind::Or
            | BinaryInstKind::Xor
            | BinaryInstKind::Shl
            | BinaryInstKind::Shr
            | BinaryInstKind::Sar
            | BinaryInstKind::Udiv
            | BinaryInstKind::Sdiv
            | BinaryInstKind::EvmUdiv
            | BinaryInstKind::EvmSdiv
            | BinaryInstKind::Umod
            | BinaryInstKind::Smod
            | BinaryInstKind::EvmUmod
            | BinaryInstKind::EvmSmod
    )
}

fn binary_folds_with_one(kind: BinaryInstKind) -> bool {
    matches!(
        kind,
        BinaryInstKind::Mul
            | BinaryInstKind::Udiv
            | BinaryInstKind::Sdiv
            | BinaryInstKind::EvmUdiv
            | BinaryInstKind::EvmSdiv
            | BinaryInstKind::Umod
            | BinaryInstKind::Smod
            | BinaryInstKind::EvmUmod
            | BinaryInstKind::EvmSmod
    )
}

/// Avoid folding a pointer argument into a literal if it (or an offset derived
/// from it) feeds the address operand of a dynamic-length copy/return/revert,
/// which `validate_terminal_payload_spills` treats as an unbounded upward
/// literal write.
fn feeds_dynamic_length_mem_op(func: &Function, root: ValueId) -> bool {
    let mut visited: FxHashSet<ValueId> = FxHashSet::default();
    let mut worklist = vec![root];
    visited.insert(root);

    while let Some(val) = worklist.pop() {
        for &user in func.dfg.users(val) {
            if !func.dfg.has_inst(user) || !func.layout.is_inst_inserted(user) {
                continue;
            }
            if is_dynamic_length_addr_use(func, user, val) {
                return true;
            }
            if func.dfg.is_phi(user)
                || matches!(
                    func.dfg.inst(user).kind(),
                    InstClassKind::Binary(BinaryInstKind::Add | BinaryInstKind::Sub)
                        | InstClassKind::Cast(_)
                )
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

fn is_dynamic_length_addr_use(func: &Function, inst: sonatina_ir::InstId, val: ValueId) -> bool {
    if let Some(op) = func.dfg.downcast::<&evm::EvmCalldataCopy>(inst) {
        return *op.dst_addr() == val && !func.dfg.value_is_imm(*op.len());
    }
    if let Some(op) = func.dfg.downcast::<&evm::EvmCodeCopy>(inst) {
        return *op.dst_addr() == val && !func.dfg.value_is_imm(*op.len());
    }
    if let Some(op) = func.dfg.downcast::<&evm::EvmExtCodeCopy>(inst) {
        return *op.dst_addr() == val && !func.dfg.value_is_imm(*op.len());
    }
    if let Some(op) = func.dfg.downcast::<&evm::EvmReturnDataCopy>(inst) {
        return *op.dst_addr() == val && !func.dfg.value_is_imm(*op.len());
    }
    if let Some(op) = func.dfg.downcast::<&evm::EvmMcopy>(inst) {
        return *op.dest() == val && !func.dfg.value_is_imm(*op.len());
    }
    if let Some(op) = func.dfg.downcast::<&evm::EvmReturn>(inst) {
        return *op.addr() == val && !func.dfg.value_is_imm(*op.len());
    }
    if let Some(op) = func.dfg.downcast::<&evm::EvmRevert>(inst) {
        return *op.addr() == val && !func.dfg.value_is_imm(*op.len());
    }
    false
}
