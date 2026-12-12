use rustc_hash::{FxHashMap, FxHashSet};
use sonatina_ir::{
    Function, Immediate, InstId, Linkage, Module, ValueId,
    inst::evm::{
        EvmCalldataCopy, EvmCodeCopy, EvmExtCodeCopy, EvmMcopy, EvmReturn, EvmReturnDataCopy,
        EvmRevert,
    },
    module::FuncRef,
};

use crate::{
    object::lowering::{MachinePassKind, StepFacts, StepKind},
    optim::{
        dead_arg::{FuncPlan, rewrite_call, rewrite_function},
        signature_rewrite::rewrite_declared_signatures,
        steps::{StepLog, StepRecorder},
        uniform_const_arg::collect_call_sites_by_callee,
    },
};

use super::super::{
    EvmCostPolicy, RunsTarget, fixed_slots::func_address_taken,
    immediate_materialization_cost_i256_for_runs,
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum ConstArgState {
    Unseen,
    Const { imm: Immediate, sites: i64 },
    Varying,
}

impl ConstArgState {
    fn merge(&mut self, imm: Option<Immediate>) {
        *self = match (*self, imm) {
            (Self::Unseen, Some(imm)) => Self::Const { imm, sites: 1 },
            (Self::Const { imm: prev, sites }, Some(imm)) if prev == imm => Self::Const {
                imm: prev,
                sites: sites + 1,
            },
            _ => Self::Varying,
        };
    }
}

/// Specializes private callees on uniform constant parameters: for each
/// parameter whose call sites in the section all pass the same immediate
/// (excluding self-recursive passthroughs), replaces uses of the parameter with
/// the immediate, removes the parameter from the callee's signature and
/// `arg_values`, and removes the argument from every call site.
///
/// Runs to a fixpoint inside the machine optimization pipeline after
/// `StepRecorder::new` so per-function lowering snapshots stay intraprocedural
/// and each specialization of a callee is recorded as its own
/// `StepKind::ConstCallArgs` step under `MachinePassKind::ConstCallArgs`.
pub(crate) fn specialize_const_call_args(
    module: &Module,
    funcs: &[FuncRef],
    roots: &[FuncRef],
    cost_policy: Option<EvmCostPolicy>,
    mut recorder: Option<&mut StepRecorder>,
) {
    let mut logs = recorder
        .as_deref_mut()
        .map(|rec| rec.begin_pass(module, MachinePassKind::ConstCallArgs));

    let mut excluded: FxHashSet<FuncRef> = roots.iter().copied().collect();
    for &func_ref in funcs {
        module.func_store.view(func_ref, |func| {
            for block in func.layout.iter_block() {
                for inst in func.layout.iter_inst(block) {
                    if let Some(target) = func_address_taken(func, inst) {
                        excluded.insert(target);
                    }
                }
            }
        });
    }

    let mut eligible: Vec<FuncRef> = Vec::new();
    let mut eligible_set: FxHashSet<FuncRef> = FxHashSet::default();
    for &func_ref in funcs {
        if excluded.contains(&func_ref)
            || !module
                .ctx
                .func_sig(func_ref, |sig| sig.linkage() == Linkage::Private)
        {
            continue;
        }
        if module
            .func_store
            .view(func_ref, |func| !func.arg_values.is_empty())
        {
            eligible.push(func_ref);
            eligible_set.insert(func_ref);
        }
    }

    let call_sites = if eligible.is_empty() {
        FxHashMap::default()
    } else {
        collect_call_sites_by_callee(module, funcs, |callee| eligible_set.contains(&callee))
    };
    let mut callees_of: FxHashMap<FuncRef, Vec<FuncRef>> = FxHashMap::default();
    for &callee in &eligible {
        if let Some(sites) = call_sites.get(&callee) {
            for &(caller, _) in sites {
                callees_of.entry(caller).or_default().push(callee);
            }
        }
    }
    let func_pos: FxHashMap<FuncRef, usize> = funcs
        .iter()
        .enumerate()
        .map(|(idx, &func)| (func, idx))
        .collect();
    let mut dirty: FxHashSet<FuncRef> = eligible
        .iter()
        .copied()
        .filter(|callee| call_sites.contains_key(callee))
        .collect();
    let mut phase = 0usize;

    while !dirty.is_empty() {
        let mut next_dirty: FxHashSet<FuncRef> = FxHashSet::default();

        for &callee in &eligible {
            if !dirty.contains(&callee) {
                continue;
            }
            let Some(sites) = call_sites.get(&callee) else {
                continue;
            };
            let arity = module.func_store.view(callee, |func| func.arg_values.len());
            if arity == 0 {
                continue;
            }

            let mut callee_states = vec![ConstArgState::Unseen; arity];
            for &(caller, ref insts) in sites {
                module.func_store.view(caller, |func| {
                    for &inst in insts {
                        let Some(call) = func.dfg.cast_call(inst) else {
                            continue;
                        };
                        if call.args().len() != arity {
                            callee_states.fill(ConstArgState::Varying);
                            return;
                        }
                        for (idx, &arg_val) in call.args().iter().enumerate() {
                            if caller == callee && func.arg_values.get(idx) == Some(&arg_val) {
                                continue;
                            }
                            callee_states[idx].merge(func.dfg.value_imm(arg_val));
                        }
                    }
                });
            }

            if !callee_states
                .iter()
                .any(|state| matches!(state, ConstArgState::Const { .. }))
            {
                continue;
            }

            let runs_target =
                cost_policy.map(|p| p.effective_runs_for_hints(module.ctx.func_hints(callee)));
            let mut keep_args = vec![true; arity];
            let mut applied: Vec<(u32, Immediate)> = Vec::new();
            module.func_store.view(callee, |func| {
                for (idx, &state) in callee_states.iter().enumerate() {
                    let ConstArgState::Const { imm, sites: n } = state else {
                        continue;
                    };
                    let arg_val = func.arg_values[idx];
                    if func.dfg.value_ty(arg_val) != imm.ty()
                        || feeds_dynamic_length_mem_op(func, arg_val)
                    {
                        continue;
                    }
                    if let Some(runs @ RunsTarget::Finite(_)) = runs_target {
                        let pb = i64::from(
                            immediate_materialization_cost_i256_for_runs(imm.as_i256(), runs).bytes,
                        );
                        let mut k = 0i64;
                        for &user in func.dfg.users(arg_val) {
                            if !func.dfg.has_inst(user) || !func.layout.is_inst_inserted(user) {
                                continue;
                            }
                            if let Some(call) = func.dfg.cast_call(user)
                                && *call.callee() == callee
                            {
                                k += call
                                    .args()
                                    .iter()
                                    .enumerate()
                                    .filter(|&(arg_idx, &op)| arg_idx != idx && op == arg_val)
                                    .count() as i64;
                                continue;
                            }
                            k += func
                                .dfg
                                .inst(user)
                                .collect_values()
                                .into_iter()
                                .filter(|&op| op == arg_val)
                                .count() as i64;
                        }
                        let bytes_added = if k == 0 {
                            -n * pb - 1
                        } else {
                            (k - n) * pb - (k - 1)
                        };
                        if bytes_added > 0 {
                            continue;
                        }
                    }
                    keep_args[idx] = false;
                    applied.push((idx as u32, imm));
                }
            });
            if applied.is_empty() {
                continue;
            }

            let sig = module
                .ctx
                .get_sig(callee)
                .expect("eligible callee must have signature");
            let mut plans = FxHashMap::default();
            plans.insert(callee, FuncPlan::from_sig(&sig, keep_args));
            rewrite_declared_signatures(module, &plans);
            let plan = &plans[&callee];

            let self_calls = sites
                .iter()
                .find_map(|(caller, insts)| (*caller == callee).then_some(insts.as_slice()));
            module.func_store.modify(callee, |func| {
                for &(idx, imm) in &applied {
                    let arg_val = func.arg_values[idx as usize];
                    let imm_val = func.dfg.make_imm_value(imm);
                    func.dfg.change_to_alias(arg_val, imm_val);
                }
                let removed = rewrite_function(func, plan);
                for arg in removed {
                    func.dfg.delete_value(arg);
                }
                if let Some(insts) = self_calls {
                    for &inst in insts {
                        rewrite_call(func, inst, plan);
                    }
                }
                if let Some(logs) = logs.as_mut() {
                    let mut log = Some(&mut logs[func_pos[&callee]]);
                    StepLog::step(
                        &mut log,
                        phase,
                        StepKind::ConstCallArgs,
                        func,
                        Some(StepFacts {
                            const_args: applied.clone(),
                            ..Default::default()
                        }),
                    );
                }
            });

            for &(caller, ref insts) in sites {
                if caller == callee {
                    continue;
                }
                module.func_store.modify(caller, |func| {
                    for &inst in insts {
                        rewrite_call(func, inst, plan);
                    }
                    if let Some(logs) = logs.as_mut() {
                        let mut log = Some(&mut logs[func_pos[&caller]]);
                        StepLog::step(&mut log, phase, StepKind::ConstCallArgs, func, None);
                    }
                });
            }

            phase += 1;
            if let Some(downstream) = callees_of.get(&callee) {
                next_dirty.extend(downstream.iter().copied());
            }
        }

        dirty = next_dirty;
    }

    if let (Some(rec), Some(logs)) = (recorder, logs) {
        rec.end_pass(logs);
    }
}

/// Legality guard (not pricing): refuses to turn a parameter into a literal if
/// it (or a value derived from it) feeds the address or length operand of a
/// dynamic-length copy/`evm_return`/`evm_revert`, or controls a terminator in a
/// function containing one (where SCCP could fold an address phi to a literal).
/// A literal address on a dynamic-length copy before `evm_return`/`evm_revert`
/// matches `dynamic_terminal_payload`, which `validate_terminal_payload_spills`
/// treats as an unbounded write.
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
                if *has_dyn_mem_op.get_or_insert_with(|| {
                    func.layout
                        .iter_all_insts()
                        .any(|inst| dynamic_length_mem_operands(func, inst).is_some())
                }) {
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

fn dynamic_length_mem_operands(func: &Function, inst: InstId) -> Option<(ValueId, ValueId)> {
    if let Some(op) = func.dfg.downcast::<&EvmCalldataCopy>(inst) {
        return (!func.dfg.value_is_imm(*op.len())).then_some((*op.dst_addr(), *op.len()));
    }
    if let Some(op) = func.dfg.downcast::<&EvmCodeCopy>(inst) {
        return (!func.dfg.value_is_imm(*op.len())).then_some((*op.dst_addr(), *op.len()));
    }
    if let Some(op) = func.dfg.downcast::<&EvmExtCodeCopy>(inst) {
        return (!func.dfg.value_is_imm(*op.len())).then_some((*op.dst_addr(), *op.len()));
    }
    if let Some(op) = func.dfg.downcast::<&EvmReturnDataCopy>(inst) {
        return (!func.dfg.value_is_imm(*op.len())).then_some((*op.dst_addr(), *op.len()));
    }
    if let Some(op) = func.dfg.downcast::<&EvmMcopy>(inst) {
        return (!func.dfg.value_is_imm(*op.len())).then_some((*op.dest(), *op.len()));
    }
    if let Some(op) = func.dfg.downcast::<&EvmReturn>(inst) {
        return (!func.dfg.value_is_imm(*op.len())).then_some((*op.addr(), *op.len()));
    }
    if let Some(op) = func.dfg.downcast::<&EvmRevert>(inst) {
        return (!func.dfg.value_is_imm(*op.len())).then_some((*op.addr(), *op.len()));
    }
    None
}
