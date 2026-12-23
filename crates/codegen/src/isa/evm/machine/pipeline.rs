use sonatina_ir::{Module, module::FuncRef};
use tracing::debug_span;

use crate::{
    object::lowering::{MachinePassKind, StepKind},
    optim::{
        const_args::specialize_const_args,
        pipeline::{Pass, PassScope, run_function_pass_round},
        steps::StepRecorder,
        switch_formation::SwitchFormation,
    },
};

use super::{
    super::{
        DenseJumpTableMode, EvmCostPolicy, ImmediateMaterializationMode, LateCleanupProfile,
        SwitchLoweringStrategy,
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
    run_machine_opt_pipeline_with_policy(
        module,
        funcs,
        &[],
        profile,
        switch_strategy,
        true,
        imm_mode,
        None,
        reach_depth,
        recorder,
    )
}

/// Runs the machine passes on `funcs`, every function of the section's
/// machine module, whose entry and includes are `roots`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn run_machine_opt_pipeline_with_policy(
    module: &Module,
    funcs: &[FuncRef],
    roots: &[FuncRef],
    profile: LateCleanupProfile,
    switch_strategy: SwitchLoweringStrategy,
    allow_dense_jump_tables: bool,
    imm_mode: ImmediateMaterializationMode,
    cost_policy: Option<EvmCostPolicy>,
    reach_depth: u8,
    mut recorder: Option<&mut StepRecorder>,
) -> Result<(), String> {
    let _span = debug_span!(
        "sonatina.codegen.evm.machine.pipeline",
        funcs = funcs.len(),
        passes = MACHINE_PASSES.len()
    )
    .entered();
    if profile != LateCleanupProfile::Off {
        specialize_const_args(module, funcs, roots, recorder.as_deref_mut());
    }
    let mut func_behavior_dirty = true;
    run_function_pass_round(
        module,
        MACHINE_PASSES,
        &mut func_behavior_dirty,
        PassScope::Machine(funcs, recorder.as_deref_mut()),
    );
    match (switch_strategy, cost_policy) {
        (SwitchLoweringStrategy::Auto, Some(policy)) => {
            let kind = (MachinePassKind::LowerSwitches, StepKind::LowerSwitches);
            StepRecorder::run_pass_with_ref(
                recorder.as_deref_mut(),
                module,
                funcs,
                kind,
                |func, function| {
                    let eff_runs = policy.effective_runs_for_hints(module.ctx.func_hints(func));
                    let jump_table_mode = if allow_dense_jump_tables {
                        DenseJumpTableMode::for_policy(switch_strategy, profile, Some(eff_runs))
                    } else {
                        DenseJumpTableMode::Disabled
                    };
                    if jump_table_mode.is_enabled() {
                        SwitchFormation::new().run_evm_dense_with_mode(
                            function,
                            jump_table_mode,
                            reach_depth,
                        );
                    }
                    lower_switches_for_runs(
                        function,
                        reach_depth,
                        jump_table_mode,
                        imm_mode,
                        Some(eff_runs),
                    );
                },
            );
        }
        (SwitchLoweringStrategy::Linear, _) => {}
        (SwitchLoweringStrategy::Auto, None) if profile == LateCleanupProfile::Off => {}
        (SwitchLoweringStrategy::Auto, None) | (SwitchLoweringStrategy::Tree, _) => {
            let jump_table_mode = if allow_dense_jump_tables {
                DenseJumpTableMode::for_policy(switch_strategy, profile, None)
            } else {
                DenseJumpTableMode::Disabled
            };
            let run_trees = switch_strategy == SwitchLoweringStrategy::Tree
                || profile == LateCleanupProfile::Speed;
            if jump_table_mode.is_enabled() || run_trees {
                let kind = (MachinePassKind::LowerSwitches, StepKind::LowerSwitches);
                StepRecorder::run_pass(recorder.as_deref_mut(), module, funcs, kind, |function| {
                    if jump_table_mode.is_enabled() {
                        SwitchFormation::new().run_evm_dense_with_mode(
                            function,
                            jump_table_mode,
                            reach_depth,
                        );
                    }
                    if run_trees {
                        lower_switches(function, reach_depth, jump_table_mode, imm_mode);
                    }
                });
            }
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
    StepRecorder::run_pass(recorder.as_deref_mut(), module, funcs, kind, |function| {
        coalesce_machine_copies(function);
    });
    if profile != LateCleanupProfile::Off {
        let kind = (MachinePassKind::SelectBitFields, StepKind::SelectBitFields);
        StepRecorder::run_pass(recorder.as_deref_mut(), module, funcs, kind, |function| {
            super::bit_field::select_bit_fields(function);
        });
        let kind = (
            MachinePassKind::ScheduleHashStores,
            StepKind::ScheduleHashStores,
        );
        StepRecorder::run_pass(recorder, module, funcs, kind, |function| {
            super::schedule::schedule_hash_stores(function);
        });
    }
    verify_machine_module(module, funcs)
}
