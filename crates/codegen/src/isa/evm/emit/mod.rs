mod alloc;
mod insn;
mod layout;
mod sites;
mod stack;

pub(crate) use alloc::FinalAlloc;
pub(crate) use layout::{
    LateBlockAliasPlan, compute_function_entry_jump_targets, compute_late_block_alias_plan,
    evm_emission_block_order, materialize_jumpdests, referenced_insn_label_targets,
    rewrite_evm_local_fallthrough_layout,
};
pub(crate) use sites::{block_action_sites, emits_after};
pub(crate) use stack::{
    dup_op, fold_stack_actions, immediate_u32, is_plain_inst, is_push_opcode, perform_action,
    perform_actions, prune_redundant_opcode_sequences,
    prune_redundant_opcode_sequences_post_jump_tables, push_immediate_u256, push_op,
    split_at_continuation,
};

use tracing::trace_span;

use crate::{
    machinst::lower::{Lower, LoweredFunction},
    stackalloc::{Action, ActionSite, Allocator},
};
use sonatina_ir::{BlockId, Function, Module, module::FuncRef};

use self::stack::{enter_frame_initialized, leave_frame};
use super::{
    DYN_SP_SLOT, DenseJumpTableMode, DynSpInitKind, DynamicFrameLayout, EvmBackend,
    EvmFunctionPlan, EvmSectionPlan, FREE_PTR_SLOT, LateCleanupProfile, RunsTarget,
    late_block_merge::run_late_block_merge_for_runs,
    machine::{
        lazy_frame::{FrameSite, LazyFramePlan},
        verify::verify_machine_function,
    },
    opcode::OpCode,
    stack_replay::{capture_boundaries, identify_words},
};

pub(crate) struct EvmMachineFunctionLowering<'a> {
    backend: &'a EvmBackend,
    section_plan: &'a EvmSectionPlan,
    function_plan: &'a EvmFunctionPlan,
    runs_target: Option<RunsTarget>,
}

impl<'a> EvmMachineFunctionLowering<'a> {
    pub(crate) fn new(
        backend: &'a EvmBackend,
        section_plan: &'a EvmSectionPlan,
        function_plan: &'a EvmFunctionPlan,
        runs_target: Option<RunsTarget>,
    ) -> Self {
        Self {
            backend,
            section_plan,
            function_plan,
            runs_target,
        }
    }

    fn dyn_base(&self) -> u32 {
        self.section_plan.dyn_base
    }

    fn jump_table_mode(&self) -> DenseJumpTableMode {
        DenseJumpTableMode::for_policy(
            self.backend.switch_lowering_strategy,
            self.backend.late_cleanup_profile,
            self.runs_target,
        )
    }

    fn frame_layout(&self) -> Option<DynamicFrameLayout> {
        self.function_plan.mem_plan.dynamic_frame_layout()
    }

    fn emit_frame_enter(&self, ctx: &mut Lower<OpCode>, frame_layout: DynamicFrameLayout) {
        enter_frame_initialized(ctx, frame_layout, self.section_plan.shares_free_ptr);
    }

    fn emit_frame_leave(&self, ctx: &mut Lower<OpCode>, frame_layout: DynamicFrameLayout) {
        leave_frame(ctx, frame_layout, self.section_plan.shares_free_ptr);
    }

    fn canonical_block_target(&self, block: BlockId) -> BlockId {
        self.function_plan
            .block_aliases
            .get(&block)
            .copied()
            .unwrap_or(block)
    }

    fn is_elided_block(&self, block: BlockId) -> bool {
        self.function_plan.block_aliases.contains_key(&block)
    }

    fn emit_actions(
        &self,
        ctx: &mut Lower<OpCode>,
        actions: &[Action],
        frame_layout: Option<DynamicFrameLayout>,
        site: ActionSite,
    ) {
        perform_actions(
            ctx,
            actions,
            frame_layout,
            site,
            self.backend.immediate_materialization_mode,
            self.runs_target,
        );
    }

    fn lazy_frame_plan_matches(&self, pred: impl FnOnce(&LazyFramePlan) -> bool) -> bool {
        self.function_plan
            .frame_summary
            .lowering
            .as_ref()
            .is_some_and(pred)
    }

    fn has_lazy_frame_lowering(&self) -> bool {
        self.function_plan.frame_summary.lowering.is_some()
    }

    fn frontier_init_kind(&self, inst: sonatina_ir::InstId) -> Option<DynSpInitKind> {
        let plan = &self.function_plan.dyn_sp_plan;
        if plan.checked_frontier_init_calls.contains(&inst) {
            Some(DynSpInitKind::Checked)
        } else if plan.frontier_init_calls.contains(&inst) {
            Some(DynSpInitKind::Always)
        } else {
            None
        }
    }

    fn emit_lazy_frame_before_site(
        &self,
        ctx: &mut Lower<OpCode>,
        frame_layout: Option<DynamicFrameLayout>,
        site: FrameSite,
    ) {
        let Some(frame_layout) = frame_layout else {
            return;
        };
        if self.lazy_frame_plan_matches(|plan| plan.enter_before_site(site)) {
            self.emit_frame_enter(ctx, frame_layout);
        }
        if self.lazy_frame_plan_matches(|plan| plan.exit_before_site(site)) {
            self.emit_frame_leave(ctx, frame_layout);
        }
    }

    fn emit_lazy_frame_after_site(
        &self,
        ctx: &mut Lower<OpCode>,
        frame_layout: Option<DynamicFrameLayout>,
        site: FrameSite,
    ) {
        if self.lazy_frame_plan_matches(|plan| plan.exit_after_site(site))
            && let Some(frame_layout) = frame_layout
        {
            self.emit_frame_leave(ctx, frame_layout);
        }
    }

    /// Emits a site's actions and the plan's transitions around them, with the
    /// folded actions numbered from `first_index`.
    fn emit_site_actions(
        &self,
        ctx: &mut Lower<OpCode>,
        actions: &[Action],
        frame_layout: Option<DynamicFrameLayout>,
        site: FrameSite,
        first_index: usize,
    ) {
        for (index, action) in fold_stack_actions(actions).into_iter().enumerate() {
            let index = first_index
                .checked_add(index)
                .expect("lazy frame action index overflow");
            if self.lazy_frame_plan_matches(|plan| plan.enter_before_action(site, index))
                && let Some(frame_layout) = frame_layout
            {
                self.emit_frame_enter(ctx, frame_layout);
            }
            perform_action(
                ctx,
                action,
                frame_layout,
                site.action_site(),
                self.backend.immediate_materialization_mode,
                self.runs_target,
            );
            if self.lazy_frame_plan_matches(|plan| plan.exit_after_action(site, index))
                && let Some(frame_layout) = frame_layout
            {
                self.emit_frame_leave(ctx, frame_layout);
            }
        }
    }

    fn emit_actions_for_site(
        &self,
        ctx: &mut Lower<OpCode>,
        actions: &[Action],
        frame_layout: Option<DynamicFrameLayout>,
        site: FrameSite,
    ) {
        self.emit_lazy_frame_before_site(ctx, frame_layout, site);
        self.emit_site_actions(ctx, actions, frame_layout, site, 0);
        self.emit_lazy_frame_after_site(ctx, frame_layout, site);
    }

    pub(crate) fn lower_prepared_machine_function(
        &self,
        module: &Module,
        func: FuncRef,
    ) -> Result<LoweredFunction<OpCode>, String> {
        let mut emitted_block_order = self.function_plan.emitted_block_order.clone();
        let _span = trace_span!(
            "sonatina.codegen.evm.lower_prepared_machine_function",
            func_ref = func.as_u32(),
            blocks = emitted_block_order.len()
        )
        .entered();
        module
            .func_store
            .view(func, |function| verify_machine_function(func, function))?;
        let mut vcode = {
            let _span =
                trace_span!("sonatina.codegen.evm.lower_prepared_machine_function.lower").entered();
            module.func_store.view(func, |function| {
                let alloc = FinalAlloc::new(
                    self.function_plan.alloc.clone(),
                    self.function_plan.mem_plan.clone(),
                );
                let lower = Lower::new(&module.ctx, function, &emitted_block_order)
                    .with_lowering_record(self.backend.record_lowering);
                lower
                    .lower(
                        &alloc,
                        |ctx, alloc, block| self.enter_block(ctx, alloc, block),
                        |ctx, alloc, function| self.enter_function(ctx, alloc, function),
                        |ctx, alloc, insn| self.lower_insn(ctx, alloc, insn),
                    )
                    .map_err(|e| format!("{e:?}"))
            })?
        };
        if let Some(planned) = &self.function_plan.planned_stacks {
            let _span = trace_span!(
                "sonatina.codegen.evm.lower_prepared_machine_function.identify_stack_words"
            )
            .entered();
            identify_words(&mut vcode, &emitted_block_order, planned, func);
        }
        {
            let _span = trace_span!(
                "sonatina.codegen.evm.lower_prepared_machine_function.prune_redundant_opcodes"
            )
            .entered();
            prune_redundant_opcode_sequences(&mut vcode, &emitted_block_order);
        }
        if let Some(planned) = &self.function_plan.planned_stacks {
            let _span = trace_span!(
                "sonatina.codegen.evm.lower_prepared_machine_function.capture_stack_boundaries"
            )
            .entered();
            capture_boundaries(&mut vcode, &emitted_block_order, planned);
        }
        if self.backend.late_cleanup_profile != LateCleanupProfile::Off {
            let _span = trace_span!(
                "sonatina.codegen.evm.lower_prepared_machine_function.late_block_merge"
            )
            .entered();
            module.func_store.view(func, |function| {
                run_late_block_merge_for_runs(
                    &mut vcode,
                    &mut emitted_block_order,
                    function
                        .layout
                        .entry_block()
                        .expect("prepared lowering requires an entry block"),
                    self.backend.late_cleanup_profile,
                    self.runs_target,
                );
            });
            prune_redundant_opcode_sequences(&mut vcode, &emitted_block_order);
        }
        {
            let _span = trace_span!(
                "sonatina.codegen.evm.lower_prepared_machine_function.materialize_jumpdests"
            )
            .entered();
            module.func_store.view(func, |function| {
                materialize_jumpdests(
                    &mut vcode,
                    function,
                    &emitted_block_order,
                    self.function_plan.function_entry_jumpdest,
                );
            });
        }

        Ok(LoweredFunction {
            vcode,
            block_order: emitted_block_order,
        })
    }

    fn enter_function(&self, ctx: &mut Lower<OpCode>, alloc: &dyn Allocator, function: &Function) {
        let frame_layout = self.frame_layout();
        let actions = alloc.enter_function(function);
        debug_assert!(
            !(self.function_plan.dyn_sp_plan.entry_live_frame
                && self.function_plan.dyn_sp_plan.entry_init == Some(DynSpInitKind::Always)),
            "entry with possible live-frame reentry cannot use unconditional dyn-sp init"
        );
        if let Some(kind) = self.function_plan.dyn_sp_plan.entry_init {
            stack::init_slot(ctx, DYN_SP_SLOT, self.dyn_base(), kind);
        }
        if let Some((free_ptr, kind)) = self.function_plan.entry_free_ptr {
            stack::init_slot(ctx, FREE_PTR_SLOT, free_ptr, kind);
        }

        if self.has_lazy_frame_lowering() {
            self.emit_actions_for_site(ctx, &actions, frame_layout, FrameSite::EnterFunction);
        } else {
            if let Some(frame_layout) = frame_layout {
                self.emit_frame_enter(ctx, frame_layout);
            }
            self.emit_actions(ctx, &actions, frame_layout, ActionSite::Entry);
        }
    }

    fn enter_block(&self, ctx: &mut Lower<OpCode>, _: &dyn Allocator, block: BlockId) {
        if self.is_elided_block(block) {
            return;
        }

        self.emit_lazy_frame_before_site(ctx, self.frame_layout(), FrameSite::BlockEntry(block));
    }
}
