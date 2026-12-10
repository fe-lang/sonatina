mod address_observation;
mod backend;
mod cost_policy;
pub(crate) mod dyn_sp;
mod emit;
mod escape_scan;
mod exact_func_merge;
mod fixed_slots;
mod frame_layout;
mod heap_plan;
mod high_alias;
mod immediate;
mod jump_table;
mod late_block_merge;
mod late_section_merge;
mod local_malloc;
mod lowering_record;
mod machine;
mod malloc_plan;
mod memory_plan;
pub mod opcode;
mod ordered_store_pair;
mod pipeline;
mod placement_search;
mod prepare;
mod private_malloc;
mod ptr_escape;
mod ptr_provenance;
pub(crate) mod static_arena_alloc;
#[doc(hidden)]
pub mod test_util;
mod verify;

use sonatina_triple::EvmVersion;

/// The earliest fork that the EVM backend compiles.
pub(crate) const MIN_EVM_FORK: EvmVersion = EvmVersion::Osaka;

pub use backend::{
    EvmBackend, ImmediateMaterializationMode, LateCleanupProfile, PushWidthPolicy,
    SwitchLoweringStrategy,
};
pub use cost_policy::{
    COLD_FUNC_MAX_RUNTIME_RUNS, COLD_FUNC_RUNS_DIVISOR, EIP170_RUNTIME_LIMIT,
    EVM_CODE_DEPOSIT_GAS_PER_BYTE, EvmCostPolicy, INITIAL_RUNTIME_BUDGET,
    INITIAL_RUNTIME_BUDGET_HEADROOM, RunsTarget, breakeven_runs, is_runtime_section_name,
};
pub use prepare::EvmPreparedSection;

pub(crate) use backend::PrepareSectionError;
pub(crate) use lowering_record::record_section_lowering;

pub(crate) use dyn_sp::DynSpInitKind;
#[cfg(test)]
pub(crate) use emit::fold_stack_actions;
pub(crate) use emit::{
    immediate_u32, is_plain_inst, is_push_opcode, referenced_insn_label_targets,
};
pub(crate) use frame_layout::{DynamicFrameLayout, FrameLocalWord};
pub(crate) use high_alias::canonicalize_alias_value;
#[cfg(test)]
pub(crate) use immediate::immediate_materialization_code_len;
pub(crate) use immediate::{
    ImmediateMaterializationPlan, immediate_materialization_code_len_for_mode,
    immediate_materialization_cost_i256_for_mode, immediate_materialization_cost_i256_for_runs,
    immediate_materialization_plan, immediate_materialization_plan_for_mode,
    immediate_materialization_plan_for_runs, u32_to_be, u256_to_be,
};
pub(crate) use jump_table::{
    ABS16_DISPATCH_BYTES, ABS16_DISPATCH_GAS, DenseJumpTableMode, FOUR_TARGET_ENTRIES,
    MAX_DENSE_ENTRIES, compress_rel8_jump_tables, dense_jump_table_for_mode,
    four_target_direct_is_profitable, is_bare_jump_trampoline, known_u64_upper_bound,
    qualifies_for_dense_jump_table, resolve_branch_outcome,
};
pub(crate) use local_malloc::promote_local_mallocs;
pub(crate) use memory_plan::{
    DYN_SP_SLOT, FREE_PTR_SLOT, MachineFuncPlan, ObjLoc, STATIC_BASE, WORD_BYTES,
};
pub(crate) use opcode::OpCode;
pub(crate) use ordered_store_pair::sink_ordered_store_pairs;
pub(crate) use prepare::{EvmFunctionPlan, EvmSectionPlan};
pub(crate) use ptr_escape::{PtrEscapeSummaries, compute_ptr_escape_summaries};
#[cfg(test)]
pub(crate) use sonatina_ir::isa::evm::Evm;
pub(crate) use sonatina_ir::module::FuncRef;
pub(crate) use verify::{
    check_delegation_opcode_conflict, collect_unsupported_evm_calls, instruction_fork_errors,
    validate_supported_lowering_ir,
};

#[cfg(test)]
mod tests;
