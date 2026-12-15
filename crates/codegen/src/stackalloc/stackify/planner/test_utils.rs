use crate::{
    cfg_scc::CfgSccAnalysis,
    domtree::DomTree,
    isa::evm::{DenseJumpTableMode, ImmediateMaterializationMode},
    liveness::Liveness,
    stackalloc::{
        normalize_value_alias_map,
        stackify::{
            builder::{
                StackifyContext, StackifyReachability, StackifySearchProfile, compute_remat_actions,
            },
            templates::{
                compute_def_info, compute_dom_depth, compute_merge_separated,
                compute_phi_out_sources, compute_phi_results, function_has_internal_return,
            },
        },
    },
};
use cranelift_entity::SecondaryMap;
use sonatina_ir::{BlockId, Function, ValueId, cfg::ControlFlowGraph};

pub(super) fn build_stackify_test_context<'a>(
    func: &'a Function,
    cfg: &'a ControlFlowGraph,
    dom: &'a DomTree,
    liveness: &'a Liveness,
    entry: BlockId,
    scc: CfgSccAnalysis,
    reach: StackifyReachability,
) -> StackifyContext<'a> {
    let mut value_aliases: SecondaryMap<ValueId, Option<ValueId>> = SecondaryMap::new();
    for value in func.dfg.values.keys() {
        value_aliases[value] = Some(value);
    }
    normalize_value_alias_map(func, &mut value_aliases);

    let dom_depth = compute_dom_depth(dom, entry);
    let def_info = compute_def_info(func, entry, &value_aliases);
    let phi_results = compute_phi_results(func, &value_aliases);
    let phi_out_sources = compute_phi_out_sources(func, cfg, &value_aliases);
    let spill_slot_interference =
        crate::stackalloc::stackify::slots::SpillSlotInterference::compute(
            func,
            cfg,
            liveness,
            &phi_results,
            &value_aliases,
        );
    let remat_actions =
        compute_remat_actions(func, &value_aliases, ImmediateMaterializationMode::Balanced);
    let merge_separated =
        compute_merge_separated(func, cfg, dom, &def_info, &value_aliases, &phi_out_sources);

    StackifyContext {
        func,
        cfg,
        dom,
        liveness,
        scratch_barred: Vec::new(),
        entry,
        scc,
        dom_depth,
        def_info,
        phi_results,
        phi_out_sources,
        merge_separated,
        spill_slot_interference,
        has_internal_return: function_has_internal_return(func),
        reach,
        search_profile: StackifySearchProfile::Exact,
        value_aliases,
        remat_actions,
        stack_cached_immediates: Default::default(),
        runs_target: None,
        record_entry_stacks: false,
        jump_table_mode: DenseJumpTableMode::Disabled,
        imm_mode: ImmediateMaterializationMode::Balanced,
    }
}
