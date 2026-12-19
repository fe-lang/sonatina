use indexmap::IndexMap;
use rustc_hash::{FxBuildHasher, FxHashMap, FxHashSet};
use sonatina_ir::{
    BlockId, Function, InstId, InstSetExt, Module, Type, Value, ValueId,
    cfg::ControlFlowGraph,
    inst::{cast::Bitcast, data::Alloca, evm::inst_set::EvmInstKind},
    isa::{Isa, evm::Evm},
    module::{FuncRef, ModuleCtx},
};

use crate::{
    cfg_scc::CfgSccAnalysis,
    module_analysis::CallGraphSchedule,
    optim::load_store::{WordTailMask, word_tail_mask},
};

use super::{
    EvmBackend, LateCleanupProfile,
    malloc_plan::compute_malloc_escape_kinds_for_function,
    prepare::function_free_ptr_slot_facts,
    private_malloc::{PrivateArgExtentCache, PrivateMallocUseAnalysis},
    ptr_escape::PtrEscapeSummaries,
    ptr_provenance::compute_provenance,
};

/// The largest malloc moved into a dynamic (recursive) frame, so recursive
/// stack frames stay small.
const MAX_RECURSIVE_LOCAL_MALLOC_BYTES: u32 = 256;
/// Size threshold for first-tier static local malloc promotion; candidates up
/// to this size are admitted before larger candidates share the residual
/// per-function budget.
const PREFERRED_STATIC_LOCAL_MALLOC_BYTES: u32 = 1024;
/// Total promoted byte budget (and non-recursive per-object ceiling) per
/// non-recursive function so cold-path buffers cannot expand the static arena
/// unboundedly.
const MAX_STATIC_LOCAL_MALLOC_FUNC_BYTES: u32 = 2048;

/// Moves each constant-size malloc that cannot escape its function, whose
/// address only addresses its own bytes (including through private callees in
/// the section, so no address bits are observable and accesses stay bounded),
/// and that runs at most once per call (it lies in no CFG cycle) into a frame
/// slot. Direct return and revert payloads in the allocating function keep
/// their fixed terminal buffers (buffers passed to private callees that
/// return/revert are safely promoted as static frames). Memory
/// planning places the slot in the static arena, so the buffer needs neither
/// the free pointer nor heap memory above every frame. A cycle could keep an
/// earlier visit's buffer alive through a local container, which one frame
/// slot cannot represent, so mallocs in cycles stay on the heap. A moved
/// malloc no longer advances the free pointer, so a section whose code
/// accesses the free-pointer slot keeps every malloc.
pub(crate) fn promote_local_mallocs(
    module: &Module,
    funcs: &[FuncRef],
    backend: &EvmBackend,
    ptr_escape: &PtrEscapeSummaries,
) -> bool {
    if funcs.iter().any(|&func| {
        module.func_store.view(func, |function| {
            function_free_ptr_slot_facts(function, backend).touches
        })
    }) {
        return false;
    }
    let schedule = CallGraphSchedule::compute(module, funcs);
    let func_set: FxHashSet<FuncRef> = funcs.iter().copied().collect();
    let mut arg_extent_cache = PrivateArgExtentCache::default();

    // Pass 1: per-function dead-malloc erasure and Tier-1 (`<= preferred`)
    // promotion, plus collecting eligible Tier-2 (`> preferred`, up to
    // `MAX_STATIC_LOCAL_MALLOC_FUNC_BYTES`) candidates for section-level gating.
    let mut func_states: FxHashMap<FuncRef, FuncPromotionState> = FxHashMap::default();
    let mut has_caller: FxHashSet<FuncRef> = FxHashSet::default();
    let mut callees_by_func: FxHashMap<FuncRef, Vec<FuncRef>> = FxHashMap::default();

    for &func in funcs {
        let is_recursive = schedule.is_recursive(func);
        let max_bytes = if is_recursive {
            MAX_RECURSIVE_LOCAL_MALLOC_BYTES
        } else {
            MAX_STATIC_LOCAL_MALLOC_FUNC_BYTES
        };
        let preferred_bytes = if is_recursive {
            MAX_RECURSIVE_LOCAL_MALLOC_BYTES
        } else {
            PREFERRED_STATIC_LOCAL_MALLOC_BYTES
        };
        let max_func_bytes = if is_recursive {
            u32::MAX
        } else {
            MAX_STATIC_LOCAL_MALLOC_FUNC_BYTES
        };
        let state = module.func_store.view(func, |function| {
            collect_func_promotion_state(
                module,
                &func_set,
                function,
                &module.ctx,
                backend,
                ptr_escape,
                max_bytes,
                preferred_bytes,
                max_func_bytes,
                &mut arg_extent_cache,
            )
        });
        for &callee in &state.section_callees {
            has_caller.insert(callee);
        }
        callees_by_func.insert(func, state.section_callees.clone());
        func_states.insert(func, state);
    }

    // Propagate memory-allocation hazards upward across the section call graph
    // so pure non-memory helpers on bypass paths do not block Tier-2 promotion.
    let mut func_has_memory_hazard: FxHashMap<FuncRef, bool> = func_states
        .iter()
        .map(|(&func, state)| (func, state.direct_memory_hazard))
        .collect();
    loop {
        let mut changed = false;
        for &func in funcs {
            if func_has_memory_hazard[&func] {
                continue;
            }
            if callees_by_func[&func]
                .iter()
                .any(|callee| func_has_memory_hazard.get(callee).copied().unwrap_or(true))
            {
                func_has_memory_hazard.insert(func, true);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    let funcs_with_mem: FxHashSet<FuncRef> = func_states
        .iter()
        .filter_map(|(&func, state)| {
            (state.has_live_non_revert_malloc || state.has_live_alloca).then_some(func)
        })
        .collect();

    // Pass 2: admit Tier-2 oversized (`> 1,024 B`) candidates only when they
    // cannot raise the static arena base or displace allocas on a non-reverting
    // bypass path (either inside the same function or in another function).
    let mut promotions = Vec::new();
    for &func in funcs {
        let other_has_mem = funcs_with_mem.iter().any(|&other| other != func);
        let state = func_states.get_mut(&func).expect("state computed");
        if !state.tier2_candidates.is_empty() {
            let blocked_as_callee = has_caller.contains(&func) && other_has_mem;
            if !blocked_as_callee {
                module.func_store.view(func, |function| {
                    let mut cfg = ControlFlowGraph::new();
                    cfg.compute(function);
                    for (block, promotion) in state.tier2_candidates.drain(..) {
                        let size = promotion.size;
                        let Some(next_total) = state.promoted_bytes.checked_add(size) else {
                            continue;
                        };
                        if next_total > state.max_func_bytes {
                            continue;
                        }
                        let bypass_blocks = compute_non_reverting_bypass_blocks(
                            function,
                            &cfg,
                            &backend.isa,
                            block,
                        );
                        if !bypass_blocks.is_empty()
                            && bypass_blocks_have_memory_hazard(
                                function,
                                &backend.isa,
                                &bypass_blocks,
                                &state.dead_insts,
                                &func_has_memory_hazard,
                            )
                        {
                            continue;
                        }
                        state.promoted_bytes = next_total;
                        state.selected.push(promotion);
                    }
                });
            }
        }
        if !state.selected.is_empty() {
            promotions.push((func, std::mem::take(&mut state.selected)));
        }
    }

    if promotions.is_empty() {
        return false;
    }

    for (func, to_promote) in promotions {
        module.func_store.modify(func, |function| {
            for promotion in to_promote {
                for (value, mask) in promotion.masks {
                    function.dfg.change_to_alias(value, mask.raw);
                    for dead in [value, mask.shifted] {
                        let inst = function.dfg.value_inst(dead).expect("matched shift");
                        function.layout.remove_inst(inst);
                        function.erase_inst(inst);
                    }
                }
                rewrite_malloc_to_alloca(function, &backend.isa, promotion.inst, promotion.size);
            }
        });
    }
    true
}

struct Promotion {
    inst: InstId,
    size: u32,
    masks: Vec<(ValueId, WordTailMask)>,
}

struct FuncPromotionState {
    selected: Vec<Promotion>,
    dead_insts: FxHashSet<InstId>,
    tier2_candidates: Vec<(BlockId, Promotion)>,
    promoted_bytes: u32,
    max_func_bytes: u32,
    section_callees: Vec<FuncRef>,
    has_live_non_revert_malloc: bool,
    has_live_alloca: bool,
    direct_memory_hazard: bool,
}

struct MallocSite {
    inst: InstId,
    block: BlockId,
    const_size: Option<(u32, ValueId)>,
}

#[allow(clippy::too_many_arguments)]
fn collect_func_promotion_state(
    module: &Module,
    func_set: &FxHashSet<FuncRef>,
    function: &Function,
    module_ctx: &ModuleCtx,
    backend: &EvmBackend,
    ptr_escape: &PtrEscapeSummaries,
    max_bytes: u32,
    preferred_bytes: u32,
    max_func_bytes: u32,
    arg_extent_cache: &mut PrivateArgExtentCache,
) -> FuncPromotionState {
    let isa = &backend.isa;
    let mut section_callees = Vec::new();
    let mut calls_outside_section = false;
    let mut has_alloca = false;
    let mut all_mallocs: Vec<MallocSite> = Vec::new();

    for block in function.layout.iter_block() {
        for inst in function.layout.iter_inst(block) {
            match isa.inst_set().resolve_inst(function.dfg.inst(inst)) {
                EvmInstKind::EvmMalloc(malloc) => {
                    let const_size = function
                        .dfg
                        .value_imm(*malloc.size())
                        .and_then(|imm| u32::try_from(imm.as_i256().to_u256()).ok())
                        .filter(|&size| size != 0)
                        .map(|size| (size, *malloc.size()));
                    all_mallocs.push(MallocSite {
                        inst,
                        block,
                        const_size,
                    });
                }
                EvmInstKind::Alloca(_) => has_alloca = true,
                EvmInstKind::Call(call) => {
                    let callee = *call.callee();
                    if func_set.contains(&callee) {
                        section_callees.push(callee);
                    } else {
                        calls_outside_section = true;
                    }
                }
                _ => {}
            }
        }
    }

    let candidates: Vec<(InstId, BlockId, u32, ValueId)> = all_mallocs
        .iter()
        .filter_map(|site| {
            let (size, size_value) = site.const_size?;
            (size <= max_bytes).then_some((site.inst, site.block, size, size_value))
        })
        .collect();

    let mut selected = Vec::new();
    let mut selected_insts: FxHashSet<InstId> = FxHashSet::default();
    let mut dead_insts: FxHashSet<InstId> = FxHashSet::default();
    let mut tier2_candidates = Vec::new();
    let mut promoted_bytes = 0u32;

    if !candidates.is_empty() {
        let mut cfg = ControlFlowGraph::new();
        cfg.compute(function);
        let mut sccs = CfgSccAnalysis::new();
        sccs.compute(&cfg);
        let prov = compute_provenance(function, module_ctx, isa, ptr_escape);
        let escape_kinds =
            compute_malloc_escape_kinds_for_function(function, module_ctx, isa, ptr_escape, &prov);

        let mut plan = |inst: InstId, block: BlockId, size: u32, size_value: ValueId| {
            if sccs
                .scc_of(block)
                .is_some_and(|scc| sccs.scc_data(scc).is_cycle)
                || escape_kinds.get(&inst).is_some_and(|kinds| kinds.escapes())
            {
                return None;
            }
            let uses = PrivateMallocUseAnalysis::new(function, module_ctx, isa, inst);
            // Rewrite in first-store order when several masks share a raw word.
            let mut mask_candidates = IndexMap::<_, _, FxBuildHasher>::default();
            for user in function.layout.iter_all_insts() {
                if !uses.inst_uses_derived_value(user) {
                    continue;
                }
                match isa.inst_set().resolve_inst(function.dfg.inst(user)) {
                    EvmInstKind::EvmReturn(_) | EvmInstKind::EvmRevert(_) => return None,
                    EvmInstKind::Mstore(store)
                        if backend.late_cleanup_profile != LateCleanupProfile::Off
                            && *store.ty() == Type::I256
                            && let Some(mask) = word_tail_mask(function, *store.value()) =>
                    {
                        mask_candidates.insert(*store.value(), mask);
                    }
                    _ => {}
                }
            }
            let read_end = uses.analyze_bounded_private_address_uses_interprocedural(
                module,
                func_set,
                size_value,
                arg_extent_cache,
            )?;
            let masks = mask_candidates
                .into_iter()
                .filter(|(value, mask)| {
                    can_remove_mask(function, isa, &uses, read_end, *value, mask)
                })
                .collect();
            Some(Promotion { inst, size, masks })
        };

        // Erase dead mallocs first so selection order never depends on block layout.
        for &(inst, block, size, size_value) in &candidates {
            let result = function
                .dfg
                .inst_result(inst)
                .expect("evm_malloc has a result");
            if function.dfg.users(result).next().is_none()
                && let Some(promotion) = plan(inst, block, size, size_value)
            {
                dead_insts.insert(inst);
                selected_insts.insert(inst);
                selected.push(promotion);
            }
        }

        // Select Tier-1 (`<= preferred_bytes`) live candidates first in layout order.
        for &(inst, block, size, size_value) in &candidates {
            if selected_insts.contains(&inst) || size > preferred_bytes {
                continue;
            }
            let Some(next_total) = promoted_bytes.checked_add(size) else {
                continue;
            };
            if next_total > max_func_bytes {
                continue;
            }
            let Some(promotion) = plan(inst, block, size, size_value) else {
                continue;
            };
            promoted_bytes = next_total;
            selected_insts.insert(inst);
            selected.push(promotion);
        }

        // Collect eligible Tier-2 (`preferred_bytes < size <= max_bytes`) live candidates.
        for &(inst, block, size, size_value) in &candidates {
            if selected_insts.contains(&inst) || size <= preferred_bytes {
                continue;
            }
            let Some(promotion) = plan(inst, block, size, size_value) else {
                continue;
            };
            tier2_candidates.push((block, promotion));
        }
    }

    let has_live_non_revert_malloc = all_mallocs.iter().any(|site| {
        if selected_insts.contains(&site.inst) {
            return false;
        }
        let result = function
            .dfg
            .inst_result(site.inst)
            .expect("evm_malloc has a result");
        if function.dfg.users(result).next().is_none() {
            return false;
        }
        !malloc_only_feeds_revert(function, module_ctx, isa, site.inst)
    });
    let has_live_promoted = selected.iter().any(|p| !dead_insts.contains(&p.inst));
    let has_live_alloca = has_alloca || has_live_promoted;
    let direct_memory_hazard =
        has_live_non_revert_malloc || has_live_alloca || calls_outside_section;

    FuncPromotionState {
        selected,
        dead_insts,
        tier2_candidates,
        promoted_bytes,
        max_func_bytes,
        section_callees,
        has_live_non_revert_malloc,
        has_live_alloca,
        direct_memory_hazard,
    }
}

/// Branches can share a mask. Remove both shifts only if every use stores
/// the word into the same private allocation with the changed suffix unread.
/// The promotion proof already bounds the entire store, even for callees.
fn can_remove_mask(
    function: &Function,
    isa: &Evm,
    uses: &PrivateMallocUseAnalysis<'_>,
    read_end: u32,
    value: ValueId,
    mask: &WordTailMask,
) -> bool {
    function.dfg.users_num(mask.shifted) == 1
        && function.dfg.users(value).all(|&user| {
            let EvmInstKind::Mstore(store) = isa.inst_set().resolve_inst(function.dfg.inst(user))
            else {
                return false;
            };
            // A range's maximum offset proves the store fits, but cannot prove
            // that every execution leaves the readable prefix unchanged.
            function.layout.is_inst_inserted(user)
                && *store.ty() == Type::I256
                && *store.value() == value
                && *store.addr() != value
                && uses
                    .derived_const_offset(*store.addr())
                    .is_some_and(|offset| {
                        offset + i64::from(32 - mask.tail_bytes) >= i64::from(read_end)
                    })
        })
}

fn malloc_only_feeds_revert(
    function: &Function,
    module_ctx: &ModuleCtx,
    isa: &Evm,
    inst: InstId,
) -> bool {
    let uses = PrivateMallocUseAnalysis::new(function, module_ctx, isa, inst);
    let mut saw_revert = false;
    for user in function.layout.iter_all_insts() {
        if !uses.inst_uses_derived_value(user) {
            continue;
        }
        match isa.inst_set().resolve_inst(function.dfg.inst(user)) {
            EvmInstKind::EvmRevert(_) => saw_revert = true,
            EvmInstKind::EvmReturn(_) | EvmInstKind::Call(_) | EvmInstKind::EvmKeccak256(_) => {
                return false;
            }
            _ => {}
        }
    }
    saw_revert
}

/// Computes blocks that lie on at least one path from function entry to a
/// non-reverting exit (`return`, `evm_return`, `evm_stop`, `evm_self_destruct`)
/// without passing through `alloc_block`.
fn compute_non_reverting_bypass_blocks(
    function: &Function,
    cfg: &ControlFlowGraph,
    isa: &Evm,
    alloc_block: BlockId,
) -> FxHashSet<BlockId> {
    let Some(entry) = function.layout.entry_block() else {
        return FxHashSet::default();
    };
    if entry == alloc_block {
        return FxHashSet::default();
    }

    let mut fwd = FxHashSet::default();
    let mut worklist = vec![entry];
    fwd.insert(entry);
    while let Some(block) = worklist.pop() {
        for &succ in cfg.succs_of(block) {
            if succ != alloc_block && fwd.insert(succ) {
                worklist.push(succ);
            }
        }
    }

    let mut bwd = FxHashSet::default();
    for &block in &fwd {
        let Some(term) = function.layout.last_inst_of(block) else {
            continue;
        };
        let is_non_reverting_exit = matches!(
            isa.inst_set().resolve_inst(function.dfg.inst(term)),
            EvmInstKind::Return(_)
                | EvmInstKind::EvmReturn(_)
                | EvmInstKind::EvmStop(_)
                | EvmInstKind::EvmSelfDestruct(_)
        );
        if is_non_reverting_exit && bwd.insert(block) {
            worklist.push(block);
        }
    }
    while let Some(block) = worklist.pop() {
        for &pred in cfg.preds_of(block) {
            if pred != alloc_block && fwd.contains(&pred) && bwd.insert(pred) {
                worklist.push(pred);
            }
        }
    }
    bwd
}

/// Returns whether any block on a non-reverting bypass path of an oversized
/// allocation contains a live allocation or memory-touching call that could
/// pay extra EVM memory expansion if the oversized buffer moved into the
/// static arena.
fn bypass_blocks_have_memory_hazard(
    function: &Function,
    isa: &Evm,
    bypass_blocks: &FxHashSet<BlockId>,
    dead_insts: &FxHashSet<InstId>,
    func_has_memory_hazard: &FxHashMap<FuncRef, bool>,
) -> bool {
    for &block in bypass_blocks {
        for inst in function.layout.iter_inst(block) {
            match isa.inst_set().resolve_inst(function.dfg.inst(inst)) {
                EvmInstKind::EvmMalloc(_) if !dead_insts.contains(&inst) => return true,
                EvmInstKind::Alloca(_) => return true,
                EvmInstKind::Call(call)
                    if func_has_memory_hazard
                        .get(call.callee())
                        .copied()
                        .unwrap_or(true) =>
                {
                    return true;
                }
                _ => {}
            }
        }
    }
    false
}

fn rewrite_malloc_to_alloca(function: &mut Function, isa: &Evm, inst: InstId, size: u32) {
    let result = function
        .dfg
        .inst_result(inst)
        .expect("evm_malloc has a result");
    if function.dfg.users(result).next().is_none() {
        function.layout.remove_inst(inst);
        function.erase_inst(inst);
        return;
    }
    let ptr_ty = function.dfg.value_ty(result);
    let words_ty = function
        .ctx()
        .with_ty_store_mut(|s| s.make_array(Type::I256, size.div_ceil(32) as usize));
    let slot_ty = words_ty.to_ptr(function.ctx());
    let slot = insert_before(
        function,
        inst,
        Alloca::new(isa.inst_set(), words_ty),
        slot_ty,
    );
    let ptr = insert_before(
        function,
        inst,
        Bitcast::new(isa.inst_set(), slot, ptr_ty),
        ptr_ty,
    );
    function.dfg.change_to_alias(result, ptr);
    function.layout.remove_inst(inst);
    function.erase_inst(inst);
}

fn insert_before<I: sonatina_ir::Inst>(
    function: &mut Function,
    before: InstId,
    data: I,
    ty: Type,
) -> ValueId {
    let inst = function.dfg.make_inst(data);
    function.propagate_inst_attribution(inst, before);
    function.layout.insert_inst_before(inst, before);
    let value = function.dfg.make_value(Value::Inst {
        inst,
        result_idx: 0,
        ty,
    });
    function.dfg.append_result(inst, value);
    value
}

#[cfg(test)]
mod tests {
    use sonatina_ir::types::CompoundType;
    use sonatina_parser::parse_module;
    use sonatina_verifier::{VerificationLevel, VerifierConfig, verify_module_or_panic};

    use super::{super::test_util::osaka_backend, *};
    use crate::isa::evm::compute_ptr_escape_summaries;

    fn with_promotion<T>(
        run: &str,
        others: &str,
        verify: bool,
        backend: &EvmBackend,
        inspect: impl FnOnce(&Function) -> T,
    ) -> T {
        let module = parse_module(&format!(
            r#"
target = "evm-ethereum-osaka"
{others}
func public %run() {{
{run}
}}
"#
        ))
        .expect("module parses")
        .module;
        let verify_cfg = VerifierConfig::for_level(VerificationLevel::Full);
        if verify {
            verify_module_or_panic(&module, &verify_cfg);
        }
        let funcs = module.funcs();
        let summaries = compute_ptr_escape_summaries(&module, &funcs, &backend.isa);
        let run = funcs
            .iter()
            .copied()
            .find(|&func| module.ctx.func_sig(func, |sig| sig.name() == "run"))
            .expect("run exists");
        promote_local_mallocs(&module, &funcs, backend, &summaries);
        if verify {
            verify_module_or_panic(&module, &verify_cfg);
        }
        module.func_store.view(run, inspect)
    }

    fn run_promotion_impl(run: &str, others: &str, verify: bool) -> (Vec<u32>, Vec<usize>) {
        let backend = osaka_backend();
        with_promotion(run, others, verify, &backend, |function| {
            let mut malloc_sizes = Vec::new();
            let mut alloca_words = Vec::new();
            for inst in function.layout.iter_all_insts() {
                match backend.isa.inst_set().resolve_inst(function.dfg.inst(inst)) {
                    EvmInstKind::EvmMalloc(malloc) => {
                        let size = function
                            .dfg
                            .value_imm(*malloc.size())
                            .map(|imm| u32::try_from(imm.as_i256().to_u256()).expect("u32 size"))
                            .unwrap_or(0);
                        malloc_sizes.push(size);
                    }
                    EvmInstKind::Alloca(alloca) => {
                        if let Type::Compound(ty_ref) = *alloca.ty()
                            && let CompoundType::Array {
                                elem: Type::I256,
                                len,
                            } = function
                                .ctx()
                                .with_ty_store(|s| s.resolve_compound(ty_ref).clone())
                        {
                            alloca_words.push(len);
                        }
                    }
                    _ => {}
                }
            }
            (malloc_sizes, alloca_words)
        })
    }

    fn run_promotion(run: &str, others: &str) -> (Vec<u32>, Vec<usize>) {
        run_promotion_impl(run, others, true)
    }

    /// The mallocs left in `%run` after promotion. `%run` writes a 32-byte
    /// buffer and reads it back, so only its control flow and the section's
    /// other functions decide whether the buffer moves into the frame.
    fn mallocs_left_after_promotion(run: &str, others: &str) -> usize {
        run_promotion_impl(run, others, false).0.len()
    }

    // The last word starts at 112. Clearing its low 192 bits affects [120, 144).
    fn masked_word(bits: u32) -> String {
        format!(
            r#"block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.*i8 = evm_malloc 152.i256;
    v2.i256 = ptr_to_int v1 i256;
    v3.i256 = add v2 112.i256;
    v4.i256 = shr {bits}.i256 v0;
    v5.i256 = shl {bits}.i256 v4;"#
        )
    }

    fn check_mask(run: &str, others: &str, profile: LateCleanupProfile, keep: bool) {
        let backend = osaka_backend().with_late_cleanup_profile(profile);
        with_promotion(run, others, true, &backend, |function| {
            let mut shifts = 0;
            let mut promoted = false;
            let mut stores = 0;
            for inst in function.layout.iter_all_insts() {
                match backend.isa.inst_set().resolve_inst(function.dfg.inst(inst)) {
                    EvmInstKind::Alloca(_) => promoted = true,
                    EvmInstKind::Shr(_) | EvmInstKind::Shl(_) => shifts += 1,
                    EvmInstKind::Mstore(store) => {
                        stores += 1;
                        let def = function.dfg.value_inst(*store.value()).unwrap();
                        let op = backend.isa.inst_set().resolve_inst(function.dfg.inst(def));
                        if keep {
                            assert!(matches!(op, EvmInstKind::Shl(_)));
                        } else {
                            assert!(matches!(op, EvmInstKind::EvmCalldataLoad(_)));
                        }
                    }
                    _ => {}
                }
            }
            assert!(promoted && stores != 0);
            assert_eq!(shifts, if keep { 2 } else { 0 });
        });
    }

    #[test]
    fn promoted_word_respects_private_callee_read_end_and_cleanup_profile() {
        use LateCleanupProfile::*;
        let word = masked_word(192);
        let run = format!(
            r#"{word}
    mstore v3 v5 i256;
    v6.i256 = call %hash v3;
    evm_sstore 0.i256 v6;
    return;"#
        );
        for (profile, len, keep) in [
            (Speed, 8, false),
            (Size, 8, false),
            (Off, 8, true),
            (Speed, 9, true),
        ] {
            let hash = format!(
                r#"func private %hash(v0.i256) -> i256 {{
block0:
    v1.i256 = evm_keccak256 v0 {len}.i256;
    return v1;
}}"#
            );
            check_mask(&run, &hash, profile, keep);
        }
    }

    #[test]
    fn shared_mask_requires_every_store_tail_to_be_unread() {
        let prefix = masked_word(192);
        for (other, keep) in [(112, false), (111, true)] {
            let run = format!(
                r#"{prefix}
    v6.i1 = is_zero v0;
    br v6 block1 block2;
block1:
    mstore v3 v5 i256;
    jump block3;
block2:
    v7.i256 = add v2 {other}.i256;
    mstore v7 v5 i256;
    jump block3;
block3:
    v8.i256 = evm_keccak256 v2 120.i256;
    evm_sstore 0.i256 v8;
    return;"#
            );
            check_mask(&run, "", LateCleanupProfile::Speed, keep);
        }
    }

    #[test]
    fn promoted_mask_keeps_observed_bits_and_shared_shifts() {
        for (bits, extra, keep) in [
            (191, "", false),
            (193, "", true),
            (192, "evm_sstore 1.i256 v4;", true),
            (192, "evm_sstore 1.i256 v5;", true),
        ] {
            let word = masked_word(bits);
            let run = format!(
                r#"{word}
    mstore v3 v5 i256;
    {extra}
    v6.i256 = evm_keccak256 v2 120.i256;
    evm_sstore 0.i256 v6;
    return;"#
            );
            check_mask(&run, "", LateCleanupProfile::Speed, keep);
        }
    }

    #[test]
    fn maximum_store_offset_does_not_prove_an_unread_tail() {
        let word = masked_word(192);
        let run = format!(
            r#"{word}
    v6.i256 = and v0 7.i256;
    v7.i256 = add v6 108.i256;
    v9.i256 = add v2 v7;
    mstore v9 v5 i256;
    v8.i256 = evm_keccak256 v2 120.i256;
    evm_sstore 0.i256 v8;
    return;"#
        );
        check_mask(&run, "", LateCleanupProfile::Speed, true);
    }

    #[test]
    fn mask_shared_with_another_allocation_is_kept() {
        let word = masked_word(192);
        let run = format!(
            r#"{word}
    mstore v3 v5 i256;
    v6.*i8 = evm_malloc 2048.i256;
    v7.i256 = ptr_to_int v6 i256;
    mstore v7 v5 i256;
    v8.i256 = evm_keccak256 v7 8.i256;
    evm_sstore 0.i256 v8;
    return;"#
        );
        // The 152-byte buffer leaves too little budget to promote the second.
        check_mask(&run, "", LateCleanupProfile::Speed, true);
    }

    const BUFFER: &str = "v1.*i8 = evm_malloc 32.i256;
    v2.i256 = ptr_to_int v1 i256;
    mstore v2 7.i256 i256;
    v3.i256 = mload v2 i256;
    evm_sstore 0.i256 v3;";

    #[test]
    fn counted_pointer_uses_the_last_access_including_its_width() {
        let run = r#"block0:
    v0.*i8 = evm_malloc 82.i256;
    v1.i256 = ptr_to_int v0 i256;
    v2.i256 = add v1 10.i256;
    jump block1;
block1:
    v3.i256 = phi (0.i256 block0) (v5 block2);
    v4.i256 = phi (v6 block2) (v2 block0);
    jump block2;
block2:
    mstore v4 7.i256 i256;
    v5.i256 = add v3 1.i256;
    v6.i256 = add v4 20.i256;
    v7.i1 = lt v5 3.i256;
    br v7 block1 block3;
block3:
    evm_stop;"#;
        // A single iteration still writes one full word at offset 10.
        let once = run.replace("lt v5 3.i256", "lt v5 1.i256");
        for (size, remaining) in [(42, 0), (41, 1)] {
            let body = once.replace("82.i256", &format!("{size}.i256"));
            assert_eq!(run_promotion(&body, "").0.len(), remaining);
        }
        let narrow = run
            .replace("v3.i256", "v3.i8")
            .replace("0.i256 block0", "0.i8 block0")
            .replace("v5.i256 = add v3 1.i256", "v5.i8 = add v3 1.i8")
            .replace("lt v5 3.i256", "lt v5 3.i8");
        assert_eq!(run_promotion(&narrow, "").0.len(), 1);

        // The lower bound must survive the counted increment too.
        for (delta, remaining) in [(10, 0), (11, 1)] {
            let body = run.replace(
                "mstore v4",
                &format!("v8.i256 = sub v4 {delta}.i256;\n    mstore v8"),
            );
            assert_eq!(run_promotion(&body, "").0.len(), remaining);
        }

        // Three overlapping word stores at offsets 10, 30 and 50.
        for (from, to) in [
            ("82.i256", "82.i256"),
            ("add v4 20.i256", "add 20.i256 v4"),
            ("add v3 1.i256", "add 1.i256 v3"),
            ("lt v5 3.i256", "lt v5 0.i256"),
        ] {
            assert_eq!(run_promotion(&run.replace(from, to), "").0.len(), 0, "{to}");
        }
        for (from, to) in [
            ("82.i256", "81.i256"),
            ("lt v5 3.i256", "lt v5 4.i256"),
            ("lt v5 3.i256", "lt v3 3.i256"),
            ("lt v5 3.i256", "lt v5 4294967295.i256"),
            ("br v7 block1 block3", "br v7 block3 block1"),
            ("br v7 block1 block3", "br v7 block1 block1"),
            ("add v3 1.i256", "add v3 0.i256"),
            ("(0.i256 block0)", "(-1.i256 block0)"),
            ("(v5 block2)", "(v3 block2)"),
            ("add v4 20.i256", "sub v4 20.i256"),
            ("evm_stop;", "mstore v6 9.i256 i256;\n    evm_stop;"),
        ] {
            assert_eq!(run_promotion(&run.replace(from, to), "").0.len(), 1, "{to}");
        }
    }

    #[test]
    fn header_tested_pointer_includes_the_exit_value() {
        let run = r#"block0:
    v0.*i8 = evm_malloc 102.i256;
    v1.i256 = ptr_to_int v0 i256;
    v2.i256 = add v1 10.i256;
    jump block1;
block1:
    v3.i256 = phi (0.i256 block0) (v5 block4);
    v4.i256 = phi (v6 block4) (v2 block0);
    v7.i1 = lt v3 3.i256;
    br v7 block2 block3;
block2:
    mstore v4 7.i256 i256;
    jump block4;
block4:
    v5.i256 = add v3 1.i256;
    v6.i256 = add v4 20.i256;
    jump block1;
block3:
    mstore v4 9.i256 i256;
    evm_stop;"#;
        // Body offsets 10, 30, 50. The exit writes the word at 70.
        for (from, to) in [
            ("102.i256", "102.i256"),
            ("add v3 1.i256", "add 1.i256 v3"),
            ("add v4 20.i256", "add 20.i256 v4"),
        ] {
            assert_eq!(run_promotion(&run.replace(from, to), "").0.len(), 0, "{to}");
        }
        for (from, to) in [
            ("102.i256", "101.i256"),
            ("lt v3 3.i256", "lt v3 4294967295.i256"),
            ("add v3 1.i256", "add v3 0.i256"),
            ("(0.i256 block0)", "(-1.i256 block0)"),
            ("br v7 block2 block3", "br v7 block3 block2"),
            // The exit path rejoins the latch without the true edge.
            ("evm_stop;", "jump block4;"),
            ("evm_stop;", "jump block2;"),
            ("add v4 20.i256", "sub v4 20.i256"),
        ] {
            assert_eq!(run_promotion(&run.replace(from, to), "").0.len(), 1, "{to}");
        }
        // Entry dominates every reachable latch even though taking the
        // false edge here bypasses the guard on every increment.
        let bypass = run
            .replace("br v7 block2 block3", "br v7 block0 block3")
            .replace("block2:\n    mstore v4 7.i256 i256;\n    jump block4;", "")
            .replace("evm_stop;", "jump block4;");
        assert_eq!(run_promotion(&bypass, "").0.len(), 1);

        let duplicate = run
            .replace("br v7 block2 block3", "br v7 block2 block2")
            .replace("mstore v4 9.i256 i256;", "");
        assert_eq!(run_promotion(&duplicate, "").0.len(), 1);

        let narrow = run
            .replace("v3.i256", "v3.i8")
            .replace("0.i256 block0", "0.i8 block0")
            .replace("v5.i256 = add v3 1.i256", "v5.i8 = add v3 1.i8")
            .replace("lt v3 3.i256", "lt v3 3.i8");
        assert_eq!(run_promotion(&narrow, "").0.len(), 1);

        let zero = run.replace("lt v3 3.i256", "lt v3 0.i256");
        for (size, remaining) in [(42, 0), (41, 1)] {
            let body = zero.replace("102.i256", &format!("{size}.i256"));
            assert_eq!(run_promotion(&body, "").0.len(), remaining);
        }
    }

    #[test]
    fn nested_counted_pointers_compose_only_with_a_bounded_base() {
        // Two rows of three overlapping stores. The last starts at 60 + 40.
        let run = r#"block0:
    v0.*i8 = evm_malloc 132.i256;
    v1.i256 = ptr_to_int v0 i256;
    jump block1;
block1:
    v2.i256 = phi (0.i256 block0) (v9 block3);
    v3.i256 = phi (v1 block0) (v10 block3);
    jump block2;
block2:
    v4.i256 = phi (0.i256 block1) (v6 block2);
    v5.i256 = phi (v3 block1) (v7 block2);
    mstore v5 7.i256 i256;
    v6.i256 = add v4 1.i256;
    v7.i256 = add v5 20.i256;
    v8.i1 = lt v6 3.i256;
    br v8 block2 block3;
block3:
    v9.i256 = add v2 1.i256;
    v10.i256 = add v3 60.i256;
    v11.i1 = lt v9 2.i256;
    br v11 block1 block4;
block4:
    evm_stop;"#;
        assert_eq!(run_promotion(run, "").0.len(), 0);
        for (from, to) in [
            ("132.i256", "131.i256"),
            // A loop-carried inner result makes the base itself cyclic.
            ("(v10 block3)", "(v7 block3)"),
        ] {
            assert_eq!(run_promotion(&run.replace(from, to), "").0.len(), 1);
        }
    }

    #[test]
    fn promotes_a_buffer_that_runs_once() {
        let run = format!("block0:\n    {BUFFER}\n    evm_stop;");
        assert_eq!(mallocs_left_after_promotion(&run, ""), 0);
    }

    #[test]
    fn promotes_a_buffer_live_across_an_allocating_call() {
        let run = "block0:\n    v1.*i8 = evm_malloc 32.i256;\n    v2.i256 = ptr_to_int v1 i256;\n    mstore v2 7.i256 i256;\n    v3.i256 = call %allocate;\n    v4.i256 = mload v2 i256;\n    evm_sstore 0.i256 v4;\n    evm_sstore 1.i256 v3;\n    evm_stop;";
        let allocate = "func private %allocate() -> i256 {\nblock0:\n    v0.*i8 = evm_malloc 32.i256;\n    v1.i256 = ptr_to_int v0 i256;\n    return v1;\n}";
        assert_eq!(mallocs_left_after_promotion(run, allocate), 0);
    }

    #[test]
    fn only_escaping_unknown_local_pointers_keep_buffers() {
        let allocate = "func private %allocate() -> i256 {\nblock0:\n    v0.*i8 = evm_malloc 32.i256;\n    v1.i256 = ptr_to_int v0 i256;\n    return v1;\n}";
        // A callee's heap object is not the buffer, so storing its address
        // anywhere leaves the buffer private. An address made from an integer
        // could name the buffer.
        for (escaping, left) in [
            ("v5.i256 = call %allocate;", 0),
            (
                "v4.i256 = evm_calldata_load 0.i256;\n    v6.*i8 = int_to_ptr v4 *i8;\n    v5.i256 = ptr_to_int v6 i256;",
                1,
            ),
        ] {
            let run = format!(
                "block0:\n    {BUFFER}\n    {escaping}\n    mstore 512.i256 v5 i256;\n    evm_stop;"
            );
            assert_eq!(
                mallocs_left_after_promotion(&run, allocate),
                left,
                "{escaping}"
            );
        }
    }

    #[test]
    fn keeps_buffers_in_cycles() {
        let natural = format!(
            "block0:\n    jump block1;\nblock1:\n    {BUFFER}\n    v4.i256 = evm_sload 1.i256;\n    v5.i1 = ne v4 0.i256;\n    br v5 block1 block2;\nblock2:\n    evm_stop;"
        );
        // Both blocks of the cycle are entered from `block0`, so no block
        // dominates the other and the cycle is not a natural loop.
        let irreducible = format!(
            "block0:\n    v0.i256 = evm_calldata_load 0.i256;\n    v6.i1 = ne v0 0.i256;\n    br v6 block1 block2;\nblock1:\n    {BUFFER}\n    v4.i256 = evm_sload 1.i256;\n    v5.i1 = ne v4 0.i256;\n    br v5 block2 block3;\nblock2:\n    v7.i256 = evm_sload 2.i256;\n    v8.i1 = ne v7 0.i256;\n    br v8 block1 block3;\nblock3:\n    evm_stop;"
        );
        assert_eq!(mallocs_left_after_promotion(&natural, ""), 1);
        assert_eq!(mallocs_left_after_promotion(&irreducible, ""), 1);
    }

    #[test]
    fn keeps_buffers_when_the_section_accesses_the_free_pointer() {
        let run = format!("block0:\n    {BUFFER}\n    evm_stop;");
        for others in [
            "func private %peek() -> i256 {\nblock0:\n    v0.i256 = mload 64.i256 i256;\n    return v0;\n}",
            "func private %size() -> i256 {\nblock0:\n    v0.i256 = evm_msize;\n    return v0;\n}",
        ] {
            assert_eq!(mallocs_left_after_promotion(&run, others), 1, "{others}");
        }
    }

    #[test]
    fn promotes_bounded_buffer_passed_to_private_callee() {
        let run = "block0:\n    v1.*i8 = evm_malloc 64.i256;\n    v2.i256 = ptr_to_int v1 i256;\n    v3.i256 = add v2 32.i256;\n    call %write_word v3;\n    v4.i256 = evm_keccak256 v2 64.i256;\n    evm_sstore 0.i256 v4;\n    evm_stop;";
        let helper = "func private %write_word(v0.i256) {\nblock0:\n    mstore v0 7.i256 i256;\n    return;\n}";
        assert_eq!(mallocs_left_after_promotion(run, helper), 0);

        // Out-of-bounds write inside callee (32 + 32 + 1 > 64) must keep buffer on heap.
        let oob_helper = "func private %write_word(v0.i256) {\nblock0:\n    v1.i256 = add v0 1.i256;\n    mstore v1 7.i256 i256;\n    return;\n}";
        assert_eq!(mallocs_left_after_promotion(run, oob_helper), 1);

        // Callee observing pointer bits must keep buffer on heap.
        let obs_helper = "func private %write_word(v0.i256) {\nblock0:\n    evm_sstore 1.i256 v0;\n    return;\n}";
        assert_eq!(mallocs_left_after_promotion(run, obs_helper), 1);
    }

    #[test]
    fn promotes_large_static_buffer_but_keeps_large_recursive_buffer() {
        let large_non_rec = "block0:\n    v1.*i8 = evm_malloc 720.i256;\n    v2.i256 = ptr_to_int v1 i256;\n    mstore v2 7.i256 i256;\n    v3.i256 = evm_keccak256 v2 688.i256;\n    evm_sstore 0.i256 v3;\n    evm_stop;";
        assert_eq!(mallocs_left_after_promotion(large_non_rec, ""), 0);

        let large_rec = "block0:\n    v1.*i8 = evm_malloc 720.i256;\n    v2.i256 = ptr_to_int v1 i256;\n    mstore v2 7.i256 i256;\n    v3.i256 = evm_sload 0.i256;\n    v4.i1 = is_zero v3;\n    br v4 block1 block2;\nblock1:\n    call %run;\n    evm_stop;\nblock2:\n    evm_stop;";
        assert_eq!(mallocs_left_after_promotion(large_rec, ""), 1);
    }

    #[test]
    fn erases_dead_local_malloc_without_emitting_alloca() {
        let module = parse_module(
            r#"
target = "evm-ethereum-osaka"
func public %run() {
block0:
    v1.*i8 = evm_malloc 32.i256;
    evm_stop;
}
"#,
        )
        .expect("module parses")
        .module;
        let backend = osaka_backend();
        let funcs = module.funcs();
        let summaries = compute_ptr_escape_summaries(&module, &funcs, &backend.isa);
        assert!(promote_local_mallocs(&module, &funcs, &backend, &summaries));
        module.func_store.view(funcs[0], |function| {
            assert!(function.layout.iter_all_insts().all(|inst| {
                !matches!(
                    backend.isa.inst_set().resolve_inst(function.dfg.inst(inst)),
                    EvmInstKind::EvmMalloc(_) | EvmInstKind::Alloca(_)
                )
            }));
        });
    }

    #[test]
    fn promotes_static_sizes_up_to_func_budget_and_rejects_above() {
        for (size, expected_words) in [
            (1024u32, Some(32usize)),
            (1025, Some(33)),
            (1368, Some(43)),
            (2048, Some(64)),
            (2049, None),
        ] {
            let tail = size - 32;
            let run = format!(
                "block0:\n\
                 v1.*i8 = evm_malloc {size}.i256;\n\
                 v2.i256 = ptr_to_int v1 i256;\n\
                 mstore v2 7.i256 i256;\n\
                 v3.i256 = add v2 {tail}.i256;\n\
                 mstore v3 9.i256 i256;\n\
                 v4.i256 = evm_keccak256 v2 {size}.i256;\n\
                 evm_sstore 0.i256 v4;\n\
                 evm_stop;"
            );
            let (remaining, allocas) = run_promotion(&run, "");
            match expected_words {
                Some(words) => {
                    assert!(remaining.is_empty(), "size {size} should promote");
                    assert_eq!(allocas, vec![words], "size {size} word count");
                }
                None => {
                    assert_eq!(remaining, vec![size], "size {size} should stay on heap");
                    assert!(allocas.is_empty(), "size {size} should emit no alloca");
                }
            }
        }
    }

    #[test]
    fn two_tier_selection_prioritizes_small_candidates_over_earlier_oversized() {
        let mk_buf = |idx: usize, size: u32| {
            let base = idx * 4;
            format!(
                "    v{p}.*i8 = evm_malloc {size}.i256;\n\
                     v{a}.i256 = ptr_to_int v{p} i256;\n\
                     mstore v{a} {idx}.i256 i256;\n\
                     v{h}.i256 = evm_keccak256 v{a} {size}.i256;\n\
                     evm_sstore {idx}.i256 v{h};\n",
                p = base + 1,
                a = base + 2,
                h = base + 3,
            )
        };

        // Earlier 1500 must not crowd out two later 800-byte buffers (1600 <= 2048).
        let run = format!(
            "block0:\n{}{}{}    evm_stop;",
            mk_buf(0, 1500),
            mk_buf(1, 800),
            mk_buf(2, 800),
        );
        let (remaining, allocas) = run_promotion(&run, "");
        assert_eq!(remaining, vec![1500]);
        assert_eq!(allocas, vec![25, 25]);

        // Earlier 1368 fits alongside later 154 (1522 <= 2048); both promote in layout order.
        let run = format!(
            "block0:\n{}{}    evm_stop;",
            mk_buf(0, 1368),
            mk_buf(1, 154)
        );
        let (remaining, allocas) = run_promotion(&run, "");
        assert!(remaining.is_empty());
        assert_eq!(allocas, vec![43, 5]);

        // Exact budget boundary: 1025 + 1023 == 2048 -> both promote.
        let run = format!(
            "block0:\n{}{}    evm_stop;",
            mk_buf(0, 1025),
            mk_buf(1, 1023),
        );
        let (remaining, allocas) = run_promotion(&run, "");
        assert!(remaining.is_empty());
        assert_eq!(allocas, vec![33, 32]);

        // 1 byte over budget: 1025 + 1024 == 2049 -> smaller (<=1024) wins, 1025 stays heap.
        let run = format!(
            "block0:\n{}{}    evm_stop;",
            mk_buf(0, 1025),
            mk_buf(1, 1024),
        );
        let (remaining, allocas) = run_promotion(&run, "");
        assert_eq!(remaining, vec![1025]);
        assert_eq!(allocas, vec![32]);

        // Residual budget selects a later fitting oversized buffer after skipping one too large.
        let run = format!(
            "block0:\n{}{}{}    evm_stop;",
            mk_buf(0, 1500),
            mk_buf(1, 1025),
            mk_buf(2, 1000),
        );
        let (remaining, allocas) = run_promotion(&run, "");
        assert_eq!(remaining, vec![1500]);
        assert_eq!(allocas, vec![33, 32]);

        // Dead oversized malloc is erased without consuming the 2048-byte function budget.
        let run = format!(
            "block0:\n    v90.*i8 = evm_malloc 1500.i256;\n{}{}    evm_stop;",
            mk_buf(0, 1024),
            mk_buf(1, 1024),
        );
        let (remaining, allocas) = run_promotion(&run, "");
        assert!(remaining.is_empty());
        assert_eq!(allocas, vec![32, 32]);
    }

    #[test]
    fn keeps_oversized_recursive_buffers_and_direct_terminal_payloads() {
        // Recursive ceiling remains 256 bytes.
        for (size, expected_left) in [(256u32, 0usize), (257, 1), (1025, 1), (1368, 1)] {
            let run = format!(
                "block0:\n\
                 v1.*i8 = evm_malloc {size}.i256;\n\
                 v2.i256 = ptr_to_int v1 i256;\n\
                 mstore v2 7.i256 i256;\n\
                 v3.i256 = evm_sload 0.i256;\n\
                 v4.i1 = is_zero v3;\n\
                 br v4 block1 block2;\n\
                 block1:\n\
                 call %run;\n\
                 evm_stop;\n\
                 block2:\n\
                 evm_stop;"
            );
            assert_eq!(
                mallocs_left_after_promotion(&run, ""),
                expected_left,
                "recursive size {size}"
            );
        }

        // Direct return and revert payloads stay on the terminal payload path.
        for term in ["evm_return v2 1368.i256;", "evm_revert v2 1368.i256;"] {
            let run = format!(
                "block0:\n\
                 v1.*i8 = evm_malloc 1368.i256;\n\
                 v2.i256 = ptr_to_int v1 i256;\n\
                 mstore v2 7.i256 i256;\n\
                 {term}"
            );
            assert_eq!(mallocs_left_after_promotion(&run, ""), 1, "{term}");
        }
    }

    #[test]
    fn keeps_oversized_buffer_on_callee_oob_mixed_args_and_shared_free_ptr() {
        let run_callee = "block0:\n\
            v1.*i8 = evm_malloc 1368.i256;\n\
            v2.i256 = ptr_to_int v1 i256;\n\
            call %fill v2;\n\
            v3.i256 = evm_keccak256 v2 1368.i256;\n\
            evm_sstore 0.i256 v3;\n\
            evm_stop;";

        // Exact last 32-byte word (1336 + 32 == 1368) promotes.
        let in_bounds = "func private %fill(v0.i256) {\n\
            block0:\n\
            mstore v0 1.i256 i256;\n\
            v1.i256 = add v0 1336.i256;\n\
            mstore v1 2.i256 i256;\n\
            return;\n\
        }";
        assert_eq!(mallocs_left_after_promotion(run_callee, in_bounds), 0);

        // One out-of-bounds access (1337 + 32 == 1369 > 1368) keeps buffer on heap.
        let one_oob = "func private %fill(v0.i256) {\n\
            block0:\n\
            mstore v0 1.i256 i256;\n\
            v1.i256 = add v0 1337.i256;\n\
            mstore v1 2.i256 i256;\n\
            return;\n\
        }";
        assert_eq!(mallocs_left_after_promotion(run_callee, one_oob), 1);

        // Mixed-origin phi inside private callee keeps buffer on heap.
        let run_mixed = "block0:\n\
            v0.i256 = evm_calldata_load 0.i256;\n\
            v1.i1 = is_zero v0;\n\
            v2.*i8 = evm_malloc 1368.i256;\n\
            v3.i256 = ptr_to_int v2 i256;\n\
            call %mixed v3 v0 v1;\n\
            v4.i256 = evm_keccak256 v3 1368.i256;\n\
            evm_sstore 0.i256 v4;\n\
            evm_stop;";
        let mixed_callee = "func private %mixed(v0.i256, v1.i256, v2.i1) {\n\
            block0:\n\
            br v2 block1 block2;\n\
            block1:\n\
            jump block3;\n\
            block2:\n\
            jump block3;\n\
            block3:\n\
            v3.i256 = phi (v0 block1) (v1 block2);\n\
            mstore v3 7.i256 i256;\n\
            return;\n\
        }";
        assert_eq!(mallocs_left_after_promotion(run_mixed, mixed_callee), 1);

        // Shared free pointer (mload 0x40 or evm_msize) keeps oversized buffer on heap.
        for touch in [
            "func private %peek() -> i256 {\nblock0:\n    v0.i256 = mload 64.i256 i256;\n    return v0;\n}",
            "func private %size() -> i256 {\nblock0:\n    v0.i256 = evm_msize;\n    return v0;\n}",
        ] {
            let others = format!("{in_bounds}\n{touch}");
            assert_eq!(
                mallocs_left_after_promotion(run_callee, &others),
                1,
                "{touch}"
            );
        }
    }

    #[test]
    fn keeps_cold_oversized_buffer_when_bypass_path_allocates_dynamically() {
        for size in [1025u32, 1368, 2048] {
            let run = format!(
                "block0:\n\
                    v0.i256 = evm_calldata_load 0.i256;\n\
                    v1.i1 = is_zero v0;\n\
                    br v1 block1 block2;\n\
                 block1:\n\
                    v2.i256 = evm_calldata_load 32.i256;\n\
                    v3.i256 = and v2 255.i256;\n\
                    v4.i256 = add v3 32.i256;\n\
                    v5.*i8 = evm_malloc v4;\n\
                    v6.i256 = ptr_to_int v5 i256;\n\
                    evm_calldata_copy v6 0.i256 v4;\n\
                    evm_return v6 v4;\n\
                 block2:\n\
                    v7.*i8 = evm_malloc {size}.i256;\n\
                    v8.i256 = ptr_to_int v7 i256;\n\
                    evm_calldata_copy v8 0.i256 {size}.i256;\n\
                    v9.i256 = evm_keccak256 v8 {size}.i256;\n\
                    evm_sstore 0.i256 v9;\n\
                    evm_stop;"
            );
            // Both the dynamic malloc on block1 (0) and the cold oversized malloc on block2 stay on heap.
            let (remaining, allocas) = run_promotion(&run, "");
            assert_eq!(
                remaining,
                vec![0, size],
                "cold {size}-byte buffer must not promote when hot bypass path allocates dynamically"
            );
            assert!(allocas.is_empty());
        }

        // Separate cold callee function must also stay on heap when caller's
        // hot arm dynamically allocates.
        let run_with_callee = "block0:\n\
            v0.i256 = evm_calldata_load 0.i256;\n\
            v1.i1 = is_zero v0;\n\
            br v1 block1 block2;\n\
         block1:\n\
            v2.i256 = evm_calldata_load 32.i256;\n\
            v3.i256 = and v2 255.i256;\n\
            v4.i256 = add v3 32.i256;\n\
            v5.*i8 = evm_malloc v4;\n\
            v6.i256 = ptr_to_int v5 i256;\n\
            evm_calldata_copy v6 0.i256 v4;\n\
            evm_return v6 v4;\n\
         block2:\n\
            v7.i256 = call %cold_helper;\n\
            evm_sstore 0.i256 v7;\n\
            evm_stop;";
        let cold_callee = "func private %cold_helper() -> i256 {\n\
         block0:\n\
            v0.*i8 = evm_malloc 2048.i256;\n\
            v1.i256 = ptr_to_int v0 i256;\n\
            evm_calldata_copy v1 0.i256 2048.i256;\n\
            v2.i256 = evm_keccak256 v1 2048.i256;\n\
            return v2;\n\
        }";
        let module = parse_module(&format!(
            "target = \"evm-ethereum-osaka\"\n{cold_callee}\nfunc public %run() {{\n{run_with_callee}\n}}\n"
        ))
        .expect("parse")
        .module;
        let backend = osaka_backend();
        let funcs = module.funcs();
        let summaries = compute_ptr_escape_summaries(&module, &funcs, &backend.isa);
        promote_local_mallocs(&module, &funcs, &backend, &summaries);
        let helper = funcs
            .iter()
            .copied()
            .find(|&f| module.ctx.func_sig(f, |s| s.name() == "cold_helper"))
            .expect("helper");
        let helper_mallocs = module.func_store.view(helper, |f| {
            f.layout
                .iter_all_insts()
                .filter(|&i| {
                    matches!(
                        backend.isa.inst_set().resolve_inst(f.dfg.inst(i)),
                        EvmInstKind::EvmMalloc(_)
                    )
                })
                .count()
        });
        assert_eq!(
            helper_mallocs, 1,
            "cold callee 2048-byte buffer must not promote when caller dynamically allocates"
        );

        // Prefix require-style revert (even with a revert payload) and pure
        // non-memory prefix call do NOT form a non-reverting bypass path, so
        // the oversized buffer promotes cleanly.
        let run_with_prefix_revert = "block0:\n\
            v0.i256 = evm_calldata_load 0.i256;\n\
            v1.i256 = call %pure_check v0;\n\
            v2.i1 = is_zero v1;\n\
            br v2 block1 block2;\n\
         block1:\n\
            v3.*i8 = evm_malloc 36.i256;\n\
            v4.i256 = ptr_to_int v3 i256;\n\
            mstore v4 1.i256 i256;\n\
            evm_revert v4 36.i256;\n\
         block2:\n\
            v5.*i8 = evm_malloc 1368.i256;\n\
            v6.i256 = ptr_to_int v5 i256;\n\
            evm_calldata_copy v6 0.i256 1368.i256;\n\
            v7.i256 = evm_keccak256 v6 1368.i256;\n\
            evm_sstore 0.i256 v7;\n\
            evm_stop;";
        let pure_check = "func private %pure_check(v0.i256) -> i256 {\n\
         block0:\n\
            v1.i256 = and v0 1.i256;\n\
            return v1;\n\
        }";
        let (rem_prefix, allocas_prefix) = run_promotion(run_with_prefix_revert, pure_check);
        assert_eq!(
            rem_prefix,
            vec![36],
            "revert payload stays terminal, 1368 promotes"
        );
        assert_eq!(allocas_prefix, vec![1368u32.div_ceil(32) as usize]);
    }
}
