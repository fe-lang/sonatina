use rustc_hash::FxHashSet;
use sonatina_ir::{
    BlockId, Function, InstId, InstSetExt, Module, Type, Value, ValueId,
    cfg::ControlFlowGraph,
    inst::{cast::Bitcast, data::Alloca, evm::inst_set::EvmInstKind},
    isa::{Isa, evm::Evm},
    module::{FuncRef, ModuleCtx},
};

use crate::{cfg_scc::CfgSccAnalysis, module_analysis::CallGraphSchedule};

use super::{
    EvmBackend,
    malloc_plan::compute_malloc_escape_kinds_for_function,
    prepare::function_free_ptr_slot_facts,
    private_malloc::{PrivateArgExtentCache, PrivateMallocUseAnalysis},
    ptr_escape::PtrEscapeSummaries,
    ptr_provenance::compute_provenance,
};

/// The largest malloc moved into a dynamic (recursive) frame, so recursive
/// stack frames stay small.
const MAX_RECURSIVE_LOCAL_MALLOC_BYTES: u32 = 256;
/// The largest malloc moved into a non-recursive static arena frame.
const MAX_STATIC_LOCAL_MALLOC_BYTES: u32 = 1024;
/// Total promoted byte budget per non-recursive function so cold-path buffers
/// cannot expand the static arena unboundedly.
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
    let mut promotions: Vec<(FuncRef, Vec<(InstId, u32)>)> = Vec::new();

    for &func in funcs {
        let is_recursive = schedule.is_recursive(func);
        let max_bytes = if is_recursive {
            MAX_RECURSIVE_LOCAL_MALLOC_BYTES
        } else {
            MAX_STATIC_LOCAL_MALLOC_BYTES
        };
        let max_func_bytes = if is_recursive {
            u32::MAX
        } else {
            MAX_STATIC_LOCAL_MALLOC_FUNC_BYTES
        };
        let to_promote = module.func_store.view(func, |function| {
            collect_promotable_mallocs(
                module,
                &func_set,
                function,
                &module.ctx,
                &backend.isa,
                ptr_escape,
                max_bytes,
                max_func_bytes,
                &mut arg_extent_cache,
            )
        });
        if !to_promote.is_empty() {
            promotions.push((func, to_promote));
        }
    }

    if promotions.is_empty() {
        return false;
    }

    for (func, to_promote) in promotions {
        module.func_store.modify(func, |function| {
            for (inst, size) in to_promote {
                rewrite_malloc_to_alloca(function, &backend.isa, inst, size);
            }
        });
    }
    true
}

#[allow(clippy::too_many_arguments)]
fn collect_promotable_mallocs(
    module: &Module,
    func_set: &FxHashSet<FuncRef>,
    function: &Function,
    module_ctx: &ModuleCtx,
    isa: &Evm,
    ptr_escape: &PtrEscapeSummaries,
    max_bytes: u32,
    max_func_bytes: u32,
    arg_extent_cache: &mut PrivateArgExtentCache,
) -> Vec<(InstId, u32)> {
    let candidates: Vec<(InstId, BlockId, u32, ValueId)> = function
        .layout
        .iter_block()
        .flat_map(|block| {
            function
                .layout
                .iter_inst(block)
                .map(move |inst| (block, inst))
        })
        .filter_map(|(block, inst)| {
            let EvmInstKind::EvmMalloc(malloc) =
                isa.inst_set().resolve_inst(function.dfg.inst(inst))
            else {
                return None;
            };
            let size = function.dfg.value_imm(*malloc.size())?.as_i256().to_u256();
            let size = u32::try_from(size).ok()?;
            (size != 0 && size <= max_bytes).then_some((inst, block, size, *malloc.size()))
        })
        .collect();
    if candidates.is_empty() {
        return Vec::new();
    }

    let mut cfg = ControlFlowGraph::new();
    cfg.compute(function);
    let mut sccs = CfgSccAnalysis::new();
    sccs.compute(&cfg);
    let prov = compute_provenance(function, module_ctx, isa, ptr_escape);
    let escape_kinds =
        compute_malloc_escape_kinds_for_function(function, module_ctx, isa, ptr_escape, &prov);

    let mut promoted_bytes = 0u32;
    candidates
        .into_iter()
        .filter_map(|(inst, block, size, size_value)| {
            if sccs
                .scc_of(block)
                .is_some_and(|scc| sccs.scc_data(scc).is_cycle)
                || escape_kinds.get(&inst).is_some_and(|kinds| kinds.escapes())
            {
                return None;
            }
            let uses = PrivateMallocUseAnalysis::new(function, module_ctx, isa, inst);
            // Direct terminal payloads already get fixed buffers from memory planning.
            let feeds_exit = function.layout.iter_all_insts().any(|user| {
                uses.inst_uses_derived_value(user)
                    && matches!(
                        isa.inst_set().resolve_inst(function.dfg.inst(user)),
                        EvmInstKind::EvmReturn(_) | EvmInstKind::EvmRevert(_)
                    )
            });
            if feeds_exit
                || uses
                    .analyze_bounded_private_address_uses_interprocedural(
                        module,
                        func_set,
                        size_value,
                        arg_extent_cache,
                    )
                    .is_none()
            {
                return None;
            }
            let result = function
                .dfg
                .inst_result(inst)
                .expect("evm_malloc has a result");
            let is_dead = function.dfg.users(result).next().is_none();
            if !is_dead {
                let next_total = promoted_bytes.checked_add(size)?;
                if next_total > max_func_bytes {
                    return None;
                }
                promoted_bytes = next_total;
            }
            Some((inst, size))
        })
        .collect()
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
    use sonatina_parser::parse_module;

    use super::{super::test_util::osaka_backend, *};
    use crate::isa::evm::compute_ptr_escape_summaries;

    /// The mallocs left in `%run` after promotion. `%run` writes a 32-byte
    /// buffer and reads it back, so only its control flow and the section's
    /// other functions decide whether the buffer moves into the frame.
    fn mallocs_left_after_promotion(run: &str, others: &str) -> usize {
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
        let backend = osaka_backend();
        let funcs = module.funcs();
        let summaries = compute_ptr_escape_summaries(&module, &funcs, &backend.isa);
        let run = funcs
            .iter()
            .copied()
            .find(|&func| module.ctx.func_sig(func, |sig| sig.name() == "run"))
            .expect("run exists");
        promote_local_mallocs(&module, &funcs, &backend, &summaries);
        module.func_store.view(run, |function| {
            function
                .layout
                .iter_all_insts()
                .filter(|&inst| {
                    matches!(
                        backend.isa.inst_set().resolve_inst(function.dfg.inst(inst)),
                        EvmInstKind::EvmMalloc(_)
                    )
                })
                .count()
        })
    }

    const BUFFER: &str = "v1.*i8 = evm_malloc 32.i256;
    v2.i256 = ptr_to_int v1 i256;
    mstore v2 7.i256 i256;
    v3.i256 = mload v2 i256;
    evm_sstore 0.i256 v3;";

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
}
