use rustc_hash::FxHashMap;
use smallvec::{SmallVec, smallvec};
use sonatina_ir::{
    Function, I256, Immediate, InstId, Module, Type, Value, ValueId,
    inst::{cast, data, evm},
    module::{FuncRef, ModuleCtx},
    types::{CompoundType, CompoundTypeRef},
};

use crate::type_rewrite::{TypeRewrite, rewrite_compound_type_default, rewrite_function_type_uses};

use super::{
    enum_lowering::{
        EnumWordRewrite, LoweredEnums, lower_enum_inst, lower_enum_type, lower_global_tags,
        lower_tag_immediates, tag_int_ty,
    },
    object_locality::{self, LocalObjectArgMap, LocalObjectArgs, SpecialObjectUse},
    private_abi::{self, PrivateAbiPlan},
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Materialization {
    Stack,
    Heap,
}

#[derive(Clone)]
struct FuncPlan {
    new_arg_tys: SmallVec<[Type; 8]>,
    new_ret_tys: SmallVec<[Type; 8]>,
}

impl PrivateAbiPlan for FuncPlan {
    fn new_arg_tys(&self) -> &[Type] {
        &self.new_arg_tys
    }

    fn new_ret_tys(&self) -> &[Type] {
        &self.new_ret_tys
    }
}

/// Lowers objects to memory, and enums to structs of their tag and the
/// payload parts their variants share (see `enum_lowering`).
#[derive(Default)]
pub struct ObjectLowerToMemory;

impl ObjectLowerToMemory {
    pub fn run(&mut self, module: &Module) -> bool {
        let local_object_args = object_locality::collect_local_object_args(module);
        self.run_with_local_object_arg_set(module, &local_object_args)
    }

    pub(super) fn run_with_local_object_args(
        &mut self,
        module: &Module,
        local_object_args: &LocalObjectArgMap,
    ) -> bool {
        let local_object_args =
            object_locality::info_to_local_object_args(module, local_object_args);
        self.run_with_local_object_arg_set(module, &local_object_args)
    }

    fn run_with_local_object_arg_set(
        &mut self,
        module: &Module,
        local_object_args: &LocalObjectArgs,
    ) -> bool {
        let mut type_lowerer = ObjRefTypeLowerer::default();
        let mut plans = self.collect_plans(module, &mut type_lowerer);
        private_abi::retain_higher_order_safe_plans(module, &mut plans);
        let mut changed = type_lowerer.changed || !plans.is_empty();
        let old_sigs = private_abi::rewrite_declared_signatures(module, &plans);
        changed |= lower_global_tags(module, &mut type_lowerer);
        changed |= type_lowerer.changed;

        for func_ref in module.funcs() {
            changed |= module.func_store.modify(func_ref, |function| {
                self.rewrite_function(function, local_object_args, &mut type_lowerer)
            });
            changed |= type_lowerer.changed;
        }

        private_abi::propagate_private_abi_types(module, &old_sigs);
        changed
    }

    fn collect_plans(
        &self,
        module: &Module,
        type_lowerer: &mut ObjRefTypeLowerer,
    ) -> FxHashMap<FuncRef, FuncPlan> {
        let mut plans = FxHashMap::default();

        for func in module.funcs() {
            let Some(sig) = module.ctx.get_sig(func) else {
                continue;
            };

            let new_arg_tys: SmallVec<[Type; 8]> = sig
                .args()
                .iter()
                .copied()
                .map(|ty| type_lowerer.rewrite_type(&module.ctx, ty))
                .collect();
            let new_ret_tys: SmallVec<[Type; 8]> = sig
                .ret_tys()
                .iter()
                .copied()
                .map(|ty| type_lowerer.rewrite_type(&module.ctx, ty))
                .collect();

            if new_arg_tys.as_slice() == sig.args() && new_ret_tys.as_slice() == sig.ret_tys() {
                continue;
            }

            plans.insert(
                func,
                FuncPlan {
                    new_arg_tys,
                    new_ret_tys,
                },
            );
        }

        plans
    }

    fn rewrite_function(
        &mut self,
        func: &mut Function,
        local_object_args: &LocalObjectArgs,
        type_lowerer: &mut ObjRefTypeLowerer,
    ) -> bool {
        let mut changed = lower_tag_immediates(func);
        changed |= self.rewrite_types(func, type_lowerer);
        let alloc_kinds = self.collect_alloc_kinds(func, local_object_args);
        if alloc_kinds.is_empty() && !has_object_lowering_work(func) {
            if changed {
                func.rebuild_users();
            }
            return changed;
        }

        changed |= fold_enum_make_stores(func);

        let blocks: Vec<_> = func.layout.iter_block().collect();
        for block in blocks {
            let insts: Vec<_> = func.layout.iter_inst(block).collect();
            for inst in insts {
                if !func.layout.is_inst_inserted(inst) {
                    continue;
                }
                changed |= lower_enum_inst(type_lowerer, func, inst)
                    || self.rewrite_inst(func, inst, &alloc_kinds);
            }
        }

        if changed {
            func.rebuild_users();
        }
        changed
    }

    fn rewrite_types(&self, func: &mut Function, type_lowerer: &mut ObjRefTypeLowerer) -> bool {
        rewrite_function_type_uses(func, type_lowerer, |_, _, _| None)
    }
}

/// Folds `obj.store dst (enum.make V args...)` into `enum.write_variant dst V args...`
/// before enum lowering, at every optimization level, so storing a freshly built enum
/// writes only the active variant's payload fields and tag.
fn fold_enum_make_stores(func: &mut Function) -> bool {
    let mut folded = false;
    let mut candidate_makes = Vec::new();
    let blocks: Vec<_> = func.layout.iter_block().collect();
    for block in blocks {
        let insts: Vec<_> = func.layout.iter_inst(block).collect();
        for inst in insts {
            let Some(store) = func.dfg.downcast::<&data::ObjStore>(inst).cloned() else {
                continue;
            };
            let Some(make_inst) = func.dfg.value_inst(*store.value()) else {
                continue;
            };
            let Some(make) = func.dfg.downcast::<&data::EnumMake>(make_inst).cloned() else {
                continue;
            };
            let is = func.inst_set();
            func.dfg.replace_inst(
                inst,
                Box::new(data::EnumWriteVariant::new_unchecked(
                    is,
                    *store.object(),
                    *make.variant(),
                    make.values().clone(),
                )),
            );
            candidate_makes.push(make_inst);
            folded = true;
        }
    }
    if folded {
        func.rebuild_users();
        for make_inst in candidate_makes {
            if !func.layout.is_inst_inserted(make_inst) {
                continue;
            }
            if func
                .dfg
                .inst_result(make_inst)
                .is_some_and(|result| func.dfg.users_num(result) == 0)
            {
                func.layout.remove_inst(make_inst);
                func.erase_inst(make_inst);
            }
        }
    }
    folded
}

impl ObjectLowerToMemory {
    fn collect_alloc_kinds(
        &self,
        func: &Function,
        local_object_args: &LocalObjectArgs,
    ) -> FxHashMap<sonatina_ir::InstId, Materialization> {
        let mut alloc_kinds = FxHashMap::default();

        for block in func.layout.iter_block() {
            for inst in func.layout.iter_inst(block) {
                if func.dfg.downcast::<&data::ObjAlloc>(inst).is_none() {
                    continue;
                }
                let Some(result) = func.dfg.inst_result(inst) else {
                    continue;
                };
                alloc_kinds.insert(
                    inst,
                    self.choose_materialization(func, result, local_object_args),
                );
            }
        }

        alloc_kinds
    }

    /// The walk stops at the first use that could carry a reference into the
    /// object past the function: a store or packing of a reference, a return,
    /// a raw pointer that leaves the function, or an unknown use. So a call
    /// receives the root or a projection of it, and a callee parameter that
    /// is local, at the passed value's own type, keeps it inside the frame.
    fn choose_materialization(
        &self,
        func: &Function,
        root: ValueId,
        local_object_args: &LocalObjectArgs,
    ) -> Materialization {
        object_locality::walk_object_root_uses(func, root, |special| match special {
            SpecialObjectUse::MaterializeStack(Some(ptr))
                if object_locality::raw_pointer_stays_local(func, ptr, true) =>
            {
                std::ops::ControlFlow::Continue(())
            }
            SpecialObjectUse::MaterializeStack(_) => {
                std::ops::ControlFlow::Break(Materialization::Heap)
            }
            SpecialObjectUse::Call { value, call, .. }
                if object_locality::call_passes_object_to_local_args(
                    func.ctx(),
                    call,
                    value,
                    func.dfg.value_ty(value),
                    local_object_args,
                ) =>
            {
                std::ops::ControlFlow::Continue(())
            }
            _ => std::ops::ControlFlow::Break(Materialization::Heap),
        })
        .unwrap_or(Materialization::Stack)
    }

    fn rewrite_inst(
        &mut self,
        func: &mut Function,
        inst: sonatina_ir::InstId,
        alloc_kinds: &FxHashMap<sonatina_ir::InstId, Materialization>,
    ) -> bool {
        if let Some(obj_alloc) = func.dfg.downcast::<&data::ObjAlloc>(inst).cloned() {
            let kind = alloc_kinds
                .get(&inst)
                .copied()
                .unwrap_or(Materialization::Stack);
            match kind {
                Materialization::Stack => {
                    func.dfg.replace_inst(
                        inst,
                        Box::new(data::Alloca::new_unchecked(
                            func.inst_set(),
                            *obj_alloc.ty(),
                        )),
                    );
                }
                Materialization::Heap => {
                    let size = func
                        .ctx()
                        .size_of(*obj_alloc.ty())
                        .expect("heap object type must have a concrete size");
                    let size = func
                        .dfg
                        .make_imm_value(Immediate::I256(I256::from(size as u64)));
                    func.dfg.replace_inst(
                        inst,
                        Box::new(evm::EvmMalloc::new_unchecked(func.inst_set(), size)),
                    );
                }
            }
            return true;
        }

        if let Some(obj_proj) = func.dfg.downcast::<&data::ObjProj>(inst).cloned() {
            let (&base, rest) = obj_proj
                .values()
                .split_first()
                .expect("obj.proj requires a base operand");
            let zero = func.dfg.make_imm_value(0i64);
            let mut values = SmallVec::<[ValueId; 8]>::new();
            values.push(base);
            values.push(zero);
            values.extend(rest.iter().copied());
            func.dfg.replace_inst(
                inst,
                Box::new(data::Gep::new_unchecked(func.inst_set(), values)),
            );
            return true;
        }

        if let Some(obj_index) = func.dfg.downcast::<&data::ObjIndex>(inst).cloned() {
            let zero = func.dfg.make_imm_value(0i64);
            let index = zext_before(
                func,
                inst,
                *obj_index.index(),
                func.ctx().type_layout.pointer_repl(),
            );
            let values = smallvec![*obj_index.object(), zero, index];
            func.dfg.replace_inst(
                inst,
                Box::new(data::Gep::new_unchecked(func.inst_set(), values)),
            );
            return true;
        }

        if let Some(obj_load) = func.dfg.downcast::<&data::ObjLoad>(inst).cloned() {
            let pointee_ty = pointer_elem_ty(func, *obj_load.object())
                .expect("obj.load requires pointer-typed operand after object lowering");
            func.dfg.replace_inst(
                inst,
                Box::new(data::Mload::new_unchecked(
                    func.inst_set(),
                    *obj_load.object(),
                    pointee_ty,
                )),
            );
            return true;
        }

        if let Some(obj_store) = func.dfg.downcast::<&data::ObjStore>(inst).cloned() {
            let pointee_ty = pointer_elem_ty(func, *obj_store.object())
                .expect("obj.store requires pointer-typed operand after object lowering");
            func.dfg.replace_inst(
                inst,
                Box::new(data::Mstore::new_unchecked(
                    func.inst_set(),
                    *obj_store.object(),
                    *obj_store.value(),
                    pointee_ty,
                )),
            );
            return true;
        }

        if let Some(mat_stack) = func
            .dfg
            .downcast::<&data::ObjMaterializeStack>(inst)
            .cloned()
        {
            return alias_and_remove_object_address(func, inst, *mat_stack.object());
        }

        // Both lower to the address of the object's storage.
        if let Some(from_ptr) = func.dfg.downcast::<&data::ObjFromPtr>(inst).cloned() {
            return alias_and_remove_object_address(func, inst, *from_ptr.ptr());
        }

        if let Some(mem_alloc) = func.dfg.downcast::<&data::MemAllocDynamic>(inst).cloned() {
            func.dfg.replace_inst(
                inst,
                Box::new(evm::EvmMalloc::new_unchecked(
                    func.inst_set(),
                    *mem_alloc.size(),
                )),
            );
            return true;
        }

        false
    }
}

fn alias_and_remove_object_address(
    func: &mut Function,
    inst: sonatina_ir::InstId,
    replacement: ValueId,
) -> bool {
    if let Some(result) = func.dfg.inst_result(inst) {
        func.dfg.change_to_alias(result, replacement);
    }
    func.layout.remove_inst(inst);
    func.erase_inst(inst);
    true
}

fn has_object_lowering_work(func: &Function) -> bool {
    for block in func.layout.iter_block() {
        for inst in func.layout.iter_inst(block) {
            if func.dfg.downcast::<&data::ObjAlloc>(inst).is_some()
                || func.dfg.downcast::<&data::ObjProj>(inst).is_some()
                || func.dfg.downcast::<&data::ObjIndex>(inst).is_some()
                || func.dfg.downcast::<&data::ObjLoad>(inst).is_some()
                || func.dfg.downcast::<&data::ObjStore>(inst).is_some()
                || func
                    .dfg
                    .downcast::<&data::ObjMaterializeStack>(inst)
                    .is_some()
                || func.dfg.downcast::<&data::ObjFromPtr>(inst).is_some()
                || func.dfg.downcast::<&data::MemAllocDynamic>(inst).is_some()
                || is_enum_inst(func, inst)
            {
                return true;
            }
        }
    }

    false
}

fn is_enum_inst(func: &Function, inst: InstId) -> bool {
    let dfg = &func.dfg;
    dfg.downcast::<&data::EnumMake>(inst).is_some()
        || dfg.downcast::<&data::EnumTag>(inst).is_some()
        || dfg.downcast::<&data::EnumIsVariant>(inst).is_some()
        || dfg.downcast::<&data::EnumAssertVariant>(inst).is_some()
        || dfg.downcast::<&data::EnumAssertVariantRef>(inst).is_some()
        || dfg.downcast::<&data::EnumExtract>(inst).is_some()
        || dfg.downcast::<&data::EnumSetTag>(inst).is_some()
        || dfg.downcast::<&data::EnumWriteVariant>(inst).is_some()
        || dfg.downcast::<&data::EnumGetTag>(inst).is_some()
        || dfg.downcast::<&data::EnumProj>(inst).is_some()
}

/// Lowers object references to pointers, and enums and their tags to structs
/// and integers.
#[derive(Default)]
struct ObjRefTypeLowerer {
    changed: bool,
    compound_map: FxHashMap<CompoundTypeRef, Type>,
    enums: LoweredEnums,
}

impl EnumWordRewrite for ObjRefTypeLowerer {
    fn lowered_enums(&mut self) -> &mut LoweredEnums {
        &mut self.enums
    }
}

impl TypeRewrite for ObjRefTypeLowerer {
    fn compound_map(&mut self) -> &mut FxHashMap<CompoundTypeRef, Type> {
        &mut self.compound_map
    }

    fn rewrite_leaf_type(&mut self, ctx: &ModuleCtx, ty: Type) -> Type {
        tag_int_ty(ctx, ty)
    }

    fn rewrite_compound_type(
        &mut self,
        ctx: &ModuleCtx,
        compound: CompoundTypeRef,
        current: CompoundType,
    ) -> Type {
        match current {
            CompoundType::ObjRef(elem) => {
                let elem = self.rewrite_type(ctx, elem);
                ctx.with_ty_store_mut(|store| store.make_ptr(elem))
            }
            CompoundType::Enum(data) => lower_enum_type(self, ctx, compound, &data),
            _ => rewrite_compound_type_default(self, ctx, compound, current),
        }
    }

    fn note_compound_remap(&mut self, _compound: CompoundTypeRef, _mapped: Type) {
        self.changed = true;
    }

    fn note_named_compound_update(&mut self, _compound: CompoundTypeRef) {
        self.changed = true;
    }
}

fn pointer_elem_ty(func: &Function, value: ValueId) -> Option<Type> {
    let ty = func.dfg.value_ty(value);
    func.ctx().with_ty_store(|store| store.deref(ty))
}

fn zext_before(func: &mut Function, before: InstId, value: ValueId, ty: Type) -> ValueId {
    if func.dfg.value_ty(value) == ty {
        return value;
    }

    let inst = func
        .dfg
        .make_inst(cast::Zext::new_unchecked(func.inst_set(), value, ty));
    func.propagate_inst_attribution(inst, before);
    func.layout.insert_inst_before(inst, before);
    let result = func.dfg.make_value(Value::Inst {
        inst,
        result_idx: 0,
        ty,
    });
    func.dfg.attach_result(inst, result);
    result
}

#[cfg(test)]
mod tests {
    use super::{super::byval_object_abi::has_nested_objref, *};
    use crate::{
        isa::evm::{
            PushWidthPolicy,
            test_util::{osaka_backend, prepare_root},
        },
        object::{CompileOptions, compile_all_objects},
        test_support::{dump_func_by_name, lookup_func, parse_test_module},
    };
    use sonatina_ir::{
        Module,
        inst::{control_flow, data, evm},
        ir_writer::FuncWriter,
    };

    use sonatina_verifier::{VerificationLevel, VerifierConfig};

    fn assert_no_object_ir(module: &Module) {
        for func_ref in module.funcs() {
            let sig = module
                .ctx
                .get_sig(func_ref)
                .expect("signature should exist");
            assert!(
                sig.args()
                    .iter()
                    .all(|&ty| !has_nested_objref(&module.ctx, ty)),
                "object refs should be removed from args of {}",
                sig.name()
            );
            assert!(
                sig.ret_tys()
                    .iter()
                    .all(|&ty| !has_nested_objref(&module.ctx, ty)),
                "object refs should be removed from returns of {}",
                sig.name()
            );

            module.func_store.view(func_ref, |func| {
                for value in func.dfg.value_ids() {
                    assert!(
                        !has_nested_objref(&module.ctx, func.dfg.value_ty(value)),
                        "value {value:?} in {} still has objref type",
                        sig.name()
                    );
                }

                for block in func.layout.iter_block() {
                    for inst in func.layout.iter_inst(block) {
                        assert!(
                            func.dfg.downcast::<&data::ObjAlloc>(inst).is_none(),
                            "obj.alloc remained in {}",
                            sig.name()
                        );
                        assert!(
                            func.dfg.downcast::<&data::ObjProj>(inst).is_none(),
                            "obj.proj remained in {}",
                            sig.name()
                        );
                        assert!(
                            func.dfg.downcast::<&data::ObjIndex>(inst).is_none(),
                            "obj.index remained in {}",
                            sig.name()
                        );
                        assert!(
                            func.dfg.downcast::<&data::ObjLoad>(inst).is_none(),
                            "obj.load remained in {}",
                            sig.name()
                        );
                        assert!(
                            func.dfg.downcast::<&data::ObjStore>(inst).is_none(),
                            "obj.store remained in {}",
                            sig.name()
                        );
                        assert!(
                            func.dfg
                                .downcast::<&data::ObjMaterializeStack>(inst)
                                .is_none(),
                            "obj.materialize.stack remained in {}",
                            sig.name()
                        );
                        assert!(
                            func.dfg.downcast::<&data::MemAllocDynamic>(inst).is_none(),
                            "mem.alloc_dynamic remained in {}",
                            sig.name()
                        );
                    }
                }
            });
        }
    }

    /// Callees for `call_uses_choose_materialization`: whether each parameter
    /// is local follows from its body.
    const CALLEES: &str = r#"
target = "evm-ethereum-osaka"

type @pair = { i256, i256 };
type @outer = { @pair, i256 };

func private %read(v0.objref<i256>) -> i256 {
block0:
    v1.i256 = obj.load v0;
    return v1;
}

func private %write(v0.objref<i256>, v1.i256) {
block0:
    obj.store v0 v1;
    return;
}

func private %id(v0.objref<i256>) -> objref<i256> {
block0:
    return v0;
}

func private %keep(v0.objref<i256>, v1.objref<objref<i256>>) {
block0:
    obj.store v1 v0;
    return;
}

func private %leak(v0.objref<i256>) -> i256 {
block0:
    v1.*i256 = obj.materialize.stack v0;
    v2.i256 = ptr_to_int v1 i256;
    return v2;
}

func private %rec(v0.objref<i256>, v1.i256) {
block0:
    v2.objref<@pair> = obj.alloc @pair;
    v3.objref<i256> = obj.proj v2 1.i8;
    obj.store v3 v1;
    v4.i1 = is_zero v1;
    br v4 block2 block1;

block1:
    v5.i256 = sub v1 1.i256;
    call %rec v3 v5;
    jump block2;

block2:
    v6.i256 = obj.load v3;
    obj.store v0 v6;
    return;
}
"#;

    #[test]
    fn call_uses_choose_materialization() {
        use Materialization::{Heap, Stack};
        for (case, func, probe, expected) in [
            (
                "projection to a local parameter",
                "probe",
                "func public %probe(v0.i256) -> i256 {
block0:
    v1.objref<@pair> = obj.alloc @pair;
    v2.objref<i256> = obj.proj v1 1.i8;
    obj.store v2 v0;
    v3.i256 = call %read v2;
    return v3;
}",
                Stack,
            ),
            (
                "indices through a loop phi to a local parameter",
                "probe",
                "func public %probe(v0.i256) -> i256 {
block0:
    v1.objref<[i256; 2]> = obj.alloc [i256; 2];
    v2.objref<i256> = obj.index v1 0.i256;
    jump block1;

block1:
    v3.i256 = phi (0.i256 block0) (v5 block1);
    v4.objref<i256> = phi (v2 block0) (v6 block1);
    call %write v4 v0;
    v5.i256 = add v3 1.i256;
    v6.objref<i256> = obj.index v1 v5;
    v7.i1 = lt v5 2.i256;
    br v7 block1 block2;

block2:
    v8.i256 = obj.load v2;
    return v8;
}",
                Stack,
            ),
            // `rec` passes a projection of its object to itself. Its parameter
            // is only written through, so the summary's fixpoint finds it
            // local; each activation of a recursive function has its own
            // dynamic frame, which outlives the inner call.
            ("recursion", "rec", "", Stack),
            (
                "projection to a parameter of another type",
                "probe",
                "func public %probe() -> i256 {
block0:
    v1.objref<@outer> = obj.alloc @outer;
    v2.objref<@pair> = obj.proj v1 0.i8;
    v3.i256 = call %read v2;
    return v3;
}",
                Heap,
            ),
            (
                "projection the callee returns",
                "probe",
                "func public %probe(v0.i256) -> i256 {
block0:
    v1.objref<@pair> = obj.alloc @pair;
    v2.objref<i256> = obj.proj v1 1.i8;
    obj.store v2 v0;
    v3.objref<i256> = call %id v2;
    v4.i256 = obj.load v3;
    return v4;
}",
                Heap,
            ),
            (
                "projection the callee stores into another argument",
                "probe",
                "func public %probe(v0.objref<objref<i256>>) {
block0:
    v1.objref<@pair> = obj.alloc @pair;
    v2.objref<i256> = obj.proj v1 1.i8;
    call %keep v2 v0;
    return;
}",
                Heap,
            ),
            (
                "projection the callee turns into a raw pointer",
                "probe",
                "func public %probe() -> i256 {
block0:
    v1.objref<@pair> = obj.alloc @pair;
    v2.objref<i256> = obj.proj v1 1.i8;
    v3.i256 = call %leak v2;
    return v3;
}",
                Heap,
            ),
            (
                "returned projection",
                "probe",
                "func public %probe() -> objref<i256> {
block0:
    v1.objref<@pair> = obj.alloc @pair;
    v2.objref<i256> = obj.proj v1 1.i8;
    return v2;
}",
                Heap,
            ),
            (
                "stored projection",
                "probe",
                "func public %probe(v0.objref<objref<i256>>) {
block0:
    v1.objref<@pair> = obj.alloc @pair;
    v2.objref<i256> = obj.proj v1 1.i8;
    obj.store v0 v2;
    return;
}",
                Heap,
            ),
        ] {
            let module = parse_test_module(&format!("{CALLEES}\n{probe}"));
            ObjectLowerToMemory.run(&module);
            let dumped = dump_func_by_name(&module, func);
            let observed = match (dumped.contains("= alloca "), dumped.contains("evm_malloc")) {
                (true, false) => Stack,
                (false, true) => Heap,
                _ => panic!("{case}: expected one allocation:\n{dumped}"),
            };
            assert_eq!(observed, expected, "{case}:\n{dumped}");
        }
    }

    #[test]
    fn obj_index_lowering_zero_extends_dynamic_indices_before_gep() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

func public %entry(v0.i8) -> unit {
block0:
    v1.objref<[i256; 4]> = obj.alloc [i256; 4];
    v2.objref<i256> = obj.index v1 v0;
    obj.store v2 1.i256;
    return;
}
"#,
        );

        let mut pass = ObjectLowerToMemory;
        pass.run(&module);

        let entry = lookup_func(&module, "entry");
        module.func_store.view(entry, |func| {
            let mut saw_zext = false;
            let mut saw_gep = false;
            for block in func.layout.iter_block() {
                for inst in func.layout.iter_inst(block) {
                    if let Some(zext) = func.dfg.downcast::<&cast::Zext>(inst) {
                        assert_eq!(func.dfg.value_ty(*zext.from()), Type::I8);
                        assert_eq!(
                            func.dfg
                                .inst_result(inst)
                                .map(|value| func.dfg.value_ty(value)),
                            Some(Type::I256)
                        );
                        saw_zext = true;
                    }
                    if let Some(gep) = func.dfg.downcast::<&data::Gep>(inst) {
                        assert_eq!(func.dfg.value_ty(gep.values()[2]), Type::I256);
                        saw_gep = true;
                    }
                }
            }
            assert!(saw_zext, "expected obj.index lowering to insert zext");
            assert!(saw_gep, "expected obj.index lowering to produce gep");

            let dumped = FuncWriter::new(entry, func).dump_string();
            assert!(!dumped.contains("obj.index"), "{dumped}");
        });
    }

    #[test]
    fn objref_helper_chain_compiles_through_evm() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @pair = { i256, i256 };

func private %make_pair(v0.i256, v1.i256) -> objref<@pair> {
block0:
    v2.objref<@pair> = obj.alloc @pair;
    v3.objref<i256> = obj.proj v2 0.i8;
    obj.store v3 v0;
    v4.objref<i256> = obj.proj v2 1.i8;
    obj.store v4 v1;
    return v2;
}

func private %forward_pair(v0.i256, v1.i256) -> objref<@pair> {
block0:
    v2.objref<@pair> = call %make_pair v0 v1;
    return v2;
}

func public %entry(v0.i256, v1.i256) -> i256 {
block0:
    v2.objref<@pair> = call %forward_pair v0 v1;
    v3.objref<i256> = obj.proj v2 0.i8;
    v4.i256 = obj.load v3;
    v5.objref<i256> = obj.proj v2 1.i8;
    v6.i256 = obj.load v5;
    v7.i256 = add v4 v6;
    return v7;
}

object @Contract {
  section runtime {
    entry %entry;
  }
}
"#,
        );

        let backend = osaka_backend();
        let opts = CompileOptions {
            fixup_policy: PushWidthPolicy::MinimalRelax,
            emit_symtab: false,
            emit_observability: false,
            emit_lowering: false,
            emit_geas: false,
            verifier_cfg: VerifierConfig::for_level(VerificationLevel::Fast),
        };
        compile_all_objects(&module, &backend, &opts).expect("compile should succeed");

        let prepared = prepare_root(&module, &backend, lookup_func(&module, "entry"))
            .expect("prepare should succeed");
        let prepared_module = prepared.module();
        assert_no_object_ir(prepared_module);
        let entry = lookup_func(prepared_module, "entry");
        let make_pair = lookup_func(prepared_module, "make_pair");
        let forward_pair = lookup_func(prepared_module, "forward_pair");
        let make_pair_sig = prepared_module
            .ctx
            .get_sig(make_pair)
            .expect("make_pair signature should exist");
        assert_eq!(make_pair_sig.args().len(), 3);
        assert!(make_pair_sig.returns_unit());
        let forward_pair_sig = prepared_module
            .ctx
            .get_sig(forward_pair)
            .expect("forward_pair signature should exist");
        assert_eq!(forward_pair_sig.args().len(), 3);
        assert!(forward_pair_sig.returns_unit());

        prepared_module.func_store.view(make_pair, |func| {
            assert!(
                func.layout
                    .iter_all_insts()
                    .all(|inst| func.dfg.downcast::<&evm::EvmMalloc>(inst).is_none()),
                "make_pair should initialize the caller-provided object in place"
            );
        });
        prepared_module.func_store.view(forward_pair, |func| {
            assert!(
                func.layout
                    .iter_all_insts()
                    .all(|inst| func.dfg.downcast::<&evm::EvmMalloc>(inst).is_none()),
                "forward_pair should forward the caller-provided object without heap allocation"
            );
        });
        prepared_module.func_store.view(entry, |func| {
            let mut saw_forward_pair = false;
            assert!(
                func.layout.iter_all_insts().all(|inst| {
                    assert!(
                        func.dfg.downcast::<&evm::EvmMalloc>(inst).is_none(),
                        "entry should keep the returned object caller-local"
                    );
                    let Some(call) = func.dfg.downcast::<&control_flow::Call>(inst) else {
                        return true;
                    };
                    if *call.callee() == forward_pair {
                        saw_forward_pair = true;
                        assert!(
                            func.dfg.inst_results(inst).is_empty(),
                            "rewritten forward_pair call should return through the out arg"
                        );
                    }
                    true
                }),
                "entry should still contain lowered calls"
            );
            assert!(saw_forward_pair, "entry should still call forward_pair");
        });
    }

    #[test]
    fn materialize_stack_return_escapes_to_heap() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @pair = { i256, i256 };

func public %entry(v0.i256) -> i256 {
block0:
    v1.objref<@pair> = obj.alloc @pair;
    v2.objref<i256> = obj.proj v1 0.i8;
    obj.store v2 v0;
    v3.*@pair = obj.materialize.stack v1;
    v4.i256 = call %sum_ptr v3;
    return v4;
}

func private %sum_ptr(v0.*@pair) -> i256 {
block0:
    v1.*i256 = gep v0 0.i64 0.i8;
    v2.i256 = mload v1 i256;
    return v2;
}

object @Contract {
  section runtime {
    entry %entry;
  }
}
"#,
        );

        let backend = osaka_backend();
        let opts = CompileOptions {
            fixup_policy: PushWidthPolicy::MinimalRelax,
            emit_symtab: false,
            emit_observability: false,
            emit_lowering: false,
            emit_geas: false,
            verifier_cfg: VerifierConfig::for_level(VerificationLevel::Fast),
        };
        compile_all_objects(&module, &backend, &opts).expect("compile should succeed");

        let prepared = prepare_root(&module, &backend, lookup_func(&module, "entry"))
            .expect("prepare should succeed");
        let entry = lookup_func(prepared.module(), "entry");
        prepared.module().func_store.view(entry, |func| {
            let dumped = FuncWriter::new(entry, func).dump_string();
            assert!(
                dumped.contains("evm_mload 64.i256"),
                "escaping stack materialization must allocate from the heap in machine IR:\n{dumped}"
            );
        });
    }

    #[test]
    fn nested_objref_compound_arg_compiles_through_evm() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @pair = { i256, i256 };
type @wrapper = { objref<@pair> };

func private %sum_wrapper(v0.@wrapper) -> i256 {
block0:
    v1.objref<@pair> = extract_value v0 0.i8;
    v2.objref<i256> = obj.proj v1 0.i8;
    v3.i256 = obj.load v2;
    return v3;
}

func public %entry(v0.i256, v1.i256) -> i256 {
block0:
    v2.objref<@pair> = obj.alloc @pair;
    v3.objref<i256> = obj.proj v2 0.i8;
    obj.store v3 v0;
    v4.objref<i256> = obj.proj v2 1.i8;
    obj.store v4 v1;
    v5.@wrapper = agg.make @wrapper v2;
    v6.i256 = call %sum_wrapper v5;
    return v6;
}

object @Contract {
  section runtime {
    entry %entry;
  }
}
"#,
        );

        let backend = osaka_backend();
        let opts = CompileOptions {
            fixup_policy: PushWidthPolicy::MinimalRelax,
            emit_symtab: false,
            emit_observability: false,
            emit_lowering: false,
            emit_geas: false,
            verifier_cfg: VerifierConfig::for_level(VerificationLevel::Fast),
        };
        compile_all_objects(&module, &backend, &opts).expect("compile should succeed");

        let prepared = prepare_root(&module, &backend, lookup_func(&module, "entry"))
            .expect("prepare should succeed");
        assert_no_object_ir(prepared.module());
    }
}
