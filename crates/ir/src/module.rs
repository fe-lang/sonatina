use std::sync::{Arc, LazyLock, Mutex, PoisonError};

use bitflags::bitflags;
use cranelift_entity::entity_impl;
use crossbeam_utils::sync::ShardedLock;
use dashmap::{DashMap, ReadOnlyView};
use parking_lot::RwLock;
use rayon::{iter::IntoParallelIterator, prelude::ParallelIterator};
use rustc_hash::FxHashMap;
use sonatina_triple::TargetTriple;

use crate::{
    AddressSpaceInfo, FuncEffectSummary, Function, InstSetBase, Linkage, Signature, Type,
    global_variable::GlobalVariableStore,
    ir_writer::IrWrite,
    isa::{Endian, Isa, TypeLayout, TypeLayoutError},
    object::Object,
    parallel,
    types::{CompoundType, TypeStore},
};

/// The store scalar layouts receive: they resolve no compound types.
static NO_TYPES: LazyLock<TypeStore> = LazyLock::new(TypeStore::default);

bitflags! {
    #[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
    pub struct FuncHints: u16 {
        const NOINLINE = 1 << 0;
        const ALWAYSINLINE = 1 << 1;
        const INLINEHINT = 1 << 2;
        /// The function is rarely called. The inliner keeps it out of callers
        /// that are not cold themselves, unless it is `ALWAYSINLINE`, and a
        /// native backend lays out a block that calls it as unlikely.
        const COLD = 1 << 3;
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub enum InlineHint {
    #[default]
    Auto,
    Inline,
    Always,
    Never,
}

impl FuncHints {
    const INLINE_MASK_BITS: u16 =
        Self::NOINLINE.bits() | Self::ALWAYSINLINE.bits() | Self::INLINEHINT.bits();

    fn inline_bits(self) -> Self {
        Self::from_bits_retain(self.bits() & Self::INLINE_MASK_BITS)
    }

    pub fn inline_hint(self) -> InlineHint {
        match self.inline_bits() {
            hints if hints.is_empty() => InlineHint::Auto,
            hints if hints == Self::INLINEHINT => InlineHint::Inline,
            hints if hints == Self::ALWAYSINLINE => InlineHint::Always,
            hints if hints == Self::NOINLINE => InlineHint::Never,
            hints => {
                debug_assert!(
                    false,
                    "conflicting inline hints stored in FuncHints: {hints:?}"
                );
                if hints.contains(Self::NOINLINE) {
                    InlineHint::Never
                } else if hints.contains(Self::ALWAYSINLINE) {
                    InlineHint::Always
                } else {
                    InlineHint::Inline
                }
            }
        }
    }

    pub fn with_inline_hint(mut self, hint: InlineHint) -> Self {
        self.remove(Self::from_bits_retain(Self::INLINE_MASK_BITS));
        match hint {
            InlineHint::Auto => {}
            InlineHint::Inline => self.insert(Self::INLINEHINT),
            InlineHint::Always => self.insert(Self::ALWAYSINLINE),
            InlineHint::Never => self.insert(Self::NOINLINE),
        }
        self
    }
}

pub struct Module {
    pub func_store: FuncStore,
    pub ctx: ModuleCtx,
    pub objects: FxHashMap<String, Object>,
}

impl Module {
    #[doc(hidden)]
    pub fn new<T: Isa>(isa: &T) -> Self {
        Self {
            func_store: FuncStore::new(),
            ctx: ModuleCtx::new(isa),
            objects: FxHashMap::default(),
        }
    }

    pub fn funcs(&self) -> Vec<FuncRef> {
        self.func_store.funcs()
    }

    pub fn remove_func(&self, func_ref: FuncRef) -> Option<Function> {
        let func = self.func_store.remove(func_ref)?;
        self.ctx.remove_func_declaration(func_ref);
        Some(func)
    }

    pub fn retain_defined_funcs<F>(&self, mut keep: F) -> usize
    where
        F: FnMut(FuncRef) -> bool,
    {
        let mut removed = 0;
        for func_ref in self.funcs() {
            if !keep(func_ref) && self.remove_func(func_ref).is_some() {
                removed += 1;
            }
        }
        removed
    }

    /// Copies the module with only `funcs` defined. A function inserted into
    /// the copy gets a ref above every ref of this module, which the copied
    /// context and objects may still name.
    pub fn clone_for_funcs(&self, funcs: &[FuncRef]) -> Self {
        let ctx = self.ctx.deep_clone();
        let cloned = Self {
            func_store: FuncStore {
                funcs: DashMap::new(),
                next_func_ref: Mutex::new(*self.func_store.next_func_ref.lock().unwrap()),
            },
            ctx,
            objects: self.objects.clone(),
        };

        for &func_ref in funcs {
            if let Some(mut function) = self.func_store.try_view(func_ref, Clone::clone) {
                function.dfg.ctx = cloned.ctx.clone();
                cloned.func_store.restore(func_ref, function);
            }
        }

        cloned
    }
}

pub struct FuncStore {
    funcs: DashMap<FuncRef, Function>,
    next_func_ref: Mutex<u32>,
}

impl FuncStore {
    pub fn update(&self, func_ref: FuncRef, func: Function) {
        self.funcs.insert(func_ref, func).unwrap();
    }

    pub fn restore(&self, func_ref: FuncRef, func: Function) {
        let mut next = self.next_func_ref.lock().unwrap();
        let prev = self.funcs.insert(func_ref, func);
        assert!(
            prev.is_none(),
            "restore expected vacant slot for {func_ref:?}"
        );
        let after = func_ref.as_u32().checked_add(1).expect("func ref overflow");
        if after > *next {
            *next = after;
        }
    }

    pub fn insert(&self, func: Function) -> FuncRef {
        let mut next = self.next_func_ref.lock().unwrap();
        while self.funcs.contains_key(&FuncRef::from_u32(*next)) {
            *next = next.checked_add(1).expect("func ref overflow");
        }

        let func_ref = FuncRef::from_u32(*next);
        *next = next.checked_add(1).expect("func ref overflow");
        self.funcs.insert(func_ref, func);
        func_ref
    }

    pub fn remove(&self, func_ref: FuncRef) -> Option<Function> {
        let _guard = self.next_func_ref.lock().unwrap();
        self.funcs.remove(&func_ref).map(|(_, func)| func)
    }

    pub fn view<F, R>(&self, func_ref: FuncRef, f: F) -> R
    where
        F: FnOnce(&Function) -> R,
    {
        self.funcs.view(&func_ref, |_, func| f(func)).unwrap()
    }

    pub fn try_view<F, R>(&self, func_ref: FuncRef, f: F) -> Option<R>
    where
        F: FnOnce(&Function) -> R,
    {
        self.funcs.view(&func_ref, |_, func| f(func))
    }

    pub fn modify<F, R>(&self, func_ref: FuncRef, f: F) -> R
    where
        F: FnOnce(&mut Function) -> R,
    {
        let mut entry = self.funcs.get_mut(&func_ref).unwrap();
        f(entry.value_mut())
    }

    pub fn try_modify<F, R>(&self, func_ref: FuncRef, f: F) -> Option<R>
    where
        F: FnOnce(&mut Function) -> R,
    {
        let mut entry = self.funcs.get_mut(&func_ref)?;
        Some(f(entry.value_mut()))
    }

    pub fn contains(&self, func_ref: FuncRef) -> bool {
        self.funcs.contains_key(&func_ref)
    }

    pub fn par_for_each<F>(&self, f: F)
    where
        F: Fn(FuncRef, &mut Function) + Sync + Send,
    {
        if parallel::is_parallel(self, self.funcs.len()) {
            self.funcs
                .par_iter_mut()
                .for_each(|mut entry| f(*entry.key(), entry.value_mut()))
        } else {
            self.funcs
                .iter_mut()
                .for_each(|mut entry| f(*entry.key(), entry.value_mut()))
        }
    }

    /// The number of instructions the module's functions have made, removed
    /// ones included: a measure of the work a pass over them does.
    pub fn inst_count(&self) -> usize {
        self.funcs
            .iter()
            .map(|entry| entry.value().dfg.num_insts())
            .sum()
    }

    #[doc(hidden)]
    pub fn par_into_for_each<F>(self, f: F)
    where
        F: Fn(FuncRef, Function) + Sync + Send,
    {
        self.funcs
            .into_par_iter()
            .for_each(|(func_ref, function)| f(func_ref, function))
    }

    pub fn funcs(&self) -> Vec<FuncRef> {
        let _guard = self.next_func_ref.lock().unwrap();
        let mut funcs: Vec<_> = self.funcs.iter().map(|entry| *entry.key()).collect();
        funcs.sort_unstable();
        funcs
    }

    pub fn into_read_only(self) -> RoFuncStore {
        self.funcs.into_read_only()
    }

    pub(crate) fn new() -> Self {
        Self {
            funcs: DashMap::new(),
            next_func_ref: Mutex::new(0),
        }
    }
}

pub type RoFuncStore = ReadOnlyView<FuncRef, Function>;

#[derive(Clone)]
pub struct ModuleCtx {
    pub triple: TargetTriple,
    /// See [`Self::evm_fixed_memory_limit`]. Only [`Self::with_evm_fixed_memory_limit`]
    /// sets it, before the context is shared with any function.
    evm_fixed_memory_limit: Option<u32>,
    pub inst_set: &'static dyn InstSetBase,
    pub type_layout: &'static dyn TypeLayout,
    address_spaces: &'static dyn AddressSpaceInfo,
    pub declared_funcs: Arc<DashMap<FuncRef, Signature>>,
    func_effects: Arc<RwLock<FxHashMap<FuncRef, FuncEffectSummary>>>,
    func_hints: Arc<RwLock<FxHashMap<FuncRef, FuncHints>>>,
    /// Function passes on every Rayon worker query types constantly and rarely
    /// intern new ones. A sharded lock keeps those readers from contending.
    type_store: Arc<ShardedLock<TypeStore>>,
    gv_store: Arc<RwLock<GlobalVariableStore>>,
}
impl AsRef<ModuleCtx> for ModuleCtx {
    fn as_ref(&self) -> &ModuleCtx {
        self
    }
}

impl ModuleCtx {
    pub fn new<T: Isa>(isa: &T) -> Self {
        Self {
            triple: isa.triple(),
            evm_fixed_memory_limit: None,
            inst_set: isa.inst_set(),
            type_layout: isa.type_layout(),
            address_spaces: isa.address_spaces(),
            type_store: Arc::new(ShardedLock::new(TypeStore::default())),
            declared_funcs: Arc::new(DashMap::new()),
            func_effects: Arc::new(RwLock::new(FxHashMap::default())),
            func_hints: Arc::new(RwLock::new(FxHashMap::default())),
            gv_store: Arc::new(RwLock::new(GlobalVariableStore::default())),
        }
    }

    /// Declares the EVM fixed memory region `[0, limit)` (`docs/memory.md`,
    /// E2). It consumes the context, so the functions built from it all see
    /// the declaration.
    pub fn with_evm_fixed_memory_limit(mut self, limit: u32) -> Self {
        self.evm_fixed_memory_limit = Some(limit);
        self
    }

    /// The end of the EVM fixed memory region the module declares, or `None`
    /// when it declares none (the region is then `[0, 0xa0)`).
    pub fn evm_fixed_memory_limit(&self) -> Option<u32> {
        self.evm_fixed_memory_limit
    }

    pub fn deep_clone(&self) -> Self {
        let declared_funcs = DashMap::new();
        for entry in self.declared_funcs.iter() {
            declared_funcs.insert(*entry.key(), entry.value().clone());
        }
        let func_effects = self
            .func_effects
            .read()
            .iter()
            .map(|(&func_ref, effects)| (func_ref, effects.clone()))
            .collect();
        let func_hints = self
            .func_hints
            .read()
            .iter()
            .map(|(&func_ref, &hints)| (func_ref, hints))
            .collect();

        Self {
            triple: self.triple,
            evm_fixed_memory_limit: self.evm_fixed_memory_limit,
            inst_set: self.inst_set,
            type_layout: self.type_layout,
            address_spaces: self.address_spaces,
            declared_funcs: Arc::new(declared_funcs),
            func_effects: Arc::new(RwLock::new(func_effects)),
            func_hints: Arc::new(RwLock::new(func_hints)),
            type_store: Arc::new(ShardedLock::new(self.with_ty_store(TypeStore::clone))),
            gv_store: Arc::new(RwLock::new(self.gv_store.read().clone())),
        }
    }

    /// Fork module state for building a new module on the same target.
    ///
    /// `ModuleCtx` clones intentionally share internal stores so `Function`s can cheaply hold a
    /// reference to their parent `Module`'s context. `ModuleBuilder::new` needs different
    /// semantics: preserve any caller-provided type/global declarations while isolating
    /// function-scoped metadata so fresh `FuncStore`s do not collide through shared `FuncRef`s.
    pub fn fork(&self) -> Self {
        Self {
            triple: self.triple,
            evm_fixed_memory_limit: self.evm_fixed_memory_limit,
            inst_set: self.inst_set,
            type_layout: self.type_layout,
            address_spaces: self.address_spaces,
            declared_funcs: Arc::new(DashMap::new()),
            func_effects: Arc::new(RwLock::new(FxHashMap::default())),
            func_hints: Arc::new(RwLock::new(FxHashMap::default())),
            type_store: Arc::new(ShardedLock::new(self.with_ty_store(TypeStore::clone))),
            gv_store: Arc::new(RwLock::new(self.gv_store.read().clone())),
        }
    }

    /// Scalars need no type store, so their layout takes no lock: callers may
    /// already hold it.
    pub fn size_align_of(&self, ty: Type) -> Result<(usize, usize), TypeLayoutError> {
        if matches!(ty, Type::Compound(_) | Type::EnumTag(_)) {
            self.with_ty_store(|store| self.type_layout.size_align_of(ty, store))
        } else {
            self.type_layout.size_align_of(ty, &NO_TYPES)
        }
    }

    pub fn size_of(&self, ty: Type) -> Result<usize, TypeLayoutError> {
        self.size_align_of(ty).map(|(size, _)| size)
    }

    pub fn align_of(&self, ty: Type) -> Result<usize, TypeLayoutError> {
        self.size_align_of(ty).map(|(_, align)| align)
    }

    pub fn size_of_unchecked(&self, ty: Type) -> usize {
        self.size_of(ty).unwrap()
    }

    pub fn align_of_unchecked(&self, ty: Type) -> usize {
        self.align_of(ty).unwrap()
    }

    pub fn aggregate_len(&self, aggregate_ty: Type) -> Option<usize> {
        let Type::Compound(cmpd) = aggregate_ty else {
            return None;
        };

        match self.with_ty_store(|store| store.resolve_compound(cmpd).clone()) {
            CompoundType::Array { len, .. } => Some(len),
            CompoundType::Struct(s) => (!s.packed).then_some(s.fields.len()),
            CompoundType::Enum(_)
            | CompoundType::Ptr(_)
            | CompoundType::ObjRef(_)
            | CompoundType::ConstRef(_)
            | CompoundType::Func { .. } => None,
        }
    }

    pub fn aggregate_elem_offset(&self, aggregate_ty: Type, idx: usize) -> Option<(usize, Type)> {
        let Type::Compound(cmpd) = aggregate_ty else {
            return None;
        };

        match self.with_ty_store(|store| store.resolve_compound(cmpd).clone()) {
            CompoundType::Array { elem, len } => {
                (idx < len).then_some((self.size_of(elem).ok()?.checked_mul(idx)?, elem))
            }
            CompoundType::Struct(s) => {
                if s.packed {
                    return None;
                }

                let &field_ty = s.fields.get(idx)?;
                let mut offset = 0usize;
                for &ty in s.fields.iter().take(idx) {
                    offset = align_to(offset, self.align_of(ty).ok()?)?;
                    offset = offset.checked_add(self.size_of(ty).ok()?)?;
                }
                offset = align_to(offset, self.align_of(field_ty).ok()?)?;
                Some((offset, field_ty))
            }
            CompoundType::Enum(_)
            | CompoundType::Ptr(_)
            | CompoundType::ObjRef(_)
            | CompoundType::ConstRef(_)
            | CompoundType::Func { .. } => None,
        }
    }

    /// The offset and type of field `field` of variant `variant` of
    /// `enum_ty`, as the target lays out enums.
    pub fn enum_variant_field_offset(
        &self,
        enum_ty: Type,
        variant: usize,
        field: usize,
    ) -> Option<(usize, Type)> {
        let Type::Compound(cmpd) = enum_ty else {
            return None;
        };
        self.with_ty_store(|store| {
            let data = store.enum_data(cmpd)?;
            let field_ty = *data.variants.get(variant)?.fields.get(field)?;
            let offset = self
                .type_layout
                .enum_variant_field_offset(data, variant, field, store)?;
            Some((offset, field_ty))
        })
    }

    pub fn func_sig<F, R>(&self, func_ref: FuncRef, f: F) -> R
    where
        F: FnOnce(&Signature) -> R,
    {
        self.declared_funcs
            .view(&func_ref, |_, sig| f(sig))
            .unwrap()
    }

    /// Declared functions in `FuncRef` order. `declared_funcs` iterates in
    /// per-process hash order.
    pub fn declared_func_refs(&self) -> Vec<FuncRef> {
        let mut funcs: Vec<_> = self
            .declared_funcs
            .iter()
            .map(|entry| *entry.key())
            .collect();
        funcs.sort_unstable();
        funcs
    }

    pub fn get_sig(&self, func_ref: FuncRef) -> Option<Signature> {
        self.declared_funcs.view(&func_ref, |_, sig| sig.clone())
    }

    pub fn func_linkage(&self, func_ref: FuncRef) -> Linkage {
        self.func_sig(func_ref, |sig| sig.linkage())
    }

    pub fn func_effects(&self, func_ref: FuncRef) -> FuncEffectSummary {
        self.func_effects
            .read()
            .get(&func_ref)
            .cloned()
            .unwrap_or_else(FuncEffectSummary::unknown_call)
    }

    pub fn has_func_effects(&self, func_ref: FuncRef) -> bool {
        self.func_effects.read().contains_key(&func_ref)
    }

    pub fn set_all_func_effects(&self, new: FxHashMap<FuncRef, FuncEffectSummary>) {
        *self.func_effects.write() = new;
    }

    pub fn set_func_effects(&self, func_ref: FuncRef, effects: FuncEffectSummary) {
        self.func_effects.write().insert(func_ref, effects);
    }

    pub fn clear_func_effects(&self, func_ref: FuncRef) {
        self.func_effects.write().remove(&func_ref);
    }

    pub fn address_spaces(&self) -> &'static dyn AddressSpaceInfo {
        self.address_spaces
    }

    pub fn func_hints(&self, func_ref: FuncRef) -> FuncHints {
        self.func_hints
            .read()
            .get(&func_ref)
            .copied()
            .unwrap_or_default()
    }

    pub fn has_func_hints(&self, func_ref: FuncRef) -> bool {
        self.func_hints.read().contains_key(&func_ref)
    }

    pub fn inline_hint(&self, func_ref: FuncRef) -> InlineHint {
        self.func_hints(func_ref).inline_hint()
    }

    pub fn set_all_func_hints(&self, new: FxHashMap<FuncRef, FuncHints>) {
        *self.func_hints.write() = new;
    }

    pub fn set_func_hints(&self, func_ref: FuncRef, hints: FuncHints) {
        self.func_hints
            .write()
            .entry(func_ref)
            .and_modify(|entry| *entry |= hints)
            .or_insert(hints);
    }

    pub fn set_inline_hint(&self, func_ref: FuncRef, hint: InlineHint) {
        let mut hints = self.func_hints.write();
        let remove = {
            let entry = hints.entry(func_ref).or_default();
            *entry = entry.with_inline_hint(hint);
            entry.is_empty()
        };
        if remove {
            hints.remove(&func_ref);
        }
    }

    pub fn clear_func_hints(&self, func_ref: FuncRef) {
        self.func_hints.write().remove(&func_ref);
    }

    pub fn clear_inline_hint(&self, func_ref: FuncRef) {
        let mut hints = self.func_hints.write();
        let remove = if let Some(entry) = hints.get_mut(&func_ref) {
            *entry = entry.with_inline_hint(InlineHint::Auto);
            entry.is_empty()
        } else {
            false
        };
        if remove {
            hints.remove(&func_ref);
        }
    }

    pub fn clear_func_metadata(&self, func_ref: FuncRef) {
        self.clear_func_effects(func_ref);
        self.clear_func_hints(func_ref);
    }

    pub fn remove_func_declaration(&self, func_ref: FuncRef) -> Option<Signature> {
        self.clear_func_metadata(func_ref);
        self.declared_funcs
            .remove(&func_ref)
            .map(|(_, signature)| signature)
    }

    /// Updated the function signature with the given linkage.
    ///
    /// # Panics
    /// Panics if the function reference is not declared.
    pub fn update_func_linkage(&self, func_ref: FuncRef, linkage: Linkage) {
        self.declared_funcs
            .get_mut(&func_ref)
            .unwrap()
            .value_mut()
            .update_linkage(linkage);
    }

    pub fn endian(&self) -> Endian {
        self.type_layout.endian()
    }

    pub fn with_ty_store<F, R>(&self, f: F) -> R
    where
        F: FnOnce(&TypeStore) -> R,
    {
        f(&self
            .type_store
            .read()
            .unwrap_or_else(PoisonError::into_inner))
    }

    pub fn with_ty_store_mut<F, R>(&self, f: F) -> R
    where
        F: FnOnce(&mut TypeStore) -> R,
    {
        f(&mut self
            .type_store
            .write()
            .unwrap_or_else(PoisonError::into_inner))
    }

    pub fn with_gv_store<F, R>(&self, f: F) -> R
    where
        F: FnOnce(&GlobalVariableStore) -> R,
    {
        f(&self.gv_store.read())
    }

    pub fn with_gv_store_mut<F, R>(&self, f: F) -> R
    where
        F: FnOnce(&mut GlobalVariableStore) -> R,
    {
        f(&mut self.gv_store.write())
    }
}

#[cfg(test)]
mod tests {
    use sonatina_triple::{Architecture, EvmVersion, OperatingSystem, TargetTriple, Vendor};

    use crate::{builder::ModuleBuilder, isa::evm::Evm};

    use super::*;

    fn test_builder() -> ModuleBuilder {
        ModuleBuilder::new(ModuleCtx::new(&Evm::new(TargetTriple {
            architecture: Architecture::Evm,
            vendor: Vendor::Ethereum,
            operating_system: OperatingSystem::Evm(EvmVersion::Osaka),
        })))
    }

    #[test]
    fn retain_defined_funcs_removes_stale_function_metadata() {
        let builder = test_builder();
        let keep = builder
            .declare_function(Signature::new_unit("keep", Linkage::Private, &[]))
            .unwrap();
        let remove = builder
            .declare_function(Signature::new_unit("remove", Linkage::Private, &[]))
            .unwrap();
        builder
            .ctx
            .set_func_effects(remove, FuncEffectSummary::unknown_call());
        builder.ctx.set_func_hints(remove, FuncHints::NOINLINE);
        let module = builder.build();

        assert_eq!(module.retain_defined_funcs(|func| func == keep), 1);

        assert!(module.func_store.contains(keep));
        assert!(!module.func_store.contains(remove));
        assert!(module.ctx.get_sig(keep).is_some());
        assert!(module.ctx.get_sig(remove).is_none());
        assert!(!module.ctx.has_func_effects(remove));
        assert!(!module.ctx.has_func_hints(remove));
    }

    #[test]
    fn retain_defined_funcs_preserves_external_declarations_without_bodies() {
        let builder = test_builder();
        let remove = builder
            .declare_function(Signature::new_unit("remove", Linkage::Private, &[]))
            .unwrap();
        let module = builder.build();
        let external = FuncRef::from_u32(100);
        module.ctx.declared_funcs.insert(
            external,
            Signature::new_unit("external", Linkage::External, &[]),
        );

        assert_eq!(module.retain_defined_funcs(|_| false), 1);

        assert!(!module.func_store.contains(remove));
        assert!(module.ctx.get_sig(remove).is_none());
        assert!(module.ctx.get_sig(external).is_some());
    }

    #[test]
    fn clone_for_funcs_never_reuses_source_func_refs() {
        let builder = test_builder();
        let funcs: Vec<_> = ["f0", "f1", "f2"]
            .into_iter()
            .map(|name| {
                builder
                    .declare_function(Signature::new_unit(name, Linkage::Private, &[]))
                    .unwrap()
            })
            .collect();
        let module = builder.build();

        let copy = module.clone_for_funcs(&funcs[..2]);
        let body = copy.func_store.view(funcs[0], Clone::clone);
        let inserted = copy.func_store.insert(body);
        assert!(
            funcs.iter().all(|&func| inserted.as_u32() > func.as_u32()),
            "{inserted:?} must be above every source ref {funcs:?}"
        );
    }

    #[test]
    fn func_store_never_reuses_removed_func_refs() {
        let builder = test_builder();
        let f0 = builder
            .declare_function(Signature::new_unit("f0", Linkage::Private, &[]))
            .unwrap();
        let f1 = builder
            .declare_function(Signature::new_unit("f1", Linkage::Private, &[]))
            .unwrap();
        let module = builder.build();

        let removed = module.remove_func(f0).expect("f0 should exist");
        let f2 = module.func_store.insert(removed);
        assert!(
            f2.as_u32() > f1.as_u32(),
            "removed FuncRef {f0:?} must not be reused (got {f2:?}, prev max {f1:?})"
        );
    }
}

fn align_to(offset: usize, align: usize) -> Option<usize> {
    if align <= 1 {
        return Some(offset);
    }
    if !align.is_power_of_two() {
        return None;
    }

    let aligned = offset.checked_add(align.checked_sub(1)?)?;
    Some(aligned & !(align - 1))
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FuncRef(u32);
entity_impl!(FuncRef);

impl FuncRef {
    pub fn as_ptr_ty(self, ctx: &ModuleCtx) -> Type {
        ctx.func_sig(self, |sig| sig.func_ptr_type(ctx))
    }
}

impl<Ctx> IrWrite<Ctx> for FuncRef
where
    Ctx: AsRef<ModuleCtx>,
{
    fn write<W>(&self, w: &mut W, ctx: &Ctx) -> std::io::Result<()>
    where
        W: std::io::Write + ?Sized,
    {
        ctx.as_ref()
            .func_sig(*self, |sig| write!(w, "%{}", sig.name()))
    }
}
