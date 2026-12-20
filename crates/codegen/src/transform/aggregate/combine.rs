use cranelift_entity::SecondaryMap;
use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::{SmallVec, smallvec};
use sonatina_ir::{
    BlockId, ControlFlowGraph, Function, I256, Immediate, InstId, Type, Value, ValueId,
    func_cursor::{CursorLocation, FuncCursor, InstInserter},
    inst::{cast, control_flow, data, downcast},
    types::{CompoundType, EnumVariantRef},
};

use super::{
    ObjectEffectSummaryMap,
    fresh::{fold_fresh_insert, is_fresh_chain_end},
    object_access::{ObjectAccessFacts, ObjectInstEffects},
    object_initialization::value_initialization,
    object_load_store::transfer_backward_effects,
    object_locality,
    object_state::{
        LiveLeafMap, enum_write_variant_slices, slice_has_live_leaf, union_live_leaf_maps,
    },
    object_tracking::{
        ObjectSlice, TrackedObject, enum_tag_object_slice, enum_variant_field_object_slice,
        objref_element_ty,
    },
    provenance::RootValue,
    reconstruct::AggregateValueReconstructor,
    scalarize::enum_variant_tag_imm,
    shape,
};

mod value_facts;

use value_facts::AggregateValueFacts;

#[derive(Default)]
pub struct AggregateCombine {
    changed: bool,
    replacements: FxHashMap<ValueId, ValueId>,
    layout_cache: shape::AggregateLayoutCache,
}

enum AggregateFieldLookup {
    Found(ValueId),
    BaseNeedsExtract(ValueId),
    Zero(Type),
    Unknown,
}

type EnumObjectFacts = FxHashMap<ExactEnumSlice, KnownEnumObjectState>;
type PendingEnumWrites = FxHashMap<ExactEnumSlice, InstId>;
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct EnumFlowState {
    facts: EnumObjectFacts,
    observations: FxHashMap<ValueId, ExactEnumSlice>,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct ExactObjectSlice(ObjectSlice);
impl ExactObjectSlice {
    fn new(slice: ObjectSlice) -> Self {
        Self(slice)
    }

    fn slice(self) -> ObjectSlice {
        self.0
    }

    fn root(self) -> RootValue {
        RootValue::new(self.0.root)
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct ExactEnumSlice(ExactObjectSlice);
impl ExactEnumSlice {
    fn new(func: &Function, slice: ExactObjectSlice) -> Option<Self> {
        is_enum_compound_ty(func.ctx(), slice.slice().ty).then_some(Self(slice))
    }

    fn slice(self) -> ObjectSlice {
        self.0.slice()
    }

    fn root(self) -> RootValue {
        self.0.root()
    }
}
/// Object facts for the function as it stands; any edit makes them stale.
struct CombineObjectFacts {
    accesses: ObjectAccessFacts,
    tracked: SecondaryMap<ValueId, Option<TrackedObject>>,
    effects: FxHashMap<InstId, ObjectInstEffects>,
}

impl CombineObjectFacts {
    fn compute(
        func: &Function,
        object_effects: Option<&ObjectEffectSummaryMap>,
        layout_cache: &mut shape::AggregateLayoutCache,
    ) -> Self {
        let accesses = ObjectAccessFacts::new(func, object_effects);
        let tracked = accesses.tracked_all(func, layout_cache);
        let effects = accesses.effects_by_inst(func, object_effects);
        Self {
            accesses,
            tracked,
            effects,
        }
    }

    fn aliases(&self) -> EnumAliasContext<'_> {
        EnumAliasContext {
            tracked: &self.tracked,
            accesses: &self.accesses,
            effects: &self.effects,
        }
    }
}

#[derive(Clone, Copy)]
struct EnumAliasContext<'a> {
    tracked: &'a SecondaryMap<ValueId, Option<TrackedObject>>,
    accesses: &'a ObjectAccessFacts,
    effects: &'a FxHashMap<InstId, ObjectInstEffects>,
}
impl<'a> EnumAliasContext<'a> {
    fn exact_object(self, value: ValueId) -> Option<ExactObjectSlice> {
        self.tracked[value]
            .as_ref()
            .copied()
            .and_then(TrackedObject::exact)
            .map(ExactObjectSlice::new)
    }

    fn exact_enum(self, func: &Function, value: ValueId) -> Option<ExactEnumSlice> {
        self.exact_object(value)
            .filter(|slice| self.accesses.single_instance(slice.root()))
            .and_then(|slice| ExactEnumSlice::new(func, slice))
    }

    fn exact_local(
        self,
        func: &Function,
        local_roots: &FxHashSet<ValueId>,
        value: ValueId,
    ) -> Option<ExactEnumSlice> {
        let slice = self.exact_enum(func, value)?;
        local_roots.contains(&slice.root().value()).then_some(slice)
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
struct KnownEnumObjectState {
    variant: EnumVariantRef,
    payloads: SmallVec<[Option<ValueId>; 2]>,
}
impl AggregateCombine {
    pub fn run(&mut self, func: &mut Function) -> bool {
        self.run_with_effects(func, None)
    }

    pub(crate) fn run_with_effects(
        &mut self,
        func: &mut Function,
        object_effects: Option<&ObjectEffectSummaryMap>,
    ) -> bool {
        self.changed = false;
        self.layout_cache.clear();
        func.rebuild_users();

        let mut facts = CombineObjectFacts::compute(func, object_effects, &mut self.layout_cache);
        loop {
            let mut iter_changed = false;
            self.replacements.clear();
            let value_facts = AggregateValueFacts::compute(func);
            let enum_aliases = facts.aliases();
            let enum_entry_facts = compute_enum_object_entry_facts(func, enum_aliases);
            let blocks: Vec<_> = func.layout.iter_block().collect();
            for block in blocks {
                let mut enum_facts = enum_entry_facts[block].clone();
                let mut pending_enum_writes = PendingEnumWrites::default();
                let insts: Vec<_> = func.layout.iter_inst(block).collect();
                for inst in insts {
                    if !func.layout.is_inst_inserted(inst) {
                        continue;
                    }
                    iter_changed |= self.try_rewrite_enum_object_inst(
                        func,
                        inst,
                        enum_aliases,
                        &mut enum_facts,
                        &mut pending_enum_writes,
                    );
                    if !func.layout.is_inst_inserted(inst) {
                        continue;
                    }
                    iter_changed |= self.try_rewrite_inst(func, inst, &value_facts);
                }
            }
            if iter_changed {
                func.rebuild_users();
                facts = CombineObjectFacts::compute(func, object_effects, &mut self.layout_cache);
            }
            let removed = remove_dead_local_enum_writes(func, &facts, &mut self.layout_cache);
            if !(iter_changed || removed) {
                break;
            }
            self.changed = true;
            func.rebuild_users();
            if removed {
                facts = CombineObjectFacts::compute(func, object_effects, &mut self.layout_cache);
            }
        }

        self.changed
    }

    fn replace_with_alias(
        &mut self,
        func: &mut Function,
        inst: InstId,
        result: ValueId,
        replacement: ValueId,
    ) {
        // Cached reconstruction sources refer to the immutable SSA snapshots
        // from the start of this round, including values erased by earlier rewrites.
        self.replacements.insert(result, replacement);
        func.dfg.change_to_alias(result, replacement);
        InstInserter::at_location(CursorLocation::At(inst)).remove_inst(func);
    }

    fn try_rewrite_enum_object_inst(
        &mut self,
        func: &mut Function,
        inst: InstId,
        aliases: EnumAliasContext<'_>,
        state: &mut EnumFlowState,
        pending: &mut PendingEnumWrites,
    ) -> bool {
        let effects = &aliases.effects[&inst];
        pending.retain(|object, _| {
            !effects
                .reads
                .iter()
                .any(|&read| aliases.accesses.may_overlap(read, object.slice()))
        });
        let data = func.dfg.inst(inst);
        let mut replacement = None;
        let mut tag_variant = None;
        let mut written_object = None;
        // An `enum.assert_variant_ref` stays even where the facts prove it:
        // the payload views of its result take it to every later read.
        if let Some(tag) = downcast::<&data::EnumGetTag>(func.inst_set(), data) {
            tag_variant = aliases
                .exact_enum(func, *tag.object())
                .and_then(|object| state.facts.get(&object))
                .map(|fact| fact.variant);
        } else if let Some(load) = downcast::<&data::ObjLoad>(func.inst_set(), data) {
            if let Some(projection) = enum_proj_of_value(func, *load.object())
                && let Some(object) = aliases.exact_enum(func, *projection.object())
                && let Some(field) = inst_const_index(func, *projection.field())
                && let Some(value) =
                    enum_payload_value(&state.facts, object, *projection.variant(), field)
                && self.payload_is_readable(func, value)
                && func
                    .dfg
                    .inst_result(inst)
                    .is_some_and(|result| func.dfg.value_ty(result) == func.dfg.value_ty(value))
            {
                replacement = Some(value);
            }
        } else if let Some(tag) = downcast::<&data::EnumSetTag>(func.inst_set(), data) {
            written_object = aliases.exact_enum(func, *tag.object());
        } else if let Some(write) = downcast::<&data::EnumWriteVariant>(func.inst_set(), data) {
            written_object = aliases.exact_enum(func, *write.object());
        }
        let removed = written_object.is_some_and(|object| {
            remove_dead_overwritten_enum_write(func, pending, object, inst, aliases)
        });
        pending.retain(|object, _| {
            !effects
                .writes
                .iter()
                .any(|&write| aliases.accesses.may_overlap(write, object.slice()))
        });
        if let Some(object) = written_object {
            pending.insert(object, inst);
        }
        transfer_enum_object_facts(func, inst, aliases, state);
        if let Some(variant) = tag_variant {
            replacement = Some(func.dfg.make_imm_value(enum_variant_tag_imm(
                variant,
                Type::EnumTag(variant.enum_ty()),
            )));
        }
        if let Some(value) = replacement
            && let Some(result) = func.dfg.inst_result(inst)
        {
            self.replace_with_alias(func, inst, result, value);
            return true;
        }
        removed
    }

    fn payload_is_readable(&mut self, func: &Function, value: ValueId) -> bool {
        // An aggregate snapshot needs its own evidence; a later assertion
        // cannot initialize the old SSA value.
        !matches!(
            func.dfg.value_ty(value).resolve_compound(func.ctx()),
            Some(CompoundType::Struct(_) | CompoundType::Array { .. } | CompoundType::Enum(_))
        ) || func.dfg.value_is_zero(value)
            || value_initialization(func, value, &FxHashMap::default(), &mut self.layout_cache)
                .defined(func.ctx())
    }

    fn try_rewrite_inst(
        &mut self,
        func: &mut Function,
        inst: InstId,
        facts: &AggregateValueFacts,
    ) -> bool {
        if func.dfg.downcast::<&data::EnumTag>(inst).is_some() {
            self.try_rewrite_enum_tag(func, inst)
        } else if func.dfg.downcast::<&data::EnumIsVariant>(inst).is_some() {
            self.try_rewrite_enum_is_variant(func, inst)
        } else if func
            .dfg
            .downcast::<&data::EnumAssertVariant>(inst)
            .is_some()
        {
            self.try_remove_enum_assert_variant(func, inst)
        } else if func.dfg.downcast::<&data::EnumExtract>(inst).is_some() {
            self.try_rewrite_enum_extract(func, inst)
        } else if func.dfg.downcast::<&data::ExtractValue>(inst).is_some() {
            self.try_rewrite_extract(func, inst)
        } else if func.dfg.downcast::<&data::InsertValue>(inst).is_some() {
            self.try_rewrite_insert(func, inst, facts)
        } else if func.dfg.downcast::<&data::AggMake>(inst).is_some() {
            self.try_rewrite_agg_make(func, inst)
        } else if func.dfg.downcast::<&control_flow::Phi>(inst).is_some() {
            self.try_rewrite_phi(func, inst)
        } else {
            false
        }
    }

    fn try_rewrite_enum_tag(&mut self, func: &mut Function, inst: InstId) -> bool {
        let Some(enum_tag) = func.dfg.downcast::<&data::EnumTag>(inst) else {
            return false;
        };
        let Some(result) = func.dfg.inst_result(inst) else {
            return false;
        };
        let Some(enum_make) = enum_make_of_value(func, *enum_tag.value()) else {
            return false;
        };
        let tag = func.dfg.make_imm_value(Immediate::EnumTag {
            enum_ty: enum_make.variant().enum_ty(),
            value: I256::from(u64::from(enum_make.variant().index())),
        });
        self.replace_with_alias(func, inst, result, tag);
        true
    }

    fn try_rewrite_enum_is_variant(&mut self, func: &mut Function, inst: InstId) -> bool {
        let Some(enum_is_variant) = func.dfg.downcast::<&data::EnumIsVariant>(inst) else {
            return false;
        };
        let Some(result) = func.dfg.inst_result(inst) else {
            return false;
        };
        let Some(enum_make) = enum_make_of_value(func, *enum_is_variant.value()) else {
            return false;
        };
        let folded = func
            .dfg
            .make_imm_value(*enum_make.variant() == *enum_is_variant.variant());
        self.replace_with_alias(func, inst, result, folded);
        true
    }

    /// Removes an assertion that an enum made of a variant is that variant,
    /// as `unwrap` makes of an `Option` it just built, once the assertion is
    /// the enum's only use, which kept the payload copied into it. The
    /// assertion also certifies the payload readable, which a later use of
    /// the enum may rely on, so it stays while the enum has another use.
    fn try_remove_enum_assert_variant(&mut self, func: &mut Function, inst: InstId) -> bool {
        let Some(assertion) = func.dfg.downcast::<&data::EnumAssertVariant>(inst) else {
            return false;
        };
        let value = *assertion.value();
        let Some(enum_make) = enum_make_of_value(func, value) else {
            return false;
        };
        if *enum_make.variant() != *assertion.variant() || func.dfg.users_num(value) != 1 {
            return false;
        }
        InstInserter::at_location(CursorLocation::At(inst)).remove_inst(func);
        true
    }

    fn try_rewrite_enum_extract(&mut self, func: &mut Function, inst: InstId) -> bool {
        let Some(enum_extract) = func.dfg.downcast::<&data::EnumExtract>(inst) else {
            return false;
        };
        let Some(result) = func.dfg.inst_result(inst) else {
            return false;
        };
        let Some(enum_make) = enum_make_of_value(func, *enum_extract.value()) else {
            return false;
        };
        if *enum_make.variant() != *enum_extract.variant() {
            return false;
        }
        let Some(field_idx) = shape::const_u32(&func.dfg, *enum_extract.field()) else {
            return false;
        };
        let Some(&payload) = enum_make.values().get(field_idx as usize) else {
            return false;
        };
        if func.dfg.value_ty(payload) != func.dfg.value_ty(result) {
            return false;
        }
        self.replace_with_alias(func, inst, result, payload);
        true
    }

    fn try_rewrite_extract(&mut self, func: &mut Function, inst: InstId) -> bool {
        let Some(extract) = func.dfg.downcast::<&data::ExtractValue>(inst) else {
            return false;
        };
        let extract = extract.clone();
        let Some(result) = func.dfg.inst_result(inst) else {
            return false;
        };
        if let Some(load) = func
            .dfg
            .value_inst(*extract.dest())
            .and_then(|load| func.dfg.downcast::<&data::ConstLoad>(load))
            .cloned()
        {
            return rewrite_extract_of_const_load(func, inst, &extract, *load.object(), result);
        }
        let Some(target_idx) = inst_const_index(func, *extract.idx()) else {
            return false;
        };

        match walk_insert_chain_for_field(func, *extract.dest(), target_idx) {
            AggregateFieldLookup::Found(found) => {
                if func.dfg.value_ty(found) != func.dfg.value_ty(result) {
                    return self.try_rewrite_extract_through_aggregate_bitcast(
                        func, inst, &extract, result, target_idx,
                    );
                }
                self.replace_with_alias(func, inst, result, found);
                true
            }
            AggregateFieldLookup::BaseNeedsExtract(base) if base != *extract.dest() => {
                let new_extract =
                    data::ExtractValue::new_unchecked(func.inst_set(), base, *extract.idx());
                func.dfg.replace_inst(inst, Box::new(new_extract));
                true
            }
            AggregateFieldLookup::Zero(field_ty) => {
                if field_ty != func.dfg.value_ty(result) {
                    return false;
                }
                let zero = func.dfg.make_zero_const(field_ty);
                self.replace_with_alias(func, inst, result, zero);
                true
            }
            AggregateFieldLookup::BaseNeedsExtract(_) | AggregateFieldLookup::Unknown => self
                .try_rewrite_extract_through_aggregate_bitcast(
                    func, inst, &extract, result, target_idx,
                ),
        }
    }

    fn try_rewrite_extract_through_aggregate_bitcast(
        &mut self,
        func: &mut Function,
        inst: InstId,
        extract: &data::ExtractValue,
        result: ValueId,
        target_idx: u32,
    ) -> bool {
        let dest = *extract.dest();
        let Some(bitcast_inst) = func.dfg.value_inst(dest) else {
            return false;
        };
        let Some(bitcast) = func.dfg.downcast::<&cast::Bitcast>(bitcast_inst).cloned() else {
            return false;
        };

        let source = *bitcast.from();
        let source_ty = func.dfg.value_ty(source);
        let dest_ty = func.dfg.value_ty(dest);
        if !shape::is_supported_aggregate_ty(func.ctx(), dest_ty) {
            return false;
        }

        let Some(target_slice) = shape::aggregate_slice_for_index(func.ctx(), dest_ty, target_idx)
        else {
            return false;
        };
        let Some(source_slice) = (if shape::is_supported_aggregate_ty(func.ctx(), source_ty) {
            self.layout_cache.compatible_bitcast_source_slice(
                func.ctx(),
                source_ty,
                dest_ty,
                target_slice,
            )
        } else if self
            .layout_cache
            .single_runtime_word_leaf(func.ctx(), dest_ty)
            .is_some()
        {
            Some(shape::AggregateSlice {
                ty: source_ty,
                first_leaf: 0,
                leaf_count: 1,
            })
        } else {
            None
        }) else {
            return false;
        };
        let Some(replacement) = AggregateValueReconstructor::new(&mut self.layout_cache)
            .rebuild_slice(
                func,
                inst,
                source,
                source_ty,
                source_slice,
                func.dfg.value_ty(result),
            )
        else {
            return false;
        };
        if func.dfg.value_ty(replacement) != func.dfg.value_ty(result) {
            return false;
        }
        self.replace_with_alias(func, inst, result, replacement);
        true
    }

    fn try_rewrite_insert(
        &mut self,
        func: &mut Function,
        inst: InstId,
        facts: &AggregateValueFacts,
    ) -> bool {
        let Some(insert) = func.dfg.downcast::<&data::InsertValue>(inst) else {
            return false;
        };
        let insert = insert.clone();
        let Some(result) = func.dfg.inst_result(inst) else {
            return false;
        };

        // AC5: insert identical field back into aggregate.
        if is_identical_field_reinsert(func, &insert) {
            if func.dfg.value_ty(*insert.dest()) != func.dfg.value_ty(result) {
                return false;
            }
            self.replace_with_alias(func, inst, result, *insert.dest());
            return true;
        }

        // AC3: overwrite collapse.
        if let Some(prev_inst) = func.dfg.value_inst(*insert.dest())
            && let Some(prev) = func.dfg.downcast::<&data::InsertValue>(prev_inst)
            && equivalent_indices(func, *insert.idx(), *prev.idx())
        {
            let rewritten = data::InsertValue::new_unchecked(
                func.inst_set(),
                *prev.dest(),
                *insert.idx(),
                *insert.value(),
            );
            func.dfg.replace_inst(inst, Box::new(rewritten));
            return true;
        }

        // A chain of inserts into `zero` or an `agg.make` is one `agg.make`.
        if is_fresh_chain_end(func, inst) && fold_fresh_insert(func, inst).is_some() {
            return true;
        }

        // AC6: full reconstruction reuse.
        if let Some(mut source) = facts.reconstructed[result] {
            while let Some(&replacement) = self.replacements.get(&source) {
                source = replacement;
            }
            if func.dfg.value_ty(source) != func.dfg.value_ty(result) {
                return false;
            }
            self.replace_with_alias(func, inst, result, source);
            return true;
        }

        false
    }

    /// AC6 for an `agg.make`: one that rebuilds an aggregate from its fields
    /// is that aggregate.
    fn try_rewrite_agg_make(&mut self, func: &mut Function, inst: InstId) -> bool {
        let Some(result) = func.dfg.inst_result(inst) else {
            return false;
        };
        let Some(source) = rebuilt_aggregate(func, result) else {
            return false;
        };
        self.replace_with_alias(func, inst, result, source);
        true
    }

    fn try_rewrite_phi(&mut self, func: &mut Function, inst: InstId) -> bool {
        self.try_rewrite_phi_of_extracts(func, inst)
            || self.try_rewrite_phi_of_inserts(func, inst)
            || self.try_rewrite_phi_of_agg_makes(func, inst)
    }

    /// A phi of `agg.make`s of one type is the `agg.make` of a phi per field.
    fn try_rewrite_phi_of_agg_makes(&mut self, func: &mut Function, inst: InstId) -> bool {
        let Some(phi) = func.dfg.downcast::<&control_flow::Phi>(inst).cloned() else {
            return false;
        };
        let Some(result) = func.dfg.inst_result(inst) else {
            return false;
        };
        let result_ty = func.dfg.value_ty(result);
        let mut incoming = SmallVec::<[_; 4]>::new();
        for &(value, pred) in phi.args() {
            let Some(make) = func
                .dfg
                .value_inst(value)
                .and_then(|make| func.dfg.downcast::<&data::AggMake>(make))
            else {
                return false;
            };
            if *make.ty() != result_ty {
                return false;
            }
            incoming.push((make.values().clone(), pred));
        }
        let Some((first, _)) = incoming.first() else {
            return false;
        };
        let field_tys: SmallVec<[Type; 4]> = first
            .iter()
            .map(|&value| func.dfg.value_ty(value))
            .collect();
        let block = func.layout.inst_block(inst);
        let fields: SmallVec<[ValueId; 4]> = field_tys
            .into_iter()
            .enumerate()
            .map(|(idx, ty)| {
                let args = incoming
                    .iter()
                    .map(|(values, pred)| (values[idx], *pred))
                    .collect();
                insert_phi_before(func, inst, ty, args)
            })
            .collect();
        let make = append_non_phi_after_phi_region(
            func,
            block,
            data::AggMake::new_unchecked(func.inst_set(), result_ty, fields),
            result_ty,
        );
        self.replace_with_alias(func, inst, result, make);
        true
    }

    fn try_rewrite_phi_of_extracts(&mut self, func: &mut Function, inst: InstId) -> bool {
        let Some(phi) = func.dfg.downcast::<&control_flow::Phi>(inst) else {
            return false;
        };
        let phi = phi.clone();
        let Some(result) = func.dfg.inst_result(inst) else {
            return false;
        };
        let Some((first_val, first_pred)) = phi.args().first().copied() else {
            return false;
        };
        let Some(first_extract_inst) = func.dfg.value_inst(first_val) else {
            return false;
        };
        let Some(first_extract) = func.dfg.downcast::<&data::ExtractValue>(first_extract_inst)
        else {
            return false;
        };
        let Some(idx) = inst_const_index(func, *first_extract.idx()) else {
            return false;
        };
        let idx_value = *first_extract.idx();
        let agg_ty = func.dfg.value_ty(*first_extract.dest());
        let res_ty = func.dfg.value_ty(result);

        let mut agg_args = smallvec![(*first_extract.dest(), first_pred)];
        for &(incoming, pred) in phi.args().iter().skip(1) {
            let Some(extract_inst) = func.dfg.value_inst(incoming) else {
                return false;
            };
            let Some(extract) = func.dfg.downcast::<&data::ExtractValue>(extract_inst) else {
                return false;
            };
            if inst_const_index(func, *extract.idx()) != Some(idx) {
                return false;
            }
            if func.dfg.value_ty(*extract.dest()) != agg_ty {
                return false;
            }
            if func.dfg.value_ty(incoming) != res_ty {
                return false;
            }
            agg_args.push((*extract.dest(), pred));
        }

        let block = func.layout.inst_block(inst);
        let agg_phi_value = insert_phi_before(func, inst, agg_ty, agg_args);
        let new_extract = append_non_phi_after_phi_region(
            func,
            block,
            data::ExtractValue::new_unchecked(func.inst_set(), agg_phi_value, idx_value),
            res_ty,
        );

        self.replace_with_alias(func, inst, result, new_extract);
        true
    }

    fn try_rewrite_phi_of_inserts(&mut self, func: &mut Function, inst: InstId) -> bool {
        let Some(phi) = func.dfg.downcast::<&control_flow::Phi>(inst) else {
            return false;
        };
        let phi = phi.clone();
        let Some(result) = func.dfg.inst_result(inst) else {
            return false;
        };
        let Some((first_val, first_pred)) = phi.args().first().copied() else {
            return false;
        };
        let Some(first_insert_inst) = func.dfg.value_inst(first_val) else {
            return false;
        };
        let Some(first_insert) = func.dfg.downcast::<&data::InsertValue>(first_insert_inst) else {
            return false;
        };
        if is_identical_field_reinsert(func, first_insert) {
            return false;
        }
        let Some(idx) = inst_const_index(func, *first_insert.idx()) else {
            return false;
        };
        let idx_value = *first_insert.idx();
        let base_ty = func.dfg.value_ty(*first_insert.dest());
        let payload_ty = func.dfg.value_ty(*first_insert.value());
        let result_ty = func.dfg.value_ty(result);

        let mut base_args = smallvec![(*first_insert.dest(), first_pred)];
        let mut payload_args = smallvec![(*first_insert.value(), first_pred)];

        for &(incoming, pred) in phi.args().iter().skip(1) {
            let Some(insert_inst) = func.dfg.value_inst(incoming) else {
                return false;
            };
            let Some(insert) = func.dfg.downcast::<&data::InsertValue>(insert_inst) else {
                return false;
            };
            if is_identical_field_reinsert(func, insert) {
                return false;
            }
            if inst_const_index(func, *insert.idx()) != Some(idx) {
                return false;
            }
            if func.dfg.value_ty(incoming) != result_ty
                || func.dfg.value_ty(*insert.dest()) != base_ty
                || func.dfg.value_ty(*insert.value()) != payload_ty
            {
                return false;
            }
            base_args.push((*insert.dest(), pred));
            payload_args.push((*insert.value(), pred));
        }

        let block = func.layout.inst_block(inst);
        let base_phi = insert_phi_before(func, inst, base_ty, base_args);
        let payload_phi = insert_phi_before(func, inst, payload_ty, payload_args);
        let new_insert = append_non_phi_after_phi_region(
            func,
            block,
            data::InsertValue::new_unchecked(func.inst_set(), base_phi, idx_value, payload_phi),
            result_ty,
        );

        self.replace_with_alias(func, inst, result, new_insert);
        true
    }
}
fn compute_enum_object_entry_facts(
    func: &Function,
    aliases: EnumAliasContext<'_>,
) -> SecondaryMap<BlockId, EnumFlowState> {
    let mut cfg = ControlFlowGraph::new();
    cfg.compute(func);
    let reachable = cfg.reachable_blocks();
    let mut order: Vec<_> = cfg.post_order().collect();
    order.reverse();
    let mut in_states = SecondaryMap::<BlockId, EnumFlowState>::default();
    let mut out_states = SecondaryMap::<BlockId, EnumFlowState>::default();
    let mut valid = SecondaryMap::<BlockId, bool>::default();
    loop {
        let mut changed = false;
        for &block in &order {
            if !reachable[block] {
                continue;
            }
            let next_in = if Some(block) == func.layout.entry_block() {
                EnumFlowState::default()
            } else {
                meet_enum_object_facts(
                    cfg.preds_of(block)
                        .copied()
                        .filter(|pred| reachable[*pred] && valid[*pred])
                        .map(|pred| edge_enum_object_facts(func, pred, block, &out_states[pred])),
                )
            };
            if next_in != in_states[block] {
                in_states[block] = next_in.clone();
                changed = true;
            }
            let mut state = next_in;
            for inst in func.layout.iter_inst(block) {
                transfer_enum_object_facts(func, inst, aliases, &mut state);
            }
            if !valid[block] || state != out_states[block] {
                out_states[block] = state;
                valid[block] = true;
                changed = true;
            }
        }
        if !changed {
            return in_states;
        }
    }
}
fn remove_dead_local_enum_writes(
    func: &mut Function,
    facts: &CombineObjectFacts,
    layout_cache: &mut shape::AggregateLayoutCache,
) -> bool {
    let local_roots = collect_local_object_roots(func);
    if local_roots.is_empty() {
        return false;
    }

    let local_tracked = facts
        .accesses
        .tracked_for_roots(func, &local_roots, layout_cache);
    let enum_aliases = facts.aliases();
    let mut cfg = ControlFlowGraph::new();
    cfg.compute(func);
    let reachable = cfg.reachable_blocks();
    let order: Vec<_> = cfg.post_order().collect();
    let mut in_states = SecondaryMap::<BlockId, LiveLeafMap>::new();
    let mut out_states = SecondaryMap::<BlockId, LiveLeafMap>::new();

    loop {
        let mut changed = false;
        for &block in &order {
            if !reachable[block] {
                continue;
            }

            let out = union_live_leaf_maps(
                cfg.succs_of(block)
                    .copied()
                    .filter(|succ| reachable[*succ])
                    .map(|succ| in_states[succ].clone()),
            );
            if out != out_states[block] {
                out_states[block] = out.clone();
                changed = true;
            }

            let mut live = out;
            for inst in func
                .layout
                .iter_inst(block)
                .collect::<Vec<_>>()
                .into_iter()
                .rev()
            {
                if func.layout.is_inst_inserted(inst) {
                    transfer_backward_effects(
                        func,
                        &local_tracked,
                        &facts.accesses,
                        &facts.effects[&inst],
                        &mut live,
                    );
                }
            }

            if live != in_states[block] {
                in_states[block] = live;
                changed = true;
            }
        }

        if !changed {
            break;
        }
    }

    let mut changed = false;
    for &block in &order {
        if !reachable[block] {
            continue;
        }

        let mut live = out_states[block].clone();
        for inst in func
            .layout
            .iter_inst(block)
            .collect::<Vec<_>>()
            .into_iter()
            .rev()
        {
            if !func.layout.is_inst_inserted(inst) {
                continue;
            }
            let removed =
                try_remove_dead_local_enum_write(func, inst, &local_roots, enum_aliases, &live);
            changed |= removed;
            if !removed {
                transfer_backward_effects(
                    func,
                    &local_tracked,
                    &facts.accesses,
                    &facts.effects[&inst],
                    &mut live,
                );
            }
        }
    }

    changed
}
fn collect_local_object_roots(func: &Function) -> FxHashSet<ValueId> {
    let mut local_roots = FxHashSet::default();

    for block in func.layout.iter_block() {
        for inst in func.layout.iter_inst(block) {
            let Some(_) = func.dfg.downcast::<&data::ObjAlloc>(inst) else {
                continue;
            };
            let Some(result) = func.dfg.inst_result(inst) else {
                continue;
            };
            if objref_element_ty(func.ctx(), func.dfg.value_ty(result)).is_none() {
                continue;
            }
            if object_root_stays_local(func, result) {
                local_roots.insert(result);
            }
        }
    }

    local_roots
}
fn object_root_stays_local(func: &Function, root: ValueId) -> bool {
    let local_object_args = FxHashMap::default();
    object_locality::object_root_stays_local(func, root, &local_object_args, false)
}
fn try_remove_dead_local_enum_write(
    func: &mut Function,
    inst: InstId,
    local_roots: &FxHashSet<ValueId>,
    enum_aliases: EnumAliasContext<'_>,
    live: &LiveLeafMap,
) -> bool {
    if let Some(obj_store) = func.dfg.downcast::<&data::ObjStore>(inst)
        && let Some((object, variant, field)) = enum_field_of_value(func, *obj_store.object())
        && let Some(base_slice) = enum_aliases.exact_local(func, local_roots, object)
        && let Some(field_slice) =
            enum_variant_field_object_slice(func.ctx(), base_slice.slice(), variant, field)
        && !slice_has_live_leaf(live, field_slice)
    {
        InstInserter::at_location(CursorLocation::At(inst)).remove_inst(func);
        return true;
    }

    if let Some(enum_set_tag) = func.dfg.downcast::<&data::EnumSetTag>(inst)
        && let Some(tag_slice) = enum_aliases
            .exact_local(func, local_roots, *enum_set_tag.object())
            .and_then(|slice| enum_tag_object_slice(func.ctx(), slice.slice()))
        && !slice_has_live_leaf(live, tag_slice)
    {
        InstInserter::at_location(CursorLocation::At(inst)).remove_inst(func);
        return true;
    }

    if let Some(enum_write_variant) = func.dfg.downcast::<&data::EnumWriteVariant>(inst)
        && let Some(base_slice) =
            enum_aliases.exact_local(func, local_roots, *enum_write_variant.object())
        && !enum_write_variant_slices(func.ctx(), base_slice.slice(), enum_write_variant)
            .into_iter()
            .any(|slice| slice_has_live_leaf(live, slice))
    {
        InstInserter::at_location(CursorLocation::At(inst)).remove_inst(func);
        return true;
    }

    false
}
fn enum_field_of_value(func: &Function, value: ValueId) -> Option<(ValueId, EnumVariantRef, u32)> {
    let enum_proj = enum_proj_of_value(func, value)?;
    Some((
        *enum_proj.object(),
        *enum_proj.variant(),
        inst_const_index(func, *enum_proj.field())?,
    ))
}
fn meet_enum_object_facts(states: impl Iterator<Item = EnumFlowState>) -> EnumFlowState {
    let mut states = states;
    let Some(mut out) = states.next() else {
        return EnumFlowState::default();
    };

    for state in states {
        out.observations
            .retain(|value, object| state.observations.get(value) == Some(object));
        out.facts.retain(|object, fact| {
            let Some(other) = state.facts.get(object) else {
                return false;
            };
            let Some(merged) = meet_known_enum_object_state(fact, other) else {
                return false;
            };
            *fact = merged;
            true
        });
    }

    out
}

fn meet_known_enum_object_state(
    lhs: &KnownEnumObjectState,
    rhs: &KnownEnumObjectState,
) -> Option<KnownEnumObjectState> {
    if lhs.variant != rhs.variant || lhs.payloads.len() != rhs.payloads.len() {
        return None;
    }

    let payloads = lhs
        .payloads
        .iter()
        .zip(rhs.payloads.iter())
        .map(|(lhs, rhs)| (*lhs == *rhs).then_some(*lhs).flatten())
        .collect();
    Some(KnownEnumObjectState {
        variant: lhs.variant,
        payloads,
    })
}

fn edge_enum_object_facts(
    func: &Function,
    pred: BlockId,
    succ: BlockId,
    out_state: &EnumFlowState,
) -> EnumFlowState {
    let mut edge_state = out_state.clone();
    let Some(term) = func.layout.last_inst_of(pred) else {
        return edge_state;
    };

    if let Some(br_table) = func.dfg.downcast::<&control_flow::BrTable>(term)
        && let Some((object, variant)) =
            br_table_edge_variant(func, br_table, succ, &out_state.observations)
    {
        update_known_enum_variant_fact(func, &mut edge_state.facts, object, variant);
        return edge_state;
    }

    edge_state
}

fn br_table_edge_variant(
    func: &Function,
    br_table: &control_flow::BrTable,
    succ: BlockId,
    observations: &FxHashMap<ValueId, ExactEnumSlice>,
) -> Option<(ExactEnumSlice, EnumVariantRef)> {
    let object = *observations.get(br_table.scrutinee())?;
    let Type::EnumTag(enum_ty) = func.dfg.value_ty(*br_table.scrutinee()) else {
        return None;
    };

    let mut matched = SmallVec::<[EnumVariantRef; 2]>::new();
    for &(case_value, dest) in br_table.table() {
        if dest != succ {
            continue;
        }
        let variant = enum_variant_for_tag_value(func, enum_ty, case_value)?;
        if !matched.contains(&variant) {
            matched.push(variant);
        }
    }
    if *br_table.default() == Some(succ) {
        for variant in remaining_br_table_variants(func, enum_ty, br_table)? {
            if !matched.contains(&variant) {
                matched.push(variant);
            }
        }
    }
    (matched.len() == 1).then(|| (object, matched[0]))
}

fn remaining_br_table_variants(
    func: &Function,
    enum_ty: sonatina_ir::types::CompoundTypeRef,
    br_table: &control_flow::BrTable,
) -> Option<SmallVec<[EnumVariantRef; 2]>> {
    let variant_count = enum_variant_count(func.ctx(), enum_ty)?;
    let mut covered = FxHashMap::<EnumVariantRef, ()>::default();
    for &(case_value, _) in br_table.table() {
        covered.insert(enum_variant_for_tag_value(func, enum_ty, case_value)?, ());
    }

    let mut remaining = SmallVec::new();
    for idx in 0..variant_count {
        let variant = EnumVariantRef::new(
            enum_ty,
            u32::try_from(idx).expect("enum variant index overflow"),
        );
        if !covered.contains_key(&variant) {
            remaining.push(variant);
        }
    }
    Some(remaining)
}

fn enum_variant_for_tag_value(
    func: &Function,
    enum_ty: sonatina_ir::types::CompoundTypeRef,
    value: ValueId,
) -> Option<EnumVariantRef> {
    let imm = func.dfg.value_imm(value)?;
    let idx = imm.to_nonnegative_usize()?;
    let variant_count = enum_variant_count(func.ctx(), enum_ty)?;
    (idx < variant_count).then_some(EnumVariantRef::new(
        enum_ty,
        u32::try_from(idx).expect("enum variant index overflow"),
    ))
}

fn transfer_enum_object_facts(
    func: &Function,
    inst: InstId,
    aliases: EnumAliasContext<'_>,
    state: &mut EnumFlowState,
) {
    let effects = &aliases.effects[&inst];
    let tag = func.dfg.downcast::<&data::EnumSetTag>(inst);
    let write = func.dfg.downcast::<&data::EnumWriteVariant>(inst);
    let store = func.dfg.downcast::<&data::ObjStore>(inst);
    let field_store = store.and_then(|store| {
        let (object, variant, field) = enum_field_of_value(func, *store.object())?;
        Some((
            aliases.exact_enum(func, object)?,
            variant,
            field,
            *store.value(),
        ))
    });
    let target = tag
        .and_then(|tag| aliases.exact_enum(func, *tag.object()))
        .or_else(|| write.and_then(|write| aliases.exact_enum(func, *write.object())))
        .or_else(|| field_store.map(|(object, ..)| object));
    let preserved = target.and_then(|target| {
        state
            .facts
            .get(&target)
            .cloned()
            .map(|facts| (target, facts))
    });
    state.facts.retain(|object, _| {
        !effects
            .writes
            .iter()
            .chain(&effects.unreadable)
            .any(|&write| aliases.accesses.may_overlap(write, object.slice()))
    });
    state.observations.retain(|_, object| {
        let tag = enum_tag_object_slice(func.ctx(), object.slice()).expect("enum has a tag");
        !effects
            .writes
            .iter()
            .any(|&write| aliases.accesses.may_overlap(write, tag))
            && !effects
                .unreadable
                .iter()
                .any(|&write| aliases.accesses.may_overlap(write, object.slice()))
    });
    if let Some((object, facts)) = preserved {
        state.facts.insert(object, facts);
    }
    // A whole-object store of a constructed enum supplies the same tag and
    // payload facts as enum.write_variant. Record them after invalidation so
    // a replacement cannot inherit fields from the previous value.
    if let Some(store) = store
        && let Some(def) = func.dfg.value_inst(*store.value())
        && let Some(make) = func.dfg.downcast::<&data::EnumMake>(def)
        && let Some(object) = aliases.exact_enum(func, *store.object())
    {
        update_enum_write_variant_fact(&mut state.facts, object, *make.variant(), make.values());
    }
    if let Some(assertion) = func.dfg.downcast::<&data::EnumAssertVariantRef>(inst)
        && let Some(object) = aliases.exact_enum(func, *assertion.object())
    {
        update_known_enum_variant_fact(func, &mut state.facts, object, *assertion.variant());
    } else if let Some(tag) = tag
        && let Some(object) = target
    {
        update_known_enum_variant_fact(func, &mut state.facts, object, *tag.variant());
    } else if let Some(write) = write
        && let Some(object) = target
    {
        update_enum_write_variant_fact(&mut state.facts, object, *write.variant(), write.values());
    } else if let Some((object, variant, field, value)) = field_store {
        update_enum_store_fact(&mut state.facts, object, variant, field, value);
    } else if let Some(tag) = func.dfg.downcast::<&data::EnumGetTag>(inst)
        && let Some(object) = aliases.exact_enum(func, *tag.object())
        && let Some(result) = func.dfg.inst_result(inst)
    {
        state.observations.insert(result, object);
    }
}

fn update_known_enum_variant_fact(
    func: &Function,
    enum_facts: &mut EnumObjectFacts,
    object: ExactEnumSlice,
    variant: EnumVariantRef,
) {
    let payloads = enum_facts
        .get(&object)
        .filter(|state| state.variant == variant)
        .map(|state| state.payloads.clone())
        .unwrap_or_else(|| unknown_variant_payloads(func, variant));
    enum_facts.insert(object, KnownEnumObjectState { variant, payloads });
}

fn update_enum_write_variant_fact(
    enum_facts: &mut EnumObjectFacts,
    object: ExactEnumSlice,
    variant: EnumVariantRef,
    values: &[ValueId],
) {
    enum_facts.insert(
        object,
        KnownEnumObjectState {
            variant,
            payloads: values.iter().copied().map(Some).collect(),
        },
    );
}

fn update_enum_store_fact(
    enum_facts: &mut EnumObjectFacts,
    object: ExactEnumSlice,
    variant: EnumVariantRef,
    field_idx: u32,
    value: ValueId,
) {
    let Some(state) = enum_facts.get_mut(&object) else {
        return;
    };
    if state.variant != variant {
        return;
    }
    let Some(field) = usize::try_from(field_idx).ok() else {
        return;
    };
    if let Some(slot) = state.payloads.get_mut(field) {
        *slot = Some(value);
    }
}

fn enum_payload_value(
    enum_facts: &EnumObjectFacts,
    object: ExactEnumSlice,
    variant: EnumVariantRef,
    field_idx: u32,
) -> Option<ValueId> {
    let field = usize::try_from(field_idx).ok()?;
    enum_facts
        .get(&object)
        .filter(|state| state.variant == variant)?
        .payloads
        .get(field)
        .copied()
        .flatten()
}

fn unknown_variant_payloads(
    func: &Function,
    variant: EnumVariantRef,
) -> SmallVec<[Option<ValueId>; 2]> {
    let field_count = func
        .ctx()
        .with_ty_store(|store| {
            store
                .enum_variant_data(variant)
                .map(|data| data.fields.len())
        })
        .unwrap_or(0);
    let mut payloads = SmallVec::new();
    payloads.resize(field_count, None);
    payloads
}

fn remove_dead_overwritten_enum_write(
    func: &mut Function,
    pending: &mut PendingEnumWrites,
    object: ExactEnumSlice,
    next: InstId,
    aliases: EnumAliasContext<'_>,
) -> bool {
    let Some(previous) = pending.remove(&object) else {
        return false;
    };
    if !func.layout.is_inst_inserted(previous) {
        return false;
    }
    let previous_effects = &aliases.effects[&previous];
    let next_effects = &aliases.effects[&next];
    if previous_effects.overwrites.is_empty()
        || !previous_effects.overwrites.iter().all(|&old| {
            let slice = aliases.accesses.write_slice(old);
            next_effects
                .overwrites
                .iter()
                .any(|&new| aliases.accesses.write_covers(new, slice))
        })
    {
        return false;
    }
    InstInserter::at_location(CursorLocation::At(previous)).remove_inst(func);
    true
}

fn is_enum_compound_ty(ctx: &sonatina_ir::module::ModuleCtx, ty: Type) -> bool {
    let Type::Compound(ty) = ty else {
        return false;
    };
    ctx.with_ty_store(|store| {
        matches!(
            store.resolve_compound(ty),
            sonatina_ir::types::CompoundType::Enum(_)
        )
    })
}

fn enum_variant_count(
    ctx: &sonatina_ir::module::ModuleCtx,
    enum_ty: sonatina_ir::types::CompoundTypeRef,
) -> Option<usize> {
    ctx.with_ty_store(|store| store.enum_data(enum_ty).map(|data| data.variants.len()))
}

fn enum_proj_of_value(func: &Function, value: ValueId) -> Option<data::EnumProj> {
    let inst = func.dfg.value_inst(value)?;
    func.dfg.downcast::<&data::EnumProj>(inst).cloned()
}

/// A phi of `args` just before `at`, the phi being rewritten, or zero if every argument is.
/// The phis one rewrite makes stay in the order they are made, so a split, nested ones included,
/// is in field order wherever and in whatever order it happens; a block's phi order is its entry
/// stack order.
fn insert_phi_before(
    func: &mut Function,
    at: InstId,
    ty: Type,
    args: control_flow::PhiArgs,
) -> ValueId {
    if !args.is_empty() && args.iter().all(|&(arg, _)| func.dfg.value_is_zero(arg)) {
        return func.dfg.make_zero_const(ty);
    }
    let phi = control_flow::Phi::new_unchecked(func.inst_set(), args);
    let loc = func.layout.prev_inst_of(at).map_or(
        CursorLocation::BlockTop(func.layout.inst_block(at)),
        CursorLocation::At,
    );
    let mut cursor = InstInserter::at_location(loc);
    let inst = cursor.insert_inst_data(func, phi);
    let value = func.dfg.make_value(Value::Inst {
        inst,
        result_idx: 0,
        ty,
    });
    cursor.attach_result(func, inst, value);
    value
}

fn append_non_phi_after_phi_region<I: sonatina_ir::Inst>(
    func: &mut Function,
    block: BlockId,
    inst_data: I,
    ty: Type,
) -> ValueId {
    let mut last_phi = None;
    for inst in func.layout.iter_inst(block) {
        if func.dfg.is_phi(inst) {
            last_phi = Some(inst);
            continue;
        }
        break;
    }

    let mut cursor = if let Some(last_phi) = last_phi {
        InstInserter::at_location(CursorLocation::At(last_phi))
    } else {
        InstInserter::at_location(CursorLocation::BlockTop(block))
    };
    let inst = cursor.insert_inst_data(func, inst_data);
    let value = func.dfg.make_value(Value::Inst {
        inst,
        result_idx: 0,
        ty,
    });
    cursor.attach_result(func, inst, value);
    value
}

/// A field of loaded const data is a load of that field's data.
fn rewrite_extract_of_const_load(
    func: &mut Function,
    inst: InstId,
    extract: &data::ExtractValue,
    source: ValueId,
    result: ValueId,
) -> bool {
    let field_ref_ty = func.dfg.value_ty(result).to_const_ref(func.ctx());
    let field = if matches!(
        func.dfg
            .value_ty(*extract.dest())
            .resolve_compound(func.ctx()),
        Some(CompoundType::Array { .. })
    ) {
        insert_before_inst(
            func,
            inst,
            data::ConstIndex::new_unchecked(func.inst_set(), source, *extract.idx()),
            field_ref_ty,
        )
    } else {
        insert_before_inst(
            func,
            inst,
            data::ConstProj::new_unchecked(func.inst_set(), smallvec![source, *extract.idx()]),
            field_ref_ty,
        )
    };
    let load = data::ConstLoad::new_unchecked(func.inst_set(), field);
    func.dfg.replace_inst(inst, Box::new(load));
    true
}

fn insert_before_inst<I: sonatina_ir::Inst>(
    func: &mut Function,
    inst: InstId,
    inst_data: I,
    ty: Type,
) -> ValueId {
    let loc = func.layout.prev_inst_of(inst).map_or(
        CursorLocation::BlockTop(func.layout.inst_block(inst)),
        CursorLocation::At,
    );
    let mut cursor = InstInserter::at_location(loc);
    let new_inst = cursor.insert_inst_data_from(func, inst, inst_data);
    let value = func.dfg.make_value(Value::Inst {
        inst: new_inst,
        result_idx: 0,
        ty,
    });
    cursor.attach_result(func, new_inst, value);
    value
}

fn enum_make_of_value(func: &Function, value: ValueId) -> Option<data::EnumMake> {
    let inst = func.dfg.value_inst(value)?;
    func.dfg.downcast::<&data::EnumMake>(inst).cloned()
}

/// The aggregate the `agg.make` `value` rebuilds: `s`, when each operand
/// `i` is field `i` of `s`, read with `extract_value` or rebuilt the same way.
fn rebuilt_aggregate(func: &Function, value: ValueId) -> Option<ValueId> {
    let make = func
        .dfg
        .downcast::<&data::AggMake>(func.dfg.value_inst(value)?)?;
    let mut source = None;
    for (idx, &field) in (0..).zip(make.values()) {
        let field = rebuilt_aggregate(func, field).unwrap_or(field);
        let extract = func
            .dfg
            .downcast::<&data::ExtractValue>(func.dfg.value_inst(field)?)?;
        if inst_const_index(func, *extract.idx()) != Some(idx)
            || *source.get_or_insert(*extract.dest()) != *extract.dest()
        {
            return None;
        }
    }
    source.filter(|&source| func.dfg.value_ty(source) == func.dfg.value_ty(value))
}

fn inst_const_index(func: &Function, v: ValueId) -> Option<u32> {
    shape::const_u32(&func.dfg, v)
}

fn equivalent_indices(func: &Function, lhs: ValueId, rhs: ValueId) -> bool {
    lhs == rhs
        || matches!(
            (inst_const_index(func, lhs), inst_const_index(func, rhs)),
            (Some(lhs), Some(rhs)) if lhs == rhs
        )
}

fn is_identical_field_reinsert(func: &Function, insert: &data::InsertValue) -> bool {
    let Some(idx) = inst_const_index(func, *insert.idx()) else {
        return false;
    };

    matches!(
        walk_insert_chain_for_field(func, *insert.dest(), idx),
        AggregateFieldLookup::Found(found) if found == *insert.value()
    ) || func
        .dfg
        .value_inst(*insert.value())
        .is_some_and(|src_inst| {
            func.dfg
                .downcast::<&data::ExtractValue>(src_inst)
                .is_some_and(|extract| {
                    *extract.dest() == *insert.dest()
                        && inst_const_index(func, *extract.idx()) == Some(idx)
                })
        })
}

fn walk_insert_chain_for_field(
    func: &Function,
    aggregate: ValueId,
    target_idx: u32,
) -> AggregateFieldLookup {
    if func.dfg.value_is_zero(aggregate) {
        let agg_ty = func.dfg.value_ty(aggregate);
        if let Some(field_ty) = shape::aggregate_child_ty(func.ctx(), agg_ty, target_idx) {
            return AggregateFieldLookup::Zero(field_ty);
        }
        return AggregateFieldLookup::Unknown;
    }

    let Some(def_inst) = func.dfg.value_inst(aggregate) else {
        return AggregateFieldLookup::BaseNeedsExtract(aggregate);
    };
    if let Some(make) = func.dfg.downcast::<&data::AggMake>(def_inst) {
        return make
            .values()
            .get(target_idx as usize)
            .map_or(AggregateFieldLookup::Unknown, |&field| {
                AggregateFieldLookup::Found(field)
            });
    }
    let Some(insert) = func.dfg.downcast::<&data::InsertValue>(def_inst) else {
        return AggregateFieldLookup::BaseNeedsExtract(aggregate);
    };
    let Some(insert_idx) = inst_const_index(func, *insert.idx()) else {
        return AggregateFieldLookup::Unknown;
    };
    if insert_idx == target_idx {
        return AggregateFieldLookup::Found(*insert.value());
    }
    walk_insert_chain_for_field(func, *insert.dest(), target_idx)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_support::{dump_func, lookup_func, parse_test_module};
    use sonatina_ir::inst::control_flow;

    #[test]
    fn combine_loads_fields_of_const_loads() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @rec = { i8, [i256; 2] };

global private const @rec $rec = {7, [100, 200]};

func private %f(v0.i256) -> i256 {
block0:
    v1.constref<@rec> = const.ref $rec;
    v2.@rec = const.load v1;
    v3.[i256; 2] = extract_value v2 1.i8;
    v4.i256 = extract_value v3 v0;
    return v4;
}
"#,
        );
        let func_ref = lookup_func(&module, "f");
        module.func_store.modify(func_ref, |func| {
            AggregateCombine::default().run(func);
        });

        let dumped = dump_func(&module, func_ref);
        assert!(!dumped.contains("extract_value"), "{dumped}");
        assert!(dumped.contains("const.proj v1 1.i8"), "{dumped}");
        assert!(dumped.contains("const.index"), "{dumped}");
        assert!(dumped.contains("v4.i256 = const.load"), "{dumped}");
    }

    #[test]
    fn combine_rewrites_extracts_through_compatible_aggregate_bitcasts() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @inner = { i256 };
type @pair = { i256, i256 };
type @nested = { @inner, i256 };

func private %f(v0.@pair) -> i256 {
block0:
    v1.@nested = bitcast v0 @nested;
    v2.@inner = extract_value v1 0.i8;
    v3.i256 = extract_value v2 0.i8;
    return v3;
}
"#,
        );
        let func_ref = lookup_func(&module, "f");
        module.func_store.modify(func_ref, |func| {
            AggregateCombine::default().run(func);
        });

        module.func_store.view(func_ref, |func| {
            let mut extract_count = 0;
            for block in func.layout.iter_block() {
                for inst in func.layout.iter_inst(block) {
                    let Some(extract) = func.dfg.downcast::<&data::ExtractValue>(inst) else {
                        continue;
                    };
                    extract_count += 1;

                    if let Some(dest_inst) = func.dfg.value_inst(*extract.dest())
                        && let Some(bitcast) = func.dfg.downcast::<&cast::Bitcast>(dest_inst)
                    {
                        let from_ty = func.dfg.value_ty(*bitcast.from());
                        let to_ty = func.dfg.value_ty(*extract.dest());
                        assert!(
                            !shape::is_supported_aggregate_ty(func.ctx(), from_ty)
                                || !shape::is_supported_aggregate_ty(func.ctx(), to_ty),
                            "compatible aggregate bitcast should not remain directly under extract"
                        );
                    }
                }
            }
            assert_eq!(
                extract_count, 1,
                "bitcasted nested extract chain should collapse"
            );
        });
    }

    #[test]
    fn combine_rewrites_extracts_through_compatible_aggregate_bitcasts_with_zero_sized_fields() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @src = { unit, i256, i256 };
type @dst = { i256, i256 };

func private %f(v0.@src) -> i256 {
block0:
    v1.@dst = bitcast v0 @dst;
    v2.i256 = extract_value v1 1.i8;
    return v2;
}
"#,
        );
        let func_ref = lookup_func(&module, "f");
        module.func_store.modify(func_ref, |func| {
            assert!(AggregateCombine::default().run(func));
        });

        module.func_store.view(func_ref, |func| {
            let ret_inst = func
                .layout
                .last_inst_of(func.layout.entry_block().unwrap())
                .unwrap();
            let ret = func
                .dfg
                .downcast::<&control_flow::Return>(ret_inst)
                .unwrap();
            let returned = *ret.args().first().expect("return value");
            let extract_inst = func.dfg.value_inst(returned).expect("extract result");
            let extract = func
                .dfg
                .downcast::<&data::ExtractValue>(extract_inst)
                .unwrap();

            assert_eq!(*extract.dest(), func.arg_values[0]);
            assert_eq!(shape::const_u32(&func.dfg, *extract.idx()), Some(2));
        });
    }

    #[test]
    fn combine_folds_enum_value_queries_from_enum_make() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @OptionI256 = enum {
    #None,
    #Some(i256),
};

func private %f(v0.i256) -> i256 {
block0:
    v1.@OptionI256 = enum.make @OptionI256 #Some (v0);
    v2.enumtag(@OptionI256) = enum.tag v1;
    v3.i1 = enum.is_variant v1 #Some;
    v4.i256 = enum.extract v1 #Some 0.i8;
    br v3 block1 block2;

block1:
    return v4;

block2:
    return 0.i256;
}
"#,
        );
        let func_ref = lookup_func(&module, "f");
        module.func_store.modify(func_ref, |func| {
            AggregateCombine::default().run(func);
        });

        module.func_store.view(func_ref, |func| {
            for block in func.layout.iter_block() {
                for inst in func.layout.iter_inst(block) {
                    assert!(
                        func.dfg.downcast::<&data::EnumTag>(inst).is_none()
                            && func.dfg.downcast::<&data::EnumIsVariant>(inst).is_none()
                            && func.dfg.downcast::<&data::EnumExtract>(inst).is_none(),
                        "enum value query should fold away",
                    );
                }
            }
        });
    }

    #[test]
    fn combine_folds_enum_get_tag_after_write_variant() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @OptionI256 = enum {
    #None,
    #Some(i256),
};

func private %f(v0.i256) -> enumtag(@OptionI256) {
block0:
    v1.objref<@OptionI256> = obj.alloc @OptionI256;
    enum.write_variant v1 #Some (v0);
    v2.enumtag(@OptionI256) = enum.get_tag v1;
    return v2;
}
"#,
        );
        let func_ref = lookup_func(&module, "f");
        module.func_store.modify(func_ref, |func| {
            assert!(AggregateCombine::default().run(func));
        });

        let dumped = dump_func(&module, func_ref);
        assert!(
            !dumped.contains("enum.get_tag"),
            "known enum tag reads should fold away:\n{dumped}"
        );
        assert!(
            dumped.contains("return 1.enumtag(@OptionI256);"),
            "tag read should fold to the written variant:\n{dumped}"
        );
    }

    #[test]
    fn combine_tracks_stored_enum_payload_across_a_loop() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @Digits = enum {
    #Pair(i256, i256),
    #Single(i256),
};

func private %f(v0.i256, v1.i256, v2.i1) -> i256 {
block0:
    v3.objref<@Digits> = obj.alloc @Digits;
    v4.@Digits = enum.make @Digits #Pair (v0, v1);
    obj.store v3 v4;
    jump block1;

block1:
    br v2 block1 block2;

block2:
    v5.objref<@Digits> = enum.assert_variant_ref v3 #Pair;
    v6.objref<i256> = enum.proj v5 #Pair 1.i8;
    v7.i256 = obj.load v6;
    return v7;
}
"#,
        );
        let func_ref = lookup_func(&module, "f");
        module.func_store.modify(func_ref, |func| {
            AggregateCombine::default().run(func);
        });
        let dumped = dump_func(&module, func_ref);
        assert!(dumped.contains("return v1;"), "{dumped}");
        assert!(!dumped.contains("obj.load"), "{dumped}");
    }

    #[test]
    fn combine_meets_whole_enum_stores_by_field() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @Pair = enum {
    #Both(i256, i256),
};

func private %f(v0.i256, v1.i256, v2.i1) -> i256 {
block0:
    v3.objref<@Pair> = obj.alloc @Pair;
    v4.@Pair = enum.make @Pair #Both (v0, v1);
    obj.store v3 v4;
    br v2 block1 block2;

block1:
    v5.@Pair = enum.make @Pair #Both (v0, 42.i256);
    obj.store v3 v5;
    jump block2;

block2:
    v6.objref<@Pair> = enum.assert_variant_ref v3 #Both;
    v7.objref<i256> = enum.proj v6 #Both 0.i8;
    v8.i256 = obj.load v7;
    v9.objref<i256> = enum.proj v6 #Both 1.i8;
    v10.i256 = obj.load v9;
    v11.i256 = add v8 v10;
    return v11;
}
"#,
        );
        let func_ref = lookup_func(&module, "f");
        module.func_store.modify(func_ref, |func| {
            AggregateCombine::default().run(func);
        });
        let dumped = dump_func(&module, func_ref);
        assert!(dumped.contains("add v0 "), "{dumped}");
        assert_eq!(dumped.matches("obj.load").count(), 1, "{dumped}");
    }

    #[test]
    fn combine_replaces_nested_enum_without_losing_sibling() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @Inner = enum {
    #A(i256),
    #B(i256),
};

type @Outer = enum {
    #Wrap(@Inner, i256),
};

func private %f(v0.i256, v1.i256) -> i256 {
block0:
    v2.objref<@Outer> = obj.alloc @Outer;
    v3.@Inner = enum.make @Inner #A (1.i256);
    v4.@Outer = enum.make @Outer #Wrap (v3, v0);
    obj.store v2 v4;
    v5.objref<@Outer> = enum.assert_variant_ref v2 #Wrap;
    v6.objref<@Inner> = enum.proj v5 #Wrap 0.i8;
    v7.@Inner = enum.make @Inner #B (v1);
    obj.store v6 v7;
    v8.objref<@Inner> = enum.assert_variant_ref v6 #B;
    v9.objref<i256> = enum.proj v8 #B 0.i8;
    v10.i256 = obj.load v9;
    v11.objref<i256> = enum.proj v5 #Wrap 1.i8;
    v12.i256 = obj.load v11;
    v13.i256 = add v10 v12;
    return v13;
}
"#,
        );
        let func_ref = lookup_func(&module, "f");
        module.func_store.modify(func_ref, |func| {
            AggregateCombine::default().run(func);
        });
        let dumped = dump_func(&module, func_ref);
        assert!(dumped.contains("add v1 v0;"), "{dumped}");
    }

    #[test]
    fn combine_forgets_stored_payload_after_opaque_overwrite() {
        // Both the field and its enclosing object overlap the known payload.
        for overwrite in ["obj.store v4 v1;", "obj.store v3 v2;"] {
            let module = parse_test_module(
                &r#"
target = "evm-ethereum-osaka"

type @OptionI256 = enum {
    #None,
    #Some(i256),
};
type @Wrapper = { @OptionI256 };

func private %f(v0.i256, v1.@OptionI256, v2.@Wrapper) -> i256 {
block0:
    v3.objref<@Wrapper> = obj.alloc @Wrapper;
    v4.objref<@OptionI256> = obj.proj v3 0.i8;
    v5.@OptionI256 = enum.make @OptionI256 #Some (v0);
    obj.store v4 v5;
    OVERWRITE
    v6.objref<@OptionI256> = enum.assert_variant_ref v4 #Some;
    v7.objref<i256> = enum.proj v6 #Some 0.i8;
    v8.i256 = obj.load v7;
    return v8;
}
"#
                .replace("OVERWRITE", overwrite),
            );
            let func_ref = lookup_func(&module, "f");
            module.func_store.modify(func_ref, |func| {
                AggregateCombine::default().run(func);
            });
            let dumped = dump_func(&module, func_ref);
            assert!(dumped.contains("obj.load"), "{overwrite}\n{dumped}");
            assert!(!dumped.contains("return v0;"), "{overwrite}\n{dumped}");
        }
    }

    #[test]
    fn combine_folds_enum_proj_load_after_write_variant() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @OptionI256 = enum {
    #None,
    #Some(i256),
};

func private %f(v0.i256) -> i256 {
block0:
    v1.objref<@OptionI256> = obj.alloc @OptionI256;
    enum.write_variant v1 #Some (v0);
    v2.objref<@OptionI256> = enum.assert_variant_ref v1 #Some;
    v3.objref<i256> = enum.proj v2 #Some 0.i8;
    v4.i256 = obj.load v3;
    return v4;
}
"#,
        );
        let func_ref = lookup_func(&module, "f");
        module.func_store.modify(func_ref, |func| {
            assert!(AggregateCombine::default().run(func));
        });

        let dumped = dump_func(&module, func_ref);
        assert!(
            !dumped.contains("obj.load"),
            "known enum payload load should fold away:\n{dumped}"
        );
        assert!(
            dumped.contains("return v0;"),
            "payload load should fold to the written scalar:\n{dumped}"
        );
    }

    #[test]
    fn combine_merges_zero_insert_bases_without_a_phi() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @pair = { i256, i256 };

func private %f(v0.i1, v1.i256, v2.i256) -> @pair {
block0:
    br v0 block1 block2;
block1:
    v3.@pair = agg.make @pair v1 0.i256;
    jump block3;
block2:
    v4.@pair = agg.make @pair v2 0.i256;
    jump block3;
block3:
    v5.@pair = phi (v3 block1) (v4 block2);
    return v5;
}
"#,
        );
        let func_ref = lookup_func(&module, "f");
        module.func_store.modify(func_ref, |func| {
            assert!(AggregateCombine::default().run(func));
        });

        let dumped = dump_func(&module, func_ref);
        assert!(
            !dumped.contains("@pair = phi"),
            "zero bases should merge to zero, not a phi:\n{dumped}"
        );
        assert!(
            dumped.contains("i256 = phi (v1 block1) (v2 block2)"),
            "the inserted fields should merge:\n{dumped}"
        );
    }

    #[test]
    fn combine_removes_overwritten_enum_set_tag() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @OptionI256 = enum {
    #None,
    #Some(i256),
};

func private %f(v0.objref<@OptionI256>) -> enumtag(@OptionI256) {
block0:
    enum.set_tag v0 #Some;
    enum.set_tag v0 #None;
    v1.enumtag(@OptionI256) = enum.get_tag v0;
    return v1;
}
"#,
        );
        let func_ref = lookup_func(&module, "f");
        module.func_store.modify(func_ref, |func| {
            assert!(AggregateCombine::default().run(func));
        });

        let dumped = dump_func(&module, func_ref);
        assert_eq!(
            dumped.matches("enum.set_tag").count(),
            1,
            "overwritten tag writes should collapse:\n{dumped}"
        );
        assert!(
            dumped.contains("enum.set_tag v0 #None;"),
            "the surviving tag write should be the final one:\n{dumped}"
        );
        assert!(
            !dumped.contains("enum.get_tag"),
            "known enum tag reads should fold after tag overwrite cleanup:\n{dumped}"
        );
    }

    #[test]
    fn combine_keeps_enum_set_tag_before_same_root_phi_alias_assert() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @OptionI256 = enum {
    #None,
    #Some(i256),
};

func private %f(v0.objref<@OptionI256>) {
block0:
    br 1.i1 block1 block2;

block1:
    jump block3;

block2:
    jump block3;

block3:
    v1.objref<@OptionI256> = phi (v0 block1) (v0 block2);
    enum.set_tag v0 #Some;
    v2.objref<@OptionI256> = enum.assert_variant_ref v1 #Some;
    enum.set_tag v0 #None;
    return;
}
"#,
        );
        let func_ref = lookup_func(&module, "f");
        module.func_store.modify(func_ref, |func| {
            AggregateCombine::default().run(func);
        });

        let dumped = dump_func(&module, func_ref);
        assert_eq!(
            dumped.matches("enum.set_tag").count(),
            2,
            "aliasing reads through same-root phi values must clear pending enum writes:\n{dumped}"
        );
        assert!(
            dumped.contains("enum.assert_variant_ref v1 #Some;"),
            "the intervening alias read should remain visible:\n{dumped}"
        );
    }

    #[test]
    fn combine_folds_root_load_after_same_root_phi_alias_write_variant() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @OptionI256 = enum {
    #None,
    #Some(i256),
};

func private %f(v0.objref<@OptionI256>) -> i256 {
block0:
    br 1.i1 block1 block2;

block1:
    jump block3;

block2:
    jump block3;

block3:
    v1.objref<@OptionI256> = phi (v0 block1) (v0 block2);
    enum.write_variant v1 #Some (7.i256);
    v2.objref<i256> = enum.proj v0 #Some 0.i8;
    v3.i256 = obj.load v2;
    return v3;
}
"#,
        );
        let func_ref = lookup_func(&module, "f");
        module.func_store.modify(func_ref, |func| {
            assert!(AggregateCombine::default().run(func));
        });

        let dumped = dump_func(&module, func_ref);
        assert!(
            !dumped.contains("obj.load"),
            "same-root phi aliases should preserve enum payload facts:\n{dumped}"
        );
        assert!(
            dumped.contains("return 7.i256;"),
            "writes through a phi alias should fold loads through the root:\n{dumped}"
        );
    }

    #[test]
    fn combine_folds_root_load_after_nested_assert_phi_alias_write_variant() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @OptionI256 = enum {
    #None,
    #Some(i256),
};

func private %f(v0.objref<@OptionI256>) -> i256 {
block0:
    v1.objref<@OptionI256> = enum.assert_variant_ref v0 #Some;
    br 1.i1 block1 block2;

block1:
    jump block3;

block2:
    v2.objref<@OptionI256> = enum.assert_variant_ref v1 #Some;
    jump block3;

block3:
    v3.objref<@OptionI256> = phi (v1 block1) (v2 block2);
    enum.write_variant v3 #Some (7.i256);
    v4.objref<i256> = enum.proj v0 #Some 0.i8;
    v5.i256 = obj.load v4;
    return v5;
}
"#,
        );
        let func_ref = lookup_func(&module, "f");
        module.func_store.modify(func_ref, |func| {
            assert!(AggregateCombine::default().run(func));
        });

        let dumped = dump_func(&module, func_ref);
        assert!(
            !dumped.contains("obj.load"),
            "mixed nested-assert phi aliases should preserve enum payload facts:\n{dumped}"
        );
        assert!(
            dumped.contains("return 7.i256;"),
            "mixed nested-assert phi aliases should canonicalize to the root:\n{dumped}"
        );
    }

    #[test]
    fn combine_does_not_fold_write_variant_through_known_plus_unknown_phi() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @OptionI256 = enum {
    #None,
    #Some(i256),
};

func private %mystery() -> objref<@OptionI256> {
block0:
    v10.objref<@OptionI256> = obj.alloc @OptionI256;
    return v10;
}

func private %f(v0.i1) -> i256 {
block0:
    v1.objref<@OptionI256> = obj.alloc @OptionI256;
    enum.write_variant v1 #Some (9.i256);
    br v0 block1 block2;

block1:
    jump block3;

block2:
    v2.objref<@OptionI256> = call %mystery;
    jump block3;

block3:
    v3.objref<@OptionI256> = phi (v1 block1) (v2 block2);
    enum.write_variant v3 #Some (7.i256);
    v4.objref<i256> = enum.proj v1 #Some 0.i8;
    v5.i256 = obj.load v4;
    return v5;
}
"#,
        );
        let func_ref = lookup_func(&module, "f");
        module.func_store.modify(func_ref, |func| {
            AggregateCombine::default().run(func);
        });

        let dumped = dump_func(&module, func_ref);
        assert!(
            dumped.contains("obj.load"),
            "writes through known+unknown phi aliases must not fold loads through the known root:\n{dumped}"
        );
        assert!(
            !dumped.contains("return 7.i256;"),
            "known+unknown phi aliases must not be treated as exact roots:\n{dumped}"
        );
    }

    #[test]
    fn combine_folds_nested_enum_field_write_variant() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @OptionI256 = enum {
    #None,
    #Some(i256),
};

type @Wrapper = { @OptionI256 };

func private %f() -> i256 {
block0:
    v0.objref<@Wrapper> = obj.alloc @Wrapper;
    v1.objref<@OptionI256> = obj.proj v0 0.i8;
    enum.write_variant v1 #Some (7.i256);
    v2.objref<i256> = enum.proj v1 #Some 0.i8;
    v3.i256 = obj.load v2;
    return v3;
}
"#,
        );
        let func_ref = lookup_func(&module, "f");
        module.func_store.modify(func_ref, |func| {
            AggregateCombine::default().run(func);
        });

        let dumped = dump_func(&module, func_ref);
        assert!(
            !dumped.contains("obj.load"),
            "nested enum-field writes should fold payload loads through exact slices:\n{dumped}"
        );
        assert!(
            dumped.contains("return 7.i256;"),
            "nested enum-field writes should fold to the written payload:\n{dumped}"
        );
    }

    #[test]
    fn combine_keeps_sibling_nested_enum_fields_isolated() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @OptionI256 = enum {
    #None,
    #Some(i256),
};

type @Wrapper = { @OptionI256, @OptionI256 };

func private %f() -> i256 {
block0:
    v0.objref<@Wrapper> = obj.alloc @Wrapper;
    v1.objref<@OptionI256> = obj.proj v0 0.i8;
    v2.objref<@OptionI256> = obj.proj v0 1.i8;
    enum.write_variant v1 #Some (7.i256);
    enum.write_variant v2 #Some (9.i256);
    v3.objref<i256> = enum.proj v1 #Some 0.i8;
    v4.i256 = obj.load v3;
    return v4;
}
"#,
        );
        let func_ref = lookup_func(&module, "f");
        module.func_store.modify(func_ref, |func| {
            AggregateCombine::default().run(func);
        });

        let dumped = dump_func(&module, func_ref);
        assert!(
            !dumped.contains("obj.load"),
            "writes to sibling nested enum fields must not kill exact facts for the target field:\n{dumped}"
        );
        assert!(
            dumped.contains("return 7.i256;"),
            "sibling nested enum fields must not cross-talk through the wrapper root:\n{dumped}"
        );
    }

    #[test]
    fn combine_folds_nested_enum_field_under_wrapper_argument() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @OptionI256 = enum {
    #None,
    #Some(i256),
};

type @Wrapper = { @OptionI256 };

func private %f(v0.objref<@Wrapper>) -> i256 {
block0:
    v1.objref<@OptionI256> = obj.proj v0 0.i8;
    enum.write_variant v1 #Some (7.i256);
    v2.objref<i256> = enum.proj v1 #Some 0.i8;
    v3.i256 = obj.load v2;
    return v3;
}
"#,
        );
        let func_ref = lookup_func(&module, "f");
        module.func_store.modify(func_ref, |func| {
            AggregateCombine::default().run(func);
        });

        let dumped = dump_func(&module, func_ref);
        assert!(
            !dumped.contains("obj.load"),
            "wrapper arguments should seed provenance for nested enum-field exact slices:\n{dumped}"
        );
        assert!(
            dumped.contains("return 7.i256;"),
            "nested enum-field writes through wrapper arguments should fold:\n{dumped}"
        );
    }

    #[test]
    fn combine_keeps_nested_enum_facts_through_pure_projection_phi() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @OptionI256 = enum {
    #None,
    #Some(i256),
};

type @Wrapper = { @OptionI256 };

func private %f() -> i256 {
block0:
    v0.objref<@Wrapper> = obj.alloc @Wrapper;
    br 1.i1 block1 block2;

block1:
    v1.objref<@OptionI256> = obj.proj v0 0.i8;
    jump block3;

block2:
    v2.objref<@OptionI256> = obj.proj v0 0.i8;
    jump block3;

block3:
    v3.objref<@OptionI256> = phi (v1 block1) (v2 block2);
    enum.write_variant v3 #Some (7.i256);
    v4.objref<@OptionI256> = obj.proj v0 0.i8;
    v5.objref<i256> = enum.proj v4 #Some 0.i8;
    v6.i256 = obj.load v5;
    return v6;
}
"#,
        );
        let func_ref = lookup_func(&module, "f");
        module.func_store.modify(func_ref, |func| {
            AggregateCombine::default().run(func);
        });

        let dumped = dump_func(&module, func_ref);
        assert!(
            !dumped.contains("obj.load"),
            "pure projection and phi instructions must not invalidate nested enum facts:\n{dumped}"
        );
        assert!(
            dumped.contains("return 7.i256;"),
            "pure address-building aliases should preserve exact nested enum slices:\n{dumped}"
        );
    }

    #[test]
    fn combine_removes_dead_write_to_sibling_nested_enum_field() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @OptionI256 = enum {
    #None,
    #Some(i256),
};

type @Wrapper = { @OptionI256, @OptionI256 };

func private %f(v0.i256) -> i256 {
block0:
    v1.objref<@Wrapper> = obj.alloc @Wrapper;
    v2.objref<@OptionI256> = obj.proj v1 0.i8;
    v3.objref<@OptionI256> = obj.proj v1 1.i8;
    enum.write_variant v2 #Some (7.i256);
    enum.write_variant v3 #Some (v0);
    v4.objref<i256> = enum.proj v2 #Some 0.i8;
    v5.i256 = obj.load v4;
    return v5;
}
"#,
        );
        let func_ref = lookup_func(&module, "f");
        module.func_store.modify(func_ref, |func| {
            AggregateCombine::default().run(func);
        });

        let dumped = dump_func(&module, func_ref);
        assert_eq!(
            dumped.matches("enum.write_variant").count(),
            0,
            "dead writes to sibling nested enum fields should disappear after load folding and dead-write cleanup:\n{dumped}"
        );
        assert!(
            dumped.contains("return 7.i256;"),
            "the live nested enum field must still compute the correct payload while dead sibling writes are removed:\n{dumped}"
        );
    }

    #[test]
    fn combine_tracks_branch_sensitive_enum_proj_store_load() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @OptionI256 = enum {
    #None,
    #Some(i256),
};

func private %f(v0.objref<@OptionI256>) -> i256 {
block0:
    v1.enumtag(@OptionI256) = enum.get_tag v0;
    br_table v1 block2 (1.enumtag(@OptionI256) block1) (0.enumtag(@OptionI256) block2);

block1:
    v2.objref<@OptionI256> = enum.assert_variant_ref v0 #Some;
    v3.objref<i256> = enum.proj v2 #Some 0.i8;
    obj.store v3 7.i256;
    v4.i256 = obj.load v3;
    return v4;

block2:
    return 0.i256;
}
"#,
        );
        let func_ref = lookup_func(&module, "f");
        module.func_store.modify(func_ref, |func| {
            assert!(AggregateCombine::default().run(func));
        });

        let dumped = dump_func(&module, func_ref);
        assert!(
            !dumped.contains("obj.load"),
            "branch-proven enum payload store/load should fold away:\n{dumped}"
        );
        assert!(
            dumped.contains("return 7.i256;"),
            "branch-local enum payload facts should feed load folding:\n{dumped}"
        );
    }

    #[test]
    fn combine_tracks_branch_sensitive_nested_wrapper_enum_proj_store_load() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @OptionI256 = enum {
    #None,
    #Some(i256),
};

type @Wrapper = { @OptionI256 };

func private %f(v0.objref<@Wrapper>) -> i256 {
block0:
    v1.objref<@OptionI256> = obj.proj v0 0.i8;
    v2.enumtag(@OptionI256) = enum.get_tag v1;
    br_table v2 block2 (1.enumtag(@OptionI256) block1) (0.enumtag(@OptionI256) block2);

block1:
    v3.objref<@OptionI256> = enum.assert_variant_ref v1 #Some;
    v4.objref<i256> = enum.proj v3 #Some 0.i8;
    obj.store v4 7.i256;
    v5.i256 = obj.load v4;
    return v5;

block2:
    return 0.i256;
}
"#,
        );
        let func_ref = lookup_func(&module, "f");
        module.func_store.modify(func_ref, |func| {
            assert!(AggregateCombine::default().run(func));
        });

        let dumped = dump_func(&module, func_ref);
        assert!(
            !dumped.contains("obj.load"),
            "branch-proven nested enum payload store/load should fold away:\n{dumped}"
        );
        assert!(
            dumped.contains("return 7.i256;"),
            "branch-local nested enum payload facts should feed load folding:\n{dumped}"
        );
    }

    #[test]
    fn combine_removes_dead_inactive_variant_payload_store() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @OptionI256 = enum {
    #None,
    #Some(i256),
};

func private %f(v0.i256) -> i256 {
block0:
    v1.objref<@OptionI256> = obj.alloc @OptionI256;
    enum.set_tag v1 #None;
    v2.objref<i256> = enum.proj v1 #Some 0.i8;
    obj.store v2 v0;
    return 0.i256;
}
"#,
        );
        let func_ref = lookup_func(&module, "f");
        module.func_store.modify(func_ref, |func| {
            assert!(AggregateCombine::default().run(func));
        });

        let dumped = dump_func(&module, func_ref);
        assert!(
            !dumped.contains("obj.store"),
            "dead inactive-variant payload stores should be removed:\n{dumped}"
        );
        assert!(
            !dumped.contains("enum.set_tag"),
            "dead tag writes on local enums should be removed:\n{dumped}"
        );
    }
}
