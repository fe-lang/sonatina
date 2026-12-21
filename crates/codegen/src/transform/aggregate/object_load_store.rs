use std::{collections::BTreeMap, ops::Bound::Excluded};

use cranelift_entity::SecondaryMap;
use rustc_hash::FxHashMap;
use smallvec::SmallVec;
use sonatina_ir::{
    BlockId, ControlFlowGraph, Function, Immediate, InstId, Type, U256, ValueId,
    func_cursor::{CursorLocation, FuncCursor, InstInserter},
    inst::{BinaryInstKind, cast, control_flow, data},
    module::{FuncRef, ModuleCtx},
    types::CompoundType,
};

use crate::{
    analysis::{
        induction::{BasicInductionVar, detect_basic_ivs_for_loop},
        known_bits::{type_bits, type_mask},
    },
    cfg_scc,
    domtree::DomTree,
    loop_analysis::{Loop, LoopTree},
    range_analysis::{NormalizedCond, RangeEnv, imm_to_unsigned, normalize_condition},
};

use super::{
    LocalObjectArgInfo, LocalObjectArgMap, ObjectEffectSummaryMap,
    cleanup::DeadPureInstCleanup,
    object_access::{ObjectAccess, ObjectAccessFacts, ObjectInstEffects},
    object_state::{
        LiveLeafMap, LiveLeaves, enum_write_variant_slices, mark_live_slice, mark_root_live,
        slice_has_live_leaf, union_live_leaf_maps,
    },
    object_tracking::{
        ObjectSlice, TrackedObject, enum_tag_object_slice, enum_variant_field_object_slice,
        objref_element_ty, same_base_slice_covers, whole_root_slice_for_value,
    },
    provenance::{MayProvenance, MayRootSet, RootValue},
    reconstruct::AggregateValueReconstructor,
    scalarize::{enum_variant_tag_imm, insert_object_child_ref},
    shape,
};

/// The most slices an exact write may leave of one available slice. Past it the
/// slice is dropped whole.
const MAX_REMAINING_PARTS: usize = 32;

/// A value stored to `source`. An available slice is all of `source`, or a
/// part of it that later writes left in place.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Available {
    value: ValueId,
    source: ObjectSlice,
}

/// Nonempty slices within a root never overlap: every insertion follows
/// invalidation of all may-writes. Index their starts so disjoint field stores
/// do not scan the entire object. Empty slices retain their full typed identity
/// separately, because several empty views can share a coordinate.
#[derive(Clone, Default, PartialEq, Eq)]
struct AvailableMap {
    roots: FxHashMap<ValueId, BTreeMap<usize, (ObjectSlice, Available)>>,
    empty: FxHashMap<ObjectSlice, Available>,
}

impl AvailableMap {
    fn get(&self, slice: &ObjectSlice) -> Option<&Available> {
        if slice.leaf_count == 0 {
            self.empty.get(slice)
        } else {
            self.roots
                .get(&slice.root)?
                .get(&slice.first_leaf)
                .filter(|(stored, _)| stored == slice)
                .map(|(_, value)| value)
        }
    }

    fn iter(&self) -> impl Iterator<Item = (&ObjectSlice, &Available)> {
        self.roots
            .values()
            .flat_map(|root| root.values().map(|(slice, value)| (slice, value)))
            .chain(self.empty.iter())
    }

    fn load_candidates(
        &self,
        slice: ObjectSlice,
    ) -> impl Iterator<Item = (&ObjectSlice, &Available)> {
        // Nonempty stored slices do not overlap, so only the last start at or
        // before the load can cover it. Empty views can share a coordinate with
        // several typed slices; preserve their ordinary coverage scan.
        let indexed = (slice.leaf_count != 0)
            .then(|| {
                self.roots
                    .get(&slice.root)?
                    .range(..=slice.first_leaf)
                    .next_back()
                    .map(|(_, (slice, value))| (slice, value))
            })
            .flatten();
        let empty = (slice.leaf_count == 0)
            .then(|| self.iter())
            .into_iter()
            .flatten();
        indexed.into_iter().chain(empty)
    }

    fn extend(&mut self, entries: impl IntoIterator<Item = (ObjectSlice, ValueId)>) {
        for (slice, value) in entries {
            let available = Available {
                value,
                source: slice,
            };
            if slice.leaf_count == 0 {
                self.empty.insert(slice, available);
            } else {
                let root = self.roots.entry(slice.root).or_default();
                debug_assert!(
                    root.range(..slice.first_leaf)
                        .next_back()
                        .is_none_or(|(_, (previous, _))| previous
                            .first_leaf
                            .saturating_add(previous.leaf_count)
                            <= slice.first_leaf)
                );
                debug_assert!(
                    root.range(slice.first_leaf..)
                        .next()
                        .is_none_or(
                            |(&next, _)| slice.first_leaf.saturating_add(slice.leaf_count) <= next
                        )
                );
                root.insert(slice.first_leaf, (slice, available));
            }
        }
    }

    fn retain(&mut self, mut keep: impl FnMut(&ObjectSlice, &mut Available) -> bool) {
        self.roots.retain(|_, root| {
            root.retain(|_, (slice, value)| keep(slice, value));
            !root.is_empty()
        });
        self.empty.retain(keep);
    }

    /// Drops what `writes` may overwrite. An exact or bounded write keeps the
    /// parts of a partly overwritten slice outside it, read from the same
    /// stored value.
    fn invalidate(
        &mut self,
        writes: &[ObjectAccess],
        accesses: &ObjectAccessFacts,
        module: &ModuleCtx,
        layout_cache: &mut shape::AggregateLayoutCache,
    ) {
        if writes.is_empty() {
            return;
        }
        self.empty.retain(|slice, _| {
            !writes
                .iter()
                .any(|&write| accesses.may_overlap(write, *slice))
        });
        for &write in writes {
            self.roots.retain(|&root_id, root| {
                if let ObjectAccess::Exact(projection) | ObjectAccess::Within(projection) = write
                    && projection.root_value.value() == root_id
                {
                    let first = projection.slice.first_leaf;
                    let end = first.saturating_add(projection.slice.leaf_count);
                    let mut remove = SmallVec::<[usize; 4]>::new();
                    // Only one nonoverlapping slice can start at/before the
                    // write and extend into it. Later candidates start inside it.
                    if let Some((&key, &(slice, _))) = root.range(..=first).next_back()
                        && accesses.may_overlap(write, slice)
                    {
                        remove.push(key);
                    }
                    if first < end {
                        remove.extend(
                            root.range((Excluded(first), Excluded(end)))
                                .map(|(&key, _)| key),
                        );
                    }
                    let mut remaining = SmallVec::<[(ObjectSlice, Available); 4]>::new();
                    for key in remove {
                        let (slice, available) = root.remove(&key).expect("key was in the root");
                        remaining.extend(
                            parts_outside(slice, (first, end), false, module, layout_cache)
                                .unwrap_or_default()
                                .into_iter()
                                .map(|part| (part, available)),
                        );
                    }
                    for (part, available) in remaining {
                        root.insert(part.first_leaf, (part, available));
                    }
                    if accesses.holds_enum(projection.root_value) {
                        // Other variants' payloads share the written storage.
                        root.retain(|_, (slice, _)| !accesses.may_overlap(write, *slice));
                    }
                    !root.is_empty()
                } else {
                    // Cross-root aliases, whole-root, external and unknown
                    // accesses depend on root identity, not field coordinates.
                    root.first_key_value()
                        .is_some_and(|(_, &(slice, _))| !accesses.may_overlap(write, slice))
                }
            });
        }
    }
}

/// The largest parts of `slice` outside leaves `[first, end)` of its root,
/// which overlap it; see [`shape::AggregateLayoutCache::slices_outside`].
/// `None` unless the slice's type spans exactly its leaves.
fn parts_outside(
    slice: ObjectSlice,
    (first, end): (usize, usize),
    keep_unsplit: bool,
    module: &ModuleCtx,
    layout_cache: &mut shape::AggregateLayoutCache,
) -> Option<SmallVec<[ObjectSlice; 4]>> {
    if layout_cache.shape_leaf_count(module, slice.ty) != Some(slice.leaf_count) {
        return None;
    }
    let offset = slice.first_leaf;
    let range = (
        first.max(offset) - offset,
        end.min(offset + slice.leaf_count) - offset,
    );
    let parts =
        layout_cache.slices_outside(module, slice.ty, range, keep_unsplit, MAX_REMAINING_PARTS)?;
    Some(
        parts
            .into_iter()
            .map(|part| ObjectSlice {
                ty: part.ty,
                first_leaf: offset + part.first_leaf,
                leaf_count: part.leaf_count,
                ..slice
            })
            .collect(),
    )
}

/// The slice an exact store writes and its parts that hold a live leaf, when
/// others are dead. `None` when every leaf is live, every leaf is dead, or the
/// slice cannot split.
fn live_store_parts(
    func: &Function,
    inst: InstId,
    tracked: &SecondaryMap<ValueId, Option<TrackedObject>>,
    live: &LiveLeafMap,
    layout_cache: &mut shape::AggregateLayoutCache,
) -> Option<(ObjectSlice, SmallVec<[ObjectSlice; 4]>)> {
    let store = func.dfg.downcast::<&data::ObjStore>(inst)?;
    let slice = tracked[*store.object()].and_then(TrackedObject::exact)?;
    let (start, end) = (slice.first_leaf, slice.first_leaf + slice.leaf_count);
    let mut dead = SmallVec::<[(usize, usize); 2]>::new();
    let mut next = start;
    for range in live.get(&slice.root).map_or(&[][..], LiveLeaves::ranges) {
        if range.start >= end {
            break;
        }
        if range.start > next {
            dead.push((next, range.start));
        }
        next = next.max(range.end);
    }
    if next < end {
        dead.push((next, end));
    }
    if dead.is_empty() || dead[..] == [(start, end)] {
        return None;
    }
    let mut parts = SmallVec::<[ObjectSlice; 4]>::from_elem(slice, 1);
    for range in dead {
        let mut rest = SmallVec::new();
        for part in parts {
            if part.first_leaf + part.leaf_count <= range.0 || range.1 <= part.first_leaf {
                rest.push(part);
            } else {
                rest.extend(parts_outside(part, range, true, func.ctx(), layout_cache)?);
            }
        }
        if rest.len() > MAX_REMAINING_PARTS {
            return None;
        }
        parts = rest;
    }
    (parts[..] != [slice]).then_some((slice, parts))
}

/// Replaces the store `inst` of `slice` with stores of `parts` of it, each
/// through a projection of the stored object and read from the stored value.
fn narrow_store(
    func: &mut Function,
    inst: InstId,
    slice: ObjectSlice,
    parts: &[ObjectSlice],
    layout_cache: &mut shape::AggregateLayoutCache,
) -> bool {
    let module = func.ctx().clone();
    let store = func
        .dfg
        .downcast::<&data::ObjStore>(inst)
        .expect("a narrowed store is a store");
    let (object, value) = (*store.object(), *store.value());
    let before = func.layout.prev_inst_of(inst);
    let narrowed = parts.iter().all(|&part| {
        let mut steps = SmallVec::<[(u32, Type); 4]>::new();
        let (mut ty, mut base) = (slice.ty, slice.first_leaf);
        while ty != part.ty || base != part.first_leaf {
            let Some((index, child)) = layout_cache.child_containing_slice(
                &module,
                ty,
                shape::AggregateSlice {
                    ty: part.ty,
                    first_leaf: part.first_leaf - base,
                    leaf_count: part.leaf_count,
                },
            ) else {
                return false;
            };
            if !matches!(
                ty.resolve_compound(&module),
                Some(CompoundType::Struct(_) | CompoundType::Array { .. })
            ) {
                return false;
            }
            steps.push((index, child.ty));
            (ty, base) = (child.ty, base + child.first_leaf);
        }
        let Some(part_value) = AggregateValueReconstructor::new(layout_cache).rebuild_slice(
            func,
            inst,
            value,
            slice.ty,
            shape::AggregateSlice {
                ty: part.ty,
                first_leaf: part.first_leaf - slice.first_leaf,
                leaf_count: part.leaf_count,
            },
            part.ty,
        ) else {
            return false;
        };
        let mut cursor = InstInserter::at_location(func.layout.prev_inst_of(inst).map_or(
            CursorLocation::BlockTop(func.layout.inst_block(inst)),
            CursorLocation::At,
        ));
        let (mut part_object, mut ty) = (object, slice.ty);
        for (index, child_ty) in steps {
            part_object = insert_object_child_ref(
                func,
                &mut cursor,
                &module,
                part_object,
                ty,
                index,
                child_ty,
            );
            ty = child_ty;
        }
        cursor.insert_inst_data(
            func,
            data::ObjStore::new_unchecked(func.inst_set(), part_object, part_value),
        );
        true
    });
    if !narrowed {
        // Drop the partial replacement.
        let mut inserted = Vec::new();
        while let Some(prev) = func.layout.prev_inst_of(inst)
            && Some(prev) != before
        {
            func.layout.remove_inst(prev);
            inserted.push(prev);
        }
        func.erase_insts(&inserted);
        return false;
    }
    InstInserter::at_location(CursorLocation::At(inst)).remove_inst(func);
    true
}

#[derive(Default)]
pub struct ObjectLoadStore {
    changed: bool,
    layout_cache: shape::AggregateLayoutCache,
    dead_pure_cleanup: DeadPureInstCleanup,
}

impl ObjectLoadStore {
    pub fn run(&mut self, func: &mut Function) -> bool {
        self.run_with_module_facts(func, None, None)
    }

    // `local_object_args` must be computed before entering `func_store.modify(...)`.
    pub(crate) fn run_for_func(
        &mut self,
        func_ref: FuncRef,
        func: &mut Function,
        local_object_args: &LocalObjectArgMap,
        object_effects: &ObjectEffectSummaryMap,
    ) -> bool {
        self.run_with_module_facts(func, local_object_args.get(&func_ref), Some(object_effects))
    }

    fn run_with_module_facts(
        &mut self,
        func: &mut Function,
        local_object_args: Option<&FxHashMap<usize, LocalObjectArgInfo>>,
        object_effects: Option<&ObjectEffectSummaryMap>,
    ) -> bool {
        self.changed = false;
        self.layout_cache.clear();

        loop {
            func.rebuild_users();
            // There can be no object-memory optimization target without an
            // object reference. Preserve the pass's ordinary dead-pure cleanup
            // without building an access universe for raw/scalar-only code.
            if !func
                .dfg
                .value_ids()
                .any(|value| func.dfg.value_ty(value).is_obj_ref(func.ctx()))
            {
                self.changed |= self.dead_pure_cleanup.run_with_current_users(func);
                if self.changed {
                    func.rebuild_users();
                }
                return self.changed;
            }
            let accesses = ObjectAccessFacts::new(func, object_effects);
            let tracked = accesses.tracked(func, local_object_args, &mut self.layout_cache);
            let tracked = &tracked;
            let may = accesses.may();
            let live_out_roots = self.collect_live_out_roots(tracked, func, &accesses);
            let mut iter_changed = self.run_forward(func, tracked, &accesses, object_effects);
            iter_changed |= self.run_backward(
                func,
                tracked,
                may,
                &accesses,
                &live_out_roots,
                object_effects,
            );

            if iter_changed {
                func.rebuild_users();
            }
            iter_changed |= self.cleanup_dead_object_artifacts(func);
            if iter_changed {
                func.rebuild_users();
            }
            iter_changed |= self.dead_pure_cleanup.run_with_current_users(func);
            self.changed |= iter_changed;
            if !iter_changed {
                return self.changed;
            }
        }
    }

    fn run_forward(
        &mut self,
        func: &mut Function,
        tracked: &SecondaryMap<ValueId, Option<TrackedObject>>,
        accesses: &ObjectAccessFacts,
        object_effects: Option<&ObjectEffectSummaryMap>,
    ) -> bool {
        let mut cfg = ControlFlowGraph::new();
        cfg.compute(func);
        let reachable = cfg.reachable_blocks();
        let order: Vec<_> = cfg
            .post_order()
            .collect::<Vec<_>>()
            .into_iter()
            .rev()
            .collect();
        let mut in_states = SecondaryMap::<BlockId, AvailableMap>::new();
        let mut out_states = SecondaryMap::<BlockId, AvailableMap>::new();
        let entry = func.layout.entry_block();
        let mut dataflow_changed = true;
        let mut changed = false;

        while dataflow_changed {
            dataflow_changed = false;
            for &block in &order {
                if !reachable[block] {
                    continue;
                }

                // Nothing is available on the function-entry edge, even when
                // the entry block is a loop header.
                let in_state = if Some(block) == entry {
                    AvailableMap::default()
                } else {
                    meet_forward(
                        cfg.preds_of(block)
                            .copied()
                            .filter(|pred| reachable[*pred])
                            .map(|pred| out_states[pred].clone()),
                    )
                };
                if in_state != in_states[block] {
                    in_states[block] = in_state.clone();
                    dataflow_changed = true;
                }

                let mut available = in_state;
                for inst in func.layout.iter_inst(block).collect::<Vec<_>>() {
                    if !func.layout.is_inst_inserted(inst) {
                        continue;
                    }
                    changed |= self.transfer_forward(
                        func,
                        inst,
                        tracked,
                        accesses,
                        &mut available,
                        object_effects,
                    );
                }

                if available != out_states[block] {
                    out_states[block] = available;
                    dataflow_changed = true;
                }
            }
        }

        changed
    }

    fn replacement_for_load(
        &mut self,
        func: &mut Function,
        inst: InstId,
        slice: ObjectSlice,
        available: &AvailableMap,
    ) -> Option<ValueId> {
        for (&available_slice, &Available { value, source }) in available.load_candidates(slice) {
            if !same_base_slice_covers(available_slice, slice) {
                continue;
            }
            if source == slice && func.dfg.value_ty(value) == slice.ty {
                return Some(value);
            }

            // Keep the load's type: a leaf range alone cannot tell a stored value
            // from a sole field or a fieldless enum's tag that spans it.
            let source_slice = shape::AggregateSlice {
                ty: slice.ty,
                first_leaf: slice.first_leaf - source.first_leaf,
                leaf_count: slice.leaf_count,
            };
            if let Some(rebuilt) = AggregateValueReconstructor::new(&mut self.layout_cache)
                .rebuild_slice(func, inst, value, source.ty, source_slice, slice.ty)
            {
                return Some(rebuilt);
            }
        }

        None
    }

    fn transfer_forward(
        &mut self,
        func: &mut Function,
        inst: InstId,
        tracked: &SecondaryMap<ValueId, Option<TrackedObject>>,
        accesses: &ObjectAccessFacts,
        available: &mut AvailableMap,
        object_effects: Option<&ObjectEffectSummaryMap>,
    ) -> bool {
        let effects = accesses.effects(func, inst, object_effects);
        let exact = |value| tracked[value].and_then(TrackedObject::exact);
        let read = if let Some(load) = func.dfg.downcast::<&data::ObjLoad>(inst) {
            exact(*load.object())
        } else if let Some(load) = func.dfg.downcast::<&data::EnumGetTag>(inst) {
            exact(*load.object()).and_then(|slice| enum_tag_object_slice(func.ctx(), slice))
        } else {
            None
        };
        if let Some(slice) = read
            && let Some(replacement) = self.replacement_for_load(func, inst, slice, available)
            && let Some(result) = func.dfg.inst_result(inst)
        {
            func.dfg.change_to_alias(result, replacement);
            InstInserter::at_location(CursorLocation::At(inst)).remove_inst(func);
            return true;
        }

        let mut written = Vec::new();
        if let Some(store) = func.dfg.downcast::<&data::ObjStore>(inst) {
            if let Some(slice) = exact(*store.object()) {
                written.push((slice, *store.value()));
            }
        } else if let Some(store) = func.dfg.downcast::<&data::EnumSetTag>(inst).copied() {
            if let Some(slice) =
                exact(*store.object()).and_then(|slice| enum_tag_object_slice(func.ctx(), slice))
            {
                written.push((
                    slice,
                    func.dfg
                        .make_imm_value(enum_variant_tag_imm(*store.variant(), slice.ty)),
                ));
            }
        } else if let Some(store) = func.dfg.downcast::<&data::EnumWriteVariant>(inst).cloned()
            && let Some(base) = exact(*store.object())
        {
            for (index, &value) in store.values().iter().enumerate() {
                if let Some(slice) = u32::try_from(index).ok().and_then(|index| {
                    enum_variant_field_object_slice(func.ctx(), base, *store.variant(), index)
                }) {
                    written.push((slice, value));
                }
            }
            if let Some(slice) = enum_tag_object_slice(func.ctx(), base) {
                written.push((
                    slice,
                    func.dfg
                        .make_imm_value(enum_variant_tag_imm(*store.variant(), slice.ty)),
                ));
            }
        }
        written.retain(|(slice, _)| {
            effects
                .overwrites
                .iter()
                .any(|&write| accesses.write_covers(write, *slice))
        });
        // Check redundancy against the old contents, before invalidating aliases.
        if !written.is_empty()
            && written.iter().all(|(slice, value)| {
                available.get(slice)
                    == Some(&Available {
                        value: *value,
                        source: *slice,
                    })
            })
        {
            InstInserter::at_location(CursorLocation::At(inst)).remove_inst(func);
            return true;
        }
        available.invalidate(
            &effects.writes,
            accesses,
            func.ctx(),
            &mut self.layout_cache,
        );
        available.extend(written);
        false
    }

    fn run_backward(
        &mut self,
        func: &mut Function,
        tracked: &SecondaryMap<ValueId, Option<TrackedObject>>,
        provenance: MayProvenance<'_>,
        accesses: &ObjectAccessFacts,
        live_out_roots: &FxHashMap<ValueId, usize>,
        object_effects: Option<&ObjectEffectSummaryMap>,
    ) -> bool {
        let mut cfg = ControlFlowGraph::new();
        cfg.compute(func);
        let reachable = cfg.reachable_blocks();
        let order: Vec<_> = cfg.post_order().collect();
        let mut in_states = SecondaryMap::<BlockId, LiveLeafMap>::new();
        let mut out_states = SecondaryMap::<BlockId, LiveLeafMap>::new();
        let mut changed = false;
        // Removing a dead store edits no other instruction, so each
        // instruction's effects hold for the whole backward pass.
        let mut inst_effects = FxHashMap::<InstId, ObjectInstEffects>::default();
        let loop_entry_kills = collect_complete_loop_overwrites(
            func,
            &cfg,
            tracked,
            accesses,
            &mut inst_effects,
            object_effects,
        );

        let mut dataflow_changed = true;
        while dataflow_changed {
            dataflow_changed = false;
            for &block in &order {
                if !reachable[block] {
                    continue;
                }

                let mut out_state = union_live_leaf_maps(
                    cfg.succs_of(block)
                        .copied()
                        .filter(|succ| reachable[*succ])
                        .map(|succ| {
                            let mut succ_in = in_states[succ].clone();
                            if let Some(killed_roots) = loop_entry_kills.get(&(block, succ)) {
                                for &root in killed_roots {
                                    succ_in.remove(&root);
                                }
                            }
                            succ_in
                        }),
                );
                if ends_with_return(func, block) {
                    for (&root, &total_leaves) in live_out_roots {
                        mark_root_live(&mut out_state, root, total_leaves);
                    }
                }
                if out_state != out_states[block] {
                    out_states[block] = out_state.clone();
                    dataflow_changed = true;
                }

                let mut live = out_state;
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
                    let effects = inst_effects
                        .entry(inst)
                        .or_insert_with(|| accesses.effects(func, inst, object_effects));
                    transfer_backward_effects(func, tracked, accesses, effects, &mut live);
                }

                if live != in_states[block] {
                    in_states[block] = live;
                    dataflow_changed = true;
                }
            }
        }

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
                let removed = try_remove_dead_store(func, inst, tracked, provenance, &live);
                changed |= removed;
                if removed {
                    continue;
                }
                // Liveness after a partly dead store picks the parts it keeps.
                let parts = live_store_parts(func, inst, tracked, &live, &mut self.layout_cache);
                let effects = inst_effects
                    .entry(inst)
                    .or_insert_with(|| accesses.effects(func, inst, object_effects));
                transfer_backward_effects(func, tracked, accesses, effects, &mut live);
                if let Some((slice, parts)) = parts {
                    changed |= narrow_store(func, inst, slice, &parts, &mut self.layout_cache);
                }
            }
        }

        changed
    }

    fn cleanup_dead_object_artifacts(&mut self, func: &mut Function) -> bool {
        let mut changed = false;

        loop {
            let mut iter_changed = false;
            for block in func.layout.iter_block().collect::<Vec<_>>() {
                for inst in func.layout.iter_inst(block).collect::<Vec<_>>() {
                    if !func.layout.is_inst_inserted(inst) {
                        continue;
                    }
                    let removable = func.dfg.downcast::<&data::ObjProj>(inst).is_some()
                        || func.dfg.downcast::<&data::ObjIndex>(inst).is_some()
                        || func.dfg.downcast::<&data::EnumProj>(inst).is_some()
                        || func.dfg.downcast::<&data::ObjAlloc>(inst).is_some();
                    if !removable {
                        continue;
                    }
                    let Some(result) = func.dfg.inst_result(inst) else {
                        continue;
                    };
                    if func
                        .dfg
                        .users(result)
                        .copied()
                        .any(|user| func.layout.is_inst_inserted(user))
                    {
                        continue;
                    }
                    InstInserter::at_location(CursorLocation::At(inst)).remove_inst(func);
                    iter_changed = true;
                }
            }
            changed |= iter_changed;
            if !iter_changed {
                return changed;
            }
            func.rebuild_users();
        }
    }

    fn collect_live_out_roots(
        &self,
        tracked: &SecondaryMap<ValueId, Option<TrackedObject>>,
        func: &Function,
        accesses: &ObjectAccessFacts,
    ) -> FxHashMap<ValueId, usize> {
        let mut live_out_roots = FxHashMap::default();
        for value in accesses.roots().filter(|&value| func.dfg.has_value(value)) {
            if let Some(root) = whole_root_slice_for_value(tracked, value)
                && accesses.observed_after_return(RootValue::new(root.root))
            {
                live_out_roots.insert(root.root, root.total_leaves);
            }
        }

        live_out_roots
    }
}

fn meet_forward(states: impl Iterator<Item = AvailableMap>) -> AvailableMap {
    let states: Vec<_> = states.collect();
    let Some(mut out) = states.first().cloned() else {
        return AvailableMap::default();
    };

    out.retain(|slice, value| {
        states[1..]
            .iter()
            .all(|state| state.get(slice) == Some(value))
    });
    out
}

fn mark_access_live(
    func: &Function,
    tracked: &SecondaryMap<ValueId, Option<TrackedObject>>,
    accesses: &ObjectAccessFacts,
    access: ObjectAccess,
    live: &mut LiveLeafMap,
) {
    for value in accesses.roots().filter(|&value| func.dfg.has_value(value)) {
        let Some(root) = whole_root_slice_for_value(tracked, value) else {
            continue;
        };
        if !accesses.may_overlap(access, root) {
            continue;
        }
        if let ObjectAccess::Exact(projection) | ObjectAccess::Within(projection) = access
            && projection.root_value.value() == root.root
        {
            mark_live_slice(
                live,
                ObjectSlice {
                    ty: projection.slice.ty,
                    first_leaf: projection.slice.first_leaf,
                    leaf_count: projection.slice.leaf_count,
                    ..root
                },
            );
        } else {
            mark_root_live(live, root.root, root.total_leaves);
        }
    }
}

pub(crate) fn transfer_backward_effects(
    func: &Function,
    tracked: &SecondaryMap<ValueId, Option<TrackedObject>>,
    accesses: &ObjectAccessFacts,
    effects: &ObjectInstEffects,
    live: &mut LiveLeafMap,
) {
    let mut captured_reads = Vec::new();
    // Capture observations are conditional on the destination's future demand,
    // evaluated before a direct overwrite removes that demand.
    for (destinations, sources) in &effects.captures {
        if live.iter().any(|(&root, leaves)| {
            whole_root_slice_for_value(tracked, root).is_some_and(|root| {
                leaves.ranges().iter().any(|range| {
                    destinations.iter().any(|&destination| {
                        accesses.may_overlap(
                            destination,
                            ObjectSlice {
                                first_leaf: range.start,
                                leaf_count: range.end - range.start,
                                ..root
                            },
                        )
                    })
                })
            })
        }) {
            captured_reads.extend(sources.iter().copied());
        }
    }
    for &write in &effects.overwrites {
        let slice = accesses.write_slice(write);
        // Only the exact destination's single dynamic instance loses demand.
        // Subtracting its interval preserves every unwritten part of live ranges.
        if accesses.write_covers(write, slice)
            && let Some(leaves) = live.get_mut(&slice.root)
        {
            leaves.remove(slice.first_leaf..slice.first_leaf + slice.leaf_count);
        }
    }
    live.retain(|_, leaves| !leaves.is_empty());
    for access in effects.reads.iter().copied().chain(captured_reads) {
        mark_access_live(func, tracked, accesses, access, live);
    }
}

fn try_remove_dead_store(
    func: &mut Function,
    inst: InstId,
    tracked: &SecondaryMap<ValueId, Option<TrackedObject>>,
    provenance: MayProvenance<'_>,
    live: &LiveLeafMap,
) -> bool {
    if let Some(obj_store) = func.dfg.downcast::<&data::ObjStore>(inst) {
        let Some(tracked_object) = tracked[*obj_store.object()].as_ref().copied() else {
            return false;
        };
        let needed = if let Some(slice) = tracked_object.exact() {
            slice_has_live_leaf(live, slice)
        } else {
            roots_have_live(live, provenance.may_roots(*obj_store.object()))
        };
        if needed {
            return false;
        }

        InstInserter::at_location(CursorLocation::At(inst)).remove_inst(func);
        return true;
    }

    if let Some(enum_set_tag) = func.dfg.downcast::<&data::EnumSetTag>(inst) {
        let Some(tracked_object) = tracked[*enum_set_tag.object()].as_ref().copied() else {
            return false;
        };
        let needed = if let Some(slice) = tracked_object
            .exact()
            .and_then(|slice| enum_tag_object_slice(func.ctx(), slice))
        {
            slice_has_live_leaf(live, slice)
        } else {
            roots_have_live(live, provenance.may_roots(*enum_set_tag.object()))
        };
        if needed {
            return false;
        }

        InstInserter::at_location(CursorLocation::At(inst)).remove_inst(func);
        return true;
    }

    let Some(enum_write_variant) = func.dfg.downcast::<&data::EnumWriteVariant>(inst) else {
        return false;
    };
    let Some(tracked_object) = tracked[*enum_write_variant.object()].as_ref().copied() else {
        return false;
    };
    let needed = if let Some(base_slice) = tracked_object.exact() {
        enum_write_variant_slices(func.ctx(), base_slice, enum_write_variant)
            .into_iter()
            .any(|slice| slice_has_live_leaf(live, slice))
    } else {
        roots_have_live(live, provenance.may_roots(*enum_write_variant.object()))
    };
    if needed {
        return false;
    }

    InstInserter::at_location(CursorLocation::At(inst)).remove_inst(func);
    true
}

fn roots_have_live(live: &LiveLeafMap, roots: MayRootSet<'_>) -> bool {
    let Some(roots) = roots.exhaustive_known_roots() else {
        return true;
    };
    roots.iter().any(|root| root_has_live(live, root.value()))
}

fn root_has_live(live: &LiveLeafMap, root: ValueId) -> bool {
    live.get(&root).is_some_and(|entry| !entry.is_empty())
}

fn ends_with_return(func: &Function, block: BlockId) -> bool {
    func.layout
        .last_inst_of(block)
        .is_some_and(|inst| func.dfg.downcast::<&control_flow::Return>(inst).is_some())
}

/// Identifies `(preheader, header)` loop-entry edges on which every iteration
/// of a counted loop unconditionally overwrites a fresh, non-escaping,
/// single-instance whole-array object, whose loop body is an acyclic DAG
/// containing no `may_transfer_control()` instructions and no reads, captures,
/// or unreadable effects overlapping the root.
fn collect_complete_loop_overwrites(
    func: &Function,
    cfg: &ControlFlowGraph,
    tracked: &SecondaryMap<ValueId, Option<TrackedObject>>,
    accesses: &ObjectAccessFacts,
    inst_effects: &mut FxHashMap<InstId, ObjectInstEffects>,
    object_effects: Option<&ObjectEffectSummaryMap>,
) -> FxHashMap<(BlockId, BlockId), SmallVec<[ValueId; 2]>> {
    let mut kills: FxHashMap<(BlockId, BlockId), SmallVec<[ValueId; 2]>> = FxHashMap::default();
    let has_obj_index = func
        .layout
        .iter_all_insts()
        .any(|inst| func.dfg.downcast::<&data::ObjIndex>(inst).is_some());
    if !has_obj_index || !cfg_scc::has_cycle(cfg) {
        return kills;
    }

    let mut domtree = DomTree::new();
    domtree.compute(cfg);
    let mut lpt = LoopTree::new();
    lpt.compute(cfg, &domtree);

    for lp in lpt.loops() {
        if !lpt.children(lp).is_empty() {
            continue;
        }
        let loop_blocks: Vec<BlockId> = lpt.iter_blocks_post_order(cfg, lp).collect();
        if loop_blocks.is_empty() || loop_blocks.iter().any(|&b| !domtree.is_reachable(b)) {
            continue;
        }

        let bivs = detect_basic_ivs_for_loop(func, lp, cfg, &lpt);
        if bivs.is_empty() {
            continue;
        }
        let header = lpt.loop_header(lp);
        let preheader = bivs[0].preheader;
        let latch = bivs[0].latch;
        if !domtree.is_reachable(preheader)
            || !domtree.is_reachable(header)
            || !domtree.is_reachable(latch)
        {
            continue;
        }
        if !is_loop_body_acyclic(cfg, &loop_blocks, &lpt, lp, latch, header) {
            continue;
        }

        let mut exit_info: Option<(BlockId, &control_flow::Br, bool, BlockId)> = None;
        let mut malformed = false;
        for &block in &loop_blocks {
            if cfg.succs_of(block).next().is_none() {
                malformed = true;
                break;
            }
            for inst in func.layout.iter_inst(block) {
                if func.dfg.effect_summary(inst).may_transfer_control() {
                    malformed = true;
                    break;
                }
            }
            if malformed {
                break;
            }

            let out_succ_count = cfg
                .succs_of(block)
                .copied()
                .filter(|&succ| !lpt.is_in_loop(succ, lp))
                .count();
            if out_succ_count == 0 {
                continue;
            }
            if exit_info.is_some() || out_succ_count != 1 {
                malformed = true;
                break;
            }
            let Some(term) = func.layout.last_inst_of(block) else {
                malformed = true;
                break;
            };
            let Some(br) = func.dfg.downcast::<&control_flow::Br>(term) else {
                malformed = true;
                break;
            };
            if br.nz_dest() == br.z_dest() {
                malformed = true;
                break;
            }
            let nz_in = lpt.is_in_loop(*br.nz_dest(), lp);
            let z_in = lpt.is_in_loop(*br.z_dest(), lp);
            if nz_in == z_in {
                malformed = true;
                break;
            }
            let stay_target = if nz_in { *br.nz_dest() } else { *br.z_dest() };
            exit_info = Some((block, br, nz_in, stay_target));
        }
        if malformed {
            continue;
        }
        let Some((exit_block, br, stay_on_true, stay_target)) = exit_info else {
            continue;
        };

        let (is_pretest, body_entry) = if exit_block == latch && stay_target == header {
            (false, header)
        } else if exit_block == header && domtree.dominates(stay_target, latch) {
            (true, stay_target)
        } else {
            continue;
        };

        let mut candidate_roots: SmallVec<[(ValueId, ObjectSlice); 2]> = SmallVec::new();
        for &block in &loop_blocks {
            if !domtree.dominates(body_entry, block) || !domtree.dominates(block, latch) {
                continue;
            }
            for inst in func.layout.iter_inst(block) {
                let Some(store) = func.dfg.downcast::<&data::ObjStore>(inst) else {
                    continue;
                };
                let dest = *store.object();
                let Some(dest_inst) = func.dfg.value_inst(dest) else {
                    continue;
                };
                let Some(obj_index) = func.dfg.downcast::<&data::ObjIndex>(dest_inst) else {
                    continue;
                };
                let root = *obj_index.object();
                let idx_val = *obj_index.index();
                let Some(alloc_inst) = func.dfg.value_inst(root) else {
                    continue;
                };
                if func.dfg.downcast::<&data::ObjAlloc>(alloc_inst).is_none()
                    || lpt.is_in_loop(func.layout.inst_block(alloc_inst), lp)
                {
                    continue;
                }
                let root_val = RootValue::new(root);
                if accesses.observed_after_return(root_val) || !accesses.single_instance(root_val) {
                    continue;
                }
                let Some(root_slice) = whole_root_slice_for_value(tracked, root) else {
                    continue;
                };
                if root_slice.total_leaves == 0 {
                    continue;
                }
                let Some(CompoundType::Array { elem, len }) =
                    objref_element_ty(func.ctx(), func.dfg.value_ty(root))
                        .and_then(|ty| ty.resolve_compound(func.ctx()))
                else {
                    continue;
                };
                if len == 0
                    || objref_element_ty(func.ctx(), func.dfg.value_ty(dest)) != Some(elem)
                    || func.dfg.value_ty(*store.value()) != elem
                {
                    continue;
                }

                let iv_matches = bivs.iter().any(|biv| {
                    if !func
                        .dfg
                        .value_const_imm(biv.init)
                        .is_some_and(Immediate::is_zero)
                    {
                        return false;
                    }
                    if biv.step.direction() != Some((true, U256::one())) {
                        return false;
                    }
                    if !loop_index_matches_biv(func, idx_val, biv) {
                        return false;
                    }
                    let tested_val = if is_pretest { biv.phi } else { biv.step_value };
                    exit_branch_matches_exact_extent(
                        func,
                        br,
                        stay_on_true,
                        tested_val,
                        func.dfg.value_ty(biv.phi),
                        len,
                    )
                });
                if !iv_matches {
                    continue;
                }
                if !candidate_roots.iter().any(|&(r, _)| r == root) {
                    candidate_roots.push((root, root_slice));
                }
            }
        }

        for (root, root_slice) in candidate_roots {
            let mut has_overlap = false;
            'check_blocks: for &block in &loop_blocks {
                for inst in func.layout.iter_inst(block) {
                    let effects = inst_effects
                        .entry(inst)
                        .or_insert_with(|| accesses.effects(func, inst, object_effects));
                    if effects
                        .reads
                        .iter()
                        .any(|&access| accesses.may_overlap(access, root_slice))
                        || effects
                            .captures
                            .iter()
                            .flat_map(|(_, srcs)| srcs.iter())
                            .any(|&access| accesses.may_overlap(access, root_slice))
                        || effects
                            .unreadable
                            .iter()
                            .any(|&access| accesses.may_overlap(access, root_slice))
                    {
                        has_overlap = true;
                        break 'check_blocks;
                    }
                }
            }
            if !has_overlap {
                let entry = kills.entry((preheader, header)).or_default();
                if !entry.contains(&root) {
                    entry.push(root);
                }
            }
        }
    }

    kills
}

fn is_loop_body_acyclic(
    cfg: &ControlFlowGraph,
    loop_blocks: &[BlockId],
    lpt: &LoopTree,
    lp: Loop,
    latch: BlockId,
    header: BlockId,
) -> bool {
    let mut post_order_index: FxHashMap<BlockId, usize> =
        FxHashMap::with_capacity_and_hasher(loop_blocks.len(), Default::default());
    for (idx, &block) in loop_blocks.iter().enumerate() {
        post_order_index.insert(block, idx);
    }
    loop_blocks.iter().enumerate().all(|(idx, &block)| {
        cfg.succs_of(block)
            .copied()
            .filter(|&succ| lpt.is_in_loop(succ, lp) && !(block == latch && succ == header))
            .all(|succ| post_order_index.get(&succ).is_some_and(|&s| s < idx))
    })
}

fn loop_index_matches_biv(func: &Function, idx_val: ValueId, biv: &BasicInductionVar) -> bool {
    idx_val == biv.phi
        || func
            .dfg
            .value_inst(idx_val)
            .and_then(|inst| func.dfg.downcast::<&cast::Zext>(inst))
            .is_some_and(|zext| *zext.from() == biv.phi)
}

fn exit_branch_matches_exact_extent(
    func: &Function,
    br: &control_flow::Br,
    stay_on_true: bool,
    tested_val: ValueId,
    iv_ty: Type,
    len: usize,
) -> bool {
    if len == 0 {
        return false;
    }
    let NormalizedCond::Compare {
        kind,
        lhs,
        rhs,
        invert,
    } = normalize_condition(func, &RangeEnv::default(), *br.cond())
    else {
        return false;
    };
    let stay = stay_on_true ^ invert;
    let (iv_on_left, bound) = if lhs == tested_val && rhs != tested_val {
        (true, rhs)
    } else if rhs == tested_val && lhs != tested_val {
        (false, lhs)
    } else {
        return false;
    };
    if func.dfg.value_ty(bound) != iv_ty {
        return false;
    }
    let Some(bound_imm) = func.dfg.value_const_imm(bound) else {
        return false;
    };

    let (signed, inclusive) = match kind {
        BinaryInstKind::Ne | BinaryInstKind::Eq => {
            if (kind == BinaryInstKind::Ne) != stay {
                return false;
            }
            (false, false)
        }
        BinaryInstKind::Lt | BinaryInstKind::Le | BinaryInstKind::Slt | BinaryInstKind::Sle => {
            let strict = matches!(kind, BinaryInstKind::Lt | BinaryInstKind::Slt);
            let signed = matches!(kind, BinaryInstKind::Slt | BinaryInstKind::Sle);
            let (upward, strict) = if stay {
                (iv_on_left, strict)
            } else {
                (!iv_on_left, !strict)
            };
            if !upward {
                return false;
            }
            (signed, !strict)
        }
        _ => return false,
    };

    if !iv_ty.is_integral() {
        return false;
    }
    let bits = type_bits(iv_ty);
    let max_unsigned = type_mask(iv_ty);
    let target = U256::from(len);
    let expected = if inclusive {
        target - U256::one()
    } else {
        target
    };
    if signed {
        if bits < 2 || target > (max_unsigned >> 1usize) || bound_imm.is_negative() {
            return false;
        }
    } else if target > max_unsigned {
        return false;
    }
    imm_to_unsigned(bound_imm) == expected
}

#[cfg(test)]
mod tests {
    use crate::test_support::{dump_func, lookup_func, parse_test_module};
    use std::slice;

    use super::*;
    use crate::transform::aggregate::{compute_object_effect_summaries, provenance::Projection};
    use sonatina_ir::{Type, ir_writer::FuncWriter, module::FuncRef};

    use sonatina_verifier::{VerificationLevel, VerifierConfig, verify_module};

    #[test]
    fn indexed_availability_matches_flat_alias_invalidation() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"
func private %f(v0.objref<[i256; 16]>, v1.objref<[i256; 16]>, v2.[i256; 2]) -> objref<[i256; 16]> {
block0:
    v3.objref<[i256; 16]> = obj.alloc [i256; 16];
    v4.objref<[i256; 16]> = obj.alloc [i256; 16];
    return v3;
}
"#,
        );
        module.func_store.view(lookup_func(&module, "f"), |func| {
            let accesses = ObjectAccessFacts::new(func, None);
            let mut roots = func.arg_values[..2].to_vec();
            roots.extend(
                func.layout
                    .iter_inst(func.layout.entry_block().unwrap())
                    .filter_map(|inst| func.dfg.inst_result(inst)),
            );
            let pair = func.dfg.value_ty(func.arg_values[2]);
            let mut seed = AvailableMap::default();
            for &root in &roots {
                seed.extend((0..16).step_by(2).flat_map(|first_leaf| {
                    [
                        (
                            ObjectSlice {
                                root,
                                first_leaf,
                                leaf_count: 2,
                                total_leaves: 16,
                                ty: pair,
                            },
                            func.arg_values[2],
                        ),
                        (
                            ObjectSlice {
                                root,
                                first_leaf,
                                leaf_count: 0,
                                total_leaves: 16,
                                ty: Type::Unit,
                            },
                            func.arg_values[2],
                        ),
                    ]
                }));
            }
            let mut writes = vec![ObjectAccess::Unknown, ObjectAccess::External];
            for &root in &roots {
                writes.push(ObjectAccess::Root(RootValue::new(root)));
                for first_leaf in 0..=16 {
                    for leaf_count in [0, 1, 2, 4, 16] {
                        if first_leaf + leaf_count <= 16 {
                            let projection = Projection {
                                root_value: RootValue::new(root),
                                slice: shape::AggregateSlice {
                                    ty: pair,
                                    first_leaf,
                                    leaf_count,
                                },
                            };
                            writes.push(ObjectAccess::Exact(projection));
                            writes.push(ObjectAccess::Within(projection));
                        }
                    }
                }
            }
            let mut layout = shape::AggregateLayoutCache::default();
            // An unindexed model: drop every overlapped slice, keeping the parts
            // an exact write of its own root leaves.
            let mut flat_invalidate = |flat: &mut FxHashMap<ObjectSlice, Available>,
                                       write: ObjectAccess| {
                let overlapped: Vec<_> = flat
                    .iter()
                    .filter(|&(&slice, _)| accesses.may_overlap(write, slice))
                    .map(|(&slice, &available)| (slice, available))
                    .collect();
                for (slice, available) in overlapped {
                    flat.remove(&slice);
                    let (ObjectAccess::Exact(projection) | ObjectAccess::Within(projection)) =
                        write
                    else {
                        continue;
                    };
                    if projection.root_value.value() != slice.root {
                        continue;
                    }
                    let first = projection.slice.first_leaf;
                    let write = (first, first + projection.slice.leaf_count);
                    for part in parts_outside(slice, write, false, func.ctx(), &mut layout)
                        .unwrap_or_default()
                    {
                        flat.insert(part, available);
                    }
                }
            };
            let mut invalidate_layout = shape::AggregateLayoutCache::default();
            let original: FxHashMap<_, _> = seed
                .iter()
                .map(|(&slice, &available)| (slice, available))
                .collect();
            for &write in &writes {
                let mut indexed = seed.clone();
                let mut flat = original.clone();
                indexed.invalidate(&[write], &accesses, func.ctx(), &mut invalidate_layout);
                flat_invalidate(&mut flat, write);
                assert_eq!(
                    indexed
                        .iter()
                        .map(|(&slice, &available)| (slice, available))
                        .collect::<FxHashMap<_, _>>(),
                    flat,
                    "{write:?}"
                );
                for slice in original.keys() {
                    assert_eq!(indexed.get(slice), flat.get(slice), "{write:?} {slice:?}");
                }
                // CFG meets preserve the same typed facts independent of order.
                let met = meet_forward([seed.clone(), indexed].into_iter());
                assert_eq!(
                    met.iter()
                        .map(|(&slice, &available)| (slice, available))
                        .collect::<FxHashMap<_, _>>(),
                    flat.into_iter()
                        .filter(|(slice, available)| original.get(slice) == Some(available))
                        .collect::<FxHashMap<_, _>>()
                );
            }
            let mut indexed = seed.clone();
            let mut flat = original;
            for &write in &writes {
                indexed.invalidate(&[write], &accesses, func.ctx(), &mut invalidate_layout);
                flat_invalidate(&mut flat, write);
                if let ObjectAccess::Exact(projection) = write {
                    let slice = accesses.projection_slice(projection);
                    let value = func.arg_values[2];
                    indexed.extend([(slice, value)]);
                    flat.insert(
                        slice,
                        Available {
                            value,
                            source: slice,
                        },
                    );
                }
                assert_eq!(
                    indexed
                        .iter()
                        .map(|(&slice, &available)| (slice, available))
                        .collect::<FxHashMap<_, _>>(),
                    flat,
                    "sequential write {write:?}"
                );
            }
            let mut indexed = seed.clone();
            indexed.invalidate(&[], &accesses, func.ctx(), &mut invalidate_layout);
            assert!(indexed == seed);
            // Batched effects must behave like their individual transfers.
            indexed.invalidate(&writes, &accesses, func.ctx(), &mut invalidate_layout);
            assert_eq!(indexed.iter().count(), 0);
        });
    }

    fn run_with_effects(module: &sonatina_ir::Module, func_ref: FuncRef) {
        let object_effects = compute_object_effect_summaries(module);
        let local_object_args = crate::transform::aggregate::collect_local_object_arg_info(module);
        module.func_store.modify(func_ref, |func| {
            ObjectLoadStore::default().run_for_func(
                func_ref,
                func,
                &local_object_args,
                &object_effects,
            );
        });
    }

    #[test]
    fn sparse_liveness_preserves_capture_demand_and_only_kills_exact_writes() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"
func private %maybe_write(v0.objref<objref<i256>>, v1.objref<i256>, v2.i1) {
block0:
    br v2 block1 block2;
block1:
    obj.store v0 v1;
    jump block2;
block2:
    return;
}
func private %f(v0.objref<[objref<i256>; 1000000000]>, v1.objref<objref<i256>>, v2.i1) {
block0:
    v3.objref<i256> = obj.alloc i256;
    v4.objref<objref<i256>> = obj.index v0 500000000.i64;
    obj.store v4 v3;
    call %maybe_write v4 v3 v2;
    return;
}
"#,
        );
        let report = verify_module(&module, &VerifierConfig::for_level(VerificationLevel::Full));
        assert!(report.is_ok(), "{report}");
        let summaries = compute_object_effect_summaries(&module);
        module.func_store.view(lookup_func(&module, "f"), |func| {
            let accesses = ObjectAccessFacts::new(func, Some(&summaries));
            let tracked = accesses.tracked_all(func, &mut shape::AggregateLayoutCache::default());
            let insts: Vec<_> = func
                .layout
                .iter_inst(func.layout.entry_block().unwrap())
                .collect();
            let source = func.dfg.inst_result(insts[0]).unwrap();
            let root = func.arg_values[0];
            let alias = func.arg_values[1];
            let store = accesses.effects(func, insts[2], Some(&summaries));
            let call = accesses.effects(func, insts[3], Some(&summaries));
            let mut live = LiveLeafMap::default();
            mark_root_live(&mut live, root, 1000000000);
            mark_root_live(&mut live, alias, 1);

            transfer_backward_effects(func, &tracked, &accesses, &call, &mut live);
            assert_eq!(live[&root].ranges(), slice::from_ref(&(0..1000000000)));
            assert_eq!(live[&alias].ranges(), slice::from_ref(&(0..1)));
            // Clear the source demand to test the direct capture independently.
            live.remove(&source);
            transfer_backward_effects(func, &tracked, &accesses, &store, &mut live);
            assert_eq!(live[&root].ranges(), &[0..500000000, 500000001..1000000000]);
            assert_eq!(live[&alias].ranges(), slice::from_ref(&(0..1)));
            assert_eq!(live[&source].ranges(), slice::from_ref(&(0..1)));

            let mut sibling = LiveLeafMap::default();
            mark_live_slice(
                &mut sibling,
                ObjectSlice {
                    leaf_count: 1,
                    ..whole_root_slice_for_value(&tracked, root).unwrap()
                },
            );
            transfer_backward_effects(func, &tracked, &accesses, &store, &mut sibling);
            assert_eq!(sibling.len(), 1);
            assert_eq!(sibling[&root].ranges(), slice::from_ref(&(0..1)));
        });
    }

    #[test]
    fn aggregate_argument_writes_invalidate_caller_loads() {
        let module = parse_test_module(
            r#"target = "evm-ethereum-osaka"
type @Wrapper = { objref<i256> };
func inline(never) private %overwrite(v0.@Wrapper) {
block0:
 v1.objref<i256> = extract_value v0 0.i8;
 obj.store v1 22.i256;
 return;
}
func public %entry() -> i256 {
block0:
 v0.objref<i256> = obj.alloc i256;
 v1.@Wrapper = agg.make @Wrapper v0;
 obj.store v0 11.i256;
 call %overwrite v1;
 v2.i256 = obj.load v0;
 return v2;
}
"#,
        );
        let entry = lookup_func(&module, "entry");
        run_with_effects(&module, entry);
        module.func_store.view(entry, |func| {
            let dumped = FuncWriter::new(entry, func).dump_string();
            assert!(dumped.contains("obj.load"), "{dumped}");
            assert!(dumped.contains("obj.store"), "{dumped}");
        });
    }

    #[test]
    fn forwards_local_object_arg_field_store_then_load() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @pair = { i256, i256 };

func private %f(v0.objref<@pair>, v1.i256) -> i256 {
    block0:
        v2.objref<i256> = obj.proj v0 0.i8;
        obj.store v2 v1;
        v3.i256 = obj.load v2;
        return v3;
}
"#,
        );
        let func_ref = lookup_func(&module, "f");
        run_with_effects(&module, func_ref);

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            assert!(
                !dumped.contains("obj.load"),
                "local object arg load should be forwarded:\n{dumped}"
            );
            assert!(
                dumped.contains("obj.store v2 v1;"),
                "local object arg mutation must remain visible to the caller:\n{dumped}"
            );
            assert!(
                dumped.contains("return v1;"),
                "forwarded local object arg result should return the stored scalar:\n{dumped}"
            );
        });
    }

    #[test]
    fn forwards_field_store_across_dynamic_index_store_to_sibling_array() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @state = { [i256; 4], i256 };

func private %f(v0.objref<@state>, v1.i256, v2.i256) -> i256 {
    block0:
        v3.objref<i256> = obj.proj v0 1.i8;
        v4.objref<[i256; 4]> = obj.proj v0 0.i8;
        v5.objref<i256> = obj.index v4 0.i8;
        obj.store v3 v1;
        obj.store v5 v1;
        v6.objref<i256> = obj.index v4 v2;
        obj.store v6 7.i256;
        v7.i256 = obj.load v3;
        v8.i256 = obj.load v5;
        v9.i256 = add v7 v8;
        return v9;
}
"#,
        );
        let func_ref = lookup_func(&module, "f");
        run_with_effects(&module, func_ref);

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            assert!(
                !dumped.contains("obj.load v3"),
                "a store into the array leaves the sibling field available:\n{dumped}"
            );
            assert!(
                dumped.contains("v8.i256 = obj.load v5;"),
                "the dynamic index may select element 0:\n{dumped}"
            );
        });
    }

    #[test]
    fn forwards_local_object_arg_enum_field_store_then_load_without_lowering() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @option_i256 = enum {
    #None,
    #Some(i256),
};

type @wrapper = { @option_i256, i256 };

func private %f(v0.objref<@wrapper>, v1.i256) -> @option_i256 {
    block0:
        v2.@option_i256 = enum.make @option_i256 #Some (v1);
        v3.objref<@option_i256> = obj.proj v0 0.i8;
        obj.store v3 v2;
        v4.@option_i256 = obj.load v3;
        return v4;
}
"#,
        );
        let func_ref = lookup_func(&module, "f");
        run_with_effects(&module, func_ref);

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            assert!(
                !dumped.contains("obj.load"),
                "enum field load should be forwarded without pre-lowering:\n{dumped}"
            );
            assert!(
                dumped.contains("obj.store v3 v2;"),
                "enum field store must remain visible to the caller:\n{dumped}"
            );
            assert!(
                dumped.contains("return v2;"),
                "forwarded enum field result should return the stored enum value:\n{dumped}"
            );
        });
    }

    #[test]
    fn summary_read_only_call_preserves_forwarding() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @pair = { i256, i256 };

func private %peek(v0.objref<@pair>) -> i256 {
    block0:
        v1.objref<i256> = obj.proj v0 0.i8;
        v2.i256 = obj.load v1;
        return v2;
}

func private %f(v0.objref<@pair>, v1.i256) -> i256 {
    block0:
        v2.objref<i256> = obj.proj v0 0.i8;
        obj.store v2 v1;
        v3.i256 = call %peek v0;
        v4.i256 = obj.load v2;
        return v4;
}
"#,
        );
        let func_ref = lookup_func(&module, "f");
        run_with_effects(&module, func_ref);

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            assert!(
                dumped.contains("call %peek v0;"),
                "call should remain:\n{dumped}"
            );
            assert!(
                !dumped.contains("obj.load v2"),
                "read-only call should not kill forwarding:\n{dumped}"
            );
            assert!(
                dumped.contains("return v1;"),
                "forwarded value should survive the call:\n{dumped}"
            );
        });
    }

    #[test]
    fn summary_write_one_field_only_kills_that_field() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @pair = { i256, i256 };

func private %write_second(v0.objref<@pair>, v1.i256) {
    block0:
        v2.objref<i256> = obj.proj v0 1.i8;
        obj.store v2 v1;
        return;
}

func private %f(v0.objref<@pair>, v1.i256, v2.i256) -> i256 {
    block0:
        v3.objref<i256> = obj.proj v0 0.i8;
        obj.store v3 v1;
        v4.objref<i256> = obj.proj v0 1.i8;
        obj.store v4 v2;
        call %write_second v0 9.i256;
        v5.i256 = obj.load v3;
        return v5;
}
"#,
        );
        let func_ref = lookup_func(&module, "f");
        run_with_effects(&module, func_ref);

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            assert!(
                !dumped.contains("obj.load v3"),
                "callee write to field 1 should not kill field 0 availability:\n{dumped}"
            );
            assert!(
                dumped.contains("return v1;"),
                "field 0 load should still forward:\n{dumped}"
            );
        });
    }

    #[test]
    fn summary_write_one_field_keeps_rest_of_whole_store() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @triple = { i256, i256, i256 };

func private %write_second(v0.objref<@triple>, v1.i256) {
    block0:
        v2.objref<i256> = obj.proj v0 1.i8;
        obj.store v2 v1;
        return;
}

func private %f(v0.objref<@triple>, v1.@triple) -> i256 {
    block0:
        obj.store v0 v1;
        call %write_second v0 9.i256;
        v2.objref<i256> = obj.proj v0 0.i8;
        v3.i256 = obj.load v2;
        v4.objref<i256> = obj.proj v0 1.i8;
        v5.i256 = obj.load v4;
        v6.objref<i256> = obj.proj v0 2.i8;
        v7.i256 = obj.load v6;
        v8.i256 = add v3 v5;
        v9.i256 = add v8 v7;
        return v9;
}
"#,
        );
        let func_ref = lookup_func(&module, "f");
        run_with_effects(&module, func_ref);

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            assert!(
                dumped.contains("extract_value v1 0.i256")
                    && dumped.contains("extract_value v1 2.i256"),
                "fields the callee leaves should forward from the whole store:\n{dumped}"
            );
            assert_eq!(
                dumped.matches("obj.load").count(),
                1,
                "only the field the callee writes should still load:\n{dumped}"
            );
        });
    }

    #[test]
    fn whole_store_narrows_to_fields_read_later() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @triple = { i256, i256, i256 };

func private %read_outer(v0.objref<@triple>) -> i256 {
    block0:
        v1.objref<i256> = obj.proj v0 0.i8;
        v2.i256 = obj.load v1;
        v3.objref<i256> = obj.proj v0 2.i8;
        v4.i256 = obj.load v3;
        v5.i256 = add v2 v4;
        return v5;
}

func private %f(v0.@triple) -> i256 {
    block0:
        v1.objref<@triple> = obj.alloc @triple;
        obj.store v1 v0;
        v2.i256 = call %read_outer v1;
        return v2;
}
"#,
        );
        let func_ref = lookup_func(&module, "f");
        run_with_effects(&module, func_ref);

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            assert!(
                !dumped.contains("obj.store v1 v0;"),
                "the whole store writes a field nothing reads:\n{dumped}"
            );
            assert!(
                dumped.contains("extract_value v0 0.i256")
                    && dumped.contains("extract_value v0 2.i256")
                    && !dumped.contains("extract_value v0 1.i256"),
                "only the fields the callee reads should be stored:\n{dumped}"
            );
            assert_eq!(dumped.matches("obj.store").count(), 2, "{dumped}");
        });
    }

    #[test]
    fn nested_field_store_keeps_rest_of_whole_store() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @pair = { i256, i256 };
type @outer = { i256, @pair };

func private %f(v0.objref<@outer>, v1.@outer, v2.i256) -> i256 {
    block0:
        obj.store v0 v1;
        v3.objref<@pair> = obj.proj v0 1.i8;
        v4.objref<i256> = obj.proj v3 1.i8;
        obj.store v4 v2;
        v5.objref<i256> = obj.proj v0 0.i8;
        v6.i256 = obj.load v5;
        v7.objref<i256> = obj.proj v3 0.i8;
        v8.i256 = obj.load v7;
        v9.i256 = obj.load v4;
        v10.i256 = add v6 v8;
        v11.i256 = add v10 v9;
        return v11;
}
"#,
        );
        let func_ref = lookup_func(&module, "f");
        run_with_effects(&module, func_ref);

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            assert!(
                !dumped.contains("obj.load"),
                "every load should forward from the whole store or the field store:\n{dumped}"
            );
        });
    }

    #[test]
    fn summary_propagates_transitively_through_nested_calls() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @pair = { i256, i256 };

func private %leaf(v0.objref<@pair>) -> i256 {
    block0:
        v1.objref<i256> = obj.proj v0 0.i8;
        v2.i256 = obj.load v1;
        return v2;
}

func private %mid(v0.objref<@pair>) -> i256 {
    block0:
        v1.i256 = call %leaf v0;
        return v1;
}

func private %f(v0.objref<@pair>, v1.i256) -> i256 {
    block0:
        v2.objref<i256> = obj.proj v0 0.i8;
        obj.store v2 v1;
        v3.i256 = call %mid v0;
        v4.i256 = obj.load v2;
        return v4;
}
"#,
        );
        let func_ref = lookup_func(&module, "f");
        run_with_effects(&module, func_ref);

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            assert!(
                !dumped.contains("obj.load v2"),
                "transitive read-only summary should preserve forwarding:\n{dumped}"
            );
            assert!(
                dumped.contains("return v1;"),
                "transitive summary should keep stored value available:\n{dumped}"
            );
        });
    }

    #[test]
    fn fresh_return_summary_tracks_returned_root() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @pair = { i256, i256 };

func private %make_pair() -> objref<@pair> {
    block0:
        v0.objref<@pair> = obj.alloc @pair;
        return v0;
}

func private %f(v0.i256) -> i256 {
    block0:
        v1.objref<@pair> = call %make_pair;
        v2.objref<i256> = obj.proj v1 0.i8;
        obj.store v2 v0;
        v3.i256 = obj.load v2;
        return v3;
}
"#,
        );
        let func_ref = lookup_func(&module, "f");
        run_with_effects(&module, func_ref);

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            assert!(
                !dumped.contains("obj.load v2"),
                "fresh-return helper result should become a tracked root:\n{dumped}"
            );
            assert!(
                dumped.contains("return v0;"),
                "store/load on fresh call result should forward:\n{dumped}"
            );
        });
    }

    #[test]
    fn incomplete_phi_read_summary_keeps_precall_store_live() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @pair = { i256, i256 };

declare external %mystery() -> objref<@pair>;

func private %read_maybe(v0.i1, v1.objref<@pair>) -> i256 {
block0:
    br v0 block1 block2;

block1:
    jump block3;

block2:
    v2.objref<@pair> = call %mystery;
    jump block3;

block3:
    v3.objref<@pair> = phi (v1 block1) (v2 block2);
    v4.objref<i256> = obj.proj v3 0.i8;
    v5.i256 = obj.load v4;
    return v5;
}

func private %main(v0.i1, v1.objref<@pair>, v2.i256) -> i256 {
block0:
    v3.objref<i256> = obj.proj v1 0.i8;
    obj.store v3 v2;
    v4.i256 = call %read_maybe v0 v1;
    return v4;
}
"#,
        );
        let func_ref = lookup_func(&module, "main");
        run_with_effects(&module, func_ref);

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            assert!(
                dumped.contains("obj.store v3 v2;"),
                "pre-call store must stay live when callee may read the arg through incomplete provenance:\n{dumped}"
            );
        });
    }

    #[test]
    fn inexact_fresh_call_read_summary_keeps_precall_store_live() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @cell = { i256 };
type @take = { objref<i256> };

func private %take(v0.objref<@cell>) -> objref<@take> {
block0:
    v1.objref<@take> = obj.alloc @take;
    v2.objref<objref<i256>> = obj.proj v1 0.i8;
    v3.objref<i256> = obj.proj v0 0.i8;
    obj.store v2 v3;
    return v1;
}

func private %read_two_calls(v0.i1, v1.objref<@cell>) -> i256 {
block0:
    br v0 block1 block2;

block1:
    v2.objref<@take> = call %take v1;
    jump block3;

block2:
    v3.objref<@take> = call %take v1;
    jump block3;

block3:
    v4.objref<@take> = phi (v2 block1) (v3 block2);
    v5.objref<objref<i256>> = obj.proj v4 0.i8;
    v6.objref<i256> = obj.load v5;
    v7.i256 = obj.load v6;
    return v7;
}

func private %main(v0.i1, v1.objref<@cell>, v2.i256) -> i256 {
block0:
    v3.objref<i256> = obj.proj v1 0.i8;
    obj.store v3 v2;
    v4.i256 = call %read_two_calls v0 v1;
    return v4;
}
"#,
        );
        let func_ref = lookup_func(&module, "main");
        run_with_effects(&module, func_ref);

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            assert!(
                dumped.contains("obj.store v3 v2;"),
                "pre-call store must stay live when callee may read through inexact fresh helper roots:\n{dumped}"
            );
        });
    }

    #[test]
    fn returned_capture_chain_keeps_source_store_live() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @Take = { i256, objref<[i256; 8]> };

func private %reverse(v0.objref<[i256; 8]>) -> objref<[i256; 8]> {
block0:
    return v0;
}

func private %take(v0.i256, v1.objref<[i256; 8]>) -> objref<@Take> {
block0:
    v2.objref<@Take> = obj.alloc @Take;
    v3.objref<i256> = obj.proj v2 0.i8;
    obj.store v3 v0;
    v4.objref<objref<[i256; 8]>> = obj.proj v2 1.i8;
    obj.store v4 v1;
    return v2;
}

func private %take_get(v0.objref<@Take>, v1.i256) -> i256 {
block0:
    v2.objref<objref<[i256; 8]>> = obj.proj v0 1.i8;
    v3.objref<[i256; 8]> = obj.load v2;
    v4.objref<i256> = obj.index v3 v1;
    v5.i256 = obj.load v4;
    return v5;
}

func private %sum_last4(v0.objref<[i256; 8]>) -> i256 {
block0:
    v1.objref<[i256; 8]> = call %reverse v0;
    v2.objref<@Take> = call %take 4.i256 v1;
    v3.i256 = call %take_get v2 0.i256;
    return v3;
}

func private %main() -> i256 {
block0:
    v0.objref<[i256; 8]> = obj.alloc [i256; 8];
    v1.objref<i256> = obj.index v0 0.i256;
    obj.store v1 4.i256;
    v2.i256 = call %sum_last4 v0;
    return v2;
}
"#,
        );
        let func_ref = lookup_func(&module, "main");
        run_with_effects(&module, func_ref);

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            assert!(
                dumped.contains("obj.store v1 4.i256;"),
                "source store should stay live through returned capture chain:\n{dumped}"
            );
        });
    }

    #[test]
    fn ambiguous_return_capture_keeps_source_store_live() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @Cell = { i256 };
type @Inner = { objref<i256>, objref<i256> };
type @Outer = { @Inner, @Inner };

func private %pick(v0.i1, v1.objref<@Cell>, v2.objref<@Cell>) -> objref<@Inner> {
block0:
    v3.objref<@Outer> = obj.alloc @Outer;
    br v0 block1 block2;

block1:
    v4.objref<@Inner> = obj.proj v3 0.i8;
    v5.objref<objref<i256>> = obj.proj v4 1.i8;
    v6.objref<i256> = obj.proj v1 0.i8;
    obj.store v5 v6;
    v7.objref<objref<i256>> = obj.proj v4 0.i8;
    v8.objref<i256> = obj.proj v2 0.i8;
    obj.store v7 v8;
    jump block3;

block2:
    v9.objref<@Inner> = obj.proj v3 1.i8;
    v10.objref<objref<i256>> = obj.proj v9 0.i8;
    v11.objref<i256> = obj.proj v1 0.i8;
    obj.store v10 v11;
    v12.objref<objref<i256>> = obj.proj v9 1.i8;
    v13.objref<i256> = obj.proj v2 0.i8;
    obj.store v12 v13;
    jump block3;

block3:
    v14.objref<@Inner> = phi (v4 block1) (v9 block2);
    return v14;
}

func private %read_first(v0.objref<@Inner>) -> i256 {
block0:
    v1.objref<objref<i256>> = obj.proj v0 0.i8;
    v2.objref<i256> = obj.load v1;
    v3.i256 = obj.load v2;
    return v3;
}

func private %main(v0.i1) -> i256 {
block0:
    v1.objref<@Cell> = obj.alloc @Cell;
    v2.objref<i256> = obj.proj v1 0.i8;
    obj.store v2 4.i256;
    v3.objref<@Cell> = obj.alloc @Cell;
    v4.objref<i256> = obj.proj v3 0.i8;
    obj.store v4 9.i256;
    v5.objref<@Inner> = call %pick v0 v1 v3;
    v6.i256 = call %read_first v5;
    return v6;
}
"#,
        );
        let func_ref = lookup_func(&module, "main");
        run_with_effects(&module, func_ref);

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            assert!(
                dumped.contains("obj.store v2 4.i256;"),
                "ambiguous returned capture should keep the source store live:\n{dumped}"
            );
        });
    }

    #[test]
    fn overwritten_captured_pointer_store_becomes_dead() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @Cell = { i256 };
type @Holder = { objref<@Cell> };

func private %f(v0.i256) -> i256 {
block0:
    v1.objref<@Cell> = obj.alloc @Cell;
    v2.objref<i256> = obj.proj v1 0.i8;
    obj.store v2 11.i256;
    v3.objref<@Cell> = obj.alloc @Cell;
    v4.objref<i256> = obj.proj v3 0.i8;
    obj.store v4 v0;
    v5.objref<@Holder> = obj.alloc @Holder;
    v6.objref<objref<@Cell>> = obj.proj v5 0.i8;
    obj.store v6 v1;
    obj.store v6 v3;
    v7.objref<@Cell> = obj.load v6;
    v8.objref<i256> = obj.proj v7 0.i8;
    v9.i256 = obj.load v8;
    return v9;
}
"#,
        );
        let func_ref = lookup_func(&module, "f");
        run_with_effects(&module, func_ref);

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            assert!(
                !dumped.contains("obj.store v2 11.i256;"),
                "stale overwritten capture should not keep the first source store live:\n{dumped}"
            );
            assert!(
                dumped.contains("return v0;"),
                "precise overwritten capture provenance should let the final load collapse to the live source value:\n{dumped}"
            );
        });
    }

    #[test]
    fn unresolved_callee_reads_miss_unreached_locals() {
        // `%read` reads through a reference that is its argument or one
        // loaded from it: its reads have unresolved provenance. They reach
        // only what its argument does, so `v1`, which nothing reads, needs
        // no store.
        let module = parse_test_module(
            r#"
target = "x86_64-unknown-native"

type @Cell = { i64 };
type @Holder = { objref<@Cell> };

func private %read(v0.objref<@Holder>, v1.i1) -> i64 {
block0:
    v2.objref<objref<@Cell>> = obj.proj v0 0.i8;
    v3.objref<@Cell> = obj.load v2;
    br v1 block1 block2;
block1:
    jump block2;
block2:
    v4.objref<@Holder> = phi (v0 block0) (v0 block1);
    v5.objref<@Cell> = phi (v3 block0) (v3 block1);
    v6.objref<i64> = obj.proj v5 0.i8;
    v7.i64 = obj.load v6;
    return v7;
}

func private %f(v0.objref<@Holder>, v1.i64, v2.i1) -> i64 {
block0:
    v3.objref<@Cell> = obj.alloc @Cell;
    v4.objref<i64> = obj.proj v3 0.i8;
    obj.store v4 v1;
    v5.i64 = call %read v0 v2;
    return v5;
}
"#,
        );
        let object_effects = compute_object_effect_summaries(&module);
        let read = object_effects
            .get(&lookup_func(&module, "read"))
            .expect("read has a summary");
        assert!(read.non_arg.unknown.reads, "{read:?}");
        let func_ref = lookup_func(&module, "f");
        run_with_effects(&module, func_ref);

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            assert!(!dumped.contains("obj.store"), "{dumped}");
        });
    }

    #[test]
    fn forwards_store_into_successor_block() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @pair = { i256, i256 };

func private %f(v0.i256) -> i256 {
    block0:
        v1.objref<@pair> = obj.alloc @pair;
        v2.objref<i256> = obj.proj v1 0.i8;
        obj.store v2 v0;
        jump block1;

    block1:
        v3.objref<i256> = obj.proj v1 0.i8;
        v4.i256 = obj.load v3;
        return v4;
}
"#,
        );
        let func_ref = lookup_func(&module, "f");
        module.func_store.modify(func_ref, |func| {
            assert!(ObjectLoadStore::default().run(func))
        });

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            assert!(
                !dumped.contains("obj.load"),
                "store in predecessor should forward into successor:\n{dumped}"
            );
            assert!(
                dumped.contains("return v0;"),
                "successor should return the predecessor's stored value:\n{dumped}"
            );
        });
    }

    #[test]
    fn forwards_reads_of_zero_fields() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @pair = { i256, i256 };

func private %f(v0.i256) -> i256 {
    block0:
        v1.objref<@pair> = obj.alloc @pair;
        v2.@pair = agg.make @pair v0 0.i256;
        obj.store v1 v2;
        v3.objref<i256> = obj.proj v1 1.i8;
        v4.i256 = obj.load v3;
        v5.objref<i256> = obj.proj v1 0.i8;
        v6.i256 = obj.load v5;
        v7.i256 = add v4 v6;
        return v7;
}
"#,
        );
        let func_ref = lookup_func(&module, "f");
        module.func_store.modify(func_ref, |func| {
            ObjectLoadStore::default().run(func);
        });

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            assert!(!dumped.contains("obj.load"), "{dumped}");
        });
    }

    #[test]
    fn forwards_whole_reads_of_aggregates_with_zero_fields() {
        for field in ["0.i256", "v0"] {
            let module = parse_test_module(&format!(
                r#"
target = "evm-ethereum-osaka"

type @pair = {{i256, i256}};
type @nested = {{i256, @pair}};

func private %f(v0.i256) -> i256 {{
    block0:
        v1.objref<@nested> = obj.alloc @nested;
        v2.@pair = agg.make @pair 7.i256 0.i256;
        v3.@pair = insert_value v2 1.i8 {field};
        v5.@nested = agg.make @nested v0 v3;
        obj.store v1 v5;
        v6.@nested = obj.load v1;
        v7.@pair = extract_value v6 1.i8;
        v8.i256 = extract_value v7 1.i8;
        return v8;
}}
"#
            ));
            let func_ref = lookup_func(&module, "f");
            module.func_store.modify(func_ref, |func| {
                ObjectLoadStore::default().run(func);
            });

            let dumped = dump_func(&module, func_ref);
            assert!(!dumped.contains("obj.load"), "{field}: {dumped}");
        }
    }

    #[test]
    fn forwards_identical_pred_stores_into_join_block() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @pair = { i256, i256 };

func private %f(v0.i1, v1.i256) -> i256 {
    block0:
        v2.objref<@pair> = obj.alloc @pair;
        br v0 block1 block2;

    block1:
        v3.objref<i256> = obj.proj v2 0.i8;
        obj.store v3 v1;
        jump block3;

    block2:
        v4.objref<i256> = obj.proj v2 0.i8;
        obj.store v4 v1;
        jump block3;

    block3:
        v5.objref<i256> = obj.proj v2 0.i8;
        v6.i256 = obj.load v5;
        return v6;
}
"#,
        );
        let func_ref = lookup_func(&module, "f");
        module.func_store.modify(func_ref, |func| {
            assert!(ObjectLoadStore::default().run(func))
        });

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            assert!(
                !dumped.contains("obj.load"),
                "matching predecessor stores should meet at the join:\n{dumped}"
            );
            assert!(
                dumped.contains("return v1;"),
                "join block should forward the common stored value:\n{dumped}"
            );
        });
    }

    #[test]
    fn does_not_forward_differing_pred_stores_into_join_block() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @pair = { i256, i256 };

func private %f(v0.i1, v1.i256, v2.i256) -> i256 {
    block0:
        v3.objref<@pair> = obj.alloc @pair;
        br v0 block1 block2;

    block1:
        v4.objref<i256> = obj.proj v3 0.i8;
        obj.store v4 v1;
        jump block3;

    block2:
        v5.objref<i256> = obj.proj v3 0.i8;
        obj.store v5 v2;
        jump block3;

    block3:
        v6.objref<i256> = obj.proj v3 0.i8;
        v7.i256 = obj.load v6;
        return v7;
}
"#,
        );
        let func_ref = lookup_func(&module, "f");
        module.func_store.modify(func_ref, |func| {
            assert!(!ObjectLoadStore::default().run(func))
        });

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            assert!(
                dumped.contains("obj.load v6"),
                "join should not forward when predecessor stores disagree:\n{dumped}"
            );
        });
    }

    #[test]
    fn eliminates_dead_predecessor_store_before_successor_overwrite() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @pair = { i256, i256 };

func private %use(v0.objref<@pair>) {
    block0:
        return;
}

func private %f(v0.i256, v1.i256) -> i256 {
    block0:
        v2.objref<@pair> = obj.alloc @pair;
        v3.objref<i256> = obj.proj v2 0.i8;
        obj.store v3 v0;
        jump block1;

    block1:
        v4.objref<i256> = obj.proj v2 0.i8;
        obj.store v4 v1;
        call %use v2;
        return v1;

}
"#,
        );
        let func_ref = lookup_func(&module, "f");
        module.func_store.modify(func_ref, |func| {
            assert!(ObjectLoadStore::default().run(func))
        });

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            assert_eq!(
                dumped.matches("obj.store").count(),
                1,
                "dead predecessor store should be removed:\n{dumped}"
            );
            assert!(
                dumped.contains("return v1;"),
                "successor overwrite should remain as the visible store:\n{dumped}"
            );
        });
    }

    #[test]
    fn forwards_header_store_into_loop_body() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

type @pair = { i256, i256 };

func private %f(v0.i256, v1.i1) -> i256 {
    block0:
        v2.objref<@pair> = obj.alloc @pair;
        jump block1;

    block1:
        v3.objref<i256> = obj.proj v2 0.i8;
        obj.store v3 v0;
        br v1 block2 block3;

    block2:
        v4.objref<i256> = obj.proj v2 0.i8;
        v5.i256 = obj.load v4;
        jump block1;

    block3:
        v6.objref<i256> = obj.proj v2 0.i8;
        v7.i256 = obj.load v6;
        return v7;
}
"#,
        );
        let func_ref = lookup_func(&module, "f");
        module.func_store.modify(func_ref, |func| {
            assert!(ObjectLoadStore::default().run(func))
        });

        module.func_store.view(func_ref, |func| {
            let dumped = FuncWriter::new(func_ref, func).dump_string();
            assert!(
                !dumped.contains("obj.load"),
                "header store should forward into both loop body and exit:\n{dumped}"
            );
            assert!(
                dumped.contains("return v0;"),
                "exit should return the header-stored value:\n{dumped}"
            );
        });
    }

    #[test]
    fn aggregate_native_audit_eliminates_complete_overwrite_init_only() {
        let ir_template = r#"
global private const [i32; 64] $const_region_0 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];

func public %partial(v0.i32, v1.i32) -> i32 {
block0:
    v2.objref<[i32; 64]> = obj.alloc [i32; 64];
    v6.constref<[i32; 64]> = const.ref $const_region_0;
    v7.[i32; 64] = const.load v6;
    obj.store v2 v7;
    jump block3;

block25:
    v24.i32 = and v1 63.i32;
    v25.i64 = zext v24 i64;
    v33.objref<i32> = obj.index v2 v25;
    v34.i32 = obj.load v33;
    return v34;

block3:
    v71.i32 = phi (v0 block0) (v65 block3);
    v70.i64 = phi (0.i64 block0) (v63 block3);
    v64.i32 = mul v71 1664525.i32;
    v65.i32 = add v64 1013904223.i32;
    v48.objref<i32> = obj.index v2 v70;
    obj.store v48 v65;
    v63.i64 = add v70 1.i64;
    v73.i1 = lt v63 63.i64;
    br v73 block3 block25;
}

func public %returned(v0.i32, v1.i32) -> i32 {
block0:
    v25.objref<[i32; 64]> = obj.alloc [i32; 64];
    v27.constref<[i32; 64]> = const.ref $const_region_0;
    v28.[i32; 64] = const.load v27;
    obj.store v25 v28;
    jump block12;

block12:
    v45.i32 = phi (v0 block0) (v40 block12);
    v44.i64 = phi (0.i64 block0) (v43 block12);
    v38.i32 = mul v45 1664525.i32;
    v40.i32 = add v38 1013904223.i32;
    v41.objref<i32> = obj.index v25 v44;
    obj.store v41 v40;
    v43.i64 = add v44 1.i64;
    v47.i1 = lt v43 64.i64;
    br v47 block12 block9;

block9:
    v13.i32 = and v1 63.i32;
    v14.i64 = zext v13 i64;
    v23.objref<i32> = obj.index v25 v14;
    v24.i32 = obj.load v23;
    return v24;
}

func public %written(v0.i32, v1.i32) -> i32 {
block0:
    v2.objref<[i32; 64]> = obj.alloc [i32; 64];
    v5.constref<[i32; 64]> = const.ref $const_region_0;
    v6.[i32; 64] = const.load v5;
    obj.store v2 v6;
    jump block9;

block9:
    v42.i32 = phi (v0 block0) (v37 block9);
    v41.i64 = phi (0.i64 block0) (v40 block9);
    v35.i32 = mul v42 1664525.i32;
    v37.i32 = add v35 1013904223.i32;
    v38.objref<i32> = obj.index v2 v41;
    obj.store v38 v37;
    v40.i64 = add v41 1.i64;
    v44.i1 = lt v40 64.i64;
    br v44 block9 block6;

block6:
    v16.i32 = and v1 63.i32;
    v17.i64 = zext v16 i64;
    v25.objref<i32> = obj.index v2 v17;
    v26.i32 = obj.load v25;
    return v26;
}
"#;
        let module = parse_test_module(&format!(
            "target = \"x86_64-unknown-native\"\n{ir_template}"
        ));

        let partial = lookup_func(&module, "partial");
        let returned = lookup_func(&module, "returned");
        let written = lookup_func(&module, "written");

        module.func_store.modify(partial, |func| {
            assert!(!ObjectLoadStore::default().run(func));
        });
        module.func_store.modify(returned, |func| {
            assert!(ObjectLoadStore::default().run(func));
        });
        module.func_store.modify(written, |func| {
            assert!(ObjectLoadStore::default().run(func));
        });

        let report = verify_module(&module, &VerifierConfig::for_level(VerificationLevel::Full));
        assert!(report.is_ok(), "{report}");

        module.func_store.view(partial, |func| {
            let dumped = FuncWriter::new(partial, func).dump_string();
            assert_eq!(dumped.matches("obj.store").count(), 2, "{dumped}");
            assert!(dumped.contains("const.load"), "{dumped}");
        });
        for func_ref in [returned, written] {
            module.func_store.view(func_ref, |func| {
                let dumped = FuncWriter::new(func_ref, func).dump_string();
                assert_eq!(dumped.matches("obj.store").count(), 1, "{dumped}");
                assert!(!dumped.contains("const.load"), "{dumped}");
                assert!(!dumped.contains("const.ref"), "{dumped}");
            });
        }

        for triple in ["x86_64-unknown-native", "wasm32-unknown-native"] {
            let mut pipelined = parse_test_module(&format!("target = \"{triple}\"\n{ir_template}"));
            crate::optim::Pipeline::speed().run(&mut pipelined);
            let report = verify_module(
                &pipelined,
                &VerifierConfig::for_level(VerificationLevel::Full),
            );
            assert!(report.is_ok(), "{triple}: {report}");

            let p_partial = lookup_func(&pipelined, "partial");
            let p_returned = lookup_func(&pipelined, "returned");
            let p_written = lookup_func(&pipelined, "written");
            pipelined.func_store.view(p_partial, |func| {
                let dumped = FuncWriter::new(p_partial, func).dump_string();
                assert!(
                    dumped.contains("$const_region_0"),
                    "{triple} partial should preserve constant zero-init:\n{dumped}"
                );
            });
            for func_ref in [p_returned, p_written] {
                pipelined.func_store.view(func_ref, |func| {
                    let dumped = FuncWriter::new(func_ref, func).dump_string();
                    assert!(
                        !dumped.contains("$const_region_0"),
                        "{triple} complete overwrite should drop constant zero-init:\n{dumped}"
                    );
                });
            }
        }
    }

    #[test]
    fn loop_with_will_return_udiv_helper_eliminates_whole_init() {
        let module = parse_test_module(
            r#"
target = "evm-ethereum-osaka"

func private %div_step(v0.i32, v1.i32) -> i32 {
    block0:
        v2.i32 = udiv v0 v1;
        return v2;
}

func public %caller(v0.[i32; 4], v1.i32, v2.i32) -> i32 {
    block0:
        v3.objref<[i32; 4]> = obj.alloc [i32; 4];
        obj.store v3 v0;
        jump block1;

    block1:
        v4.i64 = phi (0.i64 block0) (v7 block1);
        v5.i32 = call %div_step v1 v2;
        v6.objref<i32> = obj.index v3 v4;
        obj.store v6 v5;
        v7.i64 = add v4 1.i64;
        v8.i1 = lt v7 4.i64;
        br v8 block1 block2;

    block2:
        v9.objref<i32> = obj.index v3 2.i64;
        v10.i32 = obj.load v9;
        return v10;
}
"#,
        );
        crate::analysis::func_behavior::analyze_module(&module);
        let caller = lookup_func(&module, "caller");
        run_with_effects(&module, caller);

        let report = verify_module(&module, &VerifierConfig::for_level(VerificationLevel::Full));
        assert!(report.is_ok(), "{report}");
        module.func_store.view(caller, |func| {
            let dumped = FuncWriter::new(caller, func).dump_string();
            assert_eq!(dumped.matches("obj.store").count(), 1, "{dumped}");
        });
    }
}
