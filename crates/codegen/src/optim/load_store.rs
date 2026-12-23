use cranelift_entity::SecondaryMap;
use rustc_hash::{FxHashMap, FxHashSet};
use sonatina_ir::{
    AccessKind, AccessLoc, AddressSpaceId, ControlFlowGraph, Function, I256, InstDowncast,
    InstEffects, InstId, MemoryAccess, Type, ValueId,
    bitset::BitSet,
    inst::{
        arith::{Shl, Shr},
        control_flow,
        data::{Alloca, Memzero, Mload, Mstore},
        evm::{
            EvmCalldataCopy, EvmCalldataLoad, EvmCodeLoad, EvmInvalid, EvmKeccak256, EvmMalloc,
            EvmMloadBytes, EvmMstore8, EvmReturn, EvmReturnCode, EvmRevert, EvmRevertWord,
            EvmSelfDestruct, EvmSload, EvmSstore, EvmStop, EvmTload, EvmTstore,
        },
    },
};

use super::dead_malloc::eliminate_dead_mallocs;
use crate::transform::aggregate::{MemoryReach, ObjectEffectSummaryMap, RawObjectAccesses};
use sonatina_triple::Architecture;

mod absolute;
use absolute::{AbsoluteLocations, absolute_interval};

use crate::analysis::memory_access::{
    AliasResult, BaseObject, KeyedLocKey, LinearLocKey, LinearRangeKey, MemoryAccessAnalysis,
    RangeCoverage, TrackedLocKey, absolute_byte_range,
};

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct AvailState {
    exact: ExactAvailState,
    /// Storage keys whose fact may come from a load on some path. A write of
    /// such a fact is not redundant: see `store_is_removable`. A key matters
    /// only while `exact` holds its fact, and a meet keeps no other.
    loaded: FxHashSet<TrackedLocKey>,
}

/// The exits a block reaches. Writes to memory are visible only at an exit
/// that commits. A storage write is observable at every exit: in a static call
/// it fails the execution, which a revert, a stop or a return does not.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct ExitReach {
    committing: bool,
    /// An exit, or a call that may end the execution, is reachable.
    any: bool,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct LiveState {
    exact_live: ExactLiveSet,
    exit_live: ExactLiveSet,
    exit_ranges: FxHashSet<LinearRangeKey>,
    range_live: FxHashSet<LinearRangeKey>,
    whole_space_live: BitSet<AddressSpaceId>,
    /// Spaces where an exposed object's storage may be read: any memory but
    /// the function's own allocations.
    escaped_live: BitSet<AddressSpaceId>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct AllocaVisibility {
    local_only: FxHashSet<InstId>,
}

/// What the backward solver knows about a function for one run.
struct BackwardFacts<'a> {
    alloca_visibility: AllocaVisibility,
    objects: &'a RawObjectAccesses,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct LinearBaseKey {
    space: AddressSpaceId,
    base: BaseObject,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct ExactAvailState {
    absolute: AbsoluteLocations<ValueId>,
    linear_disjoint: FxHashMap<LinearBaseKey, FxHashMap<LinearLocKey, ValueId>>,
    linear_ambiguous: FxHashMap<LinearBaseKey, FxHashMap<LinearLocKey, ValueId>>,
    keyed: FxHashMap<KeyedLocKey, ValueId>,
}

impl ExactAvailState {
    fn get(&self, key: &TrackedLocKey) -> Option<&ValueId> {
        if absolute_interval(key).is_some() {
            return self.absolute.get(key);
        }
        match key {
            TrackedLocKey::Linear(key) => {
                let base = LinearBaseKey::new(key.space, key.base.clone());
                linear_map_for_base(self, &key.base)
                    .get(&base)
                    .and_then(|bucket| bucket.get(key))
            }
            TrackedLocKey::Keyed(key) => self.keyed.get(key),
        }
    }

    fn insert(&mut self, key: TrackedLocKey, value: ValueId) {
        if absolute_interval(&key).is_some() {
            self.absolute.insert(key, value);
            return;
        }
        match key {
            TrackedLocKey::Linear(key) => {
                let base = LinearBaseKey::new(key.space, key.base.clone());
                linear_map_for_base_mut(self, &key.base)
                    .entry(base)
                    .or_default()
                    .insert(key, value);
            }
            TrackedLocKey::Keyed(key) => {
                self.keyed.insert(key, value);
            }
        }
    }

    fn retain<F>(&mut self, mut keep: F)
    where
        F: FnMut(&TrackedLocKey, &mut ValueId) -> bool,
    {
        self.absolute.retain(&mut keep);
        retain_linear_map(&mut self.linear_disjoint, &mut keep);
        retain_linear_map(&mut self.linear_ambiguous, &mut keep);
        self.keyed.retain(|key, value| {
            let tracked = TrackedLocKey::Keyed(key.clone());
            keep(&tracked, value)
        });
    }

    fn retain_no_alias_key(&mut self, analysis: &MemoryAccessAnalysis, key: &TrackedLocKey) {
        match key {
            TrackedLocKey::Linear(key) => {
                let tracked = TrackedLocKey::Linear(key.clone());
                self.absolute.retain_candidates(
                    key.space,
                    absolute_byte_range(&key.base, key.offset, i64::from(key.bytes)),
                    |other, _| analysis.alias(other, &tracked) == AliasResult::NoAlias,
                );
                self.retain_linear_candidates(key.space, &key.base, |other, _| {
                    analysis.alias(&TrackedLocKey::Linear(other.clone()), &tracked)
                        == AliasResult::NoAlias
                });
            }
            TrackedLocKey::Keyed(key) => {
                let tracked = TrackedLocKey::Keyed(key.clone());
                self.keyed.retain(|other, _| {
                    analysis.alias(&TrackedLocKey::Keyed(other.clone()), &tracked)
                        == AliasResult::NoAlias
                });
            }
        }
    }

    fn retain_no_alias_range(&mut self, analysis: &MemoryAccessAnalysis, range: &LinearRangeKey) {
        self.absolute.retain_candidates(
            range.space,
            absolute_byte_range(&range.base, range.offset, range.bytes),
            |key, _| !analysis.range_may_alias_key(range, key),
        );
        self.retain_linear_candidates(range.space, &range.base, |key, _| {
            !analysis.range_may_alias_key(range, &TrackedLocKey::Linear(key.clone()))
        });
    }

    fn retain_linear_candidates<F>(&mut self, space: AddressSpaceId, base: &BaseObject, mut keep: F)
    where
        F: FnMut(&LinearLocKey, &mut ValueId) -> bool,
    {
        match base {
            BaseObject::Alloca(_) | BaseObject::Malloc(_) | BaseObject::Global(_) => {
                let base_key = LinearBaseKey::new(space, base.clone());
                let remove_bucket = if let Some(bucket) = self.linear_disjoint.get_mut(&base_key) {
                    bucket.retain(|key, value| keep(key, value));
                    bucket.is_empty()
                } else {
                    false
                };
                if remove_bucket {
                    self.linear_disjoint.remove(&base_key);
                }
                retain_linear_map_in_space(&mut self.linear_ambiguous, space, &mut keep);
            }
            BaseObject::Arg(_) | BaseObject::Absolute(_) | BaseObject::Unknown(_) => {
                retain_linear_map_in_space(&mut self.linear_disjoint, space, &mut keep);
                retain_linear_map_in_space(&mut self.linear_ambiguous, space, &mut keep);
            }
        }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct ExactLiveSet {
    absolute: AbsoluteLocations<()>,
    other: FxHashSet<TrackedLocKey>,
}

impl ExactLiveSet {
    fn insert(&mut self, key: TrackedLocKey) {
        if absolute_interval(&key).is_some() {
            self.absolute.insert(key, ());
        } else {
            self.other.insert(key);
        }
    }

    fn contains(&self, key: &TrackedLocKey) -> bool {
        if absolute_interval(key).is_some() {
            self.absolute.get(key).is_some()
        } else {
            self.other.contains(key)
        }
    }

    fn extend(&mut self, keys: impl IntoIterator<Item = TrackedLocKey>) {
        for key in keys {
            self.insert(key);
        }
    }

    fn into_iter(self) -> impl Iterator<Item = TrackedLocKey> {
        self.other.into_iter().chain(self.absolute.into_keys())
    }

    fn retain(&mut self, mut keep: impl FnMut(&TrackedLocKey) -> bool) {
        self.absolute.retain(|key, _| keep(key));
        self.other.retain(keep);
    }

    /// Keys that may alias an access in `space`, within `interval` if the
    /// access is absolute. Keyed accesses pass no space.
    fn candidates(
        &self,
        space: Option<AddressSpaceId>,
        interval: Option<(i64, i64)>,
    ) -> impl Iterator<Item = &TrackedLocKey> {
        self.other.iter().chain(
            self.absolute
                .candidates(space, interval)
                .map(|(key, _)| key),
        )
    }

    fn retain_candidates(
        &mut self,
        space: Option<AddressSpaceId>,
        interval: Option<(i64, i64)>,
        mut keep: impl FnMut(&TrackedLocKey) -> bool,
    ) {
        self.other.retain(|other| keep(other));
        if let Some(space) = space {
            self.absolute
                .retain_candidates(space, interval, |other, _| keep(other));
        }
    }
}

/// The space and absolute interval that select `key`'s alias candidates.
fn candidate_query(key: &TrackedLocKey) -> (Option<AddressSpaceId>, Option<(i64, i64)>) {
    match key {
        TrackedLocKey::Linear(key) => (Some(key.space), key.range().absolute_interval()),
        TrackedLocKey::Keyed(_) => (None, None),
    }
}

impl LinearBaseKey {
    fn new(space: AddressSpaceId, base: BaseObject) -> Self {
        Self { space, base }
    }
}

fn linear_map_for_base<'a>(
    state: &'a ExactAvailState,
    base: &BaseObject,
) -> &'a FxHashMap<LinearBaseKey, FxHashMap<LinearLocKey, ValueId>> {
    match base {
        BaseObject::Alloca(_) | BaseObject::Malloc(_) | BaseObject::Global(_) => {
            &state.linear_disjoint
        }
        BaseObject::Arg(_) | BaseObject::Absolute(_) | BaseObject::Unknown(_) => {
            &state.linear_ambiguous
        }
    }
}

fn linear_map_for_base_mut<'a>(
    state: &'a mut ExactAvailState,
    base: &BaseObject,
) -> &'a mut FxHashMap<LinearBaseKey, FxHashMap<LinearLocKey, ValueId>> {
    match base {
        BaseObject::Alloca(_) | BaseObject::Malloc(_) | BaseObject::Global(_) => {
            &mut state.linear_disjoint
        }
        BaseObject::Arg(_) | BaseObject::Absolute(_) | BaseObject::Unknown(_) => {
            &mut state.linear_ambiguous
        }
    }
}

fn retain_linear_map<F>(
    map: &mut FxHashMap<LinearBaseKey, FxHashMap<LinearLocKey, ValueId>>,
    keep: &mut F,
) where
    F: FnMut(&TrackedLocKey, &mut ValueId) -> bool,
{
    map.retain(|_, bucket| {
        bucket.retain(|key, value| keep(&TrackedLocKey::Linear(key.clone()), value));
        !bucket.is_empty()
    });
}

fn retain_linear_map_in_space<F>(
    map: &mut FxHashMap<LinearBaseKey, FxHashMap<LinearLocKey, ValueId>>,
    space: AddressSpaceId,
    keep: &mut F,
) where
    F: FnMut(&LinearLocKey, &mut ValueId) -> bool,
{
    map.retain(|base, bucket| {
        if base.space == space {
            bucket.retain(|key, value| keep(key, value));
        }
        !bucket.is_empty()
    });
}

#[derive(Debug, Default)]
pub struct LoadStoreSolver;

impl LoadStoreSolver {
    pub fn new() -> Self {
        Self
    }

    pub fn run(&mut self, func: &mut Function, cfg: &mut ControlFlowGraph) -> bool {
        self.run_with_effects(func, cfg, None)
    }

    pub(crate) fn run_with_effects(
        &mut self,
        func: &mut Function,
        cfg: &mut ControlFlowGraph,
        object_effects: Option<&ObjectEffectSummaryMap>,
    ) -> bool {
        let mut changed_any = false;
        let mut analysis = MemoryAccessAnalysis::new();
        // Removing loads and stores leaves object accesses as they are.
        let objects = RawObjectAccesses::new(func, object_effects);

        loop {
            cfg.compute(func);

            let mut changed = self.run_forward(func, cfg, &mut analysis, &objects);
            cfg.compute(func);
            changed |= self.run_backward(func, cfg, &mut analysis, &objects);
            changed |= eliminate_dead_mallocs(func);

            if !changed {
                return changed_any;
            }

            changed_any = true;
        }
    }

    fn run_forward(
        &mut self,
        func: &mut Function,
        cfg: &ControlFlowGraph,
        analysis: &mut MemoryAccessAnalysis,
        objects: &RawObjectAccesses,
    ) -> bool {
        let reachable = cfg.reachable_blocks();
        let order: Vec<_> = cfg
            .post_order()
            .collect::<Vec<_>>()
            .into_iter()
            .rev()
            .collect();

        let mut in_states = SecondaryMap::<sonatina_ir::BlockId, AvailState>::new();
        let mut out_states = SecondaryMap::<sonatina_ir::BlockId, AvailState>::new();
        let mut in_valid = SecondaryMap::<sonatina_ir::BlockId, bool>::new();
        let mut out_valid = SecondaryMap::<sonatina_ir::BlockId, bool>::new();
        let entry = func.layout.entry_block();
        let mut dataflow_changed = true;

        while dataflow_changed {
            dataflow_changed = false;
            for &block in &order {
                if !reachable[block] {
                    continue;
                }

                let maybe_in_state = if Some(block) == entry {
                    Some(AvailState::default())
                } else {
                    let pred_states: Vec<_> = cfg
                        .preds_of(block)
                        .copied()
                        .filter(|pred| reachable[*pred])
                        .filter(|pred| out_valid[*pred])
                        .map(|pred| out_states[pred].clone())
                        .collect();
                    (!pred_states.is_empty()).then(|| meet_forward(pred_states.into_iter()))
                };

                let Some(in_state) = maybe_in_state else {
                    if in_valid[block] {
                        in_valid[block] = false;
                        dataflow_changed = true;
                    }
                    if out_valid[block] {
                        out_valid[block] = false;
                        dataflow_changed = true;
                    }
                    continue;
                };

                if !in_valid[block] || in_states[block] != in_state {
                    in_states[block] = in_state.clone();
                    in_valid[block] = true;
                    dataflow_changed = true;
                }

                let mut state = in_state;
                let insts: Vec<_> = func.layout.iter_inst(block).collect();
                for inst in insts {
                    if !func.layout.is_inst_inserted(inst) {
                        continue;
                    }
                    transfer_forward(func, inst, analysis, objects, &mut state, None);
                }

                if !out_valid[block] || state != out_states[block] {
                    out_states[block] = state;
                    out_valid[block] = true;
                    dataflow_changed = true;
                }
            }
        }

        let mut changed = false;
        for &block in &order {
            if !reachable[block] || !in_valid[block] {
                continue;
            }

            let mut state = in_states[block].clone();
            // Earlier blocks may have deleted values present in the dataflow facts.
            // Prune once here, then validate individual forwarding candidates below.
            prune_dead_avail_state(func, analysis, &mut state);
            let mut local = BlockReads::default();
            let insts: Vec<_> = func.layout.iter_inst(block).collect();
            for inst in insts {
                if !func.layout.is_inst_inserted(inst) {
                    continue;
                }
                if transfer_forward(func, inst, analysis, objects, &mut state, Some(&mut local)) {
                    changed = true;
                }
            }
        }

        changed
    }

    fn run_backward(
        &mut self,
        func: &mut Function,
        cfg: &ControlFlowGraph,
        analysis: &mut MemoryAccessAnalysis,
        objects: &RawObjectAccesses,
    ) -> bool {
        let reachable = cfg.reachable_blocks();
        let exit_reach = block_exit_reach(func, cfg, &reachable);
        let order: Vec<_> = cfg.post_order().collect();
        func.rebuild_users();
        analysis.clear();
        let facts = BackwardFacts {
            alloca_visibility: collect_alloca_visibility(func, analysis),
            objects,
        };

        let mut in_states = SecondaryMap::<sonatina_ir::BlockId, LiveState>::new();
        let mut out_states = SecondaryMap::<sonatina_ir::BlockId, LiveState>::new();
        let mut dataflow_changed = true;

        while dataflow_changed {
            dataflow_changed = false;
            for &block in &order {
                if !reachable[block] {
                    continue;
                }

                let out_state = meet_live(
                    cfg.succs_of(block)
                        .copied()
                        .filter(|succ| reachable[*succ])
                        .map(|succ| (in_states[succ].clone(), exit_reach[succ])),
                );
                if out_state != out_states[block] {
                    out_states[block] = out_state.clone();
                    dataflow_changed = true;
                }

                let mut live = out_state;
                let insts: Vec<_> = func.layout.iter_inst(block).collect();
                for inst in insts.into_iter().rev() {
                    if !func.layout.is_inst_inserted(inst) {
                        continue;
                    }
                    transfer_backward(
                        func,
                        inst,
                        analysis,
                        &mut live,
                        exit_reach[block],
                        &facts,
                        false,
                    );
                }

                if live != in_states[block] {
                    in_states[block] = live;
                    dataflow_changed = true;
                }
            }
        }

        let mut changed = false;
        for &block in &order {
            if !reachable[block] {
                continue;
            }

            let mut live = out_states[block].clone();
            let insts: Vec<_> = func.layout.iter_inst(block).collect();
            for inst in insts.into_iter().rev() {
                if !func.layout.is_inst_inserted(inst) {
                    continue;
                }
                if transfer_backward(
                    func,
                    inst,
                    analysis,
                    &mut live,
                    exit_reach[block],
                    &facts,
                    true,
                ) {
                    changed = true;
                }
            }
        }

        changed
    }
}

fn meet_forward(states: impl Iterator<Item = AvailState>) -> AvailState {
    let states: Vec<_> = states.collect();
    let Some(mut out) = states.first().cloned() else {
        return AvailState::default();
    };

    out.exact.retain(|loc, value| {
        states[1..]
            .iter()
            .all(|state| state.exact.get(loc).copied() == Some(*value))
    });
    out.loaded = states
        .iter()
        .flat_map(|state| &state.loaded)
        .filter(|key| out.exact.get(key).is_some())
        .cloned()
        .collect();
    out
}

fn meet_live(states: impl Iterator<Item = (LiveState, ExitReach)>) -> LiveState {
    let mut out = LiveState::default();
    let mut exit_states = Vec::new();

    for (state, reach) in states {
        out.whole_space_live.union_with(&state.whole_space_live);
        out.escaped_live.union_with(&state.escaped_live);
        out.exact_live.extend(state.exact_live.into_iter());
        out.range_live.extend(state.range_live);
        exit_states.push((state.exit_live, state.exit_ranges, reach));
    }

    // Writes to memory are overwritten before every committing exit, writes to
    // storage before every exit.
    let committing: Vec<_> = exit_states
        .iter()
        .filter(|(.., reach)| reach.committing)
        .collect();
    let any: Vec<_> = exit_states.iter().filter(|(.., reach)| reach.any).collect();
    let meet_exit_live = |states: &[&(ExactLiveSet, FxHashSet<LinearRangeKey>, ExitReach)],
                          storage: bool| {
        let mut meet = states
            .first()
            .map(|state| state.0.clone())
            .unwrap_or_default();
        meet.retain(|key| {
            is_storage_key(key) == storage && states[1..].iter().all(|state| state.0.contains(key))
        });
        meet
    };
    out.exit_live = meet_exit_live(&committing, false);
    out.exit_live.extend(meet_exit_live(&any, true).into_iter());
    if let Some((_, exit_ranges, _)) = committing.first() {
        let mut exit_ranges = exit_ranges.clone();
        exit_ranges.retain(|range| {
            committing[1..]
                .iter()
                .all(|(_, ranges, _)| ranges.contains(range))
        });
        out.exit_ranges = exit_ranges;
    }

    out
}

/// Whether `key` names a storage or transient storage slot.
fn is_storage_key(key: &TrackedLocKey) -> bool {
    matches!(key, TrackedLocKey::Keyed(_))
}

fn collect_alloca_visibility(
    func: &Function,
    analysis: &mut MemoryAccessAnalysis,
) -> AllocaVisibility {
    let mut local_only = FxHashSet::default();

    for block in func.layout.iter_block() {
        for inst in func.layout.iter_inst(block) {
            if func.dfg.downcast::<&Alloca>(inst).is_some()
                && let Some(root) = func.dfg.inst_result(inst)
                && alloca_stays_local(func, inst, root, analysis)
            {
                local_only.insert(inst);
            }
        }
    }

    AllocaVisibility { local_only }
}

fn alloca_stays_local(
    func: &Function,
    root_alloca: InstId,
    root: ValueId,
    analysis: &mut MemoryAccessAnalysis,
) -> bool {
    let mut seen = FxHashSet::default();
    let mut worklist = vec![root];

    while let Some(value) = worklist.pop() {
        if !seen.insert(value) {
            continue;
        }

        for &user in func.dfg.users(value) {
            if !func.layout.is_inst_inserted(user) {
                continue;
            }
            if let Some(result) = transparent_local_addr_result(func, root_alloca, user, analysis) {
                worklist.push(result);
            } else if !uses_value_only_as_local_memory_addr(
                func,
                root_alloca,
                user,
                value,
                analysis,
            ) {
                return false;
            }
        }
    }

    true
}

fn transparent_local_addr_result(
    func: &Function,
    root_alloca: InstId,
    inst: InstId,
    analysis: &mut MemoryAccessAnalysis,
) -> Option<ValueId> {
    let [result] = func.dfg.try_inst_results(inst)? else {
        return None;
    };
    let result = *result;
    let exact = analysis.exact_local_addr(func, result)?;
    (exact.root_alloca == root_alloca).then_some(result)
}

fn uses_value_only_as_local_memory_addr(
    func: &Function,
    root_alloca: InstId,
    inst: InstId,
    value: ValueId,
    analysis: &mut MemoryAccessAnalysis,
) -> bool {
    let mut use_count = 0;
    func.dfg.inst(inst).for_each_value(&mut |operand| {
        use_count += usize::from(operand == value);
    });
    let allowed = func
        .dfg
        .effects(inst)
        .accesses
        .iter()
        .filter(|access| access_uses_local_alloca_addr(func, root_alloca, access, value, analysis))
        .count();
    use_count == allowed
}

fn access_uses_local_alloca_addr(
    func: &Function,
    root_alloca: InstId,
    access: &sonatina_ir::MemoryAccess,
    value: ValueId,
    analysis: &mut MemoryAccessAnalysis,
) -> bool {
    if access.space != func.ctx().address_spaces().default_space() {
        return false;
    }

    match access.loc {
        AccessLoc::LinearExact { addr, .. } if addr == value => {
            matches!(
                analysis.trackable_exact_loc(func, access),
                Some(TrackedLocKey::Linear(key)) if key.base == BaseObject::Alloca(root_alloca)
            )
        }
        AccessLoc::LinearRange { addr, len } if addr == value && len != value => {
            matches!(
                analysis.trackable_linear_range(func, access),
                Some(range) if range.base == BaseObject::Alloca(root_alloca)
            )
        }
        _ => false,
    }
}

/// `inst`'s memory accesses, counting an object access that may touch any
/// memory as an access at an unknown location. Accesses of exposed objects
/// alone are handled where the solver can spare the function's allocations.
fn memory_effects(func: &Function, inst: InstId, objects: &RawObjectAccesses) -> InstEffects {
    let mut effects = func.dfg.effects(inst);
    let space = func.ctx().address_spaces().default_space();
    for (kind, reaches) in [
        (AccessKind::Read, &objects.reads),
        (AccessKind::Write, &objects.writes),
    ] {
        if reaches.get(&inst) == Some(&MemoryReach::Any) {
            effects.accesses.push(MemoryAccess {
                space,
                kind,
                must_happen: false,
                loc: AccessLoc::Unknown,
            });
        }
    }
    effects
}

/// Within a block, the same SSA name always denotes the same value. This
/// also holds for a memory hash used as a slot, even though the slot can
/// change across a loop backedge and cannot enter the global value keys.
#[derive(Default)]
struct BlockReads {
    hashes: FxHashMap<(ValueId, ValueId), ValueId>,
    last_store: Option<(AddressSpaceId, ValueId, ValueId)>,
}

impl BlockReads {
    fn visit(
        &mut self,
        func: &Function,
        inst: InstId,
        effects: &InstEffects,
        objects: &RawObjectAccesses,
    ) -> Option<ValueId> {
        use sonatina_ir::isa::evm::space;

        let dfg = &func.dfg;
        if dfg.call_info(inst).is_some()
            || effects
                .accesses
                .iter()
                .any(|a| a.kind == AccessKind::Write && a.space == space::RETURNDATA)
        {
            self.hashes.clear();
            self.last_store = None;
            return None;
        }
        if objects.writes.contains_key(&inst) {
            self.hashes.clear();
        }
        for a in &effects.accesses {
            if a.kind == AccessKind::Write {
                if a.space == space::MEMORY {
                    self.hashes.clear();
                }
                if self
                    .last_store
                    .is_some_and(|(space, _, _)| space == a.space)
                {
                    self.last_store = None;
                }
            }
        }

        if let Some(store) = dfg.downcast::<&EvmSstore>(inst) {
            self.last_store = Some((space::STORAGE, *store.key(), *store.val()));
        } else if let Some(store) = dfg.downcast::<&EvmTstore>(inst) {
            self.last_store = Some((space::TRANSIENT, *store.key(), *store.val()));
        }

        let &[result] = dfg.inst_results(inst) else {
            return None;
        };
        if dfg.value_ty(result) != Type::I256 {
            return None;
        }
        if let Some(hash) = dfg.downcast::<&EvmKeccak256>(inst) {
            let known = *self
                .hashes
                .entry((*hash.addr(), *hash.len()))
                .or_insert(result);
            return (known != result).then_some(known);
        }
        let (space, key, value) = self.last_store?;
        let read = if let Some(load) = dfg.downcast::<&EvmSload>(inst) {
            (space::STORAGE, *load.key())
        } else {
            (space::TRANSIENT, *dfg.downcast::<&EvmTload>(inst)?.key())
        };
        (read == (space, key) && dfg.value_ty(value) == Type::I256).then_some(value)
    }
}

fn transfer_forward(
    func: &mut Function,
    inst: InstId,
    analysis: &mut MemoryAccessAnalysis,
    objects: &RawObjectAccesses,
    state: &mut AvailState,
    local: Option<&mut BlockReads>,
) -> bool {
    let effects = memory_effects(func, inst, objects);
    let rewrite = local.is_some();
    if let Some(local) = local
        && let Some(known) = local.visit(func, inst, &effects, objects)
    {
        let result = func
            .dfg
            .inst_result(inst)
            .expect("forwarded read has one result");
        func.dfg.change_to_alias(result, known);
        remove_inst(func, inst);
        analysis.clear();
        return true;
    }

    if let Some((key, result)) = forwardable_read(func, inst, analysis, &effects) {
        if let Some(&known) = state.exact.get(&key)
            && func.dfg.has_value(known)
        {
            if rewrite {
                func.dfg.change_to_alias(result, known);
                remove_inst(func, inst);
                analysis.clear();
                return true;
            }
            return false;
        }

        if is_storage_key(&key) {
            state.loaded.insert(key.clone());
        }
        state.exact.insert(key, result);
    }

    for access in effects
        .accesses
        .iter()
        .filter(|access| access.kind == AccessKind::Write && !access.must_happen)
    {
        kill_aliasing_access(func, state, analysis, access);
    }
    if objects.writes.get(&inst) == Some(&MemoryReach::Escaped) {
        let space = func.ctx().address_spaces().default_space();
        state
            .exact
            .retain(|key, _| key.space() != space || is_own_allocation(key));
    }

    for access in effects
        .accesses
        .iter()
        .filter(|access| access.kind == AccessKind::Write && access.must_happen)
    {
        let Some(key) = analysis.trackable_exact_loc(func, access) else {
            kill_aliasing_access(func, state, analysis, access);
            continue;
        };

        let Some(stored_value) = store_value_of_inst(func, inst, &key) else {
            kill_aliasing_key(state, analysis, &key);
            continue;
        };

        if state.exact.get(&key) == Some(&stored_value)
            && !state.loaded.contains(&key)
            && store_is_removable(func, inst)
        {
            return remove_store(func, inst, analysis, rewrite);
        }

        kill_aliasing_key(state, analysis, &key);
        state.loaded.remove(&key);
        state.exact.insert(key, stored_value);
    }

    false
}

fn transfer_backward(
    func: &mut Function,
    inst: InstId,
    analysis: &mut MemoryAccessAnalysis,
    live: &mut LiveState,
    reach: ExitReach,
    facts: &BackwardFacts,
    rewrite: bool,
) -> bool {
    // Rewriting only replaces store operands or removes stores. Neither
    // operation can delete values or allocation roots in live keys.
    let mut changed = false;
    let effects = memory_effects(func, inst, facts.objects);

    // A call that may end the execution observes every storage write before
    // it, as an exit does: none is overwritten before it.
    if call_may_end_execution(func, inst) {
        live.exit_live.retain(|key| !is_storage_key(key));
    }

    // Before an `evm_malloc` runs, its keys name an earlier object, such as
    // the previous loop iteration's, which writes after it do not overwrite.
    if func.dfg.downcast::<&EvmMalloc>(inst).is_some() {
        let base = BaseObject::Malloc(inst);
        live.exit_live
            .retain(|key| !matches!(key, TrackedLocKey::Linear(key) if key.base == base));
        live.exit_ranges.retain(|range| range.base != base);
    }

    for access in effects.accesses.iter().rev() {
        match access.kind {
            AccessKind::Read => {
                if let Some(key) = analysis.trackable_exact_loc(func, access) {
                    live.exact_live.insert(key);
                } else if let Some(range) = analysis.trackable_linear_range(func, access) {
                    live.range_live.insert(range);
                } else {
                    live.whole_space_live.insert(access.space);
                }
            }
            AccessKind::Write => {
                if let Some(key) = analysis.trackable_exact_loc(func, access) {
                    let base = match &key {
                        TrackedLocKey::Linear(key) => Some(&key.base),
                        TrackedLocKey::Keyed(_) => None,
                    };
                    let has_whole_space_live = whole_space_liveness_may_observe(
                        func,
                        live,
                        key.space(),
                        base,
                        &facts.alloca_visibility,
                    );
                    let has_exact_live = has_may_alias_live(&live.exact_live, &key, analysis);
                    let has_range_live = has_may_alias_live_range(&live.range_live, &key, analysis);
                    let reaches_exit = if is_storage_key(&key) {
                        reach.any
                    } else {
                        reach.committing
                    };
                    let live_at_exit = reaches_exit
                        && write_visible_at_committing_exit(func, key.space(), base)
                        && !has_must_alias_live(&live.exit_live, &key, analysis)
                        && !matches!(&key, TrackedLocKey::Linear(key)
                            if exit_live_covers(live, &key.range(), analysis));
                    let dead = !has_whole_space_live
                        && !has_exact_live
                        && !has_range_live
                        && !live_at_exit;

                    if dead && store_is_removable(func, inst) {
                        return remove_store(func, inst, analysis, rewrite);
                    }

                    if rewrite
                        && let TrackedLocKey::Linear(key) = &key
                        && let Some((replacement, tail)) = masked_store_tail(func, inst, key)
                        && (next_store_covers(func, inst, &tail, analysis)
                            || (!has_whole_space_live
                                && (!live_at_exit || exit_live_covers(live, &tail, analysis))
                                && !range_is_read(live, &tail, analysis)))
                    {
                        func.dfg
                            .replace_inst_preserving_results(inst, Box::new(replacement));
                        changed = true;
                    }

                    kill_must_alias_live(&mut live.exact_live, &key, analysis);
                    if let TrackedLocKey::Linear(key) = &key {
                        discharge_live_ranges(&mut live.range_live, &key.range(), analysis);
                    }
                    if live_at_exit {
                        kill_must_alias_live(&mut live.exit_live, &key, analysis);
                        live.exit_live.insert(key);
                    }
                } else if access.must_happen
                    && let Some(range) = analysis.trackable_linear_range(func, access)
                {
                    let interval = range.absolute_interval();
                    let live_at_exit = reach.committing
                        && write_visible_at_committing_exit(func, range.space, Some(&range.base))
                        && !exit_live_covers(live, &range, analysis);
                    let dead = !live_at_exit
                        && !whole_space_liveness_may_observe(
                            func,
                            live,
                            range.space,
                            Some(&range.base),
                            &facts.alloca_visibility,
                        )
                        && !range_is_read(live, &range, analysis);

                    if dead && store_is_removable(func, inst) {
                        return remove_store(func, inst, analysis, rewrite);
                    }

                    live.exact_live
                        .retain_candidates(Some(range.space), interval, |key| {
                            !matches!(key, TrackedLocKey::Linear(key)
                                if analysis.write_coverage(&key.range(), &range)
                                    == RangeCoverage::FullyCovered)
                        });
                    discharge_live_ranges(&mut live.range_live, &range, analysis);
                    if live_at_exit {
                        live.exit_ranges.insert(range);
                    }
                }
                // Any other write may leave every byte unchanged: it neither
                // reads memory nor ends a prior store's liveness.
            }
        }
    }
    if facts.objects.reads.get(&inst) == Some(&MemoryReach::Escaped) {
        live.escaped_live
            .insert(func.ctx().address_spaces().default_space());
    }

    changed
}

/// A later unknown read makes the whole address space live, even through
/// a write. Check the next effect locally before giving up on that case.
/// Each scan stops at the next store or other effect, so scans are disjoint.
fn next_store_covers(
    func: &Function,
    mut inst: InstId,
    tail: &LinearRangeKey,
    analysis: &mut MemoryAccessAnalysis,
) -> bool {
    while let Some(next) = func.layout.next_inst_of(inst) {
        if func.dfg.downcast::<&Mstore>(next).is_some() {
            return func.dfg.effects(next).accesses.iter().any(|a| {
                if a.kind != AccessKind::Write || !a.must_happen {
                    return false;
                }
                let Some(TrackedLocKey::Linear(write)) = analysis.trackable_exact_loc(func, a)
                else {
                    return false;
                };
                analysis.write_coverage(tail, &write.range()) == RangeCoverage::FullyCovered
            });
        }
        if !func.dfg.can_speculate(next) {
            break;
        }
        inst = next;
    }
    false
}

fn range_is_read(
    live: &LiveState,
    range: &LinearRangeKey,
    analysis: &MemoryAccessAnalysis,
) -> bool {
    live.exact_live
        .candidates(Some(range.space), range.absolute_interval())
        .any(|key| analysis.range_may_alias_key(range, key))
        || live
            .range_live
            .iter()
            .any(|other| analysis.ranges_may_alias(other, range))
}

/// An EVM word is big endian. Removing a pair of equal logical shifts
/// changes only the trailing bytes, leaving the store and memory expansion
/// intact. The caller must prove those bytes dead on every successor.
fn masked_store_tail(
    func: &Function,
    inst: InstId,
    key: &LinearLocKey,
) -> Option<(Mstore, LinearRangeKey)> {
    if key.bytes != 32
        || key.ty != Type::I256
        || func.ctx().triple.architecture != Architecture::Evm
    {
        return None;
    }
    let store = func.dfg.downcast::<&Mstore>(inst)?;
    // Reusing the unmasked word should eliminate the mask. Otherwise both
    // words could stay live across the store.
    if func.dfg.users_num(*store.value()) != 1 || store.addr() == store.value() {
        return None;
    }
    let mask = word_tail_mask(func, *store.value())?;
    let mut tail = key.range();
    tail.bytes = i64::from(mask.tail_bytes);
    tail.offset = tail.offset.checked_add(32 - tail.bytes)?;
    let new = Mstore::new_unchecked(func.inst_set(), *store.addr(), mask.raw, Type::I256);
    Some((new, tail))
}

/// An EVM word with its low bits cleared by equal logical shifts.
pub(crate) struct WordTailMask {
    pub raw: ValueId,
    pub shifted: ValueId,
    pub tail_bytes: u32,
}

pub(crate) fn word_tail_mask(func: &Function, value: ValueId) -> Option<WordTailMask> {
    if func.dfg.value_ty(value) != Type::I256 {
        return None;
    }
    let outer = func.dfg.downcast::<&Shl>(func.dfg.value_inst(value)?)?;
    let inner = func
        .dfg
        .downcast::<&Shr>(func.dfg.value_inst(*outer.value())?)?;
    let shift = func.dfg.value_imm(*outer.bits())?.as_i256();
    if shift != func.dfg.value_imm(*inner.bits())?.as_i256()
        || shift <= I256::zero()
        || shift >= I256::from(256)
    {
        return None;
    }
    Some(WordTailMask {
        raw: *inner.value(),
        shifted: *outer.value(),
        // Include a partially masked byte in the proof too.
        tail_bytes: (shift.trunc_to_i64() as u32).div_ceil(8),
    })
}

/// Whether `key` lies in an allocation the function makes itself, which no
/// exposed object's storage is.
fn is_own_allocation(key: &TrackedLocKey) -> bool {
    matches!(key, TrackedLocKey::Linear(key)
        if matches!(key.base, BaseObject::Alloca(_) | BaseObject::Malloc(_)))
}

fn kill_aliasing_access(
    func: &Function,
    state: &mut AvailState,
    analysis: &mut MemoryAccessAnalysis,
    access: &sonatina_ir::MemoryAccess,
) {
    if let Some(range) = analysis.trackable_linear_range(func, access) {
        state.exact.retain_no_alias_range(analysis, &range);
        return;
    }
    if let Some(key) = analysis.trackable_exact_loc(func, access) {
        state.exact.retain_no_alias_key(analysis, &key);
        return;
    }

    state
        .exact
        .retain(|key, _| !analysis.access_may_alias_key(func, access, key));
}

fn kill_aliasing_key(state: &mut AvailState, analysis: &MemoryAccessAnalysis, key: &TrackedLocKey) {
    state.exact.retain_no_alias_key(analysis, key);
}

fn prune_dead_avail_state(
    func: &Function,
    analysis: &MemoryAccessAnalysis,
    state: &mut AvailState,
) {
    state.exact.retain(|key, value| {
        func.dfg.has_value(*value) && tracked_key_is_live(func, analysis, key)
    });
}

fn tracked_key_is_live(
    func: &Function,
    analysis: &MemoryAccessAnalysis,
    key: &TrackedLocKey,
) -> bool {
    match key {
        TrackedLocKey::Linear(key) => base_object_is_live(func, &key.base),
        TrackedLocKey::Keyed(key) => analysis.key_is_live(func, key.key),
    }
}

fn base_object_is_live(func: &Function, base: &BaseObject) -> bool {
    match base {
        BaseObject::Alloca(inst) | BaseObject::Malloc(inst) => func.dfg.has_inst(*inst),
        BaseObject::Arg(value) | BaseObject::Unknown(value) => func.dfg.has_value(*value),
        BaseObject::Global(_) | BaseObject::Absolute(_) => true,
    }
}

fn has_may_alias_live(
    live: &ExactLiveSet,
    key: &TrackedLocKey,
    analysis: &MemoryAccessAnalysis,
) -> bool {
    let (space, interval) = candidate_query(key);
    live.candidates(space, interval)
        .any(|other| analysis.alias(other, key) != AliasResult::NoAlias)
}

fn has_must_alias_live(
    live: &ExactLiveSet,
    key: &TrackedLocKey,
    analysis: &MemoryAccessAnalysis,
) -> bool {
    let (space, interval) = candidate_query(key);
    live.candidates(space, interval)
        .any(|other| analysis.alias(other, key) == AliasResult::MustAlias)
}

/// Whether the stores and fills that every path writes before a committing
/// exit together overwrite all of `range`.
fn exit_live_covers(
    live: &LiveState,
    range: &LinearRangeKey,
    analysis: &MemoryAccessAnalysis,
) -> bool {
    let mut uncovered = FxHashSet::from_iter([range.clone()]);
    let stores = live
        .exit_live
        .candidates(Some(range.space), range.absolute_interval())
        .filter_map(|key| match key {
            TrackedLocKey::Linear(key) => Some(key.range()),
            TrackedLocKey::Keyed(_) => None,
        });
    for write in stores.chain(live.exit_ranges.iter().cloned()) {
        discharge_live_ranges(&mut uncovered, &write, analysis);
    }
    uncovered.is_empty()
}

fn has_may_alias_live_range(
    live: &FxHashSet<LinearRangeKey>,
    key: &TrackedLocKey,
    analysis: &MemoryAccessAnalysis,
) -> bool {
    live.iter()
        .any(|range| analysis.range_may_alias_key(range, key))
}

/// Whether an unknown read, or a read of an exposed object, can observe a
/// write to `base` in `space`. A linear write has a base; a keyed one has none.
fn whole_space_liveness_may_observe(
    func: &Function,
    live: &LiveState,
    space: AddressSpaceId,
    base: Option<&BaseObject>,
    alloca_visibility: &AllocaVisibility,
) -> bool {
    let local_alloca = space == func.ctx().address_spaces().default_space()
        && matches!(base, Some(BaseObject::Alloca(alloca))
            if alloca_visibility.local_only.contains(alloca));
    let own_allocation = matches!(base, Some(BaseObject::Alloca(_) | BaseObject::Malloc(_)));
    live.whole_space_live.contains(space) && !local_alloca
        || live.escaped_live.contains(space) && !own_allocation
}

fn kill_must_alias_live(
    live: &mut ExactLiveSet,
    key: &TrackedLocKey,
    analysis: &MemoryAccessAnalysis,
) {
    let (space, interval) = candidate_query(key);
    live.retain_candidates(space, interval, |other| {
        analysis.alias(other, key) != AliasResult::MustAlias
    });
}

/// Removes the parts of live ranges that a write of all of `write` overwrites.
fn discharge_live_ranges(
    live: &mut FxHashSet<LinearRangeKey>,
    write: &LinearRangeKey,
    analysis: &MemoryAccessAnalysis,
) {
    let ranges: Vec<_> = live.drain().collect();
    for range in ranges {
        match analysis.write_coverage(&range, write) {
            RangeCoverage::NoOverlap | RangeCoverage::Unknown => {
                live.insert(range);
            }
            RangeCoverage::FullyCovered => {}
            RangeCoverage::PartiallyCovered { before, after } => {
                if let Some(before) = before {
                    live.insert(before);
                }
                if let Some(after) = after {
                    live.insert(after);
                }
            }
        }
    }
}

fn store_value_of_inst(func: &Function, inst: InstId, key: &TrackedLocKey) -> Option<ValueId> {
    let inst_data = func.dfg.inst(inst);
    let is = func.inst_set();

    if let Some(store) = <&Mstore as InstDowncast>::downcast(is, inst_data) {
        return forwardable_store_value(func, *store.value(), key);
    }
    if let Some(store) = <&EvmMstore8 as InstDowncast>::downcast(is, inst_data) {
        return forwardable_store_value(func, *store.val(), key);
    }
    if let Some(store) = <&EvmSstore as InstDowncast>::downcast(is, inst_data) {
        return forwardable_store_value(func, *store.val(), key);
    }
    if let Some(store) = <&EvmTstore as InstDowncast>::downcast(is, inst_data) {
        return forwardable_store_value(func, *store.val(), key);
    }

    None
}

fn forwardable_store_value(
    func: &Function,
    value: ValueId,
    key: &TrackedLocKey,
) -> Option<ValueId> {
    if !func.dfg.has_value(value) {
        return None;
    }
    if func.dfg.value_ty(value) != expected_loaded_value_type(key) {
        return None;
    }

    Some(value)
}

fn expected_loaded_value_type(key: &TrackedLocKey) -> Type {
    match key {
        TrackedLocKey::Linear(key) => key.ty,
        TrackedLocKey::Keyed(_) => Type::I256,
    }
}

fn forwardable_read(
    func: &Function,
    inst: InstId,
    analysis: &mut MemoryAccessAnalysis,
    effects: &sonatina_ir::InstEffects,
) -> Option<(TrackedLocKey, ValueId)> {
    let inst_data = func.dfg.inst(inst);
    let is = func.inst_set();

    if <&Mload as InstDowncast>::downcast(is, inst_data).is_none()
        && <&EvmMloadBytes as InstDowncast>::downcast(is, inst_data).is_none()
        && <&EvmSload as InstDowncast>::downcast(is, inst_data).is_none()
        && <&EvmTload as InstDowncast>::downcast(is, inst_data).is_none()
        && <&EvmCalldataLoad as InstDowncast>::downcast(is, inst_data).is_none()
        && <&EvmCodeLoad as InstDowncast>::downcast(is, inst_data).is_none()
    {
        return None;
    }

    let access = effects
        .accesses
        .iter()
        .find(|access| access.kind == AccessKind::Read && access.must_happen)?;
    let key = analysis.trackable_exact_loc(func, access)?;
    let result = func.dfg.inst_result(inst)?;
    // A narrow EVM load truncates a whole word. It can neither reuse
    // the word as its result nor supply the word to a subsequent load.
    (func.dfg.value_ty(result) == expected_loaded_value_type(&key)).then_some((key, result))
}

/// Whether `inst` may be removed when it is dead or writes the value already
/// there. A storage write (`evm_sstore`, `evm_tstore`) halts a static call
/// exceptionally, whatever it writes, so the program without it must halt the
/// same way: a dead one is removed only if an overwrite follows on every path
/// to every exit and to every call that may end the execution (`ExitReach`),
/// and a redundant one only against a store, not a load (`AvailState::loaded`).
fn store_is_removable(func: &Function, inst: InstId) -> bool {
    let inst_data = func.dfg.inst(inst);
    let is = func.inst_set();

    <&Mstore as InstDowncast>::downcast(is, inst_data).is_some()
        || <&EvmMstore8 as InstDowncast>::downcast(is, inst_data).is_some()
        // Calldata reads are immutable and zero-padded, even at calldatasize.
        // A dead destination suffices. Returndata copies can trap on the source.
        || <&EvmCalldataCopy as InstDowncast>::downcast(is, inst_data).is_some()
        || <&Memzero as InstDowncast>::downcast(is, inst_data).is_some()
        || <&EvmSstore as InstDowncast>::downcast(is, inst_data).is_some()
        || <&EvmTstore as InstDowncast>::downcast(is, inst_data).is_some()
}

/// Removes a store found redundant or dead, when rewriting. The fixed point
/// treats the store as already removed.
fn remove_store(
    func: &mut Function,
    inst: InstId,
    analysis: &mut MemoryAccessAnalysis,
    rewrite: bool,
) -> bool {
    if rewrite {
        remove_inst(func, inst);
        analysis.clear();
    }
    rewrite
}

/// The exits each reachable block reaches.
fn block_exit_reach(
    func: &Function,
    cfg: &ControlFlowGraph,
    reachable: &SecondaryMap<sonatina_ir::BlockId, bool>,
) -> SecondaryMap<sonatina_ir::BlockId, ExitReach> {
    let committing = blocks_reaching(
        cfg,
        reachable,
        cfg.exits
            .iter()
            .copied()
            .filter(|&exit| reachable[exit] && exit_commits_visible_writes(func, exit)),
    );
    let any = blocks_reaching(
        cfg,
        reachable,
        func.layout
            .iter_block()
            .filter(|&block| reachable[block] && block_may_end_execution(func, block)),
    );

    let mut reach = SecondaryMap::new();
    for block in func.layout.iter_block() {
        reach[block] = ExitReach {
            committing: committing[block],
            any: any[block],
        };
    }
    reach
}

/// The reachable blocks from which a block of `seeds` is reachable.
fn blocks_reaching(
    cfg: &ControlFlowGraph,
    reachable: &SecondaryMap<sonatina_ir::BlockId, bool>,
    seeds: impl Iterator<Item = sonatina_ir::BlockId>,
) -> SecondaryMap<sonatina_ir::BlockId, bool> {
    let mut reaches = SecondaryMap::new();
    let mut worklist = Vec::new();

    for seed in seeds {
        reaches[seed] = true;
        worklist.push(seed);
    }

    while let Some(block) = worklist.pop() {
        for pred in cfg.preds_of(block).copied().filter(|pred| reachable[*pred]) {
            if reaches[pred] {
                continue;
            }

            reaches[pred] = true;
            worklist.push(pred);
        }
    }

    reaches
}

/// Whether `block` ends in an exit that is not `unreachable`, or calls a
/// function that may end the execution.
fn block_may_end_execution(func: &Function, block: sonatina_ir::BlockId) -> bool {
    let ends_in_exit = func.layout.last_inst_of(block).is_some_and(|term| {
        func.dfg.is_exit(term)
            && <&control_flow::Unreachable as InstDowncast>::downcast(
                func.inst_set(),
                func.dfg.inst(term),
            )
            .is_none()
    });
    ends_in_exit
        || func
            .layout
            .iter_inst(block)
            .any(|inst| call_may_end_execution(func, inst))
}

/// Whether `inst` calls a function that may end the execution, by a revert, a
/// stop, an invalid instruction or a loop, as one that does not return does.
fn call_may_end_execution(func: &Function, inst: InstId) -> bool {
    func.dfg
        .call_info(inst)
        .is_some_and(|call| !func.ctx().func_effects(call.callee()).always_returns())
}

fn exit_commits_visible_writes(func: &Function, block: sonatina_ir::BlockId) -> bool {
    let Some(term) = func.layout.last_inst_of(block) else {
        return false;
    };
    if !func.dfg.is_exit(term) {
        return false;
    }

    let inst = func.dfg.inst(term);
    let is = func.inst_set();

    if <&EvmRevert as InstDowncast>::downcast(is, inst).is_some()
        || <&EvmRevertWord as InstDowncast>::downcast(is, inst).is_some()
        || <&EvmInvalid as InstDowncast>::downcast(is, inst).is_some()
    {
        return false;
    }

    if <&control_flow::Unreachable as InstDowncast>::downcast(is, inst).is_some() {
        return preceding_terminal_call(func, term).is_some_and(|call| {
            func.ctx()
                .func_effects(call.callee())
                .is_committing_noreturn()
        });
    }

    if <&control_flow::Return as InstDowncast>::downcast(is, inst).is_some()
        || <&EvmReturn as InstDowncast>::downcast(is, inst).is_some()
        || <&EvmReturnCode as InstDowncast>::downcast(is, inst).is_some()
        || <&EvmSelfDestruct as InstDowncast>::downcast(is, inst).is_some()
        || <&EvmStop as InstDowncast>::downcast(is, inst).is_some()
    {
        return true;
    }

    true
}

fn preceding_terminal_call(func: &Function, term: InstId) -> Option<&dyn control_flow::CallInfo> {
    let prev = func.layout.prev_inst_of(term)?;
    func.dfg.call_info(prev)
}

fn write_visible_at_committing_exit(
    func: &Function,
    space: AddressSpaceId,
    base: Option<&BaseObject>,
) -> bool {
    space != func.ctx().address_spaces().default_space()
        || !matches!(base, Some(BaseObject::Alloca(_)))
}

fn remove_inst(func: &mut Function, inst: InstId) {
    func.layout.remove_inst(inst);
    func.erase_inst(inst);
}

#[cfg(test)]
mod tests {
    use std::iter;

    use super::*;
    use sonatina_ir::{
        Type,
        builder::test_util::*,
        inst::{
            control_flow::Return,
            data::{Alloca, Mload},
        },
        isa::Isa,
    };

    /// Stores `{7, field}` to a slot, reads it back and returns field 1.
    fn forward_pair_read(field: &str) -> String {
        let module = crate::test_support::parse_test_module(&format!(
            r#"
target = "evm-ethereum-osaka"

type @pair = {{i256, i256}};
type @nested = {{i256, @pair}};

func public %f(v0.i256) -> i256 {{
block0:
    v1.*@nested = alloca @nested;
    v2.@pair = agg.make @pair 7.i256 0.i256;
    v3.@pair = insert_value v2 1.i8 {field};
    v5.@nested = agg.make @nested v0 v3;
    mstore v1 v5 @nested;
    v6.@nested = mload v1 @nested;
    v7.@pair = extract_value v6 1.i8;
    v8.i256 = extract_value v7 1.i8;
    return v8;
}}
"#
        ));
        let func_ref = crate::test_support::lookup_func(&module, "f");
        module.func_store.modify(func_ref, |func| {
            let mut cfg = ControlFlowGraph::new();
            cfg.compute(func);
            LoadStoreSolver::new().run(func, &mut cfg);
        });
        crate::test_support::dump_func(&module, func_ref)
    }

    /// Runs the solver on `%f` of `body` and dumps it.
    fn solve(body: &str) -> String {
        let module = crate::test_support::parse_test_module(&format!(
            "target = \"evm-ethereum-osaka\"\n{body}"
        ));
        let func_ref = crate::test_support::lookup_func(&module, "f");
        module.func_store.modify(func_ref, |func| {
            let mut cfg = ControlFlowGraph::new();
            cfg.compute(func);
            LoadStoreSolver::new().run(func, &mut cfg);
        });
        crate::test_support::dump_func(&module, func_ref)
    }

    #[test]
    fn calldata_copy_requires_the_entire_destination_to_be_dead() {
        for offset in ["v0", "0.i256"] {
            for (len, before, removed) in [
                ("32.i256", "", true),
                ("64.i256", "mstore 32.i256 2.i256 i256;", true),
                ("33.i256", "", false),
                ("v0", "", false),
                (
                    "32.i256",
                    "v1.i256 = mload 0.i256 i256;\n    evm_sstore 0.i256 v1;",
                    false,
                ),
            ] {
                let dumped = solve(&format!(
                    r#"func public %f() {{
block0:
    v0.i256 = evm_calldata_size;
    evm_calldata_copy 0.i256 {offset} {len};
    {before}
    mstore 0.i256 1.i256 i256;
    evm_return 0.i256 64.i256;
}}"#
                ));
                assert_eq!(!dumped.contains("evm_calldata_copy"), removed, "{dumped}");
            }
        }
    }

    /// Object `v0` that may share raw pointer `v9`'s memory: an argument a
    /// caller may alias, a view of `v9`, and a view of `v9`'s `alloca`.
    const SHARED: [(&str, &str); 3] = [
        ("v0.objref<i256>, v9.*i256", ""),
        ("v9.*i256", "v0.objref<i256> = obj.from_ptr v9;"),
        (
            "",
            "v9.*i256 = alloca i256;\n    v0.objref<i256> = obj.from_ptr v9;",
        ),
    ];

    #[test]
    fn object_stores_that_may_share_memory_write_it() {
        for (params, view) in SHARED {
            let dumped = solve(&format!(
                "func public %f({params}) -> i256 {{\nblock0:\n    {view}\n    mstore v9 1.i256 i256;\n    obj.store v0 5.i256;\n    v2.i256 = mload v9 i256;\n    return v2;\n}}"
            ));
            assert!(dumped.contains("= mload"), "{dumped}");
        }
        // A `noalias` argument shares no memory with the function's pointers.
        let dumped = solve(
            "func public %f(noalias v0.objref<i256>, v9.*i256) -> i256 {\nblock0:\n    mstore v9 1.i256 i256;\n    obj.store v0 5.i256;\n    v2.i256 = mload v9 i256;\n    return v2;\n}",
        );
        assert!(!dumped.contains("mload"), "{dumped}");
    }

    #[test]
    fn object_stores_through_unexposed_alloca_views_write_it() {
        // Nothing exposes the `alloca`, but its view writes it between loads.
        let dumped = solve(
            "func public %f() -> i256 {\nblock0:\n    v9.*i256 = alloca i256;\n    v0.objref<i256> = obj.from_ptr v9;\n    obj.store v0 6.i256;\n    v1.i256 = mload v9 i256;\n    obj.store v0 7.i256;\n    v2.i256 = mload v9 i256;\n    v3.i256 = add v1 v2;\n    return v3;\n}",
        );
        assert_eq!(dumped.matches("= mload").count(), 2, "{dumped}");
    }

    #[test]
    fn exposed_objects_do_not_share_the_functions_allocations() {
        // `v0` may alias the caller's memory, but not memory `%f` allocates.
        let forwarded = solve(
            "func public %f(v0.objref<i256>) -> i256 {\nblock0:\n    v1.*i8 = evm_malloc 32.i256;\n    v2.i256 = ptr_to_int v1 i256;\n    mstore v2 1.i256 i256;\n    obj.store v0 5.i256;\n    v3.i256 = mload v2 i256;\n    return v3;\n}",
        );
        assert!(!forwarded.contains("= mload"), "{forwarded}");
        let dead = solve(
            "func public %f(v0.objref<i256>) -> i256 {\nblock0:\n    v1.*i8 = evm_malloc 32.i256;\n    v2.i256 = ptr_to_int v1 i256;\n    mstore v2 1.i256 i256;\n    v3.i256 = obj.load v0;\n    mstore v2 v3 i256;\n    evm_return v2 32.i256;\n}",
        );
        assert_eq!(dead.matches("mstore").count(), 1, "{dead}");
    }

    #[test]
    fn object_loads_that_may_share_memory_read_it() {
        for (params, view) in SHARED {
            let dumped = solve(&format!(
                "func public %f({params}) -> i256 {{\nblock0:\n    {view}\n    mstore v9 1.i256 i256;\n    v2.i256 = obj.load v0;\n    mstore v9 3.i256 i256;\n    return v2;\n}}"
            ));
            assert!(dumped.contains(" 1.i256 i256;"), "{dumped}");
        }
    }

    /// A read gives what the store wrote, unspecified fields included.
    #[test]
    fn reads_take_stored_aggregates_with_zero_fields() {
        for field in ["0.i256", "v0"] {
            let dumped = forward_pair_read(field);
            assert!(!dumped.contains("mload"), "{field}: {dumped}");
        }
    }

    #[test]
    fn rewrite_ignores_deleted_available_values() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[], Type::I256);
        let is = evm.inst_set();

        let block = builder.append_block();
        builder.switch_to_block(block);

        let ptr_ty = builder.ptr_type(Type::I256);
        let addr = builder.insert_inst_with(|| Alloca::new(is, Type::I256), ptr_ty);
        let dead_load = builder.insert_inst_with(|| Mload::new(is, addr, Type::I256), Type::I256);
        let live_load = builder.insert_inst_with(|| Mload::new(is, addr, Type::I256), Type::I256);
        builder.insert_inst_no_result_with(|| Return::new_single(is, live_load));
        builder.seal_all();

        let dead_inst = builder
            .func
            .dfg
            .value_inst(dead_load)
            .expect("dead load should come from an instruction");
        builder.func.layout.remove_inst(dead_inst);
        builder.func.erase_inst(dead_inst);

        let live_inst = builder
            .func
            .dfg
            .value_inst(live_load)
            .expect("live load should come from an instruction");
        let mut analysis = MemoryAccessAnalysis::new();
        let effects = builder.func.dfg.effects(live_inst);
        let (key, _) = forwardable_read(&builder.func, live_inst, &mut analysis, &effects)
            .expect("live load should be forwardable");

        let mut state = AvailState::default();
        state.exact.insert(key.clone(), dead_load);

        assert!(!transfer_forward(
            &mut builder.func,
            live_inst,
            &mut analysis,
            &RawObjectAccesses::default(),
            &mut state,
            Some(&mut BlockReads::default()),
        ));
        assert!(builder.func.layout.is_inst_inserted(live_inst));
        assert_eq!(state.exact.get(&key), Some(&live_load));
    }

    /// `%f` writes slot 0 and branches: one arm overwrites the slot and stops, the
    /// other ends with `exit`.
    fn write_then_branch(write: &str, exit: &str) -> String {
        solve(&format!(
            r#"
func public %f(v0.i256, v1.i1) {{
block0:
    {write} 0.i256 v0;
    br v1 block1 block2;

block1:
    {write} 0.i256 1.i256;
    evm_stop;

block2:
    {exit};
}}
"#
        ))
    }

    #[test]
    fn keeps_a_storage_write_before_a_committing_path() {
        let dumped = write_then_branch("evm_sstore", "evm_stop");
        assert_eq!(dumped.matches("evm_sstore").count(), 2, "{dumped}");
    }

    #[test]
    fn keeps_a_storage_write_before_a_revert_path() {
        let dumped = write_then_branch("evm_sstore", "evm_revert 0.i256 0.i256");
        assert_eq!(dumped.matches("evm_sstore").count(), 2, "{dumped}");
    }

    #[test]
    fn keeps_a_transient_write_before_a_revert_path() {
        let dumped = write_then_branch("evm_tstore", "evm_revert 0.i256 0.i256");
        assert_eq!(dumped.matches("evm_tstore").count(), 2, "{dumped}");
    }

    #[test]
    fn keeps_a_storage_write_before_an_invalid_path() {
        let dumped = write_then_branch("evm_sstore", "evm_invalid");
        assert_eq!(dumped.matches("evm_sstore").count(), 2, "{dumped}");
    }

    /// Runs the solver on `%f` of `body`, a function and a callee `%g`, after the
    /// module's function effects are known, and dumps it.
    fn solve_with_effects(body: &str) -> String {
        let module = crate::test_support::parse_test_module(&format!(
            "target = \"evm-ethereum-osaka\"\n{body}"
        ));
        crate::analysis::func_behavior::analyze_module(&module);
        let func_ref = crate::test_support::lookup_func(&module, "f");
        module.func_store.modify(func_ref, |func| {
            let mut cfg = ControlFlowGraph::new();
            cfg.compute(func);
            LoadStoreSolver::new().run(func, &mut cfg);
        });
        crate::test_support::dump_func(&module, func_ref)
    }

    /// `%f` writes slot 0, calls `%g` and overwrites the slot.
    fn write_call_write(callee: &str) -> String {
        solve_with_effects(&format!(
            r#"
func private %g(v0.i1) {{
{callee}
}}

func public %f(v0.i256, v1.i1) {{
block0:
    evm_sstore 0.i256 v0;
    call %g v1;
    evm_sstore 0.i256 1.i256;
    evm_stop;
}}
"#
        ))
    }

    #[test]
    fn keeps_a_storage_write_before_a_call_that_may_revert() {
        let dumped = write_call_write(
            "block0:\n    br v0 block1 block2;\n\nblock1:\n    evm_revert 0.i256 0.i256;\n\nblock2:\n    return;",
        );
        assert_eq!(dumped.matches("evm_sstore").count(), 2, "{dumped}");
    }

    #[test]
    fn keeps_a_storage_write_before_a_call_that_may_stop() {
        let dumped = write_call_write(
            "block0:\n    br v0 block1 block2;\n\nblock1:\n    evm_stop;\n\nblock2:\n    return;",
        );
        assert_eq!(dumped.matches("evm_sstore").count(), 2, "{dumped}");
    }

    #[test]
    fn removes_a_storage_write_before_a_call_that_always_returns() {
        let dumped = write_call_write("block0:\n    return;");
        assert_eq!(dumped.matches("evm_sstore").count(), 1, "{dumped}");
    }

    #[test]
    fn memory_hash_reuse_stops_at_writes_and_calls() {
        for (between, count) in [
            ("", 1),
            ("mstore 32.i256 1.i256 i256;", 2),
            ("evm_mstore8 v0 1.i256;", 2),
            ("evm_calldata_copy 0.i256 0.i256 v0;", 2),
            ("v4.i256 = evm_call v0 v0 v0 v0 v0 v0 v0;", 2),
        ] {
            let dumped = solve(&format!(
                r#"func public %f(v0.i256) -> i256 {{
block0:
    v1.i256 = evm_keccak256 0.i256 64.i256;
    {between}
    v2.i256 = evm_keccak256 0.i256 64.i256;
    v3.i256 = evm_keccak256 0.i256 64.i256;
    v5.i256 = evm_keccak256 0.i256 32.i256;
    v6.i256 = evm_keccak256 32.i256 64.i256;
    return v3;
}}"#
            ));
            assert_eq!(
                dumped.matches("evm_keccak256").count(),
                count + 2,
                "{dumped}"
            );
        }
    }

    #[test]
    fn dynamic_slot_forwarding_stops_at_possible_aliases() {
        for (load, store) in [("evm_sload", "evm_sstore"), ("evm_tload", "evm_tstore")] {
            for (between, forward) in [
                ("".to_owned(), true),
                (format!("{store} v0 2.i256;"), false),
                ("v4.i256 = evm_call v0 v0 v0 v0 v0 v0 v0;".to_owned(), false),
                ("jump block1;\nblock1:".to_owned(), false),
            ] {
                let dumped = solve(&format!(
                    r#"func public %f(v0.i256) -> i256 {{
block0:
    v1.i256 = evm_keccak256 0.i256 64.i256;
    {store} v1 511.i256;
    {between}
    v2.i8 = {load} v1;
    v3.i256 = {load} v1;
    return v3;
}}"#
                ));
                assert!(dumped.contains(&format!(".i8 = {load}")), "{dumped}");
                assert_eq!(dumped.contains("return 511.i256"), forward, "{dumped}");
            }
        }
    }

    #[test]
    fn narrow_reads_neither_use_nor_replace_a_full_storage_word() {
        for (load, store) in [("evm_sload", "evm_sstore"), ("evm_tload", "evm_tstore")] {
            for initial in ["".to_owned(), format!("{store} 0.i256 511.i256;")] {
                let dumped = solve(&format!(
                    r#"func public %f() -> i256 {{
block0:
    {initial}
    v0.i8 = {load} 0.i256;
    v1.i256 = zext v0 i256;
    v2.i256 = {load} 0.i256;
    v3.i256 = add v1 v2;
    return v3;
}}"#
                ));
                assert!(dumped.contains(&format!(".i8 = {load}")), "{dumped}");
                assert_eq!(
                    dumped.contains(&format!(".i256 = {load}")),
                    initial.is_empty(),
                    "{dumped}"
                );
            }
        }
    }

    #[test]
    fn calldata_loads_still_forward_at_the_same_width() {
        // Unlike a storage key, a calldata location includes the result type.
        let dumped = solve(
            r#"func public %f() -> i256 {
block0:
    v0.i8 = evm_calldata_load 0.i256;
    v1.i256 = evm_calldata_load 0.i256;
    v2.i8 = evm_calldata_load 0.i256;
    v3.i8 = add v0 v2;
    v4.i256 = zext v3 i256;
    v5.i256 = add v1 v4;
    return v5;
}"#,
        );
        assert_eq!(
            dumped.matches(".i8 = evm_calldata_load").count(),
            1,
            "{dumped}"
        );
        assert_eq!(
            dumped.matches(".i256 = evm_calldata_load").count(),
            1,
            "{dumped}"
        );
    }

    #[test]
    fn keeps_a_write_of_the_value_just_loaded() {
        for (load, store) in [("evm_sload", "evm_sstore"), ("evm_tload", "evm_tstore")] {
            let dumped = solve(&format!(
                "func public %f() {{\nblock0:\n    v0.i256 = {load} 0.i256;\n    {store} 0.i256 v0;\n    evm_stop;\n}}"
            ));
            assert!(dumped.contains(store), "{dumped}");
        }
    }

    #[test]
    fn keeps_a_write_of_the_value_loaded_before_a_branch() {
        let dumped = solve(
            "func public %f(v1.i1) {\nblock0:\n    v0.i256 = evm_sload 0.i256;\n    br v1 block1 block2;\n\nblock1:\n    evm_sstore 0.i256 v0;\n    evm_stop;\n\nblock2:\n    evm_stop;\n}",
        );
        assert!(dumped.contains("evm_sstore"), "{dumped}");
    }

    /// At `block3` the fact for slot 0 comes from the write in `block1` on one
    /// path and from the load on the other, where the write in `block3` is the
    /// first: it stays.
    #[test]
    fn keeps_a_write_of_a_value_loaded_on_one_path() {
        let dumped = solve(
            "func public %f(v1.i1) {\nblock0:\n    v0.i256 = evm_sload 0.i256;\n    br v1 block1 block2;\n\nblock1:\n    evm_sstore 0.i256 v0;\n    jump block3;\n\nblock2:\n    jump block3;\n\nblock3:\n    evm_sstore 0.i256 v0;\n    evm_stop;\n}",
        );
        let join = dumped.find("block3:").expect("block3 should stay");
        assert!(dumped[join..].contains("evm_sstore"), "{dumped}");
    }

    /// `%f` is a chain of blocks that each load their own storage slot and call
    /// `%g`, which writes storage and kills the fact. The forward solver keeps
    /// the entry and exit state of every block; in a chain the entry state is
    /// the meet of the one predecessor's exit state. A killed fact keeps no
    /// provenance across that meet, so the states hold one entry per block, not
    /// one per earlier block.
    #[test]
    fn loaded_keys_do_not_outlive_their_facts() {
        const BLOCKS: usize = 32;
        let chain: String = (0..BLOCKS)
            .map(|i| {
                format!(
                    "block{i}:\n    v{i}.i256 = evm_sload {i}.i256;\n    call %g;\n    jump block{};\n\n",
                    i + 1
                )
            })
            .collect();
        let module = crate::test_support::parse_test_module(&format!(
            "target = \"evm-ethereum-osaka\"\nfunc private %g() {{\nblock0:\n    evm_sstore 0.i256 1.i256;\n    return;\n}}\n\nfunc public %f() {{\n{chain}block{BLOCKS}:\n    evm_stop;\n}}"
        ));
        crate::analysis::func_behavior::analyze_module(&module);
        let func_ref = crate::test_support::lookup_func(&module, "f");
        module.func_store.modify(func_ref, |func| {
            let mut analysis = MemoryAccessAnalysis::new();
            let objects = RawObjectAccesses::default();
            let mut state = AvailState::default();
            let mut retained = 0;
            let blocks: Vec<_> = func.layout.iter_block().collect();
            for block in blocks {
                state = meet_forward(iter::once(state));
                retained += state.loaded.len();
                let insts: Vec<_> = func.layout.iter_inst(block).collect();
                for inst in insts {
                    transfer_forward(func, inst, &mut analysis, &objects, &mut state, None);
                }
                retained += state.loaded.len();
            }
            assert!(retained <= BLOCKS, "{retained} provenance entries");
        });
    }

    #[test]
    fn removes_a_storage_write_overwritten_in_its_block() {
        for store in ["evm_sstore", "evm_tstore"] {
            let dumped = solve(&format!(
                "func public %f(v0.i256) {{\nblock0:\n    {store} 0.i256 v0;\n    {store} 0.i256 1.i256;\n    evm_stop;\n}}"
            ));
            assert_eq!(dumped.matches(store).count(), 1, "{dumped}");
            assert!(
                dumped.contains(&format!("{store} 0.i256 1.i256")),
                "{dumped}"
            );
        }
    }

    #[test]
    fn removes_a_storage_write_overwritten_after_a_straight_line_edge() {
        let dumped = solve(
            "func public %f(v0.i256) {\nblock0:\n    evm_sstore 0.i256 v0;\n    jump block1;\n\nblock1:\n    evm_sstore 0.i256 1.i256;\n    evm_stop;\n}",
        );
        assert_eq!(dumped.matches("evm_sstore").count(), 1, "{dumped}");
        assert!(dumped.contains("evm_sstore 0.i256 1.i256"), "{dumped}");
    }

    /// Each arm overwrites the slot, and one of them reverts: the first write fails a
    /// static call before either.
    #[test]
    fn removes_a_storage_write_overwritten_on_every_path_to_an_exit() {
        let dumped = solve(
            "func public %f(v0.i256, v1.i1) {\nblock0:\n    evm_sstore 0.i256 v0;\n    br v1 block1 block2;\n\nblock1:\n    evm_sstore 0.i256 1.i256;\n    evm_stop;\n\nblock2:\n    evm_sstore 0.i256 2.i256;\n    evm_revert 0.i256 0.i256;\n}",
        );
        assert_eq!(dumped.matches("evm_sstore").count(), 2, "{dumped}");
        assert!(!dumped.contains("evm_sstore 0.i256 v0"), "{dumped}");
    }

    /// The write in `block1` repeats the one in `block0`, which stays: `block2` stops
    /// without overwriting it.
    #[test]
    fn removes_a_write_of_the_value_a_store_wrote() {
        for store in ["evm_sstore", "evm_tstore"] {
            let dumped = solve(&format!(
                "func public %f(v0.i256, v1.i1) {{\nblock0:\n    {store} 0.i256 v0;\n    br v1 block1 block2;\n\nblock1:\n    {store} 0.i256 v0;\n    evm_stop;\n\nblock2:\n    evm_stop;\n}}"
            ));
            assert_eq!(dumped.matches(store).count(), 1, "{dumped}");
            assert!(
                dumped.find(store) < dumped.find("br "),
                "the write that stays is the first: {dumped}"
            );
        }
    }

    #[test]
    fn removes_a_memory_write_before_a_revert_path() {
        let dumped = solve(
            "func public %f(v0.*i256, v1.i256, v2.i1) {\nblock0:\n    mstore v0 v1 i256;\n    br v2 block1 block2;\n\nblock1:\n    mstore v0 1.i256 i256;\n    evm_stop;\n\nblock2:\n    evm_revert 0.i256 0.i256;\n}",
        );
        assert_eq!(dumped.matches("mstore").count(), 1, "{dumped}");
    }
}
