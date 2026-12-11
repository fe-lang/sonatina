//! StaticArena stack-object layout (allocas + spills).
//!
//! Memory model:
//! - `MemScheme::StaticArena` uses a shared base (`STATIC_BASE`) across functions.
//! - A call to a StaticArena callee `g` may clobber the prefix `[0..need_words(g))`.
//! - Any caller object live across that call must be placed at offset `>= need_words(g)`.
//!
//! Packing:
//! - Variable-sized exact packing over CFG live regions.
//! - Each object has a lower bound (`min_offset_words`) derived from call clobber constraints.

use crate::bitset::BitSet;
use cranelift_entity::{EntityRef, SecondaryMap, entity_impl};
use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;
use sonatina_ir::{
    BlockId, ControlFlowGraph, Function, InstId, InstSetExt, Type, ValueId,
    inst::evm::inst_set::EvmInstKind,
    isa::{Isa, evm::Evm},
    module::{FuncRef, ModuleCtx},
};

use super::{
    escape_scan::{EscapeScanCtx, EscapeSink, EscapeSource, for_each_escape_event_at_inst},
    memory_plan::{FuncPreAnalysis, WORD_BYTES},
    ptr_escape::PtrEscapeSummaries,
    ptr_provenance::{Provenance, ProvenanceInfo, compute_provenance, memory_load, memory_store},
};
use crate::{
    liveness::{InstLiveness, Liveness},
    stackalloc::StackifyAlloc,
};

mod exact_pack;
mod object_liveness;

pub(crate) use exact_pack::{
    ExactPackItem, ExactPackWorkspace, PackedObject, pack_exact_peak_by,
    pack_exact_with_offsets_by, pack_objects_presorted,
};
use object_liveness::{
    AllocaClosureCtx, ComputeCtx as ObjectLivenessCtx, compute_regions_and_calls,
};
pub(crate) use object_liveness::{BlockLiveSegment, LiveRegion};

#[cfg(test)]
pub(crate) struct StackifiedFuncAnalysis {
    pub(crate) alloc: StackifyAlloc,
    pub(crate) block_order: Vec<BlockId>,
    pub(crate) value_aliases: SecondaryMap<ValueId, Option<ValueId>>,
}

#[cfg(test)]
impl StackifiedFuncAnalysis {
    pub(crate) fn canonicalize_value(&self, value: ValueId) -> ValueId {
        super::canonicalize_alias_value(&self.value_aliases, value)
    }
}

#[derive(Copy, Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct StackObjId(u32);
entity_impl!(StackObjId);

#[derive(Copy, Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub(crate) struct LocalObjIdx(u32);
entity_impl!(LocalObjIdx);

#[derive(Copy, Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub(crate) struct StableItemIdx(u32);
entity_impl!(StableItemIdx);

#[derive(Clone, Debug)]
pub(crate) struct StackObj {
    pub(crate) id: StackObjId,
    pub(crate) size_words: u32,
    pub(crate) region: LiveRegion,
    pub(crate) access_weight: u64,
    pub(crate) load_count: u32,
    pub(crate) store_count: u32,
}

#[derive(Clone, Debug)]
pub(crate) struct ObjFacts {
    pub(crate) id: StackObjId,
    pub(crate) size_words: u32,
    pub(crate) access_weight: u64,
    pub(crate) live_across_calls: SmallVec<[InstId; 4]>,
    /// Visible to a callee or reachable through an unknown local pointer.
    pub(crate) must_stable: bool,
}

pub(crate) struct CallSiteObjects {
    pub(crate) inst: InstId,
    pub(crate) call_rank: u32,
    pub(crate) result_count: u8,
    /// The objects live across the call that have storage: a zero-sized
    /// object has no location to keep.
    pub(crate) live_across_objs: Vec<StackObjId>,
    /// The objects with storage the callee can reach through its arguments.
    pub(crate) callee_visible_objs: Vec<StackObjId>,
}

pub(crate) struct FuncStackObjects {
    pub(crate) objects: Vec<StackObj>,
    pub(crate) obj_facts: FxHashMap<StackObjId, ObjFacts>,
    pub(crate) obj_size_words: FxHashMap<StackObjId, u32>,
    pub(crate) alloca_ids: FxHashMap<InstId, StackObjId>,
    pub(crate) call_sites: Vec<CallSiteObjects>,
    pub(crate) next_obj_id: u32,
}

#[cfg(test)]
impl FuncStackObjects {
    fn region(&self, id: StackObjId) -> &LiveRegion {
        &self
            .objects
            .iter()
            .find(|obj| obj.id == id)
            .expect("stack object exists")
            .region
    }
}

pub(super) struct StackObjectInput<'a> {
    stackify_alloc: Option<&'a StackifyAlloc>,
    block_order: &'a [BlockId],
    value_aliases: &'a SecondaryMap<ValueId, Option<ValueId>>,
    prov_info: Option<&'a ProvenanceInfo>,
    inst_liveness: Option<&'a InstLiveness>,
}

impl<'a> StackObjectInput<'a> {
    #[cfg(test)]
    fn stackified(analysis: &'a StackifiedFuncAnalysis) -> Self {
        Self {
            stackify_alloc: Some(&analysis.alloc),
            block_order: &analysis.block_order,
            value_aliases: &analysis.value_aliases,
            prov_info: None,
            inst_liveness: None,
        }
    }

    fn semantic(analysis: &'a FuncPreAnalysis) -> Self {
        Self {
            stackify_alloc: None,
            block_order: &analysis.block_order,
            value_aliases: &analysis.value_aliases,
            prov_info: Some(&analysis.prov),
            inst_liveness: Some(&analysis.inst_liveness),
        }
    }

    pub(super) fn canonicalize_value(&self, value: ValueId) -> ValueId {
        super::canonicalize_alias_value(self.value_aliases, value)
    }
}

/// The words an alloca of `ty` occupies. A silently truncated size would
/// leave the object without storage, so an oversized type panics.
pub(crate) fn alloca_size_words(isa: &Evm, module: &ModuleCtx, ty: Type) -> u32 {
    let (size_bytes, _) = module
        .with_ty_store(|store| isa.type_layout().size_align_of(ty, store))
        .expect("alloca has invalid type");
    u32::try_from(size_bytes)
        .expect("alloca size overflow")
        .div_ceil(WORD_BYTES)
}

pub(crate) struct StaticArenaAllocCtx<'a> {
    module: &'a ModuleCtx,
    isa: &'a Evm,
    ptr_escape: &'a PtrEscapeSummaries,
}

impl<'a> StaticArenaAllocCtx<'a> {
    pub(crate) fn new(
        module: &'a ModuleCtx,
        isa: &'a Evm,
        ptr_escape: &'a PtrEscapeSummaries,
    ) -> Self {
        Self {
            module,
            isa,
            ptr_escape,
        }
    }

    #[cfg(test)]
    pub(crate) fn compute_func_stack_objects(
        &self,
        func_ref: FuncRef,
        function: &Function,
        analysis: &StackifiedFuncAnalysis,
    ) -> FuncStackObjects {
        compute_func_stack_objects(func_ref, function, self, analysis)
    }

    pub(crate) fn compute_func_semantic_stack_objects(
        &self,
        func_ref: FuncRef,
        function: &Function,
        analysis: &FuncPreAnalysis,
    ) -> FuncStackObjects {
        compute_func_semantic_stack_objects(func_ref, function, self, analysis)
    }
}

pub(crate) fn compute_inst_order(
    function: &Function,
    block_order: &[BlockId],
) -> (Vec<InstId>, FxHashMap<InstId, u32>) {
    let mut blocks: Vec<BlockId> = Vec::new();
    let mut seen: FxHashSet<BlockId> = FxHashSet::default();

    for &b in block_order {
        if seen.insert(b) {
            blocks.push(b);
        }
    }

    for b in function.layout.iter_block() {
        if seen.insert(b) {
            blocks.push(b);
        }
    }

    let mut order: Vec<InstId> = Vec::new();
    let mut pos: FxHashMap<InstId, u32> = FxHashMap::default();
    let mut next: u32 = 0;
    for b in blocks {
        for inst in function.layout.iter_inst(b) {
            pos.insert(inst, next);
            order.push(inst);
            next = next.checked_add(1).expect("instruction position overflow");
        }
    }

    (order, pos)
}

pub(crate) fn compute_block_order(function: &Function, block_order: &[BlockId]) -> Vec<BlockId> {
    let mut blocks = Vec::new();
    let mut seen: FxHashSet<BlockId> = FxHashSet::default();
    for &block in block_order {
        if seen.insert(block) {
            blocks.push(block);
        }
    }
    for block in function.layout.iter_block() {
        if seen.insert(block) {
            blocks.push(block);
        }
    }
    blocks
}

#[cfg(test)]
pub(crate) fn compute_func_stack_objects(
    func_ref: FuncRef,
    function: &Function,
    ctx: &StaticArenaAllocCtx<'_>,
    analysis: &StackifiedFuncAnalysis,
) -> FuncStackObjects {
    let input = StackObjectInput::stackified(analysis);
    compute_func_stack_objects_from_input(func_ref, function, ctx, &input)
}

pub(crate) fn compute_func_semantic_stack_objects(
    func_ref: FuncRef,
    function: &Function,
    ctx: &StaticArenaAllocCtx<'_>,
    analysis: &FuncPreAnalysis,
) -> FuncStackObjects {
    let input = StackObjectInput::semantic(analysis);
    compute_func_stack_objects_from_input(func_ref, function, ctx, &input)
}

fn compute_func_stack_objects_from_input(
    func_ref: FuncRef,
    function: &Function,
    ctx: &StaticArenaAllocCtx<'_>,
    analysis: &StackObjectInput<'_>,
) -> FuncStackObjects {
    let block_order = compute_block_order(function, analysis.block_order);
    let (inst_order, _inst_pos) = compute_inst_order(function, analysis.block_order);
    let mut cfg = ControlFlowGraph::new();
    cfg.compute(function);

    let computed_prov_info;
    let prov_info = match analysis.prov_info {
        Some(prov_info) => prov_info,
        None => {
            computed_prov_info = compute_provenance(function, ctx.module, ctx.isa, ctx.ptr_escape);
            &computed_prov_info
        }
    };
    let prov = &prov_info.value;
    let computed_inst_liveness;
    let inst_liveness = match analysis.inst_liveness {
        Some(inst_liveness) => inst_liveness,
        None => {
            let mut liveness = Liveness::new();
            liveness.compute(function, &cfg);
            computed_inst_liveness = {
                let mut inst_liveness = InstLiveness::new();
                inst_liveness.compute(function, &cfg, &liveness);
                inst_liveness
            };
            &computed_inst_liveness
        }
    };

    let mut local_edges: FxHashMap<InstId, FxHashSet<InstId>> = FxHashMap::default();
    let mut local_unknown: FxHashSet<InstId> = FxHashSet::default();
    // Heap containers can retain local objects, including through mixed
    // local/heap cycles. Heap nodes participate in the closure but do not
    // become stack objects themselves.
    for (&base, stored) in prov_info.local_mem.iter().chain(&prov_info.malloc_mem) {
        if stored.may_reference_unknown_local() {
            local_unknown.insert(base);
            continue;
        }
        for child in stored.alloca_insts().chain(stored.malloc_insts()) {
            local_edges.entry(base).or_default().insert(child);
        }
    }

    let escaping_sites =
        compute_escaping_allocas(function, ctx.module, ctx.isa, ctx.ptr_escape, prov_info);
    if !escaping_sites.is_empty() {
        panic!(
            "{}",
            render_alloca_escapes(ctx.module, func_ref, escaping_sites)
        );
    }

    let mut spill_obj: SecondaryMap<ValueId, Option<StackObjId>> = SecondaryMap::new();
    for v in function.dfg.value_ids() {
        let _ = &mut spill_obj[v];
    }

    let mut spilled_values: BitSet<ValueId> = BitSet::default();
    if let Some(alloc) = analysis.stackify_alloc {
        for (v, obj) in alloc.object_spills() {
            spilled_values.insert(v);
            spill_obj[v] = Some(obj);
        }
    }

    let mut objects: Vec<StackObj> = Vec::new();
    for v in spilled_values.iter() {
        let id = spill_obj[v].expect("spilled value missing stack object id");
        objects.push(StackObj {
            id,
            size_words: 1,
            region: LiveRegion::empty(),
            access_weight: 0,
            load_count: 0,
            store_count: 0,
        });
    }

    let mut next_id: u32 = analysis.stackify_alloc.map_or(0, |alloc| {
        alloc
            .object_spills()
            .map(|(_, id)| id.as_u32())
            .max()
            .map_or(0, |n| n.checked_add(1).expect("stack object id overflow"))
    });

    let mut alloca_ids: FxHashMap<InstId, StackObjId> = FxHashMap::default();
    for &inst in &inst_order {
        let EvmInstKind::Alloca(alloca) = ctx.isa.inst_set().resolve_inst(function.dfg.inst(inst))
        else {
            continue;
        };

        let size_words = alloca_size_words(ctx.isa, ctx.module, *alloca.ty());

        let id = StackObjId::new(next_id as usize);
        next_id = next_id.checked_add(1).expect("stack object id overflow");
        alloca_ids.insert(inst, id);

        objects.push(StackObj {
            id,
            size_words,
            region: LiveRegion::empty(),
            access_weight: 0,
            load_count: 0,
            store_count: 0,
        });
    }
    let mut obj_index: FxHashMap<StackObjId, usize> = FxHashMap::default();
    for (idx, obj) in objects.iter().enumerate() {
        obj_index.insert(obj.id, idx);
    }

    let mut spill_local_by_value: SecondaryMap<ValueId, Option<LocalObjIdx>> = SecondaryMap::new();
    for value in function.dfg.value_ids() {
        let _ = &mut spill_local_by_value[value];
    }
    for value in spilled_values.iter() {
        let obj = spill_obj[value].expect("spilled value missing stack object id");
        spill_local_by_value[value] = Some(LocalObjIdx::new(obj_index[&obj]));
    }
    let mut alloca_local_by_inst: FxHashMap<InstId, LocalObjIdx> = FxHashMap::default();
    for (&inst, &id) in &alloca_ids {
        alloca_local_by_inst.insert(inst, LocalObjIdx::new(obj_index[&id]));
    }
    let obj_id_by_local: Vec<StackObjId> = objects.iter().map(|obj| obj.id).collect();

    for block in function.layout.iter_block() {
        for inst in function.layout.iter_inst(block) {
            let data = ctx.isa.inst_set().resolve_inst(function.dfg.inst(inst));
            if let Some((addr, _)) = memory_load(&data, ctx.module) {
                for base in prov[addr].alloca_insts() {
                    if let Some(&id) = alloca_ids.get(&base)
                        && let Some(obj) = obj_index.get(&id).and_then(|idx| objects.get_mut(*idx))
                    {
                        obj.load_count = obj.load_count.saturating_add(1);
                    }
                }
            }
            if let Some((addr, _, _)) = memory_store(&data, ctx.module) {
                for base in prov[addr].alloca_insts() {
                    if let Some(&id) = alloca_ids.get(&base)
                        && let Some(obj) = obj_index.get(&id).and_then(|idx| objects.get_mut(*idx))
                    {
                        obj.store_count = obj.store_count.saturating_add(1);
                    }
                }
            }

            function.dfg.inst(inst).for_each_value(&mut |v| {
                let v = analysis.canonicalize_value(v);
                if let Some(id) = spill_obj[v]
                    && let Some(obj) = obj_index.get(&id).and_then(|idx| objects.get_mut(*idx))
                {
                    obj.access_weight = obj.access_weight.saturating_add(1);
                }
                for base in prov[v].alloca_insts() {
                    if let Some(&id) = alloca_ids.get(&base)
                        && let Some(obj) = obj_index.get(&id).and_then(|idx| objects.get_mut(*idx))
                    {
                        obj.access_weight = obj.access_weight.saturating_add(1);
                    }
                }
            });
        }
    }

    for obj in &mut objects {
        obj.access_weight = obj
            .access_weight
            .saturating_add(u64::from(obj.load_count).saturating_mul(2))
            .saturating_add(u64::from(obj.store_count).saturating_mul(2));
    }

    let mut unknown_barrier_objs: FxHashSet<StackObjId> = FxHashSet::default();
    let closure = AllocaClosureCtx {
        edges: &local_edges,
        unknown: &local_unknown,
    };
    let mut liveness_ctx = ObjectLivenessCtx {
        analysis,
        isa: ctx.isa,
        prov,
        inst_liveness,
        spill_local_by_value: &spill_local_by_value,
        alloca_local_by_inst: &alloca_local_by_inst,
        closure: &closure,
        unknown_barrier_objs: &mut unknown_barrier_objs,
        obj_id_by_local: &obj_id_by_local,
        alloca_ids: &alloca_ids,
    };
    let (regions, mut call_sites) =
        compute_regions_and_calls(function, &cfg, &block_order, &mut liveness_ctx);
    for (idx, region) in regions.into_iter().enumerate() {
        objects[idx].region = region;
    }

    let mut obj_size_words: FxHashMap<StackObjId, u32> = FxHashMap::default();
    for obj in &objects {
        obj_size_words.insert(obj.id, obj.size_words);
    }
    // A zero-sized object has no storage for a call to keep or expose.
    let has_storage = |obj: &StackObjId| {
        obj_size_words
            .get(obj)
            .copied()
            .unwrap_or_else(|| panic!("missing object size for obj {}", obj.as_u32()))
            != 0
    };
    for call in &mut call_sites {
        call.live_across_objs.retain(|obj| has_storage(obj));
        call.callee_visible_objs.retain(|obj| has_storage(obj));
    }
    unknown_barrier_objs.retain(|obj| has_storage(obj));

    let mut obj_facts: FxHashMap<StackObjId, ObjFacts> = FxHashMap::default();
    for obj in &objects {
        obj_facts.insert(
            obj.id,
            ObjFacts {
                id: obj.id,
                size_words: obj.size_words,
                access_weight: obj.access_weight,
                live_across_calls: SmallVec::new(),
                must_stable: false,
            },
        );
    }
    for call in &call_sites {
        for &obj in &call.live_across_objs {
            let facts = obj_facts
                .get_mut(&obj)
                .unwrap_or_else(|| panic!("missing object facts for obj {}", obj.as_u32()));
            if !facts.live_across_calls.contains(&call.inst) {
                facts.live_across_calls.push(call.inst);
            }
        }
        for &obj in &call.callee_visible_objs {
            let facts = obj_facts
                .get_mut(&obj)
                .unwrap_or_else(|| panic!("missing object facts for obj {}", obj.as_u32()));
            facts.must_stable = true;
        }
    }
    for obj in unknown_barrier_objs {
        obj_facts
            .get_mut(&obj)
            .unwrap_or_else(|| panic!("missing object facts for obj {}", obj.as_u32()))
            .must_stable = true;
    }

    FuncStackObjects {
        objects,
        obj_facts,
        obj_size_words,
        alloca_ids,
        call_sites,
        next_obj_id: next_id,
    }
}

fn compute_escaping_allocas(
    function: &Function,
    module: &ModuleCtx,
    isa: &Evm,
    ptr_escape: &PtrEscapeSummaries,
    prov_info: &ProvenanceInfo,
) -> FxHashMap<InstId, Vec<AllocaEscapeSite>> {
    let mut escaping: FxHashMap<InstId, Vec<AllocaEscapeSite>> = FxHashMap::default();
    let scan_ctx = EscapeScanCtx::new(function, module, isa, ptr_escape, prov_info);

    for block in function.layout.iter_block() {
        for inst in function.layout.iter_inst(block) {
            for_each_escape_event_at_inst(function, inst, &scan_ctx, |event| match event.source {
                EscapeSource::Value(value) => {
                    let site = match event.sink {
                        EscapeSink::Return => AllocaEscapeSite::Return { inst, value },
                        EscapeSink::NonLocalStore => AllocaEscapeSite::NonLocalStore {
                            inst,
                            addr: match isa.inst_set().resolve_inst(function.dfg.inst(inst)) {
                                EvmInstKind::Mstore(mstore) => *mstore.addr(),
                                EvmInstKind::EvmMstore(mstore) => *mstore.addr(),
                                EvmInstKind::EvmMstore8(mstore8) => *mstore8.addr(),
                                _ => unreachable!("only stores emit direct-value store escapes"),
                            },
                            value,
                        },
                        EscapeSink::CallArg { callee, arg_index } => AllocaEscapeSite::CallArg {
                            inst,
                            callee,
                            arg_index,
                            value,
                        },
                        EscapeSink::NonLocalCopy => {
                            unreachable!("mcopy does not emit direct-value escapes")
                        }
                    };

                    for base in prov_info.value[value].alloca_insts() {
                        escaping.entry(base).or_default().push(site.clone());
                    }
                }
                EscapeSource::Memory { addr, stored } => {
                    for base in stored.alloca_insts() {
                        escaping
                            .entry(base)
                            .or_default()
                            .push(AllocaEscapeSite::NonLocalCopy { inst, addr });
                    }
                }
                EscapeSource::CallArgument { value, stored } => {
                    let EscapeSink::CallArg { callee, arg_index } = event.sink else {
                        unreachable!("resolved argument escape must come from a call");
                    };
                    for base in stored.alloca_insts() {
                        escaping
                            .entry(base)
                            .or_default()
                            .push(AllocaEscapeSite::CallArg {
                                inst,
                                callee,
                                arg_index,
                                value,
                            });
                    }
                }
            });
        }
    }

    escaping
}

#[derive(Clone, Debug)]
enum AllocaEscapeSite {
    Return {
        inst: InstId,
        value: ValueId,
    },
    NonLocalStore {
        inst: InstId,
        addr: ValueId,
        value: ValueId,
    },
    NonLocalCopy {
        inst: InstId,
        addr: ValueId,
    },
    CallArg {
        inst: InstId,
        callee: FuncRef,
        arg_index: usize,
        value: ValueId,
    },
}

impl AllocaEscapeSite {
    fn sort_key(&self) -> (u32, u8, u32, u32) {
        match self {
            AllocaEscapeSite::Return { inst, value } => (inst.as_u32(), 0, value.as_u32(), 0),
            AllocaEscapeSite::NonLocalStore { inst, addr, value } => {
                (inst.as_u32(), 1, addr.as_u32(), value.as_u32())
            }
            AllocaEscapeSite::NonLocalCopy { inst, addr } => (inst.as_u32(), 2, addr.as_u32(), 0),
            AllocaEscapeSite::CallArg {
                inst,
                arg_index,
                value,
                ..
            } => (inst.as_u32(), 3, *arg_index as u32, value.as_u32()),
        }
    }

    fn render(&self, module: &ModuleCtx) -> String {
        match self {
            AllocaEscapeSite::Return { inst, value } => {
                format!("return of v{} at inst {}", value.as_u32(), inst.as_u32())
            }
            AllocaEscapeSite::NonLocalStore { inst, addr, value } => format!(
                "non-local store of v{} to addr v{} at inst {}",
                value.as_u32(),
                addr.as_u32(),
                inst.as_u32()
            ),
            AllocaEscapeSite::NonLocalCopy { inst, addr } => format!(
                "non-local mcopy from addr v{} at inst {}",
                addr.as_u32(),
                inst.as_u32()
            ),
            AllocaEscapeSite::CallArg {
                inst,
                callee,
                arg_index,
                value,
            } => {
                let callee_name = module.func_sig(*callee, |sig| sig.name().to_string());
                format!(
                    "call arg {arg_index} v{} to %{callee_name} at inst {}",
                    value.as_u32(),
                    inst.as_u32()
                )
            }
        }
    }
}

fn render_alloca_escapes(
    module: &ModuleCtx,
    func_ref: FuncRef,
    escaping_sites: FxHashMap<InstId, Vec<AllocaEscapeSite>>,
) -> String {
    let name = module.func_sig(func_ref, |sig| sig.name().to_string());
    let mut allocas: Vec<(InstId, Vec<AllocaEscapeSite>)> = escaping_sites.into_iter().collect();
    allocas.sort_unstable_by_key(|(inst, _)| inst.as_u32());

    let mut msg = String::new();
    msg.push_str(&format!("alloca escapes in {name}:\n"));
    for (alloca_inst, mut sites) in allocas {
        sites.sort_unstable_by_key(AllocaEscapeSite::sort_key);
        msg.push_str(&format!("  alloca inst {}:\n", alloca_inst.as_u32()));
        for site in sites {
            msg.push_str("    - ");
            msg.push_str(&site.render(module));
            msg.push('\n');
        }
    }
    msg
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        domtree::DomTree,
        isa::evm::{EvmBackend, canonicalize_alias_value},
        liveness::Liveness,
        stackalloc::{StackifyBuilder, StackifyEdgeSplitter},
    };
    use sonatina_parser::{ParsedModule, parse_module};
    use sonatina_triple::{Architecture, EvmVersion, OperatingSystem, TargetTriple, Vendor};
    use std::fmt::Write;

    fn test_isa() -> Evm {
        Evm::new(TargetTriple {
            architecture: Architecture::Evm,
            vendor: Vendor::Ethereum,
            operating_system: OperatingSystem::Evm(EvmVersion::Osaka),
        })
    }

    fn region(block: u32, start_boundary: u32, end_boundary: u32) -> LiveRegion {
        LiveRegion {
            segments: SmallVec::from_vec(vec![BlockLiveSegment {
                block: BlockId::from_u32(block),
                start_boundary,
                end_boundary,
            }]),
            phi_edges: BitSet::default(),
            first_rank: start_boundary,
            last_rank: end_boundary,
        }
    }

    fn analyze_function(
        input: &str,
        func_name: &str,
        stack_reach: u8,
    ) -> (
        ParsedModule,
        FuncRef,
        StackifiedFuncAnalysis,
        FuncStackObjects,
    ) {
        let parsed = parse_module(input).expect("module parses");
        let isa = test_isa();
        let backend = EvmBackend::new(test_isa());
        let funcs = parsed.module.funcs();
        let ptr_escape =
            super::super::ptr_escape::compute_ptr_escape_summaries(&parsed.module, &funcs, &isa);

        let func_ref = parsed
            .module
            .funcs()
            .into_iter()
            .find(|&func| {
                parsed
                    .module
                    .ctx
                    .func_sig(func, |sig| sig.name() == func_name)
            })
            .unwrap_or_else(|| panic!("function `{func_name}` exists"));

        let mut analysis = None;
        parsed.module.func_store.modify(func_ref, |function| {
            let mut cfg = sonatina_ir::cfg::ControlFlowGraph::new();
            cfg.compute(function);
            StackifyEdgeSplitter::run(function, &mut cfg);

            let mut liveness = Liveness::new();
            liveness.compute(function, &cfg);

            let mut dom = DomTree::new();
            dom.compute(&cfg);

            let value_aliases =
                backend.compute_high_evm_value_aliases(function, &parsed.module.ctx);

            let mut stack_liveness = Liveness::new();
            stack_liveness.compute_with_value_normalizer(function, &cfg, |value| {
                canonicalize_alias_value(&value_aliases, value)
            });

            let alloc = StackifyBuilder::new(function, &cfg, &dom, &stack_liveness, stack_reach)
                .with_value_aliases(&value_aliases)
                .compute();

            analysis = Some(StackifiedFuncAnalysis {
                alloc,
                block_order: dom.rpo().to_vec(),
                value_aliases,
            });
        });
        let analysis = analysis.expect("analysis computed");

        let alloc_ctx = StaticArenaAllocCtx::new(&parsed.module.ctx, &isa, &ptr_escape);
        let stack = parsed.module.func_store.view(func_ref, |function| {
            alloc_ctx.compute_func_stack_objects(func_ref, function, &analysis)
        });
        (parsed, func_ref, analysis, stack)
    }

    #[test]
    fn codecopy_source_casts_do_not_extend_previous_local_lifetimes() {
        let (parsed, func_ref, _, stack) = analyze_function(
            r#"
target = "evm-ethereum-osaka"
global private const [i256; 1] $data = [7];
func private %entry() -> i256 {
block0:
    v0.*i256 = alloca i256;
    v1.i256 = sym_addr $data;
    v2.*[i256; 1] = int_to_ptr v1 *[i256; 1];
    v3.*i256 = gep v2 0.i256 0.i256;
    v4.i256 = ptr_to_int v3 i256;
    evm_code_copy v0 v4 32.i256;
    v5.i256 = mload v0 i256;
    v6.*i256 = alloca i256;
    v7.i256 = sym_addr $data;
    v8.*[i256; 1] = int_to_ptr v7 *[i256; 1];
    v9.*i256 = gep v8 0.i256 0.i256;
    v10.i256 = ptr_to_int v9 i256;
    evm_code_copy v6 v10 32.i256;
    v11.i256 = mload v6 i256;
    v12.i256 = add v5 v11;
    return v12;
}
"#,
            "entry",
            16,
        );
        parsed.module.func_store.view(func_ref, |function| {
            let regions = ["v0", "v6"].map(|name| {
                let value = parsed.debug.value(func_ref, name).unwrap();
                let inst = function.dfg.value_inst(value).unwrap();
                stack.region(stack.alloca_ids[&inst])
            });
            assert!(
                !regions[0].overlaps(regions[1]),
                "code offsets must not retain unrelated local memory: {regions:?}"
            );
        });
    }

    #[test]
    fn aliased_spill_is_marked_live_across_at_internal_call() {
        let (parsed, func_ref, analysis, stack) = analyze_function(
            include_str!("../../../tests/fixtures/fe_lazy_merkle_proof_element_1_pass6.sntn"),
            "lazyimtdata_hb575fd00dcf9c59f_merkle_proof_elements",
            16,
        );

        let spill_value = analysis.canonicalize_value(
            parsed
                .debug
                .value(func_ref, "v5")
                .expect("aliased pointer value exists"),
        );
        let spill_obj = analysis
            .alloc
            .spill_obj(spill_value)
            .expect("spill object exists");

        let call = stack
            .call_sites
            .iter()
            .find(|call| {
                let callee = parsed.module.func_store.view(func_ref, |function| {
                    function.dfg.call_info(call.inst).unwrap().callee()
                });
                parsed.module.ctx.func_sig(callee, |sig| {
                    sig.name() == "lazyimtdata_hb575fd00dcf9c59f_levels_for_root"
                })
            })
            .expect("levels_for_root call exists");

        assert!(
            call.live_across_objs.contains(&spill_obj),
            "canonical spill object for aliased pointer should be live across the internal call"
        );
    }

    #[test]
    fn conservative_closure_allocas_expands_and_marks_unknown() {
        let root = InstId::from_u32(1);
        let child = InstId::from_u32(2);
        let unrelated = InstId::from_u32(3);
        let mut edges = FxHashMap::default();
        edges.insert(root, FxHashSet::from_iter([child]));
        let unknown = FxHashSet::from_iter([child]);
        let all_allocas = FxHashSet::from_iter([root, child, unrelated]);
        let closure = AllocaClosureCtx {
            edges: &edges,
            unknown: &unknown,
        };

        let expanded = closure.expand_roots([root], &BitSet::from([root, child, unrelated]));
        assert!(expanded.hit_unknown);
        assert_eq!(expanded.allocas, all_allocas);
    }

    #[test]
    fn loop_carried_spill_region_reaches_loop_header_via_backedge() {
        let mut src = String::from(
            r#"
target = "evm-ethereum-osaka"

func private %loop_spill() -> i256 {
block0:
    jump block1;

block1:
"#,
        );
        for i in 0..18 {
            let _ = writeln!(
                &mut src,
                "    v{}.i256 = phi ({}.i256 block0) (v{} block2);",
                i + 1,
                i,
                i + 20
            );
        }
        src.push_str(
            r#"
    v19.i256 = phi (0.i256 block0) (v38 block2);
    v39.i1 = lt v19 1.i256;
    br v39 block2 block3;

block2:
"#,
        );
        for i in 0..18 {
            let _ = writeln!(&mut src, "    v{}.i256 = add v{} 1.i256;", i + 20, i + 1);
        }
        src.push_str(
            r#"
    v38.i256 = add v19 1.i256;
    jump block1;

block3:
    return v18;
}
"#,
        );

        let (parsed, func_ref, analysis, stack) = analyze_function(&src, "loop_spill", 16);
        let spilled =
            analysis.canonicalize_value(parsed.debug.value(func_ref, "v18").expect("v18 exists"));
        let spill_obj = analysis
            .alloc
            .spill_obj(spilled)
            .expect("loop-carried phi spill object exists");
        let region = stack.region(spill_obj);
        assert!(
            region
                .segments
                .iter()
                .any(|segment| segment.block == BlockId::from_u32(1)),
            "backedge spill should stay live in the loop header region: {region:?}"
        );
        assert!(
            region
                .segments
                .iter()
                .any(|segment| segment.block == BlockId::from_u32(2)),
            "backedge spill should stay live through the looping predecessor block: {region:?}"
        );
    }

    #[test]
    fn loop_carried_alloca_region_reaches_loop_header_via_backedge() {
        let (parsed, func_ref, _analysis, stack) = analyze_function(
            r#"
target = "evm-ethereum-osaka"

func private %loop_alloca_phi() -> i256 {
    block0:
        v0.*i256 = alloca i256;
        mstore v0 1.i256 i256;
        jump block1;

    block1:
        v1.*i256 = phi (v0 block0) (v4 block2);
        v2.i256 = phi (0.i256 block0) (v5 block2);
        v3.i1 = lt v2 1.i256;
        br v3 block2 block3;

    block2:
        v4.*i256 = alloca i256;
        mstore v4 2.i256 i256;
        v5.i256 = add v2 1.i256;
        jump block1;

    block3:
        v6.i256 = mload v1 i256;
        return v6;
}
"#,
            "loop_alloca_phi",
            16,
        );

        let loop_alloca = parsed.debug.value(func_ref, "v4").expect("v4 exists");
        let alloca_inst = parsed.module.func_store.view(func_ref, |function| {
            function
                .dfg
                .value_inst(loop_alloca)
                .expect("v4 is defined by alloca")
        });
        let obj_id = stack.alloca_ids[&alloca_inst];
        let region = stack.region(obj_id);
        assert!(
            region
                .segments
                .iter()
                .any(|segment| segment.block == BlockId::from_u32(1)),
            "loop-carried alloca should stay live in the loop header across the backedge: {region:?}"
        );
        assert!(
            region
                .segments
                .iter()
                .any(|segment| segment.block == BlockId::from_u32(2)),
            "loop-carried alloca should remain live through its defining block: {region:?}"
        );
    }

    #[test]
    fn contents_keep_backedge_allocations_but_exclude_future_ones() {
        // Unknown contents name every allocation that may exist; known contents
        // name the stored child, which a flow-insensitive closure includes even
        // before it is allocated.
        for clobber in ["evm_mstore8 v1 1.i8;", ""] {
            let (parsed, func_ref, _, stack) = analyze_function(
                &format!(
                    r#"
target = "evm-ethereum-osaka"

func private %touch(v0.*i256) {{
block0:
    v1.i256 = mload v0 i256;
    return;
}}

func private %entry(v0.i1) {{
block0:
    v1.*i256 = alloca i256;
    {clobber}
    call %touch v1;
    jump block1;
block1:
    call %touch v1;
    br v0 block2 block3;
block2:
    v2.*i256 = alloca i256;
    mstore v2 42.i256 i256;
    mstore v1 v2 *i256;
    jump block1;
block3:
    return;
}}
"#
                ),
                "entry",
                16,
            );
            parsed.module.func_store.view(func_ref, |function| {
                let child = parsed.debug.value(func_ref, "v2").unwrap();
                let child_inst = function.dfg.value_inst(child).unwrap();
                let child_obj = stack.alloca_ids[&child_inst];
                for call in &stack.call_sites {
                    let block = function.layout.inst_block(call.inst);
                    assert_eq!(
                        call.callee_visible_objs.contains(&child_obj),
                        block == BlockId::from_u32(1),
                        "{clobber}: the child exists at the loop header through the backedge, but not at entry"
                    );
                }
                assert!(
                    stack
                        .region(child_obj)
                        .segments
                        .iter()
                        .any(|segment| segment.block == BlockId::from_u32(1)),
                    "{clobber}"
                );
            });
        }
    }

    #[test]
    fn phi_operand_allocas_live_on_predecessor_tails_not_successor_entry() {
        let mut src = String::from(
            r#"
target = "evm-ethereum-osaka"

func private %branch_phi(v0.i1) -> i32 {
block0:
    br v0 block1 block2;

block1:
"#,
        );
        for i in 0..18 {
            let _ = writeln!(&mut src, "    v{}.i32 = add {i}.i32 1.i32;", i + 1);
        }
        src.push_str(
            r#"
    jump block3;

block2:
"#,
        );
        for i in 0..18 {
            let _ = writeln!(&mut src, "    v{}.i32 = add {}.i32 1.i32;", i + 19, 100 + i);
        }
        src.push_str(
            r#"
    jump block3;

block3:
"#,
        );
        for i in 0..18 {
            let _ = writeln!(
                &mut src,
                "    v{}.i32 = phi (v{} block1) (v{} block2);",
                i + 37,
                i + 1,
                i + 19
            );
        }
        src.push_str(
            r#"
    return v54;
}
"#,
        );

        let (parsed, func_ref, analysis, stack) = analyze_function(&src, "branch_phi", 16);
        let left_region = (1..=18)
            .find_map(|idx| {
                let name = format!("v{idx}");
                let value = analysis.canonicalize_value(
                    parsed
                        .debug
                        .value(func_ref, &name)
                        .expect("branch value exists"),
                );
                let obj = analysis.alloc.spill_obj(value)?;
                Some(stack.region(obj))
            })
            .expect("left branch should produce a spilled phi operand value");
        let right_region = (19..=36)
            .find_map(|idx| {
                let name = format!("v{idx}");
                let value = analysis.canonicalize_value(
                    parsed
                        .debug
                        .value(func_ref, &name)
                        .expect("branch value exists"),
                );
                let obj = analysis.alloc.spill_obj(value)?;
                Some(stack.region(obj))
            })
            .expect("right branch should produce a spilled phi operand value");

        assert!(
            left_region
                .segments
                .iter()
                .any(|segment| segment.block == BlockId::from_u32(1)),
            "left phi operand spill should stay live through its predecessor block: {left_region:?}"
        );
        assert!(
            right_region
                .segments
                .iter()
                .any(|segment| segment.block == BlockId::from_u32(2)),
            "right phi operand spill should stay live through its predecessor block: {right_region:?}"
        );
        assert!(
            left_region
                .segments
                .iter()
                .all(|segment| segment.block != BlockId::from_u32(3)),
            "left phi operand spill should not be treated as successor-entry live for the phi block: {left_region:?}"
        );
        assert!(
            right_region
                .segments
                .iter()
                .all(|segment| segment.block != BlockId::from_u32(3)),
            "right phi operand spill should not be treated as successor-entry live for the phi block: {right_region:?}"
        );
        assert!(
            !left_region.overlaps(right_region),
            "branch-exclusive phi operand spills should not conflict: left={left_region:?} right={right_region:?}"
        );
    }

    #[test]
    fn closure_expanded_child_alloca_becomes_visible_and_live_at_call() {
        let (parsed, func_ref, _analysis, stack) = analyze_function(
            r#"
target = "evm-ethereum-osaka"

func private %callee(v0.*i256) -> i256 {
block0:
    mstore v0 7.i256 i256;
    return 0.i256;
}

func private %closure_visible() -> i256 {
block0:
    v0.**i256 = alloca *i256;
    v1.*i256 = alloca i256;
    mstore v1 1.i256 i256;
    mstore v0 v1 *i256;
    v2.*i256 = mload v0 *i256;
    v3.i256 = call %callee v2;
    v4.i256 = mload v1 i256;
    return v4;
}
"#,
            "closure_visible",
            16,
        );

        let child_alloca = parsed.module.func_store.view(func_ref, |function| {
            function
                .dfg
                .value_inst(parsed.debug.value(func_ref, "v1").expect("v1 exists"))
                .expect("v1 is defined by alloca")
        });
        let child_obj = stack.alloca_ids[&child_alloca];
        let call = stack
            .call_sites
            .iter()
            .find(|call| {
                let callee = parsed.module.func_store.view(func_ref, |function| {
                    function.dfg.call_info(call.inst).unwrap().callee()
                });
                parsed
                    .module
                    .ctx
                    .func_sig(callee, |sig| sig.name() == "callee")
            })
            .expect("callee call exists");

        assert!(
            call.callee_visible_objs.contains(&child_obj),
            "closure-expanded child alloca should be visible to the callee"
        );
        assert!(
            call.live_across_objs.contains(&child_obj),
            "closure-expanded child alloca should stay live across the call when read afterward"
        );
    }

    #[test]
    #[should_panic(expected = "alloca escapes in store8_escape")]
    fn alloca_escape_via_nonlocal_mstore8_panics() {
        let _ = analyze_function(
            r#"
target = "evm-ethereum-osaka"

func private %store8_escape() -> i256 {
block0:
    v0.*i256 = alloca i256;
    v1.i256 = ptr_to_int v0 i256;
    evm_mstore8 0.i32 v1;
    return 0.i256;
}
"#,
            "store8_escape",
            16,
        );
    }

    #[test]
    #[should_panic(expected = "alloca escapes in mcopy_escape")]
    fn alloca_escape_via_nonlocal_mcopy_panics() {
        let _ = analyze_function(
            r#"
target = "evm-ethereum-osaka"

func private %mcopy_escape() -> i256 {
block0:
    v0.**i256 = alloca *i256;
    v1.*i256 = alloca i256;
    mstore v0 v1 *i256;
    evm_mcopy 0.i8 v0 32.i256;
    return 0.i256;
}
"#,
            "mcopy_escape",
            16,
        );
    }

    #[test]
    fn exact_pack_reuses_storage_for_branch_exclusive_regions() {
        let mut objects = vec![
            PackedObject {
                id: StackObjId::new(1),
                size_words: 4,
                region: region(0, 0, 2),
                min_offset_words: 0,
            },
            PackedObject {
                id: StackObjId::new(2),
                size_words: 3,
                region: region(1, 0, 2),
                min_offset_words: 0,
            },
        ];
        objects.sort_unstable_by_key(|obj| obj.region.sort_key(obj.id));

        let (offsets, max_used) = pack_objects_presorted(&objects);
        assert_eq!(offsets[&StackObjId::new(1)], 0);
        assert_eq!(offsets[&StackObjId::new(2)], 0);
        assert_eq!(max_used, 4);
    }

    #[test]
    fn exact_pack_respects_conflicts_and_min_offsets() {
        let items = vec![
            ExactPackItem {
                id: StackObjId::new(1),
                idx: LocalObjIdx::new(0),
                size_words: 3,
                min_offset_words: 0,
            },
            ExactPackItem {
                id: StackObjId::new(2),
                idx: LocalObjIdx::new(1),
                size_words: 2,
                min_offset_words: 1,
            },
            ExactPackItem {
                id: StackObjId::new(3),
                idx: LocalObjIdx::new(2),
                size_words: 1,
                min_offset_words: 5,
            },
        ];
        let mut conflicts = vec![BitSet::default(); 3];
        let _ = conflicts[0].insert(LocalObjIdx::new(1));
        let _ = conflicts[1].insert(LocalObjIdx::new(0));

        let mut workspace = ExactPackWorkspace::default();
        let packed = pack_exact_with_offsets_by(
            &items,
            |lhs, rhs| conflicts[lhs.as_u32() as usize].contains(rhs),
            &mut workspace,
        );
        assert_eq!(packed.offsets[&StackObjId::new(1)], 0);
        assert_eq!(packed.offsets[&StackObjId::new(2)], 3);
        assert_eq!(packed.offsets[&StackObjId::new(3)], 5);
        assert_eq!(packed.max_used, 6);
    }

    #[test]
    fn callee_heap_return_does_not_extend_dead_local_objects() {
        let (parsed, func_ref, _, stack) = analyze_function(
            r#"
target = "evm-ethereum-osaka"

func private %allocate() -> i256 {
block0:
    v0.*i256 = evm_malloc 32.i256;
    v1.i256 = ptr_to_int v0 i256;
    return v1;
}

func private %read(v0.*i256) -> i256 {
block0:
    v1.i256 = mload v0 i256;
    return v1;
}

func private %caller() -> i256 {
block0:
    v0.*[i256; 4] = alloca [i256; 4];
    v1.*i256 = bitcast v0 *i256;
    mstore v1 7.i256 i256;
    v2.i256 = call %read v1;
    v3.*i256 = alloca i256;
    v4.i256 = call %allocate;
    mstore v3 v4 i256;
    v5.i256 = call %read v3;
    v6.i256 = add v2 v5;
    return v6;
}
"#,
            "caller",
            16,
        );
        let regions: Vec<_> = ["v0", "v3"]
            .into_iter()
            .map(|name| {
                let value = parsed.debug.value(func_ref, name).expect("alloca exists");
                let inst = parsed.module.func_store.view(func_ref, |function| {
                    function
                        .dfg
                        .value_inst(value)
                        .expect("alloca has a definition")
                });
                stack.region(stack.alloca_ids[&inst])
            })
            .collect();
        assert!(!regions[0].overlaps(regions[1]), "{regions:?}");
    }

    #[test]
    fn pointer_free_partial_mcopy_does_not_extend_earlier_code_load_allocas() {
        let (parsed, func_ref, _, stack) = analyze_function(
            r#"
target = "evm-ethereum-osaka"

func private %init() {
block0:
    v0.i256 = evm_code_size;
    v1.*i256 = alloca i256;
    evm_code_copy v1 0.i256 32.i256;
    v2.i256 = mload v1 i256;
    v3.*i256 = alloca i256;
    evm_code_copy v3 32.i256 32.i256;
    v4.i256 = mload v3 i256;
    v5.*i8 = evm_malloc 64.i256;
    v6.i256 = ptr_to_int v5 i256;
    memzero v6 64.i256;
    mstore v6 v2 i256;
    v7.i256 = add v6 32.i256;
    mstore v7 v4 i256;
    mstore 0.i256 v6 i256;
    v8.i256 = add v0 64.i256;
    v9.*i8 = evm_malloc v8;
    v10.i256 = ptr_to_int v9 i256;
    evm_code_copy v10 0.i256 v0;
    v11.i256 = add v10 v0;
    evm_mcopy v11 v6 64.i256;
    evm_return v10 v8;
}
"#,
            "init",
            16,
        );
        let objs: Vec<_> = ["v1", "v3"]
            .into_iter()
            .map(|name| {
                let value = parsed.debug.value(func_ref, name).expect("alloca exists");
                let inst = parsed.module.func_store.view(func_ref, |function| {
                    function
                        .dfg
                        .value_inst(value)
                        .expect("alloca has a definition")
                });
                stack.alloca_ids[&inst]
            })
            .collect();
        assert!(
            !stack.region(objs[0]).overlaps(stack.region(objs[1])),
            "disjoint code-load allocas should not overlap: {:?} vs {:?}",
            stack.region(objs[0]),
            stack.region(objs[1])
        );
        for &obj in &objs {
            assert!(
                !stack.obj_facts[&obj].must_stable,
                "pointer-free partial mcopy must not mark code-load alloca must_stable"
            );
        }
        let placement = crate::isa::evm::placement_search::solve_func_placement(
            &stack,
            &stack.obj_facts,
            false,
            &crate::isa::evm::placement_search::ArenaCostModel::default(),
        );
        assert_eq!(placement.scratch_words, 1);
        assert_eq!(placement.stable_words, 0);
        assert_eq!(placement.scratch_offsets.get(&objs[0]), Some(&0));
        assert_eq!(placement.scratch_offsets.get(&objs[1]), Some(&0));
    }
}
