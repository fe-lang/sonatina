use cranelift_entity::SecondaryMap;
use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::Mutex;
use tracing::{debug, debug_span, info_span, trace_span};

use crate::{
    analysis::func_behavior,
    critical_edge::CriticalEdgeSplitter,
    domtree::DomTree,
    liveness::{InstLiveness, Liveness},
    machinst::lower::{SectionMembership, SectionWorkModule},
    module_analysis::{CallGraphSchedule, SccRef},
    object::lowering::{
        AllocaLowering, MachinePassKind, MachineSteps, MallocLowering, ObjLocLowering,
        SpillReserveLowering, StepKind, WordRange,
    },
    optim::steps::StepRecorder,
    stackalloc::{Action, StackifyAlloc},
};
use sonatina_ir::{
    AccessKind, AccessLoc, BlockId, Function, GlobalVariableRef, InstDowncast, InstId, InstSetExt,
    MemoryAccess, Module, ValueId,
    cfg::ControlFlowGraph,
    inst::{
        cast::{Bitcast, IntToPtr},
        evm::{EvmReturn, EvmRevert, inst_set::EvmInstKind, machine_inst_set::EvmMachineInstKind},
    },
    ir_writer::{FuncWriteCtx, InstStatement, IrWrite},
    isa::{
        Isa,
        evm::{Evm, EvmMachine, space::MEMORY},
    },
    module::{FuncRef, ModuleCtx},
    object::EmbedSymbol,
};

#[cfg(debug_assertions)]
use super::machine::final_spills::FinalSpillReplanCtx;
use super::{
    EvmBackend, LateCleanupProfile,
    address_observation::observes_allocation_address,
    dyn_sp::{DynSpInitKind, FuncDynSpPlan, compute_machine_dyn_sp_plan},
    emit::{
        FinalAlloc, LateBlockAliasPlan, block_action_sites, compute_function_entry_jump_targets,
        compute_late_block_alias_plan, evm_emission_block_order, immediate_u32,
        rewrite_evm_local_fallthrough_layout,
    },
    fixed_slots,
    heap_plan::compute_heap_bound_provenance,
    lowering_record::functions_text,
    machine::{
        final_spills::{
            FinalSpillAllocationInput, FinalSpillChoiceCtx, FinalSpillObjects,
            FixedMemoryWriteRange, MachineFinalSpillInput, OptionalFinalSpillPlacement,
            allocate_final_spills, compute_malloc_spill_bounds,
            validate_dynamic_terminal_payload_spills,
        },
        lazy_frame::{FrameSummary, compute_frame_summary, compute_machine_frame_roots},
        lower::lower_section_to_machine,
        pipeline::run_machine_opt_pipeline,
        placement::{
            EvmMemoryPlacementPlan, MallocPlacement, MemoryPlacementSection,
            compute_semantic_memory_placement,
        },
        prepare::{SectionStackifySearchCaches, prepare_machine_stackify_analyses},
    },
    memory_plan::{
        self, BackendSpillPlan, BackendSpillReserve, DYN_SP_SLOT, FREE_PTR_SLOT, MachineFuncPlan,
        ObjLoc, ProgramMemoryPlan, STATIC_BASE, SemanticFuncPlan, WORD_BYTES, add_words,
        compute_abs_clobber_words, expect_func_entry,
    },
    pipeline::EvmPipeline,
    ptr_escape::PtrEscapeSummaries,
    ptr_provenance::{Provenance, compute_provenance},
    static_arena_alloc::alloca_size_words,
};

const FREE_PTR_SLOT_START: u32 = FREE_PTR_SLOT as u32;
const FREE_PTR_SLOT_END: u32 = FREE_PTR_SLOT_START + WORD_BYTES;
const DYN_SP_SLOT_START: u32 = DYN_SP_SLOT as u32;
const MAX_FINAL_SPILL_RESERVE_ITERS: usize = 64;

pub struct EvmPreparedSection {
    work: SectionWorkModule,
    funcs: Vec<FuncRef>,
    globals: Vec<GlobalVariableRef>,
    used_embed_symbols: FxHashSet<EmbedSymbol>,
    section_plan: EvmSectionPlan,
    function_plans: FxHashMap<FuncRef, EvmFunctionPlan>,
    lowering: Option<PreparedLowering>,
}

/// What `SectionLowering` needs of preparation that the prepared section
/// keeps only when the backend records lowering.
pub(crate) struct PreparedLowering {
    pub(crate) source_ir: String,
    /// The source blocks each machine block comes from.
    pub(crate) source_blocks: FxHashMap<FuncRef, FxHashMap<BlockId, Vec<BlockId>>>,
    /// Each source block, in layout order, with the block lowering made for it.
    pub(crate) lowered_blocks: FxHashMap<FuncRef, Vec<(BlockId, BlockId)>>,
    pub(crate) placements: FxHashMap<FuncRef, FuncPlacementLowering>,
    pub(crate) entry_free_ptr: Option<u32>,
    pub(crate) entry_free_ptr_checked: bool,
    pub(crate) machine_steps: MachineSteps,
}

/// Where memory placement put a function's allocations and spill reserves.
pub(crate) struct FuncPlacementLowering {
    pub(crate) mallocs: Vec<(ValueId, MallocLowering)>,
    pub(crate) allocas: Vec<(ValueId, AllocaLowering)>,
    pub(crate) restores_free_ptr: bool,
    pub(crate) spill_reserve: SpillReserveLowering,
}

impl PreparedLowering {
    fn new(
        source: &Module,
        funcs: &[FuncRef],
        isa: &Evm,
        placement: &EvmMemoryPlacementPlan,
        spill_reserves: &FxHashMap<FuncRef, BackendSpillReserve>,
        lowered_blocks: FxHashMap<FuncRef, Vec<(BlockId, BlockId)>>,
        machine_steps: MachineSteps,
    ) -> Self {
        let mut source_blocks = FxHashMap::default();
        let mut placements = FxHashMap::default();
        for &func in funcs {
            let mut blocks: FxHashMap<BlockId, Vec<BlockId>> = FxHashMap::default();
            for &(source, machine) in expect_func_entry(&lowered_blocks, func, "block map") {
                blocks.entry(machine).or_default().push(source);
            }
            source_blocks.insert(func, blocks);
            let func_placement = expect_func_entry(&placement.funcs, func, "placement");
            let (mut mallocs, mut allocas): (Vec<_>, Vec<_>) =
                source.func_store.view(func, |function| {
                    let result = |inst| {
                        function
                            .dfg
                            .inst_result(inst)
                            .expect("an allocation has a result")
                    };
                    let mallocs = func_placement
                        .malloc_placements
                        .iter()
                        .map(|(&inst, &malloc)| {
                            let malloc = match malloc {
                                MallocPlacement::Fixed { base, rule } => {
                                    MallocLowering::Fixed { base, rule }
                                }
                                MallocPlacement::Heap {
                                    min_base,
                                    needs_dyn_sp_clamp,
                                    update_free_ptr,
                                    exact_base,
                                } => MallocLowering::Heap {
                                    min_base,
                                    exact_base,
                                    update_free_ptr,
                                    needs_dyn_sp_clamp,
                                    free_ptr_floor: func_placement
                                        .free_ptr_floor_before_malloc
                                        .get(&inst)
                                        .copied()
                                        .flatten(),
                                },
                            };
                            (result(inst), malloc)
                        })
                        .collect();
                    let allocas = func_placement
                        .mem_plan
                        .alloca_loc
                        .iter()
                        .map(|(&inst, &loc)| {
                            let EvmInstKind::Alloca(alloca) =
                                isa.inst_set().resolve_inst(function.dfg.inst(inst))
                            else {
                                panic!("an alloca placement of another instruction");
                            };
                            let loc = match loc {
                                ObjLoc::ScratchAbs(word) => ObjLocLowering::ScratchAbs(word),
                                ObjLoc::StableAbs(word) => ObjLocLowering::StableAbs(add_words(
                                    func_placement
                                        .mem_plan
                                        .stable_base_word()
                                        .expect("a stable alloca has a stable frame"),
                                    word,
                                )),
                                ObjLoc::StableFrame(word) => ObjLocLowering::StableFrame(word),
                            };
                            let words = alloca_size_words(isa, &source.ctx, *alloca.ty());
                            (result(inst), AllocaLowering { loc, words })
                        })
                        .collect();
                    (mallocs, allocas)
                });
            mallocs.sort_unstable_by_key(|(value, _)| value.as_u32());
            allocas.sort_unstable_by_key(|(value, _)| value.as_u32());
            let reserve = spill_reserves.get(&func).copied().unwrap_or_default();
            let mem_plan = &func_placement.mem_plan;
            let scratch = func_placement.final_scratch_reserve;
            let spill_reserve = SpillReserveLowering {
                scratch: WordRange {
                    start: scratch.start_word,
                    words: scratch.words,
                },
                stable: mem_plan.stable_base_word().map(|base_word| WordRange {
                    start: add_words(base_word, mem_plan.stable_words)
                        .checked_sub(reserve.stable_words)
                        .expect("stable spill reserve exceeds the stable frame"),
                    words: reserve.stable_words,
                }),
            };
            placements.insert(
                func,
                FuncPlacementLowering {
                    mallocs,
                    allocas,
                    restores_free_ptr: func_placement.restores_free_ptr,
                    spill_reserve,
                },
            );
        }
        Self {
            source_ir: functions_text(source, funcs),
            source_blocks,
            lowered_blocks,
            placements,
            entry_free_ptr: placement.section_entry_free_ptr,
            entry_free_ptr_checked: placement.section_entry_free_ptr.is_some()
                && placement.section_entry_reentered,
            machine_steps,
        }
    }
}

impl EvmPreparedSection {
    pub(crate) fn lowering(&self) -> Option<&PreparedLowering> {
        self.lowering.as_ref()
    }

    pub fn module(&self) -> &Module {
        self.work.module()
    }

    pub fn funcs(&self) -> &[FuncRef] {
        &self.funcs
    }

    pub fn globals(&self) -> &[GlobalVariableRef] {
        &self.globals
    }

    pub fn used_embed_symbols(&self) -> &FxHashSet<EmbedSymbol> {
        &self.used_embed_symbols
    }

    pub(crate) fn function_plan(&self, func: FuncRef) -> Option<&EvmFunctionPlan> {
        self.function_plans.get(&func)
    }

    pub fn stackify_trace(&self, func: FuncRef) -> Option<&str> {
        self.function_plans
            .get(&func)
            .and_then(|plan| plan.stackify_trace.as_deref())
    }

    pub(crate) fn section_plan(&self) -> &EvmSectionPlan {
        &self.section_plan
    }
}

#[derive(Clone)]
pub(crate) struct EvmSectionPlan {
    pub(crate) arena_base: u32,
    pub(crate) dyn_base: u32,
    pub(crate) scratch_peak_words: u32,
    pub(crate) stable_chain_peak_words: u32,
    /// Dynamic frames advance the free pointer and are entered and left only
    /// at function entry and return (`EvmMemoryPlacementPlan::shares_free_ptr`).
    pub(crate) shares_free_ptr: bool,
}

#[derive(Clone)]
pub(crate) struct EvmFunctionPlan {
    pub(crate) alloc: StackifyAlloc,
    pub(crate) emitted_block_order: Vec<sonatina_ir::BlockId>,
    pub(crate) block_aliases: FxHashMap<sonatina_ir::BlockId, sonatina_ir::BlockId>,
    pub(crate) mem_plan: MachineFuncPlan,
    pub(crate) frame_summary: FrameSummary,
    pub(crate) dyn_sp_plan: FuncDynSpPlan,
    /// The free pointer this function stores on entry (the section entry
    /// only), which lets heap mallocs skip their minimum-base clamps, and
    /// whether it stores it always or only while the slot holds zero.
    pub(crate) entry_free_ptr: Option<(u32, DynSpInitKind)>,
    pub(crate) function_entry_jumpdest: bool,
    pub(crate) stackify_trace: Option<String>,
}

#[derive(Clone, Copy)]
enum MemoryAccessLen {
    Known(u32),
    Value(ValueId),
}

impl MemoryAccessLen {
    fn is_zero(self, function: &Function) -> bool {
        match self {
            MemoryAccessLen::Known(len) => len == 0,
            MemoryAccessLen::Value(len) => value_imm_u32(function, len) == Some(0),
        }
    }

    fn as_u32(self, function: &Function) -> Option<u32> {
        match self {
            MemoryAccessLen::Known(len) => Some(len),
            MemoryAccessLen::Value(len) => value_imm_u32(function, len),
        }
    }
}

pub(crate) fn value_imm_u32(function: &Function, value: ValueId) -> Option<u32> {
    function.dfg.value_imm(value).and_then(immediate_u32)
}

/// Overlap of `[lhs_start, lhs_start + lhs_len)` with `[rhs_start, rhs_end)`,
/// treating an overflowing end as reaching the range (conservative).
fn addr_len_overlaps_range(lhs_start: u32, lhs_len: u32, rhs_start: u32, rhs_end: u32) -> bool {
    if lhs_len == 0 {
        return false;
    }

    lhs_start
        .checked_add(lhs_len)
        .is_none_or(|lhs_end| lhs_start < rhs_end && rhs_start < lhs_end)
}

/// The address `addr` names literally: an immediate, seen through
/// `int_to_ptr` and `bitcast` as the verifier's fixed-memory check sees it and
/// as machine lowering folds it.
fn literal_addr_u32(function: &Function, mut addr: ValueId) -> Option<u32> {
    while !function.dfg.value_is_imm(addr) {
        let inst = function.dfg.value_inst(addr)?;
        addr = match function.dfg.downcast::<&IntToPtr>(inst) {
            Some(cast) => *cast.from(),
            None => *function.dfg.downcast::<&Bitcast>(inst)?.from(),
        };
    }
    value_imm_u32(function, addr)
}

/// Whether an access of `len` bytes at `addr` may touch the free-pointer slot.
/// The backend owns the slot and IR reaches it only through literal addresses
/// (see [`FREE_PTR_SLOT`]), so a computed address never touches it.
fn memory_access_may_touch_free_ptr_range(
    function: &Function,
    addr: ValueId,
    len: MemoryAccessLen,
) -> bool {
    if len.is_zero(function) {
        return false;
    }
    let Some(addr) = literal_addr_u32(function, addr) else {
        return false;
    };
    len.as_u32(function)
        .map_or(addr < FREE_PTR_SLOT_END, |len| {
            addr_len_overlaps_range(addr, len, FREE_PTR_SLOT_START, FREE_PTR_SLOT_END)
        })
}

pub(crate) fn memory_access_may_touch_free_ptr_slot(
    function: &Function,
    access: &sonatina_ir::MemoryAccess,
) -> bool {
    if access.space != MEMORY {
        return false;
    }

    match &access.loc {
        AccessLoc::LinearExact { addr, bytes, .. } => {
            memory_access_may_touch_free_ptr_range(function, *addr, MemoryAccessLen::Known(*bytes))
        }
        AccessLoc::LinearExactImm { addr, bytes, .. } => immediate_u32(*addr).is_some_and(|addr| {
            addr_len_overlaps_range(addr, *bytes, FREE_PTR_SLOT_START, FREE_PTR_SLOT_END)
        }),
        AccessLoc::LinearRange { addr, len } => {
            memory_access_may_touch_free_ptr_range(function, *addr, MemoryAccessLen::Value(*len))
        }
        AccessLoc::WholeSpace | AccessLoc::Unknown => true,
        AccessLoc::KeyedExact { .. } => false,
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct FreePtrSlotFacts {
    pub(crate) touches: bool,
    pub(crate) writes: bool,
    /// Some access names the slot by a literal address, the only form E2
    /// allows a module that shares the free pointer.
    pub(crate) literal: bool,
}

pub(crate) fn function_free_ptr_slot_facts(
    function: &Function,
    backend: &EvmBackend,
) -> FreePtrSlotFacts {
    // Only its own terminal reads a terminal payload, so no malloc can observe it.
    let terminal_payload_scratch = terminal_payload_scratch_insts(function, backend);
    // A write on a path that never returns cannot change the free pointer the
    // caller continues with, so only writes that reach a return count.
    let mut cfg = ControlFlowGraph::new();
    cfg.compute(function);
    let returning = blocks_reaching_return(function, &cfg);
    let mut facts = FreePtrSlotFacts::default();
    for block in function.layout.iter_block() {
        for inst in function.layout.iter_inst(block) {
            // Section callees are scanned directly; call summaries only expose whole-space writes.
            // Storing the entry free pointer back, as the internal-return
            // restore does, hands the caller the free pointer it called with,
            // and the load it stores observes nothing else. Wherever the store
            // sits, it only lets later allocations reuse what this call
            // allocated, which programs cannot rely on while those allocations
            // live: distinct allocations never alias, as the optimizer assumes.
            if terminal_payload_scratch.contains(&inst)
                || is_entry_free_ptr_restore(function, backend, inst)
                || matches!(
                    backend.isa.inst_set().resolve_inst(function.dfg.inst(inst)),
                    EvmInstKind::Call(_) | EvmInstKind::EvmMalloc(_)
                )
            {
                continue;
            }

            for access in &function.dfg.effects(inst).accesses {
                if memory_access_may_touch_free_ptr_slot(function, access) {
                    facts.touches = true;
                    facts.writes |= access.kind == AccessKind::Write && returning.contains(&block);
                    facts.literal |=
                        !matches!(access.loc, AccessLoc::WholeSpace | AccessLoc::Unknown);
                    if facts.writes && facts.literal {
                        return facts;
                    }
                }
            }
        }
    }
    facts
}

/// Whether `inst` has the shape of the restore machine lowering emits for
/// internal returns: a store into the free-pointer slot of the value the entry
/// block's first instruction loaded from it, or that load when such stores
/// are all that use it. Its stores may sit anywhere.
fn is_entry_free_ptr_restore(function: &Function, backend: &EvmBackend, inst: InstId) -> bool {
    let resolve = |inst: InstId| backend.isa.inst_set().resolve_inst(function.dfg.inst(inst));
    let is_slot = |addr: ValueId| value_imm_u32(function, addr) == Some(FREE_PTR_SLOT as u32);
    let is_entry_load = |load: InstId| {
        function.layout.entry_block().and_then(|entry| {
            function
                .layout
                .iter_inst(entry)
                .find(|&inst| !function.dfg.is_phi(inst))
        }) == Some(load)
            && matches!(resolve(load), EvmInstKind::Mload(mload) if is_slot(*mload.addr()))
    };
    let is_restore_store = |inst: InstId| {
        matches!(resolve(inst), EvmInstKind::Mstore(store)
            if is_slot(*store.addr())
                && function.dfg.value_inst(*store.value()).is_some_and(is_entry_load))
    };
    is_restore_store(inst)
        || is_entry_load(inst)
            && function.dfg.inst_result(inst).is_some_and(|value| {
                function
                    .dfg
                    .users(value)
                    .filter(|&&user| function.layout.is_inst_inserted(user))
                    .all(|&user| is_restore_store(user))
            })
}

/// The blocks from which a return to the caller is reachable.
pub(crate) fn blocks_reaching_return(
    function: &Function,
    cfg: &ControlFlowGraph,
) -> FxHashSet<BlockId> {
    let mut reaching = FxHashSet::default();
    let mut pending: Vec<BlockId> = function
        .layout
        .iter_block()
        .filter(|&block| {
            function
                .layout
                .last_inst_of(block)
                .is_some_and(|inst| function.dfg.is_return(inst))
        })
        .collect();
    while let Some(block) = pending.pop() {
        if reaching.insert(block) {
            pending.extend(cfg.preds_of(block).copied());
        }
    }
    reaching
}

#[derive(Clone, Copy)]
pub(crate) enum MemoryLayoutReservation {
    None,
    Reserve { start: u32, len: u32 },
    ConservativeFloor,
}

#[derive(Clone)]
pub(crate) struct SectionMemoryLayout {
    max_reserved_end: u32,
    conservative_floor: bool,
    /// The word-aligned end of the module's fixed region (`docs/memory.md`,
    /// E2), which every access with no allocation origin stays below.
    fixed_region_end: u32,
}

impl SectionMemoryLayout {
    /// A layout with no reservation, for a module whose fixed region ends at
    /// `limit` (`None`: the default `[0, 0xa0)`).
    fn new(limit: Option<u32>) -> Result<Self, String> {
        let limit = limit.unwrap_or(STATIC_BASE);
        Ok(Self {
            max_reserved_end: 0,
            conservative_floor: false,
            fixed_region_end: memory_plan::align_up_to_word(limit).ok_or_else(|| {
                format!("EVM fixed memory limit 0x{limit:x} does not end within a 32-bit word")
            })?,
        })
    }

    fn reserve_len(&mut self, start: u32, len: u32) {
        if len != 0 {
            match start.checked_add(len) {
                Some(end) => self.max_reserved_end = self.max_reserved_end.max(end),
                None => self.conservative_floor = true,
            }
        }
    }

    fn apply(&mut self, reservation: MemoryLayoutReservation) {
        match reservation {
            MemoryLayoutReservation::None => {}
            MemoryLayoutReservation::Reserve { start, len } => self.reserve_len(start, len),
            MemoryLayoutReservation::ConservativeFloor => self.conservative_floor = true,
        }
    }

    fn arena_base(&self) -> u32 {
        let base = memory_plan::align_up_to_word(self.max_reserved_end)
            .expect("scan_fixed_reservations rejects a reserved end it cannot word-align");
        if self.conservative_floor {
            base.max(self.fixed_region_end)
        } else {
            base
        }
    }
}

/// A fixed-address access whose length is not a compile-time constant. The source
/// claims the upward-unbounded range `[start, ..)`, which no placement of
/// compiler-managed memory (static arena or heap) can avoid.
struct UnboundedFixedAccess {
    start: u32,
}

fn memory_layout_reservation_for_addr_len(
    function: &Function,
    addr: ValueId,
    len: MemoryAccessLen,
    prov: &SecondaryMap<ValueId, Provenance>,
) -> Result<MemoryLayoutReservation, UnboundedFixedAccess> {
    if len.is_zero(function) {
        return Ok(MemoryLayoutReservation::None);
    }

    if function.dfg.value_is_imm(addr) {
        let Some(start) = value_imm_u32(function, addr) else {
            return Ok(MemoryLayoutReservation::ConservativeFloor);
        };
        return match len {
            MemoryAccessLen::Value(len) if !function.dfg.value_is_imm(len) => {
                Err(UnboundedFixedAccess { start })
            }
            // An immediate length beyond `u32` can only exhaust gas.
            _ => Ok(len
                .as_u32(function)
                .map_or(MemoryLayoutReservation::ConservativeFloor, |len| {
                    MemoryLayoutReservation::Reserve { start, len }
                })),
        };
    }

    Ok(if prov[addr].names_allocation(|_| false) {
        MemoryLayoutReservation::None
    } else {
        MemoryLayoutReservation::ConservativeFloor
    })
}

fn memory_layout_reservation_from_effect(
    function: &Function,
    access: &MemoryAccess,
    prov: &SecondaryMap<ValueId, Provenance>,
) -> Result<MemoryLayoutReservation, UnboundedFixedAccess> {
    if access.space != MEMORY {
        return Ok(MemoryLayoutReservation::None);
    }

    match &access.loc {
        AccessLoc::LinearExact { addr, bytes, .. } => memory_layout_reservation_for_addr_len(
            function,
            *addr,
            MemoryAccessLen::Known(*bytes),
            prov,
        ),
        AccessLoc::LinearExactImm { addr, bytes, .. } => Ok(immediate_u32(*addr)
            .map_or(MemoryLayoutReservation::ConservativeFloor, |start| {
                MemoryLayoutReservation::Reserve { start, len: *bytes }
            })),
        AccessLoc::LinearRange { addr, len } => memory_layout_reservation_for_addr_len(
            function,
            *addr,
            MemoryAccessLen::Value(*len),
            prov,
        ),
        AccessLoc::WholeSpace | AccessLoc::Unknown => {
            Ok(MemoryLayoutReservation::ConservativeFloor)
        }
        AccessLoc::KeyedExact { .. } => Ok(MemoryLayoutReservation::None),
    }
}

fn immediate_memory_access_range(function: &Function, access: &MemoryAccess) -> Option<(u32, u32)> {
    let (start, len) = match &access.loc {
        AccessLoc::LinearExact { addr, bytes, .. } => (value_imm_u32(function, *addr)?, *bytes),
        AccessLoc::LinearExactImm { addr, bytes, .. } => (immediate_u32(*addr)?, *bytes),
        AccessLoc::LinearRange { addr, len } => (
            value_imm_u32(function, *addr)?,
            value_imm_u32(function, *len)?,
        ),
        AccessLoc::WholeSpace | AccessLoc::Unknown | AccessLoc::KeyedExact { .. } => return None,
    };

    let end = start.checked_add(len)?;
    Some((start, end))
}

/// A terminal `evm_return`/`evm_revert` of `[start, start + len)` with a dynamic `len`,
/// whose payload is produced entirely by the immediately preceding instruction: a
/// single memory write of the same range, e.g. `evm_code_copy 0 off len` before
/// `evm_return 0 len`. Nothing executes between the write and the terminal, so the
/// write needs no layout reservation; the only value live across it is `len`.
pub(crate) struct DynamicTerminalPayload {
    pub(crate) write: InstId,
    pub(crate) start: u32,
    pub(crate) len: ValueId,
}

/// Recognizes a [`DynamicTerminalPayload`] ending at `terminal`. Works on both the
/// source and the machine instruction sets.
pub(crate) fn dynamic_terminal_payload(
    function: &Function,
    terminal: InstId,
) -> Option<DynamicTerminalPayload> {
    let is = function.inst_set();
    let data = function.dfg.inst(terminal);
    let (addr, len) = match <&EvmReturn as InstDowncast>::downcast(is, data) {
        Some(ret) => (*ret.addr(), *ret.len()),
        None => {
            let revert = <&EvmRevert as InstDowncast>::downcast(is, data)?;
            (*revert.addr(), *revert.len())
        }
    };
    let start = value_imm_u32(function, addr)?;
    if function.dfg.value_is_imm(len) {
        return None;
    }
    let write = function.layout.prev_inst_of(terminal)?;
    let effects = function.dfg.effects(write);
    let mut memory_accesses = effects
        .accesses
        .iter()
        .filter(|access| access.space == MEMORY);
    let access = memory_accesses.next()?;
    let covers = memory_accesses.next().is_none()
        && access.kind == AccessKind::Write
        && matches!(access.loc, AccessLoc::LinearRange { addr: write_addr, len: write_len }
            if write_len == len && value_imm_u32(function, write_addr) == Some(start));
    covers.then_some(DynamicTerminalPayload { write, start, len })
}

fn terminal_payload_range(
    function: &Function,
    backend: &EvmBackend,
    inst: InstId,
) -> Option<(u32, u32)> {
    match backend.isa.inst_set().resolve_inst(function.dfg.inst(inst)) {
        EvmInstKind::EvmReturn(ret) => {
            let start = value_imm_u32(function, *ret.addr())?;
            let len = value_imm_u32(function, *ret.len())?;
            Some((start, start.checked_add(len)?))
        }
        EvmInstKind::EvmRevert(revert) => {
            let start = value_imm_u32(function, *revert.addr())?;
            let len = value_imm_u32(function, *revert.len())?;
            Some((start, start.checked_add(len)?))
        }
        _ => None,
    }
}

fn access_is_terminal_payload_write(
    function: &Function,
    access: &MemoryAccess,
    payload_start: u32,
    payload_end: u32,
) -> Option<(u32, u32)> {
    if access.space != MEMORY || access.kind != AccessKind::Write {
        return None;
    }

    let (start, end) = immediate_memory_access_range(function, access)?;
    (payload_start <= start && end <= payload_end).then_some((start, end))
}

fn ranges_cover(range_start: u32, range_end: u32, ranges: &mut [(u32, u32)]) -> bool {
    if range_start == range_end {
        return true;
    }

    ranges.sort_unstable();
    let mut covered_until = range_start;
    for &(start, end) in ranges.iter() {
        if end <= covered_until {
            continue;
        }
        if covered_until < start {
            return false;
        }
        covered_until = end;
        if range_end <= covered_until {
            return true;
        }
    }
    false
}

fn terminal_payload_scratch_insts(function: &Function, backend: &EvmBackend) -> FxHashSet<InstId> {
    let mut out = FxHashSet::default();
    for block in function.layout.iter_block() {
        let insts: Vec<_> = function.layout.iter_inst(block).collect();
        let Some(&terminal) = insts.last() else {
            continue;
        };
        if let Some(payload) = dynamic_terminal_payload(function, terminal) {
            out.extend([payload.write, terminal]);
            continue;
        }
        let Some((payload_start, payload_end)) =
            terminal_payload_range(function, backend, terminal)
        else {
            continue;
        };

        let mut suffix_insts = Vec::new();
        let mut write_ranges = Vec::new();
        for &inst in insts.iter().rev() {
            let effects = function.dfg.effects(inst);
            if inst == terminal {
                suffix_insts.push(inst);
                continue;
            }
            if effects.accesses.is_empty() && effects.other.is_empty() {
                continue;
            }

            let mut inst_write_ranges = Vec::new();
            for access in &effects.accesses {
                let Some(range) =
                    access_is_terminal_payload_write(function, access, payload_start, payload_end)
                else {
                    break;
                };
                inst_write_ranges.push(range);
            }
            if inst_write_ranges.len() != effects.accesses.len() || !effects.other.is_empty() {
                break;
            }

            suffix_insts.push(inst);
            write_ranges.extend(inst_write_ranges);
        }

        if ranges_cover(payload_start, payload_end, &mut write_ranges) {
            out.extend(suffix_insts);
        }
    }
    out
}

fn reserve_function_memory_layout(
    layout: &mut SectionMemoryLayout,
    func: FuncRef,
    function: &Function,
    backend: &EvmBackend,
    prov: &SecondaryMap<ValueId, Provenance>,
) -> Result<(), String> {
    let terminal_payload_scratch = terminal_payload_scratch_insts(function, backend);

    for block in function.layout.iter_block() {
        for inst in function.layout.iter_inst(block) {
            if terminal_payload_scratch.contains(&inst) {
                continue;
            }
            if matches!(
                backend.isa.inst_set().resolve_inst(function.dfg.inst(inst)),
                EvmInstKind::Call(_) | EvmInstKind::EvmMalloc(_) | EvmInstKind::EvmMsize(_)
            ) {
                continue;
            }

            for access in &function.dfg.effects(inst).accesses {
                let reservation = memory_layout_reservation_from_effect(function, access, prov)
                    .map_err(|access| {
                        let name = function.ctx().func_sig(func, |sig| sig.name().to_string());
                        let mut text = Vec::new();
                        InstStatement(inst)
                            .write(&mut text, &FuncWriteCtx::new(function, func))
                            .expect("writing to a Vec cannot fail");
                        format!(
                            "EVM memory access at fixed address 0x{:x} in %{name} has a dynamic length: `{}`. Compiler-managed memory cannot be kept out of an unbounded fixed range; allocate the buffer with `evm_malloc`, use a constant length, or write the payload of the immediately following `evm_return`/`evm_revert`",
                            access.start,
                            String::from_utf8_lossy(&text).trim(),
                        )
                    })?;
                layout.apply(reservation);
            }
        }
    }
    Ok(())
}

fn machine_fixed_memory_write_ranges(
    function: &Function,
    isa: &EvmMachine,
    alloc: &StackifyAlloc,
) -> Vec<FixedMemoryWriteRange> {
    let memory_action = |action: &Action| {
        matches!(
            action,
            Action::MemLoadAbs(_)
                | Action::MemStoreAbs(_)
                | Action::SpillLoad(..)
                | Action::SpillStore(..)
                | Action::MemLoadFrameSlot(_)
                | Action::MemStoreFrameSlot(_)
        )
    };
    let mut accesses = SecondaryMap::new();
    let mut ranges = Vec::new();
    for block in function.layout.iter_block() {
        accesses[block] = block_action_sites(function, alloc, block)
            .any(|(_, actions)| actions.iter().any(memory_action));
        for inst in function.layout.iter_inst(block) {
            // Call-preserve actions are injected after this analysis.
            if matches!(
                isa.inst_set().resolve_inst(function.dfg.inst(inst)),
                EvmMachineInstKind::Call(_)
            ) {
                accesses[block] = true;
            }
            ranges.extend(machine_fixed_memory_write_range(function, isa, inst));
        }
    }
    // A write cannot conflict with a final spill if every remaining path halts
    // without another allocator memory access. Include the whole block so we
    // retain same-block conflicts, and keep internal returns and cycles unless
    // termination has been proved through every successor.
    let mut cfg = ControlFlowGraph::new();
    cfg.compute(function);
    let blocks: Vec<_> = cfg.post_order().collect();
    let mut terminal: SecondaryMap<_, bool> = SecondaryMap::new();
    loop {
        let mut changed = false;
        for &block in &blocks {
            if terminal[block] || accesses[block] {
                continue;
            }
            let halts = function.layout.last_inst_of(block).is_some_and(|inst| {
                matches!(
                    isa.inst_set().resolve_inst(function.dfg.inst(inst)),
                    EvmMachineInstKind::EvmReturn(_) | EvmMachineInstKind::EvmRevert(_)
                )
            });
            if halts
                || (cfg.succs_of(block).next().is_some()
                    && cfg.succs_of(block).all(|next| terminal[*next]))
            {
                terminal[block] = true;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    ranges.retain(|range| !terminal[function.layout.inst_block(range.inst)]);
    ranges.sort_unstable_by_key(|range| (range.start_byte, range.end_byte, range.inst.as_u32()));
    ranges
}

fn machine_fixed_memory_write_range(
    function: &Function,
    isa: &EvmMachine,
    inst: InstId,
) -> Option<FixedMemoryWriteRange> {
    match isa.inst_set().resolve_inst(function.dfg.inst(inst)) {
        EvmMachineInstKind::EvmMstore(mstore) => {
            fixed_write_range(function, inst, *mstore.addr(), WORD_BYTES)
        }
        EvmMachineInstKind::EvmMstore8(mstore8) => {
            fixed_write_range(function, inst, *mstore8.addr(), 1)
        }
        EvmMachineInstKind::EvmCalldataCopy(copy) => {
            fixed_write_range_from_len_value(function, inst, *copy.dst_addr(), *copy.len())
        }
        EvmMachineInstKind::EvmCodeCopy(copy) => {
            fixed_write_range_from_len_value(function, inst, *copy.dst_addr(), *copy.len())
        }
        EvmMachineInstKind::EvmExtCodeCopy(copy) => {
            fixed_write_range_from_len_value(function, inst, *copy.dst_addr(), *copy.len())
        }
        EvmMachineInstKind::EvmReturnDataCopy(copy) => {
            fixed_write_range_from_len_value(function, inst, *copy.dst_addr(), *copy.len())
        }
        EvmMachineInstKind::EvmMcopy(copy) => {
            fixed_write_range_from_len_value(function, inst, *copy.dest(), *copy.len())
        }
        EvmMachineInstKind::EvmCall(call) => {
            fixed_write_range_from_len_value(function, inst, *call.ret_addr(), *call.ret_len())
        }
        EvmMachineInstKind::EvmCallCode(call) => {
            fixed_write_range_from_len_value(function, inst, *call.ret_addr(), *call.ret_len())
        }
        EvmMachineInstKind::EvmDelegateCall(call) => {
            fixed_write_range_from_len_value(function, inst, *call.ret_addr(), *call.ret_len())
        }
        EvmMachineInstKind::EvmStaticCall(call) => {
            fixed_write_range_from_len_value(function, inst, *call.ret_addr(), *call.ret_len())
        }
        _ => None,
    }
}

fn fixed_write_range_from_len_value(
    function: &Function,
    inst: InstId,
    addr: ValueId,
    len: ValueId,
) -> Option<FixedMemoryWriteRange> {
    fixed_write_range(function, inst, addr, value_imm_u32(function, len)?)
}

fn fixed_write_range(
    function: &Function,
    inst: InstId,
    addr: ValueId,
    len: u32,
) -> Option<FixedMemoryWriteRange> {
    if len == 0 {
        return None;
    }
    let start_byte = value_imm_u32(function, addr)?;
    let end_byte = start_byte.checked_add(len)?;
    Some(FixedMemoryWriteRange {
        inst,
        start_byte,
        end_byte,
    })
}

pub(crate) struct ArenaBaseFacts {
    pub(crate) has_dynamic_frames: bool,
    pub(crate) has_stackify_fixed_slot_spills: bool,
    /// Some malloc lowers through the heap path, which reads the free-pointer
    /// slot, so compiler-owned memory must stay out of it.
    pub(crate) has_heap_mallocs: bool,
}

/// The loop-invariant part of arena-base selection: fixed-address memory
/// reservations scanned from every function's instructions. Computed once per
/// section and combined with the iteration-dependent [`ArenaBaseFacts`] by
/// [`choose_arena_base`].
pub(crate) fn scan_fixed_reservations(
    module: &Module,
    funcs: &[FuncRef],
    entry: FuncRef,
    includes: &[FuncRef],
    backend: &EvmBackend,
    analyses: &FxHashMap<FuncRef, memory_plan::FuncPreAnalysis>,
) -> Result<SectionMemoryLayout, String> {
    // A literal access is reserved exactly. Any other access with no
    // allocation origin lies in the fixed region, so it raises the arena to the
    // region's end.
    let mut layout = SectionMemoryLayout::new(module.ctx.evm_fixed_memory_limit())?;
    for &func in funcs {
        let analysis = expect_func_entry(analyses, func, "pre-analysis");
        module.func_store.view(func, |function| {
            reserve_function_memory_layout(
                &mut layout,
                func,
                function,
                backend,
                &analysis.prov.value,
            )
        })?;
    }
    if memory_plan::align_up_to_word(layout.max_reserved_end).is_none() {
        return Err(format!(
            "EVM fixed-address memory access ends at 0x{:x}, in the last word of the address space, so no memory can be placed above it",
            layout.max_reserved_end
        ));
    }
    // Any reservation already starts the arena at 0x20 or above.
    if layout.arena_base() == 0
        && observes_allocation_address(module, funcs, entry, includes, &backend.isa)
    {
        layout.reserve_len(0, WORD_BYTES);
    }
    Ok(layout)
}

pub(crate) fn choose_arena_base(
    fixed_reservations: &SectionMemoryLayout,
    facts: ArenaBaseFacts,
) -> u32 {
    let mut layout = fixed_reservations.clone();

    if facts.has_stackify_fixed_slot_spills {
        layout.reserve_len(0, fixed_slots::FIXED_SLOTS_END_BYTES);
    }
    if facts.has_heap_mallocs {
        layout.reserve_len(FREE_PTR_SLOT_START, WORD_BYTES);
    }
    if facts.has_dynamic_frames {
        layout.reserve_len(FREE_PTR_SLOT_START, WORD_BYTES);
        layout.reserve_len(DYN_SP_SLOT_START, WORD_BYTES);
    }

    layout.arena_base()
}

pub(crate) fn prepare_section(
    backend: &EvmBackend,
    work: SectionWorkModule,
) -> Result<EvmPreparedSection, String> {
    let module = work.module();
    let pipeline = EvmPipeline::new(backend);
    let _span = info_span!(
        "sonatina.codegen.evm.prepare_section",
        funcs = module.funcs().len()
    )
    .entered();
    let pipeline = pipeline.run(&work)?;
    let funcs = pipeline.funcs;
    let ptr_escape = pipeline.ptr_escape;
    let membership = work.membership();

    {
        let _span = debug_span!("sonatina.codegen.evm.func_behavior").entered();
        func_behavior::analyze_module(module);
    }

    prepare_machine_section_after_pipeline(backend, work, funcs, ptr_escape, membership)
}

fn prepare_machine_section_after_pipeline(
    backend: &EvmBackend,
    work: SectionWorkModule,
    funcs: Vec<FuncRef>,
    ptr_escape: PtrEscapeSummaries,
    membership: SectionMembership,
) -> Result<EvmPreparedSection, String> {
    let source_module = work.module();
    let pre_analyses = compute_high_evm_pre_analyses(source_module, &funcs, backend, &ptr_escape);
    let schedule = CallGraphSchedule::compute(source_module, &funcs);
    let fixed_reservations = scan_fixed_reservations(
        source_module,
        &funcs,
        work.entry(),
        work.includes(),
        backend,
        &pre_analyses,
    )?;
    let allocation_addrs =
        fixed_slots::allocation_addresses(source_module, &funcs, work.entry(), &pre_analyses);
    let mut fixed_slot_effects = FxHashSet::default();
    let mut backend_spills = BackendSpillPlan::default();
    let mut last_convergence_error = None;
    // Lowering and allocation facts are rebuilt each iteration. Only structural
    // search results survive, within this section's fixed backend profile.
    let search_caches = Mutex::new(SectionStackifySearchCaches::default());

    for iteration in 0..MAX_FINAL_SPILL_RESERVE_ITERS {
        let placement = compute_semantic_memory_placement(
            source_module,
            MemoryPlacementSection {
                schedule: &schedule,
                funcs: &funcs,
                entry: work.entry(),
                includes: work.includes(),
                fixed_reservations: &fixed_reservations,
            },
            &pre_analyses,
            &ptr_escape,
            &fixed_slot_effects,
            backend,
            &backend_spills,
        );

        let mut machine = lower_section_to_machine(&work, &funcs, &placement, backend)?;
        let mut recorder = backend
            .record_lowering
            .then(|| StepRecorder::new(machine.work.module(), &funcs));
        // The machine passes remove blocks from the source map; the record
        // keeps the map lowering built.
        let lowered_blocks: Option<FxHashMap<_, Vec<_>>> = backend.record_lowering.then(|| {
            funcs
                .iter()
                .map(|&func| {
                    let map =
                        expect_func_entry(&machine.source_to_machine.funcs, func, "source map");
                    let blocks = source_module.func_store.view(func, |function| {
                        function
                            .layout
                            .iter_block()
                            .filter_map(|block| Some((block, map.blocks[block]?)))
                            .collect()
                    });
                    (func, blocks)
                })
                .collect()
        });
        run_machine_opt_pipeline(
            machine.work.module(),
            &funcs,
            backend.late_cleanup_profile,
            backend.switch_lowering_strategy,
            backend.stackify_reach_depth,
            recorder.as_mut(),
        )?;
        machine.source_to_machine.retain_live(machine.work.module());

        let machine_isa = EvmMachine::new(machine.work.module().ctx.triple);
        let machine_schedule = CallGraphSchedule::compute(machine.work.module(), &funcs);
        // Machine passes only merge equal values, so a machine value still
        // addresses what its source values do.
        let machine_allocation_addrs = funcs
            .iter()
            .map(|&func| {
                let map = expect_func_entry(&machine.source_to_machine.funcs, func, "source map");
                let addrs = machine.work.module().func_store.view(func, |function| {
                    fixed_slots::machine_allocation_addresses(
                        function,
                        map,
                        &allocation_addrs[&func],
                    )
                });
                (func, addrs)
            })
            .collect();
        let machine_analyses = prepare_machine_stackify_analyses(
            machine.work.module(),
            &machine_schedule,
            backend,
            &placement,
            &machine_allocation_addrs,
            &search_caches,
        )?;
        if let Some(recorder) = recorder.as_mut() {
            // The splitter ran in the analyses, which change nothing else.
            let kind = (MachinePassKind::EdgeSplit, StepKind::EdgeSplit);
            StepRecorder::run_pass(Some(recorder), machine.work.module(), &funcs, kind, |_| {});
        }
        // Recompute fixed-slot effects from the current machine allocation.
        let actual_fixed_slot_effects: FxHashSet<FuncRef> = machine_analyses
            .iter()
            .filter_map(|(&func, analysis)| analysis.alloc.uses_scratch_spills().then_some(func))
            .collect();
        let function_entry_jump_targets =
            compute_function_entry_jump_targets(machine.work.module(), &funcs);

        let mut machine_final_spill_inputs: Vec<_> = sonatina_ir::parallel::map_owned(
            &machine.work.module().func_store,
            machine_analyses.into_iter().collect::<Vec<_>>(),
            |(func, analysis)| {
                let func_placement = expect_func_entry(&placement.funcs, func, "placement");
                let func_map =
                    expect_func_entry(&machine.source_to_machine.funcs, func, "source map");
                let mem_plan = MachineFuncPlan::from_semantic(&func_placement.mem_plan, func_map);
                let reserve = backend_spills
                    .reserves
                    .get(&func)
                    .copied()
                    .unwrap_or_default();
                let mut spills = FinalSpillObjects::compute(
                    &analysis.alloc,
                    &analysis.stable_final_spill_values,
                );
                let fixed_writes =
                    machine
                        .work
                        .module()
                        .func_store
                        .view(func, |machine_function| {
                            spills.share_disjoint_objects(machine_function, &analysis.alloc);
                            machine_fixed_memory_write_ranges(
                                machine_function,
                                &machine_isa,
                                &analysis.alloc,
                            )
                        });
                MachineFinalSpillInput {
                    func,
                    analysis,
                    mem_plan,
                    final_scratch_reserve: func_placement.final_scratch_reserve,
                    reserve,
                    fixed_writes,
                    spills,
                }
            },
        );
        machine_final_spill_inputs.sort_unstable_by_key(|input| input.func.as_u32());

        let optional_final_spill_placements = FinalSpillChoiceCtx {
            schedule: &schedule,
            base_placement: &placement,
            fixed_reservations: &fixed_reservations,
            funcs: &funcs,
            base_fixed_slot_effects: &actual_fixed_slot_effects,
            inputs: &machine_final_spill_inputs,
            #[cfg(debug_assertions)]
            replan: FinalSpillReplanCtx {
                source_module,
                section_entry: work.entry(),
                section_includes: work.includes(),
                pre_analyses: &pre_analyses,
                ptr_escape: &ptr_escape,
                backend,
            },
        }
        .choose_optional_placements();

        let section_plan = EvmSectionPlan {
            arena_base: placement.arena_base,
            dyn_base: placement.global_dyn_base,
            scratch_peak_words: placement.scratch_peak_words,
            stable_chain_peak_words: placement.stable_chain_peak_words,
            shares_free_ptr: placement.shares_free_ptr,
        };

        let mut actual_spill_reserves: FxHashMap<FuncRef, BackendSpillReserve> =
            FxHashMap::default();
        let mut function_plans = FxHashMap::default();
        let results: Vec<_> = sonatina_ir::parallel::map_owned(
            &machine.work.module().func_store,
            machine_final_spill_inputs,
            |input| {
                let MachineFinalSpillInput {
                    func,
                    analysis,
                    mem_plan,
                    final_scratch_reserve,
                    reserve,
                    fixed_writes,
                    spills,
                    ..
                } = input;
                let func_placement = expect_func_entry(&placement.funcs, func, "placement");
                let func_map =
                    expect_func_entry(&machine.source_to_machine.funcs, func, "source map");
                let alloc = analysis.alloc;
                let mut stackify_trace = analysis.trace;
                let optional_placement = optional_final_spill_placements
                    .get(&func)
                    .copied()
                    .unwrap_or(OptionalFinalSpillPlacement::Scratch);
                let final_spills = allocate_final_spills(FinalSpillAllocationInput {
                    func,
                    alloc,
                    mem_plan,
                    final_scratch_reserve,
                    reserve,
                    fixed_writes,
                    spills,
                    optional_placement,
                })?;
                if let Some(trace) = &mut stackify_trace {
                    trace.remap_stack_objects(&final_spills.stack_obj_remap);
                }
                let frame_roots = machine
                    .work
                    .module()
                    .func_store
                    .view(func, |machine_function| {
                        compute_machine_frame_roots(
                            machine_function,
                            func_map,
                            &func_placement.mem_plan.alloca_loc,
                            &expect_func_entry(&pre_analyses, func, "pre-analysis")
                                .prov
                                .value,
                        )
                    });
                let (frame_summary, malloc_spill_bounds) =
                    machine.work.module().func_store.view(func, |function| {
                        let final_alloc = FinalAlloc::new(
                            final_spills.alloc.clone(),
                            final_spills.mem_plan.clone(),
                        );
                        let bounds = source_module.func_store.view(func, |source| {
                            compute_malloc_spill_bounds(
                                source,
                                function,
                                func_map,
                                &final_alloc,
                                &backend.isa,
                            )
                        });
                        (
                            compute_frame_summary(
                                function,
                                &final_alloc,
                                &final_spills.mem_plan,
                                &frame_roots,
                                placement.shares_free_ptr,
                            ),
                            bounds,
                        )
                    });
                let alias_plan = machine.work.module().func_store.view(func, |function| {
                    compute_late_block_alias_plan(
                        function,
                        &final_spills.alloc,
                        &frame_summary,
                        &evm_emission_block_order(function),
                    )
                });
                let LateBlockAliasPlan {
                    aliases: block_aliases,
                    emitted_block_order,
                } = alias_plan;
                let emitted_block_order = if backend.late_cleanup_profile != LateCleanupProfile::Off
                {
                    machine.work.module().func_store.view(func, |function| {
                        rewrite_evm_local_fallthrough_layout(
                            function,
                            &block_aliases,
                            emitted_block_order,
                            backend.late_cleanup_profile == LateCleanupProfile::Speed,
                        )
                    })
                } else {
                    emitted_block_order
                };
                let stackify_trace = stackify_trace.map(|trace| {
                    machine
                        .work
                        .module()
                        .func_store
                        .view(func, |function| trace.render(function, &final_spills.alloc))
                });
                Ok::<_, String>((
                    func,
                    final_spills.required_reserve,
                    final_spills.used_fallback,
                    malloc_spill_bounds,
                    EvmFunctionPlan {
                        alloc: final_spills.alloc,
                        emitted_block_order,
                        block_aliases,
                        mem_plan: final_spills.mem_plan,
                        frame_summary,
                        dyn_sp_plan: FuncDynSpPlan::default(),
                        entry_free_ptr: None,
                        function_entry_jumpdest: function_entry_jump_targets.contains(&func),
                        stackify_trace,
                    },
                ))
            },
        );
        let mut results = results.into_iter().collect::<Result<Vec<_>, _>>()?;
        results.sort_unstable_by_key(|(func, ..)| func.as_u32());
        let mut final_spill_fallback_funcs = Vec::new();
        let mut actual_malloc_spill_bounds = FxHashMap::default();
        for (func, required_reserve, used_fallback, bounds, plan) in results {
            actual_malloc_spill_bounds.insert(func, bounds);
            actual_spill_reserves.insert(func, required_reserve);
            if used_fallback {
                final_spill_fallback_funcs.push(func);
            }
            function_plans.insert(func, plan);
        }

        let mem_plans: FxHashMap<FuncRef, MachineFuncPlan> = function_plans
            .iter()
            .map(|(&func, plan)| (func, plan.mem_plan.clone()))
            .collect();
        let frame_summaries: FxHashMap<FuncRef, FrameSummary> = function_plans
            .iter()
            .map(|(&func, plan)| (func, plan.frame_summary.clone()))
            .collect();
        let dyn_sp_plans = compute_machine_dyn_sp_plan(
            machine.work.module(),
            &machine_schedule,
            machine.work.entry(),
            &mem_plans,
            &frame_summaries,
        );
        for (func, dyn_sp_plan) in dyn_sp_plans {
            function_plans
                .get_mut(&func)
                .unwrap_or_else(|| panic!("missing function plan for {}", func.as_u32()))
                .dyn_sp_plan = dyn_sp_plan;
        }
        if let Some(free_ptr) = placement.section_entry_free_ptr {
            let kind = if placement.section_entry_reentered {
                DynSpInitKind::Checked
            } else {
                DynSpInitKind::Always
            };
            function_plans
                .get_mut(&machine.work.entry())
                .expect("missing section entry function plan")
                .entry_free_ptr = Some((free_ptr, kind));
        }

        let reserve_peak = backend_spills
            .reserves
            .values()
            .map(|reserve| reserve.max_words())
            .max()
            .unwrap_or(0);
        let actual_peak = actual_spill_reserves
            .values()
            .map(|reserve| reserve.max_words())
            .max()
            .unwrap_or(0);
        debug!(
            iteration,
            reserve_peak, actual_peak, "evm machine spill reserve iteration"
        );

        let fixed_slot_effects_satisfied = actual_fixed_slot_effects
            .iter()
            .all(|func| fixed_slot_effects.contains(func));
        let spill_reserve_satisfied = actual_spill_reserves.iter().all(|(func, actual)| {
            backend_spills
                .reserves
                .get(func)
                .copied()
                .unwrap_or_default()
                .satisfies(*actual)
        });
        let spill_bounds_satisfied = actual_malloc_spill_bounds.iter().all(|(func, bounds)| {
            bounds.iter().all(|(inst, bound)| {
                placement.funcs[func]
                    .mem_plan
                    .malloc_future_abs_words
                    .get(inst)
                    .is_some_and(|reserved| reserved >= bound)
            })
        });
        let fallback_satisfied = final_spill_fallback_funcs.is_empty();
        last_convergence_error = Some(final_spill_convergence_error(
            iteration,
            &backend_spills.reserves,
            &actual_spill_reserves,
            &fixed_slot_effects,
            &actual_fixed_slot_effects,
            &final_spill_fallback_funcs,
            &section_plan,
        ));

        if !spill_bounds_satisfied {
            last_convergence_error
                .as_mut()
                .expect("convergence diagnostic was recorded")
                .push_str("; per-allocation spill bounds are not satisfied");
        }

        if spill_reserve_satisfied
            && fixed_slot_effects_satisfied
            && spill_bounds_satisfied
            && fallback_satisfied
        {
            if std::env::var_os("SONATINA_MEM_LOOP_STATS").is_some() {
                eprintln!(
                    "MEM_LOOP_STATS funcs={} iterations={} final_spill_funcs={} optional_spill_funcs={}",
                    funcs.len(),
                    iteration + 1,
                    actual_spill_reserves
                        .values()
                        .filter(|reserve| !reserve.is_empty())
                        .count(),
                    optional_final_spill_placements.len(),
                );
            }
            // Fixed-slot eligibility counts only the slot bytes below the arena
            // as IR data (`fixed_slots::FixedSlotSummaries`).
            assert!(
                actual_fixed_slot_effects.is_empty()
                    || placement.arena_base >= fixed_slots::FIXED_SLOTS_END_BYTES,
                "fixed-slot spills kept with the static arena at 0x{:x}",
                placement.arena_base,
            );
            validate_committed_final_spill_section(&section_plan, &function_plans)?;
            for &func in &funcs {
                let plan = expect_func_entry(&function_plans, func, "function plan");
                machine.work.module().func_store.view(func, |function| {
                    validate_dynamic_terminal_payload_spills(
                        func,
                        function,
                        &plan.alloc,
                        &plan.mem_plan,
                    )
                })?;
            }
            let mut globals: Vec<_> = membership.globals.iter().copied().collect();
            globals.sort_unstable();
            let lowering = recorder
                .zip(lowered_blocks)
                .map(|(recorder, lowered_blocks)| {
                    PreparedLowering::new(
                        source_module,
                        &funcs,
                        &backend.isa,
                        &placement,
                        &backend_spills.reserves,
                        lowered_blocks,
                        recorder.finish(backend.late_cleanup_profile),
                    )
                });
            return Ok(EvmPreparedSection {
                work: machine.work,
                funcs,
                globals,
                used_embed_symbols: membership.used_embed_symbols,
                section_plan,
                function_plans,
                lowering,
            });
        }
        if spill_reserve_satisfied
            && fixed_slot_effects_satisfied
            && spill_bounds_satisfied
            && !fallback_satisfied
        {
            return Err(final_spill_fallback_with_satisfied_reserves_error(
                &final_spill_fallback_funcs,
                &section_plan,
            ));
        }

        backend_spills.reserves =
            pointwise_max_reserve_maps(&backend_spills.reserves, &actual_spill_reserves);
        for (func, bounds) in actual_malloc_spill_bounds {
            let known = backend_spills.malloc_bounds.entry(func).or_default();
            for (inst, bound) in bounds {
                known
                    .entry(inst)
                    .and_modify(|known| *known = (*known).max(bound))
                    .or_insert(bound);
            }
        }
        fixed_slot_effects.extend(actual_fixed_slot_effects);
        debug!(
            iteration,
            actual_peak, "rerunning evm machine prepare with larger spill/scratch reserve"
        );
    }

    Err(last_convergence_error.unwrap_or_else(|| {
        format!(
            "EVM final-spill memory placement did not converge after {MAX_FINAL_SPILL_RESERVE_ITERS} iterations"
        )
    }))
}

fn pointwise_max_reserve_maps(
    old: &FxHashMap<FuncRef, BackendSpillReserve>,
    new: &FxHashMap<FuncRef, BackendSpillReserve>,
) -> FxHashMap<FuncRef, BackendSpillReserve> {
    let mut out = old.clone();
    for (&func, &reserve) in new {
        out.entry(func)
            .and_modify(|cur| *cur = cur.pointwise_max(reserve))
            .or_insert(reserve);
    }
    out
}

fn final_spill_convergence_error(
    iteration: usize,
    backend_spill_reserves: &FxHashMap<FuncRef, BackendSpillReserve>,
    actual_spill_reserves: &FxHashMap<FuncRef, BackendSpillReserve>,
    fixed_slot_effects: &FxHashSet<FuncRef>,
    actual_fixed_slot_effects: &FxHashSet<FuncRef>,
    final_spill_fallback_funcs: &[FuncRef],
    section_plan: &EvmSectionPlan,
) -> String {
    let mut reserve_deltas: Vec<_> = actual_spill_reserves
        .iter()
        .filter_map(|(&func, &actual)| {
            let current = backend_spill_reserves
                .get(&func)
                .copied()
                .unwrap_or_default();
            (!current.satisfies(actual)).then_some(format!(
                "func{} previous={:?} actual={:?}",
                func.as_u32(),
                current,
                actual
            ))
        })
        .collect();
    reserve_deltas.sort();

    let mut scratch_delta: Vec<_> = actual_fixed_slot_effects
        .iter()
        .filter(|func| !fixed_slot_effects.contains(func))
        .map(|func| format!("func{}", func.as_u32()))
        .collect();
    scratch_delta.sort();

    let mut fallback_funcs: Vec<_> = final_spill_fallback_funcs
        .iter()
        .map(|func| format!("func{}", func.as_u32()))
        .collect();
    fallback_funcs.sort();

    format!(
        "EVM final-spill memory placement did not converge after {MAX_FINAL_SPILL_RESERVE_ITERS} iterations; last_iteration={iteration}; arena_base=0x{:x}; scratch_peak_words={}; stable_chain_peak_words={}; reserve_delta=[{}]; scratch_effect_delta=[{}]; fallback_funcs=[{}]",
        section_plan.arena_base,
        section_plan.scratch_peak_words,
        section_plan.stable_chain_peak_words,
        reserve_deltas.join(", "),
        scratch_delta.join(", "),
        fallback_funcs.join(", ")
    )
}

fn final_spill_fallback_with_satisfied_reserves_error(
    final_spill_fallback_funcs: &[FuncRef],
    section_plan: &EvmSectionPlan,
) -> String {
    let mut funcs: Vec<_> = final_spill_fallback_funcs
        .iter()
        .map(|func| format!("func{}", func.as_u32()))
        .collect();
    funcs.sort();
    format!(
        "EVM final-spill placement used fallback despite satisfied reserves; this indicates incomplete reserve accounting: funcs=[{}]; arena_base=0x{:x}; scratch_peak_words={}; stable_chain_peak_words={}",
        funcs.join(", "),
        section_plan.arena_base,
        section_plan.scratch_peak_words,
        section_plan.stable_chain_peak_words,
    )
}

fn validate_committed_final_spill_section(
    section_plan: &EvmSectionPlan,
    function_plans: &FxHashMap<FuncRef, EvmFunctionPlan>,
) -> Result<(), String> {
    for (&func, plan) in function_plans {
        if plan.mem_plan.arena_base != section_plan.arena_base {
            return Err(format!(
                "EVM committed final-spill plan has inconsistent arena base: func{} plan=0x{:x} section=0x{:x}",
                func.as_u32(),
                plan.mem_plan.arena_base,
                section_plan.arena_base
            ));
        }
        if plan.mem_plan.scratch_words > section_plan.scratch_peak_words {
            return Err(format!(
                "EVM committed final-spill plan exceeds section scratch peak: func{} scratch_words={} scratch_peak_words={} arena_base=0x{:x}",
                func.as_u32(),
                plan.mem_plan.scratch_words,
                section_plan.scratch_peak_words,
                section_plan.arena_base
            ));
        }
        if let memory_plan::StableMode::StableAbs { base_word } = plan.mem_plan.stable_mode
            && plan.mem_plan.stable_words != 0
            && base_word < plan.mem_plan.scratch_words
        {
            return Err(format!(
                "EVM static stable frame starts inside scratch in committed final-spill plan: func{} stable_base_word={} scratch_words={} arena_base=0x{:x}; scratch_peak_words={}; stable_chain_peak_words={}",
                func.as_u32(),
                base_word,
                plan.mem_plan.scratch_words,
                section_plan.arena_base,
                section_plan.scratch_peak_words,
                section_plan.stable_chain_peak_words,
            ));
        }
        if let memory_plan::StableMode::StableAbs { base_word } = plan.mem_plan.stable_mode {
            let stable_end = base_word
                .checked_add(plan.mem_plan.stable_words)
                .ok_or_else(|| {
                    format!(
                        "EVM committed final-spill plan stable end overflow: func{} base_word={} stable_words={}",
                        func.as_u32(),
                        base_word,
                        plan.mem_plan.stable_words
                    )
                })?;
            let static_end = section_plan
                .scratch_peak_words
                .checked_add(section_plan.stable_chain_peak_words)
                .ok_or_else(|| {
                    format!(
                        "EVM committed final-spill section static end overflow: arena_base=0x{:x}; scratch_peak_words={}; stable_chain_peak_words={}",
                        section_plan.arena_base,
                        section_plan.scratch_peak_words,
                        section_plan.stable_chain_peak_words
                    )
                })?;
            if stable_end > static_end {
                return Err(format!(
                    "EVM committed final-spill plan exceeds section static memory: func{} stable_end={} static_end={} arena_base=0x{:x}; scratch_peak_words={}; stable_chain_peak_words={}",
                    func.as_u32(),
                    stable_end,
                    static_end,
                    section_plan.arena_base,
                    section_plan.scratch_peak_words,
                    section_plan.stable_chain_peak_words,
                ));
            }
        }
    }

    Ok(())
}

pub(crate) fn compute_return_escape_caller_clamp_words(
    schedule: &CallGraphSchedule,
    plan: &ProgramMemoryPlan,
) -> FxHashMap<FuncRef, u32> {
    let abs_clobber_words = compute_abs_clobber_words(schedule, plan);
    let clobber = |func: FuncRef| {
        abs_clobber_words
            .get(&func)
            .copied()
            .or_else(|| {
                plan.funcs
                    .get(&func)
                    .map(SemanticFuncPlan::active_abs_words)
            })
            .unwrap_or(0)
    };

    // clamp(f) = max over callers c of max(clobber(c), clamp(c)). One
    // forward-topo pass over the condensation; within a cyclic SCC every
    // member is transitively a caller of every other, so the SCC folds its
    // own members' clobber bounds.
    let mut incoming: FxHashMap<SccRef, u32> = FxHashMap::default();
    let mut clamp_words: FxHashMap<FuncRef, u32> = FxHashMap::default();
    for &scc_ref in &schedule.topo {
        let members = schedule.members(scc_ref);
        let scc_max_clobber = members.iter().map(|&func| clobber(func)).max().unwrap_or(0);
        let mut clamp = incoming.get(&scc_ref).copied().unwrap_or(0);
        if schedule.sccs.scc_info(scc_ref).is_cycle {
            clamp = clamp.max(scc_max_clobber);
        }
        for &func in members {
            clamp_words.insert(func, clamp);
        }
        let push = clamp.max(scc_max_clobber);
        for callee_scc in schedule.scc_edges.get(&scc_ref).into_iter().flatten() {
            incoming
                .entry(*callee_scc)
                .and_modify(|cur| *cur = (*cur).max(push))
                .or_insert(push);
        }
    }

    clamp_words
}

fn prepare_high_evm_pre_analysis(
    function: &mut Function,
    module: &ModuleCtx,
    backend: &EvmBackend,
    ptr_escape: &PtrEscapeSummaries,
) -> memory_plan::FuncPreAnalysis {
    let _span = trace_span!("sonatina.codegen.evm.prepare_high_evm_pre_analysis").entered();
    let mut cfg = ControlFlowGraph::new();
    {
        let _span = trace_span!("sonatina.codegen.evm.pre_analysis.compute_cfg").entered();
        cfg.compute(function);
    }

    {
        let _span = trace_span!("sonatina.codegen.evm.pre_analysis.split_critical_edges").entered();
        let mut splitter = CriticalEdgeSplitter::new();
        splitter.run(function, &mut cfg);
    }

    let block_order = {
        let _span = trace_span!("sonatina.codegen.evm.pre_analysis.compute_domtree").entered();
        let mut dom = DomTree::new();
        dom.compute(&cfg);
        dom.rpo().to_owned()
    };

    let inst_liveness = {
        let _span = trace_span!("sonatina.codegen.evm.pre_analysis.compute_liveness").entered();
        let mut liveness = Liveness::new();
        liveness.compute(function, &cfg);

        let mut inst_liveness = InstLiveness::new();
        inst_liveness.compute(function, &cfg, &liveness);
        inst_liveness
    };

    let value_aliases = {
        let _span = trace_span!("sonatina.codegen.evm.pre_analysis.canonicalize_aliases").entered();
        backend.compute_high_evm_value_aliases(function, module)
    };

    let (prov, heap_bound_prov) = {
        let _span = trace_span!("sonatina.codegen.evm.pre_analysis.compute_provenance").entered();
        let prov = compute_provenance(function, module, &backend.isa, ptr_escape);
        let heap_bound_prov = compute_heap_bound_provenance(function, module, &backend.isa, &prov);
        (prov, heap_bound_prov)
    };

    memory_plan::FuncPreAnalysis {
        cfg,
        inst_liveness,
        block_order,
        value_aliases,
        prov,
        heap_bound_prov,
    }
}

fn compute_high_evm_pre_analyses(
    module: &Module,
    funcs: &[FuncRef],
    backend: &EvmBackend,
    ptr_escape: &PtrEscapeSummaries,
) -> FxHashMap<FuncRef, memory_plan::FuncPreAnalysis> {
    let _span = debug_span!("sonatina.codegen.evm.compute_high_evm_pre_analyses").entered();
    let mut results: Vec<_> = sonatina_ir::parallel::map(&module.func_store, funcs, |&func| {
        let analysis = module.func_store.modify(func, |function| {
            prepare_high_evm_pre_analysis(function, &module.ctx, backend, ptr_escape)
        });
        (func, analysis)
    });
    results.sort_unstable_by_key(|(func, _)| func.as_u32());

    let mut analyses = FxHashMap::default();
    for (func, analysis) in results {
        analyses.insert(func, analysis);
    }
    analyses
}

#[cfg(test)]
mod tests {
    use crate::{
        isa::evm::test_util::osaka_triple,
        stackalloc::{Action, StackifyAlloc},
    };
    use sonatina_ir::{
        I256, Immediate, Linkage, Signature, Type,
        builder::{FunctionBuilder, ModuleBuilder},
        func_cursor::InstInserter,
        inst::{
            control_flow::{Br, Call, Jump, Return},
            evm::{
                EvmCalldataCopy, EvmMstore, EvmMstore8, EvmReturn, EvmRevert, EvmStaticCall,
                machine_inst_set::EvmMachineInstSet,
            },
        },
        isa::{Isa, evm::EvmMachine},
        module::ModuleCtx,
    };

    use super::{
        FixedMemoryWriteRange, MemoryLayoutReservation, SectionMemoryLayout,
        machine_fixed_memory_write_ranges,
    };

    fn machine_builder() -> ModuleBuilder {
        ModuleBuilder::new(ModuleCtx::new(&EvmMachine::new(osaka_triple())))
    }

    fn word(builder: &mut FunctionBuilder<InstInserter>, val: i64) -> sonatina_ir::ValueId {
        builder.make_imm_value(Immediate::from_i256(I256::from(val), Type::I256))
    }

    fn collect_machine_write_ranges(
        args: &[Type],
        insert: impl FnOnce(&mut FunctionBuilder<InstInserter>, &'static EvmMachineInstSet),
    ) -> Vec<FixedMemoryWriteRange> {
        let mb = machine_builder();
        let func_ref = mb
            .declare_function(Signature::new_unit("test_func", Linkage::Public, args))
            .expect("test function declaration succeeds");
        let machine = EvmMachine::new(mb.triple());
        let is = machine.inst_set();
        let mut builder = mb.func_builder::<InstInserter>(func_ref);

        let entry = builder.append_block();
        builder.switch_to_block(entry);
        insert(&mut builder, is);
        builder.insert_inst_no_result(Return::new_unit(is));
        builder.seal_all();
        builder.finish();

        let module = mb.build();
        module.func_store.view(func_ref, |function| {
            machine_fixed_memory_write_ranges(function, &machine, &StackifyAlloc::default())
        })
    }

    fn range_bytes(ranges: &[FixedMemoryWriteRange]) -> Vec<(u32, u32)> {
        ranges
            .iter()
            .map(|range| (range.start_byte, range.end_byte))
            .collect()
    }

    #[test]
    fn arena_floor_is_the_word_aligned_fixed_region_end() {
        for (limit, floor) in [
            (None, 0xa0),
            (Some(0), 0),
            (Some(0x24), 0x40),
            (Some(0x200), 0x200),
        ] {
            let mut layout = SectionMemoryLayout::new(limit).unwrap();
            layout.reserve_len(0, 0x21);
            assert_eq!(
                layout.arena_base(),
                0x40,
                "{limit:?}: literal reservation only"
            );
            layout.apply(MemoryLayoutReservation::ConservativeFloor);
            assert_eq!(
                layout.arena_base(),
                floor.max(0x40),
                "{limit:?}: with the floor"
            );
            assert_eq!(
                SectionMemoryLayout::new(limit).unwrap().fixed_region_end,
                floor
            );
        }
        assert!(SectionMemoryLayout::new(Some(u32::MAX)).is_err());
    }

    #[test]
    fn terminal_write_exemption_requires_halting_paths_without_allocator_accesses() {
        for case in [
            "return",
            "revert",
            "loop",
            "internal return",
            "call",
            "reload",
            "store",
        ] {
            let mb = machine_builder();
            let entry = mb
                .declare_function(Signature::new_unit("entry", Linkage::Public, &[Type::I256]))
                .unwrap();
            let callee = mb
                .declare_function(Signature::new_unit("callee", Linkage::Private, &[]))
                .unwrap();
            let isa = EvmMachine::new(mb.triple());
            let is = isa.inst_set();
            let mut builder = mb.func_builder::<InstInserter>(entry);
            let start = builder.append_block();
            let branch = builder.append_block();
            let other = builder.append_block();
            let exit = builder.append_block();
            builder.switch_to_block(start);
            let address = word(&mut builder, 0x140);
            let value = word(&mut builder, 7);
            let len = word(&mut builder, 32);
            builder.insert_inst_no_result(EvmMstore::new(is, address, value));
            builder.insert_inst_no_result(Jump::new(is, branch));
            builder.switch_to_block(branch);
            if case == "call" {
                builder.insert_inst_no_result(Call::new(is, callee, Default::default()));
            }
            let condition = builder.func.arg_values[0];
            builder.insert_inst_no_result(Br::new(is, condition, other, exit));
            builder.switch_to_block(other);
            builder.insert_inst_no_result(Jump::new(is, if case == "loop" { start } else { exit }));
            builder.switch_to_block(exit);
            if case == "internal return" {
                builder.insert_inst_no_result(Return::new_unit(is))
            } else if case == "revert" {
                builder.insert_inst_no_result(EvmRevert::new(is, address, len))
            } else {
                builder.insert_inst_no_result(EvmReturn::new(is, address, len))
            };
            builder.seal_all();
            builder.finish();
            let module = mb.build();
            let mut alloc = StackifyAlloc::default();
            if case == "reload" || case == "store" {
                let terminal = module.func_store.view(entry, |function| {
                    function.layout.last_inst_of(exit).unwrap()
                });
                alloc.touch_inst_actions(terminal);
                alloc.rewrite_action_lists(
                    |_, mut actions| {
                        actions.push(if case == "reload" {
                            Action::MemLoadAbs(0x140)
                        } else {
                            Action::MemStoreAbs(0x140)
                        });
                        actions
                    },
                    |_, actions| actions,
                    |actions| actions,
                );
            }
            module.func_store.view(entry, |function| {
                let ranges = machine_fixed_memory_write_ranges(function, &isa, &alloc);
                let expected = if case == "return" || case == "revert" {
                    vec![]
                } else {
                    vec![(0x140, 0x160)]
                };
                assert_eq!(range_bytes(&ranges), expected, "{case}");
            });
        }
    }

    #[test]
    fn fixed_write_collector_records_word_and_byte_stores() {
        let ranges = collect_machine_write_ranges(&[], |builder, is| {
            let word_addr = word(builder, 0x80);
            let byte_addr = word(builder, 0x123);
            let value = word(builder, 7);
            builder.insert_inst_no_result(EvmMstore::new(is, word_addr, value));
            builder.insert_inst_no_result(EvmMstore8::new(is, byte_addr, value));
        });

        assert_eq!(range_bytes(&ranges), vec![(0x80, 0xa0), (0x123, 0x124)]);
    }

    #[test]
    fn fixed_write_collector_records_copy_ranges() {
        let ranges = collect_machine_write_ranges(&[], |builder, is| {
            let dst = word(builder, 0x140);
            let offset = word(builder, 0);
            let len = word(builder, 0x45);
            builder.insert_inst_no_result(EvmCalldataCopy::new(is, dst, offset, len));
        });

        assert_eq!(range_bytes(&ranges), vec![(0x140, 0x185)]);
    }

    #[test]
    fn fixed_write_collector_records_staticcall_return_ranges() {
        let ranges = collect_machine_write_ranges(&[], |builder, is| {
            let gas = word(builder, 100_000);
            let ext_addr = word(builder, 0xabc);
            let arg_addr = word(builder, 0x20);
            let arg_len = word(builder, 0x40);
            let ret_addr = word(builder, 0x180);
            let ret_len = word(builder, 0x60);
            builder.insert_inst_no_result(EvmStaticCall::new(
                is, gas, ext_addr, arg_addr, arg_len, ret_addr, ret_len,
            ));
        });

        assert_eq!(range_bytes(&ranges), vec![(0x180, 0x1e0)]);
    }

    #[test]
    fn fixed_write_collector_ignores_zero_length_writes() {
        let ranges = collect_machine_write_ranges(&[], |builder, is| {
            let zero = word(builder, 0);
            let dst = word(builder, 0x140);
            let gas = word(builder, 100_000);
            let ext_addr = word(builder, 0xabc);
            let arg_addr = word(builder, 0x20);
            let arg_len = word(builder, 0x40);
            let ret_addr = word(builder, 0x180);
            builder.insert_inst_no_result(EvmCalldataCopy::new(is, dst, zero, zero));
            builder.insert_inst_no_result(EvmStaticCall::new(
                is, gas, ext_addr, arg_addr, arg_len, ret_addr, zero,
            ));
        });

        assert!(ranges.is_empty());
    }

    #[test]
    fn fixed_write_collector_ignores_non_constant_ranges() {
        let ranges = collect_machine_write_ranges(&[Type::I256], |builder, is| {
            let dynamic = builder.args()[0];
            let dst = word(builder, 0x140);
            let offset = word(builder, 0);
            let value = word(builder, 7);
            builder.insert_inst_no_result(EvmMstore::new(is, dynamic, value));
            builder.insert_inst_no_result(EvmCalldataCopy::new(is, dst, offset, dynamic));
        });

        assert!(ranges.is_empty());
    }
}
