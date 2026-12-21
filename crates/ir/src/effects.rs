use bitflags::bitflags;
use cranelift_entity::entity_impl;
use smallvec::SmallVec;

use crate::{
    DataFlowGraph, I256, Immediate, InstId, Type, ValueId,
    bitset::BitSet,
    inst::{
        control_flow,
        data::{self, Memcopy, Memzero},
        evm::{
            EvmAddress, EvmApprove, EvmBalance, EvmBaseFee, EvmBlobBaseFee, EvmBlobHash,
            EvmBlockHash, EvmCall, EvmCallCode, EvmCallValue, EvmCalldataCopy, EvmCalldataLoad,
            EvmCalldataSize, EvmCaller, EvmChainId, EvmCodeCopy, EvmCodeLoad, EvmCodeSize,
            EvmCoinBase, EvmCreate, EvmCreate2, EvmDelegateCall, EvmExtCodeCopy, EvmExtCodeHash,
            EvmExtCodeSize, EvmFrameDataCopy, EvmFrameDataLoad, EvmFrameParam, EvmGas, EvmGasLimit,
            EvmGasPrice, EvmHasClaim, EvmInvalid, EvmKeccak256, EvmLog0, EvmLog1, EvmLog2, EvmLog3,
            EvmLog4, EvmMalloc, EvmMcopy, EvmMload, EvmMloadBytes, EvmMsize, EvmMstore, EvmMstore8,
            EvmNumber, EvmOrigin, EvmPrevRandao, EvmReturn, EvmReturnCode, EvmReturnDataCopy,
            EvmReturnDataSize, EvmRevert, EvmRevertWord, EvmSelfBalance, EvmSelfDestruct, EvmSload,
            EvmSstore, EvmStaticCall, EvmStop, EvmTimestamp, EvmTload, EvmTstore, EvmTxParam,
        },
    },
    isa::evm::space::{CALLDATA, CODE, MEMORY, RETURNDATA, STORAGE, TRANSIENT},
};

const EVM_WORD_BYTES: u32 = 32;
const EVM_FREE_PTR_SLOT: i64 = 0x40;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct AddressSpaceId(u32);
entity_impl!(AddressSpaceId);

impl AddressSpaceId {
    pub const fn new(raw: u32) -> Self {
        Self(raw)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AddressSpaceKind {
    Linear,
    Keyed,
    Opaque,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AddressSpaceDesc {
    pub id: AddressSpaceId,
    pub name: &'static str,
    pub kind: AddressSpaceKind,
    pub immutable: bool,
}

pub trait AddressSpaceInfo: Send + Sync {
    fn default_space(&self) -> AddressSpaceId;
    fn desc(&self, id: AddressSpaceId) -> AddressSpaceDesc;
    fn all_spaces(&self) -> &'static [AddressSpaceDesc];
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AccessKind {
    Read,
    Write,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AccessLoc {
    LinearExact {
        addr: ValueId,
        bytes: u32,
        ty: Type,
    },
    LinearExactImm {
        addr: Immediate,
        bytes: u32,
        ty: Type,
    },
    LinearRange {
        addr: ValueId,
        len: ValueId,
    },
    KeyedExact {
        key: ValueId,
        bytes: u32,
    },
    WholeSpace,
    Unknown,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MemoryAccess {
    pub space: AddressSpaceId,
    pub kind: AccessKind,
    /// The access happens whenever the instruction completes. A range write
    /// that must happen writes every byte of its range.
    pub must_happen: bool,
    pub loc: AccessLoc,
}

bitflags! {
    #[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
    pub struct OtherEffects: u8 {
        const OBSERVE = 1 << 0;
        const MUTATE  = 1 << 1;
        const CONTROL = 1 << 2;
        const ALLOC   = 1 << 3;
    }
}

bitflags! {
    #[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
    pub struct EffectBits: u8 {
        const MEM_READ  = 1 << 0;
        const MEM_WRITE = 1 << 1;
        const OBSERVE   = 1 << 2;
        const MUTATE    = 1 << 3;
        const CONTROL   = 1 << 4;
        const ALLOC     = 1 << 5;
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct InstEffectSummary {
    bits: EffectBits,
}

impl InstEffectSummary {
    pub fn from_bits(bits: EffectBits) -> Self {
        Self { bits }
    }

    pub fn bits(self) -> EffectBits {
        self.bits
    }

    pub fn has_effect(self) -> bool {
        !self.bits.is_empty()
    }

    pub fn may_read_memory(self) -> bool {
        self.bits.contains(EffectBits::MEM_READ)
    }

    pub fn may_write_memory(self) -> bool {
        self.bits.contains(EffectBits::MEM_WRITE)
    }

    pub fn may_observe_state(self) -> bool {
        self.bits
            .intersects(EffectBits::MEM_READ | EffectBits::OBSERVE)
    }

    pub fn may_mutate_state(self) -> bool {
        self.bits
            .intersects(EffectBits::MEM_WRITE | EffectBits::MUTATE | EffectBits::ALLOC)
    }

    pub fn may_transfer_control(self) -> bool {
        self.bits.contains(EffectBits::CONTROL)
    }

    pub fn may_allocate(self) -> bool {
        self.bits.contains(EffectBits::ALLOC)
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct InstEffects {
    pub accesses: SmallVec<[MemoryAccess; 2]>,
    pub other: OtherEffects,
}

impl InstEffects {
    pub fn summary(&self) -> InstEffectSummary {
        let mut bits = EffectBits::default();
        for access in &self.accesses {
            match access.kind {
                AccessKind::Read => bits.insert(EffectBits::MEM_READ),
                AccessKind::Write => bits.insert(EffectBits::MEM_WRITE),
            }
        }

        if self.other.contains(OtherEffects::OBSERVE) {
            bits.insert(EffectBits::OBSERVE);
        }
        if self.other.contains(OtherEffects::MUTATE) {
            bits.insert(EffectBits::MUTATE);
        }
        if self.other.contains(OtherEffects::CONTROL) {
            bits.insert(EffectBits::CONTROL);
        }
        if self.other.contains(OtherEffects::ALLOC) {
            bits.insert(EffectBits::ALLOC);
        }

        InstEffectSummary::from_bits(bits)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EffectCostClass {
    Pure,
    Observe,
    Mutate,
    Control,
    Return,
}

impl EffectCostClass {
    pub const fn base_cost(self) -> i32 {
        match self {
            Self::Pure => 1,
            Self::Observe => 2,
            Self::Mutate => 3,
            // Keep non-return control flow more expensive than a plain return so
            // inliner profitability matches the pre-refactor side-effect model.
            Self::Control => 2,
            Self::Return => 1,
        }
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct FuncEffectSummary {
    pub may_read_spaces: BitSet<AddressSpaceId>,
    pub may_write_spaces: BitSet<AddressSpaceId>,
    pub may_read_unknown: bool,
    pub may_write_unknown: bool,
    pub other: OtherEffects,
    pub noreturn: bool,
    pub may_commit_visible_writes: bool,
    pub will_return: bool,
    pub will_terminate: bool,
}

impl FuncEffectSummary {
    pub fn unknown_call() -> Self {
        Self {
            may_read_unknown: true,
            may_write_unknown: true,
            may_commit_visible_writes: true,
            ..Self::default()
        }
    }

    pub fn effect_summary(&self) -> InstEffectSummary {
        let mut bits = EffectBits::default();

        if self.may_read_memory() {
            bits.insert(EffectBits::MEM_READ);
        }
        if self.may_write_memory() {
            bits.insert(EffectBits::MEM_WRITE);
        }
        if self.other.contains(OtherEffects::OBSERVE) {
            bits.insert(EffectBits::OBSERVE);
        }
        if self.other.contains(OtherEffects::MUTATE) {
            bits.insert(EffectBits::MUTATE);
        }
        if self.may_transfer_control() {
            bits.insert(EffectBits::CONTROL);
        }
        if self.other.contains(OtherEffects::ALLOC) {
            bits.insert(EffectBits::ALLOC);
        }

        InstEffectSummary::from_bits(bits)
    }

    pub fn always_returns(&self) -> bool {
        self.will_return
    }

    pub fn never_returns(&self) -> bool {
        self.noreturn
    }

    pub fn always_terminates(&self) -> bool {
        self.will_terminate
    }

    pub fn may_return_to_caller(&self) -> bool {
        !self.never_returns()
    }

    pub fn may_read_memory(&self) -> bool {
        !self.may_read_spaces.is_empty() || self.may_read_unknown
    }

    pub fn may_write_memory(&self) -> bool {
        !self.may_write_spaces.is_empty() || self.may_write_unknown
    }

    pub fn may_observe_state(&self) -> bool {
        self.may_read_memory() || self.other.contains(OtherEffects::OBSERVE)
    }

    pub fn may_mutate_state(&self) -> bool {
        self.may_write_memory()
            || self
                .other
                .intersects(OtherEffects::MUTATE | OtherEffects::ALLOC)
    }

    pub fn may_transfer_control(&self) -> bool {
        self.never_returns() || !self.always_returns()
    }

    pub fn can_elide_if_unused_call(&self) -> bool {
        self.always_returns() && !self.may_mutate_state()
    }

    pub fn is_committing_noreturn(&self) -> bool {
        self.never_returns() && self.may_commit_visible_writes
    }

    pub fn union_with(&mut self, other: &Self) {
        self.may_read_spaces.union_with(&other.may_read_spaces);
        self.may_write_spaces.union_with(&other.may_write_spaces);
        self.may_read_unknown |= other.may_read_unknown;
        self.may_write_unknown |= other.may_write_unknown;
        self.other |= other.other;
        self.noreturn |= other.noreturn;
        self.may_commit_visible_writes |= other.may_commit_visible_writes;
        self.will_return |= other.will_return;
        self.will_terminate |= other.will_terminate;
    }

    pub fn summarize_inst_effects(&mut self, effects: &InstEffects) {
        for access in &effects.accesses {
            match access.kind {
                AccessKind::Read => {
                    self.may_read_spaces.insert(access.space);
                }
                AccessKind::Write => {
                    self.may_write_spaces.insert(access.space);
                }
            }
        }
        self.other |= effects.other & !OtherEffects::CONTROL;
    }
}

pub fn summarize_inst_effects(dfg: &DataFlowGraph, inst_id: InstId) -> InstEffectSummary {
    let mut summary = InstEffectSummary::default();
    dfg.inst(inst_id).record_effects(dfg, inst_id, &mut summary);
    summary
}

pub fn classify_inst_effects(dfg: &DataFlowGraph, inst_id: InstId) -> InstEffects {
    let mut effects = InstEffects::default();
    dfg.inst(inst_id).record_effects(dfg, inst_id, &mut effects);
    effects
}

/// Receives the effects an instruction records.
pub trait EffectSink {
    fn read_exact(&mut self, space: AddressSpaceId, addr: ValueId, bytes: u32, ty: Type);
    fn write_exact(&mut self, space: AddressSpaceId, addr: ValueId, bytes: u32, ty: Type);
    fn read_exact_imm(&mut self, space: AddressSpaceId, addr: Immediate, bytes: u32, ty: Type);
    fn write_exact_imm(&mut self, space: AddressSpaceId, addr: Immediate, bytes: u32, ty: Type);
    fn read_keyed(&mut self, space: AddressSpaceId, key: ValueId, bytes: u32);
    fn write_keyed(&mut self, space: AddressSpaceId, key: ValueId, bytes: u32);
    fn read_range(&mut self, space: AddressSpaceId, addr: ValueId, len: ValueId);
    /// Writes every byte of `[addr, addr + len)`.
    fn write_range(&mut self, space: AddressSpaceId, addr: ValueId, len: ValueId);
    /// Writes any part of `[addr, addr + len)`, possibly none of it.
    fn may_write_range(&mut self, space: AddressSpaceId, addr: ValueId, len: ValueId);
    fn read_whole(&mut self, space: AddressSpaceId);
    fn write_whole(&mut self, space: AddressSpaceId);
    fn add_other(&mut self, other: OtherEffects);
}

/// How a terminator exits the current function or execution context.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExitKind {
    /// Not a function or program exit (ordinary instruction or intra-function branch).
    None,
    /// Returns control to the caller, committing visible writes.
    Return,
    /// Terminates execution cleanly and commits visible writes.
    Commit,
    /// Aborts or reverts execution without committing visible writes.
    Abort,
    /// Statically unreachable terminator.
    Unreachable,
}

/// The effects of one instruction kind, a supertrait of [`Inst`] so that
/// classifying an instruction is one call on its kind. `#[derive(Inst)]`
/// implements it, recording nothing, for every kind that declares no side
/// effect; this module implements it for every kind that declares one.
///
/// [`Inst`]: crate::Inst
pub trait RecordEffects {
    fn exit_kind(&self) -> ExitKind {
        ExitKind::None
    }

    fn record_effects(&self, dfg: &DataFlowGraph, inst_id: InstId, sink: &mut dyn EffectSink);
}

impl EffectSink for InstEffects {
    fn read_exact(&mut self, space: AddressSpaceId, addr: ValueId, bytes: u32, ty: Type) {
        self.accesses.push(MemoryAccess {
            space,
            kind: AccessKind::Read,
            must_happen: true,
            loc: AccessLoc::LinearExact { addr, bytes, ty },
        });
    }

    fn write_exact(&mut self, space: AddressSpaceId, addr: ValueId, bytes: u32, ty: Type) {
        self.accesses.push(MemoryAccess {
            space,
            kind: AccessKind::Write,
            must_happen: true,
            loc: AccessLoc::LinearExact { addr, bytes, ty },
        });
    }

    fn read_exact_imm(&mut self, space: AddressSpaceId, addr: Immediate, bytes: u32, ty: Type) {
        self.accesses.push(MemoryAccess {
            space,
            kind: AccessKind::Read,
            must_happen: true,
            loc: AccessLoc::LinearExactImm { addr, bytes, ty },
        });
    }

    fn write_exact_imm(&mut self, space: AddressSpaceId, addr: Immediate, bytes: u32, ty: Type) {
        self.accesses.push(MemoryAccess {
            space,
            kind: AccessKind::Write,
            must_happen: true,
            loc: AccessLoc::LinearExactImm { addr, bytes, ty },
        });
    }

    fn read_keyed(&mut self, space: AddressSpaceId, key: ValueId, bytes: u32) {
        self.accesses.push(MemoryAccess {
            space,
            kind: AccessKind::Read,
            must_happen: true,
            loc: AccessLoc::KeyedExact { key, bytes },
        });
    }

    fn write_keyed(&mut self, space: AddressSpaceId, key: ValueId, bytes: u32) {
        self.accesses.push(MemoryAccess {
            space,
            kind: AccessKind::Write,
            must_happen: true,
            loc: AccessLoc::KeyedExact { key, bytes },
        });
    }

    fn read_range(&mut self, space: AddressSpaceId, addr: ValueId, len: ValueId) {
        self.accesses.push(MemoryAccess {
            space,
            kind: AccessKind::Read,
            must_happen: false,
            loc: AccessLoc::LinearRange { addr, len },
        });
    }

    fn write_range(&mut self, space: AddressSpaceId, addr: ValueId, len: ValueId) {
        self.accesses.push(MemoryAccess {
            space,
            kind: AccessKind::Write,
            must_happen: true,
            loc: AccessLoc::LinearRange { addr, len },
        });
    }

    fn may_write_range(&mut self, space: AddressSpaceId, addr: ValueId, len: ValueId) {
        self.accesses.push(MemoryAccess {
            space,
            kind: AccessKind::Write,
            must_happen: false,
            loc: AccessLoc::LinearRange { addr, len },
        });
    }

    fn read_whole(&mut self, space: AddressSpaceId) {
        self.accesses.push(MemoryAccess {
            space,
            kind: AccessKind::Read,
            must_happen: false,
            loc: AccessLoc::WholeSpace,
        });
    }

    fn write_whole(&mut self, space: AddressSpaceId) {
        self.accesses.push(MemoryAccess {
            space,
            kind: AccessKind::Write,
            must_happen: false,
            loc: AccessLoc::WholeSpace,
        });
    }

    fn add_other(&mut self, other: OtherEffects) {
        self.other |= other;
    }
}

impl InstEffectSummary {
    fn record_access(&mut self, kind: AccessKind) {
        match kind {
            AccessKind::Read => self.bits.insert(EffectBits::MEM_READ),
            AccessKind::Write => self.bits.insert(EffectBits::MEM_WRITE),
        }
    }
}

impl EffectSink for InstEffectSummary {
    fn read_exact(&mut self, _: AddressSpaceId, _: ValueId, _: u32, _: Type) {
        self.record_access(AccessKind::Read);
    }

    fn write_exact(&mut self, _: AddressSpaceId, _: ValueId, _: u32, _: Type) {
        self.record_access(AccessKind::Write);
    }

    fn read_exact_imm(&mut self, _: AddressSpaceId, _: Immediate, _: u32, _: Type) {
        self.record_access(AccessKind::Read);
    }

    fn write_exact_imm(&mut self, _: AddressSpaceId, _: Immediate, _: u32, _: Type) {
        self.record_access(AccessKind::Write);
    }

    fn read_keyed(&mut self, _: AddressSpaceId, _: ValueId, _: u32) {
        self.record_access(AccessKind::Read);
    }

    fn write_keyed(&mut self, _: AddressSpaceId, _: ValueId, _: u32) {
        self.record_access(AccessKind::Write);
    }

    fn read_range(&mut self, _: AddressSpaceId, _: ValueId, _: ValueId) {
        self.record_access(AccessKind::Read);
    }

    fn write_range(&mut self, _: AddressSpaceId, _: ValueId, _: ValueId) {
        self.record_access(AccessKind::Write);
    }

    fn may_write_range(&mut self, _: AddressSpaceId, _: ValueId, _: ValueId) {
        self.record_access(AccessKind::Write);
    }

    fn read_whole(&mut self, _: AddressSpaceId) {
        self.record_access(AccessKind::Read);
    }

    fn write_whole(&mut self, _: AddressSpaceId) {
        self.record_access(AccessKind::Write);
    }

    fn add_other(&mut self, other: OtherEffects) {
        if other.contains(OtherEffects::OBSERVE) {
            self.bits.insert(EffectBits::OBSERVE);
        }
        if other.contains(OtherEffects::MUTATE) {
            self.bits.insert(EffectBits::MUTATE);
        }
        if other.contains(OtherEffects::CONTROL) {
            self.bits.insert(EffectBits::CONTROL);
        }
        if other.contains(OtherEffects::ALLOC) {
            self.bits.insert(EffectBits::ALLOC);
        }
    }
}

/// Implements [`RecordEffects`] for each listed kind with the body after it,
/// whose parameters bind the instruction, its DFG, its id and the sink.
macro_rules! record_effects {
    () => {};
    ([exit: $exit:expr] $($ty:ty),+ => |$inst:pat_param, $dfg:pat_param, $id:pat_param, $sink:pat_param| $body:expr; $($rest:tt)*) => {
        $(
            impl RecordEffects for $ty {
                fn exit_kind(&self) -> ExitKind {
                    $exit
                }

                fn record_effects(
                    &self,
                    dfg: &DataFlowGraph,
                    inst_id: InstId,
                    sink: &mut dyn EffectSink,
                ) {
                    let ($inst, $dfg, $id, $sink) = (self, dfg, inst_id, sink);
                    $body
                }
            }
        )+
        record_effects!($($rest)*);
    };
    ($($ty:ty),+ => |$inst:pat_param, $dfg:pat_param, $id:pat_param, $sink:pat_param| $body:expr; $($rest:tt)*) => {
        $(
            impl RecordEffects for $ty {
                fn record_effects(
                    &self,
                    dfg: &DataFlowGraph,
                    inst_id: InstId,
                    sink: &mut dyn EffectSink,
                ) {
                    let ($inst, $dfg, $id, $sink) = (self, dfg, inst_id, sink);
                    $body
                }
            }
        )+
        record_effects!($($rest)*);
    };
}

record_effects! {
    data::Mload => |load, dfg, _, sink| {
        let bytes = dfg.ctx.size_of_unchecked(*load.ty()) as u32;
        let space = dfg.ctx.address_spaces().default_space();
        sink.read_exact(space, *load.addr(), bytes, *load.ty());
    };
    data::Mstore => |store, dfg, _, sink| {
        let bytes = dfg.ctx.size_of_unchecked(*store.ty()) as u32;
        let space = dfg.ctx.address_spaces().default_space();
        sink.write_exact(space, *store.addr(), bytes, *store.ty());
    };
    Memzero => |memzero, _, _, sink| sink.write_range(MEMORY, *memzero.dest(), *memzero.len());
    Memcopy => |copy, dfg, _, sink| {
        if !dfg.value_imm(*copy.len()).is_some_and(Immediate::is_zero) {
            sink.read_range(MEMORY, *copy.src(), *copy.len());
            sink.write_range(MEMORY, *copy.dest(), *copy.len());
        }
    };
    data::Alloca, data::ObjAlloc => |_, _, _, sink| sink.add_other(OtherEffects::ALLOC);
    data::ObjLoad, data::EnumGetTag, data::EnumAssertVariantRef => |_, _, _, sink| {
        sink.add_other(OtherEffects::OBSERVE);
    };
    data::ObjStore, data::EnumSetTag, data::EnumWriteVariant => |_, _, _, sink| {
        sink.add_other(OtherEffects::MUTATE);
    };
    data::BlackBox => |_, _, _, sink| sink.add_other(OtherEffects::OBSERVE | OtherEffects::MUTATE);
    data::EnumAssertVariant => |_, _, _, sink| {
        sink.add_other(OtherEffects::OBSERVE | OtherEffects::CONTROL);
    };
    // No finer model: they may read any space and write any mutable one.
    data::ObjMaterializeStack, data::MemAllocDynamic => |_, dfg, _, sink| {
        for desc in dfg.ctx.address_spaces().all_spaces() {
            sink.read_whole(desc.id);
            if !desc.immutable {
                sink.write_whole(desc.id);
            }
        }
        sink.add_other(OtherEffects::MUTATE);
    };
    control_flow::Call => |call, dfg, _, sink| {
        let summary = dfg.ctx.func_effects(*call.callee());
        record_func_summary(sink, &summary, dfg.ctx.address_spaces());
    };
    [exit: ExitKind::Return] control_flow::Return => |_, _, _, sink| sink.add_other(OtherEffects::CONTROL);
    [exit: ExitKind::Unreachable] control_flow::Unreachable => |_, _, _, sink| sink.add_other(OtherEffects::CONTROL);
    [exit: ExitKind::Commit] EvmStop => |_, _, _, sink| sink.add_other(OtherEffects::CONTROL);
    [exit: ExitKind::Abort] EvmInvalid, EvmRevertWord => |_, _, _, sink| sink.add_other(OtherEffects::CONTROL);
    EvmMload => |load, _, _, sink| {
        sink.read_exact(MEMORY, *load.addr(), EVM_WORD_BYTES, Type::I256);
    };
    EvmMloadBytes => |load, dfg, _, sink| {
        if let Some(imm) = dfg.value_const_imm(*load.len())
            && let Some(bytes) = imm.to_nonnegative_usize()
            && bytes <= EVM_WORD_BYTES as usize
        {
            if bytes > 0 {
                sink.read_exact(MEMORY, *load.addr(), bytes as u32, Type::I256);
            }
        } else {
            sink.read_range(MEMORY, *load.addr(), *load.len());
        }
    };
    EvmMstore => |store, _, _, sink| {
        sink.write_exact(MEMORY, *store.addr(), EVM_WORD_BYTES, Type::I256);
    };
    EvmMstore8 => |store, _, _, sink| sink.write_exact(MEMORY, *store.addr(), 1, Type::I8);
    EvmSload => |load, _, _, sink| sink.read_keyed(STORAGE, *load.key(), EVM_WORD_BYTES);
    EvmSstore => |store, _, _, sink| sink.write_keyed(STORAGE, *store.key(), EVM_WORD_BYTES);
    EvmTload => |load, _, _, sink| sink.read_keyed(TRANSIENT, *load.key(), EVM_WORD_BYTES);
    EvmTstore => |store, _, _, sink| sink.write_keyed(TRANSIENT, *store.key(), EVM_WORD_BYTES);
    EvmCalldataLoad => |load, dfg, inst_id, sink| {
        let ty = dfg
            .inst_result(inst_id)
            .map_or(Type::I256, |value| dfg.value_ty(value));
        sink.read_exact(CALLDATA, *load.data_offset(), EVM_WORD_BYTES, ty);
    };
    EvmCodeLoad => |load, _, _, sink| {
        sink.read_exact(CODE, *load.code_offset(), EVM_WORD_BYTES, Type::I256);
    };
    EvmKeccak256 => |keccak, _, _, sink| sink.read_range(MEMORY, *keccak.addr(), *keccak.len());
    EvmCalldataCopy => |copy, _, _, sink| {
        sink.read_range(CALLDATA, *copy.data_offset(), *copy.len());
        sink.write_range(MEMORY, *copy.dst_addr(), *copy.len());
    };
    EvmCodeCopy => |copy, _, _, sink| {
        sink.read_range(CODE, *copy.code_offset(), *copy.len());
        sink.write_range(MEMORY, *copy.dst_addr(), *copy.len());
    };
    EvmReturnDataCopy => |copy, _, _, sink| {
        sink.read_range(RETURNDATA, *copy.data_offset(), *copy.len());
        sink.write_range(MEMORY, *copy.dst_addr(), *copy.len());
    };
    EvmExtCodeCopy => |copy, _, _, sink| {
        sink.write_range(MEMORY, *copy.dst_addr(), *copy.len());
        sink.add_other(OtherEffects::OBSERVE);
    };
    // Frame data is transaction context that no instruction writes and that is
    // not calldata, so it has no address space. The frame lookup can halt,
    // even for a zero-length copy.
    EvmFrameDataCopy => |copy, _, _, sink| {
        sink.write_range(MEMORY, *copy.dst_addr(), *copy.len());
        sink.add_other(OtherEffects::OBSERVE | OtherEffects::CONTROL);
    };
    // EIP-5656: a zero-length copy does not access or expand memory,
    // regardless of either address. Positive-length self-copies still can.
    EvmMcopy => |mcopy, dfg, _, sink| {
        if !dfg.value_imm(*mcopy.len()).is_some_and(Immediate::is_zero) {
            sink.read_range(MEMORY, *mcopy.addr(), *mcopy.len());
            sink.write_range(MEMORY, *mcopy.dest(), *mcopy.len());
        }
    };
    EvmLog0, EvmLog1, EvmLog2, EvmLog3, EvmLog4 => |log, _, _, sink| {
        sink.read_range(MEMORY, *log.addr(), *log.len());
        sink.add_other(OtherEffects::MUTATE);
    };
    [exit: ExitKind::Commit] EvmReturn => |ret, _, _, sink| {
        sink.read_range(MEMORY, *ret.addr(), *ret.len());
        sink.add_other(OtherEffects::CONTROL);
    };
    [exit: ExitKind::Abort] EvmRevert => |revert, _, _, sink| {
        sink.read_range(MEMORY, *revert.addr(), *revert.len());
        sink.add_other(OtherEffects::CONTROL);
    };
    // Returns memory like `evm_return`, and also commits the approval to
    // transaction state like `evm_self_destruct` mutates account state.
    [exit: ExitKind::Commit] EvmApprove => |approve, _, _, sink| {
        sink.read_range(MEMORY, *approve.addr(), *approve.len());
        sink.add_other(OtherEffects::CONTROL | OtherEffects::MUTATE);
    };
    [exit: ExitKind::Commit] EvmReturnCode => |ret, _, _, sink| {
        sink.read_range(CODE, *ret.code_offset(), *ret.len());
        sink.add_other(OtherEffects::CONTROL);
    };
    EvmCreate, EvmCreate2 => |create, _, _, sink| {
        sink.read_range(MEMORY, *create.addr(), *create.len());
        sink.read_whole(STORAGE);
        sink.write_whole(STORAGE);
        sink.read_whole(TRANSIENT);
        sink.write_whole(TRANSIENT);
        sink.write_whole(RETURNDATA);
        sink.add_other(OtherEffects::MUTATE);
    };
    EvmCall, EvmCallCode, EvmDelegateCall => |call, _, _, sink| record_external_call_effects(
        sink,
        *call.arg_addr(),
        *call.arg_len(),
        *call.ret_addr(),
        *call.ret_len(),
        true,
    );
    EvmStaticCall => |call, _, _, sink| record_external_call_effects(
        sink,
        *call.arg_addr(),
        *call.arg_len(),
        *call.ret_addr(),
        *call.ret_len(),
        false,
    );
    EvmMalloc => |_, _, _, sink| {
        let addr = Immediate::from_i256(I256::from(EVM_FREE_PTR_SLOT), Type::I256);
        // Conservatively model every evm_malloc as touching the free-pointer slot,
        // even though transient malloc lowering can avoid memory[0x40].
        sink.read_exact_imm(MEMORY, addr, EVM_WORD_BYTES, Type::I256);
        sink.write_exact_imm(MEMORY, addr, EVM_WORD_BYTES, Type::I256);
        sink.add_other(OtherEffects::ALLOC);
    };
    [exit: ExitKind::Commit] EvmSelfDestruct => |_, _, _, sink| sink.add_other(OtherEffects::MUTATE | OtherEffects::CONTROL);
    EvmMsize => |_, _, _, sink| {
        sink.read_whole(MEMORY);
        sink.add_other(OtherEffects::OBSERVE);
    };
    EvmAddress, EvmBalance, EvmOrigin, EvmCaller, EvmCallValue, EvmCalldataSize, EvmCodeSize,
    EvmGasPrice, EvmExtCodeSize, EvmReturnDataSize, EvmExtCodeHash, EvmBlockHash, EvmCoinBase,
    EvmTimestamp, EvmNumber, EvmPrevRandao, EvmGasLimit, EvmChainId, EvmSelfBalance, EvmBaseFee,
    EvmBlobHash, EvmBlobBaseFee, EvmGas => |_, _, _, sink| sink.add_other(OtherEffects::OBSERVE);
    // Frame transaction context reads can halt in an invalid context or
    // with invalid selectors or frame indices.
    EvmFrameDataLoad, EvmHasClaim => |_, _, _, sink| {
        sink.add_other(OtherEffects::OBSERVE | OtherEffects::CONTROL);
    };
    EvmTxParam, EvmFrameParam => |param, dfg, _, sink| {
        // Selector 0x0b observes state gas, which SSTORE can charge or refill.
        if dfg.value_imm(*param.param()).is_none_or(|imm| imm.as_i256() == I256::from(0x0b)) {
            sink.read_whole(STORAGE);
        }
        sink.add_other(OtherEffects::OBSERVE | OtherEffects::CONTROL);
    };
}

fn record_external_call_effects(
    sink: &mut dyn EffectSink,
    arg_addr: ValueId,
    arg_len: ValueId,
    ret_addr: ValueId,
    ret_len: ValueId,
    may_write_state: bool,
) {
    sink.read_range(MEMORY, arg_addr, arg_len);
    // The callee's return data fills only a prefix of the output range.
    sink.may_write_range(MEMORY, ret_addr, ret_len);
    sink.read_whole(STORAGE);
    sink.read_whole(TRANSIENT);
    sink.write_whole(RETURNDATA);

    if may_write_state {
        sink.write_whole(STORAGE);
        sink.write_whole(TRANSIENT);
        sink.add_other(OtherEffects::MUTATE);
    } else {
        sink.add_other(OtherEffects::OBSERVE);
    }
}

fn record_func_summary(
    sink: &mut dyn EffectSink,
    summary: &FuncEffectSummary,
    spaces: &dyn AddressSpaceInfo,
) {
    sink.add_other(summary.other);

    if summary.noreturn || !summary.will_return {
        sink.add_other(OtherEffects::CONTROL);
    }

    for space in summary.may_read_spaces.iter() {
        sink.read_whole(space);
    }
    for space in summary.may_write_spaces.iter() {
        sink.write_whole(space);
    }

    if summary.may_read_unknown {
        for desc in spaces.all_spaces() {
            if !summary.may_read_spaces.contains(desc.id) {
                sink.read_whole(desc.id);
            }
        }
    }

    if summary.may_write_unknown {
        for desc in spaces.all_spaces() {
            if !desc.immutable && !summary.may_write_spaces.contains(desc.id) {
                sink.write_whole(desc.id);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use sonatina_triple::{Architecture, EvmVersion, OperatingSystem, TargetTriple, Vendor};

    use super::*;
    use crate::{
        Function, InstDowncast,
        builder::{FunctionBuilder, test_util::*},
        func_cursor::InstInserter,
        inst::{
            control_flow::Return,
            data::{Alloca, BlackBox, MemAllocDynamic, ObjAlloc, ObjLoad, ObjStore},
            evm::{
                EvmApprove, EvmFrameDataCopy, EvmMalloc, EvmMload, EvmMstore, EvmSelfDestruct,
                inst_set::EvmInstSet,
            },
        },
        isa::{Isa, evm::Evm},
    };

    fn inst_id_for<T>(func: &crate::Function) -> InstId
    where
        for<'a> &'a T: InstDowncast<'a>,
    {
        let is = func.inst_set();
        func.layout
            .iter_all_insts()
            .find(|&inst| <&T as InstDowncast>::downcast(is, func.dfg.inst(inst)).is_some())
            .expect("instruction should exist")
    }

    fn effects_for_inst<T>(func: &crate::Function) -> InstEffects
    where
        for<'a> &'a T: InstDowncast<'a>,
    {
        let inst = inst_id_for::<T>(func);
        func.dfg.effects(inst)
    }

    fn summary_for_inst<T>(func: &crate::Function) -> InstEffectSummary
    where
        for<'a> &'a T: InstDowncast<'a>,
    {
        let inst = inst_id_for::<T>(func);
        func.dfg.effect_summary(inst)
    }

    fn has_access(effects: &InstEffects, space: AddressSpaceId, kind: AccessKind) -> bool {
        effects
            .accesses
            .iter()
            .any(|access| access.space == space && access.kind == kind)
    }

    fn build_create_func() -> crate::Function {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[], Type::I256);
        let is = evm.inst_set();

        let block = builder.append_block();
        builder.switch_to_block(block);

        let ptr_ty = builder.ptr_type(Type::I256);
        let addr = builder.insert_inst_with(|| Alloca::new(is, Type::I256), ptr_ty);
        let zero = builder.make_imm_value(0i32);
        let created = builder.insert_inst_with(|| EvmCreate::new(is, zero, addr, zero), Type::I256);
        builder.insert_inst_no_result_with(|| Return::new_single(is, created));
        builder.seal_all();

        builder.func
    }

    fn build_create2_func() -> crate::Function {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[], Type::I256);
        let is = evm.inst_set();

        let block = builder.append_block();
        builder.switch_to_block(block);

        let ptr_ty = builder.ptr_type(Type::I256);
        let addr = builder.insert_inst_with(|| Alloca::new(is, Type::I256), ptr_ty);
        let zero = builder.make_imm_value(0i32);
        let created =
            builder.insert_inst_with(|| EvmCreate2::new(is, zero, addr, zero, zero), Type::I256);
        builder.insert_inst_no_result_with(|| Return::new_single(is, created));
        builder.seal_all();

        builder.func
    }

    fn build_malloc_func() -> crate::Function {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[], mb.ptr_type(Type::I8));
        let is = evm.inst_set();

        let block = builder.append_block();
        builder.switch_to_block(block);

        let size = builder.make_imm_value(Immediate::from_i256(I256::from(32), Type::I256));
        let ptr = builder.insert_inst_with(|| EvmMalloc::new(is, size), mb.ptr_type(Type::I8));
        builder.insert_inst_no_result_with(|| Return::new_single(is, ptr));
        builder.seal_all();

        builder.func
    }

    fn build_evm_machine_memory_func() -> crate::Function {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[], Type::I256);
        let is = evm.inst_set();

        let block = builder.append_block();
        builder.switch_to_block(block);

        let addr = builder.make_imm_value(Immediate::from_i256(I256::from(0), Type::I256));
        let value = builder.make_imm_value(Immediate::from_i256(I256::from(1), Type::I256));
        builder.insert_inst_no_result_with(|| EvmMstore::new(is, addr, value));
        let loaded = builder.insert_inst_with(|| EvmMload::new(is, addr), Type::I256);
        builder.insert_inst_no_result_with(|| Return::new_single(is, loaded));
        builder.seal_all();

        builder.func
    }

    fn build_object_memory_func() -> crate::Function {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[], Type::I256);
        let is = evm.inst_set();

        let block = builder.append_block();
        builder.switch_to_block(block);

        let obj =
            builder.insert_inst_with(|| ObjAlloc::new(is, Type::I256), mb.objref_type(Type::I256));
        let one = builder.make_imm_value(1i32);
        builder.insert_inst_no_result_with(|| ObjStore::new(is, obj, one));
        let loaded = builder.insert_inst_with(|| ObjLoad::new(is, obj), Type::I256);
        builder.insert_inst_no_result_with(|| Return::new_single(is, loaded));
        builder.seal_all();

        builder.func
    }

    fn build_self_destruct_func() -> crate::Function {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[], Type::I256);
        let is = evm.inst_set();

        let block = builder.append_block();
        builder.switch_to_block(block);

        let zero = builder.make_imm_value(0i32);
        builder.insert_inst_no_result_with(|| EvmSelfDestruct::new(is, zero));
        builder.seal_all();

        builder.func
    }

    fn evm_spaces() -> &'static dyn AddressSpaceInfo {
        Evm::new(TargetTriple::new(
            Architecture::Evm,
            Vendor::Ethereum,
            OperatingSystem::Evm(EvmVersion::Osaka),
        ))
        .address_spaces()
    }

    #[test]
    fn copies_require_a_potentially_nonzero_length() {
        for length in [Some(0), Some(1), Some(-1), None] {
            let mb = test_module_builder();
            let (evm, mut builder) = test_func_builder(&mb, &[Type::I256], Type::I256);
            let is = evm.inst_set();
            let block = builder.append_block();
            builder.switch_to_block(block);
            let addr = builder.make_imm_value(Immediate::from_i256(I256::from(-1), Type::I256));
            let len = length.map_or(builder.func.arg_values[0], |length| {
                builder.make_imm_value(Immediate::from_i256(I256::from(length), Type::I256))
            });
            // Even a self-copy may expand memory when its length is nonzero.
            builder.insert_inst_no_result_with(|| EvmMcopy::new(is, addr, addr, len));
            builder.insert_inst_no_result_with(|| Memcopy::new(is, addr, addr, len));
            builder.insert_inst_no_result_with(|| Return::new_single(is, len));
            builder.seal_all();

            for (effects, summary) in [
                (
                    effects_for_inst::<EvmMcopy>(&builder.func),
                    summary_for_inst::<EvmMcopy>(&builder.func),
                ),
                (
                    effects_for_inst::<Memcopy>(&builder.func),
                    summary_for_inst::<Memcopy>(&builder.func),
                ),
            ] {
                assert_eq!(effects.summary(), summary, "length={length:?}");
                if length == Some(0) {
                    assert_eq!(effects, InstEffects::default());
                    assert!(!summary.has_effect());
                } else {
                    assert_eq!(effects.accesses.len(), 2);
                    assert!(has_access(&effects, MEMORY, AccessKind::Read));
                    assert!(has_access(&effects, MEMORY, AccessKind::Write));
                    assert!(summary.may_mutate_state());
                }
            }
        }
    }

    #[test]
    fn fills_write_their_whole_range_but_call_outputs_may_not() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I256], Type::I256);
        let is = evm.inst_set();
        let block = builder.append_block();
        builder.switch_to_block(block);
        let arg = builder.func.arg_values[0];
        builder.insert_inst_no_result_with(|| Memzero::new(is, arg, arg));
        builder.insert_inst_no_result_with(|| EvmCalldataCopy::new(is, arg, arg, arg));
        builder.insert_inst_with(
            || EvmCall::new(is, arg, arg, arg, arg, arg, arg, arg),
            Type::I256,
        );
        builder.insert_inst_no_result_with(|| Return::new_single(is, arg));
        builder.seal_all();

        let memory_write_must_happen = |effects: InstEffects| {
            effects
                .accesses
                .into_iter()
                .find(|access| access.space == MEMORY && access.kind == AccessKind::Write)
                .expect("memory write")
                .must_happen
        };
        assert!(memory_write_must_happen(effects_for_inst::<Memzero>(
            &builder.func
        )));
        assert!(memory_write_must_happen(
            effects_for_inst::<EvmCalldataCopy>(&builder.func)
        ));
        assert!(!memory_write_must_happen(effects_for_inst::<EvmCall>(
            &builder.func
        )));
    }

    #[test]
    fn dynamic_alloc_reads_all_spaces_and_writes_only_mutable_spaces() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[], mb.ptr_type(Type::I8));
        let is = evm.inst_set();
        let block = builder.append_block();
        builder.switch_to_block(block);
        let size = builder.make_imm_value(Immediate::from_i256(I256::from(32), Type::I256));
        let ptr =
            builder.insert_inst_with(|| MemAllocDynamic::new(is, size), mb.ptr_type(Type::I8));
        builder.insert_inst_no_result_with(|| Return::new_single(is, ptr));
        builder.seal_all();

        let effects = effects_for_inst::<MemAllocDynamic>(&builder.func);
        assert_eq!(effects.other, OtherEffects::MUTATE);
        for desc in evm_spaces().all_spaces() {
            assert!(
                effects
                    .accesses
                    .iter()
                    .any(|access| access.space == desc.id && access.kind == AccessKind::Read),
                "missing read for {}",
                desc.name
            );

            assert_eq!(
                effects
                    .accesses
                    .iter()
                    .any(|access| access.space == desc.id && access.kind == AccessKind::Write),
                !desc.immutable,
                "unexpected write for {}",
                desc.name
            );
        }
    }

    #[test]
    fn unknown_write_summaries_skip_immutable_spaces() {
        let mut summary = FuncEffectSummary {
            may_write_unknown: true,
            ..FuncEffectSummary::default()
        };
        summary.may_read_spaces.insert(MEMORY);

        let mut effects = InstEffects::default();
        record_func_summary(&mut effects, &summary, evm_spaces());

        for desc in evm_spaces().all_spaces() {
            let has_write = effects
                .accesses
                .iter()
                .any(|access| access.space == desc.id && access.kind == AccessKind::Write);
            assert_eq!(
                has_write, !desc.immutable,
                "unexpected write summary for {}",
                desc.name
            );
        }
    }

    #[test]
    fn evm_create_effects_include_reentrant_state_and_returndata_barriers() {
        let func = build_create_func();
        let effects = effects_for_inst::<EvmCreate>(&func);

        assert!(has_access(&effects, MEMORY, AccessKind::Read));
        assert!(has_access(&effects, STORAGE, AccessKind::Read));
        assert!(has_access(&effects, STORAGE, AccessKind::Write));
        assert!(has_access(&effects, TRANSIENT, AccessKind::Read));
        assert!(has_access(&effects, TRANSIENT, AccessKind::Write));
        assert!(has_access(&effects, RETURNDATA, AccessKind::Write));
        assert!(!has_access(&effects, MEMORY, AccessKind::Write));
        assert_eq!(effects.other, OtherEffects::MUTATE);
    }

    #[test]
    fn evm_create2_effects_include_reentrant_state_and_returndata_barriers() {
        let func = build_create2_func();
        let effects = effects_for_inst::<EvmCreate2>(&func);

        assert!(has_access(&effects, MEMORY, AccessKind::Read));
        assert!(has_access(&effects, STORAGE, AccessKind::Read));
        assert!(has_access(&effects, STORAGE, AccessKind::Write));
        assert!(has_access(&effects, TRANSIENT, AccessKind::Read));
        assert!(has_access(&effects, TRANSIENT, AccessKind::Write));
        assert!(has_access(&effects, RETURNDATA, AccessKind::Write));
        assert!(!has_access(&effects, MEMORY, AccessKind::Write));
        assert_eq!(effects.other, OtherEffects::MUTATE);
    }

    #[test]
    fn evm_malloc_effects_touch_free_ptr_slot_without_whole_space_barriers() {
        let func = build_malloc_func();
        let effects = effects_for_inst::<EvmMalloc>(&func);

        assert_eq!(effects.accesses.len(), 2);
        assert!(effects.other.contains(OtherEffects::ALLOC));
        assert!(
            effects
                .accesses
                .iter()
                .all(|access| !matches!(access.loc, AccessLoc::WholeSpace))
        );

        let free_ptr = Immediate::from_i256(I256::from(EVM_FREE_PTR_SLOT), Type::I256);
        let [read, write] = effects.accesses.as_slice() else {
            panic!("expected exactly one read and one write");
        };

        for (access, kind) in [(read, AccessKind::Read), (write, AccessKind::Write)] {
            assert_eq!(access.space, MEMORY);
            assert_eq!(access.kind, kind);
            assert!(access.must_happen);
            match access.loc {
                AccessLoc::LinearExactImm { addr, bytes, ty } => {
                    assert_eq!(addr, free_ptr);
                    assert_eq!(bytes, EVM_WORD_BYTES);
                    assert_eq!(ty, Type::I256);
                }
                ref other => panic!("expected exact immediate access, got {other:?}"),
            }
        }
    }

    #[test]
    fn evm_machine_memory_ops_have_word_memory_effects() {
        let func = build_evm_machine_memory_func();
        let load = inst_id_for::<EvmMload>(&func);
        let store = inst_id_for::<EvmMstore>(&func);
        let load_addr = func.dfg.inst(load).collect_values()[0];
        let store_addr = func.dfg.inst(store).collect_values()[0];

        let load_effects = func.dfg.effects(load);
        assert_eq!(load_effects.accesses.len(), 1);
        assert_eq!(
            load_effects.accesses[0],
            MemoryAccess {
                space: MEMORY,
                kind: AccessKind::Read,
                must_happen: true,
                loc: AccessLoc::LinearExact {
                    addr: load_addr,
                    bytes: EVM_WORD_BYTES,
                    ty: Type::I256,
                },
            }
        );

        let store_effects = func.dfg.effects(store);
        assert_eq!(store_effects.accesses.len(), 1);
        assert_eq!(
            store_effects.accesses[0],
            MemoryAccess {
                space: MEMORY,
                kind: AccessKind::Write,
                must_happen: true,
                loc: AccessLoc::LinearExact {
                    addr: store_addr,
                    bytes: EVM_WORD_BYTES,
                    ty: Type::I256,
                },
            }
        );
    }

    #[test]
    fn obj_alloc_effects_are_tracked_as_alloc() {
        let func = build_object_memory_func();
        let effects = effects_for_inst::<ObjAlloc>(&func);

        assert!(effects.accesses.is_empty());
        assert_eq!(effects.other, OtherEffects::ALLOC);
    }

    #[test]
    fn obj_load_store_effects_do_not_fall_back_to_whole_space_barriers() {
        let func = build_object_memory_func();

        let load_effects = effects_for_inst::<ObjLoad>(&func);
        assert!(load_effects.accesses.is_empty());
        assert_eq!(load_effects.other, OtherEffects::OBSERVE);

        let store_effects = effects_for_inst::<ObjStore>(&func);
        assert!(store_effects.accesses.is_empty());
        assert_eq!(store_effects.other, OtherEffects::MUTATE);
    }

    #[test]
    fn black_box_is_opaque_without_accessing_memory() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[], Type::I32);
        let is = evm.inst_set();
        let block = builder.append_block();
        builder.switch_to_block(block);
        let input = builder.make_imm_value(1i32);
        let output = builder.insert_inst_with(|| BlackBox::new(is, input), Type::I32);
        builder.insert_inst_no_result_with(|| Return::new_single(is, output));
        builder.seal_all();

        let func = builder.func;
        let inst = inst_id_for::<BlackBox>(&func);
        let effects = func.dfg.effects(inst);
        assert!(effects.accesses.is_empty());
        assert_eq!(effects.other, OtherEffects::OBSERVE | OtherEffects::MUTATE);
        assert_eq!(func.dfg.effect_summary(inst), effects.summary());
        assert!(!func.dfg.has_value_semantics(inst));
        assert!(!func.dfg.can_drop_if_unused(inst));
        assert!(!func.dfg.can_speculate(inst));
    }

    #[test]
    fn self_destruct_summary_preserves_control_and_mutation_bits() {
        let func = build_self_destruct_func();
        let summary = summary_for_inst::<EvmSelfDestruct>(&func);

        assert_eq!(
            summary,
            effects_for_inst::<EvmSelfDestruct>(&func).summary()
        );
        assert!(summary.may_mutate_state());
        assert!(summary.may_transfer_control());
        assert!(summary.may_write_memory() || summary.may_mutate_state());
    }

    fn build_i256_evm_func(
        insert_body: impl FnOnce(&mut FunctionBuilder<InstInserter>, &EvmInstSet, ValueId),
    ) -> Function {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I256], Type::I256);
        let block = builder.append_block();
        builder.switch_to_block(block);
        let arg = builder.func.arg_values[0];
        insert_body(&mut builder, evm.inst_set(), arg);
        builder.seal_all();
        builder.func
    }

    #[test]
    fn approve_returns_memory_like_return_and_also_mutates_state() {
        let return_func = build_i256_evm_func(|builder, is, arg| {
            builder.insert_inst_no_result_with(|| EvmReturn::new(is, arg, arg));
        });
        let approve_func = build_i256_evm_func(|builder, is, arg| {
            builder.insert_inst_no_result_with(|| EvmApprove::new(is, arg, arg, arg));
        });
        let returned = effects_for_inst::<EvmReturn>(&return_func);
        let approved = effects_for_inst::<EvmApprove>(&approve_func);

        assert_eq!(approved.accesses, returned.accesses);
        assert_eq!(returned.other, OtherEffects::CONTROL);
        assert_eq!(approved.other, OtherEffects::CONTROL | OtherEffects::MUTATE);
        assert!(has_access(&approved, MEMORY, AccessKind::Read));
    }

    #[test]
    fn frame_data_and_claim_reads_can_halt_without_touching_memory() {
        let func = build_i256_evm_func(|builder, is, arg| {
            builder.insert_inst_with(|| EvmFrameDataLoad::new(is, arg, arg), Type::I256);
            builder.insert_inst_with(|| EvmHasClaim::new(is, arg, arg, arg), Type::I256);
            builder.insert_inst_no_result_with(|| Return::new_single(is, arg));
        });

        for effects in [
            effects_for_inst::<EvmFrameDataLoad>(&func),
            effects_for_inst::<EvmHasClaim>(&func),
        ] {
            assert_eq!(effects.other, OtherEffects::OBSERVE | OtherEffects::CONTROL);
            assert!(effects.accesses.is_empty());
        }
    }

    #[test]
    fn transaction_and_frame_parameters_can_halt_and_may_observe_state_gas() {
        for (selector, reads_storage) in [(Some(11), true), (None, true), (Some(8), false)] {
            let func = build_i256_evm_func(|builder, is, arg| {
                let selector = selector.map_or(arg, |n| {
                    builder.make_imm_value(Immediate::from_i256(I256::from(n), Type::I256))
                });
                builder.insert_inst_with(|| EvmTxParam::new(is, selector), Type::I256);
                builder.insert_inst_with(|| EvmFrameParam::new(is, arg, selector), Type::I256);
                builder.insert_inst_no_result_with(|| Return::new_single(is, arg));
            });

            for effects in [
                effects_for_inst::<EvmTxParam>(&func),
                effects_for_inst::<EvmFrameParam>(&func),
            ] {
                assert_eq!(effects.other, OtherEffects::OBSERVE | OtherEffects::CONTROL);
                if reads_storage {
                    let [access] = effects.accesses.as_slice() else {
                        panic!("one storage read expected, got {:?}", effects.accesses);
                    };
                    assert_eq!(access.loc, AccessLoc::WholeSpace);
                    assert_eq!(access.space, STORAGE);
                    assert_eq!(access.kind, AccessKind::Read);
                } else {
                    assert!(effects.accesses.is_empty());
                }
            }
        }
    }

    #[test]
    fn frame_data_copy_writes_memory_and_reads_no_calldata() {
        let func = build_i256_evm_func(|builder, is, arg| {
            builder.insert_inst_no_result_with(|| EvmFrameDataCopy::new(is, arg, arg, arg, arg));
            builder.insert_inst_no_result_with(|| Return::new_single(is, arg));
        });
        let effects = effects_for_inst::<EvmFrameDataCopy>(&func);

        assert_eq!(effects.accesses.len(), 1);
        assert!(has_access(&effects, MEMORY, AccessKind::Write));
        assert!(!has_access(&effects, CALLDATA, AccessKind::Read));
        assert_eq!(effects.other, OtherEffects::OBSERVE | OtherEffects::CONTROL);
    }

    #[test]
    fn exit_kind_classifies_terminators_and_ordinary_instructions() {
        use crate::{
            Inst, InstSetBase,
            inst::{
                control_flow::Unreachable,
                evm::{EvmReturn, EvmRevert, EvmTxParam},
            },
        };

        let func = build_i256_evm_func(|builder, is, arg| {
            builder.insert_inst_with(|| EvmTxParam::new(is, arg), Type::I256);
            builder.insert_inst_no_result_with(|| Return::new_single(is, arg));
            builder.insert_inst_no_result_with(|| EvmReturn::new(is, arg, arg));
            builder.insert_inst_no_result_with(|| EvmApprove::new(is, arg, arg, arg));
            builder.insert_inst_no_result_with(|| EvmRevert::new(is, arg, arg));
            builder.insert_inst_no_result_with(|| Unreachable::new(is));
        });

        let is = func.inst_set();
        let kind_of = |predicate: fn(&dyn InstSetBase, &dyn Inst) -> bool| -> ExitKind {
            func.layout
                .iter_all_insts()
                .map(|id| func.dfg.inst(id))
                .find(|inst| predicate(is, *inst))
                .expect("instruction must exist")
                .exit_kind()
        };
        assert_eq!(
            kind_of(|is, inst| <&EvmTxParam as InstDowncast>::downcast(is, inst).is_some()),
            ExitKind::None
        );
        assert_eq!(
            kind_of(|is, inst| <&Return as InstDowncast>::downcast(is, inst).is_some()),
            ExitKind::Return
        );
        assert_eq!(
            kind_of(|is, inst| <&EvmReturn as InstDowncast>::downcast(is, inst).is_some()),
            ExitKind::Commit
        );
        assert_eq!(
            kind_of(|is, inst| <&EvmApprove as InstDowncast>::downcast(is, inst).is_some()),
            ExitKind::Commit
        );
        assert_eq!(
            kind_of(|is, inst| <&EvmRevert as InstDowncast>::downcast(is, inst).is_some()),
            ExitKind::Abort
        );
        assert_eq!(
            kind_of(|is, inst| <&Unreachable as InstDowncast>::downcast(is, inst).is_some()),
            ExitKind::Unreachable
        );
    }
}
