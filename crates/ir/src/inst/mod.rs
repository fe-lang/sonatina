pub mod arith;
pub mod cast;
pub mod cmp;
pub mod control_flow;
pub mod data;
pub mod equiv;
pub mod evm;
#[macro_use]
pub mod inst_set;
pub mod logic;
pub mod native;

use std::{
    any::{Any, TypeId},
    io,
};

use dyn_clone::DynClone;
use macros::inst_prop;
use rustc_hash::FxHashSet;
use smallvec::SmallVec;

use crate::{
    InstSetBase, ValueId,
    effects::RecordEffects,
    ir_writer::{FuncWriteCtx, IrWrite},
    visitor::{Visitable, VisitableMut},
};

/// An opaque reference to dynamic [`Inst`].
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Copy, Hash)]
pub struct InstId(pub u32);
cranelift_entity::entity_impl!(InstId);

pub trait Inst:
    inst_set::sealed::Registered
    + DynClone
    + Any
    + Send
    + Sync
    + Visitable
    + VisitableMut
    + RecordEffects
{
    fn declared_effect_hint(&self) -> SideEffect;
    fn arity(&self) -> InstArity;
    fn as_text(&self) -> &'static str;
    fn is_terminator(&self) -> bool;
    fn kind(&self) -> InstClassKind {
        InstClassKind::Opaque
    }

    fn collect_values(&self) -> SmallVec<[ValueId; 2]> {
        let mut vs = SmallVec::new();

        self.for_each_value(&mut |v| vs.push(v));
        vs
    }

    fn collect_value_set(&self) -> FxHashSet<ValueId> {
        let mut vs = FxHashSet::default();

        self.for_each_value(&mut |v| {
            vs.insert(v);
        });
        vs
    }
}

pub use equiv::{
    BinaryInstKind, CastInstKind, InstClassKind, InstKeyExt, OwnedInstKey, UnaryInstKind,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum InstArity {
    Exact(usize),
    AtLeast(usize),
    AtMost(usize),
    Range { min: usize, max: usize },
}

impl InstArity {
    pub const fn accepts(self, arity: usize) -> bool {
        match self {
            Self::Exact(n) => arity == n,
            Self::AtLeast(n) => arity >= n,
            Self::AtMost(n) => arity <= n,
            Self::Range { min, max } => arity >= min && arity <= max,
        }
    }
}

pub trait InstExt: Inst {
    /// Checks if the this instruction type belongs to the given `InstSetBase`.
    ///
    /// # Returns
    ///
    /// * `Option<&dyn HasInst<Self>>` - If this instruction type belongs to the
    ///   set, returns `Some` with a reference to the corresponding `HasInst`.
    ///   Otherwise, returns `None`.
    fn belongs_to(isb: &dyn InstSetBase) -> Option<&dyn HasInst<Self>>;
}

impl IrWrite<FuncWriteCtx<'_>> for InstId {
    fn write<W>(&self, w: &mut W, ctx: &FuncWriteCtx) -> io::Result<()>
    where
        W: io::Write,
    {
        let inst = ctx.func.dfg.inst(*self);
        let write: &dyn InstWrite = InstDowncast::downcast(ctx.func.inst_set(), inst).unwrap();
        write.write(w, ctx)
    }
}

/// This trait works as a "proof" that a specific ISA contains `I`,
/// and then allows a construction of type `I` in that specific ISA context.
pub trait HasInst<I: Inst> {}

pub trait InstDowncast<'a>: Sized {
    /// `inst` as `Self`, given its concrete type, so that a caller that knows
    /// the type saves asking the instruction for it.
    ///
    /// # Safety
    ///
    /// `type_id` must be the `TypeId` of `inst`'s concrete type.
    unsafe fn downcast_typed(
        isb: &dyn InstSetBase,
        inst: &'a dyn Inst,
        type_id: TypeId,
    ) -> Option<Self>;

    fn downcast(isb: &dyn InstSetBase, inst: &'a dyn Inst) -> Option<Self> {
        // SAFETY: the type is `inst`'s own.
        unsafe { Self::downcast_typed(isb, inst, inst.type_id()) }
    }

    fn map<F, R>(isb: &dyn InstSetBase, inst: &'a dyn Inst, f: F) -> Option<R>
    where
        F: FnOnce(Self) -> R,
    {
        let data = Self::downcast(isb, inst)?;
        Some(f(data))
    }
}

pub fn downcast<'a, Op: InstDowncast<'a>>(is: &dyn InstSetBase, inst: &'a dyn Inst) -> Option<Op> {
    <Op as InstDowncast>::downcast(is, inst)
}

impl<'a, T> InstDowncastMut<'a> for T
where
    T: InstDowncast<'a>,
{
    fn downcast_mut(isb: &dyn InstSetBase, inst: &'a mut dyn Inst) -> Option<Self> {
        InstDowncast::downcast(isb, inst)
    }
}

pub trait InstDowncastMut<'a>: Sized {
    fn downcast_mut(isb: &dyn InstSetBase, inst: &'a mut dyn Inst) -> Option<Self>;

    fn map_mut<F, R>(isb: &dyn InstSetBase, inst: &'a mut dyn Inst, f: F) -> Option<R>
    where
        F: FnOnce(Self) -> R,
    {
        let data = Self::downcast_mut(isb, inst)?;
        Some(f(data))
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SideEffect {
    None,
    Read,
    Write,
    Control,
}

impl SideEffect {
    pub fn has_effect(&self) -> bool {
        !matches!(self, Self::None)
    }

    pub fn has_memory_effect(self) -> bool {
        matches!(self, Self::Read | Self::Write)
    }

    pub fn has_write_effect(self) -> bool {
        matches!(self, Self::Write)
    }
}

#[inst_prop]
trait InstWrite {
    fn write(&self, w: &mut dyn io::Write, ctx: &FuncWriteCtx) -> io::Result<()>;
    type Members = All;
}
