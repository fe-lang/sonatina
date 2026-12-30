use std::fmt;

use macros::inst_prop;
use smallvec::{SmallVec, smallvec};

use crate::{
    BlockId, DataFlowGraph, Immediate, Type, ValueId, inst,
    module::{FuncRef, ModuleCtx},
    types::CompoundType,
};

mod arith;
mod cast;
mod cmp;
mod control_flow;
mod data;
mod evm;
mod logic;
#[cfg(test)]
mod test_state;

pub use evm::evm_signextend;

pub type EvalResults = SmallVec<[EvalValue; 1]>;

pub(crate) fn no_result() -> EvalResults {
    SmallVec::new()
}

pub(crate) fn single_result(value: EvalValue) -> EvalResults {
    smallvec![value]
}

#[inst_prop]
pub trait Interpret {
    fn interpret(&self, state: &mut dyn State) -> EvalResults;

    // TODO: Implement `Interpret` for all inst types and use
    // `type Members = All`
    type Members = (
        inst::arith::Neg,
        inst::arith::Fneg,
        inst::arith::Fadd,
        inst::arith::Fsub,
        inst::arith::Fmul,
        inst::arith::Fdiv,
        inst::arith::Fsqrt,
        inst::arith::Add,
        inst::arith::Uaddo,
        inst::arith::Uaddsat,
        inst::arith::Saddo,
        inst::arith::Saddsat,
        inst::arith::Sub,
        inst::arith::Usubo,
        inst::arith::Usubsat,
        inst::arith::Ssubo,
        inst::arith::Ssubsat,
        inst::arith::Mul,
        inst::arith::Umulo,
        inst::arith::Umulsat,
        inst::arith::Smulo,
        inst::arith::Smulsat,
        inst::arith::Snego,
        inst::arith::Sdiv,
        inst::arith::Udiv,
        inst::arith::Umod,
        inst::arith::Smod,
        inst::arith::Shl,
        inst::arith::Shr,
        inst::arith::Sar,
        inst::logic::Not,
        inst::logic::And,
        inst::logic::Or,
        inst::logic::Xor,
        inst::logic::Select,
        inst::logic::Bswap,
        inst::logic::Clz,
        inst::logic::Ctz,
        inst::cast::Sext,
        inst::cast::Zext,
        inst::cast::Trunc,
        inst::cast::TruncNuw,
        inst::cast::IntToPtr,
        inst::cast::PtrToInt,
        inst::cast::Bitcast,
        inst::cmp::Lt,
        inst::cmp::Feq,
        inst::cmp::Flt,
        inst::cmp::Fle,
        inst::cmp::Gt,
        inst::cmp::Slt,
        inst::cmp::Sgt,
        inst::cmp::Le,
        inst::cmp::Ge,
        inst::cmp::Sle,
        inst::cmp::Sge,
        inst::cmp::Eq,
        inst::cmp::Ne,
        inst::cmp::IsZero,
        inst::data::Mload,
        inst::data::Mstore,
        inst::data::BlackBox,
        inst::data::Gep,
        inst::data::GetFunctionPtr,
        inst::data::Alloca,
        inst::data::AggMake,
        inst::data::InsertValue,
        inst::data::ExtractValue,
        inst::data::SymAddr,
        inst::data::SymSize,
        inst::control_flow::Jump,
        inst::control_flow::Br,
        inst::control_flow::BrTable,
        inst::control_flow::Phi,
        inst::control_flow::Call,
        inst::control_flow::Return,
        inst::control_flow::Unreachable,
        inst::evm::EvmUdiv,
        inst::evm::EvmUdivo,
        inst::evm::EvmSdiv,
        inst::evm::EvmSdivo,
        inst::evm::EvmUmod,
        inst::evm::EvmUmodo,
        inst::evm::EvmSmod,
        inst::evm::EvmSmodo,
        inst::evm::EvmUaddsat,
        inst::evm::EvmSaddsat,
        inst::evm::EvmUsubsat,
        inst::evm::EvmSsubsat,
        inst::evm::EvmUmulsat,
        inst::evm::EvmSmulsat,
        inst::evm::EvmAddMod,
        inst::evm::EvmMulMod,
        inst::evm::EvmExp,
        inst::evm::EvmSignExtend,
        inst::evm::EvmByte,
        inst::evm::EvmKeccak256Words,
    );
}

pub trait State {
    /// Retrieves the evaluated value associated with the given `ValueId`.
    ///
    /// This method looks up the value corresponding to the provided `ValueId`
    /// from the current state. It is typically used in an interpreter to
    /// fetch the result of a previously computed expression or constant.
    ///
    /// NOTE: If the value cannot be found or is non-constant, this method is
    /// allowed to return an unknown (`Unknown`) value. A state
    /// needs to decide how to deal with the situation (e.g., report an
    /// error, or cause a panic).
    fn lookup_val(&mut self, value: ValueId) -> EvalValue;

    fn call_func(&mut self, func: FuncRef, args: Vec<EvalValue>) -> EvalResults;

    fn set_action(&mut self, action: Action);

    /// Returns the basic block that was executed immediately before
    /// the current block.
    ///
    /// This method retrieves the `BlockId` of the basic block that led to the
    /// current block.
    ///
    /// A state needs to handle the case where no previous block is found, and
    /// decide how to deal with the situation(e.g., report an error, or
    /// cause a panic).
    fn prev_block(&mut self) -> BlockId;

    fn load(&mut self, addr: EvalValue, ty: Type) -> EvalValue;

    fn store(&mut self, addr: EvalValue, value: EvalValue, ty: Type) -> EvalValue;

    fn alloca(&mut self, ty: Type) -> EvalValue;

    /// Reinterpret a value through its memory layout. Scalar-only analyses
    /// such as SCCP cannot represent the aggregate or its padding.
    fn bitcast_aggregate(&mut self, _value: EvalValue, _from: Type, _to: Type) -> EvalValue {
        EvalValue::Unknown
    }

    fn dfg(&self) -> &DataFlowGraph;
}

/// The type of the immediate that holds a scalar of `ty`: a pointer is held in
/// the target's pointer representation.
pub fn imm_ty(ctx: &ModuleCtx, ty: Type) -> Type {
    if ty.is_pointer(ctx) {
        ctx.type_layout.pointer_repl()
    } else {
        ty
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Action {
    Continue,
    JumpTo(BlockId),
    /// Indicate that branching instruction can't properly decide next
    /// destination.
    /// This happens e.g, the `BrTable` doesn't have a table entry that
    /// corresponds to scrutinee.
    FallThrough,
    Return(EvalResults),
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub enum EvalValue {
    Imm(Immediate),
    Aggregate {
        fields: Vec<EvalValue>,
        ty: Type,
    },
    #[default]
    Unknown,
}

impl EvalValue {
    /// One concrete value of `ty` for `self`: an unknown scalar becomes zero,
    /// and each field of a struct or array is fixed in turn, keeping those
    /// already set.
    pub fn fixed(self, ctx: &ModuleCtx, ty: Type) -> Self {
        let field_tys = match ty.resolve_compound(ctx) {
            Some(CompoundType::Struct(s)) => s.fields,
            Some(CompoundType::Array { elem, len }) => vec![elem; len],
            _ => {
                let imm_ty = imm_ty(ctx, ty);
                return match self {
                    EvalValue::Unknown if imm_ty.is_immediate() => {
                        EvalValue::Imm(Immediate::zero(imm_ty))
                    }
                    value => value,
                };
            }
        };
        let fields = match self {
            EvalValue::Aggregate { fields, .. } => fields,
            EvalValue::Unknown => vec![EvalValue::Unknown; field_tys.len()],
            value @ EvalValue::Imm(_) => return value,
        };
        EvalValue::Aggregate {
            fields: fields
                .into_iter()
                .zip(field_tys)
                .map(|(field, ty)| field.fixed(ctx, ty))
                .collect(),
            ty,
        }
    }

    pub fn with_imm<F, R>(self, f: F) -> Self
    where
        F: FnOnce(Immediate) -> R,
        R: Into<Self>,
    {
        match self {
            EvalValue::Imm(value) => f(value).into(),
            EvalValue::Aggregate { .. } => panic!("Type checker needs to handle this!"),
            EvalValue::Unknown => EvalValue::Unknown,
        }
    }

    pub fn zip_with_imm<F, R>(lhs: Self, rhs: Self, f: F) -> Self
    where
        F: FnOnce(Immediate, Immediate) -> R,
        R: Into<Self>,
    {
        match (lhs, rhs) {
            (EvalValue::Imm(l), EvalValue::Imm(r)) => f(l, r).into(),
            (EvalValue::Aggregate { .. }, _) => panic!("Type checker needs to handle this!"),
            (_, EvalValue::Aggregate { .. }) => panic!("Type checker needs to handle this!"),
            _ => EvalValue::Unknown,
        }
    }

    pub fn as_imm(&self) -> Option<Immediate> {
        match self {
            Self::Imm(imm) => Some(*imm),
            _ => None,
        }
    }

    pub fn is_unknown(&self) -> bool {
        matches!(self, Self::Unknown)
    }
}

impl fmt::Display for EvalValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Imm(imm) => write!(f, "{imm}"),
            Self::Aggregate { fields, .. } => {
                write!(f, "{{ ")?;
                let mut fields = fields.iter();
                if let Some(field) = fields.next() {
                    write!(f, "{field} ")?;
                }
                for field in fields {
                    write!(f, ",{field} ")?;
                }
                write!(f, " }}")
            }
            Self::Unknown => write!(f, "unknown"),
        }
    }
}

impl From<Immediate> for EvalValue {
    fn from(imm: Immediate) -> Self {
        Self::Imm(imm)
    }
}
