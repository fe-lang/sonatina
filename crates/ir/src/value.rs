//! This module contains Sonatine IR value definition.
use core::fmt;
use std::{io, ops};

use super::Type;
use crate::{
    GlobalVariableRef, I256, U256,
    inst::InstId,
    ir_writer::{FuncWriteCtx, IrWrite},
    module::ModuleCtx,
    types::CompoundTypeRef,
};

/// An opaque reference to [`Value`].
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Copy, Hash)]
pub struct ValueId(pub u32);
cranelift_entity::entity_impl!(ValueId);

impl IrWrite<FuncWriteCtx<'_>> for ValueId {
    fn write<W>(&self, w: &mut W, ctx: &FuncWriteCtx) -> io::Result<()>
    where
        W: io::Write,
    {
        if let Some(name) = ctx.value_name(*self) {
            write!(w, "{name}")
        } else {
            match ctx.func.dfg.value(*self) {
                Value::Immediate { imm, ty } => {
                    write!(w, "{imm}.")?;
                    ty.write(w, ctx)
                }

                Value::Global { gv, .. } => ctx
                    .func
                    .dfg
                    .ctx
                    .with_gv_store(|s| write!(w, "${}", s.gv_data(*gv).symbol)),

                Value::Zero { ty } => {
                    write!(w, "zero.")?;
                    ty.write(w, ctx)
                }

                Value::Arg { .. } | Value::Inst { .. } => {
                    write!(w, "v{}", self.0)
                }
            }
        }
    }
}

/// A value data definition.
#[derive(Debug, Clone)]
pub enum Value {
    /// The value is defined by an instruction.
    Inst {
        inst: InstId,
        result_idx: u16,
        ty: Type,
    },

    /// The value is a function argument.
    Arg { ty: Type, idx: usize },

    /// The value is immediate value.
    Immediate { imm: Immediate, ty: Type },

    /// The value is global value.
    Global { gv: GlobalVariableRef, ty: Type },

    /// The value of `ty` whose bits are all zero: zero for an integer, the null
    /// pointer or object reference, the tag of variant 0, an aggregate whose
    /// fields are each zero, the unit value. It is an ordinary constant; a null
    /// pointer or object reference names no location, so an access through it
    /// is undefined behavior.
    Zero { ty: Type },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Immediate {
    I1(bool),
    I8(i8),
    I16(i16),
    I32(i32),
    I64(i64),
    I128(i128),
    I256(I256),
    /// Raw IEEE-754 bits, retained so signed zero and NaN payloads survive IR round trips.
    F32(u32),
    F64(u64),
    EnumTag {
        enum_ty: CompoundTypeRef,
        value: I256,
    },
}

impl Immediate {
    pub fn ty(&self) -> Type {
        match self {
            Self::I1(..) => Type::I1,
            Self::I8(..) => Type::I8,
            Self::I16(..) => Type::I16,
            Self::I32(..) => Type::I32,
            Self::I64(..) => Type::I64,
            Self::I128(..) => Type::I128,
            Self::I256(..) => Type::I256,
            Self::F32(..) => Type::F32,
            Self::F64(..) => Type::F64,
            Self::EnumTag { enum_ty, .. } => Type::EnumTag(*enum_ty),
        }
    }

    pub fn udiv(self, rhs: Self) -> Self {
        self.apply_unsigned_binop(rhs, |lhs, rhs| lhs / rhs)
    }

    pub fn sdiv(self, rhs: Self) -> Self {
        self.apply_binop(rhs, |lhs, rhs| lhs.overflowing_div(rhs).0)
    }

    pub fn urem(self, rhs: Self) -> Self {
        self.apply_unsigned_binop(rhs, |lhs, rhs| lhs % rhs)
    }

    pub fn srem(self, rhs: Self) -> Self {
        self.apply_binop(rhs, |lhs, rhs| lhs.overflowing_rem(rhs).0)
    }

    pub fn lt(self, rhs: Self) -> Self {
        self.apply_binop_raw(rhs, |lhs, rhs| (lhs.to_u256() < rhs.to_u256()).into())
    }

    pub fn gt(self, rhs: Self) -> Self {
        self.apply_binop_raw(rhs, |lhs, rhs| (lhs.to_u256() > rhs.to_u256()).into())
    }

    pub fn slt(self, rhs: Self) -> Self {
        self.apply_binop_raw(rhs, |lhs, rhs| (lhs < rhs).into())
    }

    pub fn sgt(self, rhs: Self) -> Self {
        self.apply_binop_raw(rhs, |lhs, rhs| (lhs > rhs).into())
    }

    pub fn le(self, rhs: Self) -> Self {
        self.apply_binop_raw(rhs, |lhs, rhs| (lhs.to_u256() <= rhs.to_u256()).into())
    }

    pub fn ge(self, rhs: Self) -> Self {
        self.apply_binop_raw(rhs, |lhs, rhs| (lhs.to_u256() >= rhs.to_u256()).into())
    }

    pub fn sle(self, rhs: Self) -> Self {
        self.apply_binop_raw(rhs, |lhs, rhs| (lhs <= rhs).into())
    }

    pub fn sge(self, rhs: Self) -> Self {
        self.apply_binop_raw(rhs, |lhs, rhs| (lhs >= rhs).into())
    }

    pub fn sext(self, ty: Type) -> Self {
        debug_assert!(self.ty() <= ty);
        Self::from_i256(self.as_i256(), ty)
    }

    /// Reverses the order of the value's bytes; `i1` and `i8` values are
    /// unchanged.
    pub fn bswap(self) -> Self {
        match self {
            Self::I1(_) | Self::I8(_) => self,
            Self::I16(val) => Self::I16(val.swap_bytes()),
            Self::I32(val) => Self::I32(val.swap_bytes()),
            Self::I64(val) => Self::I64(val.swap_bytes()),
            Self::I128(val) => Self::I128(val.swap_bytes()),
            Self::I256(val) => Self::I256(I256::from_le_bytes(&val.to_u256().to_big_endian())),
            Self::F32(_) | Self::F64(_) => panic!("byte swap requires an integer"),
            Self::EnumTag { .. } => panic!("enum tags have no byte order"),
        }
    }

    /// The number of zero bits above the highest set bit, as a value of the
    /// same type: the width of the type for zero.
    pub fn clz(self) -> Self {
        let count = match self {
            Self::I1(val) => u32::from(!val),
            Self::I8(val) => val.leading_zeros(),
            Self::I16(val) => val.leading_zeros(),
            Self::I32(val) => val.leading_zeros(),
            Self::I64(val) => val.leading_zeros(),
            Self::I128(val) => val.leading_zeros(),
            Self::I256(val) => val.to_u256().leading_zeros(),
            Self::F32(_) | Self::F64(_) => panic!("bit count requires an integer"),
            Self::EnumTag { .. } => panic!("enum tags have no bit count"),
        };
        Self::from_i256(count.into(), self.ty())
    }

    /// The number of zero bits below the lowest set bit, as a value of the
    /// same type: the width of the type for zero.
    pub fn ctz(self) -> Self {
        let count = match self {
            Self::I1(val) => u32::from(!val),
            Self::I8(val) => val.trailing_zeros(),
            Self::I16(val) => val.trailing_zeros(),
            Self::I32(val) => val.trailing_zeros(),
            Self::I64(val) => val.trailing_zeros(),
            Self::I128(val) => val.trailing_zeros(),
            Self::I256(val) => val.to_u256().trailing_zeros(),
            Self::F32(_) | Self::F64(_) => panic!("bit count requires an integer"),
            Self::EnumTag { .. } => panic!("enum tags have no bit count"),
        };
        Self::from_i256(count.into(), self.ty())
    }

    pub fn zext(self, ty: Type) -> Self {
        debug_assert!(self.ty() <= ty);
        let i256: I256 = match self {
            Self::I1(val) => (val as u8).into(),
            Self::I8(val) => (val as u8).into(),
            Self::I16(val) => (val as u16).into(),
            Self::I32(val) => (val as u32).into(),
            Self::I64(val) => (val as u64).into(),
            Self::I128(val) => (val as u128).into(),
            Self::I256(val) => val,
            Self::F32(_) | Self::F64(_) => panic!("integer extension requires an integer"),
            Self::EnumTag { value, .. } => value,
        };

        Self::from_i256(i256, ty)
    }

    pub fn trunc(self, ty: Type) -> Self {
        debug_assert!(self.ty() >= ty);

        Self::from_i256(self.as_i256(), ty)
    }

    /// The scalar's storage bits, with unused high bits cleared. Unlike
    /// integer arithmetic this also preserves signed zero and NaN payloads.
    pub fn to_bits(self) -> U256 {
        match self {
            Self::F32(bits) => bits.into(),
            Self::F64(bits) => bits.into(),
            _ => self.unsigned_value(),
        }
    }

    /// Decode the low bits of a scalar in its immediate representation.
    pub fn from_bits(bits: U256, ty: Type) -> Self {
        match ty {
            Type::F32 => Self::F32(bits.low_u32()),
            Type::F64 => Self::F64(bits.low_u64()),
            _ => Self::from_i256(bits.into(), ty),
        }
    }

    /// Reinterpret an immediate. The verifier checks the storage sizes.
    /// Pointers use the target's integer representation here.
    pub fn bitcast(self, ty: Type) -> Self {
        Self::from_bits(self.to_bits(), ty)
    }

    pub fn imm_eq(self, rhs: Self) -> Self {
        debug_assert_eq!(self.ty(), rhs.ty());

        (self == rhs).into()
    }

    pub fn imm_ne(self, rhs: Self) -> Self {
        debug_assert_eq!(self.ty(), rhs.ty());

        (self != rhs).into()
    }

    pub fn overflowing_uadd(self, rhs: Self) -> (Self, bool) {
        debug_assert_eq!(self.ty(), rhs.ty());

        let ty = self.ty();
        let mask = self.mask_for_ty();
        let (sum, carry) = self.unsigned_value().overflowing_add(rhs.unsigned_value());
        let overflow = carry || sum > mask;
        (Self::from_i256(I256::from(sum & mask), ty), overflow)
    }

    pub fn saturating_uadd(self, rhs: Self) -> Self {
        debug_assert_eq!(self.ty(), rhs.ty());

        let (sum, overflow) = self.overflowing_uadd(rhs);
        if overflow {
            Self::all_one(self.ty())
        } else {
            sum
        }
    }

    pub fn overflowing_sadd(self, rhs: Self) -> (Self, bool) {
        debug_assert_eq!(self.ty(), rhs.ty());

        let ty = self.ty();
        if ty == Type::I256 {
            let lhs = self.as_i256();
            let rhs = rhs.as_i256();
            let result = lhs.overflowing_add(rhs).0;
            let overflow =
                lhs.is_negative() == rhs.is_negative() && result.is_negative() != lhs.is_negative();
            return (Self::from_i256(result, ty), overflow);
        }

        let raw = self.as_i256().overflowing_add(rhs.as_i256()).0;
        let result = Self::from_i256(raw, ty);
        (result, result.as_i256() != raw)
    }

    pub fn saturating_sadd(self, rhs: Self) -> Self {
        debug_assert_eq!(self.ty(), rhs.ty());

        let ty = self.ty();
        let (sum, overflow) = self.overflowing_sadd(rhs);
        if !overflow {
            return sum;
        }

        if self.is_negative() {
            Self::signed_min(ty)
        } else {
            Self::signed_max(ty)
        }
    }

    pub fn overflowing_usub(self, rhs: Self) -> (Self, bool) {
        debug_assert_eq!(self.ty(), rhs.ty());

        let ty = self.ty();
        let mask = self.mask_for_ty();
        let lhs = self.unsigned_value();
        let rhs = rhs.unsigned_value();
        let (diff, borrow) = lhs.overflowing_sub(rhs);
        let overflow = borrow || lhs < rhs;
        (Self::from_i256(I256::from(diff & mask), ty), overflow)
    }

    pub fn saturating_usub(self, rhs: Self) -> Self {
        debug_assert_eq!(self.ty(), rhs.ty());

        let (diff, overflow) = self.overflowing_usub(rhs);
        if overflow {
            Self::zero(self.ty())
        } else {
            diff
        }
    }

    pub fn overflowing_ssub(self, rhs: Self) -> (Self, bool) {
        debug_assert_eq!(self.ty(), rhs.ty());

        let ty = self.ty();
        if ty == Type::I256 {
            let lhs = self.as_i256();
            let rhs = rhs.as_i256();
            let result = lhs.overflowing_sub(rhs).0;
            let overflow =
                lhs.is_negative() != rhs.is_negative() && result.is_negative() != lhs.is_negative();
            return (Self::from_i256(result, ty), overflow);
        }

        let raw = self.as_i256().overflowing_sub(rhs.as_i256()).0;
        let result = Self::from_i256(raw, ty);
        (result, result.as_i256() != raw)
    }

    pub fn saturating_ssub(self, rhs: Self) -> Self {
        debug_assert_eq!(self.ty(), rhs.ty());

        let ty = self.ty();
        let (diff, overflow) = self.overflowing_ssub(rhs);
        if !overflow {
            return diff;
        }

        if self.is_negative() {
            Self::signed_min(ty)
        } else {
            Self::signed_max(ty)
        }
    }

    pub fn overflowing_umul(self, rhs: Self) -> (Self, bool) {
        debug_assert_eq!(self.ty(), rhs.ty());

        let ty = self.ty();
        let mask = self.mask_for_ty();
        let (product, carry) = self.unsigned_value().overflowing_mul(rhs.unsigned_value());
        let overflow = carry || product > mask;
        (Self::from_i256(I256::from(product & mask), ty), overflow)
    }

    pub fn saturating_umul(self, rhs: Self) -> Self {
        debug_assert_eq!(self.ty(), rhs.ty());

        let (product, overflow) = self.overflowing_umul(rhs);
        if overflow {
            Self::all_one(self.ty())
        } else {
            product
        }
    }

    pub fn overflowing_smul(self, rhs: Self) -> (Self, bool) {
        debug_assert_eq!(self.ty(), rhs.ty());

        let ty = self.ty();
        if ty == Type::I256 {
            let lhs = self.as_i256();
            let rhs = rhs.as_i256();
            let result = lhs.overflowing_mul(rhs).0;
            let rhs_nonzero = !rhs.is_zero();
            let neg_one = -I256::one();
            let special =
                (lhs.is_minimum() && rhs == neg_one) || (rhs.is_minimum() && lhs == neg_one);
            let div_check = rhs_nonzero && result.overflowing_div(rhs).0 != lhs;
            let overflow = rhs_nonzero && (special || div_check);
            return (Self::from_i256(result, ty), overflow);
        }

        let raw = self.as_i256().overflowing_mul(rhs.as_i256()).0;
        let result = Self::from_i256(raw, ty);
        (result, result.as_i256() != raw)
    }

    pub fn saturating_smul(self, rhs: Self) -> Self {
        debug_assert_eq!(self.ty(), rhs.ty());

        let ty = self.ty();
        let (product, overflow) = self.overflowing_smul(rhs);
        if !overflow {
            return product;
        }

        if self.is_negative() != rhs.is_negative() {
            Self::signed_min(ty)
        } else {
            Self::signed_max(ty)
        }
    }

    pub fn overflowing_sneg(self) -> (Self, bool) {
        let ty = self.ty();
        let raw = I256::zero().overflowing_sub(self.as_i256()).0;
        let result = Self::from_i256(raw, ty);
        if ty == Type::I256 {
            return (result, self.as_i256().is_minimum());
        }
        (result, result.as_i256() != raw)
    }

    pub fn zero(ty: Type) -> Self {
        match ty {
            Type::F32 => return Self::F32(0),
            Type::F64 => return Self::F64(0),
            _ => {}
        }
        let val = I256::zero();
        Self::from_i256(val, ty)
    }

    pub fn one(ty: Type) -> Self {
        match ty {
            Type::F32 => return Self::F32(1.0f32.to_bits()),
            Type::F64 => return Self::F64(1.0f64.to_bits()),
            _ => {}
        }
        let val = I256::one();
        Self::from_i256(val, ty)
    }

    pub fn all_one(ty: Type) -> Self {
        Self::from_i256(I256::all_one(), ty)
    }

    pub fn signed_min(ty: Type) -> Self {
        match ty {
            Type::I1 => Self::I1(true),
            Type::I8 => Self::I8(i8::MIN),
            Type::I16 => Self::I16(i16::MIN),
            Type::I32 => Self::I32(i32::MIN),
            Type::I64 => Self::I64(i64::MIN),
            Type::I128 => Self::I128(i128::MIN),
            Type::I256 => Self::from_i256(I256::from(U256::one() << 255), Type::I256),
            Type::F32 | Type::F64 | Type::EnumTag(_) | Type::Compound(_) | Type::Unit => {
                unreachable!()
            }
        }
    }

    pub fn signed_max(ty: Type) -> Self {
        match ty {
            Type::I1 => Self::I1(false),
            Type::I8 => Self::I8(i8::MAX),
            Type::I16 => Self::I16(i16::MAX),
            Type::I32 => Self::I32(i32::MAX),
            Type::I64 => Self::I64(i64::MAX),
            Type::I128 => Self::I128(i128::MAX),
            Type::I256 => {
                Self::from_i256(I256::from((U256::one() << 255) - U256::one()), Type::I256)
            }
            Type::F32 | Type::F64 | Type::EnumTag(_) | Type::Compound(_) | Type::Unit => {
                unreachable!()
            }
        }
    }

    pub fn is_zero(self) -> bool {
        self.apply_unop_raw(|val| val.is_zero())
    }

    pub fn is_one(self) -> bool {
        self.apply_unop_raw(|val| val == I256::one())
    }

    pub fn is_positive(self) -> bool {
        self.apply_unop_raw(|val| val.is_positive())
    }

    pub fn is_negative(&self) -> bool {
        self.apply_unop_raw(|val| val.is_negative())
    }

    pub fn is_all_one(self) -> bool {
        self == Self::all_one(self.ty())
    }

    pub fn is_two(self) -> bool {
        self.apply_unop_raw(|val| val == I256::one().overflowing_add(I256::one()).0)
    }

    pub fn is_power_of_two(self) -> bool {
        (self & (self - Immediate::one(self.ty()))).is_zero()
    }

    pub fn as_i256(self) -> I256 {
        match self {
            Self::I1(val) => val.into(),
            Self::I8(val) => val.into(),
            Self::I16(val) => val.into(),
            Self::I32(val) => val.into(),
            Self::I64(val) => val.into(),
            Self::I128(val) => val.into(),
            Self::I256(val) => val,
            Self::F32(_) | Self::F64(_) => panic!("float immediate is not an integer"),
            Self::EnumTag { value, .. } => value,
        }
    }

    pub fn as_usize(self) -> usize {
        let val = if self.is_negative() { -self } else { self };
        val.as_i256().to_u256().as_usize()
    }

    pub fn to_nonnegative_usize(self) -> Option<usize> {
        if self.is_negative() {
            return None;
        }

        let value = self.as_i256().to_u256();
        (value <= U256::from(usize::MAX)).then(|| value.as_usize())
    }

    pub fn from_i256(val: I256, ty: Type) -> Self {
        match ty {
            Type::I1 => Self::I1(val.trunc_to_i1()),
            Type::I8 => Self::I8(val.trunc_to_i8()),
            Type::I16 => Self::I16(val.trunc_to_i16()),
            Type::I32 => Self::I32(val.trunc_to_i32()),
            Type::I64 => Self::I64(val.trunc_to_i64()),
            Type::I128 => Self::I128(val.trunc_to_i128()),
            Type::I256 => Self::I256(val),
            Type::EnumTag(enum_ty) => Self::EnumTag {
                enum_ty,
                value: val,
            },
            _ => unreachable!(),
        }
    }

    pub fn lshr(self, rhs: Self) -> Self {
        debug_assert_eq!(self.ty(), rhs.ty());

        let ty = self.ty();
        let bits = self.bit_width();
        let shift = rhs.unsigned_value();
        if shift >= U256::from(bits as u16) {
            return Self::zero(ty);
        }

        Self::from_i256(I256::from(self.unsigned_value() >> shift.as_usize()), ty)
    }

    pub fn ashr(self, rhs: Self) -> Self {
        debug_assert_eq!(self.ty(), rhs.ty());

        let ty = self.ty();
        let bits = self.bit_width();
        let mask = self.mask_for_ty();
        let shift = rhs.unsigned_value();
        let value = self.unsigned_value();
        let sign_bit = U256::one() << (bits - 1);
        if shift >= U256::from(bits as u16) {
            if value & sign_bit == U256::zero() {
                return Self::zero(ty);
            }
            return Self::all_one(ty);
        }

        let shift = shift.as_usize();
        let shifted = value >> shift;
        if value & sign_bit == U256::zero() || shift == 0 {
            return Self::from_i256(I256::from(shifted), ty);
        }

        let fill_mask = mask ^ ((U256::one() << (bits - shift)) - U256::one());
        Self::from_i256(I256::from(shifted | fill_mask), ty)
    }

    fn bit_width(self) -> usize {
        match self.ty() {
            Type::I1 => 1,
            Type::I8 => 8,
            Type::I16 => 16,
            Type::I32 => 32,
            Type::I64 => 64,
            Type::I128 => 128,
            Type::I256 | Type::EnumTag(_) => 256,
            _ => unreachable!(),
        }
    }

    fn mask_for_ty(self) -> U256 {
        let bits = self.bit_width();
        if bits == 256 {
            !U256::zero()
        } else {
            (U256::one() << bits) - U256::one()
        }
    }

    fn unsigned_value(self) -> U256 {
        self.as_i256().to_u256() & self.mask_for_ty()
    }

    fn apply_unsigned_binop<F>(self, rhs: Self, f: F) -> Self
    where
        F: FnOnce(U256, U256) -> U256,
    {
        debug_assert_eq!(self.ty(), rhs.ty());

        let ty = self.ty();
        let lhs = self.unsigned_value();
        let rhs = rhs.unsigned_value();
        Self::from_i256(I256::from(f(lhs, rhs)), ty)
    }

    fn apply_binop<F>(self, rhs: Self, f: F) -> Self
    where
        F: FnOnce(I256, I256) -> I256,
    {
        debug_assert_eq!(self.ty(), rhs.ty());

        let res = self.apply_binop_raw(rhs, f);
        Self::from_i256(res, self.ty())
    }

    fn apply_binop_raw<F, R>(self, rhs: Self, f: F) -> R
    where
        F: FnOnce(I256, I256) -> R,
    {
        debug_assert_eq!(self.ty(), rhs.ty());

        let lhs = self.as_i256();
        let rhs = rhs.as_i256();
        f(lhs, rhs)
    }

    fn apply_unop<F>(self, f: F) -> Self
    where
        F: FnOnce(I256) -> I256,
    {
        let res = self.apply_unop_raw(f);
        Self::from_i256(res, self.ty())
    }

    fn apply_unop_raw<F, R>(self, f: F) -> R
    where
        F: FnOnce(I256) -> R,
    {
        let lhs = self.as_i256();
        f(lhs)
    }
}

impl ops::Add for Immediate {
    type Output = Self;

    fn add(self, rhs: Self) -> Self {
        self.apply_binop(rhs, |lhs, rhs| lhs.overflowing_add(rhs).0)
    }
}

impl ops::Sub for Immediate {
    type Output = Self;
    fn sub(self, rhs: Self) -> Self {
        self.apply_binop(rhs, |lhs, rhs| lhs.overflowing_sub(rhs).0)
    }
}

impl ops::Mul for Immediate {
    type Output = Self;

    fn mul(self, rhs: Self) -> Self {
        self.apply_binop(rhs, |lhs, rhs| lhs.overflowing_mul(rhs).0)
    }
}

impl ops::BitAnd for Immediate {
    type Output = Self;

    fn bitand(self, rhs: Self) -> Self {
        self.apply_binop(rhs, ops::BitAnd::bitand)
    }
}

impl ops::BitXor for Immediate {
    type Output = Self;

    fn bitxor(self, rhs: Self) -> Self {
        self.apply_binop(rhs, ops::BitXor::bitxor)
    }
}

impl ops::BitOr for Immediate {
    type Output = Self;

    fn bitor(self, rhs: Self) -> Self {
        self.apply_binop(rhs, ops::BitOr::bitor)
    }
}

impl ops::Not for Immediate {
    type Output = Self;

    fn not(self) -> Self {
        self.apply_unop(ops::Not::not)
    }
}

impl ops::Neg for Immediate {
    type Output = Self;

    fn neg(self) -> Self {
        self.apply_unop(ops::Neg::neg)
    }
}

impl ops::Shl for Immediate {
    type Output = Self;

    fn shl(self, rhs: Self) -> Self::Output {
        self.apply_binop(rhs, ops::Shl::shl)
    }
}

impl ops::Shr for Immediate {
    type Output = Self;

    fn shr(self, rhs: Self) -> Self::Output {
        self.lshr(rhs)
    }
}

impl<Ctx> IrWrite<Ctx> for Immediate
where
    Ctx: AsRef<ModuleCtx>,
{
    fn write<W>(&self, w: &mut W, _ctx: &Ctx) -> io::Result<()>
    where
        W: io::Write,
    {
        match self {
            Self::I1(v) => {
                if *v {
                    write!(w, "1")
                } else {
                    write!(w, "0")
                }
            }
            Self::I8(v) => write!(w, "{v}"),
            Self::I16(v) => write!(w, "{v}"),
            Self::I32(v) => write!(w, "{v}"),
            Self::I64(v) => write!(w, "{v}"),
            Self::I128(v) => write!(w, "{v}"),
            Self::I256(v) => write!(w, "{v}"),
            Self::F32(bits) => write!(w, "0x{bits:08x}"),
            Self::F64(bits) => write!(w, "0x{bits:016x}"),
            Self::EnumTag { value, .. } => write!(w, "{value}"),
        }
    }
}

impl fmt::Display for Immediate {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Self::I1(v) => {
                if *v {
                    write!(f, "1")
                } else {
                    write!(f, "0")
                }
            }
            Self::I8(v) => write!(f, "{v}"),
            Self::I16(v) => write!(f, "{v}"),
            Self::I32(v) => write!(f, "{v}"),
            Self::I64(v) => write!(f, "{v}"),
            Self::I128(v) => write!(f, "{v}"),
            Self::I256(v) => write!(f, "{v}"),
            Self::F32(bits) => write!(f, "0x{bits:08x}"),
            Self::F64(bits) => write!(f, "0x{bits:016x}"),
            Self::EnumTag { value, .. } => write!(f, "{value}"),
        }
    }
}

macro_rules! imm_from_primary {
    ($prim_ty:ty, $inner_ty:ty, $immediate_variant:expr) => {
        impl From<$prim_ty> for Immediate {
            fn from(imm: $prim_ty) -> Self {
                $immediate_variant(imm as $inner_ty)
            }
        }
    };
}

imm_from_primary!(bool, bool, Immediate::I1);
imm_from_primary!(i8, i8, Immediate::I8);
imm_from_primary!(u8, i8, Immediate::I8);
imm_from_primary!(i16, i16, Immediate::I16);
imm_from_primary!(u16, i16, Immediate::I16);
imm_from_primary!(i32, i32, Immediate::I32);
imm_from_primary!(u32, i32, Immediate::I32);
imm_from_primary!(i64, i64, Immediate::I64);
imm_from_primary!(u64, i64, Immediate::I64);
imm_from_primary!(i128, i128, Immediate::I128);
imm_from_primary!(u128, i128, Immediate::I128);
imm_from_primary!(I256, I256, Immediate::I256);

#[cfg(test)]
mod tests {
    use super::Immediate;

    #[test]
    fn scalar_storage_bits_are_exact_and_zero_extended() {
        for (imm, bits) in [
            (Immediate::I1(true), 1u64),
            (Immediate::I8(-1), 0xff),
            (Immediate::I32(i32::MIN), 0x8000_0000),
            (Immediate::F32(0x8000_0000), 0x8000_0000),
            (Immediate::F32(0x7fc0_1234), 0x7fc0_1234),
            (Immediate::F64(0x7ff8_0000_0000_1234), 0x7ff8_0000_0000_1234),
        ] {
            assert_eq!(imm.to_bits(), bits.into());
            assert_eq!(Immediate::from_bits(imm.to_bits(), imm.ty()), imm);
        }
    }

    #[test]
    fn lshr_is_width_aware_for_negative_immediates() {
        assert_eq!(Immediate::I8(-8) >> Immediate::I8(1), Immediate::I8(124));
    }

    #[test]
    fn lshr_respects_subword_width_and_overshift() {
        assert_eq!(
            Immediate::I32(-1).lshr(Immediate::I32(8)),
            Immediate::I32(0x00ff_ffff)
        );
        assert_eq!(
            Immediate::I32(-1).lshr(Immediate::I32(32)),
            Immediate::I32(0)
        );
    }

    #[test]
    fn ashr_sign_extends_within_type_width() {
        assert_eq!(Immediate::I8(-8).ashr(Immediate::I8(1)), Immediate::I8(-4));
        assert_eq!(Immediate::I8(-8).ashr(Immediate::I8(8)), Immediate::I8(-1));
    }

    #[test]
    fn ashr_respects_subword_width_and_overshift() {
        assert_eq!(
            Immediate::I32(0x007f_0000).ashr(Immediate::I32(8)),
            Immediate::I32(0x0000_7f00)
        );
        assert_eq!(
            Immediate::I32(-0x0080_0000).ashr(Immediate::I32(8)),
            Immediate::I32(-0x0000_8000)
        );
        assert_eq!(
            Immediate::I32(0x7fff_ffff).ashr(Immediate::I32(32)),
            Immediate::I32(0)
        );
        assert_eq!(
            Immediate::I32(-1).ashr(Immediate::I32(32)),
            Immediate::I32(-1)
        );
    }

    #[test]
    fn unsigned_div_mod_are_width_aware_for_negative_immediates() {
        assert_eq!(Immediate::I8(-8).udiv(Immediate::I8(2)), Immediate::I8(124));
        assert_eq!(Immediate::I8(-7).urem(Immediate::I8(10)), Immediate::I8(9));
    }
}
