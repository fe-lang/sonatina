use rustc_hash::FxHashMap;
use smallvec::{SmallVec, smallvec};
use sonatina_ir::{
    Function, I256, Immediate, InstId, Type, U256, Value, ValueId,
    inst::{
        BinaryInstKind, CastInstKind, InstClassKind, InstKeyExt, OwnedInstKey, UnaryInstKind, cast,
        evm::EvmKeccak256Words, logic::Select,
    },
    interpret::evm_signextend,
};

use crate::{
    analysis::known_bits::{
        KnownBits, has_conflicting_known_bits, low_mask, supports_known_bits, type_mask,
    },
    range_analysis::RangeFact,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum SimplifiedResult {
    NoChange,
    Const(Immediate),
    Copy(ValueId),
}

impl SimplifiedResult {
    pub(crate) fn is_no_change(&self) -> bool {
        matches!(self, Self::NoChange)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct SimplifiedInst {
    pub(crate) results: SmallVec<[SimplifiedResult; 2]>,
}

impl SimplifiedInst {
    pub(crate) fn no_change(len: usize) -> Self {
        Self {
            results: std::iter::repeat_n(SimplifiedResult::NoChange, len).collect(),
        }
    }

    pub(crate) fn one(result: SimplifiedResult) -> Self {
        Self {
            results: smallvec![result],
        }
    }

    pub(crate) fn result(&self, idx: usize) -> SimplifiedResult {
        self.results
            .get(idx)
            .copied()
            .unwrap_or(SimplifiedResult::NoChange)
    }

    pub(crate) fn is_no_change(&self) -> bool {
        self.results.iter().all(SimplifiedResult::is_no_change)
    }
}

pub(crate) trait ExprFactProvider {
    fn known_imm(&self, v: ValueId) -> Option<Immediate>;
    fn known_bits(&self, func: &Function, v: ValueId) -> KnownBits;
    fn known_zero_in(&self, func: &Function, value: ValueId, mask: U256) -> bool {
        self.known_bits(func, value).all_zero_in(mask)
    }
    fn range(&self, _v: ValueId) -> Option<RangeFact> {
        None
    }
}

/// Facts that are only constants: values known to be `known`, and
/// immediates.
pub(crate) struct ConstantFacts<'a> {
    pub(crate) func: &'a Function,
    pub(crate) known: FxHashMap<ValueId, Immediate>,
}

impl ExprFactProvider for ConstantFacts<'_> {
    fn known_imm(&self, value: ValueId) -> Option<Immediate> {
        self.known
            .get(&value)
            .copied()
            .or_else(|| self.func.dfg.value_const_imm(value))
    }

    fn known_bits(&self, func: &Function, value: ValueId) -> KnownBits {
        self.known_imm(value).map_or_else(
            || KnownBits::unknown(func.dfg.value_ty(value)),
            KnownBits::from_imm,
        )
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum EvmModOp {
    Add,
    Mul,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ZextI1CompareRewrite {
    Copy(ValueId),
    IsZero(ValueId),
}

pub(crate) fn integral_bit_width(ty: Type) -> Option<usize> {
    match ty {
        Type::I1 => Some(1),
        Type::I8 => Some(8),
        Type::I16 => Some(16),
        Type::I32 => Some(32),
        Type::I64 => Some(64),
        Type::I128 => Some(128),
        Type::I256 => Some(256),
        Type::F32 | Type::F64 | Type::EnumTag(_) | Type::Compound(_) | Type::Unit => None,
    }
}

fn integral_byte_width(ty: Type) -> Option<usize> {
    match ty {
        Type::I1 | Type::I8 => Some(1),
        Type::I16 => Some(2),
        Type::I32 => Some(4),
        Type::I64 => Some(8),
        Type::I128 => Some(16),
        Type::I256 => Some(32),
        Type::F32 | Type::F64 | Type::EnumTag(_) | Type::Compound(_) | Type::Unit => None,
    }
}

pub(crate) fn imm_to_u256(imm: Immediate) -> U256 {
    imm.as_i256().to_u256() & type_mask(imm.ty())
}

pub(crate) fn nontrivial_pow2_shift(imm: Immediate) -> Option<usize> {
    let bit_width = integral_bit_width(imm.ty())?;
    let mut value = imm_to_u256(imm);
    if value == U256::zero() || value & (value - U256::one()) != U256::zero() {
        return None;
    }

    let mut shift = 0;
    while value > U256::one() {
        value >>= 1;
        shift += 1;
    }

    (shift != 0 && shift < bit_width).then_some(shift)
}

pub(crate) fn simplify_zext_i1_compare(
    func: &Function,
    kind: BinaryInstKind,
    lhs: ValueId,
    rhs: ValueId,
    known_imm: impl Fn(ValueId) -> Option<Immediate>,
) -> Option<ZextI1CompareRewrite> {
    simplify_zext_i1_compare_one_side(func, kind, lhs, rhs, &known_imm)
        .or_else(|| simplify_zext_i1_compare_one_side(func, kind, rhs, lhs, &known_imm))
}

fn simplify_zext_i1_compare_one_side(
    func: &Function,
    kind: BinaryInstKind,
    widened: ValueId,
    other: ValueId,
    known_imm: &impl Fn(ValueId) -> Option<Immediate>,
) -> Option<ZextI1CompareRewrite> {
    let from = zext_i1_source(func, widened)?;
    let ty = func.dfg.value_ty(widened);
    let imm = known_imm(other)?;

    match kind {
        BinaryInstKind::Eq if imm == Immediate::one(ty) => Some(ZextI1CompareRewrite::Copy(from)),
        BinaryInstKind::Ne if imm == Immediate::zero(ty) => Some(ZextI1CompareRewrite::Copy(from)),
        BinaryInstKind::Eq if imm == Immediate::zero(ty) => {
            Some(ZextI1CompareRewrite::IsZero(from))
        }
        BinaryInstKind::Ne if imm == Immediate::one(ty) => Some(ZextI1CompareRewrite::IsZero(from)),
        _ => None,
    }
}

fn zext_i1_source(func: &Function, value: ValueId) -> Option<ValueId> {
    let Value::Inst { inst, .. } = func.dfg.value(value) else {
        return None;
    };
    if func.dfg.inst(*inst).kind() != InstClassKind::Cast(CastInstKind::Zext) {
        return None;
    }

    let values = func.dfg.inst(*inst).collect_values();
    let [from] = values.as_slice() else {
        return None;
    };
    (func.dfg.value_ty(*from) == Type::I1).then_some(*from)
}

fn fold_evm_addmod_raw(lhs: U256, rhs: U256, modulus: U256) -> U256 {
    if modulus.is_zero() {
        return U256::zero();
    }

    let lhs = lhs % modulus;
    let rhs = rhs % modulus;
    let modulus_minus_rhs = modulus - rhs;

    if lhs >= modulus_minus_rhs {
        lhs - modulus_minus_rhs
    } else {
        lhs + rhs
    }
}

fn fold_evm_mulmod_raw(lhs: U256, rhs: U256, modulus: U256) -> U256 {
    if modulus.is_zero() {
        return U256::zero();
    }

    let mut result = U256::zero();
    let mut addend = lhs % modulus;
    let mut multiplier = rhs % modulus;

    while multiplier > U256::zero() {
        if multiplier & U256::one() == U256::one() {
            result = fold_evm_addmod_raw(result, addend, modulus);
        }
        addend = fold_evm_addmod_raw(addend, addend, modulus);
        multiplier >>= 1;
    }

    result
}

pub(crate) fn fold_evm_modop(
    lhs: Immediate,
    rhs: Immediate,
    modulus: Immediate,
    op: EvmModOp,
) -> Option<Immediate> {
    let ty = lhs.ty();
    if ty != rhs.ty() || ty != modulus.ty() || !ty.is_integral() {
        return None;
    }

    let result = match op {
        EvmModOp::Add => {
            fold_evm_addmod_raw(imm_to_u256(lhs), imm_to_u256(rhs), imm_to_u256(modulus))
        }
        EvmModOp::Mul => {
            fold_evm_mulmod_raw(imm_to_u256(lhs), imm_to_u256(rhs), imm_to_u256(modulus))
        }
    };
    Some(Immediate::from_i256(I256::from(result), ty))
}

pub(crate) fn simplify_evm_modop_known(
    lhs: Option<Immediate>,
    rhs: Option<Immediate>,
    modulus: Option<Immediate>,
    ty: Type,
    op: EvmModOp,
) -> Option<Immediate> {
    if !ty.is_integral() {
        return None;
    }

    if modulus.is_some_and(|m| m.is_zero() || m.is_one())
        || (matches!(op, EvmModOp::Mul)
            && (lhs.is_some_and(Immediate::is_zero) || rhs.is_some_and(Immediate::is_zero)))
    {
        return Some(Immediate::zero(ty));
    }

    fold_evm_modop(lhs?, rhs?, modulus?, op)
}

pub(crate) fn fold_evm_exp(base: Immediate, exponent: Immediate) -> Option<Immediate> {
    let ty = base.ty();
    if ty != exponent.ty() || !ty.is_integral() {
        return None;
    }

    let mask = type_mask(ty);
    let mut result = U256::one() & mask;
    let mut base = imm_to_u256(base) & mask;
    let mut exponent = imm_to_u256(exponent);

    while exponent > U256::zero() {
        if exponent & U256::one() == U256::one() {
            result = result.overflowing_mul(base).0 & mask;
        }

        exponent >>= 1;
        base = base.overflowing_mul(base).0 & mask;
    }

    Some(Immediate::from_i256(I256::from(result), ty))
}

pub(crate) fn simplify_evm_exp_known(
    base: Option<Immediate>,
    exponent: Option<Immediate>,
    ty: Type,
) -> Option<Immediate> {
    if !ty.is_integral() {
        return None;
    }

    if exponent.is_some_and(Immediate::is_zero) || base.is_some_and(Immediate::is_one) {
        return Some(Immediate::one(ty));
    }

    if base.is_some_and(Immediate::is_zero) && exponent.is_some_and(|imm| !imm.is_zero()) {
        return Some(Immediate::zero(ty));
    }

    fold_evm_exp(base?, exponent?)
}

pub(crate) fn fold_evm_byte(pos: Immediate, value: Immediate) -> Option<Immediate> {
    let ty = value.ty();
    if ty != pos.ty() || !ty.is_integral() {
        return None;
    }

    let pos = imm_to_u256(pos);
    if pos >= U256::from(32u8) {
        return Some(Immediate::zero(ty));
    }

    let value_bytes = integral_byte_width(ty)?;
    let pos = pos.as_usize();
    if pos < 32 - value_bytes {
        return Some(Immediate::zero(ty));
    }

    let idx = pos - (32 - value_bytes);
    let shift_bytes = value_bytes - 1 - idx;
    let result = (imm_to_u256(value) >> (shift_bytes * 8)) & U256::from(0xffu16);
    Some(Immediate::from_i256(I256::from(result), ty))
}

pub(crate) fn simplify_evm_byte_known(
    pos: Option<Immediate>,
    value: Option<Immediate>,
    ty: Type,
) -> Option<Immediate> {
    if !ty.is_integral() {
        return None;
    }

    if value.is_some_and(Immediate::is_zero) {
        return Some(Immediate::zero(ty));
    }

    fold_evm_byte(pos?, value?)
}

pub(crate) fn fold_evm_signextend(byte: Immediate, value: Immediate) -> Option<Immediate> {
    let ty = value.ty();
    if ty != byte.ty() || !ty.is_integral() {
        return None;
    }

    let result = evm_signextend(imm_to_u256(byte), imm_to_u256(value)) & type_mask(ty);
    Some(Immediate::from_i256(I256::from(result), ty))
}

pub(crate) fn simplify_evm_signextend_known(
    byte: Option<Immediate>,
    value: Option<Immediate>,
    ty: Type,
) -> Option<Immediate> {
    if !ty.is_integral() {
        return None;
    }

    if value.is_some_and(Immediate::is_zero) {
        return Some(Immediate::zero(ty));
    }

    fold_evm_signextend(byte?, value?)
}

pub(crate) fn simplify_inst_with_facts(
    func: &Function,
    inst_id: InstId,
    facts: &impl ExprFactProvider,
) -> SimplifiedInst {
    let inst = func.dfg.inst(inst_id);
    let result_tys: SmallVec<[_; 2]> = func
        .dfg
        .inst_results(inst_id)
        .iter()
        .map(|result| func.dfg.value_ty(*result))
        .collect();
    simplify_key_with_facts(func, &inst.owned_key(&result_tys), facts)
}

pub(crate) fn simplify_key_with_facts(
    func: &Function,
    key: &OwnedInstKey,
    facts: &impl ExprFactProvider,
) -> SimplifiedInst {
    fold_key_with_facts(func, key, facts)
        .or_else(|| simplify_key_identities(func, key, facts))
        .map(|simplified| normalize_inst_results(key.result_tys(), simplified))
        .unwrap_or_else(|| SimplifiedInst::no_change(key.result_tys().len()))
}

fn simplify_key_identities(
    func: &Function,
    key: &OwnedInstKey,
    facts: &impl ExprFactProvider,
) -> Option<SimplifiedInst> {
    match key.kind() {
        InstClassKind::Unary(kind) => {
            let arg = key.unary_arg()?;
            if matches!(kind, UnaryInstKind::Snego) {
                return simplify_snego_zero(func, arg, facts);
            }

            let simplified = simplify_unary_with_same_inner(kind, arg, |arg, expected| {
                let Value::Inst { inst, .. } = func.dfg.value(arg) else {
                    return None;
                };
                let inner = func.dfg.inst(*inst);
                if inner.kind() != InstClassKind::Unary(expected) {
                    return None;
                }
                let values = inner.collect_values();
                let [arg] = values.as_slice() else {
                    return None;
                };
                Some(*arg)
            });
            (!simplified.is_no_change()).then(|| SimplifiedInst::one(simplified))
        }
        InstClassKind::Binary(kind) => {
            let (lhs, rhs) = key.binary_args()?;
            if let Some(simplified) =
                simplify_checked_binary_with_facts(func, kind, lhs, rhs, facts)
            {
                return Some(simplified);
            }

            let simplified = simplify_binary_with_facts(func, kind, lhs, rhs, facts);
            (!simplified.is_no_change()).then(|| SimplifiedInst::one(simplified))
        }
        InstClassKind::Cast(kind) => {
            let (arg, ty) = key.cast_arg_ty()?;
            let simplified = simplify_cast(func, kind, arg, ty);
            (!simplified.is_no_change()).then(|| SimplifiedInst::one(simplified))
        }
        InstClassKind::Opaque if key.opcode_text() == Select::inst_name() => {
            let &[cond, then, otherwise] = key.values() else {
                return None;
            };
            let chosen = match facts.known_imm(cond) {
                Some(cond) if cond.is_zero() => otherwise,
                Some(_) => then,
                None if then == otherwise => then,
                None => return None,
            };
            Some(SimplifiedInst::one(SimplifiedResult::Copy(chosen)))
        }
        InstClassKind::Phi | InstClassKind::Opaque => None,
    }
}

fn fold_key_with_facts(
    func: &Function,
    key: &OwnedInstKey,
    facts: &impl ExprFactProvider,
) -> Option<SimplifiedInst> {
    match key.kind() {
        InstClassKind::Unary(kind) => fold_unary_with_facts(key, kind, facts),
        InstClassKind::Binary(kind) => fold_binary_with_facts(func, key, kind, facts),
        InstClassKind::Cast(kind) => fold_cast_with_facts(key, kind, facts),
        InstClassKind::Opaque => fold_opaque_with_facts(key, facts),
        InstClassKind::Phi => None,
    }
}

fn fold_unary_with_facts(
    key: &OwnedInstKey,
    kind: UnaryInstKind,
    facts: &impl ExprFactProvider,
) -> Option<SimplifiedInst> {
    let arg = facts.known_imm(key.unary_arg()?)?;
    let result_ty = *key.result_tys().first()?;
    let result = match kind {
        UnaryInstKind::Fneg | UnaryInstKind::Fsqrt => return None,
        UnaryInstKind::Neg => SimplifiedInst::one(SimplifiedResult::Const(-arg)),
        UnaryInstKind::Snego => {
            let (value, overflow) = arg.overflowing_sneg();
            SimplifiedInst {
                results: smallvec![
                    SimplifiedResult::Const(value),
                    SimplifiedResult::Const(Immediate::from(overflow)),
                ],
            }
        }
        UnaryInstKind::Not => SimplifiedInst::one(SimplifiedResult::Const(!arg)),
        UnaryInstKind::Bswap => SimplifiedInst::one(SimplifiedResult::Const(arg.bswap())),
        UnaryInstKind::Clz => SimplifiedInst::one(SimplifiedResult::Const(arg.clz())),
        UnaryInstKind::Ctz => SimplifiedInst::one(SimplifiedResult::Const(arg.ctz())),
        UnaryInstKind::IsZero => SimplifiedInst::one(SimplifiedResult::Const(fold_result_imm(
            arg.is_zero().into(),
            result_ty,
        )?)),
    };
    Some(result)
}

fn fold_binary_with_facts(
    func: &Function,
    key: &OwnedInstKey,
    kind: BinaryInstKind,
    facts: &impl ExprFactProvider,
) -> Option<SimplifiedInst> {
    let (lhs, rhs) = key.binary_args()?;
    let result_ty = *key.result_tys().first()?;
    let result = match kind {
        BinaryInstKind::Fadd
        | BinaryInstKind::Fsub
        | BinaryInstKind::Fmul
        | BinaryInstKind::Fdiv
        | BinaryInstKind::Feq
        | BinaryInstKind::Flt
        | BinaryInstKind::Fle => return None,
        BinaryInstKind::Add => {
            let (lhs, rhs) = word_binary_imms(func, facts, lhs, rhs, result_ty)?;
            fold_result_imm(lhs + rhs, result_ty)?
        }
        BinaryInstKind::Uaddo => {
            return fold_checked_binary(facts, lhs, rhs, Immediate::overflowing_uadd);
        }
        BinaryInstKind::Uaddsat => facts.known_imm(lhs)?.saturating_uadd(facts.known_imm(rhs)?),
        BinaryInstKind::Saddo => {
            return fold_checked_binary(facts, lhs, rhs, Immediate::overflowing_sadd);
        }
        BinaryInstKind::Saddsat => facts.known_imm(lhs)?.saturating_sadd(facts.known_imm(rhs)?),
        BinaryInstKind::Mul => {
            let (lhs, rhs) = word_binary_imms(func, facts, lhs, rhs, result_ty)?;
            fold_result_imm(lhs * rhs, result_ty)?
        }
        BinaryInstKind::Umulo => {
            return fold_checked_binary(facts, lhs, rhs, Immediate::overflowing_umul);
        }
        BinaryInstKind::Umulsat => facts.known_imm(lhs)?.saturating_umul(facts.known_imm(rhs)?),
        BinaryInstKind::Smulo => {
            return fold_checked_binary(facts, lhs, rhs, Immediate::overflowing_smul);
        }
        BinaryInstKind::Smulsat => facts.known_imm(lhs)?.saturating_smul(facts.known_imm(rhs)?),
        BinaryInstKind::Sub => {
            let (lhs, rhs) = word_binary_imms(func, facts, lhs, rhs, result_ty)?;
            fold_result_imm(lhs - rhs, result_ty)?
        }
        BinaryInstKind::Usubo => {
            return fold_checked_binary(facts, lhs, rhs, Immediate::overflowing_usub);
        }
        BinaryInstKind::Usubsat => facts.known_imm(lhs)?.saturating_usub(facts.known_imm(rhs)?),
        BinaryInstKind::Ssubo => {
            return fold_checked_binary(facts, lhs, rhs, Immediate::overflowing_ssub);
        }
        BinaryInstKind::Ssubsat => facts.known_imm(lhs)?.saturating_ssub(facts.known_imm(rhs)?),
        BinaryInstKind::Sdiv => {
            fold_nonzero_word_binary(func, facts, lhs, rhs, result_ty, Immediate::sdiv)?
        }
        BinaryInstKind::Udiv => {
            fold_nonzero_word_binary(func, facts, lhs, rhs, result_ty, Immediate::udiv)?
        }
        BinaryInstKind::Umod => {
            fold_nonzero_word_binary(func, facts, lhs, rhs, result_ty, Immediate::urem)?
        }
        BinaryInstKind::Smod => {
            fold_nonzero_word_binary(func, facts, lhs, rhs, result_ty, Immediate::srem)?
        }
        BinaryInstKind::Lt => fold_word_binary(func, facts, lhs, rhs, result_ty, Immediate::lt)?,
        BinaryInstKind::Gt => fold_word_binary(func, facts, lhs, rhs, result_ty, Immediate::gt)?,
        BinaryInstKind::Slt => fold_word_binary(func, facts, lhs, rhs, result_ty, Immediate::slt)?,
        BinaryInstKind::Sgt => fold_word_binary(func, facts, lhs, rhs, result_ty, Immediate::sgt)?,
        BinaryInstKind::Le => fold_word_binary(func, facts, lhs, rhs, result_ty, Immediate::le)?,
        BinaryInstKind::Ge => fold_word_binary(func, facts, lhs, rhs, result_ty, Immediate::ge)?,
        BinaryInstKind::Sle => fold_word_binary(func, facts, lhs, rhs, result_ty, Immediate::sle)?,
        BinaryInstKind::Sge => fold_word_binary(func, facts, lhs, rhs, result_ty, Immediate::sge)?,
        BinaryInstKind::Eq => {
            fold_word_binary(func, facts, lhs, rhs, result_ty, Immediate::imm_eq)?
        }
        BinaryInstKind::Ne => {
            fold_word_binary(func, facts, lhs, rhs, result_ty, Immediate::imm_ne)?
        }
        BinaryInstKind::And => {
            let (lhs, rhs) = word_binary_imms(func, facts, lhs, rhs, result_ty)?;
            fold_result_imm(lhs & rhs, result_ty)?
        }
        BinaryInstKind::Or => {
            let (lhs, rhs) = word_binary_imms(func, facts, lhs, rhs, result_ty)?;
            fold_result_imm(lhs | rhs, result_ty)?
        }
        BinaryInstKind::Xor => {
            let (lhs, rhs) = word_binary_imms(func, facts, lhs, rhs, result_ty)?;
            fold_result_imm(lhs ^ rhs, result_ty)?
        }
        BinaryInstKind::Shl => {
            fold_word_binary(func, facts, lhs, rhs, result_ty, |bits, value| {
                value << bits
            })?
        }
        BinaryInstKind::Shr => {
            fold_word_binary(func, facts, lhs, rhs, result_ty, |bits, value| {
                value >> bits
            })?
        }
        BinaryInstKind::Sar => {
            fold_word_binary(func, facts, lhs, rhs, result_ty, |bits, value| {
                value.ashr(bits)
            })?
        }
        BinaryInstKind::EvmUdiv => {
            fold_evm_div_rem(func, facts, lhs, rhs, result_ty, Immediate::udiv)?
        }
        BinaryInstKind::EvmSdiv => {
            fold_evm_div_rem(func, facts, lhs, rhs, result_ty, Immediate::sdiv)?
        }
        BinaryInstKind::EvmUdivo => {
            return fold_evm_overflow_div_rem(
                func,
                facts,
                lhs,
                rhs,
                result_ty,
                Immediate::udiv,
                |_| false,
            );
        }
        BinaryInstKind::EvmSdivo => {
            return fold_evm_overflow_div_rem(
                func,
                facts,
                lhs,
                rhs,
                result_ty,
                Immediate::sdiv,
                |lhs| lhs.overflowing_sneg().1,
            );
        }
        BinaryInstKind::EvmUmod => {
            fold_evm_div_rem(func, facts, lhs, rhs, result_ty, Immediate::urem)?
        }
        BinaryInstKind::EvmSmod => {
            fold_evm_div_rem(func, facts, lhs, rhs, result_ty, Immediate::srem)?
        }
        BinaryInstKind::EvmUmodo => {
            return fold_evm_overflow_div_rem(
                func,
                facts,
                lhs,
                rhs,
                result_ty,
                Immediate::urem,
                |_| false,
            );
        }
        BinaryInstKind::EvmSmodo => {
            return fold_evm_overflow_div_rem(
                func,
                facts,
                lhs,
                rhs,
                result_ty,
                Immediate::srem,
                |_| false,
            );
        }
        BinaryInstKind::EvmUaddsat
        | BinaryInstKind::EvmSaddsat
        | BinaryInstKind::EvmUsubsat
        | BinaryInstKind::EvmSsubsat
        | BinaryInstKind::EvmUmulsat
        | BinaryInstKind::EvmSmulsat => fold_evm_saturating(
            kind,
            facts.known_imm(lhs)?,
            facts.known_imm(rhs)?,
            key.extra_ty()?,
            result_ty,
        )?,
        BinaryInstKind::EvmExp => {
            simplify_evm_exp_known(facts.known_imm(lhs), facts.known_imm(rhs), result_ty)?
        }
        BinaryInstKind::EvmSignExtend => {
            simplify_evm_signextend_known(facts.known_imm(lhs), facts.known_imm(rhs), result_ty)?
        }
        BinaryInstKind::EvmByte => {
            simplify_evm_byte_known(facts.known_imm(lhs), facts.known_imm(rhs), result_ty)?
        }
    };
    Some(SimplifiedInst::one(SimplifiedResult::Const(result)))
}

fn fold_cast_with_facts(
    key: &OwnedInstKey,
    kind: CastInstKind,
    facts: &impl ExprFactProvider,
) -> Option<SimplifiedInst> {
    let (arg, ty) = key.cast_arg_ty()?;
    if !ty.is_integral() {
        return None;
    }

    let value = facts.known_imm(arg)?;
    let result = match kind {
        CastInstKind::Sext => value.sext(ty),
        CastInstKind::Zext => value.zext(ty),
        CastInstKind::Trunc | CastInstKind::TruncNuw => value.trunc(ty),
        CastInstKind::Bitcast => value.bitcast(ty),
        CastInstKind::IntToPtr | CastInstKind::PtrToInt => {
            Immediate::from_i256(value.as_i256(), ty)
        }
    };
    Some(SimplifiedInst::one(SimplifiedResult::Const(result)))
}

fn fold_opaque_with_facts(
    key: &OwnedInstKey,
    facts: &impl ExprFactProvider,
) -> Option<SimplifiedInst> {
    if key.opcode_text() == EvmKeccak256Words::inst_name() {
        let words = key
            .values()
            .iter()
            .map(|&word| facts.known_imm(word).map(imm_to_u256))
            .collect::<Option<SmallVec<[_; 2]>>>()?;
        let digest = EvmKeccak256Words::digest(words);
        return Some(SimplifiedInst::one(SimplifiedResult::Const(
            Immediate::from_i256(I256::from(digest), Type::I256),
        )));
    }
    let [lhs, rhs, modulus] = key.values() else {
        return None;
    };
    let op = match key.opcode_text() {
        "evm_add_mod" => EvmModOp::Add,
        "evm_mul_mod" => EvmModOp::Mul,
        _ => return None,
    };
    let result = simplify_evm_modop_known(
        facts.known_imm(*lhs),
        facts.known_imm(*rhs),
        facts.known_imm(*modulus),
        *key.result_tys().first()?,
        op,
    )?;
    Some(SimplifiedInst::one(SimplifiedResult::Const(result)))
}

fn fold_checked_binary(
    facts: &impl ExprFactProvider,
    lhs: ValueId,
    rhs: ValueId,
    fold: fn(Immediate, Immediate) -> (Immediate, bool),
) -> Option<SimplifiedInst> {
    let (value, overflow) = fold(facts.known_imm(lhs)?, facts.known_imm(rhs)?);
    Some(SimplifiedInst {
        results: smallvec![
            SimplifiedResult::Const(value),
            SimplifiedResult::Const(Immediate::from(overflow)),
        ],
    })
}

fn fold_word_binary(
    func: &Function,
    facts: &impl ExprFactProvider,
    lhs: ValueId,
    rhs: ValueId,
    result_ty: Type,
    fold: impl FnOnce(Immediate, Immediate) -> Immediate,
) -> Option<Immediate> {
    let (lhs, rhs) = word_binary_imms(func, facts, lhs, rhs, result_ty)?;
    fold_result_imm(fold(lhs, rhs), result_ty)
}

fn fold_nonzero_word_binary(
    func: &Function,
    facts: &impl ExprFactProvider,
    lhs: ValueId,
    rhs: ValueId,
    result_ty: Type,
    fold: impl FnOnce(Immediate, Immediate) -> Immediate,
) -> Option<Immediate> {
    let (lhs, rhs) = word_binary_imms(func, facts, lhs, rhs, result_ty)?;
    (!rhs.is_zero()).then(|| fold_result_imm(fold(lhs, rhs), result_ty))?
}

fn fold_evm_div_rem(
    func: &Function,
    facts: &impl ExprFactProvider,
    lhs: ValueId,
    rhs: ValueId,
    result_ty: Type,
    fold: impl FnOnce(Immediate, Immediate) -> Immediate,
) -> Option<Immediate> {
    let (lhs, rhs) = word_binary_imms(func, facts, lhs, rhs, result_ty)?;
    fold_result_imm(if rhs.is_zero() { rhs } else { fold(lhs, rhs) }, result_ty)
}

fn fold_evm_overflow_div_rem(
    func: &Function,
    facts: &impl ExprFactProvider,
    lhs: ValueId,
    rhs: ValueId,
    result_ty: Type,
    fold: impl FnOnce(Immediate, Immediate) -> Immediate,
    signed_overflow: impl FnOnce(Immediate) -> bool,
) -> Option<SimplifiedInst> {
    let (lhs, rhs) = word_binary_imms(func, facts, lhs, rhs, result_ty)?;
    let value = if rhs.is_zero() { rhs } else { fold(lhs, rhs) };
    let overflow = rhs.is_zero() || (rhs.is_all_one() && signed_overflow(lhs));
    Some(SimplifiedInst {
        results: smallvec![
            SimplifiedResult::Const(value),
            SimplifiedResult::Const(Immediate::from(overflow)),
        ],
    })
}

fn word_binary_imms(
    func: &Function,
    facts: &impl ExprFactProvider,
    lhs: ValueId,
    rhs: ValueId,
    result_ty: Type,
) -> Option<(Immediate, Immediate)> {
    let lhs = facts.known_imm(lhs)?;
    let rhs = facts.known_imm(rhs)?;
    if lhs.ty() == rhs.ty() {
        if lhs.ty() == Type::I1 && result_ty == Type::I256 {
            return Some((lhs.zext(Type::I256), rhs.zext(Type::I256)));
        }
        return Some((lhs, rhs));
    }
    if matches!(
        (lhs.ty(), rhs.ty()),
        (Type::I1, Type::I256) | (Type::I256, Type::I1)
    ) && func.dfg.ctx.size_of(result_ty).is_ok()
    {
        return Some((lhs.zext(Type::I256), rhs.zext(Type::I256)));
    }
    None
}

fn fold_result_imm(imm: Immediate, result_ty: Type) -> Option<Immediate> {
    if imm.ty() == result_ty {
        Some(imm)
    } else if imm.ty() == Type::I1 && result_ty == Type::I256 {
        Some(imm.zext(result_ty))
    } else {
        None
    }
}

fn fold_evm_saturating(
    kind: BinaryInstKind,
    lhs: Immediate,
    rhs: Immediate,
    sat_ty: Type,
    result_ty: Type,
) -> Option<Immediate> {
    let lhs = lhs.trunc(sat_ty);
    let rhs = rhs.trunc(sat_ty);

    match kind {
        BinaryInstKind::EvmUaddsat => Some(lhs.saturating_uadd(rhs).zext(result_ty)),
        BinaryInstKind::EvmSaddsat => Some(lhs.saturating_sadd(rhs).sext(result_ty)),
        BinaryInstKind::EvmUsubsat => Some(lhs.saturating_usub(rhs).zext(result_ty)),
        BinaryInstKind::EvmSsubsat => Some(lhs.saturating_ssub(rhs).sext(result_ty)),
        BinaryInstKind::EvmUmulsat => Some(lhs.saturating_umul(rhs).zext(result_ty)),
        BinaryInstKind::EvmSmulsat => Some(lhs.saturating_smul(rhs).sext(result_ty)),
        _ => None,
    }
}

fn simplify_snego_zero(
    func: &Function,
    arg: ValueId,
    facts: &impl ExprFactProvider,
) -> Option<SimplifiedInst> {
    let arg_ty = func.dfg.value_ty(arg);
    if !arg_ty.is_integral() {
        // `Immediate::zero` is only defined for integral types, and snego
        // itself is verified to take an integral operand.
        return None;
    }
    (facts.known_imm(arg) == Some(Immediate::zero(arg_ty)))
        .then(|| checked_value_no_overflow(SimplifiedResult::Const(Immediate::zero(arg_ty))))
}

fn simplify_checked_binary_with_facts(
    func: &Function,
    kind: BinaryInstKind,
    lhs: ValueId,
    rhs: ValueId,
    facts: &impl ExprFactProvider,
) -> Option<SimplifiedInst> {
    let ty = func.dfg.value_ty(lhs);
    if !ty.is_integral() {
        return None;
    }
    let zero = Immediate::zero(ty);
    let one = Immediate::one(ty);
    let lhs_imm = facts.known_imm(lhs);
    let rhs_imm = facts.known_imm(rhs);
    // Read as signed, `1.i1` is -1, which is no identity for signed
    // multiplication or division.
    let no_one = ty == Type::I1 && matches!(kind, BinaryInstKind::Smulo | BinaryInstKind::EvmSdivo);
    let lhs_one = !no_one && lhs_imm == Some(one);
    let rhs_one = !no_one && rhs_imm == Some(one);

    match kind {
        BinaryInstKind::Uaddo | BinaryInstKind::Saddo => {
            if rhs_imm == Some(zero) {
                Some(checked_value_no_overflow(SimplifiedResult::Copy(lhs)))
            } else if lhs_imm == Some(zero) {
                Some(checked_value_no_overflow(SimplifiedResult::Copy(rhs)))
            } else {
                None
            }
        }
        BinaryInstKind::Usubo | BinaryInstKind::Ssubo if rhs_imm == Some(zero) => {
            Some(checked_value_no_overflow(SimplifiedResult::Copy(lhs)))
        }
        BinaryInstKind::Umulo | BinaryInstKind::Smulo => {
            if lhs_imm == Some(zero) || rhs_imm == Some(zero) {
                Some(checked_value_no_overflow(SimplifiedResult::Const(zero)))
            } else if lhs_one {
                Some(checked_value_no_overflow(SimplifiedResult::Copy(rhs)))
            } else if rhs_one {
                Some(checked_value_no_overflow(SimplifiedResult::Copy(lhs)))
            } else {
                None
            }
        }
        BinaryInstKind::EvmUdivo | BinaryInstKind::EvmSdivo if rhs_one => {
            Some(checked_value_no_overflow(SimplifiedResult::Copy(lhs)))
        }
        BinaryInstKind::EvmUmodo | BinaryInstKind::EvmSmodo if rhs_one => {
            Some(checked_value_no_overflow(SimplifiedResult::Const(zero)))
        }
        BinaryInstKind::Uaddsat | BinaryInstKind::Saddsat => {
            simplify_saturating_add(lhs, rhs, lhs_imm, rhs_imm, zero)
        }
        BinaryInstKind::Usubsat | BinaryInstKind::Ssubsat => {
            simplify_saturating_sub(kind, lhs, lhs_imm, rhs_imm, zero)
        }
        BinaryInstKind::Umulsat | BinaryInstKind::Smulsat => {
            simplify_saturating_mul(lhs, rhs, lhs_imm, rhs_imm, zero, one)
        }
        _ => None,
    }
}

fn simplify_saturating_add(
    lhs: ValueId,
    rhs: ValueId,
    lhs_imm: Option<Immediate>,
    rhs_imm: Option<Immediate>,
    zero: Immediate,
) -> Option<SimplifiedInst> {
    if rhs_imm == Some(zero) {
        Some(SimplifiedInst::one(SimplifiedResult::Copy(lhs)))
    } else if lhs_imm == Some(zero) {
        Some(SimplifiedInst::one(SimplifiedResult::Copy(rhs)))
    } else {
        None
    }
}

fn simplify_saturating_sub(
    kind: BinaryInstKind,
    lhs: ValueId,
    lhs_imm: Option<Immediate>,
    rhs_imm: Option<Immediate>,
    zero: Immediate,
) -> Option<SimplifiedInst> {
    if rhs_imm == Some(zero) {
        Some(SimplifiedInst::one(SimplifiedResult::Copy(lhs)))
    } else if kind == BinaryInstKind::Usubsat && lhs_imm == Some(zero) {
        Some(SimplifiedInst::one(SimplifiedResult::Const(zero)))
    } else {
        None
    }
}

fn simplify_saturating_mul(
    lhs: ValueId,
    rhs: ValueId,
    lhs_imm: Option<Immediate>,
    rhs_imm: Option<Immediate>,
    zero: Immediate,
    one: Immediate,
) -> Option<SimplifiedInst> {
    if lhs_imm == Some(zero) || rhs_imm == Some(zero) {
        Some(SimplifiedInst::one(SimplifiedResult::Const(zero)))
    } else if lhs_imm == Some(one) {
        Some(SimplifiedInst::one(SimplifiedResult::Copy(rhs)))
    } else if rhs_imm == Some(one) {
        Some(SimplifiedInst::one(SimplifiedResult::Copy(lhs)))
    } else {
        None
    }
}

fn checked_value_no_overflow(value: SimplifiedResult) -> SimplifiedInst {
    SimplifiedInst {
        results: smallvec![value, SimplifiedResult::Const(Immediate::I1(false)),],
    }
}

fn normalize_inst_results(result_tys: &[Type], simplified: SimplifiedInst) -> SimplifiedInst {
    SimplifiedInst {
        results: result_tys
            .iter()
            .enumerate()
            .map(|(idx, &ty)| normalize_result(simplified.result(idx), ty))
            .collect(),
    }
}

fn normalize_result(result: SimplifiedResult, ty: Type) -> SimplifiedResult {
    match result {
        SimplifiedResult::Const(imm) => normalize_imm_for_type(imm, ty)
            .map(SimplifiedResult::Const)
            .unwrap_or(SimplifiedResult::NoChange),
        SimplifiedResult::Copy(value) => SimplifiedResult::Copy(value),
        SimplifiedResult::NoChange => SimplifiedResult::NoChange,
    }
}

fn normalize_imm_for_type(imm: Immediate, ty: Type) -> Option<Immediate> {
    if !ty.is_integral() {
        None
    } else if imm.ty() == ty {
        Some(imm)
    } else if imm.ty() == Type::I1 {
        Some(imm.zext(ty))
    } else {
        Some(Immediate::from_i256(imm.as_i256(), ty))
    }
}

pub(crate) fn simplify_unary_with_same_inner(
    kind: UnaryInstKind,
    arg: ValueId,
    same_inner_arg: impl Fn(ValueId, UnaryInstKind) -> Option<ValueId>,
) -> SimplifiedResult {
    match kind {
        UnaryInstKind::Fneg | UnaryInstKind::Fsqrt => SimplifiedResult::NoChange,
        UnaryInstKind::Not | UnaryInstKind::Neg | UnaryInstKind::Bswap => same_inner_arg(arg, kind)
            .map(SimplifiedResult::Copy)
            .unwrap_or(SimplifiedResult::NoChange),
        UnaryInstKind::Snego | UnaryInstKind::IsZero | UnaryInstKind::Clz | UnaryInstKind::Ctz => {
            SimplifiedResult::NoChange
        }
    }
}

pub(crate) fn simplify_binary_with_facts(
    func: &Function,
    kind: BinaryInstKind,
    lhs: ValueId,
    rhs: ValueId,
    facts: &impl ExprFactProvider,
) -> SimplifiedResult {
    let ty = func.dfg.value_ty(lhs);
    let lhs_imm = facts.known_imm(lhs);
    let rhs_imm = facts.known_imm(rhs);

    match kind {
        BinaryInstKind::Fadd
        | BinaryInstKind::Fsub
        | BinaryInstKind::Fmul
        | BinaryInstKind::Fdiv
        | BinaryInstKind::Feq
        | BinaryInstKind::Flt
        | BinaryInstKind::Fle => {}
        BinaryInstKind::Add => {
            if lhs_imm.is_some_and(Immediate::is_zero) {
                return SimplifiedResult::Copy(rhs);
            }
            if rhs_imm.is_some_and(Immediate::is_zero) {
                return SimplifiedResult::Copy(lhs);
            }
        }
        BinaryInstKind::Sub => {
            if ty.is_integral() && lhs == rhs {
                return SimplifiedResult::Const(Immediate::zero(ty));
            }
            if rhs_imm == Some(Immediate::zero(ty)) {
                return SimplifiedResult::Copy(lhs);
            }
        }
        BinaryInstKind::Mul => {
            if ty.is_integral() {
                let zero = Immediate::zero(ty);
                let one = Immediate::one(ty);
                if lhs_imm == Some(zero) || rhs_imm == Some(zero) {
                    return SimplifiedResult::Const(zero);
                }
                if lhs_imm == Some(one) {
                    return SimplifiedResult::Copy(rhs);
                }
                if rhs_imm == Some(one) {
                    return SimplifiedResult::Copy(lhs);
                }
            }
        }
        BinaryInstKind::And => {
            if ty.is_integral() {
                let zero = Immediate::zero(ty);
                let all_one = Immediate::all_one(ty);
                if lhs_imm == Some(zero) || rhs_imm == Some(zero) {
                    return SimplifiedResult::Const(zero);
                }
                if lhs_imm == Some(all_one) {
                    return SimplifiedResult::Copy(rhs);
                }
                if rhs_imm == Some(all_one) {
                    return SimplifiedResult::Copy(lhs);
                }

                if let Some(copy) = simplify_and_copy_with_facts(func, lhs, rhs, facts)
                    .or_else(|| simplify_and_copy_with_facts(func, rhs, lhs, facts))
                {
                    return SimplifiedResult::Copy(copy);
                }
            }
            if lhs == rhs {
                return SimplifiedResult::Copy(lhs);
            }
        }
        BinaryInstKind::Or => {
            if ty.is_integral() {
                let zero = Immediate::zero(ty);
                let all_one = Immediate::all_one(ty);
                if lhs_imm == Some(all_one) || rhs_imm == Some(all_one) {
                    return SimplifiedResult::Const(all_one);
                }
                if lhs_imm == Some(zero) {
                    return SimplifiedResult::Copy(rhs);
                }
                if rhs_imm == Some(zero) {
                    return SimplifiedResult::Copy(lhs);
                }

                if let Some(copy) = simplify_or_copy_with_facts(func, lhs, rhs, facts)
                    .or_else(|| simplify_or_copy_with_facts(func, rhs, lhs, facts))
                {
                    return SimplifiedResult::Copy(copy);
                }
            }
            if lhs == rhs {
                return SimplifiedResult::Copy(lhs);
            }
        }
        BinaryInstKind::Xor => {
            if ty.is_integral() {
                let zero = Immediate::zero(ty);
                if lhs_imm == Some(zero) {
                    return SimplifiedResult::Copy(rhs);
                }
                if rhs_imm == Some(zero) {
                    return SimplifiedResult::Copy(lhs);
                }
                if lhs == rhs {
                    return SimplifiedResult::Const(zero);
                }
            }
        }
        BinaryInstKind::Udiv
        | BinaryInstKind::Sdiv
        | BinaryInstKind::EvmUdiv
        | BinaryInstKind::EvmSdiv => {
            if ty.is_integral() && rhs_imm == Some(Immediate::one(ty)) {
                return SimplifiedResult::Copy(lhs);
            }
        }
        BinaryInstKind::Umod
        | BinaryInstKind::Smod
        | BinaryInstKind::EvmUmod
        | BinaryInstKind::EvmSmod => {
            if ty.is_integral() && rhs_imm == Some(Immediate::one(ty)) {
                return SimplifiedResult::Const(Immediate::zero(ty));
            }
        }
        BinaryInstKind::Eq => {
            if let Some(ZextI1CompareRewrite::Copy(value)) =
                simplify_zext_i1_compare(func, kind, lhs, rhs, |v| facts.known_imm(v))
            {
                return SimplifiedResult::Copy(value);
            }
            if lhs == rhs {
                return SimplifiedResult::Const(Immediate::one(Type::I1));
            }
            if has_conflicting_known_bits(
                facts.known_bits(func, lhs),
                facts.known_bits(func, rhs),
                ty,
            ) {
                return SimplifiedResult::Const(Immediate::zero(Type::I1));
            }
        }
        BinaryInstKind::Ne => {
            if let Some(ZextI1CompareRewrite::Copy(value)) =
                simplify_zext_i1_compare(func, kind, lhs, rhs, |v| facts.known_imm(v))
            {
                return SimplifiedResult::Copy(value);
            }
            if lhs == rhs {
                return SimplifiedResult::Const(Immediate::zero(Type::I1));
            }
            if has_conflicting_known_bits(
                facts.known_bits(func, lhs),
                facts.known_bits(func, rhs),
                ty,
            ) {
                return SimplifiedResult::Const(Immediate::one(Type::I1));
            }
        }
        BinaryInstKind::Gt | BinaryInstKind::Lt | BinaryInstKind::Ge | BinaryInstKind::Le => {
            if !ty.is_integral() {
                return SimplifiedResult::NoChange;
            }
            if lhs == rhs {
                return SimplifiedResult::Const(Immediate::I1(matches!(
                    kind,
                    BinaryInstKind::Ge | BinaryInstKind::Le
                )));
            }

            let zero = Immediate::zero(ty);
            match kind {
                BinaryInstKind::Gt if lhs_imm == Some(zero) => {
                    return SimplifiedResult::Const(Immediate::zero(Type::I1));
                }
                BinaryInstKind::Lt if rhs_imm == Some(zero) => {
                    return SimplifiedResult::Const(Immediate::zero(Type::I1));
                }
                BinaryInstKind::Ge if rhs_imm == Some(zero) => {
                    return SimplifiedResult::Const(Immediate::one(Type::I1));
                }
                BinaryInstKind::Le if lhs_imm == Some(zero) => {
                    return SimplifiedResult::Const(Immediate::one(Type::I1));
                }
                _ => {}
            }
        }
        BinaryInstKind::Shl | BinaryInstKind::Shr | BinaryInstKind::Sar => {
            let value_ty = func.dfg.value_ty(rhs);
            let value_zero = Immediate::zero(value_ty);
            if rhs_imm == Some(value_zero) {
                return SimplifiedResult::Const(value_zero);
            }
            if lhs_imm.is_some_and(Immediate::is_zero) {
                return SimplifiedResult::Copy(rhs);
            }
            if let Some(count) = lhs_imm.map(imm_to_u256)
                && let Some(width) = integral_bit_width(value_ty)
            {
                if kind != BinaryInstKind::Sar && count >= U256::from(width) {
                    return SimplifiedResult::Const(value_zero);
                }
                if let Some(value) = undo_inverse_shift(func, kind, count, rhs, facts) {
                    return SimplifiedResult::Copy(value);
                }
            }
        }
        BinaryInstKind::EvmSignExtend => {
            if let Some(result) = simplify_evm_signextend_known(lhs_imm, rhs_imm, ty) {
                return SimplifiedResult::Const(result);
            }
            if let Some(value) = simplify_evm_signextend_copy_with_facts(func, lhs, rhs, facts) {
                return SimplifiedResult::Copy(value);
            }
        }
        BinaryInstKind::Slt | BinaryInstKind::Sgt => {
            if lhs == rhs {
                return SimplifiedResult::Const(Immediate::I1(false));
            }
        }
        BinaryInstKind::Sle | BinaryInstKind::Sge => {
            if lhs == rhs {
                return SimplifiedResult::Const(Immediate::I1(true));
            }
        }
        BinaryInstKind::Uaddo
        | BinaryInstKind::Uaddsat
        | BinaryInstKind::Saddo
        | BinaryInstKind::Saddsat
        | BinaryInstKind::Umulo
        | BinaryInstKind::Umulsat
        | BinaryInstKind::Smulo
        | BinaryInstKind::Smulsat
        | BinaryInstKind::Usubo
        | BinaryInstKind::Usubsat
        | BinaryInstKind::Ssubo
        | BinaryInstKind::Ssubsat
        | BinaryInstKind::EvmUdivo
        | BinaryInstKind::EvmSdivo
        | BinaryInstKind::EvmUmodo
        | BinaryInstKind::EvmSmodo
        | BinaryInstKind::EvmUaddsat
        | BinaryInstKind::EvmSaddsat
        | BinaryInstKind::EvmUsubsat
        | BinaryInstKind::EvmSsubsat
        | BinaryInstKind::EvmUmulsat
        | BinaryInstKind::EvmSmulsat => {}
        BinaryInstKind::EvmExp => {
            if let Some(result) = simplify_evm_exp_known(lhs_imm, rhs_imm, ty) {
                return SimplifiedResult::Const(result);
            }
        }
        BinaryInstKind::EvmByte => {
            if let Some(result) = simplify_evm_byte_known(lhs_imm, rhs_imm, ty) {
                return SimplifiedResult::Const(result);
            }
        }
    }

    SimplifiedResult::NoChange
}

/// `shr c (shl c x)` is `x` when the shift left drops only zero bits of `x`,
/// and `shl c (shr c x)` is `x` when the shift right does.
fn undo_inverse_shift(
    func: &Function,
    kind: BinaryInstKind,
    count: U256,
    value: ValueId,
    facts: &impl ExprFactProvider,
) -> Option<ValueId> {
    let inverse = match kind {
        BinaryInstKind::Shl => BinaryInstKind::Shr,
        BinaryInstKind::Shr => BinaryInstKind::Shl,
        _ => return None,
    };
    let inner = func.dfg.value_inst(value)?;
    if func.dfg.inst(inner).kind() != InstClassKind::Binary(inverse) {
        return None;
    }
    let [inner_count, x] = func.dfg.inst(inner).collect_values()[..] else {
        return None;
    };
    let ty = func.dfg.value_ty(x);
    let width = integral_bit_width(ty)?;
    if count >= U256::from(width) || facts.known_imm(inner_count).map(imm_to_u256) != Some(count) {
        return None;
    }

    let count = count.as_usize();
    let dropped = match kind {
        BinaryInstKind::Shr => type_mask(ty) & !(type_mask(ty) >> count),
        _ => low_mask(count as u16),
    };
    facts.known_zero_in(func, x, dropped).then_some(x)
}

pub(crate) fn simplify_cast(
    func: &Function,
    kind: CastInstKind,
    from: ValueId,
    ty: Type,
) -> SimplifiedResult {
    if func.dfg.value_ty(from) == ty {
        return SimplifiedResult::Copy(from);
    }

    if matches!(kind, CastInstKind::Trunc | CastInstKind::TruncNuw)
        && let Some((inst, _)) = func.dfg.value_inst_result(from)
    {
        if let Some(zext) = func.dfg.downcast::<&cast::Zext>(inst) {
            let src = *zext.from();
            if func.dfg.value_ty(src) == ty {
                return SimplifiedResult::Copy(src);
            }
        }

        if matches!(kind, CastInstKind::Trunc)
            && let Some(sext) = func.dfg.downcast::<&cast::Sext>(inst)
        {
            let src = *sext.from();
            if func.dfg.value_ty(src) == ty {
                return SimplifiedResult::Copy(src);
            }
        }
    }

    // A bitcast back to the type a wider bitcast came from keeps the bits it had.
    if matches!(kind, CastInstKind::Bitcast)
        && let Some((inst, _)) = func.dfg.value_inst_result(from)
        && let Some(inner) = func.dfg.downcast::<&cast::Bitcast>(inst)
        && func.dfg.value_ty(*inner.from()) == ty
        && let (Some(bits), Some(wider)) = (
            integral_bit_width(ty),
            integral_bit_width(func.dfg.value_ty(from)),
        )
        && bits <= wider
    {
        return SimplifiedResult::Copy(*inner.from());
    }

    // An integer no wider than a pointer that becomes a pointer and back is
    // itself; a wider one loses its high bits. (A pointer that becomes an
    // integer and back keeps no provenance, so it stays.)
    if matches!(kind, CastInstKind::PtrToInt)
        && let Some((inst, _)) = func.dfg.value_inst_result(from)
        && let Some(int_to_ptr) = func.dfg.downcast::<&cast::IntToPtr>(inst)
        && func.dfg.value_ty(*int_to_ptr.from()) == ty
        && ty <= func.ctx().type_layout.pointer_repl()
    {
        return SimplifiedResult::Copy(*int_to_ptr.from());
    }

    SimplifiedResult::NoChange
}

pub(crate) fn canonicalize_cast_chain(
    func: &Function,
    kind: CastInstKind,
    from: ValueId,
    ty: Type,
) -> Option<(CastInstKind, ValueId, Type)> {
    let (inst, _) = func.dfg.value_inst_result(from)?;
    let InstClassKind::Cast(inner_kind) = func.dfg.inst(inst).kind() else {
        return None;
    };
    let values = func.dfg.inst(inst).collect_values();
    let [inner_arg] = values.as_slice() else {
        return None;
    };
    let inner_ty = func.dfg.value_ty(from);
    let src_ty = func.dfg.value_ty(*inner_arg);
    let src_bits = integral_bit_width(src_ty)?;
    let inner_bits = integral_bit_width(inner_ty)?;
    let dst_bits = integral_bit_width(ty)?;

    match (kind, inner_kind) {
        (CastInstKind::Zext, CastInstKind::Zext) | (CastInstKind::Sext, CastInstKind::Sext)
            if src_bits < dst_bits && inner_bits < dst_bits =>
        {
            Some((kind, *inner_arg, ty))
        }
        (CastInstKind::Trunc, CastInstKind::Trunc | CastInstKind::TruncNuw)
            if src_bits > dst_bits && inner_bits > dst_bits =>
        {
            Some((CastInstKind::Trunc, *inner_arg, ty))
        }
        (CastInstKind::TruncNuw, CastInstKind::TruncNuw)
            if src_bits > dst_bits && inner_bits > dst_bits =>
        {
            Some((CastInstKind::TruncNuw, *inner_arg, ty))
        }
        (CastInstKind::Trunc, CastInstKind::Zext | CastInstKind::Sext)
            if src_bits < dst_bits && dst_bits < inner_bits =>
        {
            Some((inner_kind, *inner_arg, ty))
        }
        (CastInstKind::TruncNuw, CastInstKind::Zext)
            if src_bits < dst_bits && dst_bits < inner_bits =>
        {
            Some((CastInstKind::Zext, *inner_arg, ty))
        }
        // The extension keeps the source's low bits, so truncating below the
        // source's width truncates the source.
        (CastInstKind::Trunc, CastInstKind::Zext | CastInstKind::Sext) if dst_bits < src_bits => {
            Some((kind, *inner_arg, ty))
        }
        (CastInstKind::TruncNuw, CastInstKind::Zext) if dst_bits < src_bits => {
            Some((CastInstKind::TruncNuw, *inner_arg, ty))
        }
        _ => None,
    }
}

fn simplify_and_copy_with_facts(
    func: &Function,
    value: ValueId,
    mask_value: ValueId,
    facts: &impl ExprFactProvider,
) -> Option<ValueId> {
    let ty = func.dfg.value_ty(value);
    let mask_imm = facts.known_imm(mask_value)?;
    let keep_mask = KnownBits::from_imm(mask_imm).known_one & type_mask(ty);
    simplify_mask_copy_with_facts(
        func,
        value,
        type_mask(ty) & !keep_mask,
        facts,
        KnownBits::all_zero_in,
    )
    .or_else(|| simplify_low_mask_copy_with_range(func, value, keep_mask, facts))
}

fn simplify_or_copy_with_facts(
    func: &Function,
    value: ValueId,
    mask_value: ValueId,
    facts: &impl ExprFactProvider,
) -> Option<ValueId> {
    let ty = func.dfg.value_ty(value);
    let mask_imm = facts.known_imm(mask_value)?;
    let ones_mask = KnownBits::from_imm(mask_imm).known_one & type_mask(ty);
    simplify_mask_copy_with_facts(func, value, ones_mask, facts, KnownBits::all_one_in)
}

fn simplify_evm_signextend_copy_with_facts(
    func: &Function,
    byte: ValueId,
    value: ValueId,
    facts: &impl ExprFactProvider,
) -> Option<ValueId> {
    let ty = func.dfg.value_ty(value);
    let byte_imm = imm_to_u256(facts.known_imm(byte)?);
    if !ty.is_integral() {
        return None;
    }
    if byte_imm >= U256::from(32u8) {
        return Some(value);
    }

    let width = integral_bit_width(ty)?;
    let sign_width = (byte_imm.as_usize() + 1) * 8;
    if sign_width >= width {
        return Some(value);
    }
    let low_mask = (U256::one() << sign_width) - U256::one();
    let sign_mask = U256::one() << (sign_width - 1);
    let high_mask = type_mask(ty) & !low_mask;
    let known = facts.known_bits(func, value);
    let already_sign_extended = known.all_zero_in(sign_mask) && known.all_zero_in(high_mask)
        || known.all_one_in(sign_mask) && known.all_one_in(high_mask);
    already_sign_extended.then_some(value)
}

fn simplify_mask_copy_with_facts(
    func: &Function,
    value: ValueId,
    proved_mask: sonatina_ir::U256,
    facts: &impl ExprFactProvider,
    keeps_mask: impl Fn(KnownBits, sonatina_ir::U256) -> bool,
) -> Option<ValueId> {
    let ty = func.dfg.value_ty(value);
    if !supports_known_bits(ty) {
        return None;
    }

    keeps_mask(facts.known_bits(func, value), proved_mask).then_some(value)
}

fn simplify_low_mask_copy_with_range(
    func: &Function,
    value: ValueId,
    keep_mask: U256,
    facts: &impl ExprFactProvider,
) -> Option<ValueId> {
    let ty = func.dfg.value_ty(value);
    if !ty.is_integral() || !is_low_ones_mask(keep_mask, ty) {
        return None;
    }

    let range = facts.range(value)?;
    (range.unsigned.hi <= keep_mask).then_some(value)
}

fn is_low_ones_mask(mask: U256, ty: Type) -> bool {
    let type_mask = type_mask(ty);
    mask == type_mask || mask & (mask + U256::one()) == U256::zero()
}

#[cfg(test)]
mod tests {
    use sonatina_ir::{
        I256, Immediate, Linkage, Signature, Type, U256, builder::test_util::test_isa, isa::Isa,
        module::ModuleCtx,
    };
    use sonatina_parser::parse_module;

    use super::*;
    use crate::analysis::known_bits::{KnownBits, low_mask};

    struct MockFacts {
        known_bits: std::collections::BTreeMap<ValueId, KnownBits>,
        known_imm: std::collections::BTreeMap<ValueId, Immediate>,
    }

    impl ExprFactProvider for MockFacts {
        fn known_imm(&self, v: ValueId) -> Option<Immediate> {
            self.known_imm.get(&v).copied()
        }

        fn known_bits(&self, func: &Function, v: ValueId) -> KnownBits {
            self.known_bits
                .get(&v)
                .copied()
                .unwrap_or_else(|| KnownBits::unknown(func.dfg.value_ty(v)))
        }
    }

    #[test]
    fn simplify_unary_with_same_inner_folds_double_not() {
        let arg = ValueId::from_u32(42);
        let simplified = simplify_unary_with_same_inner(UnaryInstKind::Not, arg, |value, kind| {
            if value == arg && kind == UnaryInstKind::Not {
                Some(ValueId::from_u32(7))
            } else {
                None
            }
        });

        assert_eq!(simplified, SimplifiedResult::Copy(ValueId::from_u32(7)));
    }

    #[test]
    fn simplify_binary_with_facts_folds_shift_by_zero() {
        let isa = test_isa();
        let ctx = ModuleCtx::new(&isa);
        let sig = Signature::new_single("f", Linkage::Private, &[], Type::I256);
        let mut func = Function::new(&ctx, &sig);
        let bits = func.dfg.make_imm_value(Immediate::zero(Type::I8));
        let value = func
            .dfg
            .make_imm_value(Immediate::from_i256(I256::from(7), Type::I256));

        let facts = ConstantFacts {
            func: &func,
            known: FxHashMap::default(),
        };
        let simplified =
            simplify_binary_with_facts(&func, BinaryInstKind::Shl, bits, value, &facts);
        assert_eq!(simplified, SimplifiedResult::Copy(value));
    }

    #[test]
    fn simplify_binary_with_facts_folds_redundant_mask() {
        let isa = test_isa();
        let ctx = ModuleCtx::new(&isa);
        let sig = Signature::new_single("f", Linkage::Private, &[Type::I256], Type::I256);
        let mut func = Function::new(&ctx, &sig);
        let value = func.arg_values[0];
        let mask = func
            .dfg
            .make_imm_value(Immediate::from_i256(I256::from(u32::MAX), Type::I256));
        let facts = MockFacts {
            known_bits: [(
                value,
                KnownBits::normalized(Type::I256, !U256::from(u32::MAX), U256::zero()),
            )]
            .into_iter()
            .collect(),
            known_imm: [(mask, Immediate::from_i256(I256::from(u32::MAX), Type::I256))]
                .into_iter()
                .collect(),
        };

        let simplified =
            simplify_binary_with_facts(&func, BinaryInstKind::And, value, mask, &facts);
        assert_eq!(simplified, SimplifiedResult::Copy(value));
    }

    #[test]
    fn simplify_binary_with_facts_folds_redundant_or() {
        let isa = test_isa();
        let ctx = ModuleCtx::new(&isa);
        let sig = Signature::new_single("f", Linkage::Private, &[Type::I256], Type::I256);
        let mut func = Function::new(&ctx, &sig);
        let value = func.arg_values[0];
        let mask = func
            .dfg
            .make_imm_value(Immediate::from_i256(I256::from(0xffu8), Type::I256));
        let facts = MockFacts {
            known_bits: [(
                value,
                KnownBits::normalized(Type::I256, U256::zero(), U256::from(0xffu8)),
            )]
            .into_iter()
            .collect(),
            known_imm: [(mask, Immediate::from_i256(I256::from(0xffu8), Type::I256))]
                .into_iter()
                .collect(),
        };

        let simplified = simplify_binary_with_facts(&func, BinaryInstKind::Or, value, mask, &facts);
        assert_eq!(simplified, SimplifiedResult::Copy(value));
    }

    #[test]
    fn simplify_binary_with_facts_detects_compare_contradiction() {
        let isa = test_isa();
        let ctx = ModuleCtx::new(&isa);
        let sig = Signature::new_single("f", Linkage::Private, &[Type::I8, Type::I8], Type::I1);
        let func = Function::new(&ctx, &sig);
        let lhs = func.arg_values[0];
        let rhs = func.arg_values[1];
        let facts = MockFacts {
            known_bits: [
                (
                    lhs,
                    KnownBits::normalized(Type::I8, U256::from(0b10u8), U256::zero()),
                ),
                (
                    rhs,
                    KnownBits::normalized(Type::I8, U256::zero(), U256::from(0b10u8)),
                ),
            ]
            .into_iter()
            .collect(),
            known_imm: Default::default(),
        };

        assert_eq!(
            simplify_binary_with_facts(&func, BinaryInstKind::Eq, lhs, rhs, &facts),
            SimplifiedResult::Const(Immediate::I1(false))
        );
        assert_eq!(
            simplify_binary_with_facts(&func, BinaryInstKind::Ne, lhs, rhs, &facts),
            SimplifiedResult::Const(Immediate::I1(true))
        );
    }

    #[test]
    fn simplify_binary_with_facts_folds_unsigned_zero_bound_compares() {
        let isa = test_isa();
        let ctx = ModuleCtx::new(&isa);
        let sig = Signature::new_single("f", Linkage::Private, &[Type::I256], Type::I1);
        let mut func = Function::new(&ctx, &sig);
        let value = func.arg_values[0];
        let zero = func.dfg.make_imm_value(Immediate::zero(Type::I256));
        let facts = MockFacts {
            known_bits: Default::default(),
            known_imm: [(zero, Immediate::zero(Type::I256))].into_iter().collect(),
        };

        assert_eq!(
            simplify_binary_with_facts(&func, BinaryInstKind::Gt, zero, value, &facts),
            SimplifiedResult::Const(Immediate::I1(false))
        );
        assert_eq!(
            simplify_binary_with_facts(&func, BinaryInstKind::Lt, value, zero, &facts),
            SimplifiedResult::Const(Immediate::I1(false))
        );
        assert_eq!(
            simplify_binary_with_facts(&func, BinaryInstKind::Ge, value, zero, &facts),
            SimplifiedResult::Const(Immediate::I1(true))
        );
        assert_eq!(
            simplify_binary_with_facts(&func, BinaryInstKind::Le, zero, value, &facts),
            SimplifiedResult::Const(Immediate::I1(true))
        );
        assert_eq!(
            simplify_binary_with_facts(&func, BinaryInstKind::Sgt, zero, value, &facts),
            SimplifiedResult::NoChange
        );
    }

    #[test]
    fn simplify_binary_with_facts_folds_mask_copy_from_known_bits() {
        let isa = test_isa();
        let ctx = ModuleCtx::new(&isa);
        let sig = Signature::new_single("f", Linkage::Private, &[Type::I256], Type::I256);
        let mut func = Function::new(&ctx, &sig);
        let value = func.arg_values[0];
        let mask = func
            .dfg
            .make_imm_value(Immediate::from_i256(I256::from(u32::MAX), Type::I256));
        let facts = MockFacts {
            known_bits: [(
                value,
                KnownBits::normalized(Type::I256, !U256::from(u32::MAX), U256::zero()),
            )]
            .into_iter()
            .collect(),
            known_imm: [(mask, Immediate::from_i256(I256::from(u32::MAX), Type::I256))]
                .into_iter()
                .collect(),
        };

        let simplified =
            simplify_binary_with_facts(&func, BinaryInstKind::And, value, mask, &facts);
        assert_eq!(simplified, SimplifiedResult::Copy(value));
    }

    #[test]
    fn simplify_binary_with_facts_folds_absorbing_identities() {
        let isa = test_isa();
        let ctx = ModuleCtx::new(&isa);
        let sig = Signature::new_single("f", Linkage::Private, &[Type::I256], Type::I256);
        let mut func = Function::new(&ctx, &sig);
        let value = func.arg_values[0];
        let zero = func.dfg.make_imm_value(Immediate::zero(Type::I256));
        let one = func.dfg.make_imm_value(Immediate::one(Type::I256));
        let all_one = func.dfg.make_imm_value(Immediate::all_one(Type::I256));
        let facts = MockFacts {
            known_bits: Default::default(),
            known_imm: [
                (zero, Immediate::zero(Type::I256)),
                (one, Immediate::one(Type::I256)),
                (all_one, Immediate::all_one(Type::I256)),
            ]
            .into_iter()
            .collect(),
        };

        for (kind, lhs, rhs, folded) in [
            (
                BinaryInstKind::Mul,
                value,
                zero,
                Immediate::zero(Type::I256),
            ),
            (
                BinaryInstKind::And,
                value,
                zero,
                Immediate::zero(Type::I256),
            ),
            (
                BinaryInstKind::Or,
                value,
                all_one,
                Immediate::all_one(Type::I256),
            ),
            (
                BinaryInstKind::Umod,
                value,
                one,
                Immediate::zero(Type::I256),
            ),
        ] {
            assert_eq!(
                simplify_binary_with_facts(&func, kind, lhs, rhs, &facts),
                SimplifiedResult::Const(folded)
            );
        }
    }

    #[test]
    fn simplify_inst_with_facts_handles_checked_add_results() {
        let source = r#"
target = "evm-ethereum-london"

func private %entry(v0.i256) {
    block0:
        (v1.i256, v2.i1) = uaddo v0 0.i256;
        return;
}
"#;
        let module = parse_module(source).expect("parse should succeed").module;
        let func_ref = module.funcs()[0];
        module.func_store.view(func_ref, |func| {
            let inst = func
                .layout
                .iter_all_insts()
                .find(|&inst| {
                    matches!(
                        func.dfg.inst(inst).kind(),
                        InstClassKind::Binary(BinaryInstKind::Uaddo)
                    )
                })
                .expect("test function should contain a uaddo instruction");
            let values = func.dfg.inst(inst).collect_values();
            let [arg, zero] = values.as_slice() else {
                panic!("uaddo should have two operands");
            };
            let facts = MockFacts {
                known_bits: Default::default(),
                known_imm: [(*zero, Immediate::zero(Type::I256))].into_iter().collect(),
            };
            assert_eq!(
                simplify_inst_with_facts(func, inst, &facts)
                    .results
                    .as_slice(),
                &[
                    SimplifiedResult::Copy(*arg),
                    SimplifiedResult::Const(Immediate::I1(false)),
                ]
            );
        });
    }

    #[test]
    fn fold_evm_signextend_matches_evm_sign_extension() {
        let ty = Type::I256;
        assert_eq!(
            fold_evm_signextend(
                Immediate::zero(ty),
                Immediate::from_i256(I256::from(0x80u16), ty),
            ),
            Some(Immediate::from_i256(I256::from(-128i16), ty))
        );
        assert_eq!(
            fold_evm_signextend(
                Immediate::from_i256(I256::from(32u8), ty),
                Immediate::from_i256(I256::from(0x80u16), ty),
            ),
            Some(Immediate::from_i256(I256::from(0x80u16), ty))
        );
    }

    /// Byte 30 extends bit 247; byte 31 would extend bit 255, which is the top bit already.
    #[test]
    fn fold_evm_signextend_of_top_bytes() {
        let word = |value: U256| Immediate::from_i256(I256::from(value), Type::I256);
        let byte = |byte: u8| word(U256::from(byte));
        let top = U256::one() << 255;
        let five = U256::from(5u8);
        let cases = [
            (30, top | five, five),
            (30, U256::one() << 247, !U256::zero() << 247),
            (31, five, five),
            (31, top | five, top | five),
        ];
        for (index, value, expected) in cases {
            assert_eq!(
                fold_evm_signextend(byte(index), word(value)),
                Some(word(expected)),
                "signextend {index} {value:#x}"
            );
        }
    }

    #[test]
    fn simplify_binary_with_facts_folds_evm_signextend_identities() {
        let isa = test_isa();
        let ctx = ModuleCtx::new(&isa);
        let sig = Signature::new_single("f", Linkage::Private, &[Type::I256], Type::I256);
        let mut func = Function::new(&ctx, &sig);
        let value = func.arg_values[0];
        let byte32 = func
            .dfg
            .make_imm_value(Immediate::from_i256(I256::from(32u8), Type::I256));
        let facts = MockFacts {
            known_bits: Default::default(),
            known_imm: [(byte32, Immediate::from_i256(I256::from(32u8), Type::I256))]
                .into_iter()
                .collect(),
        };

        assert_eq!(
            simplify_binary_with_facts(&func, BinaryInstKind::EvmSignExtend, byte32, value, &facts),
            SimplifiedResult::Copy(value)
        );

        let byte0 = func.dfg.make_imm_value(Immediate::zero(Type::I256));
        let facts = MockFacts {
            known_bits: [(
                value,
                KnownBits::normalized(
                    Type::I256,
                    type_mask(Type::I256) & !low_mask(7),
                    U256::zero(),
                ),
            )]
            .into_iter()
            .collect(),
            known_imm: [(byte0, Immediate::zero(Type::I256))].into_iter().collect(),
        };

        assert_eq!(
            simplify_binary_with_facts(&func, BinaryInstKind::EvmSignExtend, byte0, value, &facts),
            SimplifiedResult::Copy(value)
        );
    }

    /// A result the known operand decides folds whether or not the other
    /// operand is known.
    #[test]
    fn simplify_evm_one_sided_helpers_fold_on_the_deciding_operand() {
        let ty = Type::I256;
        let zero = Some(Immediate::zero(ty));
        let one = Some(Immediate::one(ty));
        let seven = Some(Immediate::from_i256(I256::from(7), ty));

        assert_eq!(simplify_evm_signextend_known(None, zero, ty), zero);
        assert_eq!(simplify_evm_exp_known(None, zero, ty), one);
        assert_eq!(simplify_evm_exp_known(one, None, ty), one);
        assert_eq!(
            simplify_evm_modop_known(None, seven, zero, ty, EvmModOp::Add),
            zero
        );
        assert_eq!(simplify_evm_byte_known(None, zero, ty), zero);
        assert_eq!(simplify_evm_byte_known(None, None, ty), None);
    }

    #[test]
    fn simplify_cast_folds_trunc_of_zext_back_to_source() {
        let mb = sonatina_ir::builder::test_util::test_module_builder();
        let (evm, mut builder) =
            sonatina_ir::builder::test_util::test_func_builder(&mb, &[Type::I8], Type::I8);
        let is = evm.inst_set();
        let block = builder.append_block();
        builder.switch_to_block(block);
        let arg = builder.args()[0];
        let zext = builder.insert_inst_with(|| cast::Zext::new(is, arg, Type::I16), Type::I16);
        builder.seal_all();
        builder.finish();
        let func = mb
            .func_store
            .view(mb.func_store.funcs()[0], |func| func.clone());

        assert_eq!(
            simplify_cast(&func, CastInstKind::Trunc, zext, Type::I8),
            SimplifiedResult::Copy(arg)
        );
    }
}
