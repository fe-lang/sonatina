use std::collections::VecDeque;
#[cfg(test)]
use std::{
    cell::Cell,
    panic::{AssertUnwindSafe, catch_unwind, resume_unwind},
};

use cranelift_entity::SecondaryMap;
use sonatina_ir::{
    Function, Immediate, Type, U256, Value, ValueId,
    inst::{
        BinaryInstKind, CastInstKind, InstClassKind, UnaryInstKind, data, downcast, evm, logic,
    },
};

use crate::optim::const_eval::{
    ConstPathAnalysis, analyze_const_paths, collect_constref_value_tys,
    eval_const_path_dynamic_domain_immediates, eval_const_path_immediate,
};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct KnownBits {
    pub known_zero: U256,
    pub known_one: U256,
}

impl KnownBits {
    pub fn unknown(ty: Type) -> Self {
        if !supports_known_bits(ty) {
            return Self::default();
        }

        Self::normalized(ty, U256::zero(), U256::zero())
    }

    pub fn from_imm(imm: Immediate) -> Self {
        let ty = imm.ty();
        if !supports_known_bits(ty) {
            return Self::default();
        }
        let ones = imm.as_i256().to_u256() & type_mask(ty);
        Self::normalized(ty, !ones, ones)
    }

    pub fn exact_imm(self, ty: Type) -> Option<Immediate> {
        if !supports_known_bits(ty) {
            return None;
        }

        let mask = type_mask(ty);
        (((self.known_zero | self.known_one) & mask) == mask)
            .then(|| Immediate::from_i256((self.known_one & mask).into(), ty))
    }

    pub fn all_zero_in(self, mask: U256) -> bool {
        (self.known_zero & mask) == mask
    }

    pub fn all_one_in(self, mask: U256) -> bool {
        (self.known_one & mask) == mask
    }

    pub fn fits_in_low_bits(self, bits: u16, ty: Type) -> bool {
        self.all_zero_in(type_mask(ty) & !low_mask(bits))
    }

    pub(crate) fn normalized(ty: Type, known_zero: U256, known_one: U256) -> Self {
        let mask = type_mask(ty);
        let known_one = known_one & mask;
        let known_zero = (known_zero & mask) | !mask;
        debug_assert_eq!(known_zero & known_one, U256::zero());
        Self {
            known_zero,
            known_one,
        }
    }

    fn exact_bool(value: bool) -> Self {
        if value {
            Self {
                known_zero: !U256::one(),
                known_one: U256::one(),
            }
        } else {
            Self {
                known_zero: !U256::zero(),
                known_one: U256::zero(),
            }
        }
    }

    fn meet(self, other: Self, ty: Type) -> Self {
        if !supports_known_bits(ty) {
            return Self::unknown(ty);
        }

        Self::normalized(
            ty,
            self.known_zero & other.known_zero,
            self.known_one & other.known_one,
        )
    }
}

pub struct KnownBitsQuery {
    known: SecondaryMap<ValueId, KnownBits>,
    value_tys: SecondaryMap<ValueId, Option<Type>>,
    immediates: SecondaryMap<ValueId, Option<Immediate>>,
    const_paths: ConstPathAnalysis,
}

#[cfg(test)]
thread_local! {
    static TEST_NEW_COUNTER: Cell<Option<usize>> = const { Cell::new(None) };
}

impl KnownBitsQuery {
    pub fn new(func: &Function) -> Self {
        #[cfg(test)]
        TEST_NEW_COUNTER.with(|counter| {
            if let Some(count) = counter.get() {
                counter.set(Some(count + 1));
            }
        });

        let mut query = Self {
            known: SecondaryMap::default(),
            value_tys: SecondaryMap::default(),
            immediates: SecondaryMap::default(),
            const_paths: ConstPathAnalysis::default(),
        };
        query.capture_value_metadata(func);
        query.const_paths = analyze_const_paths(func, &collect_constref_value_tys(func));
        query.solve(func);
        query
    }

    pub fn for_value(&self, func: &Function, value: ValueId) -> KnownBits {
        self.known_of(func, value)
    }

    /// The known bits of each instruction result in the layout of `func` of
    /// which any are known, as `(value, known_zero, known_one)`.
    pub(crate) fn export(&self, func: &Function) -> Vec<(ValueId, U256, U256)> {
        func.layout
            .iter_block()
            .flat_map(|block| func.layout.iter_inst(block))
            .flat_map(|inst| func.dfg.inst_results(inst))
            .filter_map(|&value| {
                let known = self.for_value(func, value);
                (known != KnownBits::unknown(func.dfg.value_ty(value))).then_some((
                    value,
                    known.known_zero,
                    known.known_one,
                ))
            })
            .collect()
    }

    pub fn is_known_zero(&self, func: &Function, value: ValueId) -> bool {
        let ty = self.value_ty(func, value);
        supports_known_bits(ty) && self.for_value(func, value).all_zero_in(type_mask(ty))
    }

    pub fn is_known_nonzero(&self, func: &Function, value: ValueId) -> bool {
        let ty = self.value_ty(func, value);
        supports_known_bits(ty)
            && (self.for_value(func, value).known_one & type_mask(ty)) != U256::zero()
    }

    pub fn fits_in_low_bits(&self, func: &Function, value: ValueId, bits: u16) -> bool {
        let ty = self.value_ty(func, value);
        supports_known_bits(ty) && self.for_value(func, value).fits_in_low_bits(bits, ty)
    }

    pub fn has_conflicting_known_bits(&self, func: &Function, lhs: ValueId, rhs: ValueId) -> bool {
        let ty = self.value_ty(func, lhs);
        debug_assert_eq!(ty, self.value_ty(func, rhs));
        has_conflicting_known_bits(self.for_value(func, lhs), self.for_value(func, rhs), ty)
    }

    fn capture_value_metadata(&mut self, func: &Function) {
        for value in func.dfg.value_ids() {
            self.value_tys[value] = Some(func.dfg.value_ty(value));
            self.immediates[value] = func.dfg.value_imm(value);
        }
    }

    fn solve(&mut self, func: &Function) {
        let values: Vec<_> = func.dfg.value_ids().collect();
        let mut dependents = SecondaryMap::<ValueId, Vec<ValueId>>::default();
        let mut queued = SecondaryMap::<ValueId, bool>::default();
        let mut worklist = VecDeque::new();

        for value in values {
            if let Value::Inst { inst, .. } = func.dfg.value(value) {
                for used in func.dfg.inst(*inst).collect_values() {
                    dependents[used].push(value);
                }
            }

            self.known[value] = self.seed_known_bits(func, value);
            queued[value] = true;
            worklist.push_back(value);
        }

        while let Some(value) = worklist.pop_front() {
            queued[value] = false;
            let known = self.value_known_bits(func, value);
            if known == self.known[value] {
                continue;
            }

            self.known[value] = known;
            for &dependent in &dependents[value] {
                if queued[dependent] {
                    continue;
                }

                queued[dependent] = true;
                worklist.push_back(dependent);
            }
        }
    }

    fn value_ty(&self, func: &Function, value: ValueId) -> Type {
        self.value_tys
            .get(value)
            .copied()
            .flatten()
            .unwrap_or_else(|| func.dfg.value_ty(value))
    }

    fn value_imm(&self, func: &Function, value: ValueId) -> Option<Immediate> {
        self.immediates
            .get(value)
            .copied()
            .flatten()
            .or_else(|| func.dfg.value_imm(value))
    }

    fn seed_known_bits(&self, func: &Function, value: ValueId) -> KnownBits {
        self.value_imm(func, value)
            .map(KnownBits::from_imm)
            .unwrap_or_else(|| KnownBits::unknown(self.value_ty(func, value)))
    }

    fn known_of(&self, func: &Function, value: ValueId) -> KnownBits {
        self.value_imm(func, value)
            .map(KnownBits::from_imm)
            .unwrap_or_else(|| {
                self.known
                    .get(value)
                    .copied()
                    .unwrap_or_else(|| KnownBits::unknown(self.value_ty(func, value)))
            })
    }

    fn value_known_bits(&self, func: &Function, value: ValueId) -> KnownBits {
        if let Some(imm) = self.value_imm(func, value) {
            return KnownBits::from_imm(imm);
        }

        if self.known.get(value).is_none() {
            return KnownBits::unknown(self.value_ty(func, value));
        }

        let ty = self.value_ty(func, value);
        match func.dfg.value(value) {
            Value::Zero { ty } if supports_known_bits(*ty) => {
                KnownBits::from_imm(Immediate::zero(*ty))
            }
            Value::Arg { .. } | Value::Global { .. } | Value::Zero { .. } => KnownBits::unknown(ty),
            Value::Immediate { .. } => unreachable!("immediates handled above"),
            Value::Inst {
                inst, result_idx, ..
            } => self.inst_result_known_bits(func, *inst, usize::from(*result_idx), ty),
        }
    }

    fn inst_result_known_bits(
        &self,
        func: &Function,
        inst: sonatina_ir::InstId,
        result_idx: usize,
        ty: Type,
    ) -> KnownBits {
        if !supports_known_bits(ty) || result_idx != 0 {
            return KnownBits::unknown(ty);
        }

        if let Some(phi) = func.dfg.cast_phi(inst) {
            let mut args = phi
                .args()
                .iter()
                .map(|(value, _)| self.known_of(func, *value));
            return args
                .next()
                .map(|first| args.fold(first, |acc, incoming| acc.meet(incoming, ty)))
                .unwrap_or_else(|| KnownBits::unknown(ty));
        }

        let inst_data = func.dfg.inst(inst);
        if let Some(load) = downcast::<&data::ConstLoad>(func.inst_set(), inst_data) {
            return self.const_load_known_bits(func, *load.object(), ty);
        }
        if let Some(load) = downcast::<&evm::EvmMloadBytes>(func.inst_set(), inst_data) {
            if let Some(imm) = self
                .value_imm(func, *load.len())
                .or_else(|| func.dfg.value_const_imm(*load.len()))
                && let Some(bytes) = imm.to_nonnegative_usize()
                && bytes <= 32
            {
                if bytes == 0 {
                    return KnownBits::from_imm(Immediate::zero(ty));
                }
                if bytes < 32 {
                    return KnownBits::normalized(ty, !low_mask((bytes * 8) as u16), U256::zero());
                }
            }
            return KnownBits::unknown(ty);
        }
        // A selected value is one of its two.
        if let Some(select) = downcast::<&logic::Select>(func.inst_set(), inst_data) {
            return self
                .known_of(func, *select.then_value())
                .meet(self.known_of(func, *select.else_value()), ty);
        }

        let args = inst_data.collect_values();
        match inst_data.kind() {
            InstClassKind::Binary(kind) => self.binary_known_bits(func, kind, ty, &args),
            InstClassKind::Cast(kind) => self.cast_known_bits(func, kind, ty, &args),
            InstClassKind::Unary(kind) => self.unary_known_bits(func, kind, ty, &args),
            InstClassKind::Phi | InstClassKind::Opaque => KnownBits::unknown(ty),
        }
    }

    fn const_load_known_bits(&self, func: &Function, object: ValueId, ty: Type) -> KnownBits {
        let Some(path) = self.const_paths.path(object) else {
            return KnownBits::unknown(ty);
        };
        let module = func.ctx();
        if let Some(imm) =
            eval_const_path_immediate(module, path, |value| self.value_imm(func, value))
        {
            return KnownBits::from_imm(imm);
        }

        let Some((_, values)) = eval_const_path_dynamic_domain_immediates(module, path, |value| {
            self.value_imm(func, value)
        }) else {
            return KnownBits::unknown(ty);
        };
        let mut values = values.into_iter().map(KnownBits::from_imm);
        values
            .next()
            .map(|first| values.fold(first, |known, value| known.meet(value, ty)))
            .unwrap_or_else(|| KnownBits::unknown(ty))
    }

    fn unary_known_bits(
        &self,
        func: &Function,
        kind: UnaryInstKind,
        ty: Type,
        args: &[ValueId],
    ) -> KnownBits {
        let [arg] = args else {
            return KnownBits::unknown(ty);
        };
        let arg_known = self.known_of(func, *arg);
        match kind {
            UnaryInstKind::Fneg | UnaryInstKind::Fsqrt => KnownBits::unknown(ty),
            UnaryInstKind::IsZero => {
                let arg_ty = self.value_ty(func, *arg);
                if !supports_known_bits(arg_ty) {
                    return bool_shape();
                }

                let mask = type_mask(arg_ty);
                if arg_known.all_zero_in(mask) {
                    KnownBits::exact_bool(true)
                } else if (arg_known.known_one & mask) != U256::zero() {
                    KnownBits::exact_bool(false)
                } else {
                    bool_shape()
                }
            }
            UnaryInstKind::Not => {
                if !supports_known_bits(ty) {
                    return KnownBits::unknown(ty);
                }

                KnownBits::normalized(ty, arg_known.known_one, arg_known.known_zero)
            }
            UnaryInstKind::Bswap => {
                if !supports_known_bits(ty) {
                    return KnownBits::unknown(ty);
                }

                KnownBits::normalized(
                    ty,
                    bswap_bits(ty, arg_known.known_zero),
                    bswap_bits(ty, arg_known.known_one),
                )
            }
            // The count is at least that of the bits that may be one and at
            // most that of the bits that must be one, so the bits above the
            // highest bit where those bounds differ are known.
            UnaryInstKind::Clz | UnaryInstKind::Ctz => {
                if !supports_known_bits(ty) {
                    return KnownBits::unknown(ty);
                }

                let width = type_bits(ty);
                let count = |bits: U256| {
                    let bits = bits & type_mask(ty);
                    if kind == UnaryInstKind::Clz {
                        bits.leading_zeros() as u16 - (256 - width)
                    } else {
                        (bits.trailing_zeros() as u16).min(width)
                    }
                };
                let min = count(!arg_known.known_zero);
                let max = count(arg_known.known_one);
                let known = !low_mask((u16::BITS - (min ^ max).leading_zeros()) as u16);
                let min = U256::from(min);
                KnownBits::normalized(ty, !min & known, min & known)
            }
            UnaryInstKind::Neg | UnaryInstKind::Snego => KnownBits::unknown(ty),
        }
    }

    fn cast_known_bits(
        &self,
        func: &Function,
        kind: CastInstKind,
        ty: Type,
        args: &[ValueId],
    ) -> KnownBits {
        let [arg] = args else {
            return KnownBits::unknown(ty);
        };
        let src_ty = self.value_ty(func, *arg);
        let src = self.known_of(func, *arg);
        match kind {
            CastInstKind::Zext => {
                let src_mask = type_mask(src_ty);
                let dst_mask = type_mask(ty);
                KnownBits::normalized(
                    ty,
                    (src.known_zero & src_mask) | (dst_mask & !src_mask),
                    src.known_one & src_mask,
                )
            }
            CastInstKind::Trunc | CastInstKind::TruncNuw => {
                KnownBits::normalized(ty, src.known_zero, src.known_one)
            }
            CastInstKind::Sext => {
                let src_mask = type_mask(src_ty);
                let dst_mask = type_mask(ty);
                let sign_mask = U256::one() << usize::from(type_bits(src_ty) - 1);
                let fill_mask = dst_mask & !src_mask;
                let mut known_zero = src.known_zero & src_mask;
                let mut known_one = src.known_one & src_mask;
                if src.all_zero_in(sign_mask) {
                    known_zero |= fill_mask;
                } else if src.all_one_in(sign_mask) {
                    known_one |= fill_mask;
                }
                KnownBits::normalized(ty, known_zero, known_one)
            }
            CastInstKind::Bitcast | CastInstKind::IntToPtr | CastInstKind::PtrToInt => {
                KnownBits::unknown(ty)
            }
        }
    }

    fn binary_known_bits(
        &self,
        func: &Function,
        kind: BinaryInstKind,
        ty: Type,
        args: &[ValueId],
    ) -> KnownBits {
        let [lhs, rhs] = args else {
            return KnownBits::unknown(ty);
        };
        let lhs_known = self.known_of(func, *lhs);
        let rhs_known = self.known_of(func, *rhs);

        match kind {
            BinaryInstKind::And => KnownBits::normalized(
                ty,
                lhs_known.known_zero | rhs_known.known_zero,
                lhs_known.known_one & rhs_known.known_one,
            ),
            BinaryInstKind::Or => KnownBits::normalized(
                ty,
                lhs_known.known_zero & rhs_known.known_zero,
                lhs_known.known_one | rhs_known.known_one,
            ),
            BinaryInstKind::Xor => KnownBits::normalized(
                ty,
                (lhs_known.known_zero & rhs_known.known_zero)
                    | (lhs_known.known_one & rhs_known.known_one),
                (lhs_known.known_zero & rhs_known.known_one)
                    | (lhs_known.known_one & rhs_known.known_zero),
            ),
            BinaryInstKind::Shl => self.shl_known_bits(func, ty, *lhs, rhs_known),
            BinaryInstKind::Shr => self.shr_known_bits(func, ty, *lhs, rhs_known),
            BinaryInstKind::Sar => self.sar_known_bits(func, ty, *lhs, rhs_known),
            BinaryInstKind::EvmByte => self.evm_byte_known_bits(func, ty, *lhs, rhs_known),
            BinaryInstKind::EvmSignExtend => {
                self.evm_signextend_known_bits(func, ty, *lhs, rhs_known)
            }
            BinaryInstKind::Eq
            | BinaryInstKind::Ne
            | BinaryInstKind::Lt
            | BinaryInstKind::Gt
            | BinaryInstKind::Slt
            | BinaryInstKind::Sgt
            | BinaryInstKind::Le
            | BinaryInstKind::Ge
            | BinaryInstKind::Sle
            | BinaryInstKind::Sge => self.compare_known_bits(func, kind, *lhs, *rhs),
            _ => KnownBits::unknown(ty),
        }
    }

    fn evm_byte_known_bits(
        &self,
        func: &Function,
        ty: Type,
        pos: ValueId,
        value: KnownBits,
    ) -> KnownBits {
        let Some(pos) = constant_shift(self.value_imm(func, pos)) else {
            return KnownBits::normalized(ty, !low_mask(8), U256::zero());
        };
        if pos >= U256::from(32u8) {
            return KnownBits::from_imm(Immediate::zero(ty));
        }

        let pos = pos.as_usize();
        let value_bytes = usize::from(type_bits(ty)).div_ceil(8);
        if pos < 32 - value_bytes {
            return KnownBits::from_imm(Immediate::zero(ty));
        }

        let shift = (31 - pos) * 8;
        let value_mask = type_mask(ty);
        let zero_padded = (value.known_zero & value_mask) | !value_mask;
        let one_in_ty = value.known_one & value_mask;
        let byte_mask = low_mask(8);
        KnownBits::normalized(
            ty,
            ((zero_padded >> shift) & byte_mask) | !byte_mask,
            (one_in_ty >> shift) & byte_mask,
        )
    }

    fn evm_signextend_known_bits(
        &self,
        func: &Function,
        ty: Type,
        byte: ValueId,
        value: KnownBits,
    ) -> KnownBits {
        let Some(byte) = constant_shift(self.value_imm(func, byte)) else {
            return KnownBits::unknown(ty);
        };
        if byte >= U256::from(32u8) {
            return KnownBits::normalized(ty, value.known_zero, value.known_one);
        }

        let width = type_bits(ty);
        let sign_width = ((byte.as_usize() + 1) * 8) as u16;
        if sign_width >= width {
            return KnownBits::normalized(ty, value.known_zero, value.known_one);
        }

        let low_mask = low_mask(sign_width);
        let high_mask = type_mask(ty) & !low_mask;
        let sign_mask = U256::one() << usize::from(sign_width - 1);
        let mut known_zero = value.known_zero & low_mask;
        let mut known_one = value.known_one & low_mask;
        if value.all_zero_in(sign_mask) {
            known_zero |= high_mask;
        } else if value.all_one_in(sign_mask) {
            known_one |= high_mask;
        }
        KnownBits::normalized(ty, known_zero, known_one)
    }

    fn shl_known_bits(
        &self,
        func: &Function,
        ty: Type,
        bits: ValueId,
        value: KnownBits,
    ) -> KnownBits {
        let Some(shift) = constant_shift(self.value_imm(func, bits)) else {
            return KnownBits::unknown(ty);
        };
        let width = U256::from(type_bits(ty));
        if shift >= width {
            return KnownBits::from_imm(Immediate::zero(ty));
        }

        let shift = shift.as_usize();
        KnownBits::normalized(
            ty,
            (value.known_zero << shift) | low_mask(shift as u16),
            value.known_one << shift,
        )
    }

    fn shr_known_bits(
        &self,
        func: &Function,
        ty: Type,
        bits: ValueId,
        value: KnownBits,
    ) -> KnownBits {
        let Some(shift) = constant_shift(self.value_imm(func, bits)) else {
            return KnownBits::unknown(ty);
        };
        let width_bits = type_bits(ty);
        if shift >= U256::from(width_bits) {
            return KnownBits::from_imm(Immediate::zero(ty));
        }

        let value_mask = type_mask(ty);
        let shift = shift.as_usize();
        let fill_mask = type_mask(ty) & !low_mask((usize::from(width_bits) - shift) as u16);
        KnownBits::normalized(
            ty,
            ((value.known_zero & value_mask) >> shift) | fill_mask,
            (value.known_one & value_mask) >> shift,
        )
    }

    fn sar_known_bits(
        &self,
        func: &Function,
        ty: Type,
        bits: ValueId,
        value: KnownBits,
    ) -> KnownBits {
        let Some(shift) = constant_shift(self.value_imm(func, bits)) else {
            return KnownBits::unknown(ty);
        };
        let width_bits = type_bits(ty);
        let sign_mask = U256::one() << usize::from(width_bits - 1);
        if shift >= U256::from(width_bits) {
            return if value.all_zero_in(sign_mask) {
                KnownBits::from_imm(Immediate::zero(ty))
            } else if value.all_one_in(sign_mask) {
                KnownBits::from_imm(Immediate::all_one(ty))
            } else {
                KnownBits::unknown(ty)
            };
        }

        let shift = shift.as_usize();
        let fill_mask = type_mask(ty) & !low_mask((usize::from(width_bits) - shift) as u16);
        let value_mask = type_mask(ty);
        let mut known_zero = (value.known_zero & value_mask) >> shift;
        let mut known_one = (value.known_one & value_mask) >> shift;
        if value.all_zero_in(sign_mask) {
            known_zero |= fill_mask;
        } else if value.all_one_in(sign_mask) {
            known_one |= fill_mask;
        }
        KnownBits::normalized(ty, known_zero, known_one)
    }

    fn compare_known_bits(
        &self,
        func: &Function,
        kind: BinaryInstKind,
        lhs: ValueId,
        rhs: ValueId,
    ) -> KnownBits {
        let ty = self.value_ty(func, lhs);
        if !supports_known_bits(ty) {
            return bool_shape();
        }

        let lhs_known = self.known_of(func, lhs);
        let rhs_known = self.known_of(func, rhs);
        let lhs_exact = lhs_known.exact_imm(ty);
        let rhs_exact = rhs_known.exact_imm(ty);

        if let (Some(lhs_imm), Some(rhs_imm)) = (lhs_exact, rhs_exact) {
            let value = match kind {
                BinaryInstKind::Eq => lhs_imm == rhs_imm,
                BinaryInstKind::Ne => lhs_imm != rhs_imm,
                BinaryInstKind::Lt => lhs_imm.lt(rhs_imm).as_i256().trunc_to_i1(),
                BinaryInstKind::Gt => lhs_imm.gt(rhs_imm).as_i256().trunc_to_i1(),
                BinaryInstKind::Slt => lhs_imm.slt(rhs_imm).as_i256().trunc_to_i1(),
                BinaryInstKind::Sgt => lhs_imm.sgt(rhs_imm).as_i256().trunc_to_i1(),
                BinaryInstKind::Le => lhs_imm.le(rhs_imm).as_i256().trunc_to_i1(),
                BinaryInstKind::Ge => lhs_imm.ge(rhs_imm).as_i256().trunc_to_i1(),
                BinaryInstKind::Sle => lhs_imm.sle(rhs_imm).as_i256().trunc_to_i1(),
                BinaryInstKind::Sge => lhs_imm.sge(rhs_imm).as_i256().trunc_to_i1(),
                _ => unreachable!("compare kind expected"),
            };
            return KnownBits::exact_bool(value);
        }

        if matches!(kind, BinaryInstKind::Eq | BinaryInstKind::Ne)
            && has_conflicting_known_bits(lhs_known, rhs_known, ty)
        {
            return KnownBits::exact_bool(matches!(kind, BinaryInstKind::Ne));
        }

        bool_shape()
    }
}

#[cfg(test)]
pub(crate) fn count_query_news_for_test<T>(f: impl FnOnce() -> T) -> (T, usize) {
    TEST_NEW_COUNTER.with(|counter| {
        assert!(
            counter.replace(Some(0)).is_none(),
            "known bits query counter is already active"
        );

        let result = catch_unwind(AssertUnwindSafe(f));
        let count = counter
            .replace(None)
            .expect("known bits query counter should stay active");

        match result {
            Ok(result) => (result, count),
            Err(payload) => resume_unwind(payload),
        }
    })
}

pub(crate) fn has_conflicting_known_bits(lhs: KnownBits, rhs: KnownBits, ty: Type) -> bool {
    supports_known_bits(ty)
        && ((lhs.known_zero & rhs.known_one) | (lhs.known_one & rhs.known_zero)) & type_mask(ty)
            != U256::zero()
}

pub(crate) fn supports_known_bits(ty: Type) -> bool {
    matches!(
        ty,
        Type::I1
            | Type::I8
            | Type::I16
            | Type::I32
            | Type::I64
            | Type::I128
            | Type::I256
            | Type::EnumTag(_)
    )
}

fn constant_shift(bits: Option<Immediate>) -> Option<U256> {
    Some(bits?.as_i256().to_u256())
}

pub(crate) fn type_bits(ty: Type) -> u16 {
    match ty {
        Type::I1 => 1,
        Type::I8 => 8,
        Type::I16 => 16,
        Type::I32 => 32,
        Type::I64 => 64,
        Type::I128 => 128,
        Type::I256 | Type::EnumTag(_) => 256,
        _ => panic!("non-integral type {ty:?} has no known-bit width"),
    }
}

pub(crate) fn type_mask(ty: Type) -> U256 {
    low_mask(type_bits(ty))
}

/// Reverses the order of the bytes in the low `ty` bits of `bits`.
pub(crate) fn bswap_bits(ty: Type, bits: U256) -> U256 {
    Immediate::from_i256(bits.into(), ty)
        .bswap()
        .as_i256()
        .to_u256()
        & type_mask(ty)
}

pub(crate) fn low_mask(bits: u16) -> U256 {
    match bits {
        0 => U256::zero(),
        256 => !U256::zero(),
        bits => (U256::one() << usize::from(bits)) - U256::one(),
    }
}

fn bool_shape() -> KnownBits {
    KnownBits::unknown(Type::I1)
}

#[cfg(test)]
mod tests {
    use smallvec::smallvec;
    use sonatina_ir::{
        Function, I256, Immediate, Type, U256,
        builder::test_util::*,
        inst::{
            InstClassKind,
            arith::{Sar, Shl, Shr},
            cast::{Sext, Trunc, Zext},
            control_flow::{Br, Jump, Phi, Return},
            evm::{EvmByte, EvmSignExtend},
            logic::{And, Clz, Ctz, Not, Or, Select, Xor},
        },
        isa::Isa,
    };
    use sonatina_parser::parse_module;

    use super::*;

    #[derive(Clone, Copy)]
    struct XorShift64(u64);

    impl XorShift64 {
        fn next(&mut self) -> u64 {
            let mut x = self.0;
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            self.0 = x;
            x
        }
    }

    #[test]
    fn constant_bits_round_trip_to_exact_immediate() {
        let bits = KnownBits::from_imm(Immediate::from_i256(I256::from(-1i8), Type::I8));
        assert!(bits.all_one_in(U256::from(0xffu16)));
        assert_eq!(
            bits.exact_imm(Type::I8),
            Some(Immediate::from_i256(I256::from(-1i8), Type::I8))
        );
    }

    #[test]
    fn select_knows_the_bits_its_values_share() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I1, Type::I64], Type::I64);
        let is = evm.inst_set();
        let block = builder.append_block();
        builder.switch_to_block(block);
        let [cond, arg] = [builder.args()[0], builder.args()[1]];
        let sixteen = builder.make_imm_value(Immediate::from_i256(I256::from(16u8), Type::I64));
        let forty_eight = builder.make_imm_value(Immediate::from_i256(I256::from(48u8), Type::I64));
        let with_bit = builder.insert_inst_with(|| Or::new(is, arg, sixteen), Type::I64);
        let chosen =
            builder.insert_inst_with(|| Select::new(is, cond, with_bit, forty_eight), Type::I64);
        builder.insert_inst_no_result_with(|| Return::new_single(is, chosen));
        builder.seal_all();
        builder.finish();

        let func = only_func(&mb);
        let known = KnownBitsQuery::new(&func).for_value(&func, chosen);
        assert!(known.all_one_in(U256::from(16u8)));
        assert!(!known.all_one_in(U256::from(32u8)));
    }

    #[test]
    fn logical_shr_marks_high_bits_zero() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I256], Type::I256);
        let is = evm.inst_set();
        let block = builder.append_block();
        builder.switch_to_block(block);
        let arg = builder.args()[0];
        let shift = builder.make_imm_value(Immediate::from_i256(I256::from(224u16), Type::I256));
        let shifted = builder.insert_inst_with(|| Shr::new(is, shift, arg), Type::I256);
        builder.insert_inst_no_result_with(|| Return::new_single(is, shifted));
        builder.seal_all();
        builder.finish();

        let func = only_func(&mb);
        let query = KnownBitsQuery::new(&func);
        let known = query.for_value(&func, shifted);
        assert!(query.fits_in_low_bits(&func, shifted, 32));
        assert!(known.all_zero_in(!low_mask(32)));
    }

    #[test]
    fn logical_shr_subword_only_sets_fill_bits_and_preserves_value_bits() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I32], Type::I32);
        let is = evm.inst_set();
        let block = builder.append_block();
        builder.switch_to_block(block);
        let arg = builder.args()[0];
        let shift = builder.make_imm_value(Immediate::from_i256(I256::from(8u8), Type::I32));
        let shifted = builder.insert_inst_with(|| Shr::new(is, shift, arg), Type::I32);
        builder.insert_inst_no_result_with(|| Return::new_single(is, shifted));
        builder.seal_all();
        builder.finish();

        let func = only_func(&mb);
        let query = KnownBitsQuery::new(&func);
        let known = query.for_value(&func, shifted);
        assert!(query.fits_in_low_bits(&func, shifted, 24));
        assert!(known.all_zero_in(type_mask(Type::I32) & !low_mask(24)));
        let boundary_bit = U256::one() << 23;
        assert!(!known.all_zero_in(boundary_bit));
        assert!(!known.all_one_in(boundary_bit));

        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[], Type::I32);
        let is = evm.inst_set();
        let block = builder.append_block();
        builder.switch_to_block(block);
        let pos =
            builder.make_imm_value(Immediate::from_i256(I256::from(0x7f00_0000u32), Type::I32));
        let neg =
            builder.make_imm_value(Immediate::from_i256(I256::from(-0x0080_0000i32), Type::I32));
        let shift = builder.make_imm_value(Immediate::from_i256(I256::from(8u8), Type::I32));
        let pos_shifted = builder.insert_inst_with(|| Shr::new(is, shift, pos), Type::I32);
        let neg_shifted = builder.insert_inst_with(|| Shr::new(is, shift, neg), Type::I32);
        let result = builder.insert_inst_with(|| Xor::new(is, pos_shifted, neg_shifted), Type::I32);
        builder.insert_inst_no_result_with(|| Return::new_single(is, result));
        builder.seal_all();
        builder.finish();

        let func = only_func(&mb);
        let query = KnownBitsQuery::new(&func);
        assert_eq!(
            query.for_value(&func, pos_shifted).exact_imm(Type::I32),
            Some(Immediate::from_i256(I256::from(0x007f_0000u32), Type::I32))
        );
        assert_eq!(
            query.for_value(&func, neg_shifted).exact_imm(Type::I32),
            Some(Immediate::from_i256(I256::from(0x00ff_8000u32), Type::I32))
        );
    }

    #[test]
    fn arithmetic_sar_only_sets_fill_bits_when_sign_known() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I256], Type::I256);
        let is = evm.inst_set();
        let block = builder.append_block();
        builder.switch_to_block(block);
        let arg = builder.args()[0];
        let shift = builder.make_imm_value(Immediate::from_i256(I256::from(224u16), Type::I256));
        let shifted = builder.insert_inst_with(|| Sar::new(is, shift, arg), Type::I256);
        builder.insert_inst_no_result_with(|| Return::new_single(is, shifted));
        builder.seal_all();
        builder.finish();

        let func = only_func(&mb);
        let query = KnownBitsQuery::new(&func);
        assert!(!query.for_value(&func, shifted).all_zero_in(!low_mask(32)));

        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[], Type::I256);
        let is = evm.inst_set();
        let block = builder.append_block();
        builder.switch_to_block(block);
        let value = builder.make_imm_value(Immediate::from_i256(I256::from(7u8), Type::I256));
        let shift = builder.make_imm_value(Immediate::from_i256(I256::from(224u16), Type::I256));
        let shifted = builder.insert_inst_with(|| Sar::new(is, shift, value), Type::I256);
        builder.insert_inst_no_result_with(|| Return::new_single(is, shifted));
        builder.seal_all();
        builder.finish();

        let func = only_func(&mb);
        let query = KnownBitsQuery::new(&func);
        assert!(query.for_value(&func, shifted).all_zero_in(!low_mask(32)));
    }

    #[test]
    fn arithmetic_sar_subword_only_sets_fill_bits_when_sign_known() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I32], Type::I32);
        let is = evm.inst_set();
        let block = builder.append_block();
        builder.switch_to_block(block);
        let arg = builder.args()[0];
        let shift = builder.make_imm_value(Immediate::from_i256(I256::from(8u8), Type::I32));
        let shifted = builder.insert_inst_with(|| Sar::new(is, shift, arg), Type::I32);
        builder.insert_inst_no_result_with(|| Return::new_single(is, shifted));
        builder.seal_all();
        builder.finish();

        let func = only_func(&mb);
        let query = KnownBitsQuery::new(&func);
        let known = query.for_value(&func, shifted);
        let sign_mask = U256::one() << 31;
        assert!(!known.all_zero_in(sign_mask));
        assert!(!known.all_one_in(sign_mask));

        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[], Type::I32);
        let is = evm.inst_set();
        let block = builder.append_block();
        builder.switch_to_block(block);
        let pos =
            builder.make_imm_value(Immediate::from_i256(I256::from(0x007f_0000u32), Type::I32));
        let neg =
            builder.make_imm_value(Immediate::from_i256(I256::from(-0x0080_0000i32), Type::I32));
        let shift = builder.make_imm_value(Immediate::from_i256(I256::from(8u8), Type::I32));
        let pos_shifted = builder.insert_inst_with(|| Sar::new(is, shift, pos), Type::I32);
        let neg_shifted = builder.insert_inst_with(|| Sar::new(is, shift, neg), Type::I32);
        let result = builder.insert_inst_with(|| Xor::new(is, pos_shifted, neg_shifted), Type::I32);
        builder.insert_inst_no_result_with(|| Return::new_single(is, result));
        builder.seal_all();
        builder.finish();

        let func = only_func(&mb);
        let query = KnownBitsQuery::new(&func);
        assert_eq!(
            query.for_value(&func, pos_shifted).exact_imm(Type::I32),
            Some(Immediate::from_i256(I256::from(0x0000_7f00u32), Type::I32))
        );
        assert_eq!(
            query.for_value(&func, neg_shifted).exact_imm(Type::I32),
            Some(Immediate::from_i256(I256::from(-0x0000_8000i32), Type::I32))
        );
    }

    #[test]
    fn bit_counts_lie_between_counts_of_possible_and_required_ones() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I256], Type::I256);
        let is = evm.inst_set();
        let block = builder.append_block();
        builder.switch_to_block(block);
        let arg = builder.args()[0];
        let [one, bit_200, low_byte, bit_7, eight, bit_9] = [
            U256::one(),
            U256::one() << 200,
            U256::from(0xffu8),
            U256::from(0x80u8),
            U256::from(8u8),
            U256::from(0x200u16),
        ]
        .map(|value| builder.make_imm_value(imm_i256(value)));
        let odd = builder.insert_inst_with(|| Or::new(is, arg, one), Type::I256);
        let high = builder.insert_inst_with(|| Or::new(is, arg, bit_200), Type::I256);
        let byte = builder.insert_inst_with(|| And::new(is, arg, low_byte), Type::I256);
        let top = builder.insert_inst_with(|| Or::new(is, byte, bit_7), Type::I256);
        let shifted = builder.insert_inst_with(|| Shl::new(is, eight, arg), Type::I256);
        let low = builder.insert_inst_with(|| Or::new(is, shifted, bit_9), Type::I256);
        // (input index, whether the count is leading)
        let shapes = [
            (0, true),
            (0, false),
            (1, true),
            (1, false),
            (2, true),
            (3, true),
            (4, false),
        ];
        let counts = shapes.map(|(input, leading)| {
            let value = [odd, high, byte, top, low][input];
            if leading {
                builder.insert_inst_with(|| Clz::new(is, value), Type::I256)
            } else {
                builder.insert_inst_with(|| Ctz::new(is, value), Type::I256)
            }
        });
        builder.insert_inst_no_result_with(|| Return::new_single(is, counts[0]));
        builder.seal_all();
        builder.finish();

        let func = only_func(&mb);
        let query = KnownBitsQuery::new(&func);
        let [
            clz_odd,
            ctz_odd,
            clz_high,
            ctz_high,
            clz_byte,
            clz_top,
            ctz_low,
        ] = counts;
        let exact = |value| query.for_value(&func, value).exact_imm(Type::I256);
        assert!(query.fits_in_low_bits(&func, clz_odd, 8));
        assert!(!query.fits_in_low_bits(&func, clz_odd, 7));
        assert_eq!(exact(ctz_odd), Some(imm_i256(U256::zero())));
        assert!(query.fits_in_low_bits(&func, clz_high, 6));
        assert!(query.fits_in_low_bits(&func, ctz_high, 8));
        assert!(query.fits_in_low_bits(&func, clz_byte, 9));
        assert!(!query.fits_in_low_bits(&func, clz_byte, 8));
        assert_eq!(exact(clz_top), Some(imm_i256(U256::from(248u8))));
        let ctz_low_known = query.for_value(&func, ctz_low);
        assert!(ctz_low_known.all_one_in(U256::from(8u8)));
        assert!(ctz_low_known.all_zero_in(!U256::from(9u8)));

        let mut rng = XorShift64(5);
        for _ in 0..256 {
            let arg_imm = imm_i256(next_u256(&mut rng));
            let byte_imm = arg_imm & imm_i256(U256::from(0xffu8));
            let inputs = [
                arg_imm | imm_i256(U256::one()),
                arg_imm | imm_i256(U256::one() << 200),
                byte_imm,
                byte_imm | imm_i256(U256::from(0x80u8)),
                (arg_imm << imm_i256(U256::from(8u8))) | imm_i256(U256::from(0x200u16)),
            ];
            for ((input, leading), count) in shapes.into_iter().zip(counts) {
                let input = inputs[input];
                let expected = if leading { input.clz() } else { input.ctz() };
                assert_sound(query.for_value(&func, count), Type::I256, expected);
            }
        }
    }

    #[test]
    fn subword_bit_counts_follow_type_width() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I8], Type::I8);
        let is = evm.inst_set();
        let block = builder.append_block();
        builder.switch_to_block(block);
        let arg = builder.args()[0];
        let one = builder.make_imm_value(Immediate::from_i256(I256::from(1u8), Type::I8));
        let zero = builder.make_imm_value(Immediate::zero(Type::I8));
        let odd = builder.insert_inst_with(|| Or::new(is, arg, one), Type::I8);
        let cleared = builder.insert_inst_with(|| And::new(is, arg, zero), Type::I8);
        let clz_odd = builder.insert_inst_with(|| Clz::new(is, odd), Type::I8);
        let ctz_zero = builder.insert_inst_with(|| Ctz::new(is, cleared), Type::I8);
        let clz_arg = builder.insert_inst_with(|| Clz::new(is, arg), Type::I8);
        builder.insert_inst_no_result_with(|| Return::new_single(is, clz_odd));
        builder.seal_all();
        builder.finish();

        let func = only_func(&mb);
        let query = KnownBitsQuery::new(&func);
        assert!(query.fits_in_low_bits(&func, clz_odd, 3));
        assert_eq!(
            query.for_value(&func, ctz_zero).exact_imm(Type::I8),
            Some(Immediate::from_i256(I256::from(8u8), Type::I8))
        );
        assert!(query.fits_in_low_bits(&func, clz_arg, 4));
        assert!(!query.fits_in_low_bits(&func, clz_arg, 3));
        for byte in 0..=u8::MAX {
            let arg_imm = Immediate::from_i256(I256::from(byte), Type::I8);
            let odd_imm = arg_imm | Immediate::from_i256(I256::from(1u8), Type::I8);
            assert_sound(query.for_value(&func, clz_odd), Type::I8, odd_imm.clz());
            assert_sound(query.for_value(&func, clz_arg), Type::I8, arg_imm.clz());
        }
    }

    #[test]
    fn evm_byte_has_zero_high_bits_for_dynamic_index_and_value() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I256, Type::I256], Type::I256);
        let is = evm.inst_set();
        let block = builder.append_block();
        builder.switch_to_block(block);
        let index = builder.args()[0];
        let word = builder.args()[1];
        let byte = builder.insert_inst_with(|| EvmByte::new(is, index, word), Type::I256);
        builder.insert_inst_no_result_with(|| Return::new_single(is, byte));
        builder.seal_all();
        builder.finish();

        let func = only_func(&mb);
        let query = KnownBitsQuery::new(&func);
        let known = query.for_value(&func, byte);
        assert_eq!(known.known_zero, !low_mask(8));
        assert_eq!(known.known_one, U256::zero());
    }

    #[test]
    fn evm_byte_propagates_known_bits_for_constant_index() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I256, Type::I16], Type::I256);
        let is = evm.inst_set();
        let block = builder.append_block();
        builder.switch_to_block(block);
        let word = builder.args()[0];
        let narrow = builder.args()[1];

        let mut nibble_mask = U256::zero();
        for _ in 0..18 {
            nibble_mask = (nibble_mask << 8) | U256::from(0x0fu8);
        }
        let mask_val = builder.make_imm_value(Immediate::from_i256(nibble_mask.into(), Type::I256));
        let masked = builder.insert_inst_with(|| And::new(is, word, mask_val), Type::I256);
        let set_bit = builder.make_imm_value(Immediate::from_i256(
            (U256::from(0x02u8) << 136).into(),
            Type::I256,
        ));
        let shaped = builder.insert_inst_with(|| Or::new(is, masked, set_bit), Type::I256);

        let pos14 = builder.make_imm_value(Immediate::from_i256(I256::from(14u8), Type::I256));
        let pos13 = builder.make_imm_value(Immediate::from_i256(I256::from(13u8), Type::I256));
        let pos32 = builder.make_imm_value(Immediate::from_i256(I256::from(32u8), Type::I256));
        let byte14 = builder.insert_inst_with(|| EvmByte::new(is, pos14, shaped), Type::I256);
        let byte13 = builder.insert_inst_with(|| EvmByte::new(is, pos13, shaped), Type::I256);
        let byte32 = builder.insert_inst_with(|| EvmByte::new(is, pos32, shaped), Type::I256);

        let pos29_i16 = builder.make_imm_value(Immediate::from_i256(I256::from(29u8), Type::I16));
        let pos30_i16 = builder.make_imm_value(Immediate::from_i256(I256::from(30u8), Type::I16));
        let narrow_mask =
            builder.make_imm_value(Immediate::from_i256(I256::from(0x0f0fu16), Type::I16));
        let narrow_masked =
            builder.insert_inst_with(|| And::new(is, narrow, narrow_mask), Type::I16);
        let narrow_oob =
            builder.insert_inst_with(|| EvmByte::new(is, pos29_i16, narrow_masked), Type::I16);
        let narrow_hi =
            builder.insert_inst_with(|| EvmByte::new(is, pos30_i16, narrow_masked), Type::I16);

        builder.insert_inst_no_result_with(|| Return::new_single(is, byte14));
        builder.seal_all();
        builder.finish();

        let func = only_func(&mb);
        let query = KnownBitsQuery::new(&func);

        let k14 = query.for_value(&func, byte14);
        assert_eq!(k14.known_zero, !low_mask(4));
        assert_eq!(k14.known_one, U256::from(0x02u8));
        assert_eq!(
            query.for_value(&func, byte13).exact_imm(Type::I256),
            Some(Immediate::zero(Type::I256))
        );
        assert_eq!(
            query.for_value(&func, byte32).exact_imm(Type::I256),
            Some(Immediate::zero(Type::I256))
        );
        assert_eq!(
            query.for_value(&func, narrow_oob).exact_imm(Type::I16),
            Some(Immediate::zero(Type::I16))
        );
        let k_narrow_hi = query.for_value(&func, narrow_hi);
        assert_eq!(k_narrow_hi.known_zero, !low_mask(4));
        assert_eq!(k_narrow_hi.known_one, U256::zero());
    }

    #[test]
    fn evm_signextend_sets_fill_bits_when_sign_known() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I256], Type::I256);
        let is = evm.inst_set();
        let block = builder.append_block();
        builder.switch_to_block(block);
        let arg = builder.args()[0];
        let low7 = builder.make_imm_value(Immediate::from_i256(I256::from(0x7fu8), Type::I256));
        let masked = builder.insert_inst_with(|| And::new(is, arg, low7), Type::I256);
        let byte = builder.make_imm_value(Immediate::zero(Type::I256));
        let extended =
            builder.insert_inst_with(|| EvmSignExtend::new(is, byte, masked), Type::I256);
        builder.insert_inst_no_result_with(|| Return::new_single(is, extended));
        builder.seal_all();
        builder.finish();

        let func = only_func(&mb);
        let query = KnownBitsQuery::new(&func);
        assert!(
            query
                .for_value(&func, extended)
                .all_zero_in(type_mask(Type::I256) & !low_mask(7))
        );

        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I256], Type::I256);
        let is = evm.inst_set();
        let block = builder.append_block();
        builder.switch_to_block(block);
        let arg = builder.args()[0];
        let low7 = builder.make_imm_value(Immediate::from_i256(I256::from(0x7fu8), Type::I256));
        let masked = builder.insert_inst_with(|| And::new(is, arg, low7), Type::I256);
        let sign = builder.make_imm_value(Immediate::from_i256(I256::from(0x80u8), Type::I256));
        let signed = builder.insert_inst_with(|| Or::new(is, masked, sign), Type::I256);
        let byte = builder.make_imm_value(Immediate::zero(Type::I256));
        let extended =
            builder.insert_inst_with(|| EvmSignExtend::new(is, byte, signed), Type::I256);
        builder.insert_inst_no_result_with(|| Return::new_single(is, extended));
        builder.seal_all();
        builder.finish();

        let func = only_func(&mb);
        let query = KnownBitsQuery::new(&func);
        assert!(
            query
                .for_value(&func, extended)
                .all_one_in(type_mask(Type::I256) & !low_mask(7))
        );
    }

    #[test]
    fn subword_right_shift_overshifts_follow_type_width() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I32], Type::I32);
        let is = evm.inst_set();
        let block = builder.append_block();
        builder.switch_to_block(block);
        let arg = builder.args()[0];
        let shift = builder.make_imm_value(Immediate::from_i256(I256::from(40u8), Type::I32));
        let shr = builder.insert_inst_with(|| Shr::new(is, shift, arg), Type::I32);
        let sar = builder.insert_inst_with(|| Sar::new(is, shift, arg), Type::I32);
        let result = builder.insert_inst_with(|| Xor::new(is, shr, sar), Type::I32);
        builder.insert_inst_no_result_with(|| Return::new_single(is, result));
        builder.seal_all();
        builder.finish();

        let func = only_func(&mb);
        let query = KnownBitsQuery::new(&func);
        assert_eq!(
            query.for_value(&func, shr).exact_imm(Type::I32),
            Some(Immediate::zero(Type::I32))
        );
        let sar_known = query.for_value(&func, sar);
        let sign_mask = U256::one() << 31;
        assert_eq!(sar_known.exact_imm(Type::I32), None);
        assert!(!sar_known.all_zero_in(sign_mask));
        assert!(!sar_known.all_one_in(sign_mask));

        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[], Type::I32);
        let is = evm.inst_set();
        let block = builder.append_block();
        builder.switch_to_block(block);
        let pos =
            builder.make_imm_value(Immediate::from_i256(I256::from(0x007f_0000u32), Type::I32));
        let neg = builder.make_imm_value(Immediate::from_i256(I256::from(-1i32), Type::I32));
        let shift = builder.make_imm_value(Immediate::from_i256(I256::from(40u8), Type::I32));
        let pos_shr = builder.insert_inst_with(|| Shr::new(is, shift, pos), Type::I32);
        let neg_shr = builder.insert_inst_with(|| Shr::new(is, shift, neg), Type::I32);
        let pos_sar = builder.insert_inst_with(|| Sar::new(is, shift, pos), Type::I32);
        let neg_sar = builder.insert_inst_with(|| Sar::new(is, shift, neg), Type::I32);
        let xor0 = builder.insert_inst_with(|| Xor::new(is, pos_shr, neg_sar), Type::I32);
        let xor1 = builder.insert_inst_with(|| Xor::new(is, xor0, neg_shr), Type::I32);
        let result = builder.insert_inst_with(|| Xor::new(is, xor1, pos_sar), Type::I32);
        builder.insert_inst_no_result_with(|| Return::new_single(is, result));
        builder.seal_all();
        builder.finish();

        let func = only_func(&mb);
        let query = KnownBitsQuery::new(&func);
        assert_eq!(
            query.for_value(&func, pos_shr).exact_imm(Type::I32),
            Some(Immediate::zero(Type::I32))
        );
        assert_eq!(
            query.for_value(&func, neg_shr).exact_imm(Type::I32),
            Some(Immediate::zero(Type::I32))
        );
        assert_eq!(
            query.for_value(&func, pos_sar).exact_imm(Type::I32),
            Some(Immediate::zero(Type::I32))
        );
        assert_eq!(
            query.for_value(&func, neg_sar).exact_imm(Type::I32),
            Some(Immediate::all_one(Type::I32))
        );
    }

    #[test]
    fn narrow_arithmetic_sar_handles_negative_positive_and_unknown_signs() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[], Type::I8);
        let is = evm.inst_set();
        let block = builder.append_block();
        builder.switch_to_block(block);
        let neg = builder.make_imm_value(Immediate::from_i256(I256::from(-16i8), Type::I8));
        let shift = builder.make_imm_value(Immediate::from_i256(I256::from(2u8), Type::I8));
        let shifted = builder.insert_inst_with(|| Sar::new(is, shift, neg), Type::I8);
        builder.insert_inst_no_result_with(|| Return::new_single(is, shifted));
        builder.seal_all();
        builder.finish();

        let func = only_func(&mb);
        let query = KnownBitsQuery::new(&func);
        assert_eq!(
            query.for_value(&func, shifted).exact_imm(Type::I8),
            Some(Immediate::from_i256(I256::from(-4i8), Type::I8))
        );

        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[], Type::I8);
        let is = evm.inst_set();
        let block = builder.append_block();
        builder.switch_to_block(block);
        let pos = builder.make_imm_value(Immediate::from_i256(I256::from(16i8), Type::I8));
        let shift = builder.make_imm_value(Immediate::from_i256(I256::from(2u8), Type::I8));
        let shifted = builder.insert_inst_with(|| Sar::new(is, shift, pos), Type::I8);
        builder.insert_inst_no_result_with(|| Return::new_single(is, shifted));
        builder.seal_all();
        builder.finish();

        let func = only_func(&mb);
        let query = KnownBitsQuery::new(&func);
        assert_eq!(
            query.for_value(&func, shifted).exact_imm(Type::I8),
            Some(Immediate::from_i256(I256::from(4i8), Type::I8))
        );

        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I8], Type::I8);
        let is = evm.inst_set();
        let block = builder.append_block();
        builder.switch_to_block(block);
        let arg = builder.args()[0];
        let shift = builder.make_imm_value(Immediate::from_i256(I256::from(2u8), Type::I8));
        let shifted = builder.insert_inst_with(|| Sar::new(is, shift, arg), Type::I8);
        builder.insert_inst_no_result_with(|| Return::new_single(is, shifted));
        builder.seal_all();
        builder.finish();

        let func = only_func(&mb);
        let query = KnownBitsQuery::new(&func);
        let known = query.for_value(&func, shifted);
        assert_eq!(known.known_zero & U256::from(0xc0u8), U256::zero());
        assert_eq!(known.known_one & U256::from(0xc0u8), U256::zero());
    }

    #[test]
    fn phi_meet_intersects_incoming_known_bits() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I1], Type::I8);
        let is = evm.inst_set();
        let entry = builder.append_block();
        let left = builder.append_block();
        let right = builder.append_block();
        let join = builder.append_block();

        builder.switch_to_block(entry);
        let cond = builder.args()[0];
        builder.insert_inst_no_result_with(|| Br::new(is, cond, left, right));

        builder.switch_to_block(left);
        let lhs = builder.make_imm_value(Immediate::from_i256(I256::from(0x10u8), Type::I8));
        builder.insert_inst_no_result_with(|| Jump::new(is, join));

        builder.switch_to_block(right);
        let rhs = builder.make_imm_value(Immediate::from_i256(I256::from(0x30u8), Type::I8));
        builder.insert_inst_no_result_with(|| Jump::new(is, join));

        builder.switch_to_block(join);
        let phi = builder.insert_inst_with(
            || Phi::new(is, smallvec![(lhs, left), (rhs, right)]),
            Type::I8,
        );
        builder.insert_inst_no_result_with(|| Return::new_single(is, phi));

        builder.seal_all();
        builder.finish();

        let func = only_func(&mb);
        let query = KnownBitsQuery::new(&func);
        let known = query.for_value(&func, phi);
        assert_eq!(known.known_one & U256::from(0xffu16), U256::from(0x10u8));
        assert_eq!(known.known_zero & U256::from(0xffu16), U256::from(0xcfu8));
    }

    #[test]
    fn loop_phi_reaches_fixpoint() {
        let parsed = parse_module(
            r#"
target = "evm-ethereum-london"

func public %f(v0.i1) -> i8 {
block0:
    jump block1;

block1:
    v1.i8 = phi (254.i8 block0) (v2 block2);
    br v0 block2 block3;

block2:
    v2.i8 = and v1 254.i8;
    jump block1;

block3:
    return v1;
}
"#,
        )
        .expect("module parses");
        let func = parsed
            .module
            .func_store
            .view(parsed.module.funcs()[0], |func| func.clone());
        let phi = find_inst_result_by_kind(&func, InstClassKind::Phi);
        let query = KnownBitsQuery::new(&func);
        assert!(query.for_value(&func, phi).all_zero_in(U256::one()));
    }

    #[test]
    fn const_load_static_path_reports_exact_bits() {
        let parsed = parse_module(
            r#"
target = "evm-ethereum-london"

global private const [i8; 4] $arr = [3, 5, 9, 12];

func public %f() -> i8 {
block0:
    v0.constref<[i8; 4]> = const.ref $arr;
    v1.constref<i8> = const.index v0 2.i8;
    v2.i8 = const.load v1;
    return v2;
}
"#,
        )
        .expect("module parses");
        let func = parsed
            .module
            .func_store
            .view(parsed.module.funcs()[0], |func| func.clone());
        let load = find_const_load_result(&func);
        let query = KnownBitsQuery::new(&func);

        assert_eq!(
            query.for_value(&func, load).exact_imm(Type::I8),
            Some(Immediate::from_i256(I256::from(9u8), Type::I8))
        );
    }

    #[test]
    fn const_load_dynamic_domain_meets_element_bits() {
        let parsed = parse_module(
            r#"
target = "evm-ethereum-london"

global private const [i8; 4] $arr = [0, 2, 4, 6];

func public %f(v0.i256) -> i8 {
block0:
    v1.constref<[i8; 4]> = const.ref $arr;
    v2.constref<i8> = const.index v1 v0;
    v3.i8 = const.load v2;
    return v3;
}
"#,
        )
        .expect("module parses");
        let func = parsed
            .module
            .func_store
            .view(parsed.module.funcs()[0], |func| func.clone());
        let load = find_const_load_result(&func);
        let query = KnownBitsQuery::new(&func);
        let known = query.for_value(&func, load);

        assert!(known.all_zero_in(U256::one()));
        assert_eq!(known.exact_imm(Type::I8), None);
    }

    #[test]
    fn cast_rules_handle_zext_trunc_and_sext() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[], Type::I16);
        let is = evm.inst_set();
        let block = builder.append_block();
        builder.switch_to_block(block);
        let neg_one_i8 = builder.make_imm_value(Immediate::from_i256(I256::from(-1i8), Type::I8));
        let wide = builder.insert_inst_with(|| Zext::new(is, neg_one_i8, Type::I16), Type::I16);
        let narrowed = builder.insert_inst_with(|| Trunc::new(is, wide, Type::I8), Type::I8);
        let signed = builder.insert_inst_with(|| Sext::new(is, narrowed, Type::I16), Type::I16);
        builder.insert_inst_no_result_with(|| Return::new_single(is, signed));
        builder.seal_all();
        builder.finish();

        let func = only_func(&mb);
        let query = KnownBitsQuery::new(&func);
        assert_eq!(
            query.for_value(&func, wide).exact_imm(Type::I16),
            Some(Immediate::from_i256(I256::from(0x00ffu16), Type::I16))
        );
        assert_eq!(
            query.for_value(&func, narrowed).exact_imm(Type::I8),
            Some(Immediate::from_i256(I256::from(-1i8), Type::I8))
        );
        assert_eq!(
            query.for_value(&func, signed).exact_imm(Type::I16),
            Some(Immediate::from_i256(I256::from(-1i16), Type::I16))
        );
    }

    #[test]
    fn helper_queries_report_zero_nonzero_and_conflicts() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I8], Type::I1);
        let is = evm.inst_set();
        let block = builder.append_block();
        builder.switch_to_block(block);
        let arg = builder.args()[0];
        let mask = builder.make_imm_value(Immediate::from_i256(I256::from(0x7fu8), Type::I8));
        let forced_mask =
            builder.make_imm_value(Immediate::from_i256(I256::from(0x80u8), Type::I8));
        let masked = builder.insert_inst_with(|| And::new(is, arg, mask), Type::I8);
        let forced = builder.insert_inst_with(|| Or::new(is, masked, forced_mask), Type::I8);
        let zero = builder.make_imm_value(Immediate::zero(Type::I8));
        let cmp = builder.insert_inst_with(|| Not::new(is, zero), Type::I8);
        builder.insert_inst_no_result_with(|| Return::new_single(is, cmp));
        builder.seal_all();
        builder.finish();

        let func = only_func(&mb);
        let query = KnownBitsQuery::new(&func);
        assert!(!query.is_known_zero(&func, masked));
        assert!(query.is_known_nonzero(&func, forced));
        assert!(query.has_conflicting_known_bits(&func, masked, forced));
        assert!(query.fits_in_low_bits(&func, masked, 7));
    }

    #[test]
    fn unsupported_phi_result_stays_unknown() {
        let mb = test_module_builder();
        let ptr_ty = mb.ptr_type(Type::I8);
        let (evm, mut builder) = test_func_builder(&mb, &[ptr_ty, Type::I1], Type::Unit);
        let is = evm.inst_set();
        let entry = builder.append_block();
        let left = builder.append_block();
        let right = builder.append_block();
        let join = builder.append_block();

        builder.switch_to_block(entry);
        let ptr = builder.args()[0];
        let cond = builder.args()[1];
        builder.insert_inst_no_result_with(|| Br::new(is, cond, left, right));

        builder.switch_to_block(left);
        builder.insert_inst_no_result_with(|| Jump::new(is, join));

        builder.switch_to_block(right);
        let null_ptr = builder.make_zero_value(ptr_ty);
        builder.insert_inst_no_result_with(|| Jump::new(is, join));

        builder.switch_to_block(join);
        let phi = builder.insert_inst_with(
            || Phi::new(is, smallvec![(ptr, left), (null_ptr, right)]),
            ptr_ty,
        );
        builder.insert_inst_no_result_with(|| Return::new_unit(is));
        builder.seal_all();
        builder.finish();

        let func = only_func(&mb);
        assert_eq!(
            KnownBitsQuery::new(&func).for_value(&func, phi),
            KnownBits::default()
        );
    }

    #[test]
    fn randomized_soundness_for_bitwise_and_shift_rules() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I256], Type::I256);
        let is = evm.inst_set();
        let block = builder.append_block();
        builder.switch_to_block(block);
        let arg = builder.args()[0];
        let shift = builder.make_imm_value(Immediate::from_i256(I256::from(224u16), Type::I256));
        let shr = builder.insert_inst_with(|| Shr::new(is, shift, arg), Type::I256);
        let mask = builder.make_imm_value(Immediate::from_i256(I256::from(0x55u8), Type::I256));
        let forced_mask =
            builder.make_imm_value(Immediate::from_i256(I256::from(0x80u8), Type::I256));
        let xor_mask = builder.make_imm_value(Immediate::from_i256(I256::from(0xffu8), Type::I256));
        let and = builder.insert_inst_with(|| And::new(is, arg, mask), Type::I256);
        let or = builder.insert_inst_with(|| Or::new(is, and, forced_mask), Type::I256);
        let xor = builder.insert_inst_with(|| Xor::new(is, and, xor_mask), Type::I256);
        builder.insert_inst_no_result_with(|| Return::new_single(is, xor));
        builder.seal_all();
        builder.finish();

        let func = only_func(&mb);
        let query = KnownBitsQuery::new(&func);
        let shr_known = query.for_value(&func, shr);
        let and_known = query.for_value(&func, and);
        let or_known = query.for_value(&func, or);
        let xor_known = query.for_value(&func, xor);
        let mut rng = XorShift64(1);
        for _ in 0..256 {
            let arg_imm = imm_i256(next_u256(&mut rng));
            assert_sound(
                shr_known,
                Type::I256,
                arg_imm >> imm_i256(U256::from(224u16)),
            );
            assert_sound(
                and_known,
                Type::I256,
                arg_imm & imm_i256(U256::from(0x55u8)),
            );
            let masked = arg_imm & imm_i256(U256::from(0x55u8));
            assert_sound(or_known, Type::I256, masked | imm_i256(U256::from(0x80u8)));
            assert_sound(xor_known, Type::I256, masked ^ imm_i256(U256::from(0xffu8)));
        }
    }

    #[test]
    fn randomized_soundness_for_subword_shift_rules() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I32], Type::I32);
        let is = evm.inst_set();
        let block = builder.append_block();
        builder.switch_to_block(block);
        let arg = builder.args()[0];
        let shift = builder.make_imm_value(Immediate::from_i256(I256::from(8u8), Type::I32));
        let shr = builder.insert_inst_with(|| Shr::new(is, shift, arg), Type::I32);
        let sar = builder.insert_inst_with(|| Sar::new(is, shift, arg), Type::I32);
        let result = builder.insert_inst_with(|| Xor::new(is, shr, sar), Type::I32);
        builder.insert_inst_no_result_with(|| Return::new_single(is, result));
        builder.seal_all();
        builder.finish();

        let func = only_func(&mb);
        let query = KnownBitsQuery::new(&func);
        let shr_known = query.for_value(&func, shr);
        let sar_known = query.for_value(&func, sar);
        let shift_imm = Immediate::from_i256(I256::from(8u8), Type::I32);
        let mut rng = XorShift64(17);
        for _ in 0..256 {
            let arg_imm = Immediate::from_i256(I256::from(next_u256(&mut rng)), Type::I32);
            assert_sound(shr_known, Type::I32, arg_imm >> shift_imm);
            assert_sound(sar_known, Type::I32, arg_imm.ashr(shift_imm));
        }
    }

    #[test]
    fn randomized_soundness_for_cast_and_iszero_rules() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I8], Type::I1);
        let is = evm.inst_set();
        let block = builder.append_block();
        builder.switch_to_block(block);
        let arg = builder.args()[0];
        let zext = builder.insert_inst_with(|| Zext::new(is, arg, Type::I16), Type::I16);
        let trunc = builder.insert_inst_with(|| Trunc::new(is, zext, Type::I8), Type::I8);
        let sext = builder.insert_inst_with(|| Sext::new(is, trunc, Type::I16), Type::I16);
        let one = builder.make_imm_value(Immediate::from_i256(I256::from(1u8), Type::I8));
        let forced_nonzero = builder.insert_inst_with(|| Or::new(is, trunc, one), Type::I8);
        let iszero = builder.insert_inst_with(
            || sonatina_ir::inst::cmp::IsZero::new(is, forced_nonzero),
            Type::I1,
        );
        builder.insert_inst_no_result_with(|| Return::new_single(is, iszero));
        builder.seal_all();
        builder.finish();

        let func = only_func(&mb);
        let query = KnownBitsQuery::new(&func);
        let zext_known = query.for_value(&func, zext);
        let trunc_known = query.for_value(&func, trunc);
        let sext_known = query.for_value(&func, sext);
        let iszero_known = query.for_value(&func, iszero);
        let mut rng = XorShift64(9);
        for _ in 0..256 {
            let arg_imm = Immediate::from_i256(I256::from(next_u256(&mut rng)), Type::I8);
            let zext_imm = arg_imm.zext(Type::I16);
            let trunc_imm = zext_imm.trunc(Type::I8);
            let sext_imm = trunc_imm.sext(Type::I16);
            assert_sound(zext_known, Type::I16, zext_imm);
            assert_sound(trunc_known, Type::I8, trunc_imm);
            assert_sound(sext_known, Type::I16, sext_imm);
            assert_sound(iszero_known, Type::I1, Immediate::I1(false));
        }
    }

    fn only_func(mb: &sonatina_ir::builder::ModuleBuilder) -> Function {
        let func_ref = mb.func_store.funcs()[0];
        mb.func_store.view(func_ref, |func| func.clone())
    }

    fn find_inst_result_by_kind(func: &Function, kind: InstClassKind) -> ValueId {
        for block in func.layout.iter_block() {
            for inst in func.layout.iter_inst(block) {
                if func.dfg.inst(inst).kind() == kind {
                    return func.dfg.inst_result(inst).expect("result");
                }
            }
        }
        panic!("missing instruction kind {kind:?}");
    }

    fn find_const_load_result(func: &Function) -> ValueId {
        for block in func.layout.iter_block() {
            for inst in func.layout.iter_inst(block) {
                if func.dfg.downcast::<&data::ConstLoad>(inst).is_some() {
                    return func.dfg.inst_result(inst).expect("result");
                }
            }
        }
        panic!("missing const.load");
    }

    fn next_u256(rng: &mut XorShift64) -> U256 {
        let mut value = U256::zero();
        for shift in [0usize, 64, 128, 192] {
            value |= U256::from(rng.next()) << shift;
        }
        value
    }

    fn imm_i256(value: U256) -> Immediate {
        Immediate::from_i256(I256::from(value), Type::I256)
    }

    fn assert_sound(known: KnownBits, ty: Type, concrete: Immediate) {
        let mask = type_mask(ty);
        let value = concrete.as_i256().to_u256() & mask;
        assert_eq!(value & known.known_one, known.known_one & mask);
        assert_eq!((!value) & known.known_zero & mask, known.known_zero & mask);
    }
}
