use std::cmp::Ordering;

use smallvec::{SmallVec, smallvec};
use sonatina_ir::{I256, Immediate, U256};

use super::RunsTarget;

use super::ImmediateMaterializationMode;

// Shifted materialization saves deploy bytes but pays an extra runtime SHL.
// Require a clear win so this only fires for large left-aligned constants.
const SHIFTED_IMMEDIATE_MIN_BYTE_SAVINGS: u32 = 8;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ImmediateMaterializationCost {
    pub(crate) gas: u32,
    pub(crate) bytes: u32,
}

impl ImmediateMaterializationCost {
    fn add(self, rhs: Self) -> Self {
        Self {
            gas: self.gas + rhs.gas,
            bytes: self.bytes + rhs.bytes,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum ImmediateMaterializationPlan {
    Plain(SmallVec<[u8; 8]>),
    SignExtend(SmallVec<[u8; 8]>),
    Not(SmallVec<[u8; 8]>),
    LowMask {
        shift: SmallVec<[u8; 4]>,
    },
    Shl {
        value: SmallVec<[u8; 8]>,
        shift: SmallVec<[u8; 4]>,
    },
}

impl ImmediateMaterializationPlan {
    pub(crate) fn cost(&self) -> ImmediateMaterializationCost {
        match self {
            Self::Plain(bytes) => push_cost(bytes),
            Self::SignExtend(bytes) => push_cost(bytes)
                .add(push_cost(&u32_to_be((bytes.len() - 1) as u32)))
                .add(ImmediateMaterializationCost { gas: 5, bytes: 1 }),
            Self::Not(bytes) => {
                push_cost(bytes).add(ImmediateMaterializationCost { gas: 3, bytes: 1 })
            }
            Self::LowMask { shift } => push_cost(&[0])
                .add(ImmediateMaterializationCost { gas: 3, bytes: 1 })
                .add(push_cost(shift))
                .add(ImmediateMaterializationCost { gas: 3, bytes: 1 }),
            Self::Shl { value, shift } => push_cost(value)
                .add(push_cost(shift))
                .add(ImmediateMaterializationCost { gas: 3, bytes: 1 }),
        }
    }

    pub(crate) fn byte_len(&self) -> usize {
        self.cost().bytes as usize
    }
}

pub(crate) fn immediate_materialization_plan(imm: Immediate) -> ImmediateMaterializationPlan {
    let baseline = baseline_materialization_plan(imm);
    low_mask_materialization_plan(imm.as_i256(), &baseline)
        .or_else(|| shifted_materialization_plan(imm.as_i256(), &baseline))
        .unwrap_or(baseline)
}

pub(crate) fn immediate_materialization_plan_for_mode(
    imm: Immediate,
    mode: ImmediateMaterializationMode,
) -> ImmediateMaterializationPlan {
    if mode == ImmediateMaterializationMode::Gas {
        return plain_materialization_plan(imm);
    }
    immediate_materialization_plan(imm)
}

fn plain_materialization_plan(imm: Immediate) -> ImmediateMaterializationPlan {
    match imm {
        Immediate::I1(v) => ImmediateMaterializationPlan::Plain(smallvec![v as u8]),
        _ => ImmediateMaterializationPlan::Plain(u256_to_be(&imm.as_i256().to_u256())),
    }
}

pub(crate) fn immediate_materialization_cost_i256_for_mode(
    value: I256,
    mode: ImmediateMaterializationMode,
) -> ImmediateMaterializationCost {
    if mode == ImmediateMaterializationMode::Gas {
        return push_cost(&u256_to_be(&value.to_u256()));
    }
    immediate_materialization_plan_i256(value).cost()
}

#[cfg(test)]
pub(crate) fn immediate_materialization_code_len(imm: Immediate) -> usize {
    immediate_materialization_code_len_for_mode(imm, ImmediateMaterializationMode::Balanced)
}

pub(crate) fn immediate_materialization_code_len_for_mode(
    imm: Immediate,
    mode: ImmediateMaterializationMode,
) -> usize {
    immediate_materialization_plan_for_mode(imm, mode).byte_len()
}

fn zero_extend_immediate_to_i256(imm: Immediate) -> I256 {
    let bits: usize = match imm {
        Immediate::I1(_) => 1,
        Immediate::I8(_) => 8,
        Immediate::I16(_) => 16,
        Immediate::I32(_) => 32,
        Immediate::I64(_) => 64,
        Immediate::I128(_) => 128,
        Immediate::I256(_) | Immediate::EnumTag { .. } => 256,
        Immediate::F32(_) | Immediate::F64(_) => panic!("float immediate is unsupported on EVM"),
    };
    if bits < 256 {
        I256::from_u256(imm.as_i256().to_u256() & ((U256::one() << bits) - U256::one()))
    } else {
        imm.as_i256()
    }
}

/// Selects the lowest lifecycle-cost EVM immediate materialization plan for
/// `imm` under `runs`, evaluating `Plain`, `Not`, `SignExtend`, `LowMask`, and
/// `Shl` candidates directly via [`RunsTarget::compare_cost`].
///
/// Narrow immediates (`i1`..`i128`) are zero-extended to 256 bits to match
/// EVM machine lowering (`lower_immediate`).
pub(crate) fn immediate_materialization_plan_for_runs(
    imm: Immediate,
    runs: RunsTarget,
) -> ImmediateMaterializationPlan {
    immediate_materialization_plan_i256_for_runs(zero_extend_immediate_to_i256(imm), runs)
}

pub(crate) fn immediate_materialization_cost_i256_for_runs(
    value: I256,
    runs: RunsTarget,
) -> ImmediateMaterializationCost {
    immediate_materialization_plan_i256_for_runs(value, runs).cost()
}

fn immediate_materialization_plan_i256_for_runs(
    value: I256,
    runs: RunsTarget,
) -> ImmediateMaterializationPlan {
    let word = value.to_u256();
    if word.is_zero() {
        return ImmediateMaterializationPlan::Plain(smallvec![0]);
    }

    let mut best = ImmediateMaterializationPlan::Plain(u256_to_be(&word));
    let mut best_cost = best.cost();
    let mut consider = |candidate: ImmediateMaterializationPlan| {
        let cand_cost = candidate.cost();
        if runs.compare_cost(
            (cand_cost.gas, cand_cost.bytes),
            (best_cost.gas, best_cost.bytes),
        ) == Ordering::Less
        {
            best = candidate;
            best_cost = cand_cost;
        }
    };

    if value.is_negative() {
        let not_bytes = u256_to_be(&!word);
        consider(ImmediateMaterializationPlan::Not(not_bytes));

        let signed_bytes = shrink_bytes(&word.to_big_endian());
        if signed_bytes.len() < 32 {
            consider(ImmediateMaterializationPlan::SignExtend(signed_bytes));
        }
    }

    if let Some(width) = low_mask_bit_width(word)
        && width > 0
        && width < 256
    {
        consider(ImmediateMaterializationPlan::LowMask {
            shift: u32_to_be(256 - width),
        });
    }

    let shift_bits = trailing_zero_bits(word);
    if shift_bits > 0 {
        let base = word >> shift_bits as usize;
        debug_assert!(!base.is_zero());
        consider(ImmediateMaterializationPlan::Shl {
            value: u256_to_be(&base),
            shift: u32_to_be(shift_bits),
        });
    }

    best
}

fn immediate_materialization_plan_i256(value: I256) -> ImmediateMaterializationPlan {
    let baseline = baseline_i256_materialization_plan(value);
    low_mask_materialization_plan(value, &baseline)
        .or_else(|| shifted_materialization_plan(value, &baseline))
        .unwrap_or(baseline)
}

fn baseline_materialization_plan(imm: Immediate) -> ImmediateMaterializationPlan {
    if imm.is_zero() {
        return ImmediateMaterializationPlan::Plain(smallvec![0]);
    }

    let bytes = immediate_bytes(imm);
    if let Some(bytes) = compact_not_push_bytes(imm, &bytes) {
        return ImmediateMaterializationPlan::Not(bytes);
    }
    if imm.is_negative() && bytes.len() < 30 {
        ImmediateMaterializationPlan::SignExtend(bytes)
    } else if imm.is_negative() {
        ImmediateMaterializationPlan::Plain(u256_to_be(&imm.as_i256().to_u256()))
    } else {
        ImmediateMaterializationPlan::Plain(bytes)
    }
}

fn baseline_i256_materialization_plan(value: I256) -> ImmediateMaterializationPlan {
    if value.is_zero() {
        return ImmediateMaterializationPlan::Plain(smallvec![0]);
    }

    let bytes = shrink_bytes(&value.to_u256().to_big_endian());
    if let Some(bytes) = compact_not_i256_bytes(value, &bytes) {
        return ImmediateMaterializationPlan::Not(bytes);
    }
    if value.is_negative() && bytes.len() < 30 {
        ImmediateMaterializationPlan::SignExtend(bytes)
    } else if value.is_negative() {
        ImmediateMaterializationPlan::Plain(u256_to_be(&value.to_u256()))
    } else {
        ImmediateMaterializationPlan::Plain(bytes)
    }
}

fn shifted_materialization_plan(
    value: I256,
    baseline: &ImmediateMaterializationPlan,
) -> Option<ImmediateMaterializationPlan> {
    let word = value.to_u256();
    if word.is_zero() {
        return None;
    }

    let shift_bits = trailing_zero_bits(word);
    if shift_bits == 0 {
        return None;
    }

    let base = word >> shift_bits as usize;
    debug_assert!(!base.is_zero());
    let shifted = ImmediateMaterializationPlan::Shl {
        value: u256_to_be(&base),
        shift: u32_to_be(shift_bits),
    };
    let baseline_cost = baseline.cost();
    let shifted_cost = shifted.cost();
    (baseline_cost.bytes >= shifted_cost.bytes + SHIFTED_IMMEDIATE_MIN_BYTE_SAVINGS)
        .then_some(shifted)
}

fn low_mask_materialization_plan(
    value: I256,
    baseline: &ImmediateMaterializationPlan,
) -> Option<ImmediateMaterializationPlan> {
    let width = low_mask_bit_width(value.to_u256())?;
    if width == 0 || width == 256 {
        return None;
    }

    let plan = ImmediateMaterializationPlan::LowMask {
        shift: u32_to_be(256 - width),
    };
    (plan.cost().bytes < baseline.cost().bytes).then_some(plan)
}

fn immediate_bytes(imm: Immediate) -> SmallVec<[u8; 8]> {
    match imm {
        Immediate::I1(v) => smallvec![v as u8],
        Immediate::I8(v) => SmallVec::from_slice(&v.to_be_bytes()),
        Immediate::I16(v) => shrink_bytes(&v.to_be_bytes()),
        Immediate::I32(v) => shrink_bytes(&v.to_be_bytes()),
        Immediate::I64(v) => shrink_bytes(&v.to_be_bytes()),
        Immediate::I128(v) => shrink_bytes(&v.to_be_bytes()),
        Immediate::I256(v) => shrink_bytes(&v.to_u256().to_big_endian()),
        Immediate::EnumTag { value, .. } => shrink_bytes(&value.to_u256().to_big_endian()),
        Immediate::F32(_) | Immediate::F64(_) => panic!("float immediate is unsupported on EVM"),
    }
}

fn compact_not_push_bytes(imm: Immediate, bytes: &[u8]) -> Option<SmallVec<[u8; 8]>> {
    let Immediate::I256(value) = imm else {
        return None;
    };
    compact_not_i256_bytes(value, bytes)
}

fn compact_not_i256_bytes(value: I256, bytes: &[u8]) -> Option<SmallVec<[u8; 8]>> {
    if !value.is_negative() {
        return None;
    }

    let not_bytes = u256_to_be(&!value.to_u256());
    let current_len = baseline_i256_push_len(value, bytes);
    let not_len = push_len(&not_bytes) + 1;
    (not_len < current_len).then_some(not_bytes)
}

fn baseline_i256_push_len(value: I256, bytes: &[u8]) -> usize {
    if value.is_negative() && bytes.len() < 30 {
        push_len(bytes) + push_len(&u32_to_be((bytes.len() - 1) as u32)) + 1
    } else if value.is_negative() {
        33
    } else {
        push_len(bytes)
    }
}

fn push_cost(bytes: &[u8]) -> ImmediateMaterializationCost {
    if bytes == [0] {
        ImmediateMaterializationCost { gas: 2, bytes: 1 }
    } else {
        ImmediateMaterializationCost {
            gas: 3,
            bytes: bytes.len() as u32 + 1,
        }
    }
}

fn push_len(bytes: &[u8]) -> usize {
    push_cost(bytes).bytes as usize
}

fn shrink_bytes(bytes: &[u8]) -> SmallVec<[u8; 8]> {
    assert!(!bytes.is_empty());

    let is_neg = bytes[0].leading_ones() > 0;
    let skip = if is_neg { 0xff } else { 0x00 };
    let mut bytes = bytes
        .iter()
        .copied()
        .skip_while(|b| *b == skip)
        .collect::<SmallVec<[u8; 8]>>();

    if is_neg && bytes.first().map(|&b| b < 0x80).unwrap_or(true) {
        bytes.insert(0, 0xff);
    }
    bytes
}

fn trailing_zero_bits(value: U256) -> u32 {
    let bytes = value.to_big_endian();
    let mut bits = 0u32;
    for byte in bytes.into_iter().rev() {
        if byte == 0 {
            bits += 8;
        } else {
            bits += byte.trailing_zeros();
            break;
        }
    }
    debug_assert!(bits < 256);
    bits
}

pub(super) fn low_mask_bit_width(value: U256) -> Option<u32> {
    let bytes = value.to_big_endian();
    let mut bits = 0u32;

    for (idx, &byte) in bytes.iter().enumerate().rev() {
        if byte == 0xff {
            bits += 8;
            continue;
        }

        if byte == 0 {
            return bytes[..=idx].iter().all(|&b| b == 0).then_some(bits);
        }

        if byte & byte.wrapping_add(1) == 0 && bytes[..idx].iter().all(|&b| b == 0) {
            return Some(bits + byte.count_ones());
        }

        return None;
    }

    Some(256)
}

pub(crate) fn u32_to_be(num: u32) -> SmallVec<[u8; 4]> {
    if num == 0 {
        smallvec![0]
    } else {
        num.to_be_bytes()
            .into_iter()
            .skip_while(|b| *b == 0)
            .collect()
    }
}

pub(crate) fn u256_to_be(num: &U256) -> SmallVec<[u8; 8]> {
    if num.is_zero() {
        smallvec![0]
    } else {
        let b = num.to_big_endian();
        b.into_iter().skip_while(|b| *b == 0).collect()
    }
}

#[cfg(test)]
mod tests {
    use sonatina_ir::Type;

    use super::*;

    #[test]
    fn i256_negative_mask_push_uses_compact_not_form() {
        let mask = Immediate::from_i256(!I256::from(31u8), Type::I256);

        assert_eq!(
            immediate_materialization_plan(mask),
            ImmediateMaterializationPlan::Not(smallvec![0x1f])
        );
    }

    #[test]
    fn i256_negative_one_push_uses_compact_not_form() {
        let minus_one = Immediate::from_i256(I256::from(-1i8), Type::I256);

        assert_eq!(
            immediate_materialization_plan(minus_one),
            ImmediateMaterializationPlan::Not(smallvec![0])
        );
    }

    #[test]
    fn non_i256_negative_push_keeps_signextend_form() {
        assert_eq!(
            immediate_materialization_plan(Immediate::I8(-32)),
            ImmediateMaterializationPlan::SignExtend(smallvec![0xe0])
        );
    }

    #[test]
    fn positive_high_bit_i256_push_stays_plain() {
        let value = Immediate::from_i256(I256::from(0xe0u16), Type::I256);

        assert_eq!(
            immediate_materialization_plan(value),
            ImmediateMaterializationPlan::Plain(smallvec![0xe0])
        );
    }

    #[test]
    fn selector_word_uses_shifted_materialization() {
        let selector = I256::from_u256(U256::from(0x8c379a0u32) << 224usize);
        assert_eq!(
            immediate_materialization_plan(Immediate::I256(selector)),
            ImmediateMaterializationPlan::Shl {
                value: smallvec![0x46, 0x1b, 0xcd],
                shift: smallvec![0xe5],
            }
        );
    }

    #[test]
    fn abi_offset_word_uses_shifted_materialization() {
        let offset = I256::from_u256(U256::from(0x20u8) << 224usize);
        assert_eq!(
            immediate_materialization_plan(Immediate::I256(offset)),
            ImmediateMaterializationPlan::Shl {
                value: smallvec![0x01],
                shift: smallvec![0xe5],
            }
        );
    }

    #[test]
    fn panic_code_word_uses_shifted_materialization() {
        let code = I256::from_u256(U256::from(1u8) << 224usize);
        assert_eq!(
            immediate_materialization_plan(Immediate::I256(code)),
            ImmediateMaterializationPlan::Shl {
                value: smallvec![0x01],
                shift: smallvec![0xe0],
            }
        );
    }

    #[test]
    fn u160_mask_uses_compact_low_mask_form() {
        let mask = (U256::one() << 160usize) - U256::one();

        assert_eq!(
            immediate_materialization_plan(Immediate::I256(I256::from_u256(mask))),
            ImmediateMaterializationPlan::LowMask {
                shift: smallvec![0x60],
            }
        );
    }

    #[test]
    fn u128_mask_uses_compact_low_mask_form() {
        let mask = (U256::one() << 128usize) - U256::one();

        assert_eq!(
            immediate_materialization_plan(Immediate::I256(I256::from_u256(mask))),
            ImmediateMaterializationPlan::LowMask {
                shift: smallvec![0x80],
            }
        );
    }

    #[test]
    fn small_low_mask_stays_plain() {
        let mask = (U256::one() << 32usize) - U256::one();

        assert_eq!(
            immediate_materialization_plan(Immediate::I256(I256::from_u256(mask))),
            ImmediateMaterializationPlan::Plain(smallvec![0xff, 0xff, 0xff, 0xff])
        );
    }

    #[test]
    fn small_shifted_constant_stays_plain() {
        assert_eq!(
            immediate_materialization_plan(Immediate::I256(I256::from(0x100u16))),
            ImmediateMaterializationPlan::Plain(smallvec![0x01, 0x00])
        );
    }

    #[test]
    fn dense_hash_like_word_stays_plain() {
        let value = I256::from_u256(
            U256::from_dec_str(
                "21888242871839275222246405745257275088548364400416034343698204186575808495617",
            )
            .unwrap(),
        );

        assert!(matches!(
            immediate_materialization_plan(Immediate::I256(value)),
            ImmediateMaterializationPlan::Plain(_)
        ));
    }

    #[test]
    fn gas_mode_uses_plain_push_and_preserves_i1_true() {
        let mask = Immediate::I256(I256::from_u256((U256::one() << 160usize) - U256::one()));
        let plan = immediate_materialization_plan_for_mode(mask, ImmediateMaterializationMode::Gas);
        assert_eq!(
            plan,
            ImmediateMaterializationPlan::Plain(smallvec![0xff; 20])
        );
        assert_eq!(plan.cost().gas, 3);
        assert_eq!(
            immediate_materialization_cost_i256_for_mode(
                mask.as_i256(),
                ImmediateMaterializationMode::Gas
            ),
            plan.cost()
        );
        assert_eq!(
            immediate_materialization_code_len_for_mode(mask, ImmediateMaterializationMode::Gas),
            21
        );

        assert_eq!(
            immediate_materialization_plan_for_mode(
                Immediate::I1(true),
                ImmediateMaterializationMode::Gas
            ),
            ImmediateMaterializationPlan::Plain(smallvec![1])
        );
        assert_eq!(
            immediate_materialization_plan_for_mode(
                Immediate::I1(false),
                ImmediateMaterializationMode::Gas
            ),
            ImmediateMaterializationPlan::Plain(smallvec![0])
        );
        assert_eq!(
            immediate_materialization_plan_for_mode(
                Immediate::I256(I256::from(-1i8)),
                ImmediateMaterializationMode::Gas
            ),
            ImmediateMaterializationPlan::Plain(smallvec![0xff; 32])
        );
    }

    #[test]
    fn negative_31_byte_word_stays_plain_push32() {
        let raw = U256::from_str_radix(
            "ffd70157e48063fc33c97a050f7f640233bf646cc98d9524c6b92bcf3ab56f83",
            16,
        )
        .unwrap();
        let imm = Immediate::I256(I256::from_u256(raw));
        let plan = immediate_materialization_plan(imm);
        assert_eq!(plan, ImmediateMaterializationPlan::Plain(u256_to_be(&raw)));
        assert_eq!(plan.cost().gas, 3);
        assert_eq!(plan.cost().bytes, 33);
    }

    #[test]
    fn narrow_immediates_for_runs_are_zero_extended_matching_machine_lowering() {
        assert_eq!(
            immediate_materialization_plan_for_runs(Immediate::I1(true), RunsTarget::Finite(0)),
            ImmediateMaterializationPlan::Plain(smallvec![1])
        );
        assert_eq!(
            immediate_materialization_plan_for_runs(Immediate::I32(-1), RunsTarget::Finite(0)),
            ImmediateMaterializationPlan::Plain(smallvec![0xff, 0xff, 0xff, 0xff])
        );
        assert_eq!(
            immediate_materialization_plan_for_runs(Immediate::I32(-1), RunsTarget::MaxRuntime),
            ImmediateMaterializationPlan::Plain(smallvec![0xff, 0xff, 0xff, 0xff])
        );
    }
}
