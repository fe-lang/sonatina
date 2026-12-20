//! Recognizer and fallthrough-ladder transformer for runtime-start bounded loops.
//!
//! Recognizes guarded, rotated single-body natural loops of the form:
//!
//! ```text
//! guard:
//!     c0 = lt start, END          ; dominating unsigned strict bound (2 <= END <= 16)
//!     br c0 entry skip
//! entry:
//!     <optional taken-only setup> ; e.g. mstore8 chain index (preserved intact)
//!     jump header
//! header:
//!     iv  = phi (start entry) (next back_pred)
//!     acc = phi (seed  entry) (acc_next back_pred)   ; 0..=MAX_BOUNDED_CARRIES scalar carries
//!     <body(iv, acc)>
//!     next = add iv, 1            ; ordinary unsigned add by 1, no wrap in iv_ty
//!     c1   = lt next, END
//!     br c1 back_pred exit
//! [backedge: jump header]         ; optional empty trampoline
//! exit:
//!     out = phi (seed guard) (acc_next header)       ; preserves skip & unrelated preds
//! ```
//!
//! Transforms the loop on the proven taken path (`0 <= start < END`) into a
//! `br_table` fallthrough ladder:
//!
//! - `entry` executes its taken-only setup and dispatches via
//!   `br_table start step_{END-1} (0 step_0) (1 step_1) ... (END-2 step_{END-2})`.
//! - `step_0` substitutes `iv = 0`, receives `seed` directly, folds constants,
//!   and jumps to `step_1`.
//! - `step_k` (`k >= 1`) merges `(seed, dispatch)` and `(prev_out, step_{k-1})`
//!   via phis, substitutes `iv = k`, folds constants, and jumps to `step_{k+1}`
//!   (or `exit` for `k == END - 1`).
//! - The runs policy preserves the outer guard and any taken-only setup.
//!   The EVM presets can fold a direct guard into the table default for
//!   explicitly hinted loops. In both cases the skip edge keeps its inputs.

use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;
use sonatina_ir::{
    BlockId, ControlFlowGraph, Function, I256, Immediate, InstId, LoopUnrollHint, Type, U256,
    Value, ValueId,
    inst::{
        BinaryInstKind, CastInstKind, InstClassKind, UnaryInstKind,
        control_flow::{Br, BrTable, BranchKind, Jump, PhiArgs, Unreachable},
        data::{Alloca, ObjAlloc, ObjMaterializeStack},
    },
};

use super::{MAX_GENERAL_FUNC_INSTS, MAX_UNROLLED_INSTS, general::func_emitted_inst_size};
use crate::{
    analysis::known_bits::KnownBits,
    cfg_edit::{CfgEditor, clone_inst_before, iter_phis_in_block, simplify_trivial_phis_in_block},
    domtree::DomTree,
    isa::evm::{DenseJumpTableMode, MAX_DENSE_ENTRIES, known_u64_upper_bound},
    loop_analysis::{Loop, LoopTree},
    optim::{
        inst_size,
        loop_rotate::rotate_single_body,
        simplify_expr::{
            ExprFactProvider, SimplifiedResult, imm_to_u256, integral_bit_width,
            simplify_inst_with_facts,
        },
    },
};
use sonatina_triple::Architecture;

/// Minimum exclusive upper bound `end` for bounded fallthrough ladders.
pub const MIN_BOUNDED_END: usize = 2;

/// Maximum exclusive upper bound `end` for bounded fallthrough ladders.
///
/// With explicit keys `0..=(end - 2)` and default `step_{end - 1}`, `end = 16`
/// maps cleanly to 16 dense jump-table targets (the EVM `PUSH32` word cap).
pub const MAX_BOUNDED_END: usize = 16;

/// Maximum scalar carried phis besides the induction variable.
const MAX_BOUNDED_CARRIES: usize = 4;

/// Maximum dominator steps when searching upward from `entry` for a dominating
/// unsigned strict `start < end` guard.
const MAX_GUARD_SEARCH_DEPTH: usize = 8;

/// One scalar loop-carried phi besides the induction variable.
#[derive(Debug, Clone)]
pub struct BoundedCarry {
    pub phi: InstId,
    pub result: ValueId,
    pub ty: Type,
    pub seed: ValueId,
    pub next: ValueId,
}

/// Classification of an exit-phi incoming value from the loop latch edge.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BoundedExitValueKind {
    FinalIv,
    FinalNext,
    CarryPrev(usize),
    CarryNext(usize),
    BodyValue(ValueId),
    Invariant(ValueId),
}

/// One exit-block phi that consumes a value from the loop latch edge.
#[derive(Debug, Clone)]
pub struct BoundedExitInput {
    pub phi: InstId,
    pub latch_value: ValueId,
    pub kind: BoundedExitValueKind,
}

/// Verified plan for transforming a runtime-start bounded loop into a
/// `br_table` fallthrough ladder.
#[derive(Debug, Clone)]
pub struct BoundedPlan {
    pub header: BlockId,
    pub entry: BlockId,
    pub dispatch_edge: usize,
    pub dispatch_needs_split: bool,
    pub guard_block: BlockId,
    pub latch: BlockId,
    pub backedge: Option<BlockId>,
    pub exit: BlockId,
    pub iv_phi: InstId,
    pub iv: ValueId,
    pub iv_ty: Type,
    pub next_iv_inst: InstId,
    pub next_iv: ValueId,
    pub latch_cmp_inst: InstId,
    pub start: ValueId,
    pub end: usize,
    pub carries: Vec<BoundedCarry>,
    pub body: Vec<InstId>,
    pub exit_inputs: Vec<BoundedExitInput>,
    pub(super) direct_exit_users: Vec<InstId>,
}

struct MapConstFacts<'a> {
    func: &'a Function,
    known: &'a FxHashMap<ValueId, Immediate>,
}

impl ExprFactProvider for MapConstFacts<'_> {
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

/// Sound upper bound on the unsigned value of `value` in high-level Sonatina IR
/// when provably `<= u64::MAX`, recognizing masks, shifts, unsigned modulo,
/// byte extraction, and casts. Used for entry-domain frequency estimation.
pub(crate) fn known_ir_u64_upper_bound(func: &Function, value: ValueId, depth: u8) -> Option<u64> {
    if let Some(imm) = func.dfg.value_const_imm(value) {
        let u = imm_to_u256(imm);
        return (u <= U256::from(u64::MAX)).then(|| u.as_u64());
    }
    if depth == 0 {
        return None;
    }
    let inst = func.dfg.value_inst(value)?;
    let vals = func.dfg.inst(inst).collect_values();
    match func.dfg.inst(inst).kind() {
        InstClassKind::Binary(BinaryInstKind::Shr) => {
            let &[bits_val, src_val] = vals.as_slice() else {
                return None;
            };
            let bits = imm_to_u256(func.dfg.value_const_imm(bits_val)?);
            let ty_bits = integral_bit_width(func.dfg.value_ty(value))? as u64;
            if bits >= U256::from(ty_bits) {
                return Some(0);
            }
            let shift = bits.as_u32();
            let rem = ty_bits as u32 - shift;
            if rem <= 64 {
                let max = if rem == 64 {
                    u64::MAX
                } else {
                    (1u64 << rem) - 1
                };
                if let Some(src_ub) = known_ir_u64_upper_bound(func, src_val, depth - 1) {
                    return Some(max.min(src_ub.checked_shr(shift).unwrap_or(0)));
                }
                return Some(max);
            }
            known_ir_u64_upper_bound(func, src_val, depth - 1)
                .map(|src_ub| src_ub.checked_shr(shift).unwrap_or(0))
        }
        InstClassKind::Binary(BinaryInstKind::And) => {
            let &[lhs, rhs] = vals.as_slice() else {
                return None;
            };
            let a = known_ir_u64_upper_bound(func, lhs, depth - 1);
            let b = known_ir_u64_upper_bound(func, rhs, depth - 1);
            match (a, b) {
                (Some(x), Some(y)) => Some(x.min(y)),
                (Some(x), None) | (None, Some(x)) => Some(x),
                (None, None) => None,
            }
        }
        InstClassKind::Binary(BinaryInstKind::Umod | BinaryInstKind::EvmUmod) => {
            let &[_, rhs] = vals.as_slice() else {
                return None;
            };
            let modulus = imm_to_u256(func.dfg.value_const_imm(rhs)?);
            if modulus.is_zero() {
                return matches!(
                    func.dfg.inst(inst).kind(),
                    InstClassKind::Binary(BinaryInstKind::EvmUmod)
                )
                .then_some(0);
            }
            let max = modulus - U256::one();
            (max <= U256::from(u64::MAX)).then(|| max.as_u64())
        }
        InstClassKind::Binary(BinaryInstKind::EvmByte) => Some(u8::MAX as u64),
        InstClassKind::Cast(CastInstKind::Zext) => {
            let &[src] = vals.as_slice() else {
                return None;
            };
            let src_bits = integral_bit_width(func.dfg.value_ty(src))?;
            let src_ub = known_ir_u64_upper_bound(func, src, depth - 1);
            if src_bits <= 64 {
                let max = if src_bits == 64 {
                    u64::MAX
                } else {
                    (1u64 << src_bits) - 1
                };
                Some(src_ub.map_or(max, |u| u.min(max)))
            } else {
                src_ub
            }
        }
        InstClassKind::Cast(CastInstKind::Trunc | CastInstKind::TruncNuw) => {
            let &[src] = vals.as_slice() else {
                return None;
            };
            let dst_bits = integral_bit_width(func.dfg.value_ty(value))?;
            let src_ub = known_ir_u64_upper_bound(func, src, depth - 1);
            if dst_bits <= 64 {
                let max = if dst_bits == 64 {
                    u64::MAX
                } else {
                    (1u64 << dst_bits) - 1
                };
                Some(src_ub.map_or(max, |u| u.min(max)))
            } else {
                src_ub
            }
        }
        _ => None,
    }
}

/// Conservative `i256` upper bound matching `isa/evm/jump_table.rs::known_u64_upper_bound`,
/// so cost modeling never assumes a machine jump table is bounds-check-free unless
/// EVM machine lowering can prove the same upper bound.
pub(crate) fn known_evm_machine_u64_upper_bound(
    func: &Function,
    value: ValueId,
    depth: u8,
) -> Option<u64> {
    if func.dfg.value_ty(value) != Type::I256 {
        return None;
    }
    if let Some(imm) = func.dfg.value_const_imm(value) {
        let u = imm_to_u256(imm);
        return (u <= U256::from(u64::MAX)).then(|| u.as_u64());
    }
    if depth == 0 {
        return None;
    }
    let inst = func.dfg.value_inst(value)?;
    let vals = func.dfg.inst(inst).collect_values();
    match func.dfg.inst(inst).kind() {
        InstClassKind::Binary(BinaryInstKind::Shr) => {
            let &[bits_val, src_val] = vals.as_slice() else {
                return None;
            };
            let bits = imm_to_u256(func.dfg.value_const_imm(bits_val)?);
            if bits >= U256::from(256u16) {
                return Some(0);
            }
            let shift = bits.as_u32();
            if shift >= 192 {
                let rem = 256 - shift;
                let max = if rem == 64 {
                    u64::MAX
                } else {
                    (1u64 << rem) - 1
                };
                if let Some(src_ub) = known_evm_machine_u64_upper_bound(func, src_val, depth - 1) {
                    return Some(max.min(src_ub.checked_shr(shift).unwrap_or(0)));
                }
                return Some(max);
            }
            known_evm_machine_u64_upper_bound(func, src_val, depth - 1)
                .map(|src_ub| src_ub.checked_shr(shift).unwrap_or(0))
        }
        InstClassKind::Binary(BinaryInstKind::And) => {
            let &[lhs, rhs] = vals.as_slice() else {
                return None;
            };
            let a = known_evm_machine_u64_upper_bound(func, lhs, depth - 1);
            let b = known_evm_machine_u64_upper_bound(func, rhs, depth - 1);
            match (a, b) {
                (Some(x), Some(y)) => Some(x.min(y)),
                (Some(x), None) | (None, Some(x)) => Some(x),
                (None, None) => None,
            }
        }
        InstClassKind::Binary(BinaryInstKind::EvmUmod) => {
            let &[_, rhs] = vals.as_slice() else {
                return None;
            };
            let modulus = imm_to_u256(func.dfg.value_const_imm(rhs)?);
            if modulus.is_zero() {
                return Some(0);
            }
            let max = modulus - U256::one();
            (max <= U256::from(u64::MAX)).then(|| max.as_u64())
        }
        InstClassKind::Binary(BinaryInstKind::EvmByte) => Some(u8::MAX as u64),
        _ => None,
    }
}

fn is_supported_iv_ty(ty: Type) -> bool {
    // Reject i1 and non-integral types; i8..=i256 have max >= 255 > MAX_BOUNDED_END (16),
    // so `0..=end` fits strictly without unsigned wraparound.
    integral_bit_width(ty).is_some_and(|bits| bits >= 8)
}

fn is_supported_carry_ty(func: &Function, ty: Type) -> bool {
    ty.is_integral() || ty.is_pointer(func.ctx())
}

fn value_dominates_block(func: &Function, domtree: &DomTree, val: ValueId, block: BlockId) -> bool {
    match func.dfg.value(val) {
        Value::Arg { .. } | Value::Immediate { .. } | Value::Global { .. } | Value::Zero { .. } => {
            true
        }
        Value::Inst { inst, .. } => {
            func.layout.is_inst_inserted(*inst)
                && domtree.dominates(func.layout.inst_block(*inst), block)
        }
    }
}

/// Extracts `(lhs, end, cmp_inst)` when `(cond == want_true)` is equivalent to
/// unsigned strict `lhs < end` with `MIN_BOUNDED_END <= end <= MAX_BOUNDED_END`.
fn extract_unsigned_strict_lt(
    func: &Function,
    mut cond: ValueId,
    mut want_true: bool,
) -> Option<(ValueId, usize, InstId)> {
    // Peel boolean negation (`is_zero` on an `i1` value).
    for _ in 0..4 {
        let Some(inst) = func.dfg.value_inst(cond) else {
            break;
        };
        if func.dfg.inst(inst).kind() == InstClassKind::Unary(UnaryInstKind::IsZero) {
            let vals = func.dfg.inst(inst).collect_values();
            if let &[inner] = vals.as_slice()
                && func.dfg.value_ty(inner) == Type::I1
            {
                cond = inner;
                want_true = !want_true;
                continue;
            }
        }
        break;
    }

    let cmp_inst = func.dfg.value_inst(cond)?;
    let InstClassKind::Binary(kind) = func.dfg.inst(cmp_inst).kind() else {
        return None;
    };
    let vals = func.dfg.inst(cmp_inst).collect_values();
    let &[lhs, rhs] = vals.as_slice() else {
        return None;
    };

    // Normalize so the non-immediate operand is `var` and the constant is `k`,
    // rewriting mirrored operators (`k < var` => `var > k`, etc.).
    let (norm_kind, var, imm) = match (func.dfg.value_const_imm(lhs), func.dfg.value_const_imm(rhs))
    {
        (None, Some(k)) => (kind, lhs, k),
        (Some(k), None) => {
            let mirrored = match kind {
                BinaryInstKind::Lt => BinaryInstKind::Gt,
                BinaryInstKind::Gt => BinaryInstKind::Lt,
                BinaryInstKind::Le => BinaryInstKind::Ge,
                BinaryInstKind::Ge => BinaryInstKind::Le,
                _ => return None,
            };
            (mirrored, rhs, k)
        }
        _ => return None,
    };

    if !is_supported_iv_ty(func.dfg.value_ty(var)) {
        return None;
    }

    // Apply branch polarity: `!(var >= k)` is `var < k`, `!(var > k)` is `var <= k`.
    let eff_kind = if want_true {
        norm_kind
    } else {
        match norm_kind {
            BinaryInstKind::Ge => BinaryInstKind::Lt,
            BinaryInstKind::Gt => BinaryInstKind::Le,
            _ => return None,
        }
    };

    let k = imm_to_u256(imm);
    let end = match eff_kind {
        BinaryInstKind::Lt => {
            if k < U256::from(MIN_BOUNDED_END) || k > U256::from(MAX_BOUNDED_END) {
                return None;
            }
            k.as_usize()
        }
        BinaryInstKind::Le => {
            if k < U256::from(MIN_BOUNDED_END - 1) || k > U256::from(MAX_BOUNDED_END - 1) {
                return None;
            }
            k.as_usize() + 1
        }
        _ => return None,
    };

    Some((var, end, cmp_inst))
}

fn matches_unsigned_strict_lt(
    func: &Function,
    cond: ValueId,
    want_true: bool,
    expected_var: ValueId,
    expected_end: usize,
) -> bool {
    extract_unsigned_strict_lt(func, cond, want_true)
        .is_some_and(|(var, end, _)| var == expected_var && end == expected_end)
}

/// Checks if `inst` is an ordinary unsigned `add` of `iv` and constant `1`
/// (no checked/overflow-flag or saturating arithmetic).
fn is_iv_add_one(func: &Function, inst: InstId, iv: ValueId) -> bool {
    if func.dfg.inst(inst).kind() != InstClassKind::Binary(BinaryInstKind::Add) {
        return false;
    }
    if func.dfg.inst_results(inst).len() != 1 {
        return false;
    }
    let vals = func.dfg.inst(inst).collect_values();
    let &[lhs, rhs] = vals.as_slice() else {
        return false;
    };
    let is_one = |v: ValueId| {
        func.dfg
            .value_const_imm(v)
            .is_some_and(|imm| imm_to_u256(imm) == U256::one())
    };
    (lhs == iv && is_one(rhs)) || (rhs == iv && is_one(lhs))
}

/// Finds a dominating unsigned strict guard `start < end` proving that every
/// entry into `header` via `entry` satisfies `0 <= start < end`.
///
/// Returns `(guard_block, dispatch_edge, dispatch_needs_split)`:
/// - When `entry` ends in `jump header`, `dispatch_needs_split == false` and
///   we walk dominators upward from `entry` to find a single-predecessor guarded
///   region entered only on `start < end`.
/// - When `entry` ends in `br cond ...`, `entry` itself must prove `start < end`
///   on its sole edge into `header`, and `dispatch_needs_split == true` so the
///   outer branch and skip edge remain intact.
fn find_dominating_guard(
    func: &Function,
    cfg: &ControlFlowGraph,
    domtree: &DomTree,
    entry: BlockId,
    header: BlockId,
    start: ValueId,
    end: usize,
) -> Option<(BlockId, usize, bool)> {
    let entry_term = func.layout.last_inst_of(entry)?;
    let bi = func.dfg.branch_info(entry_term)?;

    let mut edges_to_header = bi
        .dests()
        .into_iter()
        .enumerate()
        .filter(|&(_, dest)| dest == header)
        .map(|(idx, _)| idx);
    let (Some(dispatch_edge), None) = (edges_to_header.next(), edges_to_header.next()) else {
        return None;
    };

    match bi.branch_kind() {
        BranchKind::Br(br) => {
            let (nz, z) = (*br.nz_dest(), *br.z_dest());
            if nz == z {
                return None;
            }
            let want_true = nz == header;
            if matches_unsigned_strict_lt(func, *br.cond(), want_true, start, end) {
                Some((entry, dispatch_edge, true))
            } else {
                None
            }
        }
        BranchKind::Jump(_) => {
            // Walk strictly dominating blocks from `entry` upward; whenever a
            // dominator `cur` has a single CFG predecessor `pred` ending in `br`
            // with distinct arms, the branch predicate holds on every path into
            // `cur` and therefore on every path into `entry`.
            let mut cur = entry;
            for _ in 0..MAX_GUARD_SEARCH_DEPTH {
                // The function entry has an implicit external caller edge, so
                // a CFG backedge targeting the entry block never dominates it.
                if func.layout.entry_block() == Some(cur) {
                    break;
                }
                let mut preds = cfg.preds_of(cur);
                if let (Some(&pred), None) = (preds.next(), preds.next())
                    && pred != cur
                    && let Some(term) = func.layout.last_inst_of(pred)
                    && let Some(br) = func.dfg.downcast::<&Br>(term)
                {
                    let (nz, z) = (*br.nz_dest(), *br.z_dest());
                    if nz != z && (nz == cur || z == cur) {
                        let want_true = nz == cur;
                        if matches_unsigned_strict_lt(func, *br.cond(), want_true, start, end) {
                            return Some((pred, dispatch_edge, false));
                        }
                    }
                }
                let Some(idom) = domtree.idom_of(cur) else {
                    break;
                };
                cur = idom;
            }
            // If an earlier pass (e.g. KnownBitsSimplify) folded a redundant `lt(start, end)`
            // guard away because `start` already has a static unsigned upper bound `< end`
            // (for example `shr 254` / `and 3` with `end = 4`, or `shr 252` / `and 15` with
            // `end = 16`), `0 <= start < end` holds unconditionally at `entry`.
            if known_ir_u64_upper_bound(func, start, 4).is_some_and(|ub| ub < end as u64) {
                return Some((entry, dispatch_edge, false));
            }
            None
        }
        BranchKind::BrTable(_) => None,
    }
}

fn is_forbidden_body_inst(func: &Function, inst: InstId) -> bool {
    func.dfg.downcast::<&Alloca>(inst).is_some()
        || func.dfg.downcast::<&ObjAlloc>(inst).is_some()
        || func.dfg.downcast::<&ObjMaterializeStack>(inst).is_some()
}

/// Attempts to recognize a guarded, rotated single-body runtime-start bounded
/// natural loop `lp` and build a verified [`BoundedPlan`].
pub fn plan_bounded(
    func: &Function,
    cfg: &ControlFlowGraph,
    domtree: &DomTree,
    lpt: &LoopTree,
    lp: Loop,
    max_unrolled_insts: usize,
    max_func_insts: usize,
) -> Option<BoundedPlan> {
    let header = lpt.loop_header(lp);
    if func.layout.entry_block() == Some(header) {
        return None;
    }
    let reachable = cfg.reachable_blocks();
    if !reachable[header] {
        return None;
    }

    // Reject nested loops (no child loop inside `lp`).
    if lpt.loops().any(|other| lpt.parent_loop(other) == Some(lp)) {
        return None;
    }

    let loop_blocks: Vec<BlockId> = lpt.iter_blocks_post_order(cfg, lp).collect();
    let (backedge, back_pred) = match *loop_blocks.as_slice() {
        [b] if b == header => (None, header),
        [a, b] => {
            let be = if a == header {
                b
            } else if b == header {
                a
            } else {
                return None;
            };
            // Optional backedge must be an empty trampoline jumping only to `header`
            // with `header` as its sole predecessor.
            let first = func.layout.first_inst_of(be)?;
            let last = func.layout.last_inst_of(be)?;
            if first != last || iter_phis_in_block(func, be).next().is_some() {
                return None;
            }
            let jump = func.dfg.downcast::<&Jump>(first)?;
            if *jump.dest() != header {
                return None;
            }
            let mut be_preds = cfg.preds_of(be);
            if be_preds.next() != Some(&header) || be_preds.next().is_some() {
                return None;
            }
            (Some(be), be)
        }
        _ => return None,
    };

    // Header must have exact two CFG predecessors: `entry` and `back_pred`.
    let header_preds: SmallVec<[BlockId; 4]> = cfg.preds_of(header).copied().collect();
    if header_preds.len() != 2 {
        return None;
    }
    let entry = if header_preds[0] == back_pred && header_preds[1] != back_pred {
        header_preds[1]
    } else if header_preds[1] == back_pred && header_preds[0] != back_pred {
        header_preds[0]
    } else {
        return None;
    };
    if entry == header || Some(entry) == backedge || !reachable[entry] {
        return None;
    }

    // Latch (`header`) must end in `br cond back_pred exit` with `exit` outside the loop.
    let latch_term = func.layout.last_inst_of(header)?;
    let latch_br = func.dfg.downcast::<&Br>(latch_term)?;
    let (nz, z) = (*latch_br.nz_dest(), *latch_br.z_dest());
    if nz == z {
        return None;
    }
    let (exit, latch_loops_on_nonzero) = if nz == back_pred {
        (z, true)
    } else if z == back_pred {
        (nz, false)
    } else {
        return None;
    };
    if exit == header || Some(exit) == backedge {
        return None;
    }

    // Match latch condition to unsigned strict `next_iv < end` (`2 <= end <= 16`).
    let (next_iv, end, latch_cmp_inst) =
        extract_unsigned_strict_lt(func, *latch_br.cond(), latch_loops_on_nonzero)?;
    let next_iv_inst = func.dfg.value_inst(next_iv)?;
    if func.layout.inst_block(next_iv_inst) != header
        || func.dfg.is_phi(next_iv_inst)
        || next_iv_inst == latch_term
    {
        return None;
    }

    struct ParsedHeaderPhi {
        phi: InstId,
        result: ValueId,
        ty: Type,
        entry_val: ValueId,
        back_val: ValueId,
    }

    // Parse all header phis: each must have exact 2 incoming pairs `(entry, back_pred)`.
    let mut parsed_phis: SmallVec<[ParsedHeaderPhi; 6]> = SmallVec::new();
    for phi_inst in iter_phis_in_block(func, header) {
        let phi = func.dfg.cast_phi(phi_inst)?;
        let args = phi.args();
        if args.len() != 2 {
            return None;
        }
        let mut entry_val = None;
        let mut back_val = None;
        for &(val, pred) in args {
            if pred == entry && entry_val.is_none() {
                entry_val = Some(val);
            } else if pred == back_pred && back_val.is_none() {
                back_val = Some(val);
            } else {
                return None;
            }
        }
        let res = func.dfg.inst_result(phi_inst)?;
        let ty = func.dfg.value_ty(res);
        parsed_phis.push(ParsedHeaderPhi {
            phi: phi_inst,
            result: res,
            ty,
            entry_val: entry_val?,
            back_val: back_val?,
        });
    }
    if parsed_phis.is_empty() || parsed_phis.len() > 1 + MAX_BOUNDED_CARRIES {
        return None;
    }

    // Find the unique induction-variable phi whose backedge input is `next_iv = add(iv, 1)`.
    let mut iv_idx = None;
    for (idx, p) in parsed_phis.iter().enumerate() {
        if p.back_val == next_iv
            && is_supported_iv_ty(p.ty)
            && func.dfg.value_const_imm(p.entry_val).is_none()
            && is_iv_add_one(func, next_iv_inst, p.result)
        {
            if iv_idx.is_some() {
                return None;
            }
            iv_idx = Some(idx);
        }
    }
    let iv_idx = iv_idx?;
    let iv_parsed = &parsed_phis[iv_idx];
    let (iv_phi, iv, iv_ty, start) = (
        iv_parsed.phi,
        iv_parsed.result,
        iv_parsed.ty,
        iv_parsed.entry_val,
    );

    if !value_dominates_block(func, domtree, start, entry) {
        return None;
    }

    // Prove a dominating unsigned strict guard `start < end` on the entry path.
    let (guard_block, dispatch_edge, dispatch_needs_split) =
        find_dominating_guard(func, cfg, domtree, entry, header, start, end)?;

    // Validate all remaining header phis as scalar loop-carried values.
    let mut carries = Vec::with_capacity(parsed_phis.len() - 1);
    for (idx, p) in parsed_phis.iter().enumerate() {
        if idx == iv_idx {
            continue;
        }
        if !is_supported_carry_ty(func, p.ty) {
            return None;
        }
        if !value_dominates_block(func, domtree, p.entry_val, entry) {
            return None;
        }
        // `next` must either be defined in `header` or dominate `entry`.
        if let Value::Inst { inst, .. } = func.dfg.value(p.back_val)
            && func.layout.inst_block(*inst) != header
            && !value_dominates_block(func, domtree, p.back_val, entry)
        {
            return None;
        }
        carries.push(BoundedCarry {
            phi: p.phi,
            result: p.result,
            ty: p.ty,
            seed: p.entry_val,
            next: p.back_val,
        });
    }

    // Collect body instructions and verify safety / operand dominance.
    let mut body = Vec::new();
    let mut loop_defs: FxHashSet<ValueId> = FxHashSet::default();
    for p in &parsed_phis {
        loop_defs.insert(p.result);
    }

    let mut body_emitted_size = 0usize;
    for inst in func.layout.iter_inst(header) {
        if func.dfg.is_phi(inst) || inst == latch_term {
            continue;
        }
        if is_forbidden_body_inst(func, inst) {
            return None;
        }
        let mut operands_ok = true;
        func.dfg.inst(inst).for_each_value(&mut |op| {
            if !loop_defs.contains(&op) && !value_dominates_block(func, domtree, op, entry) {
                operands_ok = false;
            }
        });
        if !operands_ok {
            return None;
        }
        for &res in func.dfg.inst_results(inst) {
            loop_defs.insert(res);
        }
        if inst != next_iv_inst && inst != latch_cmp_inst {
            body_emitted_size = body_emitted_size.saturating_add(inst_size(func, inst));
        }
        body.push(inst);
    }

    // Enforce hard per-loop and per-function emitted-instruction caps.
    let estimated_unrolled_insts = end.saturating_mul(body_emitted_size.saturating_add(1)) + 1;
    if estimated_unrolled_insts > max_unrolled_insts {
        return None;
    }
    if func_emitted_inst_size(func).saturating_add(estimated_unrolled_insts) > max_func_insts {
        return None;
    }

    // Classify every external use of every loop-defined value.
    let mut exit_preds = cfg.preds_of(exit);
    let exit_sole_pred_is_header =
        exit_preds.next() == Some(&header) && exit_preds.next().is_none();

    // Ensure no phi in `exit` references the optional `backedge` block.
    if let Some(be) = backedge {
        for phi_inst in iter_phis_in_block(func, exit) {
            if func
                .dfg
                .cast_phi(phi_inst)?
                .args()
                .iter()
                .any(|&(_, pred)| pred == be)
            {
                return None;
            }
        }
    }

    let mut direct_exit_users: Vec<InstId> = Vec::new();
    let mut seen_direct_users: FxHashSet<InstId> = FxHashSet::default();
    for &def_val in &loop_defs {
        for &user in func.dfg.users(def_val) {
            if !func.layout.is_inst_inserted(user) {
                continue;
            }
            let ub = func.layout.inst_block(user);
            if ub == header {
                continue;
            }
            if ub == exit && func.dfg.is_phi(user) {
                let phi = func.dfg.cast_phi(user)?;
                for &(arg_val, arg_pred) in phi.args() {
                    if arg_val == def_val && arg_pred != header {
                        return None;
                    }
                }
                continue;
            }
            if exit_sole_pred_is_header {
                if func.dfg.is_phi(user) {
                    let phi = func.dfg.cast_phi(user)?;
                    if !domtree.dominates(exit, ub) {
                        return None;
                    }
                    for &(arg_val, arg_pred) in phi.args() {
                        if arg_val == def_val && !domtree.dominates(exit, arg_pred) {
                            return None;
                        }
                    }
                } else if !domtree.dominates(exit, ub) {
                    return None;
                }
                if seen_direct_users.insert(user) {
                    direct_exit_users.push(user);
                }
                continue;
            }
            return None;
        }
    }

    // Record all exit phis that take an incoming edge from `header`.
    let classify_exit_val = |v: ValueId| -> BoundedExitValueKind {
        if v == iv {
            BoundedExitValueKind::FinalIv
        } else if v == next_iv {
            BoundedExitValueKind::FinalNext
        } else if let Some(idx) = carries.iter().position(|c| c.next == v) {
            BoundedExitValueKind::CarryNext(idx)
        } else if let Some(idx) = carries.iter().position(|c| c.result == v) {
            BoundedExitValueKind::CarryPrev(idx)
        } else if loop_defs.contains(&v) {
            BoundedExitValueKind::BodyValue(v)
        } else {
            BoundedExitValueKind::Invariant(v)
        }
    };

    let mut exit_inputs = Vec::new();
    for phi_inst in iter_phis_in_block(func, exit) {
        let phi = func.dfg.cast_phi(phi_inst)?;
        let mut header_val = None;
        for &(val, pred) in phi.args() {
            if pred == header {
                if header_val.is_some() {
                    // Duplicate predecessor entry in phi.
                    return None;
                }
                header_val = Some(val);
            }
        }
        if let Some(latch_value) = header_val {
            exit_inputs.push(BoundedExitInput {
                phi: phi_inst,
                latch_value,
                kind: classify_exit_val(latch_value),
            });
        }
    }

    Some(BoundedPlan {
        header,
        entry,
        dispatch_edge,
        dispatch_needs_split,
        guard_block,
        latch: header,
        backedge,
        exit,
        iv_phi,
        iv,
        iv_ty,
        next_iv_inst,
        next_iv,
        latch_cmp_inst,
        start,
        end,
        carries,
        body,
        exit_inputs,
        direct_exit_users,
    })
}

/// Only the EVM presets without a runs budget use this path. The policy
/// pipeline has its own growth accounting and retains its original guard.
pub(in crate::optim) fn run_hinted_ladders(func: &mut Function) -> bool {
    if func.ctx().triple.architecture != Architecture::Evm || !func.has_loop_unroll_hints() {
        return false;
    }
    let mut analysis = LoopAnalysis::new(func);
    // Bound repeated CFG analysis, as in the runs-based unroller.
    const MAX_LADDERS: usize = 64;
    let headers: Vec<_> = analysis
        .loops
        .loops()
        .rev()
        .map(|lp| analysis.loops.loop_header(lp))
        .filter(|&h| func.loop_unroll_hint(h) == LoopUnrollHint::Always)
        .take(MAX_LADDERS)
        .collect();
    let mut changed = false;
    let mut candidates = Vec::new();
    for header in headers {
        if let Some(plan) = analysis.ladder(func, header) {
            emit_ladder(func, &plan, true);
            changed = true;
            analysis = LoopAnalysis::new(func);
        } else if analysis.rotation_candidate(func, header).is_some() {
            candidates.push(header);
        }
    }

    // Size builds skip general rotation. Try the candidates together on
    // one copy. If a rotation survives without a ladder, replay just the
    // successes once on clean IR. Never commit a speculative rotation alone.
    if candidates.is_empty() || func.dfg.num_insts() > MAX_GENERAL_FUNC_INSTS {
        return changed;
    }
    for _ in 0..2 {
        let mut trial = func.clone();
        let mut unused_rotation = false;
        candidates.retain(|&header| {
            let Some(body) = rotate_single_body(&mut trial, &analysis.dom, &analysis.loops, header)
            else {
                return false;
            };
            analysis = LoopAnalysis::new(&trial);
            let Some(plan) = analysis.ladder(&trial, body) else {
                unused_rotation = true;
                return false;
            };
            emit_ladder(&mut trial, &plan, true);
            analysis = LoopAnalysis::new(&trial);
            true
        });
        if candidates.is_empty() {
            break;
        }
        if !unused_rotation {
            *func = trial;
            return true;
        }
        analysis = LoopAnalysis::new(func);
    }
    changed
}

struct LoopAnalysis {
    cfg: ControlFlowGraph,
    dom: DomTree,
    loops: LoopTree,
}

impl LoopAnalysis {
    fn new(func: &Function) -> Self {
        let mut cfg = ControlFlowGraph::new();
        let mut dom = DomTree::new();
        let mut loops = LoopTree::new();
        cfg.compute(func);
        dom.compute(&cfg);
        loops.compute(&cfg, &dom);
        Self { cfg, dom, loops }
    }

    fn ladder(&self, func: &Function, header: BlockId) -> Option<BoundedPlan> {
        let lp = self.loops.loop_of_block(header)?;
        if self.loops.loop_header(lp) != header {
            return None;
        }
        let plan = plan_bounded(
            func,
            &self.cfg,
            &self.dom,
            &self.loops,
            lp,
            MAX_UNROLLED_INSTS,
            MAX_GENERAL_FUNC_INSTS,
        )?;
        // find_dominating_guard sets dispatch_needs_split only for an
        // exact unsigned start < end on the entry branch itself. A proof
        // from known bits or an earlier branch cannot authorize fusion.
        if !plan.dispatch_needs_split || !compact_dispatch(func, plan.start, plan.end) {
            return None;
        }
        let term = func.layout.last_inst_of(plan.entry)?;
        let br = func.dfg.downcast::<&Br>(term)?;
        (*br.nz_dest() == plan.exit || *br.z_dest() == plan.exit).then_some(plan)
    }

    fn rotation_candidate(&self, func: &Function, header: BlockId) -> Option<()> {
        let lp = self.loops.loop_of_block(header)?;
        let term = func.layout.last_inst_of(header)?;
        let br = func.dfg.downcast::<&Br>(term)?;
        let taken = self.loops.is_in_loop(*br.nz_dest(), lp);
        let (iv, end, _) = extract_unsigned_strict_lt(func, *br.cond(), taken)?;
        let phi = func.dfg.value_inst(iv)?;
        if func.layout.inst_block(phi) != header {
            return None;
        }
        let args = func.dfg.cast_phi(phi)?.args();
        let &(start, _) = args.iter().find(|(_, b)| !self.loops.is_in_loop(*b, lp))?;
        let &(next, _) = args.iter().find(|(_, b)| self.loops.is_in_loop(*b, lp))?;
        (args.len() == 2
            && is_iv_add_one(func, func.dfg.value_inst(next)?, iv)
            && compact_dispatch(func, start, end))
        .then_some(())
    }
}

// Use the stricter size-mode threshold for both presets. The table needs
// room for all the steps plus the zero-trip default.
fn compact_dispatch(func: &Function, start: ValueId, end: usize) -> bool {
    if func.dfg.value_ty(start) != Type::I256
        || end >= MAX_DENSE_ENTRIES
        || func.dfg.value_const_imm(start).is_some()
    {
        return false;
    }
    let upper = known_u64_upper_bound(func, start, 4);
    DenseJumpTableMode::Compact.admits_keys(end, upper)
        && upper.is_some_and(|n| n >= (end - 1) as u64)
}

/// Applies a verified [`BoundedPlan`], replacing the guarded runtime-start loop
/// with a `br_table` fallthrough ladder while preserving the outer guard,
/// taken-only setup, skip edge, and all exit semantics.
pub fn unroll_bounded(func: &mut Function, plan: &BoundedPlan) {
    emit_ladder(func, plan, false);
}

fn emit_ladder(func: &mut Function, plan: &BoundedPlan, fuse_guard: bool) {
    assert!(plan.end >= MIN_BOUNDED_END && plan.end <= MAX_BOUNDED_END);

    // 1. Allocate the dispatch block (if splitting a guarded `br` edge) and the
    //    `end` sequential ladder blocks right before `plan.header` in fallthrough order.
    let dispatch_block = if plan.dispatch_needs_split && !fuse_guard {
        let db = func.dfg.make_block();
        func.layout.insert_block_before(db, plan.header);
        db
    } else {
        plan.entry
    };

    let mut steps: Vec<BlockId> = Vec::with_capacity(plan.end);
    for _ in 0..plan.end {
        let step_block = func.dfg.make_block();
        func.layout.insert_block_before(step_block, plan.header);
        steps.push(step_block);
    }

    // 2. Populate each step block `k = 0..plan.end`.
    let mut prev_carry_outs: Vec<ValueId> = Vec::with_capacity(plan.carries.len());
    let mut last_vmap: FxHashMap<ValueId, ValueId> = FxHashMap::default();
    let latch_term = func
        .layout
        .last_inst_of(plan.latch)
        .expect("bounded latch terminated");
    let latch_attr = func.inst_attribution(latch_term);

    for (k, &step_block) in steps.iter().enumerate() {
        let mut vmap: FxHashMap<ValueId, ValueId> = FxHashMap::default();
        let mut known_consts: FxHashMap<ValueId, Immediate> = FxHashMap::default();

        // Bind `iv` to constant `k`.
        let iv_imm = Immediate::from_i256(I256::from(k as u64), plan.iv_ty);
        let iv_val = func.dfg.make_imm_value(iv_imm);
        vmap.insert(plan.iv, iv_val);
        known_consts.insert(plan.iv, iv_imm);

        // Bind all carried phis simultaneously:
        // - `step_0` receives each initial `seed` directly from `dispatch_block`.
        // - `step_k` (`k >= 1`) merges `(seed, dispatch_block)` and `(prev_out, steps[k - 1])`.
        if k == 0 {
            for carry in &plan.carries {
                vmap.insert(carry.result, carry.seed);
                if let Some(imm) = func.dfg.value_const_imm(carry.seed) {
                    known_consts.insert(carry.result, imm);
                }
            }
        } else {
            let prev_step = steps[k - 1];
            for (ci, carry) in plan.carries.iter().enumerate() {
                let prev_out = prev_carry_outs[ci];
                if carry.seed == prev_out {
                    vmap.insert(carry.result, carry.seed);
                    if let Some(imm) = func.dfg.value_const_imm(carry.seed) {
                        known_consts.insert(carry.result, imm);
                    }
                } else {
                    let mut args = PhiArgs::with_capacity(2);
                    args.push((carry.seed, dispatch_block));
                    args.push((prev_out, prev_step));
                    let new_phi = func.dfg.make_phi(args);
                    let phi_inst = func.dfg.make_inst(new_phi);
                    let phi_res = func.dfg.make_value(Value::Inst {
                        inst: phi_inst,
                        result_idx: 0,
                        ty: carry.ty,
                    });
                    func.dfg.attach_results(phi_inst, &[phi_res]);
                    func.layout.append_inst(phi_inst, step_block);
                    vmap.insert(carry.result, phi_res);
                }
            }
        }

        // Insert a temporary sentinel terminator so `clone_inst_before` inserts ahead of it.
        let sentinel = func
            .dfg
            .make_inst(Unreachable::new_unchecked(func.inst_set()));
        func.layout.append_inst(sentinel, step_block);

        for &inst in &plan.body {
            let results: SmallVec<[ValueId; 2]> =
                func.dfg.inst_results(inst).iter().copied().collect();
            if !results.is_empty() && func.dfg.has_value_semantics(inst) && !func.dfg.is_call(inst)
            {
                let simplified = {
                    let facts = MapConstFacts {
                        func,
                        known: &known_consts,
                    };
                    simplify_inst_with_facts(func, inst, &facts)
                };
                if simplified.results.len() == results.len()
                    && simplified.results.iter().all(|r| !r.is_no_change())
                {
                    for (res, sr) in results.into_iter().zip(simplified.results) {
                        match sr {
                            SimplifiedResult::Const(imm) => {
                                let imm_val = func.dfg.make_imm_value(imm);
                                vmap.insert(res, imm_val);
                                known_consts.insert(res, imm);
                            }
                            SimplifiedResult::Copy(orig_src) => {
                                let mapped = vmap.get(&orig_src).copied().unwrap_or(orig_src);
                                vmap.insert(res, mapped);
                                if let Some(&imm) = known_consts.get(&orig_src) {
                                    known_consts.insert(res, imm);
                                } else if let Some(imm) = func.dfg.value_const_imm(mapped) {
                                    known_consts.insert(res, imm);
                                }
                            }
                            SimplifiedResult::NoChange => unreachable!(),
                        }
                    }
                    continue;
                }
            }

            clone_inst_before(func, inst, sentinel, &mut vmap);
        }

        let next_dest = if k + 1 < plan.end {
            steps[k + 1]
        } else {
            plan.exit
        };
        let jump = Jump::new_unchecked(func.inst_set(), next_dest);
        func.dfg.replace_inst(sentinel, Box::new(jump));
        func.apply_inst_attribution(sentinel, &latch_attr);

        // Snapshot all carried next values simultaneously for `step_{k + 1}`.
        prev_carry_outs = plan
            .carries
            .iter()
            .map(|carry| vmap.get(&carry.next).copied().unwrap_or(carry.next))
            .collect();

        if k + 1 == plan.end {
            last_vmap = vmap;
        }
    }

    // A fused guard keeps the original zero-trip edge and its phi inputs.
    // Otherwise the dispatch only runs for start < end, so its last step
    // can occupy the default slot.
    let (explicit, default) = if fuse_guard {
        (plan.end, plan.exit)
    } else {
        (plan.end - 1, steps[plan.end - 1])
    };
    let mut table = Vec::with_capacity(explicit);
    for (k, &step_block) in steps.iter().enumerate().take(explicit) {
        let key_imm = Immediate::from_i256(I256::from(k as u64), plan.iv_ty);
        let key_val = func.dfg.make_imm_value(key_imm);
        table.push((key_val, step_block));
    }
    let br_table = BrTable::new_unchecked(func.inst_set(), plan.start, Some(default), table);

    let entry_term = func
        .layout
        .last_inst_of(plan.entry)
        .expect("entry block terminated");
    if plan.dispatch_needs_split && !fuse_guard {
        let disp_term = func.dfg.make_inst(br_table);
        func.layout.append_inst(disp_term, dispatch_block);
        let entry_attr = func.inst_attribution(entry_term);
        func.apply_inst_attribution(disp_term, &entry_attr);
        func.dfg
            .rewrite_branch_edge_dest(entry_term, plan.dispatch_edge, dispatch_block);
    } else {
        let entry_attr = func.inst_attribution(entry_term);
        func.dfg.replace_inst(entry_term, Box::new(br_table));
        func.apply_inst_attribution(entry_term, &entry_attr);
    }

    // 4. Repair all exit phis and any dominated direct external uses BEFORE
    //    deleting the old loop blocks.
    let last_step = steps[plan.end - 1];
    let exit_phis: Vec<InstId> = iter_phis_in_block(func, plan.exit).collect();
    for phi_inst in exit_phis {
        let orig_args: Vec<(ValueId, BlockId)> =
            func.dfg.cast_phi(phi_inst).expect("phi").args().to_vec();
        let mut changed = false;
        let mut new_args = PhiArgs::with_capacity(orig_args.len());
        for (val, pred) in orig_args {
            if pred == plan.header {
                let mapped = last_vmap.get(&val).copied().unwrap_or(val);
                new_args.push((mapped, last_step));
                changed = true;
            } else {
                new_args.push((val, pred));
            }
        }
        if changed {
            func.dfg.edit_phi(phi_inst, |phi| {
                *phi.args_mut() = new_args;
            });
        }
    }

    for &user in &plan.direct_exit_users {
        if !func.layout.is_inst_inserted(user) {
            continue;
        }
        if func.dfg.is_phi(user) {
            func.dfg.edit_phi(user, |phi| {
                for (val, _) in phi.args_mut() {
                    if let Some(&mapped) = last_vmap.get(val) {
                        *val = mapped;
                    }
                }
            });
        } else {
            let mut cloned = func.dfg.clone_inst(user);
            cloned.for_each_value_mut(&mut |op| {
                if let Some(&mapped) = last_vmap.get(op) {
                    *op = mapped;
                }
            });
            func.dfg.replace_inst(user, cloned);
        }
    }

    // 5. Clear consumed loop-unroll hints and delete the unreachable old loop.
    func.set_loop_unroll_hint(plan.header, LoopUnrollHint::Auto);
    if let Some(be) = plan.backedge {
        func.set_loop_unroll_hint(be, LoopUnrollHint::Auto);
    }

    let mut old_blocks = SmallVec::<[BlockId; 2]>::new();
    old_blocks.push(plan.header);
    if let Some(be) = plan.backedge {
        old_blocks.push(be);
    }
    {
        let mut editor = CfgEditor::new(func);
        editor.delete_blocks_unreachable(&old_blocks);
    }

    // 6. Clean up any trivial phis in ladder steps and exit.
    for &step_block in steps.iter().skip(1) {
        if func.layout.is_block_inserted(step_block) {
            simplify_trivial_phis_in_block(func, step_block);
        }
    }
    if func.layout.is_block_inserted(plan.exit) {
        simplify_trivial_phis_in_block(func, plan.exit);
    }
}
