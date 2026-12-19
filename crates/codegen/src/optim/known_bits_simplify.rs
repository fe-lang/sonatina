use std::cell::{Cell, OnceCell};

use rustc_hash::FxHashMap;
use sonatina_ir::{
    BlockId, ControlFlowGraph, Function, I256, Immediate, InstId, Type, U256, Value, ValueId,
    inst::{
        BinaryInstKind, InstClassKind,
        arith::{Sar, Shr},
        control_flow::Br,
        evm::EvmByte,
        logic::And,
    },
};

use sonatina_triple::Architecture;

use crate::{
    analysis::{
        known_bits::{KnownBits, type_bits, type_mask},
        scalar_facts::ScalarFacts,
    },
    domtree::DomTree,
    loop_analysis::LoopTree,
    object::lowering::{StepFacts, StepKind},
    range_analysis::{
        NormalizedCond, RangeAnalysis, RangeEnv, RangeFact, fact_for_value, normalize_condition,
    },
};

use super::{
    simplify_expr::{
        ExprFactProvider, SimplifiedResult, nontrivial_pow2_shift, simplify_binary_with_facts,
        simplify_unary_with_same_inner,
    },
    steps::StepLog,
};

pub struct KnownBitsSimplify {
    plans: Vec<RewritePlan>,
    /// Rewrites that hold only for the bits uses read. A rewrite from
    /// `plans` can give a value uses that read more of it, as
    /// `shl 8 (shr 8 x)` -> `x` does, so these wait for a round without one.
    demand_plans: Vec<RewritePlan>,
}

#[derive(Clone, Copy)]
enum RewritePlan {
    Const {
        inst: InstId,
        result: ValueId,
        imm: Immediate,
    },
    Copy {
        inst: InstId,
        result: ValueId,
        replacement: ValueId,
    },
}

#[derive(Clone, Copy)]
enum ResolvedReplacement {
    Const(Immediate),
    Copy(ValueId),
}

struct LocalExprFacts<'a, 'b> {
    func: &'a Function,
    scalar_facts: &'b ScalarFacts<'a, 'b>,
    range_env: Option<&'b RangeEnv>,
    /// Whether a query found a range fact.
    ranged: &'b Cell<bool>,
    guard_block: Option<BlockId>,
    flow: &'b OnceCell<(ControlFlowGraph, DomTree)>,
}

impl ExprFactProvider for LocalExprFacts<'_, '_> {
    fn known_imm(&self, v: ValueId) -> Option<Immediate> {
        self.func.dfg.value_imm(v)
    }

    fn known_bits(&self, func: &Function, v: ValueId) -> KnownBits {
        if let Some(imm) = self.known_imm(v) {
            return KnownBits::from_imm(imm);
        }

        debug_assert_eq!(func.dfg.value_ty(v), self.func.dfg.value_ty(v));
        self.scalar_facts.known_bits(v)
    }

    fn known_zero_in(&self, func: &Function, value: ValueId, mask: U256) -> bool {
        if self.known_bits(func, value).all_zero_in(mask) {
            return true;
        }
        let Some(mut child) = self.guard_block else {
            return false;
        };
        let (cfg, dom) = self.flow.get_or_init(|| control_flow(func));
        // Use only facts on the unique incoming edge of a dominator.
        // Never put a path-specific result in the function-wide bits cache.
        for _ in 0..8 {
            let Some(parent) = dom.idom_of(child) else {
                break;
            };
            if cfg.pred_edges_as_slice(child).len() == 1
                && let Some(term) = func.layout.last_inst_of(parent)
                && let Some(br) = func.dfg.downcast::<&Br>(term)
                && let Some(zero) = zero_on_edge(func, br, child)
                && proves_zero(func, zero, value, mask, 4)
            {
                return true;
            }
            child = parent;
        }
        false
    }

    fn range(&self, value: ValueId) -> Option<RangeFact> {
        let fact = self.range_env.and_then(|env| env.get(&value).copied());
        self.ranged.set(self.ranged.get() || fact.is_some());
        fact
    }
}

fn control_flow(func: &Function) -> (ControlFlowGraph, DomTree) {
    let mut cfg = ControlFlowGraph::new();
    cfg.compute(func);
    let mut dom = DomTree::new();
    dom.compute(&cfg);
    (cfg, dom)
}

fn zero_on_edge(func: &Function, br: &Br, child: BlockId) -> Option<ValueId> {
    let taken = *br.nz_dest() == child;
    match normalize_condition(func, &RangeEnv::default(), *br.cond()) {
        NormalizedCond::ZeroTest { value, invert } if taken != invert => Some(value),
        NormalizedCond::Compare {
            kind,
            lhs,
            rhs,
            invert,
        } if matches!(kind, BinaryInstKind::Eq | BinaryInstKind::Ne)
            && (taken ^ invert) == (kind == BinaryInstKind::Eq) =>
        {
            if func.dfg.value_imm(rhs).is_some_and(Immediate::is_zero) {
                Some(lhs)
            } else if func.dfg.value_imm(lhs).is_some_and(Immediate::is_zero) {
                Some(rhs)
            } else {
                None
            }
        }
        _ => None,
    }
}

// A zero OR proves both inputs zero. A zero logical shift proves just
// the input bits it retained. Bound the walk even on shared expression DAGs.
fn proves_zero(func: &Function, zero: ValueId, value: ValueId, mask: U256, depth: u8) -> bool {
    if zero == value {
        return true;
    }
    if depth == 0 {
        return false;
    }
    let Some(inst) = func.dfg.value_inst(zero) else {
        return false;
    };
    let data = func.dfg.inst(inst);
    let InstClassKind::Binary(kind) = data.kind() else {
        return false;
    };
    let [lhs, rhs] = data.collect_values()[..] else {
        return false;
    };
    if kind == BinaryInstKind::Or {
        return proves_zero(func, lhs, value, mask, depth - 1)
            || proves_zero(func, rhs, value, mask, depth - 1);
    }
    if rhs != value {
        return false;
    }
    let Some(shift) = func.dfg.value_imm(lhs) else {
        return false;
    };
    let ty = func.dfg.value_ty(value);
    let count = shift.as_i256().to_u256();
    if count >= U256::from(type_bits(ty)) {
        return false;
    }
    let bits = type_mask(ty);
    let kept = match kind {
        BinaryInstKind::Shl => bits >> count.as_usize(),
        BinaryInstKind::Shr => bits << count.as_usize(),
        _ => return false,
    };
    (kept & mask) == mask
}

impl KnownBitsSimplify {
    pub fn new() -> Self {
        Self {
            plans: Vec::new(),
            demand_plans: Vec::new(),
        }
    }

    pub fn run(&mut self, func: &mut Function) -> bool {
        self.simplify(func, true, None)
    }

    /// Machine steps certify inverse shifts with value-wide bits. A dominating
    /// guard proves a property at one use only, so use it before machine lowering.
    pub(crate) fn run_machine(&mut self, func: &mut Function, steps: Option<&mut StepLog>) -> bool {
        self.simplify(func, false, steps)
    }

    fn simplify(
        &mut self,
        func: &mut Function,
        use_guards: bool,
        mut steps: Option<&mut StepLog>,
    ) -> bool {
        let mut changed = false;
        loop {
            let (round_changed, deferred) = self.run_round(func, use_guards, steps.as_deref_mut());
            changed |= round_changed;
            if !deferred {
                return changed;
            }
        }
    }

    /// One round of rewrites from the same facts. Returns whether it changed
    /// `func`, and whether it left rewrites from demanded bits for a round
    /// with fresh facts.
    fn run_round(
        &mut self,
        func: &mut Function,
        use_guards: bool,
        mut steps: Option<&mut StepLog>,
    ) -> (bool, bool) {
        self.plans.clear();
        self.demand_plans.clear();

        let scalar_facts = ScalarFacts::new(func);
        let mut range_analysis = None;
        let flow = OnceCell::new();
        if has_integral_and(func) || has_variable_shift(func) {
            let (cfg, dom) = flow.get_or_init(|| control_flow(func));
            let mut lpt = LoopTree::new();
            lpt.compute(cfg, dom);

            let mut analysis = RangeAnalysis::default();
            analysis.compute(func, cfg, dom, &lpt);
            range_analysis = Some(analysis);
        }

        let mut counts = Vec::new();
        let mut divisions = Vec::new();
        let mut byte_tables = Vec::new();
        // Whether a rewrite of `plans` may rest on a range fact.
        let mut ranged_plans = false;
        let blocks: Vec<_> = func.layout.iter_block().collect();
        for block in blocks {
            let mut range_env = range_analysis
                .as_ref()
                .filter(|analysis| analysis.is_reachable(block))
                .map(|analysis| analysis.entry_env(block).clone());
            let mut block_byte_tables = Vec::new();
            let mut packed_counts: FxHashMap<I256, u32> = FxHashMap::default();

            for inst in func.layout.iter_inst(block) {
                let ranged = Cell::new(false);
                let facts = LocalExprFacts {
                    func,
                    scalar_facts: &scalar_facts,
                    range_env: range_env.as_ref(),
                    ranged: &ranged,
                    guard_block: use_guards.then_some(block),
                    flow: &flow,
                };
                if let Some(plan) = signed_pow2_division(func, &scalar_facts, inst) {
                    divisions.push(plan);
                }
                match self.plan_inst(func, &facts, inst) {
                    Some((plan, false)) => {
                        self.plans.push(plan);
                        ranged_plans |= ranged.get();
                    }
                    Some((plan, true)) => self.demand_plans.push(plan),
                    None => {
                        if let Some(cand) = evm_byte_table_select(func, &scalar_facts, inst) {
                            *packed_counts.entry(cand.packed.as_i256()).or_insert(0) += 1;
                            block_byte_tables.push(cand);
                        }
                    }
                }
                if let Some(range_env) = range_env.as_ref()
                    && let Some(count) = bounded_shift_count(func, range_env, inst)
                {
                    counts.push(count);
                }

                if let Some(analysis) = &range_analysis
                    && let Some(range_env) = range_env.as_mut()
                    && !func.dfg.is_phi(inst)
                {
                    analysis.transfer_inst(func, range_env, inst);
                }
            }

            for cand in block_byte_tables {
                if packed_counts
                    .get(&cand.packed.as_i256())
                    .copied()
                    .unwrap_or(0)
                    >= EVM_BYTE_TABLE_MIN_CACHED_USES
                {
                    byte_tables.push((cand.inst, cand.bit, cand.packed));
                }
            }
        }

        let has_rewrites = !self.plans.is_empty() || !byte_tables.is_empty();
        let deferred = has_rewrites && !self.demand_plans.is_empty();
        // Rewrites from demanded bits apply only in a round without others.
        let from_demand = !has_rewrites && !self.demand_plans.is_empty();
        if from_demand {
            std::mem::swap(&mut self.plans, &mut self.demand_plans);
        }
        let facts = steps.is_some().then(|| StepFacts {
            known_bits: scalar_facts.known_bits.export(func),
            demanded_bits: from_demand.then(|| scalar_facts.demanded_bits.export()),
            ranges: range_analysis
                .as_ref()
                .filter(|_| (ranged_plans && !from_demand) || !counts.is_empty())
                .map(|analysis| analysis.export(func)),
            ..StepFacts::default()
        });

        // These replacements retain the dividend and its full value semantics.
        // Later aliases therefore update their operands just like other users.
        let divided = !divisions.is_empty();
        for (inst, shift, arithmetic) in divisions {
            let dividend = func.dfg.inst(inst).collect_values()[0];
            let count = func.dfg.make_imm_value(shift);
            let replacement: Box<dyn sonatina_ir::Inst> = if arithmetic {
                Box::new(Sar::new_unchecked(func.inst_set(), count, dividend))
            } else {
                Box::new(Shr::new_unchecked(func.inst_set(), count, dividend))
            };
            func.dfg.replace_inst(inst, replacement);
        }
        let byte_tabled = !byte_tables.is_empty();
        for (inst, bit, packed) in byte_tables {
            let table = func.dfg.make_imm_value(packed);
            let replacement: Box<dyn sonatina_ir::Inst> =
                Box::new(EvmByte::new_unchecked(func.inst_set(), bit, table));
            func.dfg.replace_inst(inst, replacement);
        }
        let masked = !counts.is_empty();
        for (inst, count, mask) in counts {
            mask_shift_count(func, inst, count, mask);
        }

        let changed = masked || divided || byte_tabled || !self.plans.is_empty();
        let resolved = resolve_replacements(&self.plans);
        for &plan in &self.plans {
            apply_plan(func, plan, &resolved);
        }

        for plan in self.plans.drain(..) {
            remove_rewritten_inst(func, plan);
        }
        StepLog::step(&mut steps, 0, StepKind::KnownBitsSimplify, func, facts);

        (changed, deferred)
    }

    fn plan_inst(
        &self,
        func: &Function,
        facts: &LocalExprFacts<'_, '_>,
        inst: InstId,
    ) -> Option<(RewritePlan, bool)> {
        let [result] = func.dfg.inst_results(inst) else {
            return None;
        };
        let inst_data = func.dfg.inst(inst);
        let mut from_demand = false;
        let simplified = match inst_data.kind() {
            InstClassKind::Unary(kind) => {
                let args = inst_data.collect_values();
                let [arg] = args.as_slice() else {
                    return None;
                };

                simplify_unary_with_same_inner(kind, *arg, |arg, expected| {
                    let sonatina_ir::Value::Inst { inst, .. } = func.dfg.value(arg) else {
                        return None;
                    };
                    if !matches!(func.dfg.inst(*inst).kind(), InstClassKind::Unary(inner) if inner == expected)
                    {
                        return None;
                    }

                    let inner_values = func.dfg.inst(*inst).collect_values();
                    let [inner_arg] = inner_values.as_slice() else {
                        return None;
                    };
                    Some(*inner_arg)
                })
            }
            InstClassKind::Binary(BinaryInstKind::And)
                if masks_native_shift_counts(func, *result) =>
            {
                SimplifiedResult::NoChange
            }
            InstClassKind::Binary(kind) => {
                let args = inst_data.collect_values();
                let [lhs, rhs] = args.as_slice() else {
                    return None;
                };
                // A shift can discard every unknown bit of a nonconstant input.
                // Require an exact result across the full width, independent of its users.
                let shared = if matches!(kind, BinaryInstKind::Shr | BinaryInstKind::Shl)
                    && let Some(imm) = facts
                        .known_bits(func, *result)
                        .exact_imm(func.dfg.value_ty(*result))
                {
                    SimplifiedResult::Const(imm)
                } else {
                    simplify_binary_with_facts(func, kind, *lhs, *rhs, facts)
                };
                if !shared.is_no_change() {
                    shared
                } else {
                    from_demand = true;
                    simplify_binary_with_demanded_bits(
                        func,
                        kind,
                        *lhs,
                        *rhs,
                        func.dfg.inst_result(inst)?,
                        facts,
                    )
                }
            }
            InstClassKind::Cast(_) => SimplifiedResult::NoChange,
            InstClassKind::Phi | InstClassKind::Opaque => SimplifiedResult::NoChange,
        };

        let plan = match simplified {
            SimplifiedResult::Const(imm) if imm.ty() == func.dfg.value_ty(*result) => {
                RewritePlan::Const {
                    inst,
                    result: *result,
                    imm,
                }
            }
            SimplifiedResult::Copy(replacement)
                if func.dfg.value_ty(replacement) == func.dfg.value_ty(*result) =>
            {
                RewritePlan::Copy {
                    inst,
                    result: *result,
                    replacement,
                }
            }
            SimplifiedResult::Const(_) | SimplifiedResult::Copy(_) => return None,
            SimplifiedResult::NoChange => return None,
        };
        Some((plan, from_demand))
    }
}

/// Signed division by a positive power of two needs no rounding correction
/// when the dividend is nonnegative, or all discarded bits are known zero.
/// Use the existing facts query and retain the dividend.
fn signed_pow2_division(
    func: &Function,
    facts: &ScalarFacts<'_, '_>,
    inst: InstId,
) -> Option<(InstId, Immediate, bool)> {
    if !matches!(
        func.dfg.inst(inst).kind(),
        InstClassKind::Binary(BinaryInstKind::Sdiv | BinaryInstKind::EvmSdiv)
    ) {
        return None;
    }
    let [lhs, rhs] = func.dfg.inst(inst).collect_values()[..] else {
        return None;
    };
    let ty = func.dfg.value_ty(lhs);
    if !ty.is_integral()
        || (func.ctx().triple.architecture == Architecture::Evm && ty != Type::I256)
    {
        return None;
    }
    let divisor = func.dfg.value_imm(rhs)?;
    let shift = nontrivial_pow2_shift(divisor)?;
    let width = type_bits(ty);
    if shift >= usize::from(width - 1) {
        return None;
    }
    let bits = facts.known_bits(lhs);
    let arithmetic = if bits.all_zero_in(U256::one() << (width - 1)) {
        false
    } else if bits.all_zero_in((U256::one() << shift) - 1) {
        true
    } else {
        return None;
    };
    if (arithmetic && func.inst_set().has_sar().is_none())
        || (!arithmetic && func.inst_set().has_shr().is_none())
    {
        return None;
    }
    Some((
        inst,
        Immediate::from_i256(I256::from(shift), ty),
        arithmetic,
    ))
}

const EVM_BYTE_TABLE_MIN_CACHED_USES: u32 = 4;

#[derive(Clone, Copy)]
struct EvmByteTableCandidate {
    inst: InstId,
    bit: ValueId,
    packed: Immediate,
}

/// Rewrites a 1-bit affine/bitwise selection of two `u8` constants into an EVM
/// `BYTE` lookup:
///
///   `op(c0, mul(bit, d))`  or  `op(c0, shl(s, bit))`
///       -> `evm_byte(bit, (v0 << 248) | (v1 << 240))`
///
/// when `known_bits(bit)` proves `bit in {0, 1}`, both outcomes `v0 = op(c0, 0)`
/// and `v1 = op(c0, d)` fit in `0..=255`, the inner `mul`/`shl` has no other
/// uses, and the packed table is reused enough times in the same block that
/// stackify's hot-immediate cache amortizes materialization to a single `DUP`.
fn evm_byte_table_select(
    func: &Function,
    facts: &ScalarFacts<'_, '_>,
    inst: InstId,
) -> Option<EvmByteTableCandidate> {
    if func.ctx().triple.architecture != Architecture::Evm
        || func.inst_set().has_gep().is_some()
        || func.inst_set().has_evm_byte().is_none()
    {
        return None;
    }

    let InstClassKind::Binary(kind) = func.dfg.inst(inst).kind() else {
        return None;
    };
    if !matches!(
        kind,
        BinaryInstKind::Add | BinaryInstKind::Sub | BinaryInstKind::Or | BinaryInstKind::Xor
    ) {
        return None;
    }

    let [result] = func.dfg.inst_results(inst) else {
        return None;
    };
    if func.dfg.value_ty(*result) != Type::I256 {
        return None;
    }

    let [lhs, rhs] = func.dfg.inst(inst).collect_values()[..] else {
        return None;
    };
    let (c0, scaled) = match (func.dfg.value_imm(lhs), func.dfg.value_imm(rhs)) {
        (Some(imm), None) => (imm.as_i256().to_u256(), rhs),
        (None, Some(imm)) if kind != BinaryInstKind::Sub => (imm.as_i256().to_u256(), lhs),
        _ => return None,
    };

    if func.dfg.users_num(scaled) != 1 {
        return None;
    }
    let Value::Inst {
        inst: scaled_inst, ..
    } = func.dfg.value(scaled)
    else {
        return None;
    };
    let [s_lhs, s_rhs] = func.dfg.inst(*scaled_inst).collect_values()[..] else {
        return None;
    };
    let (bit, delta) = match func.dfg.inst(*scaled_inst).kind() {
        InstClassKind::Binary(BinaryInstKind::Mul) => {
            match (func.dfg.value_imm(s_lhs), func.dfg.value_imm(s_rhs)) {
                (Some(imm), None) => (s_rhs, imm.as_i256().to_u256()),
                (None, Some(imm)) => (s_lhs, imm.as_i256().to_u256()),
                _ => return None,
            }
        }
        InstClassKind::Binary(BinaryInstKind::Shl) => {
            let shift = func.dfg.value_imm(s_lhs)?.as_i256().to_u256();
            if shift.is_zero() || shift >= U256::from(256u32) {
                return None;
            }
            (s_rhs, U256::one() << shift.as_usize())
        }
        _ => return None,
    };
    if delta <= U256::one() {
        return None;
    }

    let bits = facts.known_bits(bit);
    if bits.exact_imm(Type::I256).is_some() || !bits.all_zero_in(!U256::one()) {
        return None;
    }

    let v0 = c0;
    let v1 = match kind {
        BinaryInstKind::Add => c0.overflowing_add(delta).0,
        BinaryInstKind::Sub => c0.overflowing_sub(delta).0,
        BinaryInstKind::Or => c0 | delta,
        BinaryInstKind::Xor => c0 ^ delta,
        _ => unreachable!(),
    };
    let max_byte = U256::from(u8::MAX);
    if v0 > max_byte || v1 > max_byte || v0 == v1 {
        return None;
    }
    if (v0.is_zero() && v1 == U256::one()) || (v0 == U256::one() && v1.is_zero()) {
        return None;
    }

    let packed = (v0 << 248) | (v1 << 240);
    Some(EvmByteTableCandidate {
        inst,
        bit,
        packed: Immediate::I256(I256::from(packed)),
    })
}

fn has_variable_shift(func: &Function) -> bool {
    func.layout.iter_block().any(|block| {
        func.layout.iter_inst(block).any(|inst| {
            matches!(
                func.dfg.inst(inst).kind(),
                InstClassKind::Binary(
                    BinaryInstKind::Shl | BinaryInstKind::Shr | BinaryInstKind::Sar
                )
            ) && func
                .dfg
                .value_imm(func.dfg.inst(inst).collect_values()[0])
                .is_none()
        })
    })
}

/// A shift whose variable count range analysis proves below the width, as
/// in `if n < 256 { x << n }`, with the mask `width - 1` its count can take.
/// Masking makes the bound visible to known bits, so a native backend skips
/// its handling of oversized counts; EVM shifts handle them natively, so the
/// mask would only cost there.
fn bounded_shift_count(
    func: &Function,
    env: &RangeEnv,
    inst: InstId,
) -> Option<(InstId, ValueId, Immediate)> {
    if matches!(func.ctx().triple.architecture, Architecture::Evm)
        || !matches!(
            func.dfg.inst(inst).kind(),
            InstClassKind::Binary(BinaryInstKind::Shl | BinaryInstKind::Shr | BinaryInstKind::Sar)
        )
    {
        return None;
    }
    let [count, _] = func.dfg.inst(inst).collect_values()[..] else {
        return None;
    };
    let ty = func.dfg.value_ty(count);
    if !ty.is_integral() || func.dfg.value_imm(count).is_some() {
        return None;
    }
    let width = U256::from(type_bits(ty));
    let mask = Immediate::from_i256(I256::from(width - 1), ty);
    let already_masked = func.dfg.value_inst(count).is_some_and(|def| {
        func.dfg.inst(def).kind() == InstClassKind::Binary(BinaryInstKind::And)
            && func.dfg.inst(def).collect_values().iter().any(|&operand| {
                func.dfg
                    .value_imm(operand)
                    .is_some_and(|imm| imm.as_i256().to_u256() < width)
            })
    });
    (!already_masked && fact_for_value(func, env, count).unsigned.hi < width)
        .then_some((inst, count, mask))
}

/// Whether every use of `value` is the count of a native shift. Such a mask
/// stays even when range analysis makes it redundant: known bits, which
/// native lowering uses, see the bound only through it.
fn masks_native_shift_counts(func: &Function, value: ValueId) -> bool {
    !matches!(func.ctx().triple.architecture, Architecture::Evm)
        && func.dfg.users_num(value) > 0
        && func.dfg.users(value).all(|&user| {
            matches!(
                func.dfg.inst(user).kind(),
                InstClassKind::Binary(
                    BinaryInstKind::Shl | BinaryInstKind::Shr | BinaryInstKind::Sar
                )
            ) && func.dfg.inst(user).collect_values()[0] == value
        })
}

/// Rewrites the count of `inst` to `count & mask`.
fn mask_shift_count(func: &mut Function, inst: InstId, count: ValueId, mask: Immediate) {
    let mask = func.dfg.make_imm_value(mask);
    let ty = func.dfg.value_ty(count);
    let and = func
        .dfg
        .make_inst(And::new_unchecked(func.inst_set(), count, mask));
    let masked = func.dfg.make_value(Value::Inst {
        inst: and,
        result_idx: 0,
        ty,
    });
    func.dfg.attach_result(and, masked);
    func.layout.insert_inst_before(and, inst);
    func.propagate_inst_attribution(and, inst);
    let mut data = func.dfg.clone_inst(inst);
    let mut first = true;
    data.for_each_value_mut(&mut |operand| {
        if first {
            *operand = masked;
            first = false;
        }
    });
    func.dfg.replace_inst(inst, data);
}

fn has_integral_and(func: &Function) -> bool {
    func.layout.iter_block().any(|block| {
        func.layout.iter_inst(block).any(|inst| {
            let [result] = func.dfg.inst_results(inst) else {
                return false;
            };
            func.dfg.inst(inst).kind() == InstClassKind::Binary(BinaryInstKind::And)
                && func.dfg.value_ty(*result).is_integral()
        })
    })
}

impl Default for KnownBitsSimplify {
    fn default() -> Self {
        Self::new()
    }
}

fn simplify_binary_with_demanded_bits(
    func: &Function,
    kind: BinaryInstKind,
    lhs: ValueId,
    rhs: ValueId,
    result: ValueId,
    facts: &LocalExprFacts<'_, '_>,
) -> SimplifiedResult {
    // The bits of the result an operand can change, from its known bits.
    let changed: fn(Type, KnownBits) -> U256 = match kind {
        BinaryInstKind::And => |ty, bits| type_mask(ty) & !bits.known_one,
        BinaryInstKind::Or | BinaryInstKind::Xor => |ty, bits| type_mask(ty) & !bits.known_zero,
        _ => return SimplifiedResult::NoChange,
    };
    simplify_copy_when_only_undemanded_bits_change(func, lhs, rhs, result, facts, changed)
        .or_else(|| {
            simplify_copy_when_only_undemanded_bits_change(func, rhs, lhs, result, facts, changed)
        })
        .map_or(SimplifiedResult::NoChange, SimplifiedResult::Copy)
}

/// `value` when `other` changes only bits of the result that no use reads,
/// as in `or (shl 64 (zext a)) (zext b)` read only above bit 64.
fn simplify_copy_when_only_undemanded_bits_change(
    func: &Function,
    value: ValueId,
    other: ValueId,
    result: ValueId,
    facts: &LocalExprFacts<'_, '_>,
    changed: fn(Type, KnownBits) -> U256,
) -> Option<ValueId> {
    let changed = changed(func.dfg.value_ty(value), facts.known_bits(func, other));
    (facts.scalar_facts.demanded_bits(result) & changed == U256::zero()).then_some(value)
}

fn resolve_replacements(plans: &[RewritePlan]) -> FxHashMap<ValueId, ResolvedReplacement> {
    let rewrites: FxHashMap<_, _> = plans
        .iter()
        .copied()
        .map(|plan| {
            (
                plan.result(),
                match plan {
                    RewritePlan::Const { imm, .. } => ResolvedReplacement::Const(imm),
                    RewritePlan::Copy { replacement, .. } => ResolvedReplacement::Copy(replacement),
                },
            )
        })
        .collect();
    let mut resolved = FxHashMap::default();

    for &result in rewrites.keys() {
        resolve_replacement(result, &rewrites, &mut resolved);
    }

    resolved
}

fn resolve_replacement(
    result: ValueId,
    rewrites: &FxHashMap<ValueId, ResolvedReplacement>,
    resolved: &mut FxHashMap<ValueId, ResolvedReplacement>,
) -> ResolvedReplacement {
    if let Some(&replacement) = resolved.get(&result) {
        return replacement;
    }

    let replacement = match rewrites[&result] {
        ResolvedReplacement::Const(imm) => ResolvedReplacement::Const(imm),
        ResolvedReplacement::Copy(value) if rewrites.contains_key(&value) => {
            debug_assert_ne!(value, result, "rewrite cycle on {result:?}");
            resolve_replacement(value, rewrites, resolved)
        }
        ResolvedReplacement::Copy(value) => ResolvedReplacement::Copy(value),
    };
    resolved.insert(result, replacement);
    replacement
}

fn apply_plan(
    func: &mut Function,
    plan: RewritePlan,
    resolved: &FxHashMap<ValueId, ResolvedReplacement>,
) {
    if !func.dfg.has_value(plan.result()) {
        return;
    }

    match resolved[&plan.result()] {
        ResolvedReplacement::Const(imm) => {
            let replacement = func.dfg.make_imm_value(imm);
            func.dfg.change_to_alias(plan.result(), replacement);
        }
        ResolvedReplacement::Copy(replacement) => {
            func.dfg.change_to_alias(plan.result(), replacement);
        }
    }
}

fn remove_rewritten_inst(func: &mut Function, plan: RewritePlan) {
    let inst = plan.inst();
    if !func.layout.is_inst_inserted(inst) {
        return;
    }

    func.layout.remove_inst(inst);
    func.erase_inst(inst);
}

impl RewritePlan {
    fn inst(self) -> InstId {
        match self {
            RewritePlan::Const { inst, .. } | RewritePlan::Copy { inst, .. } => inst,
        }
    }

    fn result(self) -> ValueId {
        match self {
            RewritePlan::Const { result, .. } | RewritePlan::Copy { result, .. } => result,
        }
    }
}

#[cfg(test)]
mod tests {
    use sonatina_ir::{
        Linkage, Signature, Type,
        builder::ModuleBuilder,
        func_cursor::InstInserter,
        inst::{
            arith::{Add, Mul, Shl},
            control_flow::Return,
            logic::And,
        },
        ir_writer::FuncWriter,
        isa::{Isa, evm::EvmMachine},
        module::ModuleCtx,
    };
    use sonatina_triple::{Architecture, EvmVersion, OperatingSystem, TargetTriple, Vendor};

    use super::*;

    fn osaka_triple() -> TargetTriple {
        TargetTriple::new(
            Architecture::Evm,
            Vendor::Ethereum,
            OperatingSystem::Evm(EvmVersion::Osaka),
        )
    }

    #[test]
    fn folds_shift_only_if_all_surviving_bits_are_known() {
        // Retain exactly the fixed bits, then leave one unknown bit in play.
        for (ty, mask, bits, op, count, expected) in [
            ("i256", 1023, 3072, "shr", 10, Some(3)),
            ("i256", 1023, 3072, "shr", 9, None),
            ("i32", 0xffff0000u32, 3, "shl", 16, Some(196608)),
            ("i32", 0xffff0000, 3, "shl", 15, None),
        ] {
            let parsed = sonatina_parser::parse_module(&format!(
                r#"
target = "evm-ethereum-osaka"
func public %f(v0.{ty}) -> {ty} {{
block0:
    v1.{ty} = and v0 {mask}.{ty};
    v2.{ty} = or v1 {bits}.{ty};
    v3.{ty} = {op} {count}.{ty} v2;
    return v3;
}}
"#
            ))
            .unwrap();
            let f = parsed.debug.func_order[0];
            parsed.module.func_store.modify(f, |func| {
                KnownBitsSimplify::new().run(func);
                let ir = FuncWriter::new(f, func).dump_string();
                if let Some(value) = expected {
                    assert!(ir.contains(&format!("return {value}.{ty}")), "{ir}");
                } else {
                    assert!(ir.contains(&format!("= {op} ")), "{ir}");
                }
            });
        }
    }

    #[test]
    fn evm_byte_table_rewrites_1bit_mul_and_repeated_shl_on_machine_ir() {
        let mb = ModuleBuilder::new(ModuleCtx::new(&EvmMachine::new(osaka_triple())));
        let f = mb
            .declare_function(Signature::new(
                "f",
                Linkage::Public,
                &[Type::I256],
                &[Type::I256],
            ))
            .unwrap();
        let is = EvmMachine::new(osaka_triple()).inst_set();
        let mut fb = mb.func_builder::<InstInserter>(f);
        let b0 = fb.append_block();
        fb.switch_to_block(b0);
        let arg = fb.args()[0];
        let one = fb.make_imm_value(Immediate::from_i256(I256::from(1u64), Type::I256));
        let c18 = fb.make_imm_value(Immediate::from_i256(I256::from(18u64), Type::I256));
        let c40 = fb.make_imm_value(Immediate::from_i256(I256::from(40u64), Type::I256));
        let c4 = fb.make_imm_value(Immediate::from_i256(I256::from(4u64), Type::I256));
        let c32 = fb.make_imm_value(Immediate::from_i256(I256::from(32u64), Type::I256));
        let c3 = fb.make_imm_value(Immediate::from_i256(I256::from(3u64), Type::I256));

        let bit = fb.insert_inst(And::new_unchecked(is, arg, one), Type::I256);

        // 4 repeated mul+add selections with the same (0x28, 0x3a) table.
        let mut acc = fb.make_imm_value(Immediate::from_i256(I256::from(0u64), Type::I256));
        for _ in 0..4 {
            let scaled = fb.insert_inst(Mul::new_unchecked(is, bit, c18), Type::I256);
            let mul_sel = fb.insert_inst(Add::new_unchecked(is, c40, scaled), Type::I256);
            acc = fb.insert_inst(Add::new_unchecked(is, acc, mul_sel), Type::I256);
        }

        // 4 repeated shl+add selections with the same (0x20, 0x30) table.
        for _ in 0..4 {
            let sh = fb.insert_inst(Shl::new_unchecked(is, c4, bit), Type::I256);
            let sel = fb.insert_inst(Add::new_unchecked(is, c32, sh), Type::I256);
            acc = fb.insert_inst(Add::new_unchecked(is, acc, sel), Type::I256);
        }

        // Non-1-bit value (2 bits) must NOT be rewritten.
        let two_bit = fb.insert_inst(And::new_unchecked(is, arg, c3), Type::I256);
        let wide_scaled = fb.insert_inst(Mul::new_unchecked(is, two_bit, c18), Type::I256);
        let wide_add = fb.insert_inst(Add::new_unchecked(is, c40, wide_scaled), Type::I256);
        let out = fb.insert_inst(Add::new_unchecked(is, acc, wide_add), Type::I256);
        fb.insert_inst_no_result(Return::new_single(is, out));
        fb.seal_all();
        fb.finish();
        let module = mb.build();

        module.func_store.modify(f, |func| {
            assert!(KnownBitsSimplify::new().run(func));
            let dumped = FuncWriter::new(f, func).dump_string();
            assert_eq!(
                dumped.matches("evm_byte").count(),
                8,
                "expected 4 cached mul-table + 4 cached shl-table rewrites:\n{dumped}"
            );
            assert!(
                dumped.contains("mul v"),
                "non-1-bit mul must remain untouched:\n{dumped}"
            );
        });
    }

    #[test]
    fn evm_byte_table_skips_single_use_and_high_level_ir() {
        // Single-use `shl + add` and `mul + add` on machine IR should not be rewritten.
        let mb = ModuleBuilder::new(ModuleCtx::new(&EvmMachine::new(osaka_triple())));
        let f = mb
            .declare_function(Signature::new(
                "g",
                Linkage::Public,
                &[Type::I256],
                &[Type::I256],
            ))
            .unwrap();
        let is = EvmMachine::new(osaka_triple()).inst_set();
        let mut fb = mb.func_builder::<InstInserter>(f);
        let b0 = fb.append_block();
        fb.switch_to_block(b0);
        let arg = fb.args()[0];
        let one = fb.make_imm_value(Immediate::from_i256(I256::from(1u64), Type::I256));
        let c4 = fb.make_imm_value(Immediate::from_i256(I256::from(4u64), Type::I256));
        let c18 = fb.make_imm_value(Immediate::from_i256(I256::from(18u64), Type::I256));
        let c32 = fb.make_imm_value(Immediate::from_i256(I256::from(32u64), Type::I256));
        let c40 = fb.make_imm_value(Immediate::from_i256(I256::from(40u64), Type::I256));
        let bit = fb.insert_inst(And::new_unchecked(is, arg, one), Type::I256);
        let sh = fb.insert_inst(Shl::new_unchecked(is, c4, bit), Type::I256);
        let sel1 = fb.insert_inst(Add::new_unchecked(is, c32, sh), Type::I256);
        let mul = fb.insert_inst(Mul::new_unchecked(is, bit, c18), Type::I256);
        let sel2 = fb.insert_inst(Add::new_unchecked(is, c40, mul), Type::I256);
        let out = fb.insert_inst(Add::new_unchecked(is, sel1, sel2), Type::I256);
        fb.insert_inst_no_result(Return::new_single(is, out));
        fb.seal_all();
        fb.finish();
        let module = mb.build();

        module.func_store.modify(f, |func| {
            assert!(!KnownBitsSimplify::new().run(func));
        });

        // High-level EVM IR (which has `gep`) must defer `evm_byte` until machine IR.
        let hi_parsed = sonatina_parser::parse_module(
            r#"
target = "evm-ethereum-osaka"

func public %h(v0.i256) -> i256 {
block0:
    v1.i256 = and v0 1.i256;
    v2.i256 = mul v1 18.i256;
    v3.i256 = add 40.i256 v2;
    v4.i256 = mul v1 18.i256;
    v5.i256 = add 40.i256 v4;
    v6.i256 = mul v1 18.i256;
    v7.i256 = add 40.i256 v6;
    v8.i256 = mul v1 18.i256;
    v9.i256 = add 40.i256 v8;
    v10.i256 = add v3 v5;
    v11.i256 = add v7 v9;
    v12.i256 = add v10 v11;
    return v12;
}
"#,
        )
        .expect("parses");
        let f = hi_parsed.debug.func_order[0];
        hi_parsed.module.func_store.modify(f, |func| {
            assert!(!KnownBitsSimplify::new().run(func));
        });
    }
}
