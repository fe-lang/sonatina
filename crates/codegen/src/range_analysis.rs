use std::collections::VecDeque;

use cranelift_entity::SecondaryMap;
use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::{SmallVec, smallvec};
use sonatina_ir::{
    BlockId, ControlFlowGraph, Function, I256, Immediate, InstDowncast, InstId, Type, U256, Value,
    ValueId,
    inst::{
        BinaryInstKind, CastInstKind, InstClassKind, UnaryInstKind,
        control_flow::BranchKind,
        evm::{
            EvmCalldataSize, EvmCodeSize, EvmExtCodeSize, EvmMalloc, EvmMloadBytes, EvmMsize,
            EvmReturnDataSize,
        },
        logic::Select,
    },
};

use crate::{
    analysis::known_bits::low_mask,
    bitset::BitSet,
    domtree::{DomTree, DominatorTreeTraversable},
    liveness::Liveness,
    loop_analysis::LoopTree,
    object::lowering::{RangeFacts, ValueRange},
};

pub type RangeEnv = FxHashMap<ValueId, RangeFact>;

const LOOP_WIDEN_CAP: u8 = 4;

/// Descending sweeps over a widened fixpoint. Widening jumps a loop header's
/// bounds to the type extrema; recomputing each entry from its predecessors
/// recovers the bounds the loop's own exit tests impose on its back edges,
/// such as `i < n` for a counter `i`.
const NARROWING_SWEEPS: usize = 2;

#[derive(Clone, Debug, Default)]
pub struct RangeAnalysis {
    entry_envs: SecondaryMap<BlockId, RangeEnv>,
    exit_envs: SecondaryMap<BlockId, RangeEnv>,
    reachable: SecondaryMap<BlockId, bool>,
    initialized: SecondaryMap<BlockId, bool>,
    orders: Orders,
}

/// Orders of values that the IR proves whatever their ranges.
#[derive(Clone, Debug, Default)]
struct Orders {
    /// The `sub` and `usubo` instructions whose minuend is at least their
    /// subtrahend, unsigned.
    guarded_subs: FxHashSet<InstId>,
    /// Each induction variable `induction_starts` finds, with the value it
    /// starts at.
    starts: FxHashMap<ValueId, ValueId>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RangeFact {
    pub unsigned: UnsignedInterval,
    pub signed: SignedInterval,
    pub low_bits: LowBits,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UnsignedInterval {
    pub lo: U256,
    pub hi: U256,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SignedInterval {
    pub lo: I256,
    pub hi: I256,
}

/// A value's low `bits` bits, `residue`: the value is congruent to `residue`
/// modulo `2**bits`, as a counter that starts at zero and steps by eight is
/// modulo eight. `bits == 0` knows nothing. Arithmetic wraps modulo
/// `2**width`, which only a power of two divides, so only a power-of-two
/// congruence survives a wrapping add or multiply.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct LowBits {
    pub bits: u16,
    pub residue: U256,
}

impl RangeAnalysis {
    pub fn compute(
        &mut self,
        func: &Function,
        cfg: &ControlFlowGraph,
        dom: &DomTree,
        lpt: &LoopTree,
    ) {
        self.entry_envs.clear();
        self.exit_envs.clear();
        self.reachable.clear();
        self.initialized.clear();
        let starts = induction_starts(func, cfg, dom);
        self.orders = Orders {
            guarded_subs: guarded_subtractions(func, cfg, dom, &starts),
            starts,
        };

        let Some(entry) = cfg.entry() else {
            return;
        };

        let static_reachable = cfg.reachable_blocks();
        let mut rpo: Vec<_> = cfg.post_order().collect();
        rpo.reverse();
        let (keep_entry, keep_exit) = kept_values(func, cfg, &rpo);

        let mut worklist = VecDeque::new();
        let mut queued = SecondaryMap::<BlockId, bool>::default();
        let mut revisit_count = SecondaryMap::<BlockId, u8>::default();
        let mut widened = false;

        for &block in &rpo {
            if static_reachable[block] {
                worklist.push_back(block);
                queued[block] = true;
            }
        }

        while let Some(block) = worklist.pop_front() {
            queued[block] = false;

            let old_reachable = self.reachable[block];
            let old_initialized = self.initialized[block];

            let Some(mut new_entry) = compute_block_entry(
                func,
                cfg,
                block,
                entry,
                &self.exit_envs,
                &self.reachable,
                &self.orders,
            ) else {
                if old_reachable || old_initialized {
                    self.reachable[block] = false;
                    self.initialized[block] = false;
                    self.entry_envs[block].clear();
                    self.exit_envs[block].clear();
                    enqueue_succs(cfg, block, &mut worklist, &mut queued);
                }
                continue;
            };

            new_entry.retain(|value, _| keep_entry[block].contains(*value));
            if old_initialized {
                revisit_count[block] = revisit_count[block].saturating_add(1);
            }
            if is_loop_header(lpt, block) && revisit_count[block] > LOOP_WIDEN_CAP {
                new_entry = widen_env(func, &self.entry_envs[block], &new_entry);
                widened = true;
            }

            let entry_changed = !old_initialized || new_entry != self.entry_envs[block];
            let reachability_changed = !old_reachable;
            if !entry_changed && !reachability_changed {
                continue;
            }

            self.entry_envs[block] = new_entry.clone();
            self.reachable[block] = true;
            self.initialized[block] = true;

            let mut new_exit = simulate_block_from_entry(func, block, &new_entry, &self.orders);
            new_exit.retain(|value, _| keep_exit[block].contains(*value));
            let exit_changed = new_exit != self.exit_envs[block];
            if exit_changed {
                self.exit_envs[block] = new_exit;
            }

            if exit_changed || reachability_changed {
                enqueue_succs(cfg, block, &mut worklist, &mut queued);
            }
        }

        // Each step recomputes one block from environments that already
        // cover every execution, so it covers every execution too: the
        // sweeps need no monotonicity and stop after a fixed count. A block
        // the fixpoint left unreachable stays so.
        if !widened {
            return;
        }
        for _ in 0..NARROWING_SWEEPS {
            let mut changed = false;
            for &block in &rpo {
                if !self.reachable[block] {
                    continue;
                }
                let Some(mut new_entry) = compute_block_entry(
                    func,
                    cfg,
                    block,
                    entry,
                    &self.exit_envs,
                    &self.reachable,
                    &self.orders,
                ) else {
                    self.reachable[block] = false;
                    self.initialized[block] = false;
                    self.entry_envs[block].clear();
                    self.exit_envs[block].clear();
                    changed = true;
                    continue;
                };
                new_entry.retain(|value, _| keep_entry[block].contains(*value));
                if new_entry == self.entry_envs[block] {
                    continue;
                }
                let mut new_exit = simulate_block_from_entry(func, block, &new_entry, &self.orders);
                new_exit.retain(|value, _| keep_exit[block].contains(*value));
                self.exit_envs[block] = new_exit;
                self.entry_envs[block] = new_entry;
                changed = true;
            }
            if !changed {
                break;
            }
        }
    }

    /// The solution, of the blocks of `func`.
    pub(crate) fn export(&self, func: &Function) -> RangeFacts {
        let mut facts = RangeFacts::default();
        for block in func.layout.iter_block() {
            if !self.reachable[block] {
                facts.unreachable.push(block);
                continue;
            }
            let mut env: Vec<_> = self.entry_envs[block]
                .iter()
                .map(|(&value, fact)| ValueRange {
                    value,
                    unsigned: (fact.unsigned.lo, fact.unsigned.hi),
                    signed: (fact.signed.lo, fact.signed.hi),
                })
                .collect();
            env.sort_unstable_by_key(|range| range.value);
            facts.entry.push((block, env));
        }
        facts.guarded_subs = self.orders.guarded_subs.iter().copied().collect();
        facts.guarded_subs.sort_unstable();
        facts.induction_starts = self
            .orders
            .starts
            .iter()
            .map(|(&iv, &start)| (iv, start))
            .collect();
        facts.induction_starts.sort_unstable();
        facts
    }

    pub fn entry_env(&self, block: BlockId) -> &RangeEnv {
        &self.entry_envs[block]
    }

    pub fn exit_env(&self, block: BlockId) -> &RangeEnv {
        &self.exit_envs[block]
    }

    /// Keep the facts of one incoming edge separate from the joined facts.
    pub(crate) fn incoming_env(
        &self,
        func: &Function,
        pred: BlockId,
        block: BlockId,
    ) -> Option<RangeEnv> {
        if !self.is_reachable(pred) {
            return None;
        }
        let refined = refine_edge(func, pred, block, self.exit_env(pred), &self.orders)?;
        let mut env = refined.clone();
        let edges = [(pred, refined)];
        let index = FxHashMap::from_iter([(pred, 0)]);
        apply_phi_entry_facts(func, block, &edges, &index, &mut env);
        Some(env)
    }

    pub fn is_reachable(&self, block: BlockId) -> bool {
        self.reachable[block]
    }

    /// Whether dominating unsigned bounds (direct or split across an
    /// offset), the subtrahend's definition or an induction start prove
    /// that this `sub` or `usubo` cannot wrap. See [`RangeFacts::guarded_subs`].
    pub fn is_guarded_sub(&self, inst: InstId) -> bool {
        self.orders.guarded_subs.contains(&inst)
    }

    pub(crate) fn transfer_inst(&self, func: &Function, env: &mut RangeEnv, inst: InstId) {
        transfer_inst(func, env, inst, &self.orders);
    }

    /// Whether `cond` holds in `env`, if the facts decide it.
    pub(crate) fn condition_truth(
        &self,
        func: &Function,
        env: &RangeEnv,
        cond: ValueId,
    ) -> Option<bool> {
        match normalize_condition(func, env, cond) {
            NormalizedCond::Constant(value) => Some(value),
            NormalizedCond::Compare {
                kind,
                lhs,
                rhs,
                invert,
            } => compare_truth_in_env(func, env, kind, lhs, rhs, &self.orders)
                .map(|truth| truth ^ invert),
            NormalizedCond::ZeroTest { value, invert } => {
                zero_test_truth_in_env(func, env, value).map(|truth| truth ^ invert)
            }
            NormalizedCond::Value { value, invert } => {
                exact_bool(func, env, value).map(|truth| truth ^ invert)
            }
        }
    }
}

/// The phis that are at least a value they start at, unsigned: every
/// incoming value of such a phi is the start, the phi itself, or the phi plus
/// an immediate, by an `add` or as the sum of a `uaddo`, that cannot wrap on
/// its edge. A bound on the phi that the edge's branch, or a branch into a
/// block between the phi's block and the edge on the dominator tree, proves
/// keeps the sum from wrapping, as `c < n` does for `c + 1` and `c <= 9` for
/// `c + 7`, and so does the `uaddo`'s overflow flag being false there. A bound
/// on the sum proves nothing: `c + 1 < n` holds when the sum wraps to zero.
/// Edges from unreachable predecessors, which never run, pass nothing, so a
/// phi of an unreachable block has no start.
///
/// Each time the phi's block runs, the phi is then at least the start, as
/// induction over its runs shows, if the start keeps its value from one run
/// to the next. It does: the predecessor that first reaches the block passes
/// the start, so the block does not dominate the start's definition, and a
/// run of that definition after the block last ran would reach the edges
/// back to it, and the phi's uses, on a path around the block. So the phi is
/// at least the start wherever both are defined. A constant start is left to
/// the phi's range.
fn induction_starts(
    func: &Function,
    cfg: &ControlFlowGraph,
    dom: &DomTree,
) -> FxHashMap<ValueId, ValueId> {
    let mut starts = FxHashMap::default();
    for block in func.layout.iter_block() {
        // The conditions of the branches that hold on the edge from a
        // predecessor `block` dominates, with their values: the
        // predecessor's own branch, and those entering the single-predecessor
        // blocks on the dominator tree between it and `block`, which run each
        // time after `block` before the edge is taken.
        let mut edge_conds = FxHashMap::<BlockId, SmallVec<[(ValueId, bool); 4]>>::default();
        for inst in func.layout.iter_inst(block) {
            let Some(phi) = func.dfg.cast_phi(inst) else {
                break;
            };
            let Some(iv) = func.dfg.inst_result(inst) else {
                continue;
            };
            let ty = func.dfg.value_ty(iv);
            if !ty.is_integral() {
                continue;
            }
            let mut steps_without_wrap = |value: ValueId, pred: BlockId| {
                let Some(inst) = func.dfg.value_inst(value) else {
                    return false;
                };
                let InstClassKind::Binary(BinaryInstKind::Add | BinaryInstKind::Uaddo) =
                    func.dfg.inst(inst).kind()
                else {
                    return false;
                };
                let step = match *func.dfg.inst(inst).collect_values().as_slice() {
                    [lhs, rhs] if lhs == iv => rhs,
                    [lhs, rhs] if rhs == iv => lhs,
                    _ => return false,
                };
                let Some(step) = func.dfg.value_const_imm(step) else {
                    return false;
                };
                if func.dfg.inst_result_at(inst, 0) != Some(value) {
                    return false;
                }
                // The sum cannot wrap where `iv` is at most `room`.
                let room = unsigned_max(ty) - imm_to_unsigned(step);
                let overflow = func.dfg.inst_result_at(inst, 1);
                let conds = edge_conds.entry(pred).or_insert_with(|| {
                    let mut conds: SmallVec<_> =
                        branch_condition(func, pred, block).into_iter().collect();
                    let mut child = pred;
                    while child != block
                        && let Some(parent) = dom.idom_of(child)
                    {
                        if cfg.preds_of(child).eq([&parent])
                            && let Some(cond) = branch_condition(func, parent, child)
                        {
                            conds.push(cond);
                        }
                        child = parent;
                    }
                    conds
                });
                conds.iter().any(|&(cond, taken)| {
                    match normalize_condition(func, &RangeEnv::default(), cond) {
                        NormalizedCond::Value { value, invert } => {
                            Some(value) == overflow && taken == invert
                        }
                        NormalizedCond::Compare {
                            kind,
                            lhs,
                            rhs,
                            invert,
                        } => {
                            let (bound, strict) = match (kind, taken != invert) {
                                (BinaryInstKind::Lt, true) if lhs == iv => (rhs, true),
                                (BinaryInstKind::Le, true) if lhs == iv => (rhs, false),
                                (BinaryInstKind::Lt, false) if rhs == iv => (lhs, false),
                                (BinaryInstKind::Le, false) if rhs == iv => (lhs, true),
                                _ => return false,
                            };
                            match func.dfg.value_const_imm(bound).map(imm_to_unsigned) {
                                Some(bound) if strict => bound.saturating_sub(U256::one()) <= room,
                                Some(bound) => bound <= room,
                                None => strict && unsigned_max(ty) - U256::one() <= room,
                            }
                        }
                        _ => false,
                    }
                })
            };
            let mut start = None;
            if phi.args().iter().all(|&(value, pred)| {
                !dom.is_reachable(pred)
                    || value == iv
                    || steps_without_wrap(value, pred)
                    || *start.get_or_insert(value) == value
            }) && let Some(start) = start
                && func.dfg.value_const_imm(start).is_none()
            {
                starts.insert(iv, start);
            }
        }
    }
    starts
}

/// The condition of `from`'s two-way branch, with its value on the edge to
/// `to`, if `to` is one of its two destinations.
fn branch_condition(func: &Function, from: BlockId, to: BlockId) -> Option<(ValueId, bool)> {
    let term = func.layout.last_inst_of(from)?;
    let BranchKind::Br(br) = func.dfg.branch_info(term)?.branch_kind() else {
        return None;
    };
    let (nz, z) = (*br.nz_dest(), *br.z_dest());
    (nz != z && (nz == to || z == to)).then(|| (*br.cond(), nz == to))
}

/// Find subtractions with `lhs >= rhs` in one dominator walk. In addition
/// to direct comparisons, a false OR or a true AND proves both operands'
/// outcomes. Keep bounds separate until the use, so `total >= k` and
/// `total - k >= base` can occur in either order or on the same edge.
/// Both must still hold to conclude `total >= base + k`.
fn guarded_subtractions(
    func: &Function,
    cfg: &ControlFlowGraph,
    dom: &DomTree,
    starts: &FxHashMap<ValueId, ValueId>,
) -> FxHashSet<InstId> {
    let mut guarded = FxHashSet::default();
    let Some(entry) = func.layout.entry_block() else {
        return guarded;
    };
    if !func
        .layout
        .iter_block()
        .any(|block| func.layout.iter_inst(block).any(|inst| is_sub(func, inst)))
    {
        return guarded;
    }

    let mut tree = DominatorTreeTraversable::default();
    tree.compute(dom);
    // Counts preserve nested copies of the same guard. For each value
    // also keep the strongest constant lower bound on this path.
    let mut guards = FxHashMap::<Guard, usize>::default();
    let mut minima = LowerBounds::default();
    let mut pending = vec![(entry, None)];
    while let Some((block, exiting)) = pending.pop() {
        if let Some(relations) = exiting {
            for relation in relations {
                if let Guard::Direct(lhs, rhs) = relation
                    && func.dfg.value_imm(rhs).is_some()
                {
                    minima.get_mut(&lhs).unwrap().pop();
                }
                let count = guards.get_mut(&relation).unwrap();
                *count -= 1;
                if *count == 0 {
                    guards.remove(&relation);
                }
            }
            continue;
        }
        let relations = edge_relations(func, cfg, dom, block).unwrap_or_default();
        for &relation in &relations {
            *guards.entry(relation).or_default() += 1;
            if let Guard::Direct(lhs, rhs) = relation
                && let Some(imm) = func.dfg.value_imm(rhs)
            {
                let stack = minima.entry(lhs).or_default();
                let bound = imm_to_unsigned(imm).max(stack.last().copied().unwrap_or_default());
                stack.push(bound);
            }
        }
        pending.push((block, Some(relations)));
        pending.extend(tree.children_of(block).iter().map(|&child| (child, None)));

        for inst in func.layout.iter_inst(block) {
            if is_sub(func, inst)
                && let [lhs, rhs] = func.dfg.inst(inst).collect_values().as_slice()
                && (guards.contains_key(&Guard::Direct(*lhs, *rhs))
                    || offset_guard(func, &minima, *lhs, *rhs)
                        .is_some_and(|key| guards.contains_key(&key))
                    || is_bounded_by(func, *rhs, *lhs)
                    || starts.get(lhs) == Some(rhs))
            {
                guarded.insert(inst);
            }
        }
    }
    guarded
}

/// Whether `value` is at most `bound` by its definition, unsigned: `x % y`
/// is at most `x`, also for a zero `y`, and `x & y` is at most either
/// operand. The divisor bounds a remainder only when it is nonzero, so it
/// bounds nothing here.
fn is_bounded_by(func: &Function, value: ValueId, bound: ValueId) -> bool {
    func.dfg.value_inst(value).is_some_and(|inst| {
        let args = func.dfg.inst(inst).collect_values();
        match func.dfg.inst(inst).kind() {
            InstClassKind::Binary(BinaryInstKind::Umod | BinaryInstKind::EvmUmod) => {
                args.first() == Some(&bound)
            }
            InstClassKind::Binary(BinaryInstKind::And) => args.contains(&bound),
            _ => false,
        }
    })
}

fn is_sub(func: &Function, inst: InstId) -> bool {
    matches!(
        func.dfg.inst(inst).kind(),
        InstClassKind::Binary(BinaryInstKind::Sub | BinaryInstKind::Usubo)
    )
}

/// A dominating edge proves an unsigned ordering on these exact SSA values.
#[derive(Clone, Copy, Debug, Hash, PartialEq, Eq)]
enum Guard {
    Direct(ValueId, ValueId),
    // total - k >= base. This alone does not rule out wraparound.
    Remaining(ValueId, ValueId, U256),
}

type EdgeRelations = SmallVec<[Guard; 2]>;
type LowerBounds = FxHashMap<ValueId, SmallVec<[U256; 1]>>;

fn binary_args(
    func: &Function,
    value: ValueId,
    kind: BinaryInstKind,
) -> Option<(ValueId, ValueId)> {
    let inst = func.dfg.inst(func.dfg.value_inst(value)?);
    if !matches!(inst.kind(), InstClassKind::Binary(k) if k == kind) {
        return None;
    }
    let args = inst.collect_values();
    let [a, b] = args.as_slice() else { return None };
    Some((*a, *b))
}

// Fold at most two constant additions. Even a wrapping intermediate
// cannot invalidate the identity modulo the word size.
fn offset_guard(
    func: &Function,
    minima: &LowerBounds,
    total: ValueId,
    mut base: ValueId,
) -> Option<Guard> {
    let &min = minima.get(&total)?.last()?;
    let mut amount = U256::zero();
    for _ in 0..2 {
        let Some((a, b)) = binary_args(func, base, BinaryInstKind::Add) else {
            break;
        };
        let (operand, imm) = if let Some(c) = func.dfg.value_imm(b) {
            (a, c)
        } else if let Some(c) = func.dfg.value_imm(a) {
            (b, c)
        } else {
            break;
        };
        amount = amount.checked_add(imm_to_unsigned(imm))?;
        base = operand;
    }
    (!amount.is_zero() && min >= amount).then_some(Guard::Remaining(total, base, amount))
}

/// The unsigned bounds that the edge entering a single-predecessor
/// dominator child proves. Ordinary merges and loop headers with backedges
/// prove none.
fn edge_relations(
    func: &Function,
    cfg: &ControlFlowGraph,
    dom: &DomTree,
    child: BlockId,
) -> Option<EdgeRelations> {
    let parent = dom.idom_of(child)?;
    if !cfg.preds_of(child).eq([&parent]) {
        return None;
    }
    let (cond, taken) = branch_condition(func, parent, child)?;
    let kind = if taken {
        BinaryInstKind::And
    } else {
        BinaryInstKind::Or
    };
    if let Some((a, b)) = binary_args(func, cond, kind) {
        let mut guards = comparison_relations(func, a, taken).unwrap_or_default();
        if let Some(other) = comparison_relations(func, b, taken) {
            guards.extend(other);
        }
        return Some(guards);
    }
    comparison_relations(func, cond, taken)
}

fn comparison_relations(func: &Function, cond: ValueId, taken: bool) -> Option<EdgeRelations> {
    let inst = func.dfg.value_inst(cond)?;
    let InstClassKind::Binary(kind) = func.dfg.inst(inst).kind() else {
        return None;
    };
    let args = func.dfg.inst(inst).collect_values();
    let [a, b] = args.as_slice() else {
        return None;
    };
    // Deliberately unsigned and pairwise, with exact SSA operand identity.
    // No transitivity, signed reinterpretation or changed loop operands.
    let mut relations = EdgeRelations::new();
    let mut record = |lhs, rhs| {
        relations.push(Guard::Direct(lhs, rhs));
        if let Some((total, k)) = binary_args(func, lhs, BinaryInstKind::Sub)
            && let Some(imm) = func.dfg.value_imm(k)
        {
            relations.push(Guard::Remaining(total, rhs, imm_to_unsigned(imm)));
        }
    };
    match (kind, taken) {
        (BinaryInstKind::Lt | BinaryInstKind::Le, true)
        | (BinaryInstKind::Gt | BinaryInstKind::Ge, false) => record(*b, *a),
        (BinaryInstKind::Lt | BinaryInstKind::Le, false)
        | (BinaryInstKind::Gt | BinaryInstKind::Ge, true) => record(*a, *b),
        (BinaryInstKind::Eq, true) | (BinaryInstKind::Ne, false) => {
            record(*a, *b);
            record(*b, *a);
        }
        _ => return None,
    };
    Some(relations)
}

impl RangeFact {
    pub fn full_for(ty: Type) -> Self {
        debug_assert!(supports_range_facts(ty));
        Self {
            unsigned: UnsignedInterval {
                lo: U256::zero(),
                hi: unsigned_max(ty),
            },
            signed: SignedInterval {
                lo: signed_min(ty),
                hi: signed_max(ty),
            },
            low_bits: LowBits::default(),
        }
    }

    pub fn singleton(imm: Immediate) -> Self {
        let ty = imm.ty();
        debug_assert!(supports_range_facts(ty));
        let unsigned = imm_to_unsigned(imm);
        let signed = imm.as_i256();
        Self {
            unsigned: UnsignedInterval {
                lo: unsigned,
                hi: unsigned,
            },
            signed: SignedInterval {
                lo: signed,
                hi: signed,
            },
            low_bits: LowBits::new(type_bits(ty), unsigned),
        }
    }

    pub fn is_full_for(&self, ty: Type) -> bool {
        *self == Self::full_for(ty)
    }
}

fn supports_range_facts(ty: Type) -> bool {
    ty.is_integral() || ty.is_enum_tag()
}

impl UnsignedInterval {
    fn join(self, other: Self) -> Self {
        Self {
            lo: self.lo.min(other.lo),
            hi: self.hi.max(other.hi),
        }
    }

    fn intersect(self, other: Self) -> Option<Self> {
        let lo = self.lo.max(other.lo);
        let hi = self.hi.min(other.hi);
        (lo <= hi).then_some(Self { lo, hi })
    }
}

impl LowBits {
    fn new(bits: u16, residue: U256) -> Self {
        Self {
            bits,
            residue: residue & low_mask(bits),
        }
    }

    fn join(self, other: Self) -> Self {
        let agree = (self.residue ^ other.residue).trailing_zeros() as u16;
        Self::new(self.bits.min(other.bits).min(agree), self.residue)
    }

    fn add(self, other: Self) -> Self {
        let residue = self.residue.overflowing_add(other.residue).0;
        Self::new(self.bits.min(other.bits), residue)
    }

    fn sub(self, other: Self) -> Self {
        let residue = self.residue.overflowing_sub(other.residue).0;
        Self::new(self.bits.min(other.bits), residue)
    }

    /// `(r + a * 2**k) * (s + b * 2**l)` is `r * s` plus multiples of
    /// `2**(k + tz(s))`, `2**(l + tz(r))` and `2**(k + l)`.
    fn mul(self, other: Self, ty: Type) -> Self {
        let zeros = |low: Self| (low.residue.trailing_zeros() as u16).min(low.bits);
        let bits = (self.bits + zeros(other))
            .min(other.bits + zeros(self))
            .min(type_bits(ty));
        Self::new(bits, self.residue.overflowing_mul(other.residue).0)
    }

    /// A bit of `x & y` is known where both operands' bits are, or where
    /// either is a known zero.
    fn and(self, other: Self) -> Self {
        let zeros = |low: Self| low_mask(low.bits) & !low.residue;
        let known = (low_mask(self.bits) & low_mask(other.bits)) | zeros(self) | zeros(other);
        Self::new(
            (!known).trailing_zeros() as u16,
            self.residue & other.residue,
        )
    }

    fn shl(self, shift: u16, ty: Type) -> Self {
        Self::new(
            (self.bits + shift).min(type_bits(ty)),
            self.residue << usize::from(shift),
        )
    }

    fn trunc(self, ty: Type) -> Self {
        Self::new(self.bits.min(type_bits(ty)), self.residue)
    }
}

impl SignedInterval {
    fn join(self, other: Self) -> Self {
        Self {
            lo: self.lo.min(other.lo),
            hi: self.hi.max(other.hi),
        }
    }

    fn intersect(self, other: Self) -> Option<Self> {
        let lo = self.lo.max(other.lo);
        let hi = self.hi.min(other.hi);
        (lo <= hi).then_some(Self { lo, hi })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum NormalizedCond {
    Constant(bool),
    Compare {
        kind: BinaryInstKind,
        lhs: ValueId,
        rhs: ValueId,
        invert: bool,
    },
    ZeroTest {
        value: ValueId,
        invert: bool,
    },
    Value {
        value: ValueId,
        invert: bool,
    },
}

pub(crate) fn fact_for_value(func: &Function, env: &RangeEnv, value: ValueId) -> RangeFact {
    let ty = func.dfg.value_ty(value);
    debug_assert!(supports_range_facts(ty));

    if let Some(imm) = func.dfg.value_const_imm(value) {
        return RangeFact::singleton(imm);
    }

    env.get(&value)
        .copied()
        .unwrap_or_else(|| RangeFact::full_for(ty))
}

pub(crate) fn exact_immediate(
    func: &Function,
    env: &RangeEnv,
    value: ValueId,
) -> Option<Immediate> {
    if let Some(imm) = func.dfg.value_const_imm(value) {
        return Some(imm);
    }

    let ty = func.dfg.value_ty(value);
    if !supports_range_facts(ty) {
        return None;
    }

    let fact = env.get(&value).copied()?;
    if fact.unsigned.lo == fact.unsigned.hi {
        let imm = unsigned_imm(fact.unsigned.lo, ty);
        return range_contains_imm(fact, imm).then_some(imm);
    }
    if fact.signed.lo == fact.signed.hi {
        let imm = Immediate::from_i256(fact.signed.lo, ty);
        return range_contains_imm(fact, imm).then_some(imm);
    }
    None
}

fn simulate_block_from_entry(
    func: &Function,
    block: BlockId,
    entry: &RangeEnv,
    orders: &Orders,
) -> RangeEnv {
    let mut env = entry.clone();
    for inst in func.layout.iter_inst(block) {
        if func.dfg.is_phi(inst) {
            continue;
        }
        transfer_inst(func, &mut env, inst, orders);
    }
    env
}

fn transfer_inst(func: &Function, env: &mut RangeEnv, inst: InstId, orders: &Orders) {
    let kind = func.dfg.inst(inst).kind();
    match kind {
        InstClassKind::Cast(kind) => transfer_cast_inst(func, env, inst, kind),
        InstClassKind::Unary(UnaryInstKind::Snego) => transfer_snego_inst(func, env, inst),
        InstClassKind::Unary(UnaryInstKind::Not | UnaryInstKind::IsZero) => {
            transfer_bool_unary_inst(func, env, inst, kind)
        }
        // A count lies between zero and the width.
        InstClassKind::Unary(UnaryInstKind::Clz | UnaryInstKind::Ctz)
            if let Some(result) = func.dfg.inst_result(inst) =>
        {
            let ty = func.dfg.value_ty(result);
            let fact = unsigned_fact(U256::zero(), type_bits(ty).into(), ty);
            set_env_fact(func, env, result, fact);
        }
        InstClassKind::Binary(kind) => transfer_binary_inst(func, env, inst, kind, orders),
        // A selected value is one of its two.
        _ if let Some(select) = func.dfg.downcast::<&Select>(inst)
            && let Some(result) = func.dfg.inst_result(inst)
            && supports_range_facts(func.dfg.value_ty(result)) =>
        {
            let fact = join_facts(
                fact_for_value(func, env, *select.then_value()),
                fact_for_value(func, env, *select.else_value()),
                func.dfg.value_ty(result),
            );
            set_env_fact(func, env, result, fact);
        }
        _ => {
            match evm_mload_bytes_fact(func, env, inst).or_else(|| evm_byte_len_fact(func, inst)) {
                Some((result, fact)) => set_env_fact(func, env, result, fact),
                None => clear_inst_results(func, env, inst),
            }
        }
    }
}

fn evm_mload_bytes_fact(
    func: &Function,
    env: &RangeEnv,
    inst: InstId,
) -> Option<(ValueId, RangeFact)> {
    let load = func.dfg.downcast::<&EvmMloadBytes>(inst)?;
    let result = func.dfg.inst_result_at(inst, 0)?;
    let ty = func.dfg.value_ty(result);
    if !supports_range_facts(ty) {
        return None;
    }
    let len_hi = fact_for_value(func, env, *load.len()).unsigned.hi;
    if len_hi.is_zero() {
        return Some((result, RangeFact::singleton(Immediate::zero(ty))));
    }
    if len_hi < U256::from(32u8) {
        let bits = len_hi.as_usize() * 8;
        let hi = (U256::one() << bits) - U256::one();
        return Some((result, unsigned_fact(U256::zero(), hi, ty)));
    }
    None
}

/// Every byte length the EVM reports is below `2**62`. Gas is a `u64`, and
/// transaction data costs at least 4 gas per byte. Memory expansion costs
/// quadratic gas, which keeps memory below `2**42` bytes, and message-call
/// data and return data come from memory or from a precompile's input.
/// EIP-170 and EIP-3860 cap code. A result type too narrow for the bound
/// keeps only what fits it.
fn evm_byte_len_fact(func: &Function, inst: InstId) -> Option<(ValueId, RangeFact)> {
    let (set, data) = (func.inst_set(), func.dfg.inst(inst));
    let is_byte_len = <&EvmCalldataSize as InstDowncast>::downcast(set, data).is_some()
        || <&EvmReturnDataSize as InstDowncast>::downcast(set, data).is_some()
        || <&EvmCodeSize as InstDowncast>::downcast(set, data).is_some()
        || <&EvmExtCodeSize as InstDowncast>::downcast(set, data).is_some()
        || <&EvmMsize as InstDowncast>::downcast(set, data).is_some();
    let result = func.dfg.inst_result_at(inst, 0)?;
    let ty = func.dfg.value_ty(result);
    (is_byte_len && supports_range_facts(ty)).then(|| {
        let hi = (U256::one() << 62) - U256::one();
        let len = RangeFact {
            unsigned: UnsignedInterval {
                lo: U256::zero(),
                hi,
            },
            signed: SignedInterval {
                lo: I256::zero(),
                hi: I256::from(hi),
            },
            low_bits: LowBits::default(),
        };
        (result, trunc_fact(len, ty))
    })
}

pub(crate) fn checked_value_fact(
    func: &Function,
    env: &RangeEnv,
    inst: InstId,
) -> Option<RangeFact> {
    let value = func.dfg.inst_result_at(inst, 0)?;
    let ty = func.dfg.value_ty(value);

    match func.dfg.inst(inst).kind() {
        InstClassKind::Unary(UnaryInstKind::Snego) => {
            let args = func.dfg.inst(inst).collect_values();
            let [arg] = args.as_slice() else {
                return None;
            };
            let arg_fact = fact_for_value(func, env, *arg);
            prove_snego(arg_fact, ty)
                .then(|| plain_sub_fact(RangeFact::singleton(Immediate::zero(ty)), arg_fact, ty))
        }
        InstClassKind::Binary(kind) => {
            let args = func.dfg.inst(inst).collect_values();
            let [lhs, rhs] = args.as_slice() else {
                return None;
            };
            let lhs_fact = fact_for_value(func, env, *lhs);
            let rhs_fact = fact_for_value(func, env, *rhs);
            checked_binary_value_fact(kind, lhs_fact, rhs_fact, ty)
        }
        _ => None,
    }
}

fn checked_binary_value_fact(
    kind: BinaryInstKind,
    lhs: RangeFact,
    rhs: RangeFact,
    ty: Type,
) -> Option<RangeFact> {
    let safe = match kind {
        BinaryInstKind::Uaddo => prove_uaddo(lhs, rhs, ty),
        BinaryInstKind::Usubo => prove_usubo(lhs, rhs, ty),
        BinaryInstKind::Umulo => prove_umulo(lhs, rhs, ty),
        BinaryInstKind::Saddo => prove_saddo(lhs, rhs, ty),
        BinaryInstKind::Ssubo => prove_ssubo(lhs, rhs, ty),
        BinaryInstKind::Smulo => prove_smulo(lhs, rhs, ty),
        BinaryInstKind::EvmUdivo => prove_evm_udivo(rhs),
        BinaryInstKind::EvmUmodo => prove_evm_umodo(rhs),
        BinaryInstKind::EvmSdivo => prove_evm_sdivo(lhs, rhs, ty),
        BinaryInstKind::EvmSmodo => prove_evm_smodo(rhs),
        _ => return None,
    };
    if !safe {
        return None;
    }

    Some(match kind {
        BinaryInstKind::Uaddo | BinaryInstKind::Saddo => plain_add_fact(lhs, rhs, ty),
        BinaryInstKind::Usubo | BinaryInstKind::Ssubo => plain_sub_fact(lhs, rhs, ty),
        BinaryInstKind::Umulo | BinaryInstKind::Smulo => plain_mul_fact(lhs, rhs, ty),
        BinaryInstKind::EvmUdivo => evm_udiv_fact(lhs, rhs, ty),
        BinaryInstKind::EvmUmodo => evm_umod_fact(lhs, rhs, ty),
        BinaryInstKind::EvmSdivo | BinaryInstKind::EvmSmodo => RangeFact::full_for(ty),
        _ => unreachable!(),
    })
}

fn enqueue_succs(
    cfg: &ControlFlowGraph,
    block: BlockId,
    worklist: &mut VecDeque<BlockId>,
    queued: &mut SecondaryMap<BlockId, bool>,
) {
    for &succ in cfg.succs_of(block) {
        if !queued[succ] {
            queued[succ] = true;
            worklist.push_back(succ);
        }
    }
}

fn is_loop_header(lpt: &LoopTree, block: BlockId) -> bool {
    lpt.loop_of_block(block)
        .is_some_and(|lp| lpt.loop_header(lp) == block)
}

/// The values whose facts each block's entry and exit environments keep:
/// those live into or out of it, the arguments it passes to successors'
/// phis, the values its branch condition is read through, and the bases a
/// kept value is a constant offset of (`unsigned_base_offsets` reads their
/// facts). A fact about any other value cannot matter later, and keeping
/// every value's fact in every environment took memory in blocks times
/// values: gigabytes for one large function.
fn kept_values(
    func: &Function,
    cfg: &ControlFlowGraph,
    blocks: &[BlockId],
) -> (
    SecondaryMap<BlockId, BitSet<ValueId>>,
    SecondaryMap<BlockId, BitSet<ValueId>>,
) {
    let mut liveness = Liveness::new();
    liveness.compute(func, cfg);
    let mut keep_entry = SecondaryMap::<BlockId, BitSet<ValueId>>::default();
    let mut keep_exit = SecondaryMap::<BlockId, BitSet<ValueId>>::default();
    for &block in blocks {
        let condition = condition_values(func, block);
        let mut entry = liveness.block_live_ins(block).clone();
        let mut exit = liveness.block_live_outs(block).clone();
        for &value in &condition {
            entry.insert(value);
            exit.insert(value);
        }
        for &succ in cfg.succs_of(block) {
            for inst in func.layout.iter_inst(succ) {
                let Some(phi) = func.dfg.cast_phi(inst) else {
                    break;
                };
                for &(value, pred) in phi.args() {
                    if pred == block {
                        exit.insert(value);
                    }
                }
            }
        }
        close_over_offset_bases(func, &mut entry);
        close_over_offset_bases(func, &mut exit);
        keep_entry[block] = entry;
        keep_exit[block] = exit;
    }
    (keep_entry, keep_exit)
}

/// Adds to `values` the operand each one adds a constant to or subtracts
/// one from, and so on.
fn close_over_offset_bases(func: &Function, values: &mut BitSet<ValueId>) {
    let mut pending: Vec<_> = values.iter().collect();
    while let Some(value) = pending.pop() {
        let Some(inst) = func.dfg.value_inst(value) else {
            continue;
        };
        if !matches!(
            func.dfg.inst(inst).kind(),
            InstClassKind::Binary(BinaryInstKind::Add | BinaryInstKind::Sub)
        ) {
            continue;
        }
        let args = func.dfg.inst(inst).collect_values();
        if let [base, step] = args.as_slice()
            && func.dfg.value_imm(*step).is_some()
            && values.insert(*base)
        {
            pending.push(*base);
        }
    }
}

/// The values `normalize_condition` may read facts of for `block`'s branch:
/// its condition and what that is a negation, zero test or comparison of.
fn condition_values(func: &Function, block: BlockId) -> SmallVec<[ValueId; 8]> {
    let mut values = SmallVec::new();
    let Some(BranchKind::Br(br)) = func
        .layout
        .last_inst_of(block)
        .and_then(|term| func.dfg.branch_info(term))
        .map(|branch| branch.branch_kind())
    else {
        return values;
    };
    let mut pending: SmallVec<[ValueId; 8]> = smallvec![*br.cond()];
    while let Some(value) = pending.pop() {
        if values.contains(&value) || values.len() >= 32 {
            continue;
        }
        values.push(value);
        let Some(inst) = func.dfg.value_inst(value) else {
            continue;
        };
        let reads_through = match func.dfg.inst(inst).kind() {
            InstClassKind::Unary(UnaryInstKind::Not | UnaryInstKind::IsZero) => true,
            InstClassKind::Binary(kind) => is_compare(kind),
            _ => false,
        };
        if reads_through {
            pending.extend(func.dfg.inst(inst).collect_values());
        }
    }
    values
}

fn compute_block_entry(
    func: &Function,
    cfg: &ControlFlowGraph,
    block: BlockId,
    entry: BlockId,
    exit_envs: &SecondaryMap<BlockId, RangeEnv>,
    reachable: &SecondaryMap<BlockId, bool>,
    orders: &Orders,
) -> Option<RangeEnv> {
    // Every invocation reaches entry without traversing a CFG predecessor.
    // Joining that unconstrained edge with any backedges leaves no entry facts.
    // Entry phis are forbidden, so there are no initial phi facts to recover.
    if block == entry {
        return Some(RangeEnv::default());
    }

    let mut edge_envs = Vec::new();
    for &pred in cfg.preds_of(block) {
        if !reachable[pred] {
            continue;
        }
        let Some(refined) = refine_edge(func, pred, block, &exit_envs[pred], orders) else {
            continue;
        };
        edge_envs.push((pred, refined));
    }
    let pred_env_index: FxHashMap<_, _> = edge_envs
        .iter()
        .enumerate()
        .map(|(index, (pred, _))| (*pred, index))
        .collect();

    if edge_envs.is_empty() {
        return None;
    }

    let mut entry_env = if let Some((_, first)) = edge_envs.first() {
        first.clone()
    } else {
        RangeEnv::default()
    };
    for (_, env) in edge_envs.iter().skip(1) {
        entry_env = join_envs(func, &entry_env, env);
        if entry_env.is_empty() {
            break;
        }
    }

    apply_phi_entry_facts(func, block, &edge_envs, &pred_env_index, &mut entry_env);
    Some(entry_env)
}

fn apply_phi_entry_facts(
    func: &Function,
    block: BlockId,
    edge_envs: &[(BlockId, RangeEnv)],
    pred_env_index: &FxHashMap<BlockId, usize>,
    entry_env: &mut RangeEnv,
) {
    for inst in func.layout.iter_inst(block) {
        if !func.dfg.is_phi(inst) {
            break;
        }

        let Some(result) = func.dfg.inst_result(inst) else {
            continue;
        };
        let ty = func.dfg.value_ty(result);
        if !supports_range_facts(ty) {
            entry_env.remove(&result);
            continue;
        }

        let Some(phi) = func.dfg.cast_phi(inst) else {
            continue;
        };

        let mut joined = None;
        for &(incoming, pred) in phi.args() {
            let Some(&pred_env_index) = pred_env_index.get(&pred) else {
                continue;
            };
            let pred_env = &edge_envs[pred_env_index].1;
            let incoming_fact = fact_for_value(func, pred_env, incoming);
            joined = Some(match joined {
                Some(current) => join_facts(current, incoming_fact, ty),
                None => incoming_fact,
            });
        }

        if let Some(fact) = joined {
            set_env_fact(func, entry_env, result, fact);
        } else {
            entry_env.remove(&result);
        }
    }
}

fn refine_edge(
    func: &Function,
    pred: BlockId,
    succ: BlockId,
    env: &RangeEnv,
    orders: &Orders,
) -> Option<RangeEnv> {
    let term = func.layout.last_inst_of(pred)?;
    let branch = func.dfg.branch_info(term)?;

    match branch.branch_kind() {
        BranchKind::Jump(jump) => ((*jump.dest() == succ) as u8 == 1).then(|| env.clone()),
        BranchKind::Br(br) if br.nz_dest() == br.z_dest() => {
            // Both outcomes reach the same block, so neither constrains the edge.
            (*br.nz_dest() == succ).then(|| env.clone())
        }
        BranchKind::Br(br) => refine_br_edge(func, env, *br.cond(), succ == *br.nz_dest(), orders),
        BranchKind::BrTable(_) => Some(env.clone()),
    }
}

fn refine_br_edge(
    func: &Function,
    env: &RangeEnv,
    cond: ValueId,
    take_true_edge: bool,
    orders: &Orders,
) -> Option<RangeEnv> {
    match normalize_condition(func, env, cond) {
        NormalizedCond::Constant(value) => (value == take_true_edge).then(|| env.clone()),
        NormalizedCond::Value { value, invert } => {
            let effective = take_true_edge ^ invert;
            if let Some(value) = exact_bool(func, env, value) {
                (value == effective).then(|| env.clone())
            } else if func.dfg.value_ty(value) == Type::I1 {
                let mut refined = env.clone();
                set_env_fact(
                    func,
                    &mut refined,
                    value,
                    RangeFact::singleton(Immediate::from(effective)),
                );
                Some(refined)
            } else {
                Some(env.clone())
            }
        }
        NormalizedCond::Compare {
            kind,
            lhs,
            rhs,
            invert,
        } => refine_compare_edge(func, env, kind, lhs, rhs, take_true_edge ^ invert, orders),
        NormalizedCond::ZeroTest { value, invert } => {
            refine_zero_test_edge(func, env, value, take_true_edge ^ invert)
        }
    }
}

pub(crate) fn normalize_condition(
    func: &Function,
    env: &RangeEnv,
    mut value: ValueId,
) -> NormalizedCond {
    let mut invert = false;

    loop {
        if let Some(bool_value) = exact_bool(func, env, value) {
            return NormalizedCond::Constant(bool_value ^ invert);
        }

        let Some(inst) = func.dfg.value_inst(value) else {
            return NormalizedCond::Value { value, invert };
        };

        match func.dfg.inst(inst).kind() {
            InstClassKind::Unary(UnaryInstKind::Not) => {
                let args = func.dfg.inst(inst).collect_values();
                let [arg] = args.as_slice() else {
                    return NormalizedCond::Value { value, invert };
                };
                if func.dfg.value_ty(*arg) != Type::I1 {
                    return NormalizedCond::Value { value, invert };
                }
                value = *arg;
                invert = !invert;
            }
            InstClassKind::Unary(UnaryInstKind::IsZero) => {
                let args = func.dfg.inst(inst).collect_values();
                let [arg] = args.as_slice() else {
                    return NormalizedCond::Value { value, invert };
                };
                if func.dfg.value_ty(*arg) == Type::I1 {
                    value = *arg;
                    invert = !invert;
                    continue;
                }
                if func.dfg.value_ty(*arg).is_integral() {
                    return NormalizedCond::ZeroTest {
                        value: *arg,
                        invert,
                    };
                }
                return NormalizedCond::Value { value, invert };
            }
            InstClassKind::Binary(BinaryInstKind::Eq | BinaryInstKind::Ne) => {
                let args = func.dfg.inst(inst).collect_values();
                let [lhs, rhs] = args.as_slice() else {
                    return NormalizedCond::Value { value, invert };
                };

                if let Some(next) = normalize_bool_compare(
                    *lhs,
                    *rhs,
                    func.dfg.inst(inst).kind(),
                    &mut invert,
                    func,
                    env,
                ) {
                    value = next;
                    continue;
                }

                let kind = match func.dfg.inst(inst).kind() {
                    InstClassKind::Binary(kind) => kind,
                    _ => unreachable!(),
                };
                let (kind, lhs, rhs) = canonicalize_compare(kind, *lhs, *rhs);
                return NormalizedCond::Compare {
                    kind,
                    lhs,
                    rhs,
                    invert,
                };
            }
            InstClassKind::Binary(kind) if is_compare(kind) => {
                let args = func.dfg.inst(inst).collect_values();
                let [lhs, rhs] = args.as_slice() else {
                    return NormalizedCond::Value { value, invert };
                };
                let (kind, lhs, rhs) = canonicalize_compare(kind, *lhs, *rhs);
                return NormalizedCond::Compare {
                    kind,
                    lhs,
                    rhs,
                    invert,
                };
            }
            _ => return NormalizedCond::Value { value, invert },
        }
    }
}

fn normalize_bool_compare(
    lhs: ValueId,
    rhs: ValueId,
    kind: InstClassKind,
    invert: &mut bool,
    func: &Function,
    env: &RangeEnv,
) -> Option<ValueId> {
    let InstClassKind::Binary(kind) = kind else {
        return None;
    };

    let rhs_bool = exact_bool(func, env, rhs);
    if func.dfg.value_ty(lhs) == Type::I1
        && let Some(rhs_bool) = rhs_bool
    {
        *invert ^= matches!(
            (kind, rhs_bool),
            (BinaryInstKind::Eq, false) | (BinaryInstKind::Ne, true)
        );
        return Some(lhs);
    }

    let lhs_bool = exact_bool(func, env, lhs);
    if func.dfg.value_ty(rhs) == Type::I1
        && let Some(lhs_bool) = lhs_bool
    {
        *invert ^= matches!(
            (kind, lhs_bool),
            (BinaryInstKind::Eq, false) | (BinaryInstKind::Ne, true)
        );
        return Some(rhs);
    }

    None
}

fn refine_zero_test_edge(
    func: &Function,
    env: &RangeEnv,
    value: ValueId,
    zero_test_truth: bool,
) -> Option<RangeEnv> {
    let ty = func.dfg.value_ty(value);
    if !supports_range_facts(ty) {
        return Some(env.clone());
    }

    let zero = Immediate::zero(ty);
    if let Some(imm) = exact_immediate(func, env, value) {
        return (imm.is_zero() == zero_test_truth).then(|| env.clone());
    }

    let value_fact = fact_for_value(func, env, value);
    let mut refined = env.clone();
    if zero_test_truth {
        let zero_fact = RangeFact::singleton(zero);
        let unsigned = value_fact.unsigned.intersect(zero_fact.unsigned)?;
        let signed = value_fact.signed.intersect(zero_fact.signed)?;
        let fact = RangeFact {
            unsigned,
            signed,
            ..value_fact
        };
        set_env_fact(func, &mut refined, value, fact);
    } else {
        refine_not_equal_immediate_edge(func, &mut refined, value, value_fact, zero);
    }
    Some(refined)
}

fn zero_test_truth_in_env(func: &Function, env: &RangeEnv, value: ValueId) -> Option<bool> {
    let ty = func.dfg.value_ty(value);
    if !supports_range_facts(ty) {
        return None;
    }

    if let Some(imm) = exact_immediate(func, env, value) {
        return Some(imm.is_zero());
    }

    let fact = fact_for_value(func, env, value);
    let zero = Immediate::zero(ty);
    let zero_unsigned = imm_to_unsigned(zero);
    let zero_signed = zero.as_i256();

    if fact.unsigned.lo > zero_unsigned
        || fact.unsigned.hi < zero_unsigned
        || fact.signed.lo > zero_signed
        || fact.signed.hi < zero_signed
    {
        Some(false)
    } else {
        None
    }
}

fn refine_compare_edge(
    func: &Function,
    env: &RangeEnv,
    kind: BinaryInstKind,
    lhs: ValueId,
    rhs: ValueId,
    compare_truth: bool,
    orders: &Orders,
) -> Option<RangeEnv> {
    if !compare_truth {
        return match kind {
            BinaryInstKind::Eq => {
                refine_compare_edge(func, env, BinaryInstKind::Ne, lhs, rhs, true, orders)
            }
            BinaryInstKind::Ne => {
                refine_compare_edge(func, env, BinaryInstKind::Eq, lhs, rhs, true, orders)
            }
            _ => refine_compare_edge_impl(func, env, kind, lhs, rhs, compare_truth, orders),
        };
    }

    refine_compare_edge_impl(func, env, kind, lhs, rhs, compare_truth, orders)
}

fn refine_compare_edge_impl(
    func: &Function,
    env: &RangeEnv,
    kind: BinaryInstKind,
    lhs: ValueId,
    rhs: ValueId,
    compare_truth: bool,
    orders: &Orders,
) -> Option<RangeEnv> {
    if let Some(value) = compare_truth_in_env(func, env, kind, lhs, rhs, orders) {
        return (value == compare_truth).then(|| env.clone());
    }

    let ty = func.dfg.value_ty(lhs);
    if !supports_range_facts(ty) || func.dfg.value_ty(rhs) != ty {
        return Some(env.clone());
    }

    let lhs_fact = fact_for_value(func, env, lhs);
    let rhs_fact = fact_for_value(func, env, rhs);
    let mut refined = env.clone();

    match kind {
        BinaryInstKind::Lt => {
            let (lhs_interval, rhs_interval) =
                refine_unsigned_lt(lhs_fact.unsigned, rhs_fact.unsigned, compare_truth)?;
            set_env_unsigned(func, &mut refined, lhs, lhs_fact, lhs_interval);
            set_env_unsigned(func, &mut refined, rhs, rhs_fact, rhs_interval);
        }
        BinaryInstKind::Le => {
            let (lhs_interval, rhs_interval) =
                refine_unsigned_le(lhs_fact.unsigned, rhs_fact.unsigned, compare_truth)?;
            set_env_unsigned(func, &mut refined, lhs, lhs_fact, lhs_interval);
            set_env_unsigned(func, &mut refined, rhs, rhs_fact, rhs_interval);
        }
        BinaryInstKind::Slt => {
            let (lhs_interval, rhs_interval) =
                refine_signed_lt(lhs_fact.signed, rhs_fact.signed, compare_truth)?;
            set_env_signed(func, &mut refined, lhs, lhs_fact, lhs_interval);
            set_env_signed(func, &mut refined, rhs, rhs_fact, rhs_interval);
        }
        BinaryInstKind::Sle => {
            let (lhs_interval, rhs_interval) =
                refine_signed_le(lhs_fact.signed, rhs_fact.signed, compare_truth)?;
            set_env_signed(func, &mut refined, lhs, lhs_fact, lhs_interval);
            set_env_signed(func, &mut refined, rhs, rhs_fact, rhs_interval);
        }
        BinaryInstKind::Eq if compare_truth => {
            let unsigned = lhs_fact.unsigned.intersect(rhs_fact.unsigned)?;
            let signed = lhs_fact.signed.intersect(rhs_fact.signed)?;
            for (value, fact) in [(lhs, lhs_fact), (rhs, rhs_fact)] {
                let fact = RangeFact {
                    unsigned,
                    signed,
                    ..fact
                };
                set_env_fact(func, &mut refined, value, fact);
            }
        }
        BinaryInstKind::Ne if compare_truth => {
            refine_not_equal_constant_edge(func, &mut refined, lhs, lhs_fact, rhs);
            refine_not_equal_constant_edge(func, &mut refined, rhs, rhs_fact, lhs);
        }
        _ => {}
    }

    Some(refined)
}

fn refine_not_equal_constant_edge(
    func: &Function,
    env: &mut RangeEnv,
    value: ValueId,
    value_fact: RangeFact,
    other: ValueId,
) {
    let Some(imm) = exact_immediate(func, env, other) else {
        return;
    };
    refine_not_equal_immediate_edge(func, env, value, value_fact, imm);
}

fn refine_not_equal_immediate_edge(
    func: &Function,
    env: &mut RangeEnv,
    value: ValueId,
    value_fact: RangeFact,
    imm: Immediate,
) {
    let ty = imm.ty();
    if !supports_range_facts(ty) {
        return;
    }

    let unsigned = imm_to_unsigned(imm);
    let signed = imm.as_i256();
    let mut updated = value_fact;

    if updated.unsigned.lo == unsigned && updated.unsigned.lo < updated.unsigned.hi {
        updated.unsigned.lo += U256::one();
    } else if updated.unsigned.hi == unsigned && updated.unsigned.lo < updated.unsigned.hi {
        updated.unsigned.hi -= U256::one();
    }

    if updated.signed.lo == signed && updated.signed.lo < updated.signed.hi {
        let Some(next) = signed_succ(updated.signed.lo) else {
            return;
        };
        updated.signed.lo = next;
    } else if updated.signed.hi == signed && updated.signed.lo < updated.signed.hi {
        let Some(prev) = signed_pred(updated.signed.hi) else {
            return;
        };
        updated.signed.hi = prev;
    }

    set_env_fact(func, env, value, updated);
}

fn refine_unsigned_lt(
    lhs: UnsignedInterval,
    rhs: UnsignedInterval,
    compare_truth: bool,
) -> Option<(UnsignedInterval, UnsignedInterval)> {
    if compare_truth {
        let lhs_hi = if rhs.hi == U256::zero() {
            return None;
        } else {
            lhs.hi.min(rhs.hi - U256::one())
        };
        let rhs_lo = rhs.lo.max(lhs.lo + U256::one());
        (lhs.lo <= lhs_hi && rhs_lo <= rhs.hi).then_some((
            UnsignedInterval {
                lo: lhs.lo,
                hi: lhs_hi,
            },
            UnsignedInterval {
                lo: rhs_lo,
                hi: rhs.hi,
            },
        ))
    } else {
        let lhs_lo = lhs.lo.max(rhs.lo);
        let rhs_hi = rhs.hi.min(lhs.hi);
        (lhs_lo <= lhs.hi && rhs.lo <= rhs_hi).then_some((
            UnsignedInterval {
                lo: lhs_lo,
                hi: lhs.hi,
            },
            UnsignedInterval {
                lo: rhs.lo,
                hi: rhs_hi,
            },
        ))
    }
}

fn refine_unsigned_le(
    lhs: UnsignedInterval,
    rhs: UnsignedInterval,
    compare_truth: bool,
) -> Option<(UnsignedInterval, UnsignedInterval)> {
    if compare_truth {
        let lhs_hi = lhs.hi.min(rhs.hi);
        let rhs_lo = rhs.lo.max(lhs.lo);
        (lhs.lo <= lhs_hi && rhs_lo <= rhs.hi).then_some((
            UnsignedInterval {
                lo: lhs.lo,
                hi: lhs_hi,
            },
            UnsignedInterval {
                lo: rhs_lo,
                hi: rhs.hi,
            },
        ))
    } else {
        let lhs_lo = lhs.lo.max(rhs.lo + U256::one());
        if lhs.hi == U256::zero() {
            return None;
        }
        let rhs_hi = rhs.hi.min(lhs.hi - U256::one());
        (lhs_lo <= lhs.hi && rhs.lo <= rhs_hi).then_some((
            UnsignedInterval {
                lo: lhs_lo,
                hi: lhs.hi,
            },
            UnsignedInterval {
                lo: rhs.lo,
                hi: rhs_hi,
            },
        ))
    }
}

fn signed_succ(value: I256) -> Option<I256> {
    (value < signed_max(Type::I256)).then_some(value.overflowing_add(I256::one()).0)
}

fn signed_pred(value: I256) -> Option<I256> {
    (value > signed_min(Type::I256)).then_some(value.overflowing_sub(I256::one()).0)
}

fn refine_signed_lt(
    lhs: SignedInterval,
    rhs: SignedInterval,
    compare_truth: bool,
) -> Option<(SignedInterval, SignedInterval)> {
    if compare_truth {
        let lhs_hi = lhs.hi.min(signed_pred(rhs.hi)?);
        let rhs_lo = rhs.lo.max(signed_succ(lhs.lo)?);
        (lhs.lo <= lhs_hi && rhs_lo <= rhs.hi).then_some((
            SignedInterval {
                lo: lhs.lo,
                hi: lhs_hi,
            },
            SignedInterval {
                lo: rhs_lo,
                hi: rhs.hi,
            },
        ))
    } else {
        let lhs_lo = lhs.lo.max(rhs.lo);
        let rhs_hi = rhs.hi.min(lhs.hi);
        (lhs_lo <= lhs.hi && rhs.lo <= rhs_hi).then_some((
            SignedInterval {
                lo: lhs_lo,
                hi: lhs.hi,
            },
            SignedInterval {
                lo: rhs.lo,
                hi: rhs_hi,
            },
        ))
    }
}

fn refine_signed_le(
    lhs: SignedInterval,
    rhs: SignedInterval,
    compare_truth: bool,
) -> Option<(SignedInterval, SignedInterval)> {
    if compare_truth {
        let lhs_hi = lhs.hi.min(rhs.hi);
        let rhs_lo = rhs.lo.max(lhs.lo);
        (lhs.lo <= lhs_hi && rhs_lo <= rhs.hi).then_some((
            SignedInterval {
                lo: lhs.lo,
                hi: lhs_hi,
            },
            SignedInterval {
                lo: rhs_lo,
                hi: rhs.hi,
            },
        ))
    } else {
        let lhs_lo = lhs.lo.max(signed_succ(rhs.lo)?);
        let rhs_hi = rhs.hi.min(signed_pred(lhs.hi)?);
        (lhs_lo <= lhs.hi && rhs.lo <= rhs_hi).then_some((
            SignedInterval {
                lo: lhs_lo,
                hi: lhs.hi,
            },
            SignedInterval {
                lo: rhs.lo,
                hi: rhs_hi,
            },
        ))
    }
}

fn compare_truth_in_env(
    func: &Function,
    env: &RangeEnv,
    kind: BinaryInstKind,
    lhs: ValueId,
    rhs: ValueId,
    orders: &Orders,
) -> Option<bool> {
    let ty = func.dfg.value_ty(lhs);
    if !supports_range_facts(ty) || func.dfg.value_ty(rhs) != ty {
        return None;
    }

    // Offsets of one base that cannot wrap order the values themselves, as
    // `len - 1 < len` once `len >= 1`, if both uses see the same base.
    let lhs_offsets = unsigned_base_offsets(func, env, lhs);
    let rhs_offsets = unsigned_base_offsets(func, env, rhs);
    let (&(lhs_base, lhs_offset), &(rhs_base, rhs_offset)) =
        (lhs_offsets.last()?, rhs_offsets.last()?);
    if lhs_base == rhs_base {
        match kind {
            BinaryInstKind::Lt => return Some(lhs_offset < rhs_offset),
            BinaryInstKind::Le => return Some(lhs_offset <= rhs_offset),
            BinaryInstKind::Eq => return Some(lhs_offset == rhs_offset),
            _ => {}
        }
    }

    // An induction variable is at least its start, so `a - b` is at least
    // `a`'s offset from the variable less `b`'s offset from the start, as
    // `c + 1 > lo` for a `c` that starts at `lo`.
    let gap = |a: &[(ValueId, i128)], b: &[(ValueId, i128)]| {
        a.iter().find_map(|(iv, a_offset)| {
            let start = orders.starts.get(iv)?;
            let (_, b_offset) = b.iter().find(|(value, _)| value == start)?;
            a_offset.checked_sub(*b_offset)
        })
    };
    if let Some(gap) = gap(&lhs_offsets, &rhs_offsets) {
        match kind {
            BinaryInstKind::Lt if gap >= 0 => return Some(false),
            BinaryInstKind::Le | BinaryInstKind::Eq if gap > 0 => return Some(false),
            _ => {}
        }
    }
    if let Some(gap) = gap(&rhs_offsets, &lhs_offsets) {
        match kind {
            BinaryInstKind::Lt if gap > 0 => return Some(true),
            BinaryInstKind::Le if gap >= 0 => return Some(true),
            BinaryInstKind::Eq if gap > 0 => return Some(false),
            _ => {}
        }
    }

    let lhs_fact = fact_for_value(func, env, lhs);
    let rhs_fact = fact_for_value(func, env, rhs);

    match kind {
        BinaryInstKind::Lt => {
            if lhs_fact.unsigned.hi < rhs_fact.unsigned.lo {
                Some(true)
            } else if lhs_fact.unsigned.lo >= rhs_fact.unsigned.hi {
                Some(false)
            } else {
                None
            }
        }
        BinaryInstKind::Le => {
            if lhs_fact.unsigned.hi <= rhs_fact.unsigned.lo {
                Some(true)
            } else if lhs_fact.unsigned.lo > rhs_fact.unsigned.hi {
                Some(false)
            } else {
                None
            }
        }
        BinaryInstKind::Slt => {
            if lhs_fact.signed.hi < rhs_fact.signed.lo {
                Some(true)
            } else if lhs_fact.signed.lo >= rhs_fact.signed.hi {
                Some(false)
            } else {
                None
            }
        }
        BinaryInstKind::Sle => {
            if lhs_fact.signed.hi <= rhs_fact.signed.lo {
                Some(true)
            } else if lhs_fact.signed.lo > rhs_fact.signed.hi {
                Some(false)
            } else {
                None
            }
        }
        BinaryInstKind::Eq => {
            if let (Some(lhs_imm), Some(rhs_imm)) = (
                exact_immediate(func, env, lhs),
                exact_immediate(func, env, rhs),
            ) {
                return Some(lhs_imm == rhs_imm);
            }

            if lhs_fact.unsigned.intersect(rhs_fact.unsigned).is_none()
                || lhs_fact.signed.intersect(rhs_fact.signed).is_none()
            {
                Some(false)
            } else {
                None
            }
        }
        BinaryInstKind::Ne => {
            compare_truth_in_env(func, env, BinaryInstKind::Eq, lhs, rhs, orders).map(|v| !v)
        }
        _ => None,
    }
}

/// `value` as `base + offset` for each base it reaches, following adds and
/// subtracts of immediates that their operand's range keeps from wrapping,
/// such as `(len - 1) - 2`: `value` itself at offset zero, then each operand.
fn unsigned_base_offsets(
    func: &Function,
    env: &RangeEnv,
    value: ValueId,
) -> SmallVec<[(ValueId, i128); 4]> {
    let mut offsets: SmallVec<[(ValueId, i128); 4]> = smallvec![(value, 0)];
    while let Some(&(base, offset)) = offsets.last()
        && let Some((next, step)) = unsigned_offset_step(func, env, base)
        && let Some(sum) = offset.checked_add(step)
    {
        offsets.push((next, sum));
    }
    offsets
}

/// `value` as `operand + step` when it adds or subtracts an immediate that
/// `operand`'s range keeps from wrapping.
fn unsigned_offset_step(
    func: &Function,
    env: &RangeEnv,
    value: ValueId,
) -> Option<(ValueId, i128)> {
    let inst = func.dfg.value_inst(value)?;
    let InstClassKind::Binary(kind @ (BinaryInstKind::Add | BinaryInstKind::Sub)) =
        func.dfg.inst(inst).kind()
    else {
        return None;
    };
    let args = func.dfg.inst(inst).collect_values();
    let [operand, step] = args.as_slice() else {
        return None;
    };
    let step = imm_to_unsigned(func.dfg.value_imm(*step)?);
    if step > U256::from(i128::MAX as u128) {
        return None;
    }
    let range = fact_for_value(func, env, *operand).unsigned;
    let offset = step.low_u128() as i128;
    match kind {
        BinaryInstKind::Sub if range.lo >= step => Some((*operand, -offset)),
        BinaryInstKind::Add if !unsigned_add(range.hi, step, func.dfg.value_ty(value)).1 => {
            Some((*operand, offset))
        }
        _ => None,
    }
}

fn transfer_cast_inst(func: &Function, env: &mut RangeEnv, inst: InstId, kind: CastInstKind) {
    let Some(result) = func.dfg.inst_result(inst) else {
        return;
    };
    let ty = func.dfg.value_ty(result);
    let args = func.dfg.inst(inst).collect_values();
    let [arg] = args.as_slice() else {
        clear_inst_results(func, env, inst);
        return;
    };
    let arg_ty = func.dfg.value_ty(*arg);
    if kind == CastInstKind::PtrToInt
        && ty == Type::I256
        && arg_ty.is_pointer(func.ctx())
        && let Some(fact) = malloc_ptr_to_int_fact(func, *arg)
    {
        set_env_fact(func, env, result, fact);
        return;
    }

    if !ty.is_integral() || !arg_ty.is_integral() {
        clear_inst_results(func, env, inst);
        return;
    }

    let src = fact_for_value(func, env, *arg);
    let fact = match kind {
        CastInstKind::Zext => zext_fact(src, ty),
        CastInstKind::Sext => sext_fact(src, ty),
        CastInstKind::Trunc | CastInstKind::TruncNuw => trunc_fact(src, ty),
        CastInstKind::Bitcast | CastInstKind::IntToPtr | CastInstKind::PtrToInt => {
            RangeFact::full_for(ty)
        }
    };
    set_env_fact(func, env, result, fact);
}

fn malloc_ptr_to_int_fact(func: &Function, value: ValueId) -> Option<RangeFact> {
    let Value::Inst {
        inst,
        result_idx: 0,
        ..
    } = func.dfg.get_value(value)?
    else {
        return None;
    };
    let malloc = func.dfg.downcast::<&EvmMalloc>(*inst)?;
    let size = func.dfg.value_imm(*malloc.size())?;
    if size.is_negative() {
        return None;
    }
    let size = size.as_i256().to_u256();
    if size > U256::from(u32::MAX) {
        return None;
    }
    Some(RangeFact {
        unsigned: UnsignedInterval {
            lo: U256::zero(),
            hi: unsigned_max(Type::I256) - size,
        },
        ..RangeFact::full_for(Type::I256)
    })
}

fn transfer_snego_inst(func: &Function, env: &mut RangeEnv, inst: InstId) {
    let Some(value_result) = func.dfg.inst_result_at(inst, 0) else {
        clear_inst_results(func, env, inst);
        return;
    };
    let Some(overflow_result) = func.dfg.inst_result_at(inst, 1) else {
        clear_inst_results(func, env, inst);
        return;
    };
    let ty = func.dfg.value_ty(value_result);
    let args = func.dfg.inst(inst).collect_values();
    let [arg] = args.as_slice() else {
        clear_inst_results(func, env, inst);
        return;
    };
    let arg_fact = fact_for_value(func, env, *arg);

    if prove_snego(arg_fact, ty) {
        let zero = RangeFact::singleton(Immediate::zero(ty));
        set_env_fact(func, env, value_result, plain_sub_fact(zero, arg_fact, ty));
        set_env_fact(
            func,
            env,
            overflow_result,
            RangeFact::singleton(Immediate::from(false)),
        );
    } else {
        set_env_fact(func, env, value_result, RangeFact::full_for(ty));
        set_env_fact(func, env, overflow_result, RangeFact::full_for(Type::I1));
    }
}

fn transfer_bool_unary_inst(
    func: &Function,
    env: &mut RangeEnv,
    inst: InstId,
    kind: InstClassKind,
) {
    let Some(result) = func.dfg.inst_result(inst) else {
        return;
    };
    let args = func.dfg.inst(inst).collect_values();
    let [arg] = args.as_slice() else {
        return;
    };

    if func.dfg.value_ty(*arg) != Type::I1 {
        env.remove(&result);
        return;
    }

    let exact = exact_bool(func, env, *arg);
    let value = match (kind, exact) {
        (InstClassKind::Unary(UnaryInstKind::Not | UnaryInstKind::IsZero), Some(value)) => {
            Some(!value)
        }
        _ => None,
    };

    if let Some(value) = value {
        set_env_fact(
            func,
            env,
            result,
            RangeFact::singleton(Immediate::from(value)),
        );
    } else {
        env.remove(&result);
    }
}

fn transfer_binary_inst(
    func: &Function,
    env: &mut RangeEnv,
    inst: InstId,
    kind: BinaryInstKind,
    orders: &Orders,
) {
    let guarded_sub = orders.guarded_subs.contains(&inst);
    match kind {
        BinaryInstKind::Add => transfer_plain_binary(func, env, inst, plain_add_fact),
        BinaryInstKind::Sub if guarded_sub => {
            transfer_plain_binary(func, env, inst, guarded_sub_fact)
        }
        BinaryInstKind::Sub => transfer_plain_binary(func, env, inst, plain_sub_fact),
        BinaryInstKind::Mul => transfer_plain_binary(func, env, inst, plain_mul_fact),
        BinaryInstKind::And => transfer_plain_binary(func, env, inst, and_fact),
        BinaryInstKind::Or => transfer_plain_binary(func, env, inst, or_fact),
        BinaryInstKind::Xor => transfer_plain_binary(func, env, inst, xor_fact),
        BinaryInstKind::Shl => transfer_plain_binary(func, env, inst, shl_fact),
        BinaryInstKind::Shr => transfer_plain_binary(func, env, inst, shr_fact),
        BinaryInstKind::Udiv => transfer_plain_binary(func, env, inst, udiv_fact),
        BinaryInstKind::Umod => transfer_plain_binary(func, env, inst, umod_fact),
        BinaryInstKind::EvmUdiv => transfer_plain_binary(func, env, inst, evm_udiv_fact),
        BinaryInstKind::EvmUmod => transfer_plain_binary(func, env, inst, evm_umod_fact),
        BinaryInstKind::Uaddo
        | BinaryInstKind::Usubo
        | BinaryInstKind::Umulo
        | BinaryInstKind::Saddo
        | BinaryInstKind::Ssubo
        | BinaryInstKind::Smulo
        | BinaryInstKind::EvmUdivo
        | BinaryInstKind::EvmUmodo
        | BinaryInstKind::EvmSdivo
        | BinaryInstKind::EvmSmodo => transfer_checked_binary(func, env, inst, kind, guarded_sub),
        kind if is_compare(kind) => transfer_compare_inst(func, env, inst, kind, orders),
        _ => clear_inst_results(func, env, inst),
    }
}

fn transfer_plain_binary(
    func: &Function,
    env: &mut RangeEnv,
    inst: InstId,
    transfer: fn(RangeFact, RangeFact, Type) -> RangeFact,
) {
    let Some(result) = func.dfg.inst_result(inst) else {
        return;
    };
    let args = func.dfg.inst(inst).collect_values();
    let [lhs, rhs] = args.as_slice() else {
        return;
    };
    let ty = func.dfg.value_ty(result);
    if !ty.is_integral() {
        env.remove(&result);
        return;
    }

    let lhs_fact = fact_for_value(func, env, *lhs);
    let rhs_fact = fact_for_value(func, env, *rhs);
    set_env_fact(func, env, result, transfer(lhs_fact, rhs_fact, ty));
}

fn transfer_checked_binary(
    func: &Function,
    env: &mut RangeEnv,
    inst: InstId,
    kind: BinaryInstKind,
    guarded_sub: bool,
) {
    let Some(value_result) = func.dfg.inst_result_at(inst, 0) else {
        clear_inst_results(func, env, inst);
        return;
    };
    let Some(overflow_result) = func.dfg.inst_result_at(inst, 1) else {
        clear_inst_results(func, env, inst);
        return;
    };
    let ty = func.dfg.value_ty(value_result);
    let args = func.dfg.inst(inst).collect_values();
    let [lhs, rhs] = args.as_slice() else {
        clear_inst_results(func, env, inst);
        return;
    };
    let lhs_fact = fact_for_value(func, env, *lhs);
    let rhs_fact = fact_for_value(func, env, *rhs);

    if let Some(fact) = checked_binary_value_fact(kind, lhs_fact, rhs_fact, ty)
        .or_else(|| guarded_sub.then(|| guarded_sub_fact(lhs_fact, rhs_fact, ty)))
    {
        set_env_fact(func, env, value_result, fact);
        set_env_fact(
            func,
            env,
            overflow_result,
            RangeFact::singleton(Immediate::from(false)),
        );
    } else {
        set_env_fact(func, env, value_result, RangeFact::full_for(ty));
        set_env_fact(func, env, overflow_result, RangeFact::full_for(Type::I1));
    }
}

fn transfer_compare_inst(
    func: &Function,
    env: &mut RangeEnv,
    inst: InstId,
    kind: BinaryInstKind,
    orders: &Orders,
) {
    let Some(result) = func.dfg.inst_result(inst) else {
        return;
    };
    let args = func.dfg.inst(inst).collect_values();
    let [lhs, rhs] = args.as_slice() else {
        return;
    };

    // In the result's type: a machine-IR compare gives a word 0 or 1, whose true is 1 when
    // read as signed, not the `i1` true's -1.
    if let Some(value) = compare_truth_in_env(func, env, kind, *lhs, *rhs, orders) {
        let ty = func.dfg.value_ty(result);
        let imm = if value {
            Immediate::one(ty)
        } else {
            Immediate::zero(ty)
        };
        set_env_fact(func, env, result, RangeFact::singleton(imm));
    } else {
        env.remove(&result);
    }
}

fn clear_inst_results(func: &Function, env: &mut RangeEnv, inst: InstId) {
    for &result in func.dfg.inst_results(inst) {
        env.remove(&result);
    }
}

fn zext_fact(src: RangeFact, _dst_ty: Type) -> RangeFact {
    let unsigned = UnsignedInterval {
        lo: src.unsigned.lo,
        hi: src.unsigned.hi,
    };
    let signed = SignedInterval {
        lo: I256::zero(),
        hi: I256::from(src.unsigned.hi),
    };
    RangeFact {
        unsigned,
        signed,
        low_bits: src.low_bits,
    }
}

fn sext_fact(src: RangeFact, dst_ty: Type) -> RangeFact {
    let signed = SignedInterval {
        lo: src.signed.lo,
        hi: src.signed.hi,
    };
    let unsigned = if src.signed.hi < I256::zero() {
        UnsignedInterval {
            lo: signed_to_unsigned(src.signed.lo, dst_ty),
            hi: signed_to_unsigned(src.signed.hi, dst_ty),
        }
    } else if src.signed.lo >= I256::zero() {
        UnsignedInterval {
            lo: I256::zero().to_u256(),
            hi: I256::from(src.signed.hi.to_u256()).to_u256(),
        }
    } else {
        return RangeFact {
            unsigned: UnsignedInterval {
                lo: U256::zero(),
                hi: unsigned_max(dst_ty),
            },
            signed,
            low_bits: src.low_bits,
        };
    };

    RangeFact {
        unsigned,
        signed,
        low_bits: src.low_bits,
    }
}

fn trunc_fact(src: RangeFact, dst_ty: Type) -> RangeFact {
    let mut fact = RangeFact::full_for(dst_ty);
    fact.low_bits = src.low_bits.trunc(dst_ty);

    if src.unsigned.hi <= unsigned_max(dst_ty) {
        fact.unsigned = UnsignedInterval {
            lo: src.unsigned.lo,
            hi: src.unsigned.hi,
        };
    }
    if src.signed.lo >= signed_min(dst_ty) && src.signed.hi <= signed_max(dst_ty) {
        fact.signed = SignedInterval {
            lo: src.signed.lo,
            hi: src.signed.hi,
        };
    }

    fact
}

fn plain_add_fact(lhs: RangeFact, rhs: RangeFact, ty: Type) -> RangeFact {
    let full = RangeFact::full_for(ty);
    let unsigned = if !unsigned_add_overflow(lhs.unsigned.hi, rhs.unsigned.hi, ty) {
        UnsignedInterval {
            lo: unsigned_add(lhs.unsigned.lo, rhs.unsigned.lo, ty).0,
            hi: unsigned_add(lhs.unsigned.hi, rhs.unsigned.hi, ty).0,
        }
    } else {
        full.unsigned
    };
    let signed = if !signed_add_overflow(lhs.signed.lo, rhs.signed.lo, ty)
        && !signed_add_overflow(lhs.signed.hi, rhs.signed.hi, ty)
    {
        SignedInterval {
            lo: signed_add(lhs.signed.lo, rhs.signed.lo, ty).0,
            hi: signed_add(lhs.signed.hi, rhs.signed.hi, ty).0,
        }
    } else {
        full.signed
    };
    RangeFact {
        unsigned,
        signed,
        low_bits: lhs.low_bits.add(rhs.low_bits),
    }
}

fn plain_sub_fact(lhs: RangeFact, rhs: RangeFact, ty: Type) -> RangeFact {
    let full = RangeFact::full_for(ty);
    let unsigned = if !unsigned_sub_overflow(lhs.unsigned.lo, rhs.unsigned.hi, ty) {
        UnsignedInterval {
            lo: unsigned_sub(lhs.unsigned.lo, rhs.unsigned.hi, ty).0,
            hi: unsigned_sub(lhs.unsigned.hi, rhs.unsigned.lo, ty).0,
        }
    } else {
        full.unsigned
    };
    let signed = if !signed_sub_overflow(lhs.signed.lo, rhs.signed.hi, ty)
        && !signed_sub_overflow(lhs.signed.hi, rhs.signed.lo, ty)
    {
        SignedInterval {
            lo: signed_sub(lhs.signed.lo, rhs.signed.hi, ty).0,
            hi: signed_sub(lhs.signed.hi, rhs.signed.lo, ty).0,
        }
    } else {
        full.signed
    };
    RangeFact {
        unsigned,
        signed,
        low_bits: lhs.low_bits.sub(rhs.low_bits),
    }
}

/// `lhs - rhs` where `lhs >= rhs` cannot wrap, so it lies between
/// `lhs.lo - rhs.hi` (or zero) and `lhs.hi - rhs.lo`.
fn guarded_sub_fact(lhs: RangeFact, rhs: RangeFact, ty: Type) -> RangeFact {
    let difference = |lhs: U256, rhs: U256| {
        if lhs > rhs { lhs - rhs } else { U256::zero() }
    };
    let unsigned = UnsignedInterval {
        lo: difference(lhs.unsigned.lo, rhs.unsigned.hi),
        hi: difference(lhs.unsigned.hi, rhs.unsigned.lo),
    };
    let signed = if unsigned.hi <= signed_max(ty).to_u256() {
        SignedInterval {
            lo: I256::from(unsigned.lo),
            hi: I256::from(unsigned.hi),
        }
    } else {
        plain_sub_fact(lhs, rhs, ty).signed
    };
    RangeFact {
        unsigned,
        signed,
        low_bits: lhs.low_bits.sub(rhs.low_bits),
    }
}

fn plain_mul_fact(lhs: RangeFact, rhs: RangeFact, ty: Type) -> RangeFact {
    let full = RangeFact::full_for(ty);
    let unsigned = if !unsigned_mul_overflow(lhs.unsigned.hi, rhs.unsigned.hi, ty) {
        UnsignedInterval {
            lo: unsigned_mul(lhs.unsigned.lo, rhs.unsigned.lo, ty).0,
            hi: unsigned_mul(lhs.unsigned.hi, rhs.unsigned.hi, ty).0,
        }
    } else {
        full.unsigned
    };
    let signed = if let Some(corners) = signed_mul_corners(lhs.signed, rhs.signed, ty) {
        SignedInterval {
            lo: *corners.iter().min().unwrap(),
            hi: *corners.iter().max().unwrap(),
        }
    } else {
        full.signed
    };
    RangeFact {
        unsigned,
        signed,
        low_bits: lhs.low_bits.mul(rhs.low_bits, ty),
    }
}

/// A result in `[lo, hi]` read as unsigned, and as signed when `hi` fits.
fn unsigned_fact(lo: U256, hi: U256, ty: Type) -> RangeFact {
    let signed = if hi <= signed_max(ty).to_u256() {
        SignedInterval {
            lo: I256::from(lo),
            hi: I256::from(hi),
        }
    } else {
        RangeFact::full_for(ty).signed
    };
    RangeFact {
        unsigned: UnsignedInterval { lo, hi },
        signed,
        low_bits: LowBits::default(),
    }
}

/// `x & y` lies between zero and either operand; a nonnegative operand keeps
/// it nonnegative.
fn and_fact(lhs: RangeFact, rhs: RangeFact, ty: Type) -> RangeFact {
    let mut fact = unsigned_fact(U256::zero(), lhs.unsigned.hi.min(rhs.unsigned.hi), ty);
    if let Some(hi) = [lhs.signed, rhs.signed]
        .into_iter()
        .filter(|signed| signed.lo >= I256::zero())
        .map(|signed| signed.hi)
        .min()
    {
        fact.signed = SignedInterval {
            lo: I256::zero(),
            hi: fact.signed.hi.min(hi),
        };
    }
    fact.low_bits = lhs.low_bits.and(rhs.low_bits);
    fact
}

/// The largest value with no bit above the highest bit either operand may set.
fn bit_span(lhs: RangeFact, rhs: RangeFact) -> U256 {
    match lhs.unsigned.hi.max(rhs.unsigned.hi).bits() {
        256 => !U256::zero(),
        bits => (U256::one() << bits) - U256::one(),
    }
}

/// `x | y` is at least either operand and sets no higher bit than they may.
fn or_fact(lhs: RangeFact, rhs: RangeFact, ty: Type) -> RangeFact {
    unsigned_fact(lhs.unsigned.lo.max(rhs.unsigned.lo), bit_span(lhs, rhs), ty)
}

fn xor_fact(lhs: RangeFact, rhs: RangeFact, ty: Type) -> RangeFact {
    unsigned_fact(U256::zero(), bit_span(lhs, rhs), ty)
}

/// `value << bits` when no set bit can leave the type, and its low bits for
/// a known shift below the width, which wrapping keeps.
fn shl_fact(bits: RangeFact, value: RangeFact, ty: Type) -> RangeFact {
    let width = usize::from(type_bits(ty));
    let mut fact = if bits.unsigned.hi >= U256::from(width)
        || value.unsigned.hi.bits() + bits.unsigned.hi.as_usize() > width
    {
        RangeFact::full_for(ty)
    } else {
        unsigned_fact(
            value.unsigned.lo << bits.unsigned.lo.as_usize(),
            value.unsigned.hi << bits.unsigned.hi.as_usize(),
            ty,
        )
    };
    if bits.unsigned.lo == bits.unsigned.hi && bits.unsigned.hi < U256::from(width) {
        fact.low_bits = value.low_bits.shl(bits.unsigned.hi.as_u32() as u16, ty);
    }
    fact
}

/// `value >> bits`, which is zero once `bits` reaches the width.
fn shr_fact(bits: RangeFact, value: RangeFact, ty: Type) -> RangeFact {
    let width = U256::from(type_bits(ty));
    let shift = |value: U256, bits: U256| {
        if bits >= width {
            U256::zero()
        } else {
            value >> bits.as_usize()
        }
    };
    unsigned_fact(
        shift(value.unsigned.lo, bits.unsigned.hi),
        shift(value.unsigned.hi, bits.unsigned.lo),
        ty,
    )
}

/// `lhs / rhs`, with EVM's zero quotient for a zero divisor.
fn evm_udiv_fact(lhs: RangeFact, rhs: RangeFact, ty: Type) -> RangeFact {
    let lo = if rhs.unsigned.lo.is_zero() {
        U256::zero()
    } else {
        lhs.unsigned.lo / rhs.unsigned.hi
    };
    unsigned_fact(lo, lhs.unsigned.hi / rhs.unsigned.lo.max(U256::one()), ty)
}

/// `lhs % rhs`, with EVM's zero remainder for a zero divisor.
fn evm_umod_fact(lhs: RangeFact, rhs: RangeFact, ty: Type) -> RangeFact {
    if lhs.unsigned.hi < rhs.unsigned.lo {
        return lhs;
    }
    let hi = lhs
        .unsigned
        .hi
        .min(rhs.unsigned.hi.saturating_sub(U256::one()));
    unsigned_fact(U256::zero(), hi, ty)
}

/// A zero divisor makes `udiv` and `umod` undefined.
fn udiv_fact(lhs: RangeFact, rhs: RangeFact, ty: Type) -> RangeFact {
    if rhs.unsigned.lo.is_zero() {
        RangeFact::full_for(ty)
    } else {
        evm_udiv_fact(lhs, rhs, ty)
    }
}

fn umod_fact(lhs: RangeFact, rhs: RangeFact, ty: Type) -> RangeFact {
    if rhs.unsigned.lo.is_zero() {
        RangeFact::full_for(ty)
    } else {
        evm_umod_fact(lhs, rhs, ty)
    }
}

fn signed_mul_corners(lhs: SignedInterval, rhs: SignedInterval, ty: Type) -> Option<[I256; 4]> {
    let corners = [
        (lhs.lo, rhs.lo),
        (lhs.lo, rhs.hi),
        (lhs.hi, rhs.lo),
        (lhs.hi, rhs.hi),
    ];
    let mut values = [I256::zero(); 4];
    for (idx, (a, b)) in corners.into_iter().enumerate() {
        if signed_mul_overflow(a, b, ty) {
            return None;
        }
        values[idx] = Immediate::from_i256(a, ty)
            .overflowing_smul(Immediate::from_i256(b, ty))
            .0
            .as_i256();
    }
    Some(values)
}

fn prove_uaddo(lhs: RangeFact, rhs: RangeFact, ty: Type) -> bool {
    !unsigned_add_overflow(lhs.unsigned.hi, rhs.unsigned.hi, ty)
}

fn prove_usubo(lhs: RangeFact, rhs: RangeFact, ty: Type) -> bool {
    !unsigned_sub_overflow(lhs.unsigned.lo, rhs.unsigned.hi, ty)
}

fn prove_umulo(lhs: RangeFact, rhs: RangeFact, ty: Type) -> bool {
    !unsigned_mul_overflow(lhs.unsigned.hi, rhs.unsigned.hi, ty)
}

fn prove_saddo(lhs: RangeFact, rhs: RangeFact, ty: Type) -> bool {
    !signed_add_overflow(lhs.signed.lo, rhs.signed.lo, ty)
        && !signed_add_overflow(lhs.signed.hi, rhs.signed.hi, ty)
}

fn prove_ssubo(lhs: RangeFact, rhs: RangeFact, ty: Type) -> bool {
    !signed_sub_overflow(lhs.signed.lo, rhs.signed.hi, ty)
        && !signed_sub_overflow(lhs.signed.hi, rhs.signed.lo, ty)
}

fn prove_smulo(lhs: RangeFact, rhs: RangeFact, ty: Type) -> bool {
    signed_mul_corners(lhs.signed, rhs.signed, ty).is_some()
}

fn prove_snego(arg: RangeFact, ty: Type) -> bool {
    !contains_signed(arg.signed, signed_min(ty))
}

fn prove_evm_udivo(rhs: RangeFact) -> bool {
    rhs.unsigned.lo > U256::zero()
}

fn prove_evm_umodo(rhs: RangeFact) -> bool {
    rhs.unsigned.lo > U256::zero()
}

fn prove_evm_sdivo(lhs: RangeFact, rhs: RangeFact, ty: Type) -> bool {
    if contains_signed(rhs.signed, I256::zero()) {
        return false;
    }
    !(contains_signed(lhs.signed, signed_min(ty)) && contains_signed(rhs.signed, -I256::one()))
}

fn prove_evm_smodo(rhs: RangeFact) -> bool {
    !contains_signed(rhs.signed, I256::zero())
}

fn unsigned_add_overflow(lhs: U256, rhs: U256, ty: Type) -> bool {
    unsigned_add(lhs, rhs, ty).1
}

fn unsigned_sub_overflow(lhs: U256, rhs: U256, ty: Type) -> bool {
    unsigned_sub(lhs, rhs, ty).1
}

fn unsigned_mul_overflow(lhs: U256, rhs: U256, ty: Type) -> bool {
    unsigned_mul(lhs, rhs, ty).1
}

fn signed_add_overflow(lhs: I256, rhs: I256, ty: Type) -> bool {
    signed_add(lhs, rhs, ty).1
}

fn signed_sub_overflow(lhs: I256, rhs: I256, ty: Type) -> bool {
    signed_sub(lhs, rhs, ty).1
}

fn signed_mul_overflow(lhs: I256, rhs: I256, ty: Type) -> bool {
    Immediate::from_i256(lhs, ty)
        .overflowing_smul(Immediate::from_i256(rhs, ty))
        .1
}

fn set_env_unsigned(
    func: &Function,
    env: &mut RangeEnv,
    value: ValueId,
    old: RangeFact,
    unsigned: UnsignedInterval,
) {
    set_env_fact(func, env, value, RangeFact { unsigned, ..old });
}

fn set_env_signed(
    func: &Function,
    env: &mut RangeEnv,
    value: ValueId,
    old: RangeFact,
    signed: SignedInterval,
) {
    set_env_fact(func, env, value, RangeFact { signed, ..old });
}

fn set_env_fact(func: &Function, env: &mut RangeEnv, value: ValueId, fact: RangeFact) {
    let ty = func.dfg.value_ty(value);
    if !supports_range_facts(ty) || matches!(func.dfg.value(value), Value::Immediate { .. }) {
        return;
    }
    let fact = tighten(fact, ty);
    if fact.is_full_for(ty) {
        env.remove(&value);
    } else {
        env.insert(value, fact);
    }
}

/// `fact` with each bound moved inward to the nearest value its low bits
/// allow, as a multiple of eight below 256 is at most 248, and with all its
/// bits known once it is a single value. A value's low bits are the same read
/// signed or unsigned, since `2**bits` divides `2**width`. Bounds that cross
/// describe no value, so `fact` stays as it is.
fn tighten(mut fact: RangeFact, ty: Type) -> RangeFact {
    let LowBits { bits, residue } = fact.low_bits;
    // The distance up from `from` to the next value congruent to `to`.
    let step = |from: U256, to: U256| to.overflowing_sub(from).0 & low_mask(bits);
    let UnsignedInterval { lo, hi } = fact.unsigned;
    if let (lo, false) = lo.overflowing_add(step(lo, residue))
        && let (hi, false) = hi.overflowing_sub(step(residue, hi))
        && lo <= hi
    {
        fact.unsigned = UnsignedInterval { lo, hi };
    }
    // A step below `2**255` fits a signed value; a 256-bit residue makes the
    // unsigned interval a single value anyway.
    let SignedInterval { lo, hi } = fact.signed;
    if bits < 256
        && let (lo, false) = signed_add(lo, I256::from(step(lo.to_u256(), residue)), ty)
        && let (hi, false) = signed_sub(hi, I256::from(step(residue, hi.to_u256())), ty)
        && lo <= hi
    {
        fact.signed = SignedInterval { lo, hi };
    }
    if fact.unsigned.lo == fact.unsigned.hi {
        fact.low_bits = LowBits::new(type_bits(ty), fact.unsigned.lo);
    }
    fact
}

fn join_envs(func: &Function, lhs: &RangeEnv, rhs: &RangeEnv) -> RangeEnv {
    let mut joined = RangeEnv::default();
    let (smaller, larger) = if lhs.len() <= rhs.len() {
        (lhs, rhs)
    } else {
        (rhs, lhs)
    };

    for (&value, &smaller_fact) in smaller {
        let Some(&larger_fact) = larger.get(&value) else {
            continue;
        };
        let ty = func.dfg.value_ty(value);
        if !supports_range_facts(ty) {
            continue;
        }
        let fact = join_facts(smaller_fact, larger_fact, ty);
        if !fact.is_full_for(ty) {
            joined.insert(value, fact);
        }
    }
    joined
}

fn widen_env(func: &Function, old: &RangeEnv, new: &RangeEnv) -> RangeEnv {
    let mut widened = RangeEnv::default();
    let (smaller, larger) = if old.len() <= new.len() {
        (old, new)
    } else {
        (new, old)
    };

    for &value in smaller.keys() {
        if !larger.contains_key(&value) {
            continue;
        }
        let ty = func.dfg.value_ty(value);
        if !supports_range_facts(ty) {
            continue;
        }
        let old_fact = old[&value];
        let new_fact = new[&value];
        let mut widened_fact = old_fact;

        if new_fact.unsigned.lo < old_fact.unsigned.lo {
            widened_fact.unsigned.lo = U256::zero();
        }
        if new_fact.unsigned.hi > old_fact.unsigned.hi {
            widened_fact.unsigned.hi = unsigned_max(ty);
        }
        if new_fact.signed.lo < old_fact.signed.lo {
            widened_fact.signed.lo = signed_min(ty);
        }
        if new_fact.signed.hi > old_fact.signed.hi {
            widened_fact.signed.hi = signed_max(ty);
        }
        widened_fact.low_bits = old_fact.low_bits.join(new_fact.low_bits);

        if !widened_fact.is_full_for(ty) {
            widened.insert(value, widened_fact);
        }
    }
    widened
}

fn join_facts(lhs: RangeFact, rhs: RangeFact, _ty: Type) -> RangeFact {
    RangeFact {
        unsigned: lhs.unsigned.join(rhs.unsigned),
        signed: lhs.signed.join(rhs.signed),
        low_bits: lhs.low_bits.join(rhs.low_bits),
    }
}

fn exact_bool(func: &Function, env: &RangeEnv, value: ValueId) -> Option<bool> {
    let imm = exact_immediate(func, env, value)?;
    (imm.ty() == Type::I1).then(|| !imm.is_zero())
}

fn is_compare(kind: BinaryInstKind) -> bool {
    matches!(
        kind,
        BinaryInstKind::Lt
            | BinaryInstKind::Gt
            | BinaryInstKind::Slt
            | BinaryInstKind::Sgt
            | BinaryInstKind::Le
            | BinaryInstKind::Ge
            | BinaryInstKind::Sle
            | BinaryInstKind::Sge
            | BinaryInstKind::Eq
            | BinaryInstKind::Ne
    )
}

fn canonicalize_compare(
    kind: BinaryInstKind,
    lhs: ValueId,
    rhs: ValueId,
) -> (BinaryInstKind, ValueId, ValueId) {
    match kind {
        BinaryInstKind::Gt => (BinaryInstKind::Lt, rhs, lhs),
        BinaryInstKind::Ge => (BinaryInstKind::Le, rhs, lhs),
        BinaryInstKind::Sgt => (BinaryInstKind::Slt, rhs, lhs),
        BinaryInstKind::Sge => (BinaryInstKind::Sle, rhs, lhs),
        _ => (kind, lhs, rhs),
    }
}

fn range_contains_imm(fact: RangeFact, imm: Immediate) -> bool {
    let unsigned = imm_to_unsigned(imm);
    let signed = imm.as_i256();
    fact.unsigned.lo <= unsigned
        && unsigned <= fact.unsigned.hi
        && fact.signed.lo <= signed
        && signed <= fact.signed.hi
}

fn contains_signed(interval: SignedInterval, value: I256) -> bool {
    interval.lo <= value && value <= interval.hi
}

fn signed_to_unsigned(value: I256, ty: Type) -> U256 {
    imm_to_unsigned(Immediate::from_i256(value, ty))
}

pub(crate) fn imm_to_unsigned(imm: Immediate) -> U256 {
    imm.as_i256().to_u256() & unsigned_max(imm.ty())
}

fn unsigned_imm(value: U256, ty: Type) -> Immediate {
    Immediate::from_i256(I256::from(value), ty)
}

fn unsigned_add(lhs: U256, rhs: U256, ty: Type) -> (U256, bool) {
    let max = unsigned_max(ty);
    let (sum, carry) = lhs.overflowing_add(rhs);
    (sum & max, carry || sum > max)
}

fn unsigned_sub(lhs: U256, rhs: U256, ty: Type) -> (U256, bool) {
    let max = unsigned_max(ty);
    let (diff, borrow) = lhs.overflowing_sub(rhs);
    (diff & max, borrow || lhs < rhs)
}

fn unsigned_mul(lhs: U256, rhs: U256, ty: Type) -> (U256, bool) {
    let max = unsigned_max(ty);
    let (product, carry) = lhs.overflowing_mul(rhs);
    (product & max, carry || product > max)
}

fn signed_add(lhs: I256, rhs: I256, ty: Type) -> (I256, bool) {
    let result = lhs.overflowing_add(rhs).0;
    let overflow = if type_bits(ty) == 256 {
        lhs.is_negative() == rhs.is_negative() && result.is_negative() != lhs.is_negative()
    } else {
        result < signed_min(ty) || result > signed_max(ty)
    };
    (result, overflow)
}

fn signed_sub(lhs: I256, rhs: I256, ty: Type) -> (I256, bool) {
    let result = lhs.overflowing_sub(rhs).0;
    let overflow = if type_bits(ty) == 256 {
        lhs.is_negative() != rhs.is_negative() && result.is_negative() != lhs.is_negative()
    } else {
        result < signed_min(ty) || result > signed_max(ty)
    };
    (result, overflow)
}

fn unsigned_max(ty: Type) -> U256 {
    match type_bits(ty) {
        256 => !U256::zero(),
        bits => (U256::one() << usize::from(bits)) - U256::one(),
    }
}

fn signed_min(ty: Type) -> I256 {
    match ty {
        Type::EnumTag(_) => I256::from(U256::one() << 255),
        _ => Immediate::signed_min(ty).as_i256(),
    }
}

fn signed_max(ty: Type) -> I256 {
    match ty {
        Type::EnumTag(_) => I256::from((U256::one() << 255) - U256::one()),
        _ => Immediate::signed_max(ty).as_i256(),
    }
}

fn type_bits(ty: Type) -> u16 {
    match ty {
        Type::I1 => 1,
        Type::I8 => 8,
        Type::I16 => 16,
        Type::I32 => 32,
        Type::I64 => 64,
        Type::I128 => 128,
        Type::I256 | Type::EnumTag(_) => 256,
        _ => panic!("non-integral type {ty:?} has no bit width"),
    }
}

#[cfg(test)]
mod tests {
    use smallvec::smallvec;
    use sonatina_ir::{
        Function, Type,
        builder::test_util::*,
        inst::{
            arith::Add,
            cmp::{Eq, IsZero, Le, Lt, Ne},
            control_flow::{Br, Jump, Phi, Return},
        },
        prelude::*,
        types::{EnumReprHint, VariantData},
    };

    use crate::domtree::DomTree;

    use super::*;

    fn low(bits: u16, residue: u64) -> LowBits {
        LowBits::new(bits, U256::from(residue))
    }

    fn unsigned_interval(lo: U256, hi: U256) -> UnsignedInterval {
        UnsignedInterval { lo, hi }
    }

    fn signed_interval(lo: I256, hi: I256) -> SignedInterval {
        SignedInterval { lo, hi }
    }

    fn with_low_bits(fact: RangeFact, low_bits: LowBits) -> RangeFact {
        RangeFact { low_bits, ..fact }
    }

    #[test]
    fn low_bit_operations_keep_what_they_know() {
        // 4 and 12 agree in their low three bits.
        assert_eq!(low(64, 4).join(low(64, 12)), low(3, 4));
        // `(1 + 4a)(2 + 4b)` is 2 modulo 4, and `4a * 2b` is 0 modulo 8.
        assert_eq!(low(2, 1).mul(low(2, 2), Type::I64), low(2, 2));
        assert_eq!(low(2, 0).mul(low(1, 0), Type::I64), low(3, 0));
        // A zero one side knows is a zero of the `and`.
        assert_eq!(LowBits::default().and(low(8, 0xf8)), low(3, 0));
        assert_eq!(low(2, 3).and(low(8, 0xfd)), low(2, 1));
        // `8a - 3` wraps to 5 modulo 8.
        assert_eq!(low(3, 0).sub(low(64, 3)), low(3, 5));
        // A shift moves the known bits up, up to the width.
        assert_eq!(low(2, 1).shl(3, Type::I64), low(5, 8));
        assert_eq!(low(8, 1).shl(4, Type::I8), low(8, 16));
        assert_eq!(low(16, 0x1234).trunc(Type::I8), low(8, 0x34));
    }

    #[test]
    fn tighten_moves_bounds_to_the_residue() {
        let fact = with_low_bits(
            unsigned_fact(U256::one(), U256::from(255u8), Type::I64),
            low(3, 0),
        );
        assert_eq!(
            tighten(fact, Type::I64).unsigned,
            unsigned_interval(U256::from(8u8), U256::from(248u8))
        );

        let signed = |lo: i64, hi: i64| signed_interval(I256::from(lo), I256::from(hi));
        let negative = RangeFact {
            signed: signed(-100, -5),
            ..with_low_bits(RangeFact::full_for(Type::I8), low(3, 0))
        };
        assert_eq!(tighten(negative, Type::I8).signed, signed(-96, -8));
        let around_zero = RangeFact {
            signed: signed(-5, 5),
            ..negative
        };
        let fact = tighten(around_zero, Type::I8);
        assert_eq!(fact.signed, signed(0, 0));
        assert_eq!(
            fact.unsigned,
            unsigned_interval(U256::zero(), U256::from(248u8))
        );

        let fact = tighten(
            with_low_bits(RangeFact::full_for(Type::I1), low(1, 1)),
            Type::I1,
        );
        assert_eq!(fact.unsigned, unsigned_interval(U256::one(), U256::one()));
        assert_eq!(fact.signed, signed(-1, -1));

        let fact = tighten(
            with_low_bits(RangeFact::full_for(Type::I8), low(8, 0xfb)),
            Type::I8,
        );
        let byte = U256::from(0xfbu8);
        assert_eq!(fact.unsigned, unsigned_interval(byte, byte));
        assert_eq!(fact.signed, signed(-5, -5));

        // 1 modulo `2**255`: 1 and `2**255 + 1`, read signed `1 - 2**255`
        // and 1.
        let half = U256::one() << 255;
        let fact = tighten(
            with_low_bits(RangeFact::full_for(Type::I256), low(255, 1)),
            Type::I256,
        );
        assert_eq!(
            fact.unsigned,
            unsigned_interval(U256::one(), half + U256::one())
        );
        assert_eq!(
            fact.signed,
            signed_interval(I256::from(half + U256::one()), I256::one())
        );

        // All 256 bits make the unsigned interval one value; the signed one
        // stays.
        let full = RangeFact::full_for(Type::I256);
        let fact = tighten(with_low_bits(full, low(256, 5)), Type::I256);
        let five = U256::from(5u8);
        assert_eq!(fact.unsigned, unsigned_interval(five, five));
        assert_eq!(fact.signed, full.signed);
    }

    #[test]
    fn tighten_keeps_crossing_bounds_and_knows_a_single_value() {
        // No multiple of eight lies in `[1, 6]`, so the fact describes no
        // value and stays.
        let fact = with_low_bits(
            unsigned_fact(U256::one(), U256::from(6u8), Type::I64),
            low(3, 0),
        );
        assert_eq!(tighten(fact, Type::I64), fact);

        let nine = U256::from(9u8);
        assert_eq!(
            tighten(unsigned_fact(nine, nine, Type::I64), Type::I64).low_bits,
            low(64, 9)
        );
    }

    #[test]
    fn interval_helpers_handle_join_intersect_singleton_and_extrema() {
        let joined = UnsignedInterval {
            lo: U256::from(1u8),
            hi: U256::from(4u8),
        }
        .join(UnsignedInterval {
            lo: U256::from(2u8),
            hi: U256::from(9u8),
        });
        assert_eq!(joined.lo, U256::from(1u8));
        assert_eq!(joined.hi, U256::from(9u8));

        let intersected = SignedInterval {
            lo: I256::from(-4i8),
            hi: I256::from(8i8),
        }
        .intersect(SignedInterval {
            lo: I256::from(0i8),
            hi: I256::from(10i8),
        })
        .unwrap();
        assert_eq!(intersected.lo, I256::from(0i8));
        assert_eq!(intersected.hi, I256::from(8i8));

        let singleton = RangeFact::singleton(Immediate::from_i256(I256::from(-1i8), Type::I8));
        assert_eq!(singleton.unsigned.lo, U256::from(255u16));
        assert_eq!(singleton.unsigned.hi, U256::from(255u16));
        assert_eq!(singleton.signed.lo, I256::from(-1i8));
        assert_eq!(singleton.signed.hi, I256::from(-1i8));

        assert_eq!(unsigned_max(Type::I8), U256::from(255u16));
        assert_eq!(signed_min(Type::I8), I256::from(i8::MIN));
        assert_eq!(signed_max(Type::I8), I256::from(i8::MAX));
        assert_eq!(unsigned_max(Type::I256), !U256::zero());
        assert_eq!(signed_min(Type::I256), I256::from(U256::one() << 255));
        assert_eq!(
            signed_max(Type::I256),
            I256::from((U256::one() << 255) - U256::one())
        );

        let mb = test_module_builder();
        let enum_ty = mb.declare_enum_type(
            "E",
            &[
                VariantData {
                    name: "A".into(),
                    explicit_discriminant: None,
                    fields: vec![],
                },
                VariantData {
                    name: "B".into(),
                    explicit_discriminant: None,
                    fields: vec![],
                },
            ],
            EnumReprHint::Default,
        );
        let Type::Compound(enum_ty) = enum_ty else {
            unreachable!();
        };
        let tag_ty = Type::EnumTag(enum_ty);
        let singleton = RangeFact::singleton(Immediate::EnumTag {
            enum_ty,
            value: I256::from(-1i8),
        });
        assert_eq!(singleton.unsigned.lo, !U256::zero());
        assert_eq!(singleton.unsigned.hi, !U256::zero());
        assert_eq!(singleton.signed.lo, I256::from(-1i8));
        assert_eq!(singleton.signed.hi, I256::from(-1i8));
        assert_eq!(unsigned_max(tag_ty), !U256::zero());
        assert_eq!(signed_min(tag_ty), I256::from(U256::one() << 255));
        assert_eq!(
            signed_max(tag_ty),
            I256::from((U256::one() << 255) - U256::one())
        );
        assert!(signed_add(signed_max(tag_ty), I256::one(), tag_ty).1);
        assert!(signed_sub(signed_min(tag_ty), I256::one(), tag_ty).1);
        assert!(!signed_add(signed_max(tag_ty), I256::zero(), tag_ty).1);
    }

    #[test]
    fn enumtag_equality_folds_without_panicking() {
        let mb = test_module_builder();
        let enum_ty = mb.declare_enum_type(
            "E",
            &[
                VariantData {
                    name: "A".into(),
                    explicit_discriminant: None,
                    fields: vec![],
                },
                VariantData {
                    name: "B".into(),
                    explicit_discriminant: None,
                    fields: vec![],
                },
            ],
            EnumReprHint::Default,
        );
        let Type::Compound(enum_ty) = enum_ty else {
            unreachable!();
        };
        let tag_ty = Type::EnumTag(enum_ty);
        let (evm, mut builder) = test_func_builder(&mb, &[], Type::I1);
        let is = evm.inst_set();
        let b0 = builder.append_block();
        let b1 = builder.append_block();
        builder.switch_to_block(b0);
        let lhs = builder.make_imm_value(Immediate::EnumTag {
            enum_ty,
            value: I256::from(1u8),
        });
        builder.insert_inst_no_result_with(|| Jump::new(is, b1));

        builder.switch_to_block(b1);
        let rhs = builder.make_imm_value(Immediate::EnumTag {
            enum_ty,
            value: I256::from(1u8),
        });
        let phi = builder.insert_inst_with(|| Phi::new(is, smallvec![(lhs, b0)]), tag_ty);
        let eq = builder.insert_inst_with(|| Eq::new(is, phi, rhs), Type::I1);
        builder.insert_inst_no_result_with(|| Return::new_single(is, eq));
        builder.seal_all();
        builder.finish();

        let module = mb.build();
        let func_ref = module.funcs()[0];
        module.func_store.view(func_ref, |func| {
            let analysis = compute_analysis(func);
            assert_eq!(
                exact_bool(func, &facts_at_exit(func, &analysis, b1), eq),
                Some(true)
            );
            let fact = fact_for_value(func, &facts_at_exit(func, &analysis, b1), phi);
            assert_eq!(fact.unsigned.lo, U256::from(1u8));
            assert_eq!(fact.unsigned.hi, U256::from(1u8));
        });
    }

    #[test]
    fn widening_moves_outward_to_type_extrema() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I8], Type::I8);
        let is = evm.inst_set();
        let block = builder.append_block();
        builder.switch_to_block(block);
        let arg = builder.args()[0];
        builder.insert_inst_no_result_with(|| Return::new_single(is, arg));
        builder.seal_all();
        builder.finish();

        let module = mb.build();
        let func_ref = module.funcs()[0];
        module.func_store.view(func_ref, |func| {
            let mut old = RangeEnv::default();
            old.insert(
                arg,
                RangeFact {
                    unsigned: UnsignedInterval {
                        lo: U256::from(5u8),
                        hi: U256::from(10u8),
                    },
                    signed: SignedInterval {
                        lo: I256::from(5i8),
                        hi: I256::from(10i8),
                    },
                    low_bits: LowBits::default(),
                },
            );

            let mut new = RangeEnv::default();
            new.insert(
                arg,
                RangeFact {
                    unsigned: UnsignedInterval {
                        lo: U256::from(4u8),
                        hi: U256::from(11u8),
                    },
                    signed: SignedInterval {
                        lo: I256::from(4i8),
                        hi: I256::from(11i8),
                    },
                    low_bits: LowBits::default(),
                },
            );

            let widened = widen_env(func, &old, &new);
            let fact = widened
                .get(&arg)
                .copied()
                .unwrap_or_else(|| RangeFact::full_for(Type::I8));
            assert_eq!(fact.unsigned.lo, U256::zero());
            assert_eq!(fact.unsigned.hi, U256::from(255u16));
            assert_eq!(fact.signed.lo, I256::from(i8::MIN));
            assert_eq!(fact.signed.hi, I256::from(i8::MAX));
        });
    }

    #[test]
    fn widening_never_shrinks_a_previous_result() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I8], Type::I8);
        let is = evm.inst_set();
        let block = builder.append_block();
        builder.switch_to_block(block);
        let arg = builder.args()[0];
        builder.insert_inst_no_result_with(|| Return::new_single(is, arg));
        builder.seal_all();
        builder.finish();

        let module = mb.build();
        let func_ref = module.funcs()[0];
        module.func_store.view(func_ref, |func| {
            let mut old = RangeEnv::default();
            old.insert(
                arg,
                RangeFact {
                    unsigned: UnsignedInterval {
                        lo: U256::zero(),
                        hi: U256::from(10u8),
                    },
                    signed: SignedInterval {
                        lo: I256::zero(),
                        hi: I256::from(10i8),
                    },
                    low_bits: LowBits::default(),
                },
            );

            let mut new = RangeEnv::default();
            new.insert(
                arg,
                RangeFact {
                    unsigned: UnsignedInterval {
                        lo: U256::from(5u8),
                        hi: U256::from(8u8),
                    },
                    signed: SignedInterval {
                        lo: I256::from(5i8),
                        hi: I256::from(8i8),
                    },
                    low_bits: LowBits::default(),
                },
            );

            let widened = widen_env(func, &old, &new);
            assert_eq!(widened.get(&arg), old.get(&arg));
        });
    }

    #[test]
    fn sparse_joins_and_widens_drop_single_sided_facts() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I8, Type::I8], Type::I8);
        let is = evm.inst_set();
        let block = builder.append_block();
        builder.switch_to_block(block);
        let &[lhs, rhs] = builder.args() else {
            panic!("expected two args");
        };
        builder.insert_inst_no_result_with(|| Return::new_single(is, lhs));
        builder.seal_all();
        builder.finish();

        let module = mb.build();
        let func_ref = module.funcs()[0];
        module.func_store.view(func_ref, |func| {
            let mut left = RangeEnv::default();
            left.insert(
                lhs,
                RangeFact {
                    unsigned: UnsignedInterval {
                        lo: U256::from(1u8),
                        hi: U256::from(10u8),
                    },
                    signed: SignedInterval {
                        lo: I256::from(1i8),
                        hi: I256::from(10i8),
                    },
                    low_bits: LowBits::default(),
                },
            );
            let mut right = RangeEnv::default();
            right.insert(
                rhs,
                RangeFact {
                    unsigned: UnsignedInterval {
                        lo: U256::from(2u8),
                        hi: U256::from(9u8),
                    },
                    signed: SignedInterval {
                        lo: I256::from(2i8),
                        hi: I256::from(9i8),
                    },
                    low_bits: LowBits::default(),
                },
            );

            assert!(join_envs(func, &left, &right).is_empty());
            assert!(widen_env(func, &left, &right).is_empty());
        });
    }

    #[test]
    fn entry_backedges_do_not_constrain_initial_arguments() {
        for indirect in [false, true] {
            for loop_on_true in [false, true] {
                let mb = test_module_builder();
                let (evm, mut builder) = test_func_builder(&mb, &[Type::I8], Type::I8);
                let is = evm.inst_set();
                let entry = builder.append_block();
                let latch = if indirect {
                    builder.append_block()
                } else {
                    entry
                };
                let exit = builder.append_block();

                builder.switch_to_block(entry);
                let arg = builder.args()[0];
                let ten = builder.make_imm_value(10i8);
                let cond = builder.insert_inst_with(|| Lt::new(is, arg, ten), Type::I1);
                let (then_block, else_block) = if loop_on_true {
                    (latch, exit)
                } else {
                    (exit, latch)
                };
                builder.insert_inst_no_result_with(|| Br::new(is, cond, then_block, else_block));
                if indirect {
                    builder.switch_to_block(latch);
                    builder.insert_inst_no_result_with(|| Jump::new(is, entry));
                }
                builder.switch_to_block(exit);
                builder.insert_inst_no_result_with(|| Return::new_single(is, arg));
                builder.seal_all();
                builder.finish();

                let module = mb.build();
                module.func_store.view(module.funcs()[0], |func| {
                    let analysis = compute_analysis(func);
                    assert_eq!(
                        fact_for_value(func, analysis.entry_env(entry), arg),
                        RangeFact::full_for(Type::I8),
                        "indirect={indirect}, loop_on_true={loop_on_true}"
                    );
                    assert!(analysis.is_reachable(exit));
                    let fact = fact_for_value(func, analysis.entry_env(exit), arg);
                    let expected = if loop_on_true { (10u8, 255u8) } else { (0, 9) };
                    assert_eq!(fact.unsigned.lo, U256::from(expected.0));
                    assert_eq!(fact.unsigned.hi, U256::from(expected.1));
                });
            }
        }
    }

    /// `v0 - v1` runs only once `v1 < v0`, so it cannot wrap.
    #[test]
    fn export_lists_guarded_subtractions_and_the_entry_facts_of_each_block() {
        let parsed = sonatina_parser::parse_module(
            r#"
target = "evm-ethereum-osaka"

func public %f(v0.i256, v1.i256) -> i256 {
    block0:
        v2.i1 = lt v1 v0;
        br v2 block1 block2;

    block1:
        v3.i256 = sub v0 v1;
        return v3;

    block2:
        return 0.i256;
}
"#,
        )
        .unwrap();
        let func_ref = parsed.module.funcs()[0];
        let sub = parsed.debug.value(func_ref, "v3").unwrap();
        parsed.module.func_store.view(func_ref, |func| {
            let facts = compute_analysis(func).export(func);
            assert_eq!(facts.guarded_subs, [func.dfg.value_inst(sub).unwrap()]);
            assert!(facts.unreachable.is_empty());
            let blocks: Vec<_> = facts.entry.iter().map(|(block, _)| *block).collect();
            assert_eq!(blocks, [BlockId(0), BlockId(1), BlockId(2)]);
        });
    }

    #[test]
    fn exported_offset_proof_requires_both_guards_on_the_same_path() {
        // The true AND proves the offset bound even with an opaque operand.
        // Only the false OR edge also proves that the header fits.
        let parsed = sonatina_parser::parse_module(
            r#"
target = "evm-ethereum-osaka"

func public %f(v0.i256, v1.i256, v2.i1, v3.i1) -> i256 {
    block0:
        v4.i256 = sub v0 36.i256;
        v5.i1 = ge v4 v1;
        v6.i1 = and v5 v2;
        v7.i256 = add 36.i256 v1;
        br v6 block1 block4;

    block1:
        v8.i1 = lt v0 68.i256;
        v9.i1 = or v3 v8;
        br v9 block2 block3;

    block2:
        v10.i256 = sub v0 v7;
        return v10;

    block3:
        v11.i256 = sub v0 v7;
        return v11;

    block4:
        v12.i256 = sub v0 v7;
        return v12;
}
"#,
        )
        .unwrap();
        let f = parsed.module.funcs()[0];
        let sub = parsed.debug.value(f, "v11").unwrap();
        parsed.module.func_store.view(f, |func| {
            let facts = compute_analysis(func).export(func);
            assert_eq!(facts.guarded_subs, [func.dfg.value_inst(sub).unwrap()]);
        });
    }

    /// Unreachable blocks never run, and the fast verifier checks no dominance
    /// in them: the first phi starts at a value defined after it. The
    /// induction starts ignore the edges from unreachable predecessors, as the
    /// fixpoint's phi joins do, so a phi of an unreachable block has none.
    #[test]
    fn induction_starts_ignore_unreachable_edges() {
        let parsed = sonatina_parser::parse_module(
            r#"
target = "evm-ethereum-osaka"

func public %dead_phi_exports_bogus_start(v0.i256) -> i256 {
    block0:
        return v0;

    block1:
        jump block2;

    block2:
        v1.i256 = phi (v2 block1) (v3 block3);
        v2.i256 = sub v0 1.i256;
        v4.i1 = lt v1 3.i256;
        br v4 block3 block4;

    block3:
        v3.i256 = add v1 1.i256;
        v5.i1 = lt v1 3.i256;
        br v5 block2 block4;

    block4:
        return v1;
}

func public %dead_pred(v0.i256, v1.i256) -> i256 {
    block0:
        jump block1;

    block1:
        v2.i256 = phi (v0 block0) (v4 block2) (v1 block4);
        v3.i1 = lt v2 3.i256;
        br v3 block2 block3;

    block2:
        v4.i256 = add v2 1.i256;
        jump block1;

    block3:
        return v2;

    block4:
        jump block1;
}
"#,
        )
        .unwrap();
        let funcs = parsed.module.funcs();
        parsed.module.func_store.view(funcs[0], |func| {
            let facts = compute_analysis(func).export(func);
            assert!(facts.induction_starts.is_empty());
        });
        let value = |name| parsed.debug.value(funcs[1], name).unwrap();
        parsed.module.func_store.view(funcs[1], |func| {
            let facts = compute_analysis(func).export(func);
            assert_eq!(facts.induction_starts, [(value("v2"), value("v0"))]);
        });
    }

    #[test]
    fn branch_condition_reads_only_the_branch_edges() {
        let parsed = sonatina_parser::parse_module(
            r#"
target = "evm-ethereum-osaka"

func public %f(v0.i1) -> i256 {
    block0:
        br v0 block1 block2;

    block1:
        return 1.i256;

    block2:
        return 2.i256;

    block3:
        return 3.i256;
}
"#,
        )
        .unwrap();
        let func_ref = parsed.module.funcs()[0];
        let cond = parsed.debug.value(func_ref, "v0").unwrap();
        parsed.module.func_store.view(func_ref, |func| {
            let edge = |to| branch_condition(func, BlockId(0), BlockId(to));
            assert_eq!(edge(1), Some((cond, true)));
            assert_eq!(edge(2), Some((cond, false)));
            assert_eq!(edge(3), None);
        });
    }

    #[test]
    fn true_edge_of_lt_refines_upper_bound() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I8], Type::I8);
        let is = evm.inst_set();

        let b0 = builder.append_block();
        let b1 = builder.append_block();
        let b2 = builder.append_block();

        builder.switch_to_block(b0);
        let arg = builder.args()[0];
        let ten = builder.make_imm_value(10i8);
        let cond = builder.insert_inst_with(|| Lt::new(is, arg, ten), Type::I1);
        builder.insert_inst_no_result_with(|| Br::new(is, cond, b1, b2));

        builder.switch_to_block(b1);
        builder.insert_inst_no_result_with(|| Return::new_single(is, arg));

        builder.switch_to_block(b2);
        builder.insert_inst_no_result_with(|| Return::new_single(is, ten));

        builder.seal_all();
        builder.finish();

        let module = mb.build();
        let func_ref = module.funcs()[0];
        module.func_store.view(func_ref, |func| {
            let analysis = compute_analysis(func);
            let fact = fact_for_value(func, analysis.entry_env(b1), arg);
            assert_eq!(fact.unsigned.lo, U256::zero());
            assert_eq!(fact.unsigned.hi, U256::from(9u8));
        });
    }

    #[test]
    fn true_edge_of_ne_refines_boundary_constant() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I8], Type::I8);
        let is = evm.inst_set();

        let b0 = builder.append_block();
        let b1 = builder.append_block();
        let b2 = builder.append_block();
        let b3 = builder.append_block();
        let b4 = builder.append_block();

        builder.switch_to_block(b0);
        let arg = builder.args()[0];
        let ten = builder.make_imm_value(10i8);
        let upper = builder.insert_inst_with(|| Le::new(is, arg, ten), Type::I1);
        builder.insert_inst_no_result_with(|| Br::new(is, upper, b1, b4));

        builder.switch_to_block(b1);
        let zero = builder.make_imm_value(0i8);
        let nonzero = builder.insert_inst_with(|| Ne::new(is, arg, zero), Type::I1);
        builder.insert_inst_no_result_with(|| Br::new(is, nonzero, b2, b3));

        builder.switch_to_block(b2);
        builder.insert_inst_no_result_with(|| Return::new_single(is, arg));

        builder.switch_to_block(b3);
        builder.insert_inst_no_result_with(|| Return::new_single(is, zero));

        builder.switch_to_block(b4);
        builder.insert_inst_no_result_with(|| Return::new_single(is, ten));

        builder.seal_all();
        builder.finish();

        let module = mb.build();
        let func_ref = module.funcs()[0];
        module.func_store.view(func_ref, |func| {
            let analysis = compute_analysis(func);
            let fact = fact_for_value(func, analysis.entry_env(b2), arg);
            assert_eq!(fact.unsigned.lo, U256::from(1u8));
            assert_eq!(fact.unsigned.hi, U256::from(10u8));
        });
    }

    #[test]
    fn false_edge_of_le_zero_stays_reachable() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I8], Type::I8);
        let is = evm.inst_set();

        let b0 = builder.append_block();
        let b1 = builder.append_block();
        let b2 = builder.append_block();

        builder.switch_to_block(b0);
        let arg = builder.args()[0];
        let zero = builder.make_imm_value(0i8);
        let cond = builder.insert_inst_with(|| Le::new(is, arg, zero), Type::I1);
        builder.insert_inst_no_result_with(|| Br::new(is, cond, b1, b2));

        builder.switch_to_block(b1);
        builder.insert_inst_no_result_with(|| Return::new_single(is, zero));

        builder.switch_to_block(b2);
        builder.insert_inst_no_result_with(|| Return::new_single(is, arg));

        builder.seal_all();
        builder.finish();

        let module = mb.build();
        let func_ref = module.funcs()[0];
        module.func_store.view(func_ref, |func| {
            let analysis = compute_analysis(func);
            assert!(analysis.is_reachable(b2));
            let fact = fact_for_value(func, analysis.entry_env(b2), arg);
            assert_eq!(fact.unsigned.lo, U256::from(1u8));
            assert_eq!(fact.unsigned.hi, U256::from(255u16));
        });
    }

    #[test]
    fn false_edge_of_is_zero_refines_value_nonzero() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I8], Type::I8);
        let is = evm.inst_set();

        let b0 = builder.append_block();
        let b1 = builder.append_block();
        let b2 = builder.append_block();

        builder.switch_to_block(b0);
        let arg = builder.args()[0];
        let cond =
            builder.insert_inst_with(|| IsZero::new(is.has_is_zero().unwrap(), arg), Type::I1);
        builder.insert_inst_no_result_with(|| Br::new(is, cond, b1, b2));

        builder.switch_to_block(b1);
        let zero = builder.make_imm_value(0i8);
        builder.insert_inst_no_result_with(|| Return::new_single(is, zero));

        builder.switch_to_block(b2);
        builder.insert_inst_no_result_with(|| Return::new_single(is, arg));

        builder.seal_all();
        builder.finish();

        let module = mb.build();
        let func_ref = module.funcs()[0];
        module.func_store.view(func_ref, |func| {
            let analysis = compute_analysis(func);
            let fact = fact_for_value(func, analysis.entry_env(b2), arg);
            assert_eq!(fact.unsigned.lo, U256::from(1u8));
            assert_eq!(fact.unsigned.hi, U256::from(255u16));
        });
    }

    #[test]
    fn range_signed_lt_extrema() {
        let min = signed_min(Type::I256);
        let max = signed_max(Type::I256);
        let almost_max = signed_pred(max).expect("i256 predecessor");

        assert_eq!(
            refine_signed_lt(
                SignedInterval { lo: min, hi: max },
                SignedInterval { lo: min, hi: min },
                true
            ),
            None
        );
        assert_eq!(
            refine_signed_lt(
                SignedInterval { lo: max, hi: max },
                SignedInterval { lo: min, hi: max },
                true
            ),
            None
        );

        let refined = refine_signed_lt(
            SignedInterval {
                lo: almost_max,
                hi: max,
            },
            SignedInterval { lo: max, hi: max },
            true,
        )
        .expect("strict upper edge should remain possible");
        assert_eq!(
            refined.0,
            SignedInterval {
                lo: almost_max,
                hi: almost_max,
            }
        );
        assert_eq!(refined.1, SignedInterval { lo: max, hi: max });
    }

    #[test]
    fn range_signed_le_extrema() {
        let min = signed_min(Type::I256);
        let max = signed_max(Type::I256);
        let almost_min = signed_succ(min).expect("i256 successor");

        assert_eq!(
            refine_signed_le(
                SignedInterval { lo: min, hi: max },
                SignedInterval { lo: max, hi: max },
                false
            ),
            None
        );
        assert_eq!(
            refine_signed_le(
                SignedInterval { lo: min, hi: min },
                SignedInterval { lo: min, hi: max },
                false
            ),
            None
        );

        let refined = refine_signed_le(
            SignedInterval {
                lo: almost_min,
                hi: almost_min,
            },
            SignedInterval {
                lo: min,
                hi: almost_min,
            },
            false,
        )
        .expect("strict lower edge should remain possible");
        assert_eq!(
            refined.0,
            SignedInterval {
                lo: almost_min,
                hi: almost_min,
            }
        );
        assert_eq!(refined.1, SignedInterval { lo: min, hi: min });
    }

    #[test]
    fn impossible_edge_is_marked_unreachable() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I8], Type::I8);
        let is = evm.inst_set();

        let b0 = builder.append_block();
        let b1 = builder.append_block();
        let b2 = builder.append_block();

        builder.switch_to_block(b0);
        let arg = builder.args()[0];
        let zero = builder.make_imm_value(0i8);
        let cond = builder.insert_inst_with(|| Lt::new(is, arg, zero), Type::I1);
        builder.insert_inst_no_result_with(|| Br::new(is, cond, b1, b2));

        builder.switch_to_block(b1);
        builder.insert_inst_no_result_with(|| Return::new_single(is, arg));

        builder.switch_to_block(b2);
        builder.insert_inst_no_result_with(|| Return::new_single(is, zero));

        builder.seal_all();
        builder.finish();

        let module = mb.build();
        let func_ref = module.funcs()[0];
        module.func_store.view(func_ref, |func| {
            let analysis = compute_analysis(func);
            assert!(!analysis.is_reachable(b1));
            assert!(analysis.is_reachable(b2));
        });
    }

    #[test]
    fn eq_bool_false_normalization_flips_truth() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I1], Type::I1);
        let is = evm.inst_set();

        let b0 = builder.append_block();
        let b1 = builder.append_block();
        let b2 = builder.append_block();

        builder.switch_to_block(b0);
        let arg = builder.args()[0];
        let zero = builder.make_imm_value(false);
        let cond = builder.insert_inst_with(|| Eq::new(is, arg, zero), Type::I1);
        builder.insert_inst_no_result_with(|| Br::new(is, cond, b1, b2));

        builder.switch_to_block(b1);
        builder.insert_inst_no_result_with(|| Return::new_single(is, arg));

        builder.switch_to_block(b2);
        builder.insert_inst_no_result_with(|| Return::new_single(is, arg));

        builder.seal_all();
        builder.finish();

        let module = mb.build();
        let func_ref = module.funcs()[0];
        module.func_store.view(func_ref, |func| {
            let analysis = compute_analysis(func);
            assert_eq!(exact_bool(func, analysis.entry_env(b1), arg), Some(false));
            assert_eq!(exact_bool(func, analysis.entry_env(b2), arg), Some(true));
        });
    }

    #[test]
    fn solver_handles_simple_linear_block() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[], Type::I8);
        let is = evm.inst_set();

        let b0 = builder.append_block();
        builder.switch_to_block(b0);
        let one = builder.make_imm_value(1i8);
        let two = builder.make_imm_value(2i8);
        let sum = builder.insert_inst_with(|| Add::new(is, one, two), Type::I8);
        builder.insert_inst_no_result_with(|| Return::new_single(is, sum));

        builder.seal_all();
        builder.finish();

        let module = mb.build();
        let func_ref = module.funcs()[0];
        module.func_store.view(func_ref, |func| {
            let analysis = compute_analysis(func);
            assert_eq!(
                exact_immediate(func, &facts_at_exit(func, &analysis, b0), sum),
                Some(Immediate::from_i256(I256::from(3i8), Type::I8))
            );
        });
    }

    #[test]
    fn solver_handles_diamond_phi_join() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I1], Type::I8);
        let is = evm.inst_set();

        let b0 = builder.append_block();
        let b1 = builder.append_block();
        let b2 = builder.append_block();
        let b3 = builder.append_block();

        builder.switch_to_block(b0);
        let cond = builder.args()[0];
        builder.insert_inst_no_result_with(|| Br::new(is, cond, b1, b2));

        builder.switch_to_block(b1);
        let one = builder.make_imm_value(1i8);
        builder.insert_inst_no_result_with(|| Jump::new(is, b3));

        builder.switch_to_block(b2);
        let five = builder.make_imm_value(5i8);
        builder.insert_inst_no_result_with(|| Jump::new(is, b3));

        builder.switch_to_block(b3);
        let phi =
            builder.insert_inst_with(|| Phi::new(is, smallvec![(one, b1), (five, b2)]), Type::I8);
        builder.insert_inst_no_result_with(|| Return::new_single(is, phi));

        builder.seal_all();
        builder.finish();

        let module = mb.build();
        let func_ref = module.funcs()[0];
        module.func_store.view(func_ref, |func| {
            let analysis = compute_analysis(func);
            let fact = fact_for_value(func, analysis.entry_env(b3), phi);
            assert_eq!(fact.unsigned.lo, U256::from(1u8));
            assert_eq!(fact.unsigned.hi, U256::from(5u8));
        });
    }

    #[test]
    fn select_ranges_over_both_values() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I1], Type::I8);
        let is = evm.inst_set();

        let b0 = builder.append_block();
        builder.switch_to_block(b0);
        let cond = builder.args()[0];
        let one = builder.make_imm_value(1i8);
        let five = builder.make_imm_value(5i8);
        let chosen = builder.insert_inst_with(|| Select::new(is, cond, one, five), Type::I8);
        builder.insert_inst_no_result_with(|| Return::new_single(is, chosen));

        builder.seal_all();
        builder.finish();

        let module = mb.build();
        let func_ref = module.funcs()[0];
        module.func_store.view(func_ref, |func| {
            let analysis = compute_analysis(func);
            let fact = fact_for_value(func, &facts_at_exit(func, &analysis, b0), chosen);
            assert_eq!(fact.unsigned.lo, U256::from(1u8));
            assert_eq!(fact.unsigned.hi, U256::from(5u8));
        });
    }

    #[test]
    fn bounded_loop_converges_without_aggressive_widening() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[], Type::I8);
        let is = evm.inst_set();

        let b0 = builder.append_block();
        let b1 = builder.append_block();
        let b2 = builder.append_block();
        let b3 = builder.append_block();

        builder.switch_to_block(b0);
        let zero = builder.make_imm_value(0i8);
        builder.insert_inst_no_result_with(|| Jump::new(is, b1));

        builder.switch_to_block(b1);
        let iter = builder.insert_inst_with(|| Phi::new(is, smallvec![(zero, b0)]), Type::I8);
        let hundred = builder.make_imm_value(100i8);
        let cond = builder.insert_inst_with(|| Lt::new(is, iter, hundred), Type::I1);
        builder.insert_inst_no_result_with(|| Br::new(is, cond, b2, b3));

        builder.switch_to_block(b2);
        let one = builder.make_imm_value(1i8);
        let [next, overflow] = builder.insert_uaddo(iter, one);
        builder.insert_inst_no_result_with(|| Jump::new(is, b1));
        builder.append_phi_arg(iter, next, b2);

        builder.switch_to_block(b3);
        builder.insert_inst_no_result_with(|| Return::new_single(is, iter));

        builder.seal_all();
        builder.finish();

        let module = mb.build();
        let func_ref = module.funcs()[0];
        module.func_store.view(func_ref, |func| {
            let analysis = compute_analysis(func);
            let fact = fact_for_value(func, analysis.entry_env(b2), iter);
            assert_eq!(fact.unsigned.lo, U256::zero());
            assert_eq!(fact.unsigned.hi, U256::from(99u8));
            assert_eq!(
                exact_bool(func, &facts_at_exit(func, &analysis, b2), overflow),
                Some(false)
            );
        });
    }

    #[test]
    fn unbounded_loop_terminates_via_widening() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I1], Type::I8);
        let is = evm.inst_set();

        let b0 = builder.append_block();
        let b1 = builder.append_block();
        let b2 = builder.append_block();
        let b3 = builder.append_block();

        builder.switch_to_block(b0);
        let zero = builder.make_imm_value(0i8);
        builder.insert_inst_no_result_with(|| Jump::new(is, b1));

        builder.switch_to_block(b1);
        let cond = builder.args()[0];
        let iter = builder.insert_inst_with(|| Phi::new(is, smallvec![(zero, b0)]), Type::I8);
        builder.insert_inst_no_result_with(|| Br::new(is, cond, b2, b3));

        builder.switch_to_block(b2);
        let one = builder.make_imm_value(1i8);
        let next = builder.insert_inst_with(|| Add::new(is, iter, one), Type::I8);
        builder.insert_inst_no_result_with(|| Jump::new(is, b1));
        builder.append_phi_arg(iter, next, b2);

        builder.switch_to_block(b3);
        builder.insert_inst_no_result_with(|| Return::new_single(is, iter));

        builder.seal_all();
        builder.finish();

        let module = mb.build();
        let func_ref = module.funcs()[0];
        module.func_store.view(func_ref, |func| {
            let analysis = compute_analysis(func);
            let fact = fact_for_value(func, analysis.entry_env(b1), iter);
            assert!(fact.is_full_for(Type::I8));
        });
    }

    #[test]
    fn checked_div_and_negation_set_overflow_false_when_guarded() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I8, Type::I8], Type::I8);
        let is = evm.inst_set();

        let b0 = builder.append_block();
        let b1 = builder.append_block();
        let b2 = builder.append_block();
        let b3 = builder.append_block();
        let b4 = builder.append_block();

        builder.switch_to_block(b0);
        let lhs = builder.args()[0];
        let rhs = builder.args()[1];
        let zero = builder.make_imm_value(0i8);
        let rhs_nonzero = builder.insert_inst_with(|| Ne::new(is, rhs, zero), Type::I1);
        builder.insert_inst_no_result_with(|| Br::new(is, rhs_nonzero, b1, b2));

        builder.switch_to_block(b1);
        let [_div, div_ov] = builder.insert_evm_udivo(lhs, rhs);
        let min = builder.make_imm_value(i8::MIN);
        let not_min = builder.insert_inst_with(|| Ne::new(is, lhs, min), Type::I1);
        builder.insert_inst_no_result_with(|| Br::new(is, not_min, b3, b4));

        builder.switch_to_block(b2);
        builder.insert_inst_no_result_with(|| Return::new_single(is, zero));

        builder.switch_to_block(b3);
        let [neg, neg_ov] = builder.insert_snego(lhs);
        builder.insert_inst_no_result_with(|| Return::new_single(is, neg));

        builder.switch_to_block(b4);
        builder.insert_inst_no_result_with(|| Return::new_single(is, lhs));

        builder.seal_all();
        builder.finish();

        let module = mb.build();
        let func_ref = module.funcs()[0];
        module.func_store.view(func_ref, |func| {
            let analysis = compute_analysis(func);
            assert_eq!(
                exact_bool(func, &facts_at_exit(func, &analysis, b1), div_ov),
                Some(false)
            );
            assert_eq!(
                exact_bool(func, &facts_at_exit(func, &analysis, b3), neg_ov),
                Some(false)
            );
        });
    }

    /// The facts at `block`'s end, as a pass replaying it from its entry
    /// sees them: exit environments keep only values live out of a block.
    fn facts_at_exit(func: &Function, analysis: &RangeAnalysis, block: BlockId) -> RangeEnv {
        let mut env = analysis.entry_env(block).clone();
        for inst in func.layout.iter_inst(block) {
            if !func.dfg.is_phi(inst) {
                analysis.transfer_inst(func, &mut env, inst);
            }
        }
        env
    }

    fn compute_analysis(func: &Function) -> RangeAnalysis {
        let mut cfg = ControlFlowGraph::new();
        cfg.compute(func);
        let mut domtree = DomTree::new();
        domtree.compute(&cfg);
        let mut lpt = LoopTree::new();
        lpt.compute(&cfg, &domtree);
        let mut analysis = RangeAnalysis::default();
        analysis.compute(func, &cfg, &domtree, &lpt);
        analysis
    }
}
