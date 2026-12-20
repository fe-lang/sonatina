use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;
use sonatina_ir::{
    BlockId, Function, InstId, InstSetExt, U256, ValueId,
    inst::{control_flow::BranchKind, evm::machine_inst_set::EvmMachineInstKind},
    isa::{Isa, evm::EvmMachine},
};

use crate::{
    machinst::vcode::{JumpTableFixup, Label, VCode, VCodeFixup, VCodeInst},
    optim::evm_cost::{
        JUMPDEST_BYTES, JUMPDEST_GAS, STACK_DUP_GAS, STACK_OP_BYTES, apply_growth_margin,
    },
};

use super::{
    LateCleanupProfile, RunsTarget, SwitchLoweringStrategy, is_plain_inst,
    late_block_merge::{block_insts, inst_estimated_size, replace_block_insts},
    opcode::OpCode,
    referenced_insn_label_targets,
};

/// Minimum number of explicit cases before lowering a bounded `BrTable`
/// (no runtime bounds check) through a packed `PUSH32` jump table.
const MIN_BOUNDED_DENSE_CASES: usize = 5;
/// Minimum number of explicit cases before lowering an unbounded `BrTable`
/// (requires one `LT + JUMPI` guard) through a packed `PUSH32` jump table.
const MIN_UNBOUNDED_DENSE_CASES: usize = 9;
/// Maximum number of 2-byte target offsets packed into a single `PUSH32` word.
pub(crate) const MAX_DENSE_ENTRIES: usize = 16;
/// Number of reachable outcomes required for the bounded 4-target (`0..=3`) extension.
pub(crate) const FOUR_TARGET_ENTRIES: usize = 4;
/// Uncompressed `Abs16` jump-table dispatch cost (`PUSH1 4; SHL; PUSH32; SWAP1;
/// SHL; PUSH1 240; SHR; JUMP`), excluding destination `JUMPDEST`s.
pub(crate) const ABS16_DISPATCH_GAS: u64 = 29;
pub(crate) const ABS16_DISPATCH_BYTES: u64 = 42;

/// Jump-table lowering policy derived once per effective function policy.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) enum DenseJumpTableMode {
    /// Never lower switches through packed `PUSH32` jump tables.
    #[default]
    Disabled,
    /// Existing dense jump tables: bounded `>= 5` cases or unbounded `>= 9` cases.
    Standard,
    /// Only bounded switches that save bytes even before relative compression.
    Compact,
    /// Existing dense jump tables plus profitable bounded 4-target (`0..=3`,
    /// `ub == 3`, 4 distinct reachable outcomes) tables priced against `runs`.
    StandardWithFourTarget(RunsTarget),
}

impl DenseJumpTableMode {
    /// Derives jump-table eligibility once per effective function policy.
    ///
    /// - Explicit linear and tree strategies disable packed tables.
    /// - Size optimization uses bounded, byte-profitable tables only.
    /// - `Auto` + `Speed` with an explicit non-min-size [`RunsTarget`] enables
    ///   standard tables plus bounded 4-target tables priced against `runs`.
    /// - `Auto` + `Speed` without an explicit cost policy (ordinary O1/O2), or
    ///   `Auto` with non-min-size runs under another cleanup profile, enables
    ///   standard (`>= 5` bounded / `>= 9` unbounded) tables only.
    pub(crate) const fn for_policy(
        strategy: SwitchLoweringStrategy,
        profile: LateCleanupProfile,
        effective_runs: Option<RunsTarget>,
    ) -> Self {
        if !matches!(strategy, SwitchLoweringStrategy::Auto) {
            return Self::Disabled;
        }
        match (profile, effective_runs) {
            (LateCleanupProfile::Off, Some(RunsTarget::Finite(0))) => Self::Disabled,
            (LateCleanupProfile::Size, None) | (_, Some(RunsTarget::Finite(0))) => Self::Compact,
            (LateCleanupProfile::Speed, Some(runs)) => Self::StandardWithFourTarget(runs),
            (_, Some(_)) => Self::Standard,
            (LateCleanupProfile::Speed, None) => Self::Standard,
            (_, None) => Self::Disabled,
        }
    }

    pub(crate) const fn is_enabled(self) -> bool {
        !matches!(self, Self::Disabled)
    }

    /// A nonzero linear case needs at least PUSH1, EQ, PUSH1 and JUMPI
    /// (six bytes). Discount one case for a cheaper zero test and a possible
    /// new JUMPDEST at the default. Charge the full uncompressed dispatch.
    /// Key counts survive edge splitting even when target identities change.
    pub(crate) fn admits_keys(self, cases: usize, upper: Option<u64>) -> bool {
        self != Self::Compact
            || (upper.is_some_and(|n| n < MAX_DENSE_ENTRIES as u64)
                && cases.saturating_sub(1) as u64 * 6 >= ABS16_DISPATCH_BYTES)
    }

    pub(crate) const fn four_target_runs(self) -> Option<RunsTarget> {
        match self {
            Self::StandardWithFourTarget(runs) => Some(runs),
            Self::Disabled | Self::Standard | Self::Compact => None,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct DenseJumpTable {
    pub(crate) targets: SmallVec<[BlockId; MAX_DENSE_ENTRIES]>,
    pub(crate) needs_bounds_check: bool,
}

/// Returns `true` when `scrutinee` with `case_count` distinct keys in `0..16`
/// and `replaced_tests` comparisons meets the standard (`>= 5` bounded / `>= 9`
/// unbounded) threshold for a packed `PUSH32` jump table.
pub(crate) fn qualifies_for_dense_jump_table(
    func: &Function,
    scrutinee: ValueId,
    case_count: usize,
    replaced_tests: usize,
    distinct_targets: usize,
) -> bool {
    if func.dfg.value_is_imm(scrutinee)
        || case_count > MAX_DENSE_ENTRIES
        || distinct_targets < MIN_BOUNDED_DENSE_CASES
    {
        return false;
    }
    match known_u64_upper_bound(func, scrutinee, 4) {
        Some(ub) if ub < MAX_DENSE_ENTRIES as u64 => {
            case_count >= MIN_BOUNDED_DENSE_CASES && replaced_tests >= MIN_BOUNDED_DENSE_CASES - 1
        }
        _ => {
            case_count >= MIN_UNBOUNDED_DENSE_CASES
                && replaced_tests >= MIN_UNBOUNDED_DENSE_CASES - 1
        }
    }
}

/// Resolves the semantic destination and incoming phi arguments reached by
/// stepping from `from` to `target`, looking through bare single-jump
/// trampoline blocks (such as critical-edge or stackify split bridges).
///
/// This keeps 4-target outcome distinctness invariant across
/// `CriticalEdgeSplitter` and `StackifyEdgeSplitter`: splitting parallel edges
/// to the same destination yields identical `(dest, phi_inputs)` pairs, while
/// edges targeting a phi-bearing block with differing inputs stay distinct.
pub(crate) fn resolve_branch_outcome(
    func: &Function,
    from: BlockId,
    target: BlockId,
) -> (BlockId, SmallVec<[ValueId; 4]>) {
    let mut pred = from;
    let mut cur = target;
    let mut visited: SmallVec<[BlockId; 8]> = SmallVec::new();
    let mut visited_set: Option<FxHashSet<BlockId>> = None;
    loop {
        let seen = match &visited_set {
            Some(set) => set.contains(&cur),
            None => visited.contains(&cur),
        };
        if seen {
            // Canonicalize pure bare-jump cycles by minimum BlockId so splitting
            // edges entering the cycle keeps outcome distinctness invariant.
            let cycle_start = visited
                .iter()
                .position(|&b| b == cur)
                .expect("seen block present in visited");
            let canon = visited[cycle_start..]
                .iter()
                .copied()
                .min()
                .expect("cycle non-empty");
            return (canon, SmallVec::new());
        }
        let Some(first) = func.layout.first_inst_of(cur) else {
            break;
        };
        let last = func
            .layout
            .last_inst_of(cur)
            .expect("block with first has last");
        if first != last {
            break;
        }
        let Some(jump) = func.dfg.cast_jump(first) else {
            break;
        };
        let next = *jump.dest();
        if next == cur {
            return (cur, SmallVec::new());
        }
        visited.push(cur);
        if let Some(set) = &mut visited_set {
            set.insert(cur);
        } else if visited.len() == 16 {
            visited_set = Some(visited.iter().copied().collect());
        }
        pred = cur;
        cur = next;
    }

    let mut phi_inputs = SmallVec::new();
    for inst in func.layout.iter_inst(cur) {
        let Some(phi) = func.dfg.cast_phi(inst) else {
            break;
        };
        if let Some(&(val, _)) = phi.args().iter().find(|(_, p)| *p == pred) {
            phi_inputs.push(val);
        }
    }
    (cur, phi_inputs)
}

/// Returns whether `block` is a bare single-jump trampoline (no phis and only a
/// non-self `jump` instruction).
pub(crate) fn is_bare_jump_trampoline(func: &Function, block: BlockId) -> bool {
    let Some(first) = func.layout.first_inst_of(block) else {
        return false;
    };
    let last = func
        .layout
        .last_inst_of(block)
        .expect("block with first has last");
    first == last
        && func
            .dfg
            .cast_jump(first)
            .is_some_and(|jump| *jump.dest() != block)
}

/// Conservative profitability check for lowering a direct 4-target (`0..=3`,
/// `ub == 3`) `br_table` through a packed jump table instead of a linear
/// equality chain.
///
/// Uses a uniform distribution over the 4 reachable lanes (`scale = 4`) as a
/// documented heuristic, and prices the jump table with the uncompressed
/// `Abs16` upper estimate (`42 B, 29 gas` plus 4 destination `JUMPDEST`s) so
/// admission never depends on post-layout `Rel8` compression. Depends only on
/// the explicit case key order and `runs`, so it is invariant across edge
/// splitting.
pub(crate) fn four_target_direct_is_profitable(keys: &[usize], runs: RunsTarget) -> bool {
    if !(keys.len() == 3 || keys.len() == FOUR_TARGET_ENTRIES) {
        return false;
    }

    let mut cum_gas = 0u64;
    let mut old_gas_x4 = 0u64;
    let mut old_bytes = 0u64;
    for (idx, &key) in keys.iter().enumerate() {
        let (key_gas, key_bytes) = if key == 0 { (2, 1) } else { (3, 2) };
        let (dup_gas, dup_bytes) = if idx + 1 < keys.len() {
            (STACK_DUP_GAS, STACK_OP_BYTES)
        } else {
            (0, 0)
        };
        // EQ (3 gas, 1 B) + conservative PUSH1 target (3 gas, 2 B) + JUMPI (10 gas, 1 B).
        let case_gas = dup_gas + key_gas + 16;
        let case_bytes = dup_bytes + key_bytes + 4;
        cum_gas += case_gas;
        old_bytes += case_bytes;
        old_gas_x4 += cum_gas + JUMPDEST_GAS;
    }
    // Taken case targets each need a JUMPDEST; conservatively treat default as
    // zero-cost fallthrough.
    old_bytes += (keys.len() as u64) * JUMPDEST_BYTES;
    if keys.len() == 3 {
        old_gas_x4 += cum_gas;
    }

    let new_gas_x4 = (FOUR_TARGET_ENTRIES as u64) * (ABS16_DISPATCH_GAS + JUMPDEST_GAS);
    let new_bytes = ABS16_DISPATCH_BYTES + (FOUR_TARGET_ENTRIES as u64) * JUMPDEST_BYTES;

    let gas_saved_x4 = i128::from(old_gas_x4) - i128::from(new_gas_x4);
    let bytes_added = apply_growth_margin(new_bytes as i64 - old_bytes as i64);
    runs.pays_scaled(gas_saved_x4, bytes_added, FOUR_TARGET_ENTRIES as i128)
}

/// Returns a packed 2-byte jump-table plan when `inst` is a dense `BrTable`
/// over `0..N` (`N <= 16`) admitted under `mode`.
pub(crate) fn dense_jump_table_for_mode(
    func: &Function,
    inst: InstId,
    mode: DenseJumpTableMode,
) -> Option<DenseJumpTable> {
    if !mode.is_enabled() {
        return None;
    }
    let BranchKind::BrTable(table) = func.dfg.branch_info(inst)?.branch_kind() else {
        return None;
    };
    let default = (*table.default())?;
    let scrutinee = *table.scrutinee();
    if func.dfg.value_is_imm(scrutinee) {
        return None;
    }
    let cases = table.table();
    if cases.is_empty() || cases.len() > MAX_DENSE_ENTRIES {
        return None;
    }

    let mut max_key: usize = 0;
    let mut seen_mask: u16 = 0;
    let mut entries: SmallVec<[(usize, BlockId); MAX_DENSE_ENTRIES]> =
        SmallVec::with_capacity(cases.len());
    for &(val, dest) in cases {
        let key_u256 = func.dfg.value_imm(val)?.as_i256().to_u256();
        if key_u256 >= U256::from(MAX_DENSE_ENTRIES) {
            return None;
        }
        let key = key_u256.as_usize();
        if (seen_mask & (1u16 << key)) != 0 {
            return None;
        }
        seen_mask |= 1u16 << key;
        max_key = max_key.max(key);
        entries.push((key, dest));
    }

    let ub = known_u64_upper_bound(func, scrutinee, 4);
    if !mode.admits_keys(cases.len(), ub)
        || (mode == DenseJumpTableMode::Compact && ub.is_some_and(|n| n < max_key as u64))
    {
        return None;
    }
    if cases.len() >= MIN_BOUNDED_DENSE_CASES {
        let (table_len, needs_bounds_check) = match ub {
            Some(ub) if ub < MAX_DENSE_ENTRIES as u64 => {
                let len = (ub as usize + 1).max(max_key + 1);
                (len, false)
            }
            _ => {
                if cases.len() < MIN_UNBOUNDED_DENSE_CASES {
                    return None;
                }
                (max_key + 1, true)
            }
        };

        let mut targets: SmallVec<[BlockId; MAX_DENSE_ENTRIES]> =
            SmallVec::with_capacity(table_len);
        targets.resize(table_len, default);
        for (key, dest) in entries {
            targets[key] = dest;
        }

        return Some(DenseJumpTable {
            targets,
            needs_bounds_check,
        });
    }

    // Bounded 4-target extension: proven `ub == 3` (no runtime guard), 3 unique
    // in-range keys + default covering the 4th lane OR all 4 explicit keys
    // `0..=3`, exactly 4 distinct reachable semantic outcomes, and profitable
    // under the conservative Abs16 cost model.
    let runs = mode.four_target_runs()?;
    if ub != Some((FOUR_TARGET_ENTRIES - 1) as u64)
        || max_key >= FOUR_TARGET_ENTRIES
        || !(cases.len() == 3 || cases.len() == FOUR_TARGET_ENTRIES)
    {
        return None;
    }

    let mut targets: SmallVec<[BlockId; MAX_DENSE_ENTRIES]> =
        SmallVec::with_capacity(FOUR_TARGET_ENTRIES);
    targets.resize(FOUR_TARGET_ENTRIES, default);
    let mut keys: SmallVec<[usize; FOUR_TARGET_ENTRIES]> = SmallVec::with_capacity(entries.len());
    for (key, dest) in entries {
        targets[key] = dest;
        keys.push(key);
    }

    let from = func.layout.inst_block(inst);
    let mut outcomes: SmallVec<[(BlockId, SmallVec<[ValueId; 4]>); FOUR_TARGET_ENTRIES]> =
        SmallVec::with_capacity(FOUR_TARGET_ENTRIES);
    for &dest in &targets {
        let outcome = resolve_branch_outcome(func, from, dest);
        if outcomes.contains(&outcome) {
            return None;
        }
        outcomes.push(outcome);
    }

    if !four_target_direct_is_profitable(&keys, runs) {
        return None;
    }

    Some(DenseJumpTable {
        targets,
        needs_bounds_check: false,
    })
}

fn type_bit_width(ty: sonatina_ir::Type) -> Option<usize> {
    match ty {
        sonatina_ir::Type::I1 => Some(1),
        sonatina_ir::Type::I8 => Some(8),
        sonatina_ir::Type::I16 => Some(16),
        sonatina_ir::Type::I32 => Some(32),
        sonatina_ir::Type::I64 => Some(64),
        sonatina_ir::Type::I128 => Some(128),
        sonatina_ir::Type::I256 => Some(256),
        _ => None,
    }
}

fn low_bit_mask(bits: usize) -> U256 {
    if bits == 0 {
        U256::zero()
    } else if bits >= 256 {
        U256::MAX
    } else {
        (U256::one() << bits) - U256::one()
    }
}

// Before legalization some producers, such as object loads, have no
// machine instruction. Treat those as unknown in both range queries.
fn machine_producer(func: &Function, inst: InstId) -> Option<EvmMachineInstKind<'_>> {
    let is = EvmMachine::new(func.ctx().triple).inst_set();
    let inst = func.dfg.inst(inst);
    is.contains_inst(inst).then(|| is.resolve_inst(inst))
}

fn known_u256_possible_ones(func: &Function, value: ValueId, depth: u8) -> U256 {
    let Some(width) = type_bit_width(func.dfg.value_ty(value)) else {
        return U256::MAX;
    };
    let ty_mask = low_bit_mask(width);
    if let Some(imm) = func.dfg.value_imm(value) {
        return imm.as_i256().to_u256() & ty_mask;
    }
    if depth == 0 {
        return ty_mask;
    }
    let Some(inst) = func.dfg.value_inst(value) else {
        return ty_mask;
    };
    let Some(producer) = machine_producer(func, inst) else {
        return ty_mask;
    };
    match producer {
        EvmMachineInstKind::And(and) => {
            known_u256_possible_ones(func, *and.lhs(), depth - 1)
                & known_u256_possible_ones(func, *and.rhs(), depth - 1)
                & ty_mask
        }
        EvmMachineInstKind::Or(or) => {
            (known_u256_possible_ones(func, *or.lhs(), depth - 1)
                | known_u256_possible_ones(func, *or.rhs(), depth - 1))
                & ty_mask
        }
        EvmMachineInstKind::Xor(xor) => {
            (known_u256_possible_ones(func, *xor.lhs(), depth - 1)
                | known_u256_possible_ones(func, *xor.rhs(), depth - 1))
                & ty_mask
        }
        EvmMachineInstKind::Shr(shr) => {
            let Some(bits_width) = type_bit_width(func.dfg.value_ty(*shr.bits())) else {
                return ty_mask;
            };
            let Some(bits_imm) = func.dfg.value_imm(*shr.bits()) else {
                return ty_mask;
            };
            let bits = bits_imm.as_i256().to_u256() & low_bit_mask(bits_width);
            if bits >= U256::from(width) {
                return U256::zero();
            }
            let src = known_u256_possible_ones(func, *shr.value(), depth - 1) & ty_mask;
            src >> bits.as_usize()
        }
        EvmMachineInstKind::Shl(shl) => {
            let Some(bits_width) = type_bit_width(func.dfg.value_ty(*shl.bits())) else {
                return ty_mask;
            };
            let Some(bits_imm) = func.dfg.value_imm(*shl.bits()) else {
                return ty_mask;
            };
            let bits = bits_imm.as_i256().to_u256() & low_bit_mask(bits_width);
            if bits >= U256::from(width) {
                return U256::zero();
            }
            let src = known_u256_possible_ones(func, *shl.value(), depth - 1);
            (src << bits.as_usize()) & ty_mask
        }
        EvmMachineInstKind::EvmUmod(umod) => {
            let Some(rhs_imm) = func.dfg.value_imm(*umod.rhs()) else {
                return ty_mask;
            };
            let modulus = rhs_imm.as_i256().to_u256() & ty_mask;
            if modulus.is_zero() {
                return U256::zero();
            }
            let max = modulus - U256::one();
            low_bit_mask(max.bits()) & ty_mask
        }
        EvmMachineInstKind::EvmByte(byte) => {
            let byte_mask = U256::from(u8::MAX) & ty_mask;
            let Some(pos_width) = type_bit_width(func.dfg.value_ty(*byte.pos())) else {
                return byte_mask;
            };
            let Some(pos_imm) = func.dfg.value_imm(*byte.pos()) else {
                return byte_mask;
            };
            let pos = pos_imm.as_i256().to_u256() & low_bit_mask(pos_width);
            if pos >= U256::from(32u8) {
                return U256::zero();
            }
            let value_bytes = width.div_ceil(8);
            let pos = pos.as_usize();
            if pos < 32 - value_bytes {
                return U256::zero();
            }
            let shift = (31 - pos) * 8;
            let src = known_u256_possible_ones(func, *byte.value(), depth - 1) & ty_mask;
            ((src >> shift) & U256::from(u8::MAX)) & ty_mask
        }
        _ => ty_mask,
    }
}

/// Sound upper bound on the unsigned value of `value` in normalized 256-bit
/// EVM machine IR, when provably `<= u64::MAX`.
pub(crate) fn known_u64_upper_bound(func: &Function, value: ValueId, depth: u8) -> Option<u64> {
    let arith = known_u64_arith_upper_bound(func, value, depth);
    let mask = known_u256_possible_ones(func, value, depth);
    let mask_ub = (mask <= U256::from(u64::MAX)).then(|| mask.as_u64());
    match (arith, mask_ub) {
        (Some(a), Some(b)) => Some(a.min(b)),
        (Some(a), None) => Some(a),
        (None, Some(b)) => Some(b),
        (None, None) => None,
    }
}

fn known_u64_arith_upper_bound(func: &Function, value: ValueId, depth: u8) -> Option<u64> {
    if let Some(imm) = func.dfg.value_imm(value) {
        let u = imm.as_i256().to_u256();
        return (u <= U256::from(u64::MAX)).then(|| u.as_u64());
    }
    if depth == 0 {
        return None;
    }
    let inst = func.dfg.value_inst(value)?;
    match machine_producer(func, inst)? {
        EvmMachineInstKind::Shr(shr) => {
            let bits = func.dfg.value_imm(*shr.bits())?.as_i256().to_u256();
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
                if let Some(src_ub) = known_u64_arith_upper_bound(func, *shr.value(), depth - 1) {
                    return Some(max.min(src_ub.checked_shr(shift).unwrap_or(0)));
                }
                return Some(max);
            }
            known_u64_arith_upper_bound(func, *shr.value(), depth - 1)
                .map(|src_ub| src_ub.checked_shr(shift).unwrap_or(0))
        }
        EvmMachineInstKind::And(and) => {
            let lhs = known_u64_arith_upper_bound(func, *and.lhs(), depth - 1);
            let rhs = known_u64_arith_upper_bound(func, *and.rhs(), depth - 1);
            match (lhs, rhs) {
                (Some(a), Some(b)) => Some(a.min(b)),
                (Some(a), None) => Some(a),
                (None, Some(b)) => Some(b),
                (None, None) => None,
            }
        }
        EvmMachineInstKind::EvmUmod(umod) => {
            let modulus = func.dfg.value_imm(*umod.rhs())?.as_i256().to_u256();
            if modulus.is_zero() {
                return Some(0);
            }
            let max = modulus - U256::one();
            (max <= U256::from(u64::MAX)).then(|| max.as_u64())
        }
        EvmMachineInstKind::EvmByte(_) => Some(u8::MAX as u64),
        _ => None,
    }
}

fn is_push_u8(vcode: &VCode<OpCode>, inst: VCodeInst, expected: u8) -> bool {
    (vcode.insts[inst] as u8) == (OpCode::PUSH1 as u8)
        && vcode.fixups.get(inst).is_none()
        && vcode
            .inst_imm_bytes
            .get(inst)
            .is_some_and(|(_, bytes)| bytes.as_slice() == [expected])
}

/// Compresses local forward `Abs16` `PUSH32` jump-table dispatches into 1-byte
/// PC-relative `Rel8` dispatches (`PUSH32; ...; BYTE; PC; ADD; JUMP`, 19 gas
/// vs 29 gas, 37 bytes vs 42 bytes after post-compression `SWAP1` hoisting)
/// whenever every target block is provably within `[pc_of_PC, pc_of_PC + 255]`
/// under conservative worst-case sizing.
pub(crate) fn compress_rel8_jump_tables(
    vcode: &mut VCode<OpCode>,
    block_order: &[BlockId],
) -> bool {
    if !vcode
        .fixups
        .values()
        .any(|(_, fixup)| matches!(fixup, VCodeFixup::JumpTable(JumpTableFixup::Abs16(_))))
    {
        return false;
    }

    let label_targets = referenced_insn_label_targets(vcode);
    let mut block_idx_of: FxHashMap<BlockId, usize> = FxHashMap::default();
    let mut upper_block_start: FxHashMap<BlockId, usize> = FxHashMap::default();
    let mut upper_block_end: FxHashMap<BlockId, usize> = FxHashMap::default();
    let mut cursor = 0usize;
    for (idx, &block) in block_order.iter().enumerate() {
        block_idx_of.insert(block, idx);
        upper_block_start.insert(block, cursor);
        for inst in vcode.block_insns(block) {
            cursor += inst_estimated_size(vcode, inst);
        }
        upper_block_end.insert(block, cursor);
    }

    let mut changed = false;
    for (cur_idx, &block) in block_order.iter().enumerate() {
        let insts = block_insts(vcode, block);
        if insts.len() < 8 {
            continue;
        }
        let mut rebuilt = Vec::with_capacity(insts.len());
        let mut block_changed = false;
        let mut i = 0usize;
        while i < insts.len() {
            if i + 8 <= insts.len() {
                let slice = &insts[i..i + 8];
                let push4 = slice[0];
                let shl1 = slice[1];
                let push_tbl = slice[2];
                let swap1 = slice[3];
                let shl2 = slice[4];
                let push240 = slice[5];
                let shr = slice[6];
                let jump = slice[7];

                let pattern_ok = !slice.iter().any(|inst| label_targets.contains(inst))
                    && is_push_u8(vcode, push4, 4)
                    && is_plain_inst(vcode, &label_targets, shl1)
                    && (vcode.insts[shl1] as u8) == (OpCode::SHL as u8)
                    && (vcode.insts[push_tbl] as u8) == (OpCode::PUSH32 as u8)
                    && is_plain_inst(vcode, &label_targets, swap1)
                    && (vcode.insts[swap1] as u8) == (OpCode::SWAP1 as u8)
                    && is_plain_inst(vcode, &label_targets, shl2)
                    && (vcode.insts[shl2] as u8) == (OpCode::SHL as u8)
                    && is_push_u8(vcode, push240, 240)
                    && is_plain_inst(vcode, &label_targets, shr)
                    && (vcode.insts[shr] as u8) == (OpCode::SHR as u8)
                    && is_plain_inst(vcode, &label_targets, jump)
                    && (vcode.insts[jump] as u8) == (OpCode::JUMP as u8);

                if pattern_ok
                    && let Some((_, VCodeFixup::JumpTable(JumpTableFixup::Abs16(labels)))) =
                        vcode.fixups.get(push_tbl)
                {
                    let tail_after_jump: usize = insts[i + 8..]
                        .iter()
                        .map(|&inst| inst_estimated_size(vcode, inst))
                        .sum();
                    let cur_end = upper_block_end[&block];
                    let fits_rel8 = labels.iter().all(|&lbl| {
                        let Label::Block(dest) = vcode.labels[lbl] else {
                            return false;
                        };
                        let Some(&dest_idx) = block_idx_of.get(&dest) else {
                            return false;
                        };
                        if dest_idx <= cur_idx {
                            return false;
                        }
                        let between = upper_block_start[&dest] - cur_end;
                        // New sequence ends with `PC (1) + ADD (1) + JUMP (1)` = 3 bytes.
                        3 + tail_after_jump + between <= usize::from(u8::MAX)
                    });

                    if fits_rel8 {
                        let labels = labels.clone();
                        let ir = vcode.inst_ir[push_tbl];

                        let byte_inst = vcode.insts.push(OpCode::BYTE);
                        vcode.inst_ir[byte_inst] = ir;
                        let pc_inst = vcode.insts.push(OpCode::PC);
                        vcode.inst_ir[pc_inst] = ir;
                        let add_inst = vcode.insts.push(OpCode::ADD);
                        vcode.inst_ir[add_inst] = ir;

                        vcode.fixups.insert((
                            push_tbl,
                            VCodeFixup::JumpTable(JumpTableFixup::Rel8 { pc_inst, labels }),
                        ));
                        vcode.inst_imm_bytes.remove(push4);
                        vcode.inst_imm_bytes.remove(push240);

                        rebuilt.extend_from_slice(&[
                            push_tbl, swap1, byte_inst, pc_inst, add_inst, jump,
                        ]);
                        block_changed = true;
                        i += 8;
                        continue;
                    }
                }
            }
            rebuilt.push(insts[i]);
            i += 1;
        }

        if block_changed {
            replace_block_insts(vcode, block, &rebuilt);
            changed = true;
        }
    }

    changed
}

#[cfg(test)]
mod tests {
    use smallvec::smallvec;
    use sonatina_ir::{
        BlockId, Immediate, Linkage, Signature, Type,
        builder::ModuleBuilder,
        func_cursor::InstInserter,
        inst::{
            arith::Shr,
            control_flow::{BrTable, Return},
            evm::{EvmByte, EvmUmod},
            logic::And,
        },
        isa::evm::EvmMachine,
        module::ModuleCtx,
    };

    use super::*;
    use crate::isa::evm::test_util::osaka_triple;

    fn machine_builder() -> ModuleBuilder {
        ModuleBuilder::new(ModuleCtx::new(&EvmMachine::new(osaka_triple())))
    }

    #[test]
    fn known_u64_upper_bound_handles_shr_and_umod_and_byte() {
        let mb = machine_builder();
        let f = mb
            .declare_function(Signature::new(
                "bounds",
                Linkage::Public,
                &[Type::I256],
                &[],
            ))
            .unwrap();
        let mut fb = mb.func_builder::<InstInserter>(f);
        let bb = fb.append_block();
        fb.switch_to_block(bb);
        let is = EvmMachine::new(osaka_triple()).inst_set();
        let arg = fb.args()[0];

        let c252 = fb.make_imm_value(Immediate::from(252u32));
        let shr252 = fb.insert_inst(Shr::new(is, c252, arg), Type::I256);
        let c256 = fb.make_imm_value(Immediate::from(256u32));
        let shr256 = fb.insert_inst(Shr::new(is, c256, arg), Type::I256);
        let c15 = fb.make_imm_value(Immediate::from(15u32));
        let and15 = fb.insert_inst(And::new(is, arg, c15), Type::I256);
        let c6 = fb.make_imm_value(Immediate::from(6u32));
        let umod6 = fb.insert_inst(EvmUmod::new(is, arg, c6), Type::I256);
        let c0 = fb.make_imm_value(Immediate::from(0u32));
        let umod0 = fb.insert_inst(EvmUmod::new(is, arg, c0), Type::I256);
        let byte = fb.insert_inst(EvmByte::new(is, c0, arg), Type::I256);
        fb.insert_inst_no_result(Return::new_unit(is));
        fb.seal_all();
        fb.finish();

        let module = mb.build();
        module.func_store.view(f, |func| {
            assert_eq!(known_u64_upper_bound(func, arg, 4), None);
            assert_eq!(known_u64_upper_bound(func, shr252, 4), Some(15));
            assert_eq!(known_u64_upper_bound(func, shr256, 4), Some(0));
            assert_eq!(known_u64_upper_bound(func, and15, 4), Some(15));
            assert_eq!(known_u64_upper_bound(func, umod6, 4), Some(5));
            assert_eq!(known_u64_upper_bound(func, umod0, 4), Some(0));
            assert_eq!(known_u64_upper_bound(func, byte, 4), Some(255));
        });
    }

    #[test]
    fn known_u64_upper_bound_tracks_masked_evm_byte_and_wide_shr() {
        let mb = machine_builder();
        let f = mb
            .declare_function(Signature::new(
                "masked_byte_bounds",
                Linkage::Public,
                &[Type::I256, Type::I256],
                &[],
            ))
            .unwrap();
        let mut fb = mb.func_builder::<InstInserter>(f);
        let bb = fb.append_block();
        fb.switch_to_block(bb);
        let is = EvmMachine::new(osaka_triple()).inst_set();
        let word = fb.args()[0];
        let dyn_idx = fb.args()[1];

        let mut mask_u256 = U256::zero();
        for _ in 0..18 {
            mask_u256 = (mask_u256 << 8) | U256::from(0x0fu8);
        }
        let mask = fb.make_imm_value(Immediate::from_i256(mask_u256.into(), Type::I256));
        let c4 = fb.make_imm_value(Immediate::from(4u32));
        let shr4 = fb.insert_inst(Shr::new(is, c4, word), Type::I256);
        let hi_nibbles = fb.insert_inst(And::new(is, shr4, mask), Type::I256);

        let c13 = fb.make_imm_value(Immediate::from(13u32));
        let c14 = fb.make_imm_value(Immediate::from(14u32));
        let c31 = fb.make_imm_value(Immediate::from(31u32));
        let c32 = fb.make_imm_value(Immediate::from(32u32));
        let c136 = fb.make_imm_value(Immediate::from(136u32));
        let byte13 = fb.insert_inst(EvmByte::new(is, c13, hi_nibbles), Type::I256);
        let byte14 = fb.insert_inst(EvmByte::new(is, c14, hi_nibbles), Type::I256);
        let byte31 = fb.insert_inst(EvmByte::new(is, c31, hi_nibbles), Type::I256);
        let byte32 = fb.insert_inst(EvmByte::new(is, c32, hi_nibbles), Type::I256);
        let byte_dyn = fb.insert_inst(EvmByte::new(is, dyn_idx, hi_nibbles), Type::I256);
        let top_shr = fb.insert_inst(Shr::new(is, c136, hi_nibbles), Type::I256);

        let default = fb.append_block();
        let arms: Vec<_> = (0..15).map(|_| fb.append_block()).collect();
        let cases: Vec<_> = arms
            .iter()
            .enumerate()
            .map(|(k, &arm)| (fb.make_imm_value(Immediate::from(k as u32)), arm))
            .collect();
        fb.insert_inst_no_result(BrTable::new(is, byte14, Some(default), cases));
        for arm in arms {
            fb.switch_to_block(arm);
            fb.insert_inst_no_result(Return::new_unit(is));
        }
        fb.switch_to_block(default);
        fb.insert_inst_no_result(Return::new_unit(is));
        fb.seal_all();
        fb.finish();

        let module = mb.build();
        module.func_store.view(f, |func| {
            let br = func.layout.last_inst_of(bb).expect("br_table terminator");
            assert_eq!(known_u64_upper_bound(func, byte13, 4), Some(0));
            assert_eq!(known_u64_upper_bound(func, byte14, 4), Some(15));
            assert_eq!(known_u64_upper_bound(func, byte31, 4), Some(15));
            assert_eq!(known_u64_upper_bound(func, byte32, 4), Some(0));
            assert_eq!(known_u64_upper_bound(func, byte_dyn, 4), Some(255));
            assert_eq!(known_u64_upper_bound(func, top_shr, 4), Some(15));

            let table = dense_jump_table_for_mode(func, br, DenseJumpTableMode::Standard)
                .expect("masked EvmByte builds dense jump table");
            assert!(!table.needs_bounds_check);
            assert_eq!(table.targets.len(), 16);
        });
    }

    #[test]
    fn dense_jump_table_bounds_holes_and_duplicate_rejection() {
        let mb = machine_builder();
        let f = mb
            .declare_function(Signature::new("jt", Linkage::Public, &[Type::I256], &[]))
            .unwrap();
        let mut fb = mb.func_builder::<InstInserter>(f);
        let is = EvmMachine::new(osaka_triple()).inst_set();
        let entry = fb.append_block();
        let default = fb.append_block();
        let arms: Vec<_> = (0..9).map(|_| fb.append_block()).collect();

        // Bounded 5-case switch with a hole at key 2 -> accepted, no bounds check.
        fb.switch_to_block(entry);
        let arg = fb.args()[0];
        let c7 = fb.make_imm_value(Immediate::from(7u32));
        let masked = fb.insert_inst(And::new(is, arg, c7), Type::I256);
        let cases = vec![
            (fb.make_imm_value(Immediate::from(0u32)), arms[0]),
            (fb.make_imm_value(Immediate::from(1u32)), arms[1]),
            (fb.make_imm_value(Immediate::from(3u32)), arms[3]),
            (fb.make_imm_value(Immediate::from(4u32)), arms[4]),
            (fb.make_imm_value(Immediate::from(5u32)), arms[5]),
        ];
        fb.insert_inst_no_result(BrTable::new(is, masked, Some(default), cases));

        // Duplicate key switch -> rejected.
        fb.switch_to_block(arms[0]);
        let dup_cases = vec![
            (fb.make_imm_value(Immediate::from(0u32)), arms[1]),
            (fb.make_imm_value(Immediate::from(0u32)), arms[2]),
            (fb.make_imm_value(Immediate::from(1u32)), arms[3]),
            (fb.make_imm_value(Immediate::from(2u32)), arms[4]),
            (fb.make_imm_value(Immediate::from(3u32)), arms[5]),
        ];
        fb.insert_inst_no_result(BrTable::new(is, masked, Some(default), dup_cases));

        // Unbounded 8-case -> rejected; unbounded 9-case -> accepted with bounds check.
        fb.switch_to_block(arms[1]);
        let cases8: Vec<_> = (0..8)
            .map(|k| (fb.make_imm_value(Immediate::from(k as u32)), arms[k]))
            .collect();
        fb.insert_inst_no_result(BrTable::new(is, arg, Some(default), cases8));

        fb.switch_to_block(arms[2]);
        let cases9: Vec<_> = (0..9)
            .map(|k| (fb.make_imm_value(Immediate::from(k as u32)), arms[k]))
            .collect();
        fb.insert_inst_no_result(BrTable::new(is, arg, Some(default), cases9));

        for &b in arms[3..].iter().chain(std::iter::once(&default)) {
            fb.switch_to_block(b);
            fb.insert_inst_no_result(Return::new_unit(is));
        }
        fb.seal_all();
        fb.finish();

        let module = mb.build();
        module.func_store.view(f, |func| {
            let br_bounded = func.layout.last_inst_of(entry).unwrap();
            let br_dup = func.layout.last_inst_of(arms[0]).unwrap();
            let br_unbounded8 = func.layout.last_inst_of(arms[1]).unwrap();
            let br_unbounded9 = func.layout.last_inst_of(arms[2]).unwrap();
            let jt = dense_jump_table_for_mode(func, br_bounded, DenseJumpTableMode::Standard)
                .expect("bounded 5-case qualifies");
            assert!(!jt.needs_bounds_check);
            assert_eq!(jt.targets.len(), 8);
            assert_eq!(jt.targets[0], arms[0]);
            assert_eq!(jt.targets[2], default);
            assert_eq!(jt.targets[6], default);
            assert_eq!(jt.targets[7], default);

            assert!(
                dense_jump_table_for_mode(func, br_dup, DenseJumpTableMode::Standard).is_none()
            );
            assert!(
                dense_jump_table_for_mode(func, br_unbounded8, DenseJumpTableMode::Standard)
                    .is_none()
            );

            let jt9 = dense_jump_table_for_mode(func, br_unbounded9, DenseJumpTableMode::Standard)
                .expect("unbounded 9-case qualifies");
            assert!(jt9.needs_bounds_check);
            assert_eq!(jt9.targets.len(), 9);
        });
    }

    #[test]
    fn compress_rel8_jump_tables_handles_short_and_far_targets() {
        let mut vcode = VCode::<OpCode>::default();
        let entry = BlockId(0);
        let arm0 = BlockId(1);
        let arm1 = BlockId(2);
        let push4 = vcode.add_inst_to_block(OpCode::PUSH1, None, entry);
        vcode.inst_imm_bytes.insert((push4, smallvec![4]));
        vcode.add_inst_to_block(OpCode::SHL, None, entry);
        let push_tbl = vcode.add_inst_to_block(OpCode::PUSH32, None, entry);
        vcode.inst_imm_bytes.insert((push_tbl, smallvec![0u8; 32]));
        let l0 = vcode.labels.push(Label::Block(arm0));
        let l1 = vcode.labels.push(Label::Block(arm1));
        vcode.fixups.insert((
            push_tbl,
            VCodeFixup::JumpTable(JumpTableFixup::Abs16(smallvec![l0, l1])),
        ));
        vcode.add_inst_to_block(OpCode::SWAP1, None, entry);
        vcode.add_inst_to_block(OpCode::SHL, None, entry);
        let push240 = vcode.add_inst_to_block(OpCode::PUSH1, None, entry);
        vcode.inst_imm_bytes.insert((push240, smallvec![240]));
        vcode.add_inst_to_block(OpCode::SHR, None, entry);
        vcode.add_inst_to_block(OpCode::JUMP, None, entry);

        vcode.add_inst_to_block(OpCode::JUMPDEST, None, arm0);
        vcode.add_inst_to_block(OpCode::STOP, None, arm0);
        vcode.add_inst_to_block(OpCode::JUMPDEST, None, arm1);
        vcode.add_inst_to_block(OpCode::STOP, None, arm1);

        let block_order = vec![entry, arm0, arm1];
        assert!(compress_rel8_jump_tables(&mut vcode, &block_order));
        let ops: Vec<u8> = vcode
            .block_insns(entry)
            .map(|i| vcode.insts[i] as u8)
            .collect();
        assert_eq!(
            ops,
            vec![
                OpCode::PUSH32 as u8,
                OpCode::SWAP1 as u8,
                OpCode::BYTE as u8,
                OpCode::PC as u8,
                OpCode::ADD as u8,
                OpCode::JUMP as u8,
            ]
        );
        assert!(matches!(
            vcode.fixups.get(push_tbl),
            Some((_, VCodeFixup::JumpTable(JumpTableFixup::Rel8 { .. })))
        ));
        assert!(vcode.inst_imm_bytes.get(push4).is_none());
        assert!(vcode.inst_imm_bytes.get(push240).is_none());

        // Far target (> 255 bytes away) stays Abs16.
        let mut far = VCode::<OpCode>::default();
        let p4 = far.add_inst_to_block(OpCode::PUSH1, None, entry);
        far.inst_imm_bytes.insert((p4, smallvec![4]));
        far.add_inst_to_block(OpCode::SHL, None, entry);
        let pt = far.add_inst_to_block(OpCode::PUSH32, None, entry);
        far.inst_imm_bytes.insert((pt, smallvec![0u8; 32]));
        let fl0 = far.labels.push(Label::Block(arm0));
        let fl1 = far.labels.push(Label::Block(arm1));
        far.fixups.insert((
            pt,
            VCodeFixup::JumpTable(JumpTableFixup::Abs16(smallvec![fl0, fl1])),
        ));
        far.add_inst_to_block(OpCode::SWAP1, None, entry);
        far.add_inst_to_block(OpCode::SHL, None, entry);
        let p240 = far.add_inst_to_block(OpCode::PUSH1, None, entry);
        far.inst_imm_bytes.insert((p240, smallvec![240]));
        far.add_inst_to_block(OpCode::SHR, None, entry);
        far.add_inst_to_block(OpCode::JUMP, None, entry);
        far.add_inst_to_block(OpCode::JUMPDEST, None, arm0);
        for _ in 0..260 {
            far.add_inst_to_block(OpCode::STOP, None, arm0);
        }
        far.add_inst_to_block(OpCode::JUMPDEST, None, arm1);
        far.add_inst_to_block(OpCode::STOP, None, arm1);
        assert!(!compress_rel8_jump_tables(&mut far, &block_order));
        assert!(matches!(
            far.fixups.get(pt),
            Some((_, VCodeFixup::JumpTable(JumpTableFixup::Abs16(_))))
        ));
    }

    #[test]
    fn dense_jump_table_mode_policy_matrix() {
        assert_eq!(
            DenseJumpTableMode::for_policy(
                SwitchLoweringStrategy::Auto,
                LateCleanupProfile::Speed,
                Some(RunsTarget::Finite(1_000_000)),
            ),
            DenseJumpTableMode::StandardWithFourTarget(RunsTarget::Finite(1_000_000))
        );
        assert_eq!(
            DenseJumpTableMode::for_policy(
                SwitchLoweringStrategy::Auto,
                LateCleanupProfile::Speed,
                Some(RunsTarget::MaxRuntime),
            ),
            DenseJumpTableMode::StandardWithFourTarget(RunsTarget::MaxRuntime)
        );
        assert_eq!(
            DenseJumpTableMode::for_policy(
                SwitchLoweringStrategy::Auto,
                LateCleanupProfile::Speed,
                None,
            ),
            DenseJumpTableMode::Standard
        );
        assert_eq!(
            DenseJumpTableMode::for_policy(
                SwitchLoweringStrategy::Auto,
                LateCleanupProfile::Speed,
                Some(RunsTarget::Finite(0)),
            ),
            DenseJumpTableMode::Compact
        );
        assert_eq!(
            DenseJumpTableMode::for_policy(
                SwitchLoweringStrategy::Auto,
                LateCleanupProfile::Size,
                None,
            ),
            DenseJumpTableMode::Compact
        );
        assert_eq!(
            DenseJumpTableMode::for_policy(
                SwitchLoweringStrategy::Auto,
                LateCleanupProfile::Size,
                Some(RunsTarget::Finite(0)),
            ),
            DenseJumpTableMode::Compact
        );
        assert_eq!(
            DenseJumpTableMode::for_policy(
                SwitchLoweringStrategy::Auto,
                LateCleanupProfile::Size,
                Some(RunsTarget::MaxRuntime),
            ),
            DenseJumpTableMode::Standard
        );
        assert_eq!(
            DenseJumpTableMode::for_policy(
                SwitchLoweringStrategy::Linear,
                LateCleanupProfile::Speed,
                Some(RunsTarget::MaxRuntime),
            ),
            DenseJumpTableMode::Disabled
        );
        assert_eq!(
            DenseJumpTableMode::for_policy(
                SwitchLoweringStrategy::Tree,
                LateCleanupProfile::Speed,
                Some(RunsTarget::MaxRuntime),
            ),
            DenseJumpTableMode::Disabled
        );
    }

    #[test]
    fn dense_jump_table_four_target_admission_and_edge_split_invariance() {
        use sonatina_ir::{
            ControlFlowGraph,
            inst::control_flow::{Jump, Phi},
        };

        use crate::stackalloc::StackifyEdgeSplitter;

        let mb = machine_builder();
        let f = mb
            .declare_function(Signature::new(
                "four_jt",
                Linkage::Public,
                &[Type::I256],
                &[Type::I256],
            ))
            .unwrap();
        let mut fb = mb.func_builder::<InstInserter>(f);
        let is = EvmMachine::new(osaka_triple()).inst_set();
        let arg = fb.args()[0];

        let b_3key_def3 = fb.append_block();
        let b_3key_def0 = fb.append_block();
        let b_3key_def2 = fb.append_block();
        let b_4key = fb.append_block();
        let b_ub4 = fb.append_block();
        let b_unbounded = fb.append_block();
        let b_dup_target = fb.append_block();
        let b_dup_key = fb.append_block();
        let b_high_key = fb.append_block();
        let b_phi_diff = fb.append_block();
        let b_phi_dup = fb.append_block();

        let leaves: Vec<_> = (0..5).map(|_| fb.append_block()).collect();
        let join_diff = fb.append_block();
        let join_dup = fb.append_block();
        let tramps_diff: Vec<_> = (0..4).map(|_| fb.append_block()).collect();
        let tramps_dup: Vec<_> = (0..4).map(|_| fb.append_block()).collect();

        // Helper constants in entry block.
        fb.switch_to_block(b_3key_def3);
        let c3 = fb.make_imm_value(Immediate::from(3u32));
        let c5 = fb.make_imm_value(Immediate::from(5u32));
        let idx3 = fb.insert_inst(And::new(is, arg, c3), Type::I256);
        let idx4 = fb.insert_inst(EvmUmod::new(is, arg, c5), Type::I256);
        let k0 = fb.make_imm_value(Immediate::from(0u32));
        let k1 = fb.make_imm_value(Immediate::from(1u32));
        let k2 = fb.make_imm_value(Immediate::from(2u32));
        let k3 = fb.make_imm_value(Immediate::from(3u32));
        let k4 = fb.make_imm_value(Immediate::from(4u32));
        let k_neg = fb.make_imm_value(Immediate::from_i256(
            sonatina_ir::I256::from_u256(U256::MAX),
            Type::I256,
        ));
        fb.insert_inst_no_result(BrTable::new(
            is,
            idx3,
            Some(leaves[3]),
            vec![(k0, leaves[0]), (k1, leaves[1]), (k2, leaves[2])],
        ));

        // Non-3 default lane: default = lane 0.
        fb.switch_to_block(b_3key_def0);
        fb.insert_inst_no_result(BrTable::new(
            is,
            idx3,
            Some(leaves[0]),
            vec![(k1, leaves[1]), (k2, leaves[2]), (k3, leaves[3])],
        ));

        // Non-3 default lane: default = lane 2.
        fb.switch_to_block(b_3key_def2);
        fb.insert_inst_no_result(BrTable::new(
            is,
            idx3,
            Some(leaves[2]),
            vec![(k0, leaves[0]), (k1, leaves[1]), (k3, leaves[3])],
        ));

        // All 4 explicit keys `0..=3` with unreachable default `leaves[4]`.
        fb.switch_to_block(b_4key);
        fb.insert_inst_no_result(BrTable::new(
            is,
            idx3,
            Some(leaves[4]),
            vec![
                (k0, leaves[0]),
                (k1, leaves[1]),
                (k2, leaves[2]),
                (k3, leaves[3]),
            ],
        ));

        // Negatives: ub == 4, unbounded, duplicate target, duplicate key, high/signed key.
        fb.switch_to_block(b_ub4);
        fb.insert_inst_no_result(BrTable::new(
            is,
            idx4,
            Some(leaves[3]),
            vec![(k0, leaves[0]), (k1, leaves[1]), (k2, leaves[2])],
        ));

        fb.switch_to_block(b_unbounded);
        fb.insert_inst_no_result(BrTable::new(
            is,
            arg,
            Some(leaves[3]),
            vec![(k0, leaves[0]), (k1, leaves[1]), (k2, leaves[2])],
        ));

        fb.switch_to_block(b_dup_target);
        fb.insert_inst_no_result(BrTable::new(
            is,
            idx3,
            Some(leaves[0]),
            vec![(k0, leaves[0]), (k1, leaves[1]), (k2, leaves[2])],
        ));

        fb.switch_to_block(b_dup_key);
        fb.insert_inst_no_result(BrTable::new(
            is,
            idx3,
            Some(leaves[3]),
            vec![(k0, leaves[0]), (k0, leaves[1]), (k2, leaves[2])],
        ));

        fb.switch_to_block(b_high_key);
        fb.insert_inst_no_result(BrTable::new(
            is,
            idx3,
            Some(leaves[3]),
            vec![(k0, leaves[0]), (k1, leaves[1]), (k_neg, leaves[2])],
        ));

        // Duplicate destination `join_diff` with 4 distinct phi inputs via trampolines.
        fb.switch_to_block(b_phi_diff);
        fb.insert_inst_no_result(BrTable::new(
            is,
            idx3,
            Some(tramps_diff[3]),
            vec![
                (k0, tramps_diff[0]),
                (k1, tramps_diff[1]),
                (k2, tramps_diff[2]),
            ],
        ));
        for &t in &tramps_diff {
            fb.switch_to_block(t);
            fb.insert_inst_no_result(Jump::new(is, join_diff));
        }
        fb.switch_to_block(join_diff);
        let p_diff = fb.insert_inst(
            Phi::new(
                is,
                smallvec![
                    (k0, tramps_diff[0]),
                    (k1, tramps_diff[1]),
                    (k2, tramps_diff[2]),
                    (k4, tramps_diff[3]),
                ],
            ),
            Type::I256,
        );
        fb.insert_inst_no_result(Return::new_single(is, p_diff));

        // Duplicate destination `join_dup` where two trampolines pass identical phi input `k0`.
        fb.switch_to_block(b_phi_dup);
        fb.insert_inst_no_result(BrTable::new(
            is,
            idx3,
            Some(tramps_dup[3]),
            vec![
                (k0, tramps_dup[0]),
                (k1, tramps_dup[1]),
                (k2, tramps_dup[2]),
            ],
        ));
        for &t in &tramps_dup {
            fb.switch_to_block(t);
            fb.insert_inst_no_result(Jump::new(is, join_dup));
        }
        fb.switch_to_block(join_dup);
        let p_dup = fb.insert_inst(
            Phi::new(
                is,
                smallvec![
                    (k0, tramps_dup[0]),
                    (k1, tramps_dup[1]),
                    (k2, tramps_dup[2]),
                    (k0, tramps_dup[3]),
                ],
            ),
            Type::I256,
        );
        fb.insert_inst_no_result(Return::new_single(is, p_dup));

        for (i, &leaf) in leaves.iter().enumerate() {
            fb.switch_to_block(leaf);
            let v = fb.make_imm_value(Immediate::from(i as u32));
            fb.insert_inst_no_result(Return::new_single(is, v));
        }
        fb.seal_all();
        fb.finish();

        let module = mb.build();
        let high = DenseJumpTableMode::StandardWithFourTarget(RunsTarget::Finite(1_000_000));
        let max_rt = DenseJumpTableMode::StandardWithFourTarget(RunsTarget::MaxRuntime);
        let low = DenseJumpTableMode::StandardWithFourTarget(RunsTarget::Finite(50));

        module.func_store.modify(f, |func| {
            let term = |b| func.layout.last_inst_of(b).unwrap();

            // Positive cases at high runs and MaxRuntime.
            for mode in [high, max_rt] {
                let jt_def3 = dense_jump_table_for_mode(func, term(b_3key_def3), mode)
                    .expect("3-key + default=3 qualifies");
                assert!(!jt_def3.needs_bounds_check);
                assert_eq!(jt_def3.targets.as_slice(), &leaves[0..4]);

                let jt_def0 = dense_jump_table_for_mode(func, term(b_3key_def0), mode)
                    .expect("3-key + default=0 qualifies");
                assert!(!jt_def0.needs_bounds_check);
                assert_eq!(jt_def0.targets.as_slice(), &leaves[0..4]);

                let jt_def2 = dense_jump_table_for_mode(func, term(b_3key_def2), mode)
                    .expect("3-key + default=2 qualifies");
                assert!(!jt_def2.needs_bounds_check);
                assert_eq!(jt_def2.targets.as_slice(), &leaves[0..4]);

                let jt_4key = dense_jump_table_for_mode(func, term(b_4key), mode)
                    .expect("4 explicit keys qualify");
                assert!(!jt_4key.needs_bounds_check);
                assert_eq!(jt_4key.targets.as_slice(), &leaves[0..4]);

                let jt_phi = dense_jump_table_for_mode(func, term(b_phi_diff), mode)
                    .expect("4 distinct phi outcomes qualify");
                assert!(!jt_phi.needs_bounds_check);
                assert_eq!(jt_phi.targets.as_slice(), tramps_diff.as_slice());
            }

            // Standard, Disabled, and low-runs reject 4-target tables.
            for mode in [
                DenseJumpTableMode::Disabled,
                DenseJumpTableMode::Standard,
                low,
            ] {
                assert!(dense_jump_table_for_mode(func, term(b_3key_def3), mode).is_none());
                assert!(dense_jump_table_for_mode(func, term(b_4key), mode).is_none());
            }

            // Structural negatives rejected even at MaxRuntime.
            for b in [
                b_ub4,
                b_unbounded,
                b_dup_target,
                b_dup_key,
                b_high_key,
                b_phi_dup,
            ] {
                assert!(
                    dense_jump_table_for_mode(func, term(b), max_rt).is_none(),
                    "block {b:?} must not qualify as a 4-target jump table"
                );
            }

            // Edge-split invariance: after StackifyEdgeSplitter splits duplicate edges on
            // `b_dup_target`, it must STILL be rejected (not promoted into a jump table).
            let mut cfg = ControlFlowGraph::new();
            cfg.compute(func);
            StackifyEdgeSplitter::run_with_jump_tables(func, &mut cfg, high);
            let dup_term = func.layout.last_inst_of(b_dup_target).unwrap();
            let def3_term = func.layout.last_inst_of(b_3key_def3).unwrap();
            let phi_term = func.layout.last_inst_of(b_phi_diff).unwrap();
            assert!(
                dense_jump_table_for_mode(func, dup_term, high).is_none(),
                "duplicate target must stay rejected after edge splitting"
            );
            assert!(
                dense_jump_table_for_mode(func, def3_term, high).is_some(),
                "valid 4-target switch must stay eligible after edge splitting"
            );
            assert!(
                dense_jump_table_for_mode(func, phi_term, high).is_some(),
                "distinct phi outcomes must stay eligible after edge splitting"
            );
        });
    }

    #[test]
    fn compress_rel8_exact_255_256_and_backward_boundaries() {
        let build_case =
            |padding_bytes: usize, backward: bool| -> (VCode<OpCode>, VCodeInst, Vec<BlockId>) {
                let mut vcode = VCode::<OpCode>::default();
                let entry = BlockId(0);
                let arm0 = BlockId(1);
                let arm1 = BlockId(2);
                let back = BlockId(3);
                if backward {
                    vcode.add_inst_to_block(OpCode::JUMPDEST, None, back);
                    vcode.add_inst_to_block(OpCode::STOP, None, back);
                }
                let p4 = vcode.add_inst_to_block(OpCode::PUSH1, None, entry);
                vcode.inst_imm_bytes.insert((p4, smallvec![4]));
                vcode.add_inst_to_block(OpCode::SHL, None, entry);
                let pt = vcode.add_inst_to_block(OpCode::PUSH32, None, entry);
                vcode.inst_imm_bytes.insert((pt, smallvec![0u8; 32]));
                let l0 = vcode
                    .labels
                    .push(Label::Block(if backward { back } else { arm0 }));
                let l1 = vcode.labels.push(Label::Block(arm1));
                vcode.fixups.insert((
                    pt,
                    VCodeFixup::JumpTable(JumpTableFixup::Abs16(smallvec![l0, l1])),
                ));
                vcode.add_inst_to_block(OpCode::SWAP1, None, entry);
                vcode.add_inst_to_block(OpCode::SHL, None, entry);
                let p240 = vcode.add_inst_to_block(OpCode::PUSH1, None, entry);
                vcode.inst_imm_bytes.insert((p240, smallvec![240]));
                vcode.add_inst_to_block(OpCode::SHR, None, entry);
                vcode.add_inst_to_block(OpCode::JUMP, None, entry);

                vcode.add_inst_to_block(OpCode::JUMPDEST, None, arm0);
                for _ in 0..padding_bytes {
                    vcode.add_inst_to_block(OpCode::STOP, None, arm0);
                }
                vcode.add_inst_to_block(OpCode::JUMPDEST, None, arm1);
                vcode.add_inst_to_block(OpCode::STOP, None, arm1);

                let order = if backward {
                    vec![back, entry, arm0, arm1]
                } else {
                    vec![entry, arm0, arm1]
                };
                (vcode, pt, order)
            };

        // 3 (PC+ADD+JUMP) + (1 JUMPDEST + 251 STOP) = 255 -> compresses to Rel8.
        let (mut at_255, pt255, order255) = build_case(251, false);
        assert!(compress_rel8_jump_tables(&mut at_255, &order255));
        assert!(matches!(
            at_255.fixups.get(pt255),
            Some((_, VCodeFixup::JumpTable(JumpTableFixup::Rel8 { .. })))
        ));

        // 3 + (1 + 252) = 256 -> stays Abs16.
        let (mut at_256, pt256, order256) = build_case(252, false);
        assert!(!compress_rel8_jump_tables(&mut at_256, &order256));
        assert!(matches!(
            at_256.fixups.get(pt256),
            Some((_, VCodeFixup::JumpTable(JumpTableFixup::Abs16(_))))
        ));

        // Backward target -> stays Abs16.
        let (mut back_vc, pt_back, order_back) = build_case(1, true);
        assert!(!compress_rel8_jump_tables(&mut back_vc, &order_back));
        assert!(matches!(
            back_vc.fixups.get(pt_back),
            Some((_, VCodeFixup::JumpTable(JumpTableFixup::Abs16(_))))
        ));
    }

    #[test]
    fn four_target_trampoline_resolution_invariant_across_deep_chains_and_edge_splits() {
        use sonatina_ir::inst::control_flow::Jump;

        let mode = DenseJumpTableMode::StandardWithFourTarget(RunsTarget::Finite(1_000_000));
        for hops in [7usize, 8, 9] {
            for extra_split in [false, true] {
                let mb = machine_builder();
                let f = mb
                    .declare_function(Signature::new(
                        "deep_trampoline",
                        Linkage::Public,
                        &[Type::I256],
                        &[],
                    ))
                    .unwrap();
                let mut fb = mb.func_builder::<InstInserter>(f);
                let is = EvmMachine::new(osaka_triple()).inst_set();
                let entry = fb.append_block();
                let shared = fb.append_block();
                let arm2 = fb.append_block();
                let arm3 = fb.append_block();

                let mut chain = Vec::with_capacity(hops + usize::from(extra_split));
                for _ in 0..(hops + usize::from(extra_split)) {
                    chain.push(fb.append_block());
                }
                let direct_target = if extra_split {
                    let bridge = fb.append_block();
                    fb.switch_to_block(bridge);
                    fb.insert_inst_no_result(Jump::new(is, shared));
                    bridge
                } else {
                    shared
                };

                for idx in 0..chain.len() {
                    fb.switch_to_block(chain[idx]);
                    let next = if idx + 1 < chain.len() {
                        chain[idx + 1]
                    } else {
                        shared
                    };
                    fb.insert_inst_no_result(Jump::new(is, next));
                }

                fb.switch_to_block(entry);
                let arg = fb.args()[0];
                let c3 = fb.make_imm_value(Immediate::from(3u32));
                let bounded = fb.insert_inst(And::new(is, arg, c3), Type::I256);
                let cases = vec![
                    (fb.make_imm_value(Immediate::from(0u32)), chain[0]),
                    (fb.make_imm_value(Immediate::from(1u32)), direct_target),
                    (fb.make_imm_value(Immediate::from(2u32)), arm2),
                ];
                fb.insert_inst_no_result(BrTable::new(is, bounded, Some(arm3), cases));

                for leaf in [shared, arm2, arm3] {
                    fb.switch_to_block(leaf);
                    fb.insert_inst_no_result(Return::new_unit(is));
                }
                fb.seal_all();
                fb.finish();

                let module = mb.build();
                module.func_store.view(f, |func| {
                    let br = func.layout.last_inst_of(entry).expect("br_table");
                    assert!(
                        dense_jump_table_for_mode(func, br, mode).is_none(),
                        "key 0 ({hops} hops, split={extra_split}) and key 1 share semantic destination; only 3 distinct outcomes exist"
                    );
                });
            }
        }

        // Verify bare-jump cycle canonicalization (self-loop and multi-block
        // cycle entered at different cycle blocks resolve identically).
        let mb = machine_builder();
        let f = mb
            .declare_function(Signature::new(
                "cycle_trampoline",
                Linkage::Public,
                &[Type::I256],
                &[],
            ))
            .unwrap();
        let mut fb = mb.func_builder::<InstInserter>(f);
        let is = EvmMachine::new(osaka_triple()).inst_set();
        let entry = fb.append_block();
        let cyc_a = fb.append_block();
        let cyc_b = fb.append_block();
        let self_loop = fb.append_block();
        let leaf = fb.append_block();
        fb.switch_to_block(cyc_a);
        fb.insert_inst_no_result(Jump::new(is, cyc_b));
        fb.switch_to_block(cyc_b);
        fb.insert_inst_no_result(Jump::new(is, cyc_a));
        fb.switch_to_block(self_loop);
        fb.insert_inst_no_result(Jump::new(is, self_loop));
        fb.switch_to_block(leaf);
        fb.insert_inst_no_result(Return::new_unit(is));
        fb.switch_to_block(entry);
        let arg = fb.args()[0];
        let c3 = fb.make_imm_value(Immediate::from(3u32));
        let bounded = fb.insert_inst(And::new(is, arg, c3), Type::I256);
        let cases = vec![
            (fb.make_imm_value(Immediate::from(0u32)), cyc_a),
            (fb.make_imm_value(Immediate::from(1u32)), cyc_b),
            (fb.make_imm_value(Immediate::from(2u32)), self_loop),
        ];
        fb.insert_inst_no_result(BrTable::new(is, bounded, Some(leaf), cases));
        fb.seal_all();
        fb.finish();

        let module = mb.build();
        module.func_store.view(f, |func| {
            let br = func.layout.last_inst_of(entry).expect("br_table");
            assert_eq!(
                resolve_branch_outcome(func, entry, cyc_a),
                resolve_branch_outcome(func, entry, cyc_b),
                "multi-block bare-jump cycle must canonicalize identically from any entry block"
            );
            assert_eq!(
                resolve_branch_outcome(func, entry, self_loop),
                (self_loop, SmallVec::new()),
            );
            assert!(dense_jump_table_for_mode(func, br, mode).is_none());
        });
    }
}
