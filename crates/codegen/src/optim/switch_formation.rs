//! Switch formation: a tree of branches that each compare one integer with a
//! constant becomes one `br_table` on that integer.
//!
//! The region starts at a block that branches on a comparison of `v` with a
//! constant and grows through successors that do nothing but branch on
//! another such comparison of `v`, as long as they are entered only from the
//! region. Each value of `v` takes exactly one path through the region, so
//! every edge out of the region carries a set of values. Edges into a block
//! that bring its phis the same inputs make one target; the target reached
//! by the most values becomes the table's default, and every value of the
//! others becomes a key. A block with several targets is entered from the
//! table directly by one and through a jump block by each other.
//!
//! A range test expands into a key per value, so a region whose keys
//! outnumber its comparisons by more than [`MAX_KEYS_PER_TEST`] stays as it
//! is. Native backends lower a `br_table` to jump tables and a search over
//! them for up to 64-bit integer keys; EVM pipelines can opt into small
//! unsigned `i256` keys via [`SwitchFormation::with_small_i256_keys`] or
//! recover dense `0..16` switches via [`SwitchFormation::run_evm_dense`] for
//! packed `PUSH32` jump tables.

use std::collections::BTreeSet;

use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;
use sonatina_ir::{
    BlockId, Function, I256, Immediate, InstId, Type, U256, ValueId,
    inst::{
        BinaryInstKind, InstClassKind, UnaryInstKind,
        control_flow::{Br, BrTable},
    },
};

use super::{
    branch_canonicalize::{compare_value, remove_dead_single_result_inst},
    evm_cost::{
        JUMP_BYTES, JUMP_GAS, JUMPDEST_BYTES, JUMPDEST_GAS, STACK_DUP_GAS, STACK_OP_BYTES,
        apply_growth_margin, immediate_cost, opcode_cost,
    },
};
use crate::{
    cfg_edit::{CfgEditor, iter_phis_in_block},
    isa::evm::{
        ABS16_DISPATCH_BYTES, ABS16_DISPATCH_GAS, DenseJumpTableMode, FOUR_TARGET_ENTRIES,
        MAX_DENSE_ENTRIES, RunsTarget, four_target_direct_is_profitable, is_bare_jump_trampoline,
        known_u64_upper_bound, qualifies_for_dense_jump_table, resolve_branch_outcome,
    },
    liveness::{Liveness, phi_args_for_edge},
};

/// The fewest comparisons worth a table.
const MIN_TESTS: usize = 3;
/// The most keys per replaced comparison.
const MAX_KEYS_PER_TEST: u128 = 8;
/// The most keys in one table.
const MAX_KEYS: u128 = 1024;

pub struct SwitchFormation {
    small_i256_keys: bool,
    max_keys_per_test: u128,
    preserve_small_trees: bool,
}

impl Default for SwitchFormation {
    fn default() -> Self {
        Self {
            small_i256_keys: false,
            max_keys_per_test: MAX_KEYS_PER_TEST,
            preserve_small_trees: false,
        }
    }
}

impl SwitchFormation {
    pub fn new() -> Self {
        Self::default()
    }

    /// EVM-safe switch formation: enables small unsigned `i256` keys (`< u64::MAX`),
    /// caps keys per test at 1 so range tests (`v < 8`) are not expanded into
    /// multiple equality checks on a target without O(1) jump tables, and preserves
    /// small branching decision trees (`<= 4` keys) that EVM switch lowering would
    /// otherwise emit as linear equality chains.
    pub fn for_evm() -> Self {
        Self {
            small_i256_keys: true,
            max_keys_per_test: 1,
            preserve_small_trees: true,
        }
    }

    /// Allow unsigned `i256` comparisons against constants strictly below
    /// `u64::MAX` to form a `br_table` using `u64::MAX` as the default-range
    /// sentinel. Disabled by default so native Cranelift and Wasm pipelines
    /// remain unchanged.
    pub fn with_small_i256_keys(mut self, allow: bool) -> Self {
        self.small_i256_keys = allow;
        self
    }

    /// Cap the ratio of emitted switch keys to replaced comparison tests.
    pub fn with_max_keys_per_test(mut self, max_keys_per_test: u128) -> Self {
        self.max_keys_per_test = max_keys_per_test;
        self
    }

    pub fn run(&mut self, func: &mut Function) -> bool {
        self.run_impl(func, DenseJumpTableMode::Disabled, 16)
    }

    /// Form `br_table` switches from dense `0..16` unsigned comparison trees
    /// (including `i256` machine IR) so EVM can lower them to a packed `PUSH32`
    /// jump table.
    pub fn run_evm_dense(&mut self, func: &mut Function) -> bool {
        self.run_evm_dense_with_mode(func, DenseJumpTableMode::Standard, 16)
    }

    /// Form `br_table` switches for dense EVM jump tables according to `jt_mode`.
    pub(crate) fn run_evm_dense_with_mode(
        &mut self,
        func: &mut Function,
        jt_mode: DenseJumpTableMode,
        reach_depth: u8,
    ) -> bool {
        if !jt_mode.is_enabled() {
            return false;
        }
        self.run_impl(func, jt_mode, reach_depth)
    }

    fn run_impl(
        &mut self,
        func: &mut Function,
        jt_mode: DenseJumpTableMode,
        reach_depth: u8,
    ) -> bool {
        let mut editor = CfgEditor::new(func);
        let mut blocks: Vec<_> = editor.cfg().post_order().collect();
        blocks.reverse();
        let mut changed = false;
        let mut liveness_cache: Option<Liveness> = None;
        let allow_i256 = self.small_i256_keys || jt_mode.is_enabled();
        for block in blocks {
            if editor.func().layout.is_block_inserted(block)
                && form_switch(
                    &mut editor,
                    block,
                    allow_i256,
                    jt_mode,
                    reach_depth,
                    self.max_keys_per_test,
                    self.preserve_small_trees,
                    &mut liveness_cache,
                )
            {
                changed = true;
                liveness_cache = None;
            }
        }
        changed
    }
}

/// A branch on a comparison of an integer `value` of `bits` bits with a
/// constant.
struct Test {
    value: ValueId,
    bits: u32,
    /// The values for which the branch goes to `nz`.
    taken: Values,
    nz: BlockId,
    z: BlockId,
    cond_inst: Option<InstId>,
}

fn test_of(func: &Function, block: BlockId, allow_i256: bool) -> Option<Test> {
    let term = func.layout.last_inst_of(block)?;
    let br = func.dfg.downcast::<&Br>(term)?;
    let (nz, z) = (*br.nz_dest(), *br.z_dest());
    let cond_val = *br.cond();
    let parsed = if let Some(cond_inst) = func.dfg.value_inst(cond_val) {
        match func.dfg.inst(cond_inst).kind() {
            InstClassKind::Unary(UnaryInstKind::IsZero) => Some((
                BinaryInstKind::Eq,
                func.dfg.inst(cond_inst).collect_values()[0],
                U256::zero(),
                Some(cond_inst),
            )),
            _ => compare_value(func, cond_val).and_then(|(_, kind, lhs, rhs)| {
                // `k < v` is `v > k`.
                match (func.dfg.value_imm(lhs), func.dfg.value_imm(rhs)) {
                    (None, Some(k)) => Some((kind, lhs, k.as_i256().to_u256(), Some(cond_inst))),
                    (Some(k), None) => {
                        Some((mirror(kind), rhs, k.as_i256().to_u256(), Some(cond_inst)))
                    }
                    _ => None,
                }
            }),
        }
    } else {
        None
    };

    let (kind, value, constant_u256, cond_inst) = match parsed {
        Some(p) => p,
        None if allow_i256 && !func.dfg.value_is_imm(cond_val) => {
            // `br v nz z` directly tests `v != 0` when `BranchCanonicalize` folded `eq v 0`.
            (BinaryInstKind::Ne, cond_val, U256::zero(), None)
        }
        None => return None,
    };

    let ty = func.dfg.value_ty(value);
    let bits = match ty {
        Type::I8 => 8,
        Type::I16 => 16,
        Type::I32 => 32,
        Type::I64 => 64,
        Type::I256 if allow_i256 => {
            // For wide i256 values, restrict to unsigned comparisons with
            // constants strictly below u64::MAX so u64::MAX acts as an exact
            // sentinel representing [u64::MAX, 2^256 - 1].
            if !matches!(
                kind,
                BinaryInstKind::Eq
                    | BinaryInstKind::Ne
                    | BinaryInstKind::Lt
                    | BinaryInstKind::Gt
                    | BinaryInstKind::Le
                    | BinaryInstKind::Ge
            ) || constant_u256 >= U256::from(u64::MAX)
            {
                return None;
            }
            64
        }
        _ => return None,
    };
    let constant = constant_u256.low_u64();
    Some(Test {
        value,
        bits,
        taken: compare_set(kind, constant, bits),
        nz,
        z,
        cond_inst,
    })
}

/// Whether `block` does nothing but `test`: no phis, and no instruction but
/// its condition, which only the branch uses.
fn is_bare(func: &Function, block: BlockId, test: &Test) -> bool {
    let term = func.layout.last_inst_of(block).expect("terminated block");
    let cond_in_block = test
        .cond_inst
        .is_some_and(|ci| func.layout.inst_block(ci) == block);
    func.layout
        .iter_inst(block)
        .all(|inst| inst == term || (cond_in_block && Some(inst) == test.cond_inst))
        && (!cond_in_block
            || test.cond_inst.is_some_and(|ci| {
                func.dfg
                    .inst_result(ci)
                    .is_some_and(|cond| func.dfg.users_num(cond) == 1)
            }))
}

#[allow(clippy::too_many_arguments)]
fn form_switch(
    editor: &mut CfgEditor<'_>,
    root: BlockId,
    allow_i256: bool,
    jt_mode: DenseJumpTableMode,
    reach_depth: u8,
    max_keys_per_test: u128,
    preserve_small_trees: bool,
    liveness_cache: &mut Option<Liveness>,
) -> bool {
    let evm_dense = jt_mode.is_enabled();
    let func = editor.func();
    let Some(root_test) = test_of(func, root, allow_i256) else {
        return false;
    };
    let (value, bits) = (root_test.value, root_test.bits);

    // Grow through bare tests of `value`, then keep those entered only from
    // the region.
    let mut region: FxHashMap<BlockId, Test> = FxHashMap::default();
    let mut pending = vec![root_test.nz, root_test.z];
    while let Some(block) = pending.pop() {
        if block == root || region.contains_key(&block) {
            continue;
        }
        if let Some(test) = test_of(func, block, allow_i256)
            && test.value == value
            && is_bare(func, block, &test)
        {
            pending.extend([test.nz, test.z]);
            region.insert(block, test);
        }
    }
    loop {
        let entered_outside: Vec<_> = region
            .keys()
            .filter(|&&block| {
                editor
                    .cfg()
                    .preds_of(block)
                    .any(|pred| *pred != root && !region.contains_key(pred))
            })
            .copied()
            .collect();
        if entered_outside.is_empty() {
            break;
        }
        for block in entered_outside {
            region.remove(&block);
        }
    }
    let tests = region.len() + 1;
    if tests < MIN_TESTS {
        return false;
    }

    // Order the region so each block follows all of its predecessors.
    let succs = |block: BlockId| {
        let test = region.get(&block).unwrap_or(&root_test);
        [test.nz, test.z]
    };
    let mut post_order = Vec::with_capacity(tests);
    let mut visiting = FxHashSet::default();
    let mut done = FxHashSet::default();
    let mut stack = vec![(root, false)];
    while let Some((block, finished)) = stack.pop() {
        if finished {
            done.insert(block);
            post_order.push(block);
            continue;
        }
        if done.contains(&block) {
            continue;
        }
        if !visiting.insert(block) {
            return false;
        }
        stack.push((block, true));
        for succ in succs(block) {
            if succ == root {
                return false;
            }
            if region.contains_key(&succ) {
                stack.push((succ, false));
            }
        }
    }

    // The values that reach each region block, and those each edge out of
    // the region carries.
    let max = u64::MAX >> (64 - bits);
    let root_max = if evm_dense {
        known_u64_upper_bound(func, value, 4).map_or(max, |ub| ub.min(max))
    } else {
        max
    };
    let mut reach = FxHashMap::default();
    reach.insert(root, Values::range(0, root_max));
    let mut exits: Vec<(BlockId, BlockId, Values)> = Vec::new();
    for &block in post_order.iter().rev() {
        let test = region.get(&block).unwrap_or(&root_test);
        let values = reach.remove(&block).expect("region block is reached");
        let taken = values.intersect(&test.taken);
        let not_taken = values.intersect(&test.taken.complement(max));
        for (dest, values) in [(test.nz, taken), (test.z, not_taken)] {
            if region.contains_key(&dest) {
                let entry = reach.entry(dest).or_default();
                *entry = entry.union(&values);
            } else if let Some((_, _, exit)) = exits
                .iter_mut()
                .find(|(from, to, _)| *from == block && *to == dest)
            {
                *exit = exit.union(&values);
            } else {
                exits.push((block, dest, values));
            }
        }
    }

    // A target is a destination with the phi inputs an exit brings it;
    // exits that bring the same inputs share one.
    let mut targets: Vec<(BlockId, Vec<ValueId>, Values)> = Vec::new();
    for (from, dest, values) in exits {
        let inputs: Vec<_> = iter_phis_in_block(func, dest)
            .map(|phi_inst| {
                let phi = func.dfg.cast_phi(phi_inst).expect("phi");
                phi.args()
                    .iter()
                    .find(|(_, pred)| *pred == from)
                    .expect("a phi has an input from each predecessor")
                    .0
            })
            .collect();
        if let Some((_, _, target)) = targets
            .iter_mut()
            .find(|(to, target_inputs, _)| *to == dest && *target_inputs == inputs)
        {
            *target = target.union(&values);
        } else {
            targets.push((dest, inputs, values));
        }
    }
    let default = targets
        .iter()
        .enumerate()
        .max_by_key(|(idx, (_, _, values))| (values.len(), std::cmp::Reverse(*idx)))
        .map(|(idx, _)| idx)
        .expect("a region leaves to some block");
    let keys: u128 = targets
        .iter()
        .enumerate()
        .filter(|(idx, _)| *idx != default)
        .map(|(_, (_, _, values))| values.len())
        .sum();
    if keys > MAX_KEYS || keys > max_keys_per_test * tests as u128 {
        return false;
    }
    // On EVM without O(1) jump tables, `machine/switch.rs` lowers switches with
    // `<= 4` cases (`LINEAR_LEAF_SIZE`) as a linear equality chain. Turning a
    // small (`<= 4` keys) region that uses range tests (`lt`/`le`/`gt`/`ge`)
    // into a linear `br_table` replaces range splits / `is_zero` branches with
    // extra `EQ` checks, `POP`s, and a default `JUMP`, regressing both gas and
    // bytecode size.
    if preserve_small_trees
        && keys <= 4
        && region
            .values()
            .chain([&root_test])
            .any(|t| t.taken.len() > 1 && t.taken.complement(max).len() > 1)
    {
        return false;
    }

    let ty = func.dfg.value_ty(value);
    if ty == Type::I256 && root_max == u64::MAX && !targets[default].2.contains(u64::MAX) {
        return false;
    }
    if evm_dense {
        let max_entries = MAX_DENSE_ENTRIES as u64;
        let reachable_targets = targets
            .iter()
            .filter(|(_, _, values)| !values.is_empty())
            .count();
        let keys_in_range = keys <= max_entries as u128
            && !targets
                .iter()
                .enumerate()
                .filter(|(idx, _)| *idx != default)
                .any(|(_, (_, _, values))| values.iter().any(|k| k >= max_entries));
        let standard_ok = keys_in_range
            && qualifies_for_dense_jump_table(func, value, keys as usize, tests, reachable_targets)
            && jt_mode.admits_keys(keys as usize, Some(root_max))
            && (jt_mode != DenseJumpTableMode::Compact
                || packed_tree_is_profitable(
                    func,
                    root,
                    &root_test,
                    &region,
                    &targets,
                    default,
                    tests,
                    RunsTarget::Finite(0),
                ));
        let four_target_ok = !standard_ok
            && jt_mode.four_target_runs().is_some_and(|runs| {
                qualifies_for_four_target_tree(
                    editor,
                    root,
                    &root_test,
                    &region,
                    &targets,
                    default,
                    value,
                    keys,
                    tests,
                    reachable_targets,
                    runs,
                    reach_depth,
                    liveness_cache,
                )
            });
        if !standard_ok && !four_target_ok {
            return false;
        }
    }
    let conds: Vec<_> = region
        .values()
        .chain([&root_test])
        .filter_map(|test| test.cond_inst)
        .collect();
    let in_region = |block: BlockId| block == root || region.contains_key(&block);
    let dests: FxHashSet<_> = targets.iter().map(|(dest, _, _)| *dest).collect();
    for dest in dests {
        let phis: Vec<_> = iter_phis_in_block(editor.func(), dest).collect();
        for phi_inst in phis {
            editor
                .func_mut()
                .dfg
                .edit_phi(phi_inst, |phi| phi.retain(|pred| !in_region(pred)));
        }
    }

    // The first target of a destination is entered from the root, and each
    // other one through a jump block of its own.
    let mut entered = FxHashSet::default();
    let mut blocks = Vec::with_capacity(targets.len());
    for (idx, (dest, inputs, values)) in targets.iter().enumerate() {
        if idx != default && values.is_empty() {
            blocks.push(None);
            continue;
        }
        let pred = if entered.insert(*dest) {
            root
        } else {
            editor.insert_edge_block(*dest)
        };
        let phis: Vec<_> = iter_phis_in_block(editor.func(), *dest).collect();
        for (phi_inst, &input) in phis.into_iter().zip(inputs) {
            editor
                .func_mut()
                .dfg
                .edit_phi(phi_inst, |phi| phi.append_phi_arg(input, pred));
        }
        blocks.push(Some(if pred == root { *dest } else { pred }));
    }

    let mut cases: Vec<_> = targets
        .iter()
        .zip(&blocks)
        .enumerate()
        .filter(|(idx, _)| *idx != default)
        .flat_map(|(_, ((_, _, values), block))| {
            block
                .map(|block| values.iter().map(move |key| (key, block)))
                .into_iter()
                .flatten()
        })
        .collect();
    cases.sort_unstable_by_key(|(key, _)| *key);
    let func = editor.func_mut();
    let table = cases
        .into_iter()
        .map(|(key, block)| {
            let key = Immediate::from_i256(I256::from_u256(U256::from(key)), ty);
            (func.dfg.make_imm_value(key), block)
        })
        .collect();
    let term = func.layout.last_inst_of(root).expect("terminated block");
    let br_table = BrTable::new_unchecked(func.inst_set(), value, blocks[default], table);
    func.dfg.replace_inst(term, Box::new(br_table));

    // The region's other blocks are now unreachable, and so may be a leaf
    // whose values the region never sends it.
    editor.recompute_cfg();
    let reachable = editor.cfg().reachable_blocks();
    let unreachable: Vec<_> = editor
        .func()
        .layout
        .iter_block()
        .filter(|block| !reachable[*block])
        .collect();
    editor.delete_blocks_unreachable(&unreachable);
    let func = editor.func_mut();
    for cond in conds {
        remove_dead_single_result_inst(func, cond);
    }
    editor.recompute_cfg();
    true
}

#[allow(clippy::too_many_arguments)]
fn qualifies_for_four_target_tree(
    editor: &CfgEditor<'_>,
    root: BlockId,
    root_test: &Test,
    region: &FxHashMap<BlockId, Test>,
    targets: &[(BlockId, Vec<ValueId>, Values)],
    default: usize,
    value: ValueId,
    keys: u128,
    tests: usize,
    reachable_targets: usize,
    runs: RunsTarget,
    reach_depth: u8,
    liveness_cache: &mut Option<Liveness>,
) -> bool {
    let func = editor.func();
    if func.dfg.value_is_imm(value)
        || tests < 3
        || keys != 3
        || reachable_targets != FOUR_TARGET_ENTRIES
        || known_u64_upper_bound(func, value, 4) != Some((FOUR_TARGET_ENTRIES - 1) as u64)
    {
        return false;
    }

    // Form and validate the exact 4-lane mapping before editing: 3 unique
    // in-range keys in `0..=3` plus default covering the missing 4th lane,
    // with 4 distinct resolved semantic outcomes matching `dense_jump_table_for_mode`.
    let mut seen_mask: u8 = 0;
    let mut sorted_keys = SmallVec::<[usize; FOUR_TARGET_ENTRIES]>::new();
    let mut outcomes = SmallVec::<[(BlockId, SmallVec<[ValueId; 4]>); FOUR_TARGET_ENTRIES]>::new();

    for (idx, (dest, inputs, values)) in targets.iter().enumerate() {
        if idx != default && values.is_empty() {
            continue;
        }
        if values.len() != 1 {
            return false;
        }
        let key = values.iter().next().expect("singleton target");
        if key >= FOUR_TARGET_ENTRIES as u64 {
            return false;
        }
        let key_usize = key as usize;
        if (seen_mask & (1u8 << key_usize)) != 0 {
            return false;
        }
        seen_mask |= 1u8 << key_usize;
        if idx != default {
            sorted_keys.push(key_usize);
        }

        let outcome = if is_bare_jump_trampoline(func, *dest) {
            resolve_branch_outcome(func, root, *dest)
        } else {
            (*dest, SmallVec::from_slice(inputs))
        };
        if outcomes.contains(&outcome) {
            return false;
        }
        outcomes.push(outcome);
    }

    if seen_mask != 0b1111 || sorted_keys.len() != 3 || outcomes.len() != FOUR_TARGET_ENTRIES {
        return false;
    }
    sorted_keys.sort_unstable();

    // Require the emitted 3-key `br_table` to pass downstream direct-table
    // admission in `switch.rs`, `edge_split.rs`, `stackify`, and `emit/insn.rs`.
    if !four_target_direct_is_profitable(&sorted_keys, runs) {
        return false;
    }

    // Price the actual decision tree paths against the conservative uncompressed
    // Abs16 jump table plus any newly created phi edge blocks.
    if !packed_tree_is_profitable(func, root, root_test, region, targets, default, tests, runs) {
        return false;
    }

    // Skip pressured trees before converting, matching `switch.rs`'s live-set heuristic.
    let liveness = liveness_cache.get_or_insert_with(|| {
        let mut live = Liveness::default();
        live.compute(func, editor.cfg());
        live
    });
    let live: BTreeSet<_> = liveness
        .block_live_outs(root)
        .iter()
        .chain(
            editor
                .cfg()
                .succs_of(root)
                .flat_map(|&succ| phi_args_for_edge(func, root, succ)),
        )
        .chain([value])
        .filter(|&val| !func.dfg.value_is_imm(val))
        .collect();
    live.len() + 2 <= usize::from(reach_depth)
}

#[allow(clippy::too_many_arguments)]
fn packed_tree_is_profitable(
    func: &Function,
    root: BlockId,
    root_test: &Test,
    region: &FxHashMap<BlockId, Test>,
    targets: &[(BlockId, Vec<ValueId>, Values)],
    default: usize,
    tests: usize,
    runs: RunsTarget,
) -> bool {
    let mut block_costs: FxHashMap<BlockId, (u64, u64)> = FxHashMap::default();
    for (&block, test) in region.iter().chain(std::iter::once((&root, root_test))) {
        let has_region_child = region.contains_key(&test.nz) || region.contains_key(&test.z);
        block_costs.insert(block, packed_test_cost(func, test, has_region_child, runs));
    }

    let mut old_bytes: u64 = block_costs.values().map(|&(_, b)| b).sum();
    let nz_targets: FxHashSet<BlockId> = region.values().chain([root_test]).map(|t| t.nz).collect();
    old_bytes += (nz_targets.len() as u64) * JUMPDEST_BYTES;

    // Count new phi edge blocks that `form_switch` will insert when multiple
    // reachable targets share a destination block with differing phi inputs.
    let mut unique_dests = FxHashSet::default();
    let mut extra_bridges = 0u64;
    for (idx, (dest, _, values)) in targets.iter().enumerate() {
        if idx != default && values.is_empty() {
            continue;
        }
        if !unique_dests.insert(*dest) {
            extra_bridges += 1;
        }
    }

    // Keep the four-target model's extra byte of layout slack per bridge.
    let destinations = unique_dests.len() as u64 + extra_bridges;
    let new_bytes = ABS16_DISPATCH_BYTES
        + destinations * JUMPDEST_BYTES
        + extra_bridges * (JUMPDEST_BYTES + JUMP_BYTES);
    if runs.is_min_size() {
        // Leave one short jump of slack for folded tests and layout changes.
        return new_bytes + JUMP_BYTES <= old_bytes;
    }

    // Only the four-target extension prices execution paths.
    debug_assert_eq!(destinations, FOUR_TARGET_ENTRIES as u64);
    // Uniform distribution over the 4 reachable lanes (`0..=3`) as a documented
    // heuristic: sum the exact path gas for each input through the decision tree.
    let mut old_gas_x4: u64 = 0;
    for k in 0..FOUR_TARGET_ENTRIES as u64 {
        let mut cur = root;
        let mut steps = 0usize;
        loop {
            steps += 1;
            if steps > tests {
                return false;
            }
            let test = region.get(&cur).unwrap_or(root_test);
            let (t_gas, _) = block_costs[&cur];
            old_gas_x4 += t_gas;
            let next = if test.taken.contains(k) {
                old_gas_x4 += JUMPDEST_GAS;
                test.nz
            } else {
                test.z
            };
            if region.contains_key(&next) {
                cur = next;
            } else {
                break;
            }
        }
    }

    let new_gas_x4 = (FOUR_TARGET_ENTRIES as u64) * (ABS16_DISPATCH_GAS + JUMPDEST_GAS)
        + extra_bridges * (JUMPDEST_GAS + JUMP_GAS);
    let gas_saved_x4 = i128::from(old_gas_x4) - i128::from(new_gas_x4);
    let bytes_added = apply_growth_margin(new_bytes as i64 - old_bytes as i64);
    runs.pays_scaled(gas_saved_x4, bytes_added, FOUR_TARGET_ENTRIES as i128)
}

fn packed_test_cost(
    func: &Function,
    test: &Test,
    has_region_child: bool,
    runs: RunsTarget,
) -> (u64, u64) {
    let mut gas = 0u64;
    let mut bytes = 0u64;

    if let Some(ci) = test.cond_inst
        && func
            .dfg
            .inst_result(ci)
            .is_some_and(|res| func.dfg.users_num(res) == 1)
    {
        let op = opcode_cost(func, ci);
        gas += op.gas;
        bytes += op.bytes;
        func.dfg.inst(ci).for_each_value(&mut |val| {
            if let Some(imm) = func.dfg.value_imm(val) {
                let imm_c = immediate_cost(imm, runs);
                gas += imm_c.gas;
                bytes += imm_c.bytes;
            }
        });
    }

    if has_region_child {
        gas += STACK_DUP_GAS;
        bytes += STACK_OP_BYTES;
    }

    // Conditional branch: conservative PUSH1 target (3 gas, 2 B) + JUMPI (10 gas, 1 B).
    gas += 13;
    bytes += 3;

    (gas, bytes)
}

/// `k kind v` as `v kind' k`.
fn mirror(kind: BinaryInstKind) -> BinaryInstKind {
    match kind {
        BinaryInstKind::Lt => BinaryInstKind::Gt,
        BinaryInstKind::Gt => BinaryInstKind::Lt,
        BinaryInstKind::Le => BinaryInstKind::Ge,
        BinaryInstKind::Ge => BinaryInstKind::Le,
        BinaryInstKind::Slt => BinaryInstKind::Sgt,
        BinaryInstKind::Sgt => BinaryInstKind::Slt,
        BinaryInstKind::Sle => BinaryInstKind::Sge,
        BinaryInstKind::Sge => BinaryInstKind::Sle,
        kind => kind,
    }
}

/// The bit patterns `v` of `bits` bits for which `v kind k` holds.
fn compare_set(kind: BinaryInstKind, k: u64, bits: u32) -> Values {
    let max = u64::MAX >> (64 - bits);
    let k = k & max;
    let unsigned = |kind, k: u64| match kind {
        BinaryInstKind::Lt => k
            .checked_sub(1)
            .map_or_else(Values::default, |hi| Values::range(0, hi)),
        BinaryInstKind::Le => Values::range(0, k),
        BinaryInstKind::Gt if k == max => Values::default(),
        BinaryInstKind::Gt => Values::range(k + 1, max),
        BinaryInstKind::Ge => Values::range(k, max),
        _ => unreachable!("not an ordering"),
    };
    // A signed order is the unsigned order of patterns with the sign bit
    // flipped.
    let sign = 1u64 << (bits - 1);
    let signed = |kind| {
        let flipped = unsigned(kind, k ^ sign);
        Values::from_ranges(
            flipped
                .0
                .into_iter()
                .flat_map(|(lo, hi)| {
                    if hi < sign {
                        vec![(lo + sign, hi + sign)]
                    } else if lo >= sign {
                        vec![(lo - sign, hi - sign)]
                    } else {
                        vec![(lo + sign, max), (0, hi - sign)]
                    }
                })
                .collect(),
        )
    };
    match kind {
        BinaryInstKind::Eq => Values::range(k, k),
        BinaryInstKind::Ne => Values::range(k, k).complement(max),
        BinaryInstKind::Lt | BinaryInstKind::Le | BinaryInstKind::Gt | BinaryInstKind::Ge => {
            unsigned(kind, k)
        }
        BinaryInstKind::Slt => signed(BinaryInstKind::Lt),
        BinaryInstKind::Sle => signed(BinaryInstKind::Le),
        BinaryInstKind::Sgt => signed(BinaryInstKind::Gt),
        BinaryInstKind::Sge => signed(BinaryInstKind::Ge),
        _ => unreachable!("not a comparison"),
    }
}

/// A set of bit patterns as sorted, disjoint, non-adjacent inclusive ranges.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Values(Vec<(u64, u64)>);

impl Values {
    fn range(lo: u64, hi: u64) -> Self {
        Self::from_ranges(vec![(lo, hi)])
    }

    fn from_ranges(mut ranges: Vec<(u64, u64)>) -> Self {
        ranges.retain(|(lo, hi)| lo <= hi);
        ranges.sort_unstable();
        let mut merged: Vec<(u64, u64)> = Vec::with_capacity(ranges.len());
        for (lo, hi) in ranges {
            match merged.last_mut() {
                Some(last) if lo <= last.1.saturating_add(1) => last.1 = last.1.max(hi),
                _ => merged.push((lo, hi)),
            }
        }
        Self(merged)
    }

    fn union(&self, other: &Self) -> Self {
        Self::from_ranges(self.0.iter().chain(&other.0).copied().collect())
    }

    fn intersect(&self, other: &Self) -> Self {
        Self::from_ranges(
            self.0
                .iter()
                .flat_map(|&(a_lo, a_hi)| {
                    other
                        .0
                        .iter()
                        .map(move |&(b_lo, b_hi)| (a_lo.max(b_lo), a_hi.min(b_hi)))
                })
                .collect(),
        )
    }

    fn complement(&self, max: u64) -> Self {
        let mut ranges = Vec::new();
        let mut next = Some(0);
        for &(lo, hi) in &self.0 {
            if let Some(start) = next
                && lo > start
            {
                ranges.push((start, lo - 1));
            }
            next = (hi < max).then(|| hi + 1);
        }
        if let Some(start) = next {
            ranges.push((start, max));
        }
        Self(ranges)
    }

    fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    fn contains(&self, value: u64) -> bool {
        self.0.iter().any(|&(lo, hi)| lo <= value && value <= hi)
    }

    fn len(&self) -> u128 {
        self.0.iter().map(|&(lo, hi)| u128::from(hi - lo) + 1).sum()
    }

    fn iter(&self) -> impl Iterator<Item = u64> + '_ {
        self.0.iter().flat_map(|&(lo, hi)| lo..=hi)
    }
}

#[cfg(test)]
mod tests {
    use sonatina_ir::inst::{BinaryInstKind, control_flow::BranchKind};
    use sonatina_parser::parse_module;

    use super::{SwitchFormation, Values, compare_set};

    fn has_br_table(func: &sonatina_ir::Function) -> bool {
        func.layout.iter_block().any(|b| {
            func.layout
                .last_inst_of(b)
                .and_then(|t| func.dfg.branch_info(t))
                .is_some_and(|bi| matches!(bi.branch_kind(), BranchKind::BrTable(_)))
        })
    }

    #[test]
    fn small_i256_keys_are_opt_in_and_enforce_bounds_and_unsigned_order() {
        let src = r#"
target = "evm-ethereum-osaka"

func public %small_i256(v0.i256) -> i64 {
block0:
    v1.i1 = eq v0 1.i256;
    br v1 block3 block1;
block1:
    v2.i1 = eq v0 2.i256;
    br v2 block3 block2;
block2:
    v3.i1 = eq v0 3.i256;
    br v3 block3 block4;
block3:
    return 1.i64;
block4:
    return 0.i64;
}

func public %large_i256(v0.i256) -> i64 {
block0:
    v1.i1 = eq v0 18446744073709551615.i256;
    br v1 block3 block1;
block1:
    v2.i1 = eq v0 2.i256;
    br v2 block3 block2;
block2:
    v3.i1 = eq v0 3.i256;
    br v3 block3 block4;
block3:
    return 1.i64;
block4:
    return 0.i64;
}

func public %signed_i256(v0.i256) -> i64 {
block0:
    v1.i1 = slt v0 1.i256;
    br v1 block3 block1;
block1:
    v2.i1 = slt v0 2.i256;
    br v2 block3 block2;
block2:
    v3.i1 = slt v0 3.i256;
    br v3 block3 block4;
block3:
    return 1.i64;
block4:
    return 0.i64;
}
"#;
        // Default SwitchFormation leaves all i256 trees untouched.
        let default_mod = parse_module(src).unwrap().module;
        for f in default_mod.funcs() {
            default_mod.func_store.modify(f, |func| {
                assert!(!SwitchFormation::new().run(func));
                assert!(!has_br_table(func));
            });
        }

        // Opt-in small_i256_keys folds unsigned constants < u64::MAX, and rejects
        // constants >= u64::MAX as well as signed comparisons.
        let opt_in_mod = parse_module(src).unwrap().module;
        for f in opt_in_mod.funcs() {
            let name = opt_in_mod.ctx.func_sig(f, |s| s.name().to_string());
            opt_in_mod.func_store.modify(f, |func| {
                let changed = SwitchFormation::for_evm().run(func);
                if name == "small_i256" {
                    assert!(changed);
                    assert!(has_br_table(func));
                } else {
                    assert!(!changed, "{name} must not form br_table");
                    assert!(!has_br_table(func));
                }
            });
        }
    }

    #[test]
    fn evm_switch_formation_does_not_expand_range_tests_into_equality_keys() {
        let src = r#"
target = "evm-ethereum-osaka"

func public %range_tree(v0.i256) -> i64 {
block0:
    v1.i1 = lt v0 8.i256;
    br v1 block3 block1;
block1:
    v2.i1 = eq v0 10.i256;
    br v2 block3 block2;
block2:
    v3.i1 = eq v0 11.i256;
    br v3 block3 block4;
block3:
    return 1.i64;
block4:
    return 0.i64;
}
"#;
        // Native-style max_keys_per_test=8 expands v0 < 8 into 8 keys + 2 eq keys = 10 <= 24.
        let native_like = parse_module(src).unwrap().module;
        let f = native_like.funcs()[0];
        native_like.func_store.modify(f, |func| {
            assert!(SwitchFormation::new().with_small_i256_keys(true).run(func));
            assert!(has_br_table(func));
        });

        // EVM mode caps keys per test at 1, rejecting the range expansion (10 keys > 3 tests).
        let evm_mode = parse_module(src).unwrap().module;
        let f = evm_mode.funcs()[0];
        evm_mode.func_store.modify(f, |func| {
            assert!(!SwitchFormation::for_evm().run(func));
            assert!(!has_br_table(func));
        });
    }

    #[test]
    fn evm_switch_formation_preserves_small_range_decision_trees() {
        let src = r#"
target = "evm-ethereum-osaka"

func public %small_range_cascade(v0.i256) -> i64 {
block0:
    v1.i1 = lt v0 3.i256;
    br v1 block1 block6;
block1:
    v2.i1 = lt v0 2.i256;
    br v2 block2 block5;
block2:
    v3.i1 = eq v0 0.i256;
    br v3 block3 block4;
block3:
    return 10.i64;
block4:
    return 20.i64;
block5:
    return 30.i64;
block6:
    return 40.i64;
}
"#;
        // Native mode forms a 3-key table (0, 1, 2 -> default).
        let native_like = parse_module(src).unwrap().module;
        let f = native_like.funcs()[0];
        native_like.func_store.modify(f, |func| {
            assert!(SwitchFormation::new().with_small_i256_keys(true).run(func));
            assert!(has_br_table(func));
        });

        // EVM mode preserves the small range cascade rather than flattening it
        // into a <= 4-key linear equality br_table.
        let evm_mode = parse_module(src).unwrap().module;
        let f = evm_mode.funcs()[0];
        evm_mode.func_store.modify(f, |func| {
            assert!(!SwitchFormation::for_evm().run(func));
            assert!(!has_br_table(func));
        });
    }

    #[test]
    fn compare_sets_cover_unsigned_and_signed_orders() {
        for bits in [8, 16] {
            let max = u64::MAX >> (64 - bits);
            let sign = 1u64 << (bits - 1);
            let signed = |pattern: u64| {
                if pattern & sign == 0 {
                    pattern as i64
                } else {
                    pattern as i64 - (max as i64 + 1)
                }
            };
            let holds = |kind, v: u64, k: u64| match kind {
                BinaryInstKind::Eq => v == k,
                BinaryInstKind::Ne => v != k,
                BinaryInstKind::Lt => v < k,
                BinaryInstKind::Le => v <= k,
                BinaryInstKind::Gt => v > k,
                BinaryInstKind::Ge => v >= k,
                BinaryInstKind::Slt => signed(v) < signed(k),
                BinaryInstKind::Sle => signed(v) <= signed(k),
                BinaryInstKind::Sgt => signed(v) > signed(k),
                BinaryInstKind::Sge => signed(v) >= signed(k),
                _ => unreachable!(),
            };
            for k in [0, 1, 7, sign - 1, sign, sign + 1, max - 1, max] {
                for kind in [
                    BinaryInstKind::Eq,
                    BinaryInstKind::Ne,
                    BinaryInstKind::Lt,
                    BinaryInstKind::Le,
                    BinaryInstKind::Gt,
                    BinaryInstKind::Ge,
                    BinaryInstKind::Slt,
                    BinaryInstKind::Sle,
                    BinaryInstKind::Sgt,
                    BinaryInstKind::Sge,
                ] {
                    let set = compare_set(kind, k, bits);
                    let expected = Values::from_ranges(
                        (0..=max)
                            .filter(|&v| holds(kind, v, k))
                            .map(|v| (v, v))
                            .collect(),
                    );
                    assert_eq!(set, expected, "{kind:?} {k} at {bits} bits");
                    assert_eq!(
                        set.union(&set.complement(max)),
                        Values::range(0, max),
                        "{kind:?} {k}"
                    );
                    assert!(set.intersect(&set.complement(max)).is_empty());
                }
            }
        }
    }

    #[test]
    fn evm_dense_forms_i256_bare_zero_switch_and_rejects_range_expansion() {
        use super::SwitchFormation;
        use crate::isa::evm::test_util::osaka_triple;
        use sonatina_ir::{
            Immediate, Linkage, Signature, Type,
            builder::ModuleBuilder,
            func_cursor::InstInserter,
            inst::{
                cmp::{Eq, Lt},
                control_flow::{Br, BrTable, Return},
                logic::And,
            },
            isa::{Isa, evm::EvmMachine},
            module::ModuleCtx,
        };

        // 1) Bounded i256 chain with bare `br masked nz z` (case 0) + eq 1..4 -> forms BrTable.
        let mb = ModuleBuilder::new(ModuleCtx::new(&EvmMachine::new(osaka_triple())));
        let f = mb
            .declare_function(Signature::new(
                "dense",
                Linkage::Public,
                &[Type::I256],
                &[Type::I256],
            ))
            .unwrap();
        let mut fb = mb.func_builder::<InstInserter>(f);
        let is = EvmMachine::new(osaka_triple()).inst_set();
        let entry = fb.append_block();
        let checks: Vec<_> = (0..4).map(|_| fb.append_block()).collect();
        let arms: Vec<_> = (0..6).map(|_| fb.append_block()).collect();

        fb.switch_to_block(entry);
        let arg = fb.args()[0];
        let c5 = fb.make_imm_value(Immediate::from(5u32));
        let masked = fb.insert_inst(And::new(is, arg, c5), Type::I256);
        fb.insert_inst_no_result(Br::new(is, masked, checks[0], arms[0]));

        for idx in 0..4 {
            fb.switch_to_block(checks[idx]);
            let k = fb.make_imm_value(Immediate::from((idx + 1) as u32));
            let cmp = fb.insert_inst(Eq::new(is, masked, k), Type::I256);
            let next = if idx + 1 < 4 {
                checks[idx + 1]
            } else {
                arms[5]
            };
            fb.insert_inst_no_result(Br::new(is, cmp, arms[idx + 1], next));
        }
        for (i, &arm) in arms.iter().enumerate() {
            fb.switch_to_block(arm);
            let val = fb.make_imm_value(Immediate::from((i * 10) as u32));
            fb.insert_inst_no_result(Return::new_single(is, val));
        }
        fb.seal_all();
        fb.finish();

        let module = mb.build();
        let changed = module
            .func_store
            .modify(f, |func| SwitchFormation::new().run_evm_dense(func));
        assert!(changed);
        module.func_store.view(f, |func| {
            let term = func.layout.last_inst_of(entry).unwrap();
            assert!(func.dfg.downcast::<&BrTable>(term).is_some());
        });

        // 2) 3-test range tree `v<8 ? (v<4?A:B) : (v<12?C:D)` expands to 12 keys
        //    but only replaces 3 tests / 4 targets -> must NOT form a switch.
        let mb2 = ModuleBuilder::new(ModuleCtx::new(&EvmMachine::new(osaka_triple())));
        let f2 = mb2
            .declare_function(Signature::new(
                "range",
                Linkage::Public,
                &[Type::I256],
                &[Type::I256],
            ))
            .unwrap();
        let mut fb2 = mb2.func_builder::<InstInserter>(f2);
        let root = fb2.append_block();
        let lo = fb2.append_block();
        let hi = fb2.append_block();
        let leaves: Vec<_> = (0..4).map(|_| fb2.append_block()).collect();

        fb2.switch_to_block(root);
        let v = fb2.args()[0];
        let c8 = fb2.make_imm_value(Immediate::from(8u32));
        let lt8 = fb2.insert_inst(Lt::new(is, v, c8), Type::I256);
        fb2.insert_inst_no_result(Br::new(is, lt8, lo, hi));

        fb2.switch_to_block(lo);
        let c4 = fb2.make_imm_value(Immediate::from(4u32));
        let lt4 = fb2.insert_inst(Lt::new(is, v, c4), Type::I256);
        fb2.insert_inst_no_result(Br::new(is, lt4, leaves[0], leaves[1]));

        fb2.switch_to_block(hi);
        let c12 = fb2.make_imm_value(Immediate::from(12u32));
        let lt12 = fb2.insert_inst(Lt::new(is, v, c12), Type::I256);
        fb2.insert_inst_no_result(Br::new(is, lt12, leaves[2], leaves[3]));

        for (i, &leaf) in leaves.iter().enumerate() {
            fb2.switch_to_block(leaf);
            let val = fb2.make_imm_value(Immediate::from(i as u32));
            fb2.insert_inst_no_result(Return::new_single(is, val));
        }
        fb2.seal_all();
        fb2.finish();

        let module2 = mb2.build();
        let changed2 = module2
            .func_store
            .modify(f2, |func| SwitchFormation::new().run_evm_dense(func));
        assert!(!changed2);
    }

    #[test]
    fn evm_dense_four_target_tree_admission_and_negatives() {
        use super::SwitchFormation;
        use crate::isa::evm::{
            DenseJumpTableMode, RunsTarget, dense_jump_table_for_mode, test_util::osaka_triple,
        };
        use smallvec::smallvec;
        use sonatina_ir::{
            I256, Immediate, Linkage, Signature, Type,
            builder::ModuleBuilder,
            func_cursor::InstInserter,
            inst::{
                arith::Add,
                cmp::{Eq, IsZero, Lt, Slt},
                control_flow::{Br, BrTable, Jump, Phi, Return},
                evm::{EvmMstore, EvmUmod},
                logic::And,
            },
            isa::{Isa, evm::EvmMachine},
            module::ModuleCtx,
        };
        use sonatina_verifier::{VerificationLevel, VerifierConfig, verify_function};

        let machine_verifier_cfg = VerifierConfig {
            check_dominance: true,
            allow_detached_entities: false,
            ..VerifierConfig::for_level(VerificationLevel::Fast)
        };
        let i256_imm = |n: u32| Immediate::from_i256(I256::from(n), Type::I256);

        let build_cascade = |ub_mode: &str| {
            let mb = ModuleBuilder::new(ModuleCtx::new(&EvmMachine::new(osaka_triple())));
            let f = mb
                .declare_function(Signature::new(
                    "cascade",
                    Linkage::Public,
                    &[Type::I256],
                    &[Type::I256],
                ))
                .unwrap();
            let mut fb = mb.func_builder::<InstInserter>(f);
            let is = EvmMachine::new(osaka_triple()).inst_set();
            let entry = fb.append_block();
            let b1 = fb.append_block();
            let b2 = fb.append_block();
            let leaves: Vec<_> = (0..4).map(|_| fb.append_block()).collect();

            fb.switch_to_block(entry);
            let arg = fb.args()[0];
            let scrut = match ub_mode {
                "ub3" => {
                    let c3 = fb.make_imm_value(i256_imm(3));
                    fb.insert_inst(And::new(is, arg, c3), Type::I256)
                }
                "ub4" => {
                    let c5 = fb.make_imm_value(i256_imm(5));
                    fb.insert_inst(EvmUmod::new(is, arg, c5), Type::I256)
                }
                "unbounded" => arg,
                _ => unreachable!(),
            };
            let c3 = fb.make_imm_value(i256_imm(3));
            let lt3 = fb.insert_inst(Lt::new(is, scrut, c3), Type::I256);
            fb.insert_inst_no_result(Br::new(is, lt3, b1, leaves[3]));

            fb.switch_to_block(b1);
            let c2 = fb.make_imm_value(i256_imm(2));
            let lt2 = fb.insert_inst(Lt::new(is, scrut, c2), Type::I256);
            fb.insert_inst_no_result(Br::new(is, lt2, b2, leaves[2]));

            fb.switch_to_block(b2);
            let iz = fb.insert_inst(IsZero::new(is, scrut), Type::I256);
            fb.insert_inst_no_result(Br::new(is, iz, leaves[0], leaves[1]));

            for (i, &leaf) in leaves.iter().enumerate() {
                fb.switch_to_block(leaf);
                let val = fb.make_imm_value(i256_imm(17 + i as u32));
                fb.insert_inst_no_result(Return::new_single(is, val));
            }
            fb.seal_all();
            fb.finish();
            (mb.build(), f, entry, leaves)
        };

        let high = DenseJumpTableMode::StandardWithFourTarget(RunsTarget::Finite(1_000_000));
        let max_rt = DenseJumpTableMode::StandardWithFourTarget(RunsTarget::MaxRuntime);
        let low = DenseJumpTableMode::StandardWithFourTarget(RunsTarget::Finite(50));
        let balanced = DenseJumpTableMode::StandardWithFourTarget(RunsTarget::Finite(200));

        // 1) Bounded 0..=3 cascade forms 3-key + default BrTable at high runs and MaxRuntime,
        //    and downstream `dense_jump_table_for_mode` agrees on exact 4-lane mapping.
        for mode in [high, max_rt] {
            let (module, f, entry, leaves) = build_cascade("ub3");
            let changed = module.func_store.modify(f, |func| {
                let c = SwitchFormation::new().run_evm_dense_with_mode(func, mode, 16);
                let report = verify_function(&module.ctx, f, func, &machine_verifier_cfg);
                assert!(report.is_ok(), "invalid IR after formation: {report}");
                c
            });
            assert!(changed);
            module.func_store.view(f, |func| {
                let term = func.layout.last_inst_of(entry).unwrap();
                let table = func.dfg.downcast::<&BrTable>(term).expect("br_table");
                assert_eq!(table.table().len(), 3);
                let jt = dense_jump_table_for_mode(func, term, mode)
                    .expect("downstream jump table must accept formed br_table");
                assert!(!jt.needs_bounds_check);
                assert_eq!(jt.targets.as_slice(), leaves.as_slice());
            });
        }

        // 2) Standard, Disabled, low runs, and balanced runs reject the 4-target cascade.
        for mode in [
            DenseJumpTableMode::Disabled,
            DenseJumpTableMode::Standard,
            low,
            balanced,
        ] {
            let (module, f, _, _) = build_cascade("ub3");
            let changed = module.func_store.modify(f, |func| {
                SwitchFormation::new().run_evm_dense_with_mode(func, mode, 16)
            });
            assert!(!changed, "mode {mode:?} must not form 4-target switch");
        }

        // 3) ub == 4 and unbounded scrutinees are rejected even at MaxRuntime.
        for ub_mode in ["ub4", "unbounded"] {
            let (module, f, _, _) = build_cascade(ub_mode);
            let changed = module.func_store.modify(f, |func| {
                SwitchFormation::new().run_evm_dense_with_mode(func, max_rt, 16)
            });
            assert!(!changed, "{ub_mode} must not form 4-target switch");
        }

        // 4) Non-3 default lane (bare `br scrut` exits lane 0 first -> default = lane 0).
        {
            let mb = ModuleBuilder::new(ModuleCtx::new(&EvmMachine::new(osaka_triple())));
            let f = mb
                .declare_function(Signature::new(
                    "def0",
                    Linkage::Public,
                    &[Type::I256],
                    &[Type::I256],
                ))
                .unwrap();
            let mut fb = mb.func_builder::<InstInserter>(f);
            let is = EvmMachine::new(osaka_triple()).inst_set();
            let entry = fb.append_block();
            let b1 = fb.append_block();
            let b2 = fb.append_block();
            let leaves: Vec<_> = (0..4).map(|_| fb.append_block()).collect();

            fb.switch_to_block(entry);
            let arg = fb.args()[0];
            let c3 = fb.make_imm_value(Immediate::from(3u32));
            let scrut = fb.insert_inst(And::new(is, arg, c3), Type::I256);
            fb.insert_inst_no_result(Br::new(is, scrut, b1, leaves[0]));

            fb.switch_to_block(b1);
            let c1 = fb.make_imm_value(Immediate::from(1u32));
            let eq1 = fb.insert_inst(Eq::new(is, scrut, c1), Type::I256);
            fb.insert_inst_no_result(Br::new(is, eq1, leaves[1], b2));

            fb.switch_to_block(b2);
            let c2 = fb.make_imm_value(Immediate::from(2u32));
            let eq2 = fb.insert_inst(Eq::new(is, scrut, c2), Type::I256);
            fb.insert_inst_no_result(Br::new(is, eq2, leaves[2], leaves[3]));

            for (i, &leaf) in leaves.iter().enumerate() {
                fb.switch_to_block(leaf);
                let val = fb.make_imm_value(Immediate::from((100 + i) as u32));
                fb.insert_inst_no_result(Return::new_single(is, val));
            }
            fb.seal_all();
            fb.finish();

            let module = mb.build();
            let changed = module.func_store.modify(f, |func| {
                SwitchFormation::new().run_evm_dense_with_mode(func, high, 16)
            });
            assert!(changed);
            module.func_store.view(f, |func| {
                let term = func.layout.last_inst_of(entry).unwrap();
                let table = func.dfg.downcast::<&BrTable>(term).expect("br_table");
                assert_eq!(*table.default(), Some(leaves[0]));
                let jt = dense_jump_table_for_mode(func, term, high).expect("qualifies");
                assert_eq!(jt.targets.as_slice(), leaves.as_slice());
            });
        }

        // 5) Duplicate destination with 4 differing phi inputs forms a valid 4-target switch
        //    with edge blocks; repeating the same phi input (only 3 outcomes) is rejected.
        for duplicate_phi in [false, true] {
            let mb = ModuleBuilder::new(ModuleCtx::new(&EvmMachine::new(osaka_triple())));
            let f = mb
                .declare_function(Signature::new(
                    "phi_join",
                    Linkage::Public,
                    &[Type::I256],
                    &[Type::I256],
                ))
                .unwrap();
            let mut fb = mb.func_builder::<InstInserter>(f);
            let is = EvmMachine::new(osaka_triple()).inst_set();
            let entry = fb.append_block();
            let b1 = fb.append_block();
            let b2 = fb.append_block();
            let leaf0 = fb.append_block();
            let join = fb.append_block();

            fb.switch_to_block(entry);
            let arg = fb.args()[0];
            let c3 = fb.make_imm_value(i256_imm(3));
            let scrut = fb.insert_inst(And::new(is, arg, c3), Type::I256);
            let lt3 = fb.insert_inst(Lt::new(is, scrut, c3), Type::I256);
            fb.insert_inst_no_result(Br::new(is, lt3, b1, join));

            fb.switch_to_block(b1);
            let c2 = fb.make_imm_value(i256_imm(2));
            let lt2 = fb.insert_inst(Lt::new(is, scrut, c2), Type::I256);
            fb.insert_inst_no_result(Br::new(is, lt2, b2, join));

            fb.switch_to_block(b2);
            let iz = fb.insert_inst(IsZero::new(is, scrut), Type::I256);
            fb.insert_inst_no_result(Br::new(is, iz, leaf0, join));

            fb.switch_to_block(leaf0);
            fb.insert_inst_no_result(Jump::new(is, join));

            fb.switch_to_block(join);
            let v10 = fb.make_imm_value(i256_imm(10));
            let v20 = fb.make_imm_value(i256_imm(20));
            let v30 = fb.make_imm_value(i256_imm(30));
            let v40 = fb.make_imm_value(i256_imm(40));
            let phi_val = fb.insert_inst(
                Phi::new(
                    is,
                    smallvec![
                        (v40, entry),
                        (v30, b1),
                        (v20, b2),
                        (if duplicate_phi { v40 } else { v10 }, leaf0),
                    ],
                ),
                Type::I256,
            );
            fb.insert_inst_no_result(Return::new_single(is, phi_val));
            fb.seal_all();
            fb.finish();

            let module = mb.build();
            let changed = module.func_store.modify(f, |func| {
                let c = SwitchFormation::new().run_evm_dense_with_mode(func, high, 16);
                let report = verify_function(&module.ctx, f, func, &machine_verifier_cfg);
                assert!(report.is_ok(), "invalid IR: {report}");
                c
            });
            if duplicate_phi {
                assert!(!changed, "duplicate phi outcome must be rejected");
            } else {
                assert!(
                    changed,
                    "4 distinct phi outcomes should form 4-target switch"
                );
                module.func_store.view(f, |func| {
                    let term = func.layout.last_inst_of(entry).unwrap();
                    assert!(dense_jump_table_for_mode(func, term, high).is_some());
                });
            }
        }

        // 6) Signed comparison (`slt`), non-bare side-effect block, and stack-pressured
        //    trees are rejected even at MaxRuntime.
        {
            // Signed `slt` tree on `and arg 3`.
            let mb = ModuleBuilder::new(ModuleCtx::new(&EvmMachine::new(osaka_triple())));
            let f = mb
                .declare_function(Signature::new(
                    "signed",
                    Linkage::Public,
                    &[Type::I256],
                    &[Type::I256],
                ))
                .unwrap();
            let mut fb = mb.func_builder::<InstInserter>(f);
            let is = EvmMachine::new(osaka_triple()).inst_set();
            let entry = fb.append_block();
            let b1 = fb.append_block();
            let b2 = fb.append_block();
            let leaves: Vec<_> = (0..4).map(|_| fb.append_block()).collect();
            fb.switch_to_block(entry);
            let c3 = fb.make_imm_value(Immediate::from(3u32));
            let scrut = fb.insert_inst(And::new(is, fb.args()[0], c3), Type::I256);
            let slt3 = fb.insert_inst(Slt::new(is, scrut, c3), Type::I256);
            fb.insert_inst_no_result(Br::new(is, slt3, b1, leaves[3]));
            fb.switch_to_block(b1);
            let c2 = fb.make_imm_value(Immediate::from(2u32));
            let slt2 = fb.insert_inst(Slt::new(is, scrut, c2), Type::I256);
            fb.insert_inst_no_result(Br::new(is, slt2, b2, leaves[2]));
            fb.switch_to_block(b2);
            let iz = fb.insert_inst(IsZero::new(is, scrut), Type::I256);
            fb.insert_inst_no_result(Br::new(is, iz, leaves[0], leaves[1]));
            for (i, &leaf) in leaves.iter().enumerate() {
                fb.switch_to_block(leaf);
                let v = fb.make_imm_value(Immediate::from(i as u32));
                fb.insert_inst_no_result(Return::new_single(is, v));
            }
            fb.seal_all();
            fb.finish();
            let module = mb.build();
            let changed = module.func_store.modify(f, |func| {
                SwitchFormation::new().run_evm_dense_with_mode(func, max_rt, 16)
            });
            assert!(!changed, "signed i256 comparisons must be rejected");
        }
        {
            // Non-bare internal block with `evm_mstore` before `lt 2` (XMSS-144 shape).
            let mb = ModuleBuilder::new(ModuleCtx::new(&EvmMachine::new(osaka_triple())));
            let f = mb
                .declare_function(Signature::new(
                    "side_effect",
                    Linkage::Public,
                    &[Type::I256],
                    &[Type::I256],
                ))
                .unwrap();
            let mut fb = mb.func_builder::<InstInserter>(f);
            let is = EvmMachine::new(osaka_triple()).inst_set();
            let entry = fb.append_block();
            let b1 = fb.append_block();
            let b2 = fb.append_block();
            let leaves: Vec<_> = (0..4).map(|_| fb.append_block()).collect();
            fb.switch_to_block(entry);
            let c3 = fb.make_imm_value(Immediate::from(3u32));
            let scrut = fb.insert_inst(And::new(is, fb.args()[0], c3), Type::I256);
            let lt3 = fb.insert_inst(Lt::new(is, scrut, c3), Type::I256);
            fb.insert_inst_no_result(Br::new(is, lt3, b1, leaves[3]));
            fb.switch_to_block(b1);
            let addr = fb.make_imm_value(Immediate::from(0x40u32));
            fb.insert_inst_no_result(EvmMstore::new(is, addr, scrut));
            let c2 = fb.make_imm_value(Immediate::from(2u32));
            let lt2 = fb.insert_inst(Lt::new(is, scrut, c2), Type::I256);
            fb.insert_inst_no_result(Br::new(is, lt2, b2, leaves[2]));
            fb.switch_to_block(b2);
            let iz = fb.insert_inst(IsZero::new(is, scrut), Type::I256);
            fb.insert_inst_no_result(Br::new(is, iz, leaves[0], leaves[1]));
            for (i, &leaf) in leaves.iter().enumerate() {
                fb.switch_to_block(leaf);
                let v = fb.make_imm_value(Immediate::from(i as u32));
                fb.insert_inst_no_result(Return::new_single(is, v));
            }
            fb.seal_all();
            fb.finish();
            let module = mb.build();
            let changed = module.func_store.modify(f, |func| {
                SwitchFormation::new().run_evm_dense_with_mode(func, max_rt, 16)
            });
            assert!(!changed, "non-bare side-effect block must be rejected");
        }
        {
            // Stack-pressured 4-target tree (`live.len() + 2 > reach_depth`) is rejected.
            let mb = ModuleBuilder::new(ModuleCtx::new(&EvmMachine::new(osaka_triple())));
            let f = mb
                .declare_function(Signature::new(
                    "pressured",
                    Linkage::Public,
                    &[Type::I256, Type::I256, Type::I256, Type::I256],
                    &[Type::I256],
                ))
                .unwrap();
            let mut fb = mb.func_builder::<InstInserter>(f);
            let is = EvmMachine::new(osaka_triple()).inst_set();
            let entry = fb.append_block();
            let b1 = fb.append_block();
            let b2 = fb.append_block();
            let leaves: Vec<_> = (0..4).map(|_| fb.append_block()).collect();
            let [a0, a1, a2, a3] = [fb.args()[0], fb.args()[1], fb.args()[2], fb.args()[3]];
            fb.switch_to_block(entry);
            let c3 = fb.make_imm_value(Immediate::from(3u32));
            let scrut = fb.insert_inst(And::new(is, a0, c3), Type::I256);
            let lt3 = fb.insert_inst(Lt::new(is, scrut, c3), Type::I256);
            fb.insert_inst_no_result(Br::new(is, lt3, b1, leaves[3]));
            fb.switch_to_block(b1);
            let c2 = fb.make_imm_value(Immediate::from(2u32));
            let lt2 = fb.insert_inst(Lt::new(is, scrut, c2), Type::I256);
            fb.insert_inst_no_result(Br::new(is, lt2, b2, leaves[2]));
            fb.switch_to_block(b2);
            let iz = fb.insert_inst(IsZero::new(is, scrut), Type::I256);
            fb.insert_inst_no_result(Br::new(is, iz, leaves[0], leaves[1]));
            for (i, &leaf) in leaves.iter().enumerate() {
                fb.switch_to_block(leaf);
                let s1 = fb.insert_inst(Add::new(is, a1, a2), Type::I256);
                let s2 = fb.insert_inst(Add::new(is, s1, a3), Type::I256);
                let ci = fb.make_imm_value(Immediate::from(i as u32));
                let s3 = fb.insert_inst(Add::new(is, s2, ci), Type::I256);
                fb.insert_inst_no_result(Return::new_single(is, s3));
            }
            fb.seal_all();
            fb.finish();
            let module = mb.build();
            // 4 live values (scrut, a1, a2, a3) + 2 = 6 > reach_depth 5 -> rejected.
            let changed_pressured = module.func_store.modify(f, |func| {
                SwitchFormation::new().run_evm_dense_with_mode(func, max_rt, 5)
            });
            assert!(!changed_pressured, "pressured tree must be rejected");
            // Same tree with reach_depth 6 -> accepted.
            let changed_unpressured = module.func_store.modify(f, |func| {
                SwitchFormation::new().run_evm_dense_with_mode(func, max_rt, 6)
            });
            assert!(changed_unpressured, "unpressured tree should be accepted");
        }
    }
}
