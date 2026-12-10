//! EVM gas and bytecode size cost model for expected-runs optimization.
//!
//! Deploying one byte of EVM runtime bytecode costs 200 gas once
//! (`G_codedeposit`), and EIP-170 caps runtime bytecode at 24,576 bytes.
//! Under `--optimize-runs N`, a transformation that changes runtime size by
//! `delta_bytes` and saves `gas_saved` gas per contract execution reduces
//! total lifecycle gas (`deploy + N * exec`) when:
//!
//! ```text
//! gas_saved * N > 200 * delta_bytes
//! ```

use rustc_hash::{FxHashMap, FxHashSet};
use sonatina_ir::{
    BlockId, ControlFlowGraph, Function, GlobalVariableRef, Immediate, InstId, Module, ValueId,
    inst::{
        BinaryInstKind, CastInstKind, InstClassKind, UnaryInstKind,
        control_flow::{BranchKind, Jump, Return, Unreachable},
        data::{
            AggMake, Alloca, BlackBox, ConstLoad, ConstProj, ConstRef, EnumAssertVariant,
            EnumAssertVariantRef, EnumExtract, EnumGetTag, EnumIsVariant, EnumMake, EnumProj,
            EnumSetTag, EnumTag, EnumWriteVariant, ExtractValue, Gep, GetFunctionPtr, InsertValue,
            MemAllocDynamic, Memcopy, Memzero, Mload, Mstore, ObjAlloc, ObjFromPtr, ObjIndex,
            ObjLoad, ObjMaterializeStack, ObjProj, ObjStore, Sha256Compress, SymAddr, SymSize,
        },
        evm::{
            EvmAddMod, EvmByte, EvmCalldataLoad, EvmExp, EvmInvalid, EvmKeccak256,
            EvmKeccak256Words, EvmMalloc, EvmMcopy, EvmMstore8, EvmMulMod, EvmReturn, EvmRevert,
            EvmRevertWord, EvmSignExtend, EvmStop,
        },
        logic::Select,
    },
    module::{FuncHints, FuncRef},
    object::{Directive, SectionRef},
};

use crate::{
    domtree::DomTree, isa::evm::immediate_materialization_plan,
    machinst::lower::build_section_membership, object::data::encode_gv_initializer_to_bytes,
};

/// Deployment gas charged per byte of runtime bytecode (`G_codedeposit`).
pub const EVM_CODE_DEPOSIT_GAS_PER_BYTE: i128 = 200;

/// EIP-170 maximum deployed runtime bytecode size in bytes.
pub const EIP170_RUNTIME_LIMIT: usize = 24_576;

/// Proactive headroom subtracted from `EIP170_RUNTIME_LIMIT` during IR-level
/// budgeting so layout and stack scheduling land below 24,576 bytes on the
/// first pass.
pub const INITIAL_RUNTIME_BUDGET_HEADROOM: usize = 1_024;

/// Default proactive IR byte budget for a runtime section.
pub const INITIAL_RUNTIME_BUDGET: usize = EIP170_RUNTIME_LIMIT - INITIAL_RUNTIME_BUDGET_HEADROOM;

/// Fixed-point denominator for execution frequencies and branch probabilities.
pub const FREQ_SCALE: u64 = 1_024;

/// Conservative trip-count multiplier used for an enclosing loop whose trip
/// count is not statically known.
pub const DYNAMIC_ENCLOSING_LOOP_TRIPS: u64 = 4;

/// Upper bound on execution frequency multiplier (`1_000_000 * FREQ_SCALE`).
pub const MAX_FREQ_MULTIPLIER: u64 = 1_000_000;

/// Conservative growth factor (numerator / 100) applied to positive byte-size
/// deltas to absorb stack-scheduling shuffles, spills, and jump-target widths.
const GROWTH_SAFETY_NUM: i64 = 115;
const GROWTH_SAFETY_DEN: i64 = 100;

/// Cost of an EVM `JUMPDEST` opcode.
pub(crate) const JUMPDEST_GAS: u64 = 1;
pub(crate) const JUMPDEST_BYTES: u64 = 1;

/// Conservative cost of a non-fallthrough `PUSH2 <dest>; JUMP`.
pub(crate) const JUMP_GAS: u64 = 11;
pub(crate) const JUMP_BYTES: u64 = 4;

/// Conservative cost of a conditional `PUSH2 <dest>; JUMPI`.
pub(crate) const BR_GAS: u64 = 13;
pub(crate) const BR_BYTES: u64 = 4;

/// Cost of a single `DUPk`/`SWAPk` stack-routing opcode.
pub(crate) const STACK_DUP_GAS: u64 = 3;
pub(crate) const STACK_OP_BYTES: u64 = 1;

/// Estimated EVM execution gas and encoded bytecode size.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct EvmCost {
    pub gas: u64,
    pub bytes: u64,
}

impl EvmCost {
    pub const ZERO: Self = Self { gas: 0, bytes: 0 };

    pub const fn new(gas: u64, bytes: u64) -> Self {
        Self { gas, bytes }
    }

    pub const fn saturating_add(self, rhs: Self) -> Self {
        Self {
            gas: self.gas.saturating_add(rhs.gas),
            bytes: self.bytes.saturating_add(rhs.bytes),
        }
    }
}

/// Returns whether a transformation with `gas_saved` per contract execution
/// and `bytes_added` runtime bytes reduces lifecycle gas at `runs`.
pub fn pays_at_runs(gas_saved: i64, bytes_added: i64, runs: u64) -> bool {
    let runtime_gain = i128::from(gas_saved) * i128::from(runs);
    let deploy_cost = EVM_CODE_DEPOSIT_GAS_PER_BYTE * i128::from(bytes_added);
    runtime_gain > deploy_cost
}

/// Returns the smallest `runs` value at which a positive-growth,
/// positive-savings transformation becomes profitable (`gas_saved * runs > 200 * bytes_added`).
///
/// Returns `Some(0)` if the transformation shrinks code without losing gas,
/// `Some(1)` if it saves gas with zero growth, and `None` if it never pays
/// for positive `runs`.
pub fn breakeven_runs(gas_saved: i64, bytes_added: i64) -> Option<u64> {
    if bytes_added < 0 && gas_saved >= 0 {
        return Some(0);
    }
    if bytes_added == 0 {
        return (gas_saved > 0).then_some(1);
    }
    if gas_saved <= 0 {
        return None;
    }
    let deploy_cost = EVM_CODE_DEPOSIT_GAS_PER_BYTE * i128::from(bytes_added);
    let g = i128::from(gas_saved);
    let needed = deploy_cost / g + 1;
    u64::try_from(needed).ok()
}

/// Applies the conservative safety margin to positive byte growth.
pub fn apply_growth_margin(raw_bytes_added: i64) -> i64 {
    if raw_bytes_added <= 0 {
        return raw_bytes_added;
    }
    let num = i128::from(raw_bytes_added) * i128::from(GROWTH_SAFETY_NUM);
    let rounded = (num + i128::from(GROWTH_SAFETY_DEN) - 1) / i128::from(GROWTH_SAFETY_DEN);
    i64::try_from(rounded).unwrap_or(i64::MAX)
}

/// Estimated EVM opcode gas and bytes for a single non-phi, non-terminator IR
/// instruction, excluding operand materialization and stack routing.
pub fn opcode_cost(func: &Function, inst: InstId) -> EvmCost {
    let inst_ref = func.dfg.inst(inst);
    match inst_ref.kind() {
        InstClassKind::Phi => EvmCost::ZERO,
        InstClassKind::Unary(kind) => match kind {
            UnaryInstKind::Not | UnaryInstKind::IsZero => EvmCost::new(3, 1),
            UnaryInstKind::Neg => EvmCost::new(5, 2),
            UnaryInstKind::Clz => EvmCost::new(5, 1),
            UnaryInstKind::Snego => EvmCost::new(9, 4),
            UnaryInstKind::Bswap | UnaryInstKind::Ctz => EvmCost::new(30, 20),
        },
        InstClassKind::Binary(kind) => match kind {
            BinaryInstKind::Add
            | BinaryInstKind::Sub
            | BinaryInstKind::Shl
            | BinaryInstKind::Shr
            | BinaryInstKind::Sar
            | BinaryInstKind::Lt
            | BinaryInstKind::Gt
            | BinaryInstKind::Slt
            | BinaryInstKind::Sgt
            | BinaryInstKind::Eq
            | BinaryInstKind::And
            | BinaryInstKind::Or
            | BinaryInstKind::Xor
            | BinaryInstKind::EvmByte => EvmCost::new(3, 1),

            BinaryInstKind::Le
            | BinaryInstKind::Ge
            | BinaryInstKind::Sle
            | BinaryInstKind::Sge
            | BinaryInstKind::Ne => EvmCost::new(6, 2),

            BinaryInstKind::Mul
            | BinaryInstKind::Udiv
            | BinaryInstKind::Sdiv
            | BinaryInstKind::Umod
            | BinaryInstKind::Smod
            | BinaryInstKind::EvmUdiv
            | BinaryInstKind::EvmSdiv
            | BinaryInstKind::EvmUmod
            | BinaryInstKind::EvmSmod
            | BinaryInstKind::EvmSignExtend => EvmCost::new(5, 1),

            BinaryInstKind::EvmExp => EvmCost::new(10, 1),

            BinaryInstKind::Uaddo
            | BinaryInstKind::Usubo
            | BinaryInstKind::EvmUdivo
            | BinaryInstKind::EvmUmodo => EvmCost::new(9, 4),

            BinaryInstKind::Saddo
            | BinaryInstKind::Ssubo
            | BinaryInstKind::Umulo
            | BinaryInstKind::Smulo
            | BinaryInstKind::EvmSdivo
            | BinaryInstKind::EvmSmodo => EvmCost::new(15, 8),

            BinaryInstKind::Uaddsat
            | BinaryInstKind::Saddsat
            | BinaryInstKind::Usubsat
            | BinaryInstKind::Ssubsat
            | BinaryInstKind::Umulsat
            | BinaryInstKind::Smulsat
            | BinaryInstKind::EvmUaddsat
            | BinaryInstKind::EvmSaddsat
            | BinaryInstKind::EvmUsubsat
            | BinaryInstKind::EvmSsubsat
            | BinaryInstKind::EvmUmulsat
            | BinaryInstKind::EvmSmulsat => EvmCost::new(15, 10),
        },
        InstClassKind::Cast(kind) => match kind {
            CastInstKind::Zext
            | CastInstKind::Bitcast
            | CastInstKind::IntToPtr
            | CastInstKind::PtrToInt => EvmCost::ZERO,
            // Conservative: never claim gas savings from folded truncs, but
            // count 1 byte in case a narrow mask is emitted.
            CastInstKind::Trunc | CastInstKind::TruncNuw => EvmCost::new(0, 1),
            CastInstKind::Sext => EvmCost::new(8, 3),
        },
        InstClassKind::Opaque => opaque_opcode_cost(func, inst),
    }
}

fn opaque_opcode_cost(func: &Function, inst: InstId) -> EvmCost {
    let dfg = &func.dfg;
    if dfg.is_call(inst) {
        let arg_count = dfg.inst(inst).collect_values().len() as u64;
        return EvmCost::new(25, 9 + arg_count);
    }
    if dfg.downcast::<&Mload>(inst).is_some()
        || dfg.downcast::<&Mstore>(inst).is_some()
        || dfg.downcast::<&EvmMstore8>(inst).is_some()
        || dfg.downcast::<&EvmCalldataLoad>(inst).is_some()
        || dfg.downcast::<&EvmMcopy>(inst).is_some()
        || dfg.downcast::<&ObjLoad>(inst).is_some()
        || dfg.downcast::<&ObjStore>(inst).is_some()
        || dfg.downcast::<&ObjProj>(inst).is_some()
        || dfg.downcast::<&ObjIndex>(inst).is_some()
        || dfg.downcast::<&Gep>(inst).is_some()
        || dfg.downcast::<&ExtractValue>(inst).is_some()
        || dfg.downcast::<&InsertValue>(inst).is_some()
        || dfg.downcast::<&ConstLoad>(inst).is_some()
        || dfg.downcast::<&ConstProj>(inst).is_some()
        || dfg.downcast::<&EnumGetTag>(inst).is_some()
        || dfg.downcast::<&EnumSetTag>(inst).is_some()
        || dfg.downcast::<&EnumProj>(inst).is_some()
        || dfg.downcast::<&EnumTag>(inst).is_some()
        || dfg.downcast::<&EnumIsVariant>(inst).is_some()
        || dfg.downcast::<&EnumExtract>(inst).is_some()
        || dfg.downcast::<&EnumWriteVariant>(inst).is_some()
        || dfg.downcast::<&EnumMake>(inst).is_some()
    {
        return EvmCost::new(3, 1);
    }
    if let Some(make) = dfg.downcast::<&AggMake>(inst) {
        return EvmCost::new(0, make.values().len() as u64);
    }
    if dfg.downcast::<&Select>(inst).is_some() {
        return EvmCost::new(12, 6);
    }
    if dfg.downcast::<&EvmKeccak256>(inst).is_some() {
        return EvmCost::new(30, 1);
    }
    if dfg.downcast::<&EvmKeccak256Words>(inst).is_some() {
        return EvmCost::new(40, 8);
    }
    if dfg.downcast::<&EvmAddMod>(inst).is_some() || dfg.downcast::<&EvmMulMod>(inst).is_some() {
        return EvmCost::new(8, 1);
    }
    if dfg.downcast::<&EvmExp>(inst).is_some() {
        return EvmCost::new(10, 1);
    }
    if dfg.downcast::<&EvmSignExtend>(inst).is_some() {
        return EvmCost::new(5, 1);
    }
    if dfg.downcast::<&EvmByte>(inst).is_some() {
        return EvmCost::new(3, 1);
    }
    if dfg.downcast::<&EvmRevertWord>(inst).is_some() {
        return EvmCost::new(15, 12);
    }
    if dfg.downcast::<&EvmReturn>(inst).is_some()
        || dfg.downcast::<&EvmRevert>(inst).is_some()
        || dfg.downcast::<&EvmStop>(inst).is_some()
        || dfg.downcast::<&EvmInvalid>(inst).is_some()
        || dfg.downcast::<&Unreachable>(inst).is_some()
        || dfg.downcast::<&Return>(inst).is_some()
    {
        return EvmCost::new(0, 1);
    }
    if dfg.downcast::<&EvmMalloc>(inst).is_some()
        || dfg.downcast::<&Alloca>(inst).is_some()
        || dfg.downcast::<&ObjAlloc>(inst).is_some()
        || dfg.downcast::<&MemAllocDynamic>(inst).is_some()
        || dfg.downcast::<&ObjMaterializeStack>(inst).is_some()
    {
        return EvmCost::new(6, 3);
    }
    if dfg.downcast::<&SymAddr>(inst).is_some()
        || dfg.downcast::<&SymSize>(inst).is_some()
        || dfg.downcast::<&GetFunctionPtr>(inst).is_some()
        || dfg.downcast::<&ConstRef>(inst).is_some()
    {
        return EvmCost::new(3, 3);
    }
    if dfg.downcast::<&BlackBox>(inst).is_some()
        || dfg.downcast::<&ObjFromPtr>(inst).is_some()
        || dfg.downcast::<&EnumAssertVariant>(inst).is_some()
        || dfg.downcast::<&EnumAssertVariantRef>(inst).is_some()
    {
        return EvmCost::ZERO;
    }
    if dfg.downcast::<&Memzero>(inst).is_some() || dfg.downcast::<&Memcopy>(inst).is_some() {
        return EvmCost::new(15, 10);
    }
    if dfg.downcast::<&Sha256Compress>(inst).is_some() {
        return EvmCost::new(200, 16);
    }
    // Remaining EVM environment/storage/call/log ops (non-foldable).
    EvmCost::new(100, 1)
}

/// Immediate materialization cost on EVM.
pub(crate) fn immediate_cost(imm: Immediate) -> EvmCost {
    let c = immediate_materialization_plan(imm).cost();
    EvmCost::new(u64::from(c.gas), u64::from(c.bytes))
}

/// Whether a cast instruction is a zero-cost EVM no-op whose operands do not
/// emit extra stack pushes/dups.
fn is_zero_cost_evm_cast(func: &Function, inst: InstId) -> bool {
    matches!(
        func.dfg.inst(inst).kind(),
        InstClassKind::Cast(
            CastInstKind::Zext
                | CastInstKind::Bitcast
                | CastInstKind::IntToPtr
                | CastInstKind::PtrToInt
        )
    )
}

/// Estimated total EVM cost (opcode + operands) of a non-phi, non-terminator
/// IR instruction, substituting constants from `const_vals` when provided.
pub fn ir_inst_cost(
    func: &Function,
    inst: InstId,
    const_vals: Option<&FxHashMap<ValueId, Immediate>>,
) -> EvmCost {
    if is_zero_cost_evm_cast(func, inst) {
        return EvmCost::ZERO;
    }
    let mut cost = opcode_cost(func, inst);
    // Do not charge operand bytes for `trunc` because its single operand is
    // already on the stack and lowering usually elides or masks it in place.
    let is_trunc = matches!(
        func.dfg.inst(inst).kind(),
        InstClassKind::Cast(CastInstKind::Trunc | CastInstKind::TruncNuw)
    );
    if is_trunc {
        return cost;
    }
    func.dfg.inst(inst).for_each_value(&mut |val| {
        let imm = const_vals
            .and_then(|map| map.get(&val).copied())
            .or_else(|| func.dfg.value_const_imm(val));
        if let Some(imm) = imm {
            cost = cost.saturating_add(immediate_cost(imm));
        } else {
            let dup_gas = if func.dfg.users_num(val) > 1 {
                STACK_DUP_GAS
            } else {
                0
            };
            cost = cost.saturating_add(EvmCost::new(dup_gas, STACK_OP_BYTES));
        }
    });
    cost
}

/// Estimated bytecode size of a terminator instruction in a block.
pub fn terminator_bytes(
    func: &Function,
    term: InstId,
    fallthrough_dest: Option<BlockId>,
    const_vals: Option<&FxHashMap<ValueId, Immediate>>,
) -> u64 {
    let Some(bi) = func.dfg.branch_info(term) else {
        return ir_inst_cost(func, term, const_vals).bytes;
    };
    match bi.branch_kind() {
        BranchKind::Jump(jump) => {
            if Some(*jump.dest()) == fallthrough_dest {
                0
            } else {
                JUMP_BYTES
            }
        }
        BranchKind::Br(br) => {
            let mut bytes = BR_BYTES;
            if Some(*br.nz_dest()) != fallthrough_dest && Some(*br.z_dest()) != fallthrough_dest {
                bytes += JUMP_BYTES;
            }
            bytes
        }
        BranchKind::BrTable(table) => {
            let mut bytes = 0u64;
            for &(key, _) in table.table() {
                let key_bytes = const_vals
                    .and_then(|m| m.get(&key).copied())
                    .or_else(|| func.dfg.value_const_imm(key))
                    .map_or(3, |imm| immediate_cost(imm).bytes);
                bytes += STACK_OP_BYTES + key_bytes + 1 + BR_BYTES;
            }
            if let Some(default) = *table.default()
                && Some(default) != fallthrough_dest
            {
                bytes += JUMP_BYTES;
            }
            bytes
        }
    }
}

/// Estimate total encoded EVM runtime bytecode size of `func` from its current IR.
pub fn estimate_function_bytes(func: &Function) -> usize {
    let Some(entry) = func.layout.entry_block() else {
        return 0;
    };
    let mut cfg = ControlFlowGraph::new();
    cfg.compute(func);
    let reachable = cfg.reachable_blocks();

    let blocks: Vec<BlockId> = func.layout.iter_block().filter(|&b| reachable[b]).collect();

    let mut total: u64 = 0;
    for (idx, &block) in blocks.iter().enumerate() {
        let next_block = blocks.get(idx + 1).copied();
        if block != entry
            && block_needs_jumpdest(func, &cfg, block, blocks.get(idx.wrapping_sub(1)).copied())
        {
            total += JUMPDEST_BYTES;
        }
        let term = func.layout.last_inst_of(block);
        for inst in func.layout.iter_inst(block) {
            if func.dfg.is_phi(inst) {
                continue;
            }
            if Some(inst) == term {
                total += terminator_bytes(func, inst, next_block, None);
            } else {
                total += ir_inst_cost(func, inst, None).bytes;
            }
        }
    }
    total as usize
}

fn block_needs_jumpdest(
    func: &Function,
    cfg: &ControlFlowGraph,
    block: BlockId,
    prev_block: Option<BlockId>,
) -> bool {
    let mut preds = cfg.preds_of(block);
    let Some(&first_pred) = preds.next() else {
        return false;
    };
    if preds.next().is_some() {
        return true;
    }
    if Some(first_pred) != prev_block {
        return true;
    }
    let Some(term) = func.layout.last_inst_of(first_pred) else {
        return true;
    };
    func.dfg
        .downcast::<&Jump>(term)
        .is_none_or(|jump| *jump.dest() != block)
}

/// Whether `block` terminates in a revert/trap/unreachable instruction.
pub(crate) fn is_trap_exit_block(func: &Function, block: BlockId) -> bool {
    let Some(term) = func.layout.last_inst_of(block) else {
        return false;
    };
    func.dfg.downcast::<&Unreachable>(term).is_some()
        || func.dfg.downcast::<&EvmRevert>(term).is_some()
        || func.dfg.downcast::<&EvmRevertWord>(term).is_some()
        || func.dfg.downcast::<&EvmInvalid>(term).is_some()
}

/// Computes blocks in `func` that can reach at least one non-trap exit block.
/// Returns `None` if the function has no non-trap exit blocks at all.
pub(crate) fn blocks_reaching_normal_exit(
    func: &Function,
    cfg: &ControlFlowGraph,
) -> Option<FxHashSet<BlockId>> {
    let reachable = cfg.reachable_blocks();
    let mut normal_exits = Vec::new();
    for block in func.layout.iter_block() {
        if !reachable[block] {
            continue;
        }
        if cfg.succs_of(block).next().is_none() && !is_trap_exit_block(func, block) {
            normal_exits.push(block);
        }
    }
    if normal_exits.is_empty() {
        return None;
    }
    let mut seen: FxHashSet<BlockId> = normal_exits.iter().copied().collect();
    let mut stack = normal_exits;
    while let Some(block) = stack.pop() {
        for &pred in cfg.preds_of(block) {
            if reachable[pred] && seen.insert(pred) {
                stack.push(pred);
            }
        }
    }
    Some(seen)
}

/// Estimates the base execution frequency (fixed-point, `FREQ_SCALE = 1.0`) of
/// reaching `header` within `func`, before enclosing-loop multipliers.
///
/// - Blocks that cannot reach any normal exit (revert-only error paths) get 0.
/// - Functions marked `FuncHints::COLD` are scaled down by 1/16.
/// - Dominating `br_table` dispatchers with `M > 1` distinct non-trap targets
///   (including a non-trap `default`) divide frequency by `M` when `header` is
///   dominated exclusively by one switch arm rather than a post-switch join.
pub(crate) fn base_block_freq_x1024(
    func: &Function,
    cfg: &ControlFlowGraph,
    domtree: &DomTree,
    normal_exit_blocks: Option<&FxHashSet<BlockId>>,
    header: BlockId,
    func_hints: FuncHints,
) -> u64 {
    if let Some(normal) = normal_exit_blocks
        && !normal.contains(&header)
    {
        return 0;
    }
    let mut freq = FREQ_SCALE;
    if func_hints.contains(FuncHints::COLD) {
        freq = (freq / 16).max(1);
    }

    // Walk strict dominators of `header` looking for multi-arm `br_table`
    // dispatchers (e.g. contract selector dispatch) where `header` lives inside
    // a single switch arm rather than after switch reconvergence.
    let mut prev = header;
    let mut cur = domtree.idom_of(header);
    while let Some(dom) = cur {
        if let Some(term) = func.layout.last_inst_of(dom)
            && let Some(bi) = func.dfg.branch_info(term)
            && let BranchKind::BrTable(table) = bi.branch_kind()
        {
            let mut targets: Vec<BlockId> = Vec::new();
            for &(_, dest) in table.table() {
                if !is_trap_exit_block(func, dest)
                    && normal_exit_blocks.is_none_or(|n| n.contains(&dest))
                    && !targets.contains(&dest)
                {
                    targets.push(dest);
                }
            }
            if let Some(default) = *table.default()
                && !is_trap_exit_block(func, default)
                && normal_exit_blocks.is_none_or(|n| n.contains(&default))
                && !targets.contains(&default)
            {
                targets.push(default);
            }
            if targets.len() > 1
                && targets.contains(&prev)
                && cfg
                    .preds_of(prev)
                    .all(|&pred| pred == dom || domtree.dominates(prev, pred))
            {
                freq = (freq / targets.len() as u64).max(1);
            }
        }
        prev = dom;
        cur = domtree.idom_of(dom);
    }
    freq
}

/// A runtime section in a module subject to EIP-170's 24,576-byte limit.
#[derive(Debug, Clone)]
pub struct RuntimeSectionInfo {
    pub name: String,
    pub funcs: Vec<FuncRef>,
    /// Static data bytes plus estimated bytecode of embedded non-runtime sections
    /// and embedded sections' static data.
    pub data_bytes: usize,
    /// Functions from other runtime sections embedded (directly or transitively)
    /// into this section, counted with multiplicity for EIP-170 budget tracking.
    pub embedded_funcs: Vec<FuncRef>,
}

/// Returns whether a section named `name` inside an object is a deployed
/// runtime section subject to EIP-170's 24,576-byte limit.
///
/// Sections named `"init"` are initcode (subject to EIP-3860's 49,152-byte
/// limit, not EIP-170), even when embedded by a factory contract.
pub fn is_runtime_section_name(
    name: &str,
    has_init_section: bool,
    is_embedded_by_another: bool,
) -> bool {
    name != "init" && (name == "runtime" || is_embedded_by_another || has_init_section)
}

/// Collects all `(object_name, section_name)` pairs referenced by any
/// `Directive::Embed` in `module.objects`.
pub(crate) fn collect_embedded_sections(module: &Module) -> FxHashSet<(String, String)> {
    let mut embedded_sections: FxHashSet<(String, String)> = FxHashSet::default();
    for (obj_name, object) in &module.objects {
        for section in &object.sections {
            for directive in &section.directives {
                if let Directive::Embed(embed) = directive {
                    match &embed.source {
                        SectionRef::Local(sec) => {
                            embedded_sections.insert((obj_name.clone(), sec.0.to_string()));
                        }
                        SectionRef::External { object, section } => {
                            embedded_sections.insert((object.0.to_string(), section.0.to_string()));
                        }
                    }
                }
            }
        }
    }
    embedded_sections
}

struct SectionDirectInfo {
    is_runtime: bool,
    funcs: Vec<FuncRef>,
    data_bytes: usize,
    embeds: Vec<(String, String)>,
}

fn accumulate_embedded_section(
    target_key: &(String, String),
    direct_sections: &FxHashMap<(String, String), SectionDirectInfo>,
    func_bytes_cache: &mut FxHashMap<FuncRef, usize>,
    module: &Module,
    visiting: &mut FxHashSet<(String, String)>,
    data_bytes: &mut usize,
    embedded_funcs: &mut Vec<FuncRef>,
) {
    if !visiting.insert(target_key.clone()) {
        return;
    }
    if let Some(target) = direct_sections.get(target_key) {
        *data_bytes = data_bytes.saturating_add(target.data_bytes);
        if target.is_runtime {
            embedded_funcs.extend(target.funcs.iter().copied());
        } else {
            for &func_ref in &target.funcs {
                let bytes = *func_bytes_cache
                    .entry(func_ref)
                    .or_insert_with(|| module.func_store.view(func_ref, estimate_function_bytes));
                *data_bytes = data_bytes.saturating_add(bytes);
            }
        }
        for sub_embed in &target.embeds {
            accumulate_embedded_section(
                sub_embed,
                direct_sections,
                func_bytes_cache,
                module,
                visiting,
                data_bytes,
                embedded_funcs,
            );
        }
    }
    visiting.remove(target_key);
}

/// Collects all runtime sections in `module` along with their reachable
/// functions, static data byte counts, and embedded section budgets.
///
/// If `module` declares no `object` directives (for example standalone IR
/// tests), each defined function forms its own synthetic section so budget
/// accounting still applies uniformly.
pub fn collect_runtime_sections(module: &Module) -> Vec<RuntimeSectionInfo> {
    if module.objects.is_empty() {
        let mut funcs = module.funcs();
        funcs.sort_unstable();
        return funcs
            .into_iter()
            .map(|func| RuntimeSectionInfo {
                name: module.ctx.func_sig(func, |sig| sig.name().to_string()),
                funcs: vec![func],
                data_bytes: 0,
                embedded_funcs: Vec::new(),
            })
            .collect();
    }

    let embedded_sections = collect_embedded_sections(module);

    let mut obj_names: Vec<_> = module.objects.keys().cloned().collect();
    obj_names.sort();

    let mut ordered_keys: Vec<(String, String)> = Vec::new();
    let mut direct_sections: FxHashMap<(String, String), SectionDirectInfo> = FxHashMap::default();

    for obj_name in &obj_names {
        let object = &module.objects[obj_name];
        let has_init = object.sections.iter().any(|s| s.name.0.as_str() == "init");
        for section in &object.sections {
            let sec_name = section.name.0.to_string();
            let key = (obj_name.clone(), sec_name.clone());
            let is_embedded = embedded_sections.contains(&key);
            let is_runtime = is_runtime_section_name(sec_name.as_str(), has_init, is_embedded);

            let mut entry: Option<FuncRef> = None;
            let mut includes: Vec<FuncRef> = Vec::new();
            let mut data_gvs: Vec<GlobalVariableRef> = Vec::new();
            let mut embeds: Vec<(String, String)> = Vec::new();
            for directive in &section.directives {
                match directive {
                    Directive::Entry(f) => entry = Some(*f),
                    Directive::Include(f) => includes.push(*f),
                    Directive::Data(gv) => data_gvs.push(*gv),
                    Directive::Embed(embed) => match &embed.source {
                        SectionRef::Local(sec) => {
                            embeds.push((obj_name.clone(), sec.0.to_string()));
                        }
                        SectionRef::External { object, section } => {
                            embeds.push((object.0.to_string(), section.0.to_string()));
                        }
                    },
                }
            }
            let Some(entry) = entry else {
                continue;
            };
            data_gvs.sort_unstable();
            data_gvs.dedup();
            let membership = build_section_membership(module, entry, &includes, &data_gvs);
            let mut funcs: Vec<FuncRef> = membership.funcs.into_iter().collect();
            funcs.sort_unstable();
            let mut data_bytes = 0usize;
            for gv in membership.globals {
                if let Ok(bytes) = encode_gv_initializer_to_bytes(&module.ctx, gv) {
                    data_bytes = data_bytes.saturating_add(bytes.len());
                }
            }
            ordered_keys.push(key.clone());
            direct_sections.insert(
                key,
                SectionDirectInfo {
                    is_runtime,
                    funcs,
                    data_bytes,
                    embeds,
                },
            );
        }
    }

    let mut sections = Vec::new();
    let mut func_bytes_cache: FxHashMap<FuncRef, usize> = FxHashMap::default();
    for key in ordered_keys {
        let info = &direct_sections[&key];
        if !info.is_runtime {
            continue;
        }
        let mut data_bytes = info.data_bytes;
        let mut embedded_funcs = Vec::new();
        let mut visiting = FxHashSet::default();
        visiting.insert(key.clone());
        for embed_target in &info.embeds {
            accumulate_embedded_section(
                embed_target,
                &direct_sections,
                &mut func_bytes_cache,
                module,
                &mut visiting,
                &mut data_bytes,
                &mut embedded_funcs,
            );
        }
        sections.push(RuntimeSectionInfo {
            name: format!("{}.{}", key.0, key.1),
            funcs: info.funcs.clone(),
            data_bytes,
            embedded_funcs,
        });
    }

    sections
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn payoff_threshold_matches_economic_formula() {
        // 10 bytes added -> 2,000 deploy gas; 50 gas saved per run -> breakeven at 41 runs
        assert_eq!(breakeven_runs(50, 10), Some(41));
        assert!(!pays_at_runs(50, 10, 40));
        assert!(pays_at_runs(50, 10, 41));

        // 100 bytes added -> 20,000 deploy gas; 100 gas saved -> breakeven at 201 runs
        assert_eq!(breakeven_runs(100, 100), Some(201));
        assert!(!pays_at_runs(100, 100, 200));
        assert!(pays_at_runs(100, 100, 201));

        // Shrinking code pays even at runs = 0
        assert!(pays_at_runs(0, -1, 0));
        assert!(pays_at_runs(10, -5, 1));
        assert_eq!(breakeven_runs(10, -5), Some(0));

        // Zero growth with positive savings pays at runs >= 1, not runs = 0
        assert!(!pays_at_runs(10, 0, 0));
        assert!(pays_at_runs(10, 0, 1));
        assert_eq!(breakeven_runs(10, 0), Some(1));

        // Size-saving transform costing 12 gas to save 10 bytes pays up to 166 runs
        assert!(pays_at_runs(-12, -10, 166));
        assert!(!pays_at_runs(-12, -10, 167));

        // Positive growth with zero or negative gas saved never pays
        assert!(!pays_at_runs(0, 1, u64::MAX));
        assert!(!pays_at_runs(-10, 1, u64::MAX));
        assert_eq!(breakeven_runs(0, 1), None);
        assert_eq!(breakeven_runs(-10, 1), None);
    }

    #[test]
    fn runtime_section_classification_excludes_embedded_init_and_counts_embeds() {
        assert!(!is_runtime_section_name("init", true, false));
        assert!(!is_runtime_section_name("init", true, true));
        assert!(!is_runtime_section_name("init", false, true));
        assert!(is_runtime_section_name("runtime", false, false));
        assert!(is_runtime_section_name("code", false, true));
        assert!(is_runtime_section_name("code", true, false));
        assert!(!is_runtime_section_name("code", false, false));

        let src = r#"
target = "evm-ethereum-osaka"

func public %child_rt() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    mstore 0.i256 v0 i256;
    evm_return 0.i256 32.i256;
}

func public %child_init() {
block0:
    v0.i256 = sym_addr &rt;
    v1.i256 = sym_size &rt;
    mstore 0.i256 v0 i256;
    mstore 32.i256 v1 i256;
    evm_return 0.i256 64.i256;
}

func public %factory_rt() {
block0:
    v0.i256 = sym_addr &child;
    v1.i256 = sym_size &child;
    mstore 0.i256 v0 i256;
    mstore 32.i256 v1 i256;
    evm_return 0.i256 64.i256;
}

object @Child {
  section init {
    entry %child_init;
    embed .runtime as &rt;
  }
  section runtime {
    entry %child_rt;
  }
}

object @Factory {
  section runtime {
    entry %factory_rt;
    embed @Child.init as &child;
  }
}
"#;
        let module = sonatina_parser::parse_module(src).unwrap().module;
        let sections = collect_runtime_sections(&module);
        let names: Vec<&str> = sections.iter().map(|s| s.name.as_str()).collect();
        assert_eq!(names, vec!["Child.runtime", "Factory.runtime"]);

        let child_init_func = module
            .funcs()
            .into_iter()
            .find(|&f| module.ctx.func_sig(f, |s| s.name() == "child_init"))
            .unwrap();
        let child_rt_func = module
            .funcs()
            .into_iter()
            .find(|&f| module.ctx.func_sig(f, |s| s.name() == "child_rt"))
            .unwrap();
        let child_init_bytes = module
            .func_store
            .view(child_init_func, estimate_function_bytes);
        assert!(child_init_bytes > 0);

        let factory = sections
            .iter()
            .find(|s| s.name == "Factory.runtime")
            .unwrap();
        assert!(
            factory.data_bytes >= child_init_bytes,
            "Factory.runtime must count embedded Child.init bytes ({} < {child_init_bytes})",
            factory.data_bytes
        );
        assert_eq!(factory.embedded_funcs, vec![child_rt_func]);
    }

    #[test]
    fn base_block_freq_handles_arms_reconverged_joins_defaults_and_duplicates() {
        let eval_freq = |src: &str, block_idx: u32| -> u64 {
            let module = sonatina_parser::parse_module(src).unwrap().module;
            let f = module.funcs()[0];
            module.func_store.view(f, |func| {
                let mut cfg = ControlFlowGraph::new();
                let mut domtree = DomTree::new();
                cfg.compute(func);
                domtree.compute(&cfg);
                let normal = blocks_reaching_normal_exit(func, &cfg);
                let target = func
                    .layout
                    .iter_block()
                    .find(|b| b.0 == block_idx)
                    .expect("target block");
                base_block_freq_x1024(
                    func,
                    &cfg,
                    &domtree,
                    normal.as_ref(),
                    target,
                    FuncHints::empty(),
                )
            })
        };

        // 1. Loop after a reconverged br_table keeps full frequency (1024).
        let post_join = r#"
target = "evm-ethereum-osaka"

func public %f(v0.i256) -> i256 {
block0:
    br_table v0 block3 (0.i256 block1) (1.i256 block2);
block1:
    jump block4;
block2:
    jump block4;
block3:
    evm_revert 0.i256 0.i256;
block4:
    v1.i256 = phi (1.i256 block1) (2.i256 block2);
    jump block5;
block5:
    v2.i256 = phi (0.i256 block4) (v3 block5);
    v3.i256 = add v2 1.i256;
    v4.i1 = lt v3 4.i256;
    br v4 block5 block6;
block6:
    v5.i256 = add v1 v3;
    return v5;
}
"#;
        assert_eq!(eval_freq(post_join, 5), FREQ_SCALE);

        // 2. Reconverged join that is ALSO the br_table default keeps full frequency (1024).
        let default_join = r#"
target = "evm-ethereum-osaka"

func public %f(v0.i256) -> i256 {
block0:
    br_table v0 block3 (0.i256 block1) (1.i256 block2);
block1:
    jump block3;
block2:
    jump block3;
block3:
    v1.i256 = phi (0.i256 block0) (1.i256 block1) (2.i256 block2);
    jump block4;
block4:
    v2.i256 = phi (0.i256 block3) (v3 block4);
    v3.i256 = add v2 1.i256;
    v4.i1 = lt v3 4.i256;
    br v4 block4 block5;
block5:
    v5.i256 = add v1 v3;
    return v5;
}
"#;
        assert_eq!(eval_freq(default_join, 4), FREQ_SCALE);

        // 3. Loop inside one arm of a br_table with duplicate arms and non-trap default:
        //    distinct non-trap targets = {block1, block2, block3} -> 3 arms -> 1024 / 3 = 341.
        let in_arm = r#"
target = "evm-ethereum-osaka"

func public %f(v0.i256) -> i256 {
block0:
    br_table v0 block3 (0.i256 block1) (1.i256 block1) (2.i256 block2);
block1:
    jump block4;
block4:
    v2.i256 = phi (0.i256 block1) (v3 block4);
    v3.i256 = add v2 1.i256;
    v4.i1 = lt v3 4.i256;
    br v4 block4 block5;
block5:
    return v3;
block2:
    return 10.i256;
block3:
    return 20.i256;
}
"#;
        assert_eq!(eval_freq(in_arm, 4), FREQ_SCALE / 3);
    }
}
