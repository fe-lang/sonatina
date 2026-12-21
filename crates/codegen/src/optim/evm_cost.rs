//! IR-level EVM gas/size estimation and interprocedural execution frequency
//! analysis for [`EvmCostPolicy`]-driven optimization.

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
    analysis::func_behavior,
    domtree::DomTree,
    isa::evm::{
        ABS16_DISPATCH_BYTES, COLD_FUNC_RUNS_DIVISOR, DenseJumpTableMode, RunsTarget,
        dense_jump_table_for_mode, immediate_materialization_plan_for_runs,
        is_runtime_section_name,
    },
    loop_analysis::LoopTree,
    machinst::lower::build_section_membership,
    object::data::encode_gv_initializer_to_bytes,
};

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
            // Float instructions are absent from the EVM instruction set.
            UnaryInstKind::Fneg | UnaryInstKind::Fsqrt => EvmCost::ZERO,
            UnaryInstKind::Not | UnaryInstKind::IsZero => EvmCost::new(3, 1),
            UnaryInstKind::Neg => EvmCost::new(5, 2),
            UnaryInstKind::Clz => EvmCost::new(5, 1),
            UnaryInstKind::Snego => EvmCost::new(9, 4),
            UnaryInstKind::Bswap | UnaryInstKind::Ctz => EvmCost::new(30, 20),
        },
        InstClassKind::Binary(kind) => match kind {
            BinaryInstKind::Fadd
            | BinaryInstKind::Fsub
            | BinaryInstKind::Fmul
            | BinaryInstKind::Fdiv
            | BinaryInstKind::Feq
            | BinaryInstKind::Flt
            | BinaryInstKind::Fle => EvmCost::ZERO,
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

/// Immediate materialization cost on EVM under `runs_target`.
pub(crate) fn immediate_cost(imm: Immediate, runs_target: RunsTarget) -> EvmCost {
    let c = immediate_materialization_plan_for_runs(imm, runs_target).cost();
    EvmCost::new(u64::from(c.gas), u64::from(c.bytes))
}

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
    runs_target: RunsTarget,
) -> EvmCost {
    if is_zero_cost_evm_cast(func, inst) {
        return EvmCost::ZERO;
    }
    let mut cost = opcode_cost(func, inst);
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
            cost = cost.saturating_add(immediate_cost(imm, runs_target));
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
    runs_target: RunsTarget,
) -> u64 {
    let Some(bi) = func.dfg.branch_info(term) else {
        return ir_inst_cost(func, term, const_vals, runs_target).bytes;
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
            // The compact subset uses a single packed dispatch in both speed
            // and size builds. Recharging a comparison per key after each
            // unroll can exhaust the section budget on tables already built.
            // Keep the full Abs16 price even if layout later compresses it.
            if func.ctx().triple.architecture == sonatina_triple::Architecture::Evm
                && dense_jump_table_for_mode(func, term, DenseJumpTableMode::Compact).is_some()
            {
                return ABS16_DISPATCH_BYTES;
            }
            let mut bytes = 0u64;
            for &(key, _) in table.table() {
                let key_bytes = const_vals
                    .and_then(|m| m.get(&key).copied())
                    .or_else(|| func.dfg.value_const_imm(key))
                    .map_or(3, |imm| immediate_cost(imm, runs_target).bytes);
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
pub fn estimate_function_bytes(func: &Function, runs_target: RunsTarget) -> usize {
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
                total += terminator_bytes(func, inst, next_block, None, runs_target);
            } else {
                total += ir_inst_cost(func, inst, None, runs_target).bytes;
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

/// Whether `block` terminates in a revert/trap/unreachable instruction without
/// first invoking a committing non-returning helper (or invokes a non-committing
/// non-returning helper such as a revert helper).
pub(crate) fn is_trap_exit_block(func: &Function, block: BlockId) -> bool {
    for inst in func.layout.iter_inst(block) {
        if let Some(call) = func.dfg.call_info(inst) {
            let effects = func.ctx().func_effects(call.callee());
            if effects.noreturn {
                return !effects.may_commit_visible_writes;
            }
        }
        if func.dfg.is_terminator(inst) {
            break;
        }
    }
    let Some(term) = func.layout.last_inst_of(block) else {
        return false;
    };
    func.dfg.downcast::<&Unreachable>(term).is_some()
        || func.dfg.downcast::<&EvmRevert>(term).is_some()
        || func.dfg.downcast::<&EvmRevertWord>(term).is_some()
        || func.dfg.downcast::<&EvmInvalid>(term).is_some()
}

/// Computes blocks in `func` that can reach at least one normal/committing exit
/// (including blocks that terminate through a committing `noreturn` helper such
/// as one ending in `evm_return` or `evm_stop`).
///
/// Wholly reverting/trapping functions (for example `noinline` revert helpers)
/// have no committing exits and return an empty set so every block inside them
/// receives zero normal-execution frequency.
pub(crate) fn blocks_reaching_normal_exit(
    func: &Function,
    cfg: &ControlFlowGraph,
) -> FxHashSet<BlockId> {
    func_behavior::blocks_that_may_reach_commit(func, cfg, |func_ref| {
        func.ctx().func_effects(func_ref)
    })
}

/// Estimates the base execution frequency (fixed-point, `FREQ_SCALE = 1.0`) of
/// reaching `block` within `func`, scaled by the caller-propagated
/// `func_entry_freq_x1024`.
///
/// - Blocks that cannot reach any normal exit (including all blocks of wholly
///   reverting helpers) get 0.
/// - Dominating `br_table` dispatchers with `M > 1` distinct non-trap targets
///   divide frequency by `M` when `block` lives exclusively inside one arm.
///
/// Note: `FuncHints::COLD` attenuation is applied once to `func_entry_freq_x1024`
/// (in [`FuncFreqMap::compute`]), not here, so cold functions and their callees
/// are scaled by `COLD_FUNC_RUNS_DIVISOR` (16×) rather than `256×`.
pub(crate) fn base_block_freq_x1024(
    func: &Function,
    cfg: &ControlFlowGraph,
    domtree: &DomTree,
    normal_exit_blocks: &FxHashSet<BlockId>,
    block: BlockId,
    func_entry_freq_x1024: u64,
) -> u64 {
    if func_entry_freq_x1024 == 0 || !normal_exit_blocks.contains(&block) {
        return 0;
    }
    let mut freq = func_entry_freq_x1024;

    // Walk strict dominators of `block` looking for multi-arm `br_table`
    // dispatchers where `block` lives inside a single switch arm rather than
    // after switch reconvergence.
    let mut prev = block;
    let mut cur = domtree.idom_of(block);
    while let Some(dom) = cur {
        if let Some(term) = func.layout.last_inst_of(dom)
            && let Some(bi) = func.dfg.branch_info(term)
            && let BranchKind::BrTable(table) = bi.branch_kind()
        {
            let mut targets: Vec<BlockId> = Vec::new();
            for &(_, dest) in table.table() {
                if !is_trap_exit_block(func, dest)
                    && normal_exit_blocks.contains(&dest)
                    && !targets.contains(&dest)
                {
                    targets.push(dest);
                }
            }
            if let Some(default) = *table.default()
                && !is_trap_exit_block(func, default)
                && normal_exit_blocks.contains(&default)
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

fn call_graph_sccs_topological(n: usize, outgoing: &[Vec<(usize, u64)>]) -> Vec<Vec<usize>> {
    let mut index = 0usize;
    let mut indices = vec![usize::MAX; n];
    let mut lowlink = vec![0usize; n];
    let mut on_stack = vec![false; n];
    let mut tarjan_stack = Vec::new();
    let mut sccs = Vec::new();
    let mut call_stack: Vec<(usize, usize)> = Vec::new();

    for start in 0..n {
        if indices[start] != usize::MAX {
            continue;
        }
        indices[start] = index;
        lowlink[start] = index;
        index += 1;
        tarjan_stack.push(start);
        on_stack[start] = true;
        call_stack.push((start, 0));

        while let Some((v, edge_idx)) = call_stack.last_mut() {
            let v = *v;
            if *edge_idx < outgoing[v].len() {
                let w = outgoing[v][*edge_idx].0;
                *edge_idx += 1;
                if w == v {
                    continue;
                }
                if indices[w] == usize::MAX {
                    indices[w] = index;
                    lowlink[w] = index;
                    index += 1;
                    tarjan_stack.push(w);
                    on_stack[w] = true;
                    call_stack.push((w, 0));
                } else if on_stack[w] {
                    lowlink[v] = lowlink[v].min(indices[w]);
                }
            } else {
                call_stack.pop();
                if let Some(&(parent, _)) = call_stack.last() {
                    lowlink[parent] = lowlink[parent].min(lowlink[v]);
                }
                if lowlink[v] == indices[v] {
                    let mut scc = Vec::new();
                    while let Some(w) = tarjan_stack.pop() {
                        on_stack[w] = false;
                        scc.push(w);
                        if w == v {
                            break;
                        }
                    }
                    sccs.push(scc);
                }
            }
        }
    }

    // Tarjan emits SCCs in reverse topological order (callees before callers).
    // Reverse so callers are finalized before their callees.
    sccs.reverse();
    sccs
}

/// Interprocedural execution-frequency summary per function (scaled by
/// `FREQ_SCALE = 1024`), propagated top-down across the call graph from runtime
/// section entry points.
#[derive(Debug, Default, Clone)]
pub(crate) struct FuncFreqMap {
    freqs: FxHashMap<FuncRef, u64>,
}

impl FuncFreqMap {
    pub(crate) fn get(&self, func: FuncRef) -> u64 {
        self.freqs.get(&func).copied().unwrap_or(FREQ_SCALE)
    }

    pub(crate) fn compute(module: &Module, sections: &[RuntimeSectionInfo]) -> Self {
        func_behavior::analyze_module(module);
        let mut all_funcs: Vec<FuncRef> = Vec::new();
        let mut func_set: FxHashSet<FuncRef> = FxHashSet::default();
        let mut root_counts: FxHashMap<FuncRef, u64> = FxHashMap::default();

        for sec in sections {
            for &root in &sec.roots {
                *root_counts.entry(root).or_insert(0) += 1;
            }
            for &f in &sec.funcs {
                if func_set.insert(f) {
                    all_funcs.push(f);
                }
            }
        }
        all_funcs.sort_unstable();
        let n = all_funcs.len();
        let func_to_idx: FxHashMap<FuncRef, usize> =
            all_funcs.iter().enumerate().map(|(i, &f)| (f, i)).collect();

        // Collect weighted call edges (caller -> callee, weight_x1024 relative to caller entry).
        let mut outgoing: Vec<Vec<(usize, u64)>> = vec![Vec::new(); n];
        let mut incoming: Vec<Vec<(usize, u64)>> = vec![Vec::new(); n];
        let mut has_any_caller = vec![false; n];
        let mut has_normal_exit = vec![false; n];
        let mut is_cold = vec![false; n];
        let max_freq = FREQ_SCALE.saturating_mul(MAX_FREQ_MULTIPLIER);

        for (caller_idx, &caller) in all_funcs.iter().enumerate() {
            is_cold[caller_idx] = module.ctx.func_hints(caller).contains(FuncHints::COLD);
            let (normal_non_empty, edges, raw_callees) = module.func_store.view(caller, |func| {
                if func.layout.entry_block().is_none() {
                    return (false, Vec::new(), Vec::new());
                }
                let mut raw_callees: Vec<usize> = Vec::new();
                for block in func.layout.iter_block() {
                    for inst in func.layout.iter_inst(block) {
                        if let Some(call) = func.dfg.call_info(inst)
                            && let Some(&callee_idx) = func_to_idx.get(&call.callee())
                            && callee_idx != caller_idx
                        {
                            raw_callees.push(callee_idx);
                        }
                    }
                }
                let mut cfg = ControlFlowGraph::new();
                let mut domtree = DomTree::new();
                let mut lpt = LoopTree::new();
                cfg.compute(func);
                domtree.compute(&cfg);
                lpt.compute(&cfg, &domtree);
                let normal_exits = blocks_reaching_normal_exit(func, &cfg);
                if normal_exits.is_empty() {
                    return (false, Vec::new(), raw_callees);
                }

                let mut edges: Vec<(usize, u64)> = Vec::new();
                for block in func.layout.iter_block() {
                    if !normal_exits.contains(&block) {
                        continue;
                    }
                    let mut block_w = base_block_freq_x1024(
                        func,
                        &cfg,
                        &domtree,
                        &normal_exits,
                        block,
                        FREQ_SCALE,
                    );
                    if block_w == 0 {
                        continue;
                    }
                    // Account for enclosing loops around callsites.
                    let mut lp = lpt.loop_of_block(block);
                    while let Some(cur_lp) = lp {
                        block_w = block_w
                            .saturating_mul(DYNAMIC_ENCLOSING_LOOP_TRIPS)
                            .min(max_freq);
                        lp = lpt.parent_loop(cur_lp);
                    }

                    for inst in func.layout.iter_inst(block) {
                        if let Some(call) = func.dfg.call_info(inst) {
                            let callee = call.callee();
                            if let Some(&callee_idx) = func_to_idx.get(&callee) {
                                edges.push((callee_idx, block_w));
                            }
                            if func.ctx().func_effects(callee).noreturn {
                                break;
                            }
                        }
                    }
                }
                (true, edges, raw_callees)
            });

            has_normal_exit[caller_idx] = normal_non_empty;
            for callee_idx in raw_callees {
                has_any_caller[callee_idx] = true;
            }
            for &(callee_idx, weight) in &edges {
                if callee_idx != caller_idx {
                    incoming[callee_idx].push((caller_idx, weight));
                }
            }
            outgoing[caller_idx] = edges;
        }

        let root_seed: Vec<u64> = all_funcs
            .iter()
            .enumerate()
            .map(|(i, &f)| {
                let count = root_counts.get(&f).copied().unwrap_or(0);
                if count > 0 {
                    FREQ_SCALE.saturating_mul(count).min(max_freq)
                } else if root_counts.is_empty() && !has_any_caller[i] {
                    FREQ_SCALE
                } else {
                    0
                }
            })
            .collect();

        // Propagate in topological order over call-graph SCCs so DAGs of any
        // depth are solved exactly in one pass, while mutually recursive SCCs
        // are dampened safely in bounded local iterations.
        let sccs = call_graph_sccs_topological(n, &outgoing);
        let mut scc_id = vec![0usize; n];
        for (id, scc) in sccs.iter().enumerate() {
            for &u in scc {
                scc_id[u] = id;
            }
        }

        let finalize_freq = |u: usize, raw: u64| -> u64 {
            if !has_normal_exit[u] || raw == 0 {
                return 0;
            }
            let clamped = raw.min(max_freq);
            if is_cold[u] {
                (clamped / COLD_FUNC_RUNS_DIVISOR).max(1)
            } else {
                clamped
            }
        };

        let mut freqs = vec![0u64; n];
        for (cur_scc_id, scc) in sccs.iter().enumerate() {
            if scc.len() == 1 {
                let u = scc[0];
                let mut raw = root_seed[u];
                for &(caller_idx, weight) in &incoming[u] {
                    let caller_f = freqs[caller_idx];
                    if caller_f == 0 {
                        continue;
                    }
                    let contrib = ((u128::from(caller_f) * u128::from(weight))
                        / u128::from(FREQ_SCALE))
                    .min(u128::from(max_freq)) as u64;
                    raw = raw.saturating_add(contrib).min(max_freq);
                }
                freqs[u] = finalize_freq(u, raw);
            } else {
                let ext_base: Vec<u64> = scc
                    .iter()
                    .map(|&u| {
                        let mut raw = root_seed[u];
                        for &(caller_idx, weight) in &incoming[u] {
                            if scc_id[caller_idx] == cur_scc_id {
                                continue;
                            }
                            let caller_f = freqs[caller_idx];
                            if caller_f == 0 {
                                continue;
                            }
                            let contrib = ((u128::from(caller_f) * u128::from(weight))
                                / u128::from(FREQ_SCALE))
                            .min(u128::from(max_freq))
                                as u64;
                            raw = raw.saturating_add(contrib).min(max_freq);
                        }
                        raw
                    })
                    .collect();

                for (pos, &u) in scc.iter().enumerate() {
                    freqs[u] = finalize_freq(u, ext_base[pos]);
                }
                for _ in 0..8 {
                    let mut next = Vec::with_capacity(scc.len());
                    for (pos, &u) in scc.iter().enumerate() {
                        let mut raw = ext_base[pos];
                        for &(caller_idx, weight) in &incoming[u] {
                            if scc_id[caller_idx] != cur_scc_id {
                                continue;
                            }
                            let caller_f = freqs[caller_idx];
                            if caller_f == 0 {
                                continue;
                            }
                            let contrib = ((u128::from(caller_f) * u128::from(weight))
                                / u128::from(FREQ_SCALE))
                            .min(u128::from(max_freq))
                                as u64;
                            raw = raw.saturating_add(contrib).min(max_freq);
                        }
                        next.push(finalize_freq(u, raw));
                    }
                    let mut changed = false;
                    for (pos, &u) in scc.iter().enumerate() {
                        if freqs[u] != next[pos] {
                            freqs[u] = next[pos];
                            changed = true;
                        }
                    }
                    if !changed {
                        break;
                    }
                }
            }
        }

        let freqs_map = all_funcs
            .into_iter()
            .enumerate()
            .map(|(i, f)| (f, freqs[i]))
            .collect();
        Self { freqs: freqs_map }
    }
}

/// A runtime section in a module subject to EIP-170's 24,576-byte limit.
#[derive(Debug, Clone)]
pub struct RuntimeSectionInfo {
    pub name: String,
    pub roots: Vec<FuncRef>,
    pub funcs: Vec<FuncRef>,
    /// Static data bytes plus estimated bytecode of embedded non-runtime sections
    /// and embedded sections' static data.
    pub data_bytes: usize,
    /// Functions from other runtime sections embedded (directly or transitively)
    /// into this section, counted with multiplicity for EIP-170 budget tracking.
    pub embedded_funcs: Vec<FuncRef>,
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
    roots: Vec<FuncRef>,
    funcs: Vec<FuncRef>,
    data_bytes: usize,
    embeds: Vec<(String, String)>,
}

fn accumulate_embedded_section(
    target_key: &(String, String),
    direct_sections: &FxHashMap<(String, String), SectionDirectInfo>,
    visiting: &mut FxHashSet<(String, String)>,
    data_bytes: &mut usize,
    embedded_funcs: &mut Vec<FuncRef>,
) {
    if !visiting.insert(target_key.clone()) {
        return;
    }
    if let Some(target) = direct_sections.get(target_key) {
        *data_bytes = data_bytes.saturating_add(target.data_bytes);
        // Keep all embedded section functions (including embedded initcode) in
        // `embedded_funcs` so shared helpers remain in live size and
        // multiplicity accounting if a runtime section later unrolls them.
        embedded_funcs.extend(target.funcs.iter().copied());
        for sub_embed in &target.embeds {
            accumulate_embedded_section(
                sub_embed,
                direct_sections,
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
/// tests), all defined functions form a single synthetic section so call-graph
/// frequency propagation and budget accounting still apply uniformly.
pub fn collect_runtime_sections(module: &Module) -> Vec<RuntimeSectionInfo> {
    if module.objects.is_empty() {
        let mut funcs = module.funcs();
        funcs.sort_unstable();
        if funcs.is_empty() {
            return Vec::new();
        }
        return vec![RuntimeSectionInfo {
            name: "<module>".to_string(),
            roots: Vec::new(),
            funcs,
            data_bytes: 0,
            embedded_funcs: Vec::new(),
        }];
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
            let mut trailer: Option<GlobalVariableRef> = None;
            for directive in &section.directives {
                match directive {
                    Directive::Entry(f) => entry = Some(*f),
                    Directive::Include(f) => includes.push(*f),
                    Directive::Data(gv) => data_gvs.push(*gv),
                    Directive::Trailer(gv) => trailer = Some(*gv),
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
            let mut roots = Vec::with_capacity(1 + includes.len());
            roots.push(entry);
            roots.extend(includes.iter().copied());
            roots.sort_unstable();
            roots.dedup();
            let mut data_bytes = 0usize;
            // The trailer's bytes end the section, but code doesn't reach them.
            for gv in membership.globals.into_iter().chain(trailer) {
                if let Ok(bytes) = encode_gv_initializer_to_bytes(&module.ctx, gv) {
                    data_bytes = data_bytes.saturating_add(bytes.len());
                }
            }
            ordered_keys.push(key.clone());
            direct_sections.insert(
                key,
                SectionDirectInfo {
                    is_runtime,
                    roots,
                    funcs,
                    data_bytes,
                    embeds,
                },
            );
        }
    }

    let mut sections = Vec::new();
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
                &mut visiting,
                &mut data_bytes,
                &mut embedded_funcs,
            );
        }
        sections.push(RuntimeSectionInfo {
            name: format!("{}.{}", key.0, key.1),
            roots: info.roots.clone(),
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
    fn only_compact_tables_get_the_packed_dispatch_estimate() {
        let estimate = |mask, count| {
            let keys = (0..count)
                .map(|i| format!(" ({i}.i256 block1)"))
                .collect::<String>();
            let module = crate::test_support::parse_test_module(&format!(
                r#"
target = "evm-ethereum-osaka"
func public %f(v0.i256) -> i256 {{
block0:
    v1.i256 = and v0 {mask}.i256;
    br_table v1 block2{keys};
block1:
    return 1.i256;
block2:
    return 2.i256;
}}
"#
            ));
            let f = crate::test_support::lookup_func(&module, "f");
            module.func_store.view(f, |func| {
                let term = func
                    .layout
                    .last_inst_of(func.layout.entry_block().unwrap())
                    .unwrap();
                terminator_bytes(func, term, None, None, RunsTarget::Finite(200))
            })
        };
        assert_eq!(estimate(15, 8), ABS16_DISPATCH_BYTES);
        assert!(estimate(15, 7) > ABS16_DISPATCH_BYTES);
        assert!(estimate(31, 8) > ABS16_DISPATCH_BYTES);
    }

    #[test]
    fn wholly_reverting_helper_gets_zero_frequency() {
        let src = r#"
target = "evm-ethereum-osaka"

func private %revert_helper(v0.i256) {
block0:
    jump block1;
block1:
    v1.i256 = phi (0.i256 block0) (v2 block1);
    mstore 0.i256 v1 i256;
    v2.i256 = add v1 1.i256;
    v3.i1 = lt v2 4.i256;
    br v3 block1 block2;
block2:
    evm_revert 0.i256 32.i256;
}

func public %runtime() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i1 = is_zero v0;
    br v1 block1 block2;
block1:
    call %revert_helper v0;
    unreachable;
block2:
    evm_return 0.i256 0.i256;
}

object @Contract {
  section runtime {
    entry %runtime;
  }
}
"#;
        let module = sonatina_parser::parse_module(src).unwrap().module;
        let sections = collect_runtime_sections(&module);
        let freq_map = FuncFreqMap::compute(&module, &sections);
        let helper = module
            .funcs()
            .into_iter()
            .find(|&f| module.ctx.func_sig(f, |s| s.name() == "revert_helper"))
            .unwrap();
        let runtime = module
            .funcs()
            .into_iter()
            .find(|&f| module.ctx.func_sig(f, |s| s.name() == "runtime"))
            .unwrap();
        assert_eq!(freq_map.get(helper), 0);
        assert_eq!(freq_map.get(runtime), FREQ_SCALE);
    }

    #[test]
    fn interprocedural_freq_propagates_dispatcher_splits_and_loops() {
        let src = r#"
target = "evm-ethereum-osaka"

func private %arm_a(v0.i256) -> i256 {
block0:
    return v0;
}

func private %loop_callee(v0.i256) -> i256 {
block0:
    return v0;
}

func public %entry() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    br_table v0 block4 (0.i256 block1) (1.i256 block2) (2.i256 block3);
block1:
    v1.i256 = call %arm_a v0;
    mstore 0.i256 v1 i256;
    evm_return 0.i256 32.i256;
block2:
    jump block5;
block5:
    v2.i256 = phi (0.i256 block2) (v4 block5);
    v3.i256 = call %loop_callee v2;
    v4.i256 = add v3 1.i256;
    v5.i1 = lt v4 4.i256;
    br v5 block5 block6;
block6:
    evm_return 0.i256 0.i256;
block3:
    evm_return 0.i256 0.i256;
block4:
    evm_revert 0.i256 0.i256;
}

object @Contract {
  section runtime {
    entry %entry;
  }
}
"#;
        let module = sonatina_parser::parse_module(src).unwrap().module;
        let sections = collect_runtime_sections(&module);
        let freq_map = FuncFreqMap::compute(&module, &sections);
        let arm_a = module
            .funcs()
            .into_iter()
            .find(|&f| module.ctx.func_sig(f, |s| s.name() == "arm_a"))
            .unwrap();
        let loop_callee = module
            .funcs()
            .into_iter()
            .find(|&f| module.ctx.func_sig(f, |s| s.name() == "loop_callee"))
            .unwrap();
        // 3 non-trap arms -> arm_a gets FREQ_SCALE / 3.
        assert_eq!(freq_map.get(arm_a), FREQ_SCALE / 3);
        // loop_callee is inside a loop in one arm -> (FREQ_SCALE / 3) * DYNAMIC_ENCLOSING_LOOP_TRIPS.
        assert_eq!(
            freq_map.get(loop_callee),
            (FREQ_SCALE / 3) * DYNAMIC_ENCLOSING_LOOP_TRIPS
        );
    }

    #[test]
    fn interprocedural_freq_propagates_across_deep_call_chain() {
        let mut src = String::from("target = \"evm-ethereum-osaka\"\n\n");
        let depth = 12;
        src.push_str("func private %f12(v0.i256) -> i256 {\nblock0:\n    return v0;\n}\n\n");
        for i in (1..depth).rev() {
            src.push_str(&format!(
                "func private %f{i}(v0.i256) -> i256 {{\nblock0:\n    v1.i256 = call %f{} v0;\n    return v1;\n}}\n\n",
                i + 1
            ));
        }
        src.push_str(
            r#"func public %entry() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = call %f1 v0;
    mstore 0.i256 v1 i256;
    evm_return 0.i256 32.i256;
}

object @Contract {
  section runtime {
    entry %entry;
  }
}
"#,
        );
        let module = sonatina_parser::parse_module(&src).unwrap().module;
        let sections = collect_runtime_sections(&module);
        let freq_map = FuncFreqMap::compute(&module, &sections);
        let leaf = module
            .funcs()
            .into_iter()
            .find(|&f| module.ctx.func_sig(f, |s| s.name() == "f12"))
            .unwrap();
        assert_eq!(
            freq_map.get(leaf),
            FREQ_SCALE,
            "12-hop call chain must propagate full frequency to leaf"
        );
    }

    #[test]
    fn cold_hint_attenuates_by_16x_not_256x() {
        let src = r#"
target = "evm-ethereum-osaka"

func private %callee(v0.i256) -> i256 {
block0:
    return v0;
}

func private %cold_caller(v0.i256) -> i256 {
block0:
    v1.i256 = call %callee v0;
    return v1;
}

func public %entry() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = call %cold_caller v0;
    mstore 0.i256 v1 i256;
    evm_return 0.i256 32.i256;
}

object @Contract {
  section runtime {
    entry %entry;
  }
}
"#;
        let module = sonatina_parser::parse_module(src).unwrap().module;
        let cold_caller = module
            .funcs()
            .into_iter()
            .find(|&f| module.ctx.func_sig(f, |s| s.name() == "cold_caller"))
            .unwrap();
        let callee = module
            .funcs()
            .into_iter()
            .find(|&f| module.ctx.func_sig(f, |s| s.name() == "callee"))
            .unwrap();
        module.ctx.set_func_hints(cold_caller, FuncHints::COLD);

        let sections = collect_runtime_sections(&module);
        let freq_map = FuncFreqMap::compute(&module, &sections);
        let expected = FREQ_SCALE / COLD_FUNC_RUNS_DIVISOR;
        assert_eq!(freq_map.get(cold_caller), expected);
        assert_eq!(
            freq_map.get(callee),
            expected,
            "callee of a cold caller must inherit 16x attenuation once, not 256x"
        );
    }

    #[test]
    fn returning_helper_called_only_on_revert_path_gets_zero_frequency() {
        let src = r#"
target = "evm-ethereum-osaka"

func private %format_err(v0.i256) -> i256 {
block0:
    v1.i256 = add v0 1.i256;
    return v1;
}

func public %runtime() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i1 = is_zero v0;
    br v1 block1 block2;
block1:
    v2.i256 = call %format_err v0;
    mstore 0.i256 v2 i256;
    evm_revert 0.i256 32.i256;
block2:
    evm_return 0.i256 0.i256;
}

object @Contract {
  section runtime {
    entry %runtime;
  }
}
"#;
        let module = sonatina_parser::parse_module(src).unwrap().module;
        let format_err = module
            .funcs()
            .into_iter()
            .find(|&f| module.ctx.func_sig(f, |s| s.name() == "format_err"))
            .unwrap();
        let sections = collect_runtime_sections(&module);
        let freq_map = FuncFreqMap::compute(&module, &sections);
        assert_eq!(
            freq_map.get(format_err),
            0,
            "returning helper called only from a reverting block must stay at zero frequency"
        );
    }

    #[test]
    fn embedded_initcode_shared_helper_stays_in_embedded_funcs() {
        let src = r#"
target = "evm-ethereum-osaka"

func private %shared(v0.i256) -> i256 {
block0:
    v1.i256 = add v0 7.i256;
    return v1;
}

func public %child_init() {
block0:
    v0.i256 = call %shared 1.i256;
    mstore 0.i256 v0 i256;
    evm_return 0.i256 32.i256;
}

func public %child_runtime() {
block0:
    evm_stop;
}

func public %factory_runtime() {
block0:
    v0.i256 = call %shared 2.i256;
    mstore 0.i256 v0 i256;
    evm_return 0.i256 32.i256;
}

object @Child {
  section init {
    entry %child_init;
    embed .runtime as &child_rt;
  }
  section runtime {
    entry %child_runtime;
  }
}

object @Factory {
  section runtime {
    entry %factory_runtime;
    embed @Child.init as &child_init;
  }
}
"#;
        let module = sonatina_parser::parse_module(src).unwrap().module;
        let shared = module
            .funcs()
            .into_iter()
            .find(|&f| module.ctx.func_sig(f, |s| s.name() == "shared"))
            .unwrap();
        let sections = collect_runtime_sections(&module);
        let factory = sections
            .iter()
            .find(|s| s.name == "Factory.runtime")
            .expect("Factory.runtime section");
        assert!(
            factory.funcs.contains(&shared) && factory.embedded_funcs.contains(&shared),
            "shared helper in embedded initcode must be tracked in embedded_funcs for live size accounting"
        );
    }

    #[test]
    fn committing_noreturn_helper_preserves_caller_and_callee_frequency() {
        let src = r#"
target = "evm-ethereum-osaka"

func private %finish(v0.i256) {
block0:
    mstore 0.i256 v0 i256;
    evm_return 0.i256 32.i256;
}

func private %work(v0.i256) -> i256 {
block0:
    v1.i256 = add v0 1.i256;
    return v1;
}

func public %runtime() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = call %work v0;
    call %finish v1;
    unreachable;
}

object @Contract {
  section runtime {
    entry %runtime;
  }
}
"#;
        let module = sonatina_parser::parse_module(src).unwrap().module;
        let by_name = |name: &str| {
            module
                .funcs()
                .into_iter()
                .find(|&f| module.ctx.func_sig(f, |s| s.name() == name))
                .unwrap()
        };
        let runtime = by_name("runtime");
        let work = by_name("work");
        let finish = by_name("finish");
        let sections = collect_runtime_sections(&module);
        let freq_map = FuncFreqMap::compute(&module, &sections);
        assert_eq!(freq_map.get(runtime), FREQ_SCALE);
        assert_eq!(freq_map.get(work), FREQ_SCALE);
        assert_eq!(freq_map.get(finish), FREQ_SCALE);
    }

    #[test]
    fn shared_runtime_entry_preserves_section_multiplicity() {
        let src = r#"
target = "evm-ethereum-osaka"

func private %helper(v0.i256) -> i256 {
block0:
    v1.i256 = add v0 1.i256;
    return v1;
}

func public %shared_entry() {
block0:
    v0.i256 = evm_calldata_load 0.i256;
    v1.i256 = call %helper v0;
    mstore 0.i256 v1 i256;
    evm_return 0.i256 32.i256;
}

object @ContractA {
  section runtime {
    entry %shared_entry;
  }
}

object @ContractB {
  section runtime {
    entry %shared_entry;
  }
}
"#;
        let module = sonatina_parser::parse_module(src).unwrap().module;
        let by_name = |name: &str| {
            module
                .funcs()
                .into_iter()
                .find(|&f| module.ctx.func_sig(f, |s| s.name() == name))
                .unwrap()
        };
        let entry = by_name("shared_entry");
        let helper = by_name("helper");
        let sections = collect_runtime_sections(&module);
        let freq_map = FuncFreqMap::compute(&module, &sections);
        assert_eq!(freq_map.get(entry), 2 * FREQ_SCALE);
        assert_eq!(freq_map.get(helper), 2 * FREQ_SCALE);
    }
}
