use crate::analysis::induction::detect_basic_iv_step;
use rustc_hash::{FxHashMap, FxHashSet};
use sonatina_ir::{
    BlockId, Function, InstId, InstSetExt, Module, Type, Value, ValueId,
    inst::evm::inst_set::EvmInstKind,
    isa::{Isa, evm::Evm},
    module::{FuncRef, ModuleCtx},
};

use super::{memory_plan::WORD_BYTES, prepare::value_imm_u32};

const MAX_OFFSET_QUERY_DEPTH: usize = 128;
const MAX_OFFSET_QUERY_VISITS: usize = 1024;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct PrivateMallocUseInfo {
    requires_exact_heap_base: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PrivateOrigin {
    Malloc(InstId),
    Arg(ValueId),
}

#[derive(Clone, Copy)]
enum AllocExtent {
    Value(ValueId),
    Bytes(u32),
}

impl AllocExtent {
    fn bytes(self, function: &Function) -> Option<u32> {
        match self {
            Self::Value(value) => value_imm_u32(function, value),
            Self::Bytes(bytes) => Some(bytes),
        }
    }

    fn matches_value(self, value: ValueId) -> bool {
        matches!(self, Self::Value(alloc_size) if alloc_size == value)
    }
}

/// Memoized minimum required byte extent (or `None` if unbounded/escaping) for
/// each `(callee, arg_idx)` pair analyzed by
/// [`PrivateMallocUseAnalysis::analyze_bounded_private_address_uses_interprocedural`].
#[derive(Default)]
pub(crate) struct PrivateArgExtentCache {
    cache: FxHashMap<(FuncRef, usize), Option<u32>>,
}

struct InterprocCtx<'a> {
    module: &'a Module,
    funcs: &'a FxHashSet<FuncRef>,
    visiting: FxHashSet<(FuncRef, usize)>,
    cache: &'a mut PrivateArgExtentCache,
    hit_cycle: bool,
}

impl InterprocCtx<'_> {
    fn callee_required_bytes(&mut self, callee: FuncRef, arg_idx: usize, isa: &Evm) -> Option<u32> {
        if let Some(&cached) = self.cache.cache.get(&(callee, arg_idx)) {
            return cached;
        }
        if !self.visiting.insert((callee, arg_idx)) {
            self.hit_cycle = true;
            return None;
        }
        let prev_hit_cycle = self.hit_cycle;
        self.hit_cycle = false;
        let result = self.module.func_store.view(callee, |callee_fn| {
            let param = *callee_fn.arg_values.get(arg_idx)?;
            let callee_uses =
                PrivateMallocUseAnalysis::from_arg(callee_fn, &self.module.ctx, isa, param);
            callee_uses
                .analyze_bounded_uses_impl(AllocExtent::Bytes(u32::MAX), false, Some(self))
                .map(|bounds| bounds.access_end)
        });
        self.visiting.remove(&(callee, arg_idx));
        let cycle_in_subtree = self.hit_cycle;
        self.hit_cycle |= prev_hit_cycle;
        if !cycle_in_subtree {
            self.cache.cache.insert((callee, arg_idx), result);
        }
        result
    }
}

#[derive(Default)]
struct AccessBounds {
    access_end: u32,
    read_end: u32,
}

pub(crate) struct PrivateMallocUseAnalysis<'a> {
    function: &'a Function,
    module: &'a ModuleCtx,
    isa: &'a Evm,
    origin: PrivateOrigin,
    derived_values: FxHashSet<ValueId>,
}

impl<'a> PrivateMallocUseAnalysis<'a> {
    pub(crate) fn new(
        function: &'a Function,
        module: &'a ModuleCtx,
        isa: &'a Evm,
        malloc: InstId,
    ) -> Self {
        let mut analysis = Self {
            function,
            module,
            isa,
            origin: PrivateOrigin::Malloc(malloc),
            derived_values: function.dfg.inst_results(malloc).iter().copied().collect(),
        };
        analysis.compute_derived_values();
        analysis
    }

    fn from_arg(function: &'a Function, module: &'a ModuleCtx, isa: &'a Evm, arg: ValueId) -> Self {
        let mut derived_values = FxHashSet::default();
        derived_values.insert(arg);
        let mut analysis = Self {
            function,
            module,
            isa,
            origin: PrivateOrigin::Arg(arg),
            derived_values,
        };
        analysis.compute_derived_values();
        analysis
    }

    pub(crate) fn is_origin_inst(&self, inst: InstId) -> bool {
        matches!(self.origin, PrivateOrigin::Malloc(malloc) if malloc == inst)
    }

    fn analyze_private_address_uses(&self) -> Option<PrivateMallocUseInfo> {
        let mut requires_exact_heap_base = false;
        for block in self.function.layout.iter_block() {
            for inst in self.function.layout.iter_inst(block) {
                if !self.is_origin_inst(inst) && self.inst_uses_derived_value(inst) {
                    requires_exact_heap_base |= self.use_requires_exact_heap_base(inst)?;
                }
            }
        }

        Some(PrivateMallocUseInfo {
            requires_exact_heap_base,
        })
    }

    pub(crate) fn analyze_bounded_private_address_uses(
        &self,
        alloc_size: ValueId,
        exact_heap_base: bool,
    ) -> Option<()> {
        self.analyze_bounded_uses_impl(AllocExtent::Value(alloc_size), exact_heap_base, None)
            .map(|_| ())
    }

    /// Like [`Self::analyze_bounded_private_address_uses`], additionally
    /// allowing derived pointers to be passed as arguments to private callees
    /// in `funcs` when every callee access stays within the remaining bytes of
    /// the allocation and does not observe or escape the pointer.
    /// Returns an exclusive upper bound on bytes the allocation may expose.
    pub(crate) fn analyze_bounded_private_address_uses_interprocedural(
        &self,
        module: &Module,
        funcs: &FxHashSet<FuncRef>,
        alloc_size: ValueId,
        cache: &mut PrivateArgExtentCache,
    ) -> Option<u32> {
        let mut interproc = InterprocCtx {
            module,
            funcs,
            visiting: FxHashSet::default(),
            cache,
            hit_cycle: false,
        };
        self.analyze_bounded_uses_impl(AllocExtent::Value(alloc_size), false, Some(&mut interproc))
            .map(|bounds| bounds.read_end)
    }

    fn analyze_bounded_uses_impl(
        &self,
        alloc_size: AllocExtent,
        exact_heap_base: bool,
        mut interproc: Option<&mut InterprocCtx<'_>>,
    ) -> Option<AccessBounds> {
        let mut bounds = AccessBounds::default();
        for block in self.function.layout.iter_block() {
            for inst in self.function.layout.iter_inst(block) {
                if !self.is_origin_inst(inst) && self.inst_uses_derived_value(inst) {
                    let end = self.private_use_is_bounded(
                        inst,
                        alloc_size,
                        exact_heap_base,
                        interproc.as_deref_mut(),
                    )?;
                    bounds.access_end = bounds.access_end.max(end);
                    // Only ordinary stores are discounted. Copies and calls
                    // conservatively count their entire access extent as read.
                    if !matches!(self.resolve(inst), EvmInstKind::Mstore(_)) {
                        bounds.read_end = bounds.read_end.max(end);
                    }
                }
            }
        }

        Some(bounds)
    }

    fn compute_derived_values(&mut self) {
        let mut changed = true;
        while changed {
            changed = false;
            for block in self.function.layout.iter_block() {
                for inst in self.function.layout.iter_inst(block) {
                    if !self.is_origin_inst(inst) && self.inst_uses_derived_value(inst) {
                        changed |= self.add_address_derived_results(inst);
                    }
                }
            }
        }
    }

    fn add_address_derived_results(&mut self, inst: InstId) -> bool {
        match self.resolve(inst) {
            EvmInstKind::Bitcast(_)
            | EvmInstKind::IntToPtr(_)
            | EvmInstKind::PtrToInt(_)
            | EvmInstKind::Gep(_)
            | EvmInstKind::Add(_)
            | EvmInstKind::Sub(_)
            | EvmInstKind::Phi(_) => {
                let mut changed = false;
                for result in self.function.dfg.inst_results(inst) {
                    changed |= self.derived_values.insert(*result);
                }
                changed
            }
            EvmInstKind::Uaddo(_)
            | EvmInstKind::Saddo(_)
            | EvmInstKind::Usubo(_)
            | EvmInstKind::Ssubo(_) => self
                .function
                .dfg
                .inst_results(inst)
                .first()
                .is_some_and(|result| self.derived_values.insert(*result)),
            _ => false,
        }
    }

    fn use_requires_exact_heap_base(&self, inst: InstId) -> Option<bool> {
        if self.inst_derives_address(inst) {
            return self
                .checked_overflow_flag(inst)
                .map_or(Some(false), |flag| {
                    self.checked_overflow_flag_is_private_control(flag)
                });
        }

        match self.resolve(inst) {
            EvmInstKind::Lt(lt) => {
                self.address_overflow_predicate_requires_exact_heap_base(inst, *lt.lhs(), *lt.rhs())
            }
            EvmInstKind::Mstore(mstore) if !self.derived_values.contains(mstore.value()) => {
                Some(false)
            }
            EvmInstKind::EvmMstore(mstore) if !self.derived_values.contains(mstore.value()) => {
                Some(false)
            }
            EvmInstKind::EvmMstore8(mstore) if !self.derived_values.contains(mstore.val()) => {
                Some(false)
            }
            EvmInstKind::EvmReturn(ret) if !self.derived_values.contains(ret.len()) => Some(false),
            EvmInstKind::EvmRevert(revert) if !self.derived_values.contains(revert.len()) => {
                Some(false)
            }
            _ => None,
        }
    }

    fn private_use_is_bounded(
        &self,
        inst: InstId,
        alloc_size: AllocExtent,
        exact_heap_base: bool,
        interproc: Option<&mut InterprocCtx<'_>>,
    ) -> Option<u32> {
        if self.inst_derives_address(inst) {
            if let Some(flag) = self.checked_overflow_flag(inst)
                && self.value_is_used(flag)
            {
                return None;
            }
            return Some(0);
        }

        match self.resolve(inst) {
            EvmInstKind::Lt(lt)
                if exact_heap_base && self.inst_result_uses_are_private_branches(inst) =>
            {
                self.static_overflow_predicate_is_false(
                    *lt.lhs(),
                    *lt.rhs(),
                    alloc_size.bytes(self.function)?,
                )
                .map(|()| 0)
            }
            EvmInstKind::Mload(mload) => {
                self.typed_addr_range_within_alloc(*mload.addr(), *mload.ty(), alloc_size)
            }
            EvmInstKind::Mstore(mstore) if !self.derived_values.contains(mstore.value()) => {
                self.typed_addr_range_within_alloc(*mstore.addr(), *mstore.ty(), alloc_size)
            }
            EvmInstKind::EvmMload(mload) => {
                self.addr_range_within_alloc(*mload.addr(), WORD_BYTES, alloc_size)
            }
            EvmInstKind::EvmMloadBytes(load) if !self.derived_values.contains(load.len()) => {
                self.value_addr_range_within_alloc(*load.addr(), *load.len(), alloc_size)
            }
            EvmInstKind::EvmMstore(mstore) if !self.derived_values.contains(mstore.value()) => {
                self.addr_range_within_alloc(*mstore.addr(), WORD_BYTES, alloc_size)
            }
            EvmInstKind::EvmMstore8(mstore) if !self.derived_values.contains(mstore.val()) => {
                self.addr_range_within_alloc(*mstore.addr(), 1, alloc_size)
            }
            EvmInstKind::Memzero(memzero) => {
                self.value_addr_range_within_alloc(*memzero.dest(), *memzero.len(), alloc_size)
            }
            EvmInstKind::EvmKeccak256(keccak) => {
                self.value_addr_range_within_alloc(*keccak.addr(), *keccak.len(), alloc_size)
            }
            EvmInstKind::EvmCalldataCopy(copy)
                if self.values_are_not_derived([*copy.data_offset(), *copy.len()]) =>
            {
                self.value_addr_range_within_alloc(*copy.dst_addr(), *copy.len(), alloc_size)
            }
            EvmInstKind::EvmCodeCopy(copy)
                if self.values_are_not_derived([*copy.code_offset(), *copy.len()]) =>
            {
                self.value_addr_range_within_alloc(*copy.dst_addr(), *copy.len(), alloc_size)
            }
            EvmInstKind::EvmReturnDataCopy(copy)
                if self.values_are_not_derived([*copy.data_offset(), *copy.len()]) =>
            {
                self.value_addr_range_within_alloc(*copy.dst_addr(), *copy.len(), alloc_size)
            }
            EvmInstKind::EvmExtCodeCopy(copy)
                if self.values_are_not_derived([
                    *copy.ext_addr(),
                    *copy.code_offset(),
                    *copy.len(),
                ]) =>
            {
                self.value_addr_range_within_alloc(*copy.dst_addr(), *copy.len(), alloc_size)
            }
            EvmInstKind::EvmMcopy(copy) if !self.derived_values.contains(copy.len()) => {
                if self.derived_values.contains(copy.addr())
                    && !self.derived_values.contains(copy.dest())
                    && value_imm_u32(self.function, *copy.len()) != Some(0)
                {
                    return None;
                }
                let dst_end =
                    self.value_addr_range_within_alloc(*copy.dest(), *copy.len(), alloc_size)?;
                let src_end =
                    self.value_addr_range_within_alloc(*copy.addr(), *copy.len(), alloc_size)?;
                Some(dst_end.max(src_end))
            }
            EvmInstKind::EvmLog0(log) if !self.derived_values.contains(log.len()) => {
                self.value_addr_range_within_alloc(*log.addr(), *log.len(), alloc_size)
            }
            EvmInstKind::EvmLog1(log)
                if self.values_are_not_derived([*log.len(), *log.topic0()]) =>
            {
                self.value_addr_range_within_alloc(*log.addr(), *log.len(), alloc_size)
            }
            EvmInstKind::EvmLog2(log)
                if self.values_are_not_derived([*log.len(), *log.topic0(), *log.topic1()]) =>
            {
                self.value_addr_range_within_alloc(*log.addr(), *log.len(), alloc_size)
            }
            EvmInstKind::EvmLog3(log)
                if self.values_are_not_derived([
                    *log.len(),
                    *log.topic0(),
                    *log.topic1(),
                    *log.topic2(),
                ]) =>
            {
                self.value_addr_range_within_alloc(*log.addr(), *log.len(), alloc_size)
            }
            EvmInstKind::EvmLog4(log)
                if self.values_are_not_derived([
                    *log.len(),
                    *log.topic0(),
                    *log.topic1(),
                    *log.topic2(),
                    *log.topic3(),
                ]) =>
            {
                self.value_addr_range_within_alloc(*log.addr(), *log.len(), alloc_size)
            }
            EvmInstKind::EvmCreate(create)
                if self.values_are_not_derived([*create.val(), *create.len()]) =>
            {
                self.value_addr_range_within_alloc(*create.addr(), *create.len(), alloc_size)
            }
            EvmInstKind::EvmCreate2(create)
                if self.values_are_not_derived([*create.val(), *create.len(), *create.salt()]) =>
            {
                self.value_addr_range_within_alloc(*create.addr(), *create.len(), alloc_size)
            }
            EvmInstKind::EvmCall(call)
                if self.values_are_not_derived([
                    *call.gas(),
                    *call.addr(),
                    *call.val(),
                    *call.arg_len(),
                    *call.ret_len(),
                ]) =>
            {
                self.call_addr_ranges_are_bounded(
                    *call.arg_addr(),
                    *call.arg_len(),
                    *call.ret_addr(),
                    *call.ret_len(),
                    alloc_size,
                )
            }
            EvmInstKind::EvmCallCode(call)
                if self.values_are_not_derived([
                    *call.gas(),
                    *call.addr(),
                    *call.val(),
                    *call.arg_len(),
                    *call.ret_len(),
                ]) =>
            {
                self.call_addr_ranges_are_bounded(
                    *call.arg_addr(),
                    *call.arg_len(),
                    *call.ret_addr(),
                    *call.ret_len(),
                    alloc_size,
                )
            }
            EvmInstKind::EvmDelegateCall(call)
                if self.values_are_not_derived([
                    *call.gas(),
                    *call.ext_addr(),
                    *call.arg_len(),
                    *call.ret_len(),
                ]) =>
            {
                self.call_addr_ranges_are_bounded(
                    *call.arg_addr(),
                    *call.arg_len(),
                    *call.ret_addr(),
                    *call.ret_len(),
                    alloc_size,
                )
            }
            EvmInstKind::EvmStaticCall(call)
                if self.values_are_not_derived([
                    *call.gas(),
                    *call.ext_addr(),
                    *call.arg_len(),
                    *call.ret_len(),
                ]) =>
            {
                self.call_addr_ranges_are_bounded(
                    *call.arg_addr(),
                    *call.arg_len(),
                    *call.ret_addr(),
                    *call.ret_len(),
                    alloc_size,
                )
            }
            EvmInstKind::EvmReturn(ret) if !self.derived_values.contains(ret.len()) => {
                self.value_addr_range_within_alloc(*ret.addr(), *ret.len(), alloc_size)
            }
            EvmInstKind::EvmRevert(revert) if !self.derived_values.contains(revert.len()) => {
                self.value_addr_range_within_alloc(*revert.addr(), *revert.len(), alloc_size)
            }
            EvmInstKind::Call(call) => {
                let interproc = interproc?;
                let callee = *call.callee();
                if !interproc.funcs.contains(&callee) {
                    return None;
                }
                let total_bytes = alloc_size.bytes(self.function)?;
                let mut max_end = 0u32;
                for (arg_idx, &arg) in call.args().iter().enumerate() {
                    if !self.derived_values.contains(&arg) {
                        continue;
                    }
                    let offset = u32::try_from(self.derived_const_offset(arg)?).ok()?;
                    let callee_required =
                        interproc.callee_required_bytes(callee, arg_idx, self.isa)?;
                    let end = offset.checked_add(callee_required)?;
                    if end > total_bytes {
                        return None;
                    }
                    max_end = max_end.max(end);
                }
                Some(max_end)
            }
            _ => None,
        }
    }

    fn call_addr_ranges_are_bounded(
        &self,
        arg_addr: ValueId,
        arg_len: ValueId,
        ret_addr: ValueId,
        ret_len: ValueId,
        alloc_size: AllocExtent,
    ) -> Option<u32> {
        if self.derived_values.contains(&arg_addr)
            && !self.derived_values.contains(&ret_addr)
            && value_imm_u32(self.function, ret_len) != Some(0)
        {
            return None;
        }
        let arg_end = self.value_addr_range_within_alloc(arg_addr, arg_len, alloc_size)?;
        let ret_end = self.value_addr_range_within_alloc(ret_addr, ret_len, alloc_size)?;
        Some(arg_end.max(ret_end))
    }

    fn typed_addr_range_within_alloc(
        &self,
        addr: ValueId,
        ty: Type,
        alloc_size: AllocExtent,
    ) -> Option<u32> {
        let size = u32::try_from(self.module.size_of(ty).ok()?).ok()?;
        self.addr_range_within_alloc(addr, size, alloc_size)
    }

    fn addr_range_within_alloc(
        &self,
        addr: ValueId,
        len: u32,
        alloc_size: AllocExtent,
    ) -> Option<u32> {
        if len == 0 || !self.derived_values.contains(&addr) {
            return Some(0);
        }

        let (_, max_offset) = self.derived_offset_range(addr)?;
        let end = max_offset.checked_add(len)?;
        (end <= alloc_size.bytes(self.function)?).then_some(end)
    }

    fn value_addr_range_within_alloc(
        &self,
        addr: ValueId,
        len: ValueId,
        alloc_size: AllocExtent,
    ) -> Option<u32> {
        if self.derived_values.contains(&len) {
            return None;
        }
        if let Some(bytes) = value_imm_u32(self.function, len) {
            return self.addr_range_within_alloc(addr, bytes, alloc_size);
        }
        if !self.derived_values.contains(&addr) {
            return Some(0);
        }

        // A dynamic or symbolic extent is bounded when it is exactly the
        // allocation's extent and the access starts at its base. Cyclic or
        // mixed-origin pointer phis cannot establish this exact base.
        // A symbolic full-buffer access leaves no provably unread suffix.
        (alloc_size.matches_value(len) && self.derived_const_offset(addr) == Some(0))
            .then_some(u32::MAX)
    }

    fn derived_offset_range(&self, value: ValueId) -> Option<(u32, u32)> {
        if let Some(offset) = self.derived_const_offset(value) {
            let offset = u32::try_from(offset).ok()?;
            return Some((offset, offset));
        }
        let mut derived_cache = FxHashMap::default();
        let mut range_cache = FxHashMap::default();
        self.derived_offset_range_impl(
            value,
            &mut FxHashSet::default(),
            &mut derived_cache,
            &mut range_cache,
        )
        .0
    }

    /// Strength reduction can turn base + i * stride into a second phi.
    /// Match the pointer and zero-based counter on the same two edges.
    fn counted_pointer(&self, value: ValueId, inst: InstId) -> Option<(ValueId, u32)> {
        let f = self.function;
        if f.dfg.value_ty(value) != Type::I256 {
            return None;
        }
        let header = f.layout.try_inst_block(inst)?;
        let [a, b] = f.dfg.cast_phi(inst)?.args().as_slice() else {
            return None;
        };
        [(a, b), (b, a)]
            .into_iter()
            .find_map(|(&(base, entry), &(next, latch))| {
                let (_, step) = detect_basic_iv_step(f, value, next)?;
                let stride = u32::try_from(step.signed_step_i64()?).ok()?;
                let last = self.last_counter_value(header, entry, latch)?;
                Some((base, last.checked_mul(stride)?))
            })
    }

    fn last_counter_value(&self, header: BlockId, entry: BlockId, latch: BlockId) -> Option<u32> {
        let f = self.function;
        if entry == latch || entry == header {
            return None;
        }
        let (br, at_header) = match self.resolve(f.layout.last_inst_of(latch)?) {
            EvmInstKind::Br(br) if *br.nz_dest() == header && *br.z_dest() != header => (br, false),
            EvmInstKind::Jump(jump) if *jump.dest() == header && latch != header => {
                let EvmInstKind::Br(br) = self.resolve(f.layout.last_inst_of(header)?) else {
                    return None;
                };
                (br, true)
            }
            _ => return None,
        };
        let EvmInstKind::Lt(lt) = self.resolve(f.dfg.value_inst(*br.cond())?) else {
            return None;
        };
        let limit = value_imm_u32(f, *lt.rhs())?;
        let tested = *lt.lhs();
        let index = if at_header {
            tested
        } else {
            self.increment_input(tested)?
        };
        // A word-sized counter cannot wrap before reaching a u32 limit.
        let counter = f.dfg.value_inst(index)?;
        if f.dfg.value_ty(index) != Type::I256 || f.layout.try_inst_block(counter)? != header {
            return None;
        }
        let args = f.dfg.cast_phi(counter)?.args();
        if args.len() != 2
            || !args
                .iter()
                .any(|&(v, p)| p == entry && value_imm_u32(f, v) == Some(0))
        {
            return None;
        }
        let &(next, _) = args.iter().find(|(_, p)| *p == latch)?;
        if !at_header {
            // The rotated loop always executes once and tests i + 1.
            return (next == tested).then(|| limit.saturating_sub(1));
        }
        if self.increment_input(next)? != index || br.nz_dest() == br.z_dest() {
            return None;
        }
        // If the false edge can reach the latch without another header
        // visit, the counter could keep advancing after the test failed.
        // The pointer phi itself is visible on exit, where i == limit.
        self.excludes_latch(*br.z_dest(), header, latch)
            .then_some(limit)
    }

    fn excludes_latch(&self, exit: BlockId, header: BlockId, latch: BlockId) -> bool {
        let mut work = vec![exit];
        let mut seen = FxHashSet::default();
        let mut budget = MAX_OFFSET_QUERY_VISITS;
        while let Some(block) = work.pop() {
            if block == latch {
                return false;
            }
            if block == header || !seen.insert(block) {
                continue;
            }
            let Some(term) = self.function.layout.last_inst_of(block) else {
                return false;
            };
            if let Some(branch) = self.function.dfg.branch_info(term) {
                let dests = branch.dests();
                let Some(remaining) = budget.checked_sub(dests.len()) else {
                    return false;
                };
                budget = remaining;
                work.extend(dests);
            }
        }
        true
    }

    fn increment_input(&self, value: ValueId) -> Option<ValueId> {
        let f = self.function;
        let EvmInstKind::Add(add) = self.resolve(f.dfg.value_inst(value)?) else {
            return None;
        };
        let (a, b) = (*add.lhs(), *add.rhs());
        if value_imm_u32(f, b) == Some(1) {
            Some(a)
        } else {
            (value_imm_u32(f, a) == Some(1)).then_some(b)
        }
    }

    fn derived_offset_range_impl(
        &self,
        value: ValueId,
        visiting: &mut FxHashSet<ValueId>,
        derived_cache: &mut FxHashMap<ValueId, Option<(u32, u32)>>,
        range_cache: &mut FxHashMap<ValueId, Option<(u32, u32)>>,
    ) -> (Option<(u32, u32)>, bool) {
        if !self.derived_values.contains(&value) {
            return (None, false);
        }
        if let Some(&cached) = derived_cache.get(&value) {
            return (cached, false);
        }
        if visiting.len() >= MAX_OFFSET_QUERY_DEPTH || !visiting.insert(value) {
            return (None, true);
        }

        let (range, hit_cycle) = if matches!(self.origin, PrivateOrigin::Arg(arg) if arg == value) {
            (Some((0, 0)), false)
        } else {
            match self.function.dfg.get_value(value) {
                Some(Value::Inst {
                    inst, result_idx, ..
                }) if self.is_origin_inst(*inst) && *result_idx == 0 => (Some((0, 0)), false),
                Some(Value::Inst {
                    inst, result_idx, ..
                }) => match self.resolve(*inst) {
                    EvmInstKind::Bitcast(cast) => self.derived_offset_range_impl(
                        *cast.from(),
                        visiting,
                        derived_cache,
                        range_cache,
                    ),
                    EvmInstKind::IntToPtr(cast) => self.derived_offset_range_impl(
                        *cast.from(),
                        visiting,
                        derived_cache,
                        range_cache,
                    ),
                    EvmInstKind::PtrToInt(cast) => self.derived_offset_range_impl(
                        *cast.from(),
                        visiting,
                        derived_cache,
                        range_cache,
                    ),
                    EvmInstKind::Add(add) => self.add_offset_range(
                        *add.lhs(),
                        *add.rhs(),
                        visiting,
                        derived_cache,
                        range_cache,
                    ),
                    EvmInstKind::Uaddo(add) if *result_idx == 0 => self.add_offset_range(
                        *add.lhs(),
                        *add.rhs(),
                        visiting,
                        derived_cache,
                        range_cache,
                    ),
                    EvmInstKind::Saddo(add) if *result_idx == 0 => self.add_offset_range(
                        *add.lhs(),
                        *add.rhs(),
                        visiting,
                        derived_cache,
                        range_cache,
                    ),
                    EvmInstKind::Sub(sub) => self.sub_offset_range(
                        *sub.lhs(),
                        *sub.rhs(),
                        visiting,
                        derived_cache,
                        range_cache,
                    ),
                    EvmInstKind::Usubo(sub) if *result_idx == 0 => self.sub_offset_range(
                        *sub.lhs(),
                        *sub.rhs(),
                        visiting,
                        derived_cache,
                        range_cache,
                    ),
                    EvmInstKind::Ssubo(sub) if *result_idx == 0 => self.sub_offset_range(
                        *sub.lhs(),
                        *sub.rhs(),
                        visiting,
                        derived_cache,
                        range_cache,
                    ),
                    EvmInstKind::Phi(_)
                        if let Some((base, delta)) = self.counted_pointer(value, *inst) =>
                    {
                        let (range, cycle) = self.derived_offset_range_impl(
                            base,
                            visiting,
                            derived_cache,
                            range_cache,
                        );
                        (
                            range.and_then(|(lo, hi)| Some((lo, hi.checked_add(delta)?))),
                            cycle,
                        )
                    }
                    EvmInstKind::Phi(phi) => {
                        let mut args = phi.args().iter();
                        if let Some((first, _)) = args.next() {
                            let (first_range, mut any_cycle) = self.derived_offset_range_impl(
                                *first,
                                visiting,
                                derived_cache,
                                range_cache,
                            );
                            if let Some((mut lo, mut hi)) = first_range {
                                let mut ok = true;
                                for (arg, _) in args {
                                    let (arg_range, cyc) = self.derived_offset_range_impl(
                                        *arg,
                                        visiting,
                                        derived_cache,
                                        range_cache,
                                    );
                                    any_cycle |= cyc;
                                    if let Some((a_lo, a_hi)) = arg_range {
                                        lo = lo.min(a_lo);
                                        hi = hi.max(a_hi);
                                    } else {
                                        ok = false;
                                        break;
                                    }
                                }
                                (ok.then_some((lo, hi)), any_cycle)
                            } else {
                                (None, any_cycle)
                            }
                        } else {
                            (None, false)
                        }
                    }
                    _ => (None, false),
                },
                _ => (None, false),
            }
        };
        visiting.remove(&value);
        if range.is_some() || !hit_cycle {
            derived_cache.insert(value, range);
        }
        (range, hit_cycle)
    }

    fn add_offset_range(
        &self,
        lhs: ValueId,
        rhs: ValueId,
        visiting: &mut FxHashSet<ValueId>,
        derived_cache: &mut FxHashMap<ValueId, Option<(u32, u32)>>,
        range_cache: &mut FxHashMap<ValueId, Option<(u32, u32)>>,
    ) -> (Option<(u32, u32)>, bool) {
        let ((base_opt, hit_cycle), delta_val) =
            if self.derived_values.contains(&lhs) && !self.derived_values.contains(&rhs) {
                (
                    self.derived_offset_range_impl(lhs, visiting, derived_cache, range_cache),
                    rhs,
                )
            } else if !self.derived_values.contains(&lhs) && self.derived_values.contains(&rhs) {
                (
                    self.derived_offset_range_impl(rhs, visiting, derived_cache, range_cache),
                    lhs,
                )
            } else {
                return (None, false);
            };
        let Some(base) = base_opt else {
            return (None, hit_cycle);
        };
        let Some(delta) = self.value_u32_range(delta_val, range_cache) else {
            return (None, hit_cycle);
        };
        (
            base.0.checked_add(delta.0).zip(base.1.checked_add(delta.1)),
            hit_cycle,
        )
    }

    fn sub_offset_range(
        &self,
        lhs: ValueId,
        rhs: ValueId,
        visiting: &mut FxHashSet<ValueId>,
        derived_cache: &mut FxHashMap<ValueId, Option<(u32, u32)>>,
        range_cache: &mut FxHashMap<ValueId, Option<(u32, u32)>>,
    ) -> (Option<(u32, u32)>, bool) {
        if !self.derived_values.contains(&lhs) || self.derived_values.contains(&rhs) {
            return (None, false);
        }
        let (base_opt, hit_cycle) =
            self.derived_offset_range_impl(lhs, visiting, derived_cache, range_cache);
        let Some(base) = base_opt else {
            return (None, hit_cycle);
        };
        let Some(delta) = self.value_u32_range(rhs, range_cache) else {
            return (None, hit_cycle);
        };
        if delta.1 > base.0 {
            return (None, hit_cycle);
        }
        (Some((base.0 - delta.1, base.1 - delta.0)), hit_cycle)
    }

    fn value_u32_range(
        &self,
        value: ValueId,
        cache: &mut FxHashMap<ValueId, Option<(u32, u32)>>,
    ) -> Option<(u32, u32)> {
        let mut budget = MAX_OFFSET_QUERY_VISITS;
        self.value_u32_range_impl(value, cache, 0, &mut budget).0
    }

    fn value_u32_range_impl(
        &self,
        value: ValueId,
        cache: &mut FxHashMap<ValueId, Option<(u32, u32)>>,
        depth: usize,
        budget: &mut usize,
    ) -> (Option<(u32, u32)>, bool) {
        if let Some(&cached) = cache.get(&value) {
            return (cached, false);
        }
        if depth >= MAX_OFFSET_QUERY_DEPTH || *budget == 0 {
            return (None, true);
        }
        *budget -= 1;
        let mut truncated = false;
        let result = self.compute_value_u32_range(value, cache, depth + 1, budget, &mut truncated);
        if result.is_some() || !truncated {
            cache.insert(value, result);
        }
        (result, truncated)
    }

    fn compute_value_u32_range(
        &self,
        value: ValueId,
        cache: &mut FxHashMap<ValueId, Option<(u32, u32)>>,
        depth: usize,
        budget: &mut usize,
        truncated: &mut bool,
    ) -> Option<(u32, u32)> {
        if let Some(c) = value_imm_u32(self.function, value) {
            return Some((c, c));
        }
        if self.derived_values.contains(&value) {
            return None;
        }
        let is_i256 = self.function.dfg.value_ty(value) == Type::I256;
        let range = match self.function.dfg.get_value(value)? {
            Value::Inst {
                inst, result_idx, ..
            } => match self.resolve(*inst) {
                EvmInstKind::Zext(cast) => {
                    let (inner, child_trunc) =
                        self.value_u32_range_impl(*cast.from(), cache, depth, budget);
                    *truncated |= child_trunc;
                    if let Some(inner) = inner {
                        inner
                    } else {
                        match self.function.dfg.value_ty(*cast.from()) {
                            Type::I1 => (0, 1),
                            Type::I8 => (0, u32::from(u8::MAX)),
                            Type::I16 => (0, u32::from(u16::MAX)),
                            _ => return None,
                        }
                    }
                }
                EvmInstKind::And(and) => {
                    let lhs_imm = value_imm_u32(self.function, *and.lhs());
                    let rhs_imm = value_imm_u32(self.function, *and.rhs());
                    match (lhs_imm, rhs_imm) {
                        (Some(mask), _) => {
                            let (inner, child_trunc) =
                                self.value_u32_range_impl(*and.rhs(), cache, depth, budget);
                            *truncated |= child_trunc;
                            let hi = inner.map_or(mask, |(_, r_hi)| mask.min(r_hi));
                            (0, hi)
                        }
                        (_, Some(mask)) => {
                            let (inner, child_trunc) =
                                self.value_u32_range_impl(*and.lhs(), cache, depth, budget);
                            *truncated |= child_trunc;
                            let hi = inner.map_or(mask, |(_, l_hi)| mask.min(l_hi));
                            (0, hi)
                        }
                        _ => return None,
                    }
                }
                EvmInstKind::EvmByte(byte) => {
                    if let Some(table) = self.function.dfg.value_imm(*byte.value()) {
                        let bytes = table.as_i256().to_u256().to_big_endian();
                        let (pos_range, child_trunc) =
                            self.value_u32_range_impl(*byte.pos(), cache, depth, budget);
                        *truncated |= child_trunc;
                        if let Some((pos_lo, pos_hi)) = pos_range {
                            if pos_lo >= 32 {
                                (0, 0)
                            } else {
                                let hi_idx = pos_hi.min(31) as usize;
                                let mut lo = u32::from(u8::MAX);
                                let mut hi = 0u32;
                                for &b in &bytes[pos_lo as usize..=hi_idx] {
                                    lo = lo.min(u32::from(b));
                                    hi = hi.max(u32::from(b));
                                }
                                if pos_hi >= 32 {
                                    lo = 0;
                                }
                                (lo, hi)
                            }
                        } else {
                            let max_byte = bytes.into_iter().max().unwrap_or(0);
                            (0, u32::from(max_byte))
                        }
                    } else {
                        (0, u32::from(u8::MAX))
                    }
                }
                EvmInstKind::Shl(shl) if is_i256 => {
                    let shift = value_imm_u32(self.function, *shl.bits())?;
                    if shift >= 32 {
                        return None;
                    }
                    let (inner, child_trunc) =
                        self.value_u32_range_impl(*shl.value(), cache, depth, budget);
                    *truncated |= child_trunc;
                    let (lo, hi) = inner?;
                    if hi > (u32::MAX >> shift) {
                        return None;
                    }
                    (lo << shift, hi << shift)
                }
                EvmInstKind::Shr(shr) => {
                    let shift = value_imm_u32(self.function, *shr.bits())?;
                    if shift >= 256 {
                        (0, 0)
                    } else if shift >= 224 && is_i256 {
                        let (inner, child_trunc) =
                            self.value_u32_range_impl(*shr.value(), cache, depth, budget);
                        *truncated |= child_trunc;
                        if inner.is_some() {
                            (0, 0)
                        } else {
                            (0, u32::MAX >> (shift - 224))
                        }
                    } else {
                        let (inner, child_trunc) =
                            self.value_u32_range_impl(*shr.value(), cache, depth, budget);
                        *truncated |= child_trunc;
                        let (lo, hi) = inner?;
                        if shift >= 32 {
                            (0, 0)
                        } else {
                            (lo >> shift, hi >> shift)
                        }
                    }
                }
                EvmInstKind::Mul(mul) if is_i256 => {
                    let (a, trunc_a) = self.value_u32_range_impl(*mul.lhs(), cache, depth, budget);
                    *truncated |= trunc_a;
                    let (a_lo, a_hi) = a?;
                    let (b, trunc_b) = self.value_u32_range_impl(*mul.rhs(), cache, depth, budget);
                    *truncated |= trunc_b;
                    let (b_lo, b_hi) = b?;
                    (a_lo.checked_mul(b_lo)?, a_hi.checked_mul(b_hi)?)
                }
                EvmInstKind::Add(add) if is_i256 => {
                    self.add_u32_range(*add.lhs(), *add.rhs(), cache, depth, budget, truncated)?
                }
                EvmInstKind::Uaddo(add) if *result_idx == 0 && is_i256 => {
                    self.add_u32_range(*add.lhs(), *add.rhs(), cache, depth, budget, truncated)?
                }
                EvmInstKind::Sub(sub) => {
                    self.sub_u32_range(*sub.lhs(), *sub.rhs(), cache, depth, budget, truncated)?
                }
                EvmInstKind::Usubo(sub) if *result_idx == 0 => {
                    self.sub_u32_range(*sub.lhs(), *sub.rhs(), cache, depth, budget, truncated)?
                }
                EvmInstKind::Or(or) => {
                    let (a, trunc_a) = self.value_u32_range_impl(*or.lhs(), cache, depth, budget);
                    *truncated |= trunc_a;
                    let (a_lo, a_hi) = a?;
                    let (b, trunc_b) = self.value_u32_range_impl(*or.rhs(), cache, depth, budget);
                    *truncated |= trunc_b;
                    let (b_lo, b_hi) = b?;
                    (a_lo.max(b_lo), a_hi.checked_add(b_hi)?)
                }
                _ => return None,
            },
            _ => return None,
        };
        Some(range)
    }

    fn add_u32_range(
        &self,
        lhs: ValueId,
        rhs: ValueId,
        cache: &mut FxHashMap<ValueId, Option<(u32, u32)>>,
        depth: usize,
        budget: &mut usize,
        truncated: &mut bool,
    ) -> Option<(u32, u32)> {
        let (a, trunc_a) = self.value_u32_range_impl(lhs, cache, depth, budget);
        *truncated |= trunc_a;
        let (a_lo, a_hi) = a?;
        let (b, trunc_b) = self.value_u32_range_impl(rhs, cache, depth, budget);
        *truncated |= trunc_b;
        let (b_lo, b_hi) = b?;
        Some((a_lo.checked_add(b_lo)?, a_hi.checked_add(b_hi)?))
    }

    fn sub_u32_range(
        &self,
        lhs: ValueId,
        rhs: ValueId,
        cache: &mut FxHashMap<ValueId, Option<(u32, u32)>>,
        depth: usize,
        budget: &mut usize,
        truncated: &mut bool,
    ) -> Option<(u32, u32)> {
        let (a, trunc_a) = self.value_u32_range_impl(lhs, cache, depth, budget);
        *truncated |= trunc_a;
        let (a_lo, a_hi) = a?;
        let (b, trunc_b) = self.value_u32_range_impl(rhs, cache, depth, budget);
        *truncated |= trunc_b;
        let (b_lo, b_hi) = b?;
        if b_hi > a_lo {
            return None;
        }
        Some((a_lo - b_hi, a_hi - b_lo))
    }

    pub(super) fn derived_const_offset(&self, value: ValueId) -> Option<i64> {
        let mut cache = FxHashMap::default();
        self.derived_const_offset_impl(value, &mut FxHashSet::default(), &mut cache)
            .0
    }

    fn derived_const_offset_impl(
        &self,
        value: ValueId,
        visiting: &mut FxHashSet<ValueId>,
        cache: &mut FxHashMap<ValueId, Option<i64>>,
    ) -> (Option<i64>, bool) {
        if !self.derived_values.contains(&value) {
            return (None, false);
        }
        if let Some(&cached) = cache.get(&value) {
            return (cached, false);
        }
        if visiting.len() >= MAX_OFFSET_QUERY_DEPTH || !visiting.insert(value) {
            return (None, true);
        }

        let (offset, hit_cycle) = if matches!(self.origin, PrivateOrigin::Arg(arg) if arg == value)
        {
            (Some(0), false)
        } else {
            match self.function.dfg.get_value(value) {
                Some(Value::Inst {
                    inst, result_idx, ..
                }) if self.is_origin_inst(*inst) && *result_idx == 0 => (Some(0), false),
                Some(Value::Inst {
                    inst, result_idx, ..
                }) => match self.resolve(*inst) {
                    EvmInstKind::Bitcast(cast) => {
                        self.derived_const_offset_impl(*cast.from(), visiting, cache)
                    }
                    EvmInstKind::IntToPtr(cast) => {
                        self.derived_const_offset_impl(*cast.from(), visiting, cache)
                    }
                    EvmInstKind::PtrToInt(cast) => {
                        self.derived_const_offset_impl(*cast.from(), visiting, cache)
                    }
                    EvmInstKind::Add(add) => {
                        self.add_const_offset(*add.lhs(), *add.rhs(), visiting, cache)
                    }
                    EvmInstKind::Sub(sub) => {
                        self.sub_const_offset(*sub.lhs(), *sub.rhs(), visiting, cache)
                    }
                    EvmInstKind::Uaddo(add) if *result_idx == 0 => {
                        self.add_const_offset(*add.lhs(), *add.rhs(), visiting, cache)
                    }
                    EvmInstKind::Saddo(add) if *result_idx == 0 => {
                        self.add_const_offset(*add.lhs(), *add.rhs(), visiting, cache)
                    }
                    EvmInstKind::Usubo(sub) if *result_idx == 0 => {
                        self.sub_const_offset(*sub.lhs(), *sub.rhs(), visiting, cache)
                    }
                    EvmInstKind::Ssubo(sub) if *result_idx == 0 => {
                        self.sub_const_offset(*sub.lhs(), *sub.rhs(), visiting, cache)
                    }
                    EvmInstKind::Phi(phi) => {
                        let mut args = phi.args().iter();
                        if let Some((first, _)) = args.next() {
                            let (first_off, mut any_cycle) =
                                self.derived_const_offset_impl(*first, visiting, cache);
                            if let Some(first_offset) = first_off {
                                let mut ok = true;
                                for (arg, _) in args {
                                    let (arg_off, cyc) =
                                        self.derived_const_offset_impl(*arg, visiting, cache);
                                    any_cycle |= cyc;
                                    if arg_off != Some(first_offset) {
                                        ok = false;
                                        break;
                                    }
                                }
                                (ok.then_some(first_offset), any_cycle)
                            } else {
                                (None, any_cycle)
                            }
                        } else {
                            (None, false)
                        }
                    }
                    _ => (None, false),
                },
                _ => (None, false),
            }
        };
        visiting.remove(&value);
        if offset.is_some() || !hit_cycle {
            cache.insert(value, offset);
        }
        (offset, hit_cycle)
    }

    fn add_const_offset(
        &self,
        lhs: ValueId,
        rhs: ValueId,
        visiting: &mut FxHashSet<ValueId>,
        cache: &mut FxHashMap<ValueId, Option<i64>>,
    ) -> (Option<i64>, bool) {
        if self.derived_values.contains(&lhs) {
            let (lhs_off, hit_cycle) = self.derived_const_offset_impl(lhs, visiting, cache);
            let rhs_off = value_imm_u32(self.function, rhs).map(i64::from);
            (
                lhs_off.zip(rhs_off).and_then(|(l, r)| l.checked_add(r)),
                hit_cycle,
            )
        } else if self.derived_values.contains(&rhs) {
            let lhs_off = value_imm_u32(self.function, lhs).map(i64::from);
            let (rhs_off, hit_cycle) = self.derived_const_offset_impl(rhs, visiting, cache);
            (
                lhs_off.zip(rhs_off).and_then(|(l, r)| l.checked_add(r)),
                hit_cycle,
            )
        } else {
            (None, false)
        }
    }

    fn sub_const_offset(
        &self,
        lhs: ValueId,
        rhs: ValueId,
        visiting: &mut FxHashSet<ValueId>,
        cache: &mut FxHashMap<ValueId, Option<i64>>,
    ) -> (Option<i64>, bool) {
        let (lhs_off, hit_cycle) = self.derived_const_offset_impl(lhs, visiting, cache);
        let rhs_off = value_imm_u32(self.function, rhs).map(i64::from);
        (
            lhs_off.zip(rhs_off).and_then(|(l, r)| l.checked_sub(r)),
            hit_cycle,
        )
    }

    fn values_are_not_derived<const N: usize>(&self, values: [ValueId; N]) -> bool {
        values
            .into_iter()
            .all(|value| !self.derived_values.contains(&value))
    }

    fn static_overflow_predicate_is_false(
        &self,
        lhs: ValueId,
        rhs: ValueId,
        alloc_size_bytes: u32,
    ) -> Option<()> {
        if !self.value_is_add_of_base(lhs, rhs) {
            return None;
        }

        let offset = u32::try_from(self.derived_const_offset(lhs)?).ok()?;
        (offset <= alloc_size_bytes).then_some(())
    }

    fn inst_derives_address(&self, inst: InstId) -> bool {
        matches!(
            self.resolve(inst),
            EvmInstKind::Bitcast(_)
                | EvmInstKind::IntToPtr(_)
                | EvmInstKind::PtrToInt(_)
                | EvmInstKind::Gep(_)
                | EvmInstKind::Add(_)
                | EvmInstKind::Sub(_)
                | EvmInstKind::Phi(_)
                | EvmInstKind::Uaddo(_)
                | EvmInstKind::Saddo(_)
                | EvmInstKind::Usubo(_)
                | EvmInstKind::Ssubo(_)
        )
    }

    fn checked_overflow_flag(&self, inst: InstId) -> Option<ValueId> {
        match self.resolve(inst) {
            EvmInstKind::Uaddo(_)
            | EvmInstKind::Saddo(_)
            | EvmInstKind::Usubo(_)
            | EvmInstKind::Ssubo(_) => self.function.dfg.inst_results(inst).get(1).copied(),
            _ => None,
        }
    }

    fn checked_overflow_flag_is_private_control(&self, flag: ValueId) -> Option<bool> {
        let mut used = false;
        for block in self.function.layout.iter_block() {
            for user in self.function.layout.iter_inst(block) {
                if !self.inst_uses_value(user, flag) {
                    continue;
                }

                used = true;
                let EvmInstKind::Br(br) = self.resolve(user) else {
                    return None;
                };
                if br.cond() != &flag
                    || self
                        .function
                        .dfg
                        .inst(user)
                        .collect_values()
                        .iter()
                        .any(|value| self.derived_values.contains(value))
                {
                    return None;
                }
            }
        }
        Some(used)
    }

    fn address_overflow_predicate_requires_exact_heap_base(
        &self,
        inst: InstId,
        lhs: ValueId,
        rhs: ValueId,
    ) -> Option<bool> {
        (self.value_is_add_of_base(lhs, rhs) && self.inst_result_uses_are_private_branches(inst))
            .then_some(true)
    }

    fn value_is_add_of_base(&self, value: ValueId, base: ValueId) -> bool {
        if !self.derived_values.contains(&value) || !self.derived_values.contains(&base) {
            return false;
        }

        let Some(Value::Inst { inst, .. }) = self.function.dfg.get_value(value) else {
            return false;
        };
        let EvmInstKind::Add(add) = self.resolve(*inst) else {
            return false;
        };

        (*add.lhs() == base && self.function.dfg.value_is_imm(*add.rhs()))
            || (*add.rhs() == base && self.function.dfg.value_is_imm(*add.lhs()))
    }

    fn inst_result_uses_are_private_branches(&self, inst: InstId) -> bool {
        let [result] = self.function.dfg.inst_results(inst) else {
            return false;
        };

        for block in self.function.layout.iter_block() {
            for user in self.function.layout.iter_inst(block) {
                if user == inst || !self.inst_uses_value(user, *result) {
                    continue;
                }

                let EvmInstKind::Br(br) = self.resolve(user) else {
                    return false;
                };
                if br.cond() != result {
                    return false;
                }
            }
        }

        true
    }

    pub(crate) fn inst_uses_derived_value(&self, inst: InstId) -> bool {
        self.function
            .dfg
            .inst(inst)
            .collect_values()
            .iter()
            .any(|value| self.derived_values.contains(value))
    }

    pub(crate) fn is_derived_value(&self, value: ValueId) -> bool {
        self.derived_values.contains(&value)
    }

    fn value_is_used(&self, value: ValueId) -> bool {
        self.function.layout.iter_block().any(|block| {
            self.function
                .layout
                .iter_inst(block)
                .any(|inst| self.inst_uses_value(inst, value))
        })
    }

    fn inst_uses_value(&self, inst: InstId, value: ValueId) -> bool {
        self.function
            .dfg
            .inst(inst)
            .collect_values()
            .contains(&value)
    }

    fn resolve(&self, inst: InstId) -> EvmInstKind<'_> {
        self.isa
            .inst_set()
            .resolve_inst(self.function.dfg.inst(inst))
    }
}

pub(crate) fn malloc_private_uses_are_compatible_with_fixed_base(
    function: &Function,
    module: &ModuleCtx,
    isa: &Evm,
    malloc: InstId,
    exact_heap_base: bool,
) -> bool {
    let uses = PrivateMallocUseAnalysis::new(function, module, isa, malloc);
    uses.analyze_private_address_uses()
        .is_some_and(|info| !info.requires_exact_heap_base || exact_heap_base)
        || match uses.resolve(malloc) {
            // Bounded memory consumers, such as hashing a private buffer,
            // can also move with the allocation. This proof still rejects
            // storing the allocation's address into the consumed bytes.
            EvmInstKind::EvmMalloc(alloc) => uses
                .analyze_bounded_private_address_uses(*alloc.size(), exact_heap_base)
                .is_some(),
            _ => false,
        }
}
