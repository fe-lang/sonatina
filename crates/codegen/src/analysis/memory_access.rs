use std::ops::ControlFlow;

use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;
use sonatina_ir::{
    AccessKind, AccessLoc, AddressSpaceId, Function, GlobalVariableRef, I256, Immediate,
    InstDowncast, InstId, Type, Value, ValueId,
    inst::{
        arith::{Add, Sub},
        cast::{Bitcast, IntToPtr, PtrToInt},
        control_flow::Phi,
        data::{Alloca, Gep},
        equiv::{InstClassKind, InstKeyExt, OwnedInstKey},
        evm::{EvmKeccak256Words, EvmMalloc},
    },
    types::CompoundType,
};

use crate::{isa::evm::STATIC_BASE, transform::aggregate::shape};

/// A key: a handle to a node interned by `MemoryAccessAnalysis`. Structurally equal keys are
/// one handle, so a key is copied, hashed and compared in constant time, and an expression the
/// IR shares is stored once however often it is used.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ValueKey(u32);

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum KeyNode {
    Imm(Immediate),
    // Exact keyed forwarding is only sound for runtime-invariant leaves. Raw SSA identities are
    // not stable enough across loop backedges or merged control flow: a later store to the same
    // name in the next iteration is a store to another slot. The symbolic leaves are formal
    // arguments and reads of immutable spaces (`KeyNode::ImmutableRead`).
    Arg(ValueId),
    Unary {
        opcode: &'static str,
        result_idx: u16,
        ty: Type,
        arg: ValueKey,
    },
    Binary {
        opcode: &'static str,
        result_idx: u16,
        ty: Type,
        extra_ty: Option<Type>,
        lhs: ValueKey,
        rhs: ValueKey,
    },
    Cast {
        opcode: &'static str,
        result_idx: u16,
        ty: Type,
        arg: ValueKey,
    },
    /// A read of a space nothing writes, such as calldata or code, at an invariant location: it
    /// yields the same value everywhere in a function.
    ImmutableRead {
        space: AddressSpaceId,
        addr: ValueKey,
        bytes: u32,
        ty: Type,
    },
    /// `evm_keccak256_words`, a value of its words alone.
    Keccak256Words {
        words: SmallVec<[ValueKey; 2]>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum BaseObject {
    Alloca(InstId),
    Malloc(InstId),
    Global(GlobalVariableRef),
    Arg(ValueId),
    Absolute(Immediate),
    Unknown(ValueId),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LinearLocKey {
    pub space: AddressSpaceId,
    pub base: BaseObject,
    pub offset: i64,
    pub bytes: u32,
    pub ty: Type,
}

impl LinearLocKey {
    pub fn range(&self) -> LinearRangeKey {
        LinearRangeKey {
            space: self.space,
            base: self.base.clone(),
            offset: self.offset,
            bytes: i64::from(self.bytes),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct LinearRangeKey {
    pub space: AddressSpaceId,
    pub base: BaseObject,
    pub offset: i64,
    pub bytes: i64,
}

impl LinearRangeKey {
    pub fn absolute_interval(&self) -> Option<(i64, i64)> {
        absolute_byte_range(&self.base, self.offset, self.bytes)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RangeCoverage {
    NoOverlap,
    FullyCovered,
    PartiallyCovered {
        before: Option<LinearRangeKey>,
        after: Option<LinearRangeKey>,
    },
    Unknown,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct KeyedLocKey {
    pub space: AddressSpaceId,
    pub key: ValueKey,
    pub bytes: u32,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum TrackedLocKey {
    Linear(LinearLocKey),
    Keyed(KeyedLocKey),
}

impl TrackedLocKey {
    pub fn space(&self) -> AddressSpaceId {
        match self {
            TrackedLocKey::Linear(key) => key.space,
            TrackedLocKey::Keyed(key) => key.space,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AliasResult {
    NoAlias,
    MayAlias,
    MustAlias,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct CanonicalAddr {
    pub(crate) base: BaseObject,
    pub(crate) offset: i64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ExactLocalAddr {
    pub root_alloca: InstId,
    pub offset_bytes: i64,
}

/// How a value's canonical address derives from the address of the operand being resolved.
enum AddrFrame {
    /// The operand's address, displaced by a constant byte offset.
    Offset(i64),
    /// The address all phi operands share, or unknown if they differ. `first` is the first
    /// operand's address once resolved; `rest` holds the operands still to resolve, last first.
    Phi {
        first: Option<CanonicalAddr>,
        rest: SmallVec<[ValueId; 4]>,
    },
}

pub struct MemoryAccessAnalysis {
    canonical_addrs: FxHashMap<ValueId, CanonicalAddr>,
    value_keys: FxHashMap<ValueId, Option<ValueKey>>,
    key_nodes: Vec<KeyNode>,
    key_ids: FxHashMap<KeyNode, ValueKey>,
}

impl MemoryAccessAnalysis {
    pub fn new() -> Self {
        Self {
            canonical_addrs: FxHashMap::default(),
            value_keys: FxHashMap::default(),
            key_nodes: Vec::new(),
            key_ids: FxHashMap::default(),
        }
    }

    /// Forgets what values map to, which an IR rewrite can change. Interned keys stay: the
    /// dataflow states of a pass hold them across rewrites.
    pub fn clear(&mut self) {
        self.canonical_addrs.clear();
        self.value_keys.clear();
    }

    pub fn key_node(&self, key: ValueKey) -> &KeyNode {
        &self.key_nodes[key.0 as usize]
    }

    /// Whether every argument `key` is built from still exists.
    pub fn key_is_live(&self, func: &Function, key: ValueKey) -> bool {
        let mut stack = vec![key];
        let mut seen = FxHashSet::default();
        while let Some(key) = stack.pop() {
            if !seen.insert(key) {
                continue;
            }
            match self.key_node(key) {
                KeyNode::Imm(_) => {}
                KeyNode::Arg(value) => {
                    if !func.dfg.has_value(*value) {
                        return false;
                    }
                }
                KeyNode::Unary { arg, .. }
                | KeyNode::Cast { arg, .. }
                | KeyNode::ImmutableRead { addr: arg, .. } => stack.push(*arg),
                KeyNode::Binary { lhs, rhs, .. } => stack.extend([*lhs, *rhs]),
                KeyNode::Keccak256Words { words } => stack.extend(words.iter().copied()),
            }
        }
        true
    }

    fn intern(&mut self, node: KeyNode) -> ValueKey {
        if let Some(&key) = self.key_ids.get(&node) {
            return key;
        }
        let key = ValueKey(u32::try_from(self.key_nodes.len()).expect("too many keys"));
        self.key_nodes.push(node.clone());
        self.key_ids.insert(node, key);
        key
    }

    pub fn trackable_exact_loc(
        &mut self,
        func: &Function,
        access: &sonatina_ir::MemoryAccess,
    ) -> Option<TrackedLocKey> {
        match &access.loc {
            AccessLoc::LinearExact { addr, bytes, ty } => {
                let addr = self.canonical_linear_addr(func, *addr);
                if matches!(addr.base, BaseObject::Unknown(_)) {
                    return None;
                }
                Some(TrackedLocKey::Linear(LinearLocKey {
                    space: access.space,
                    base: addr.base,
                    offset: addr.offset,
                    bytes: *bytes,
                    ty: *ty,
                }))
            }
            AccessLoc::LinearExactImm { addr, bytes, ty } => {
                Some(TrackedLocKey::Linear(LinearLocKey {
                    space: access.space,
                    base: BaseObject::Absolute(*addr),
                    offset: 0,
                    bytes: *bytes,
                    ty: *ty,
                }))
            }
            AccessLoc::KeyedExact { key, bytes } => Some(TrackedLocKey::Keyed(KeyedLocKey {
                space: access.space,
                key: self.trackable_value_key(func, *key)?,
                bytes: *bytes,
            })),
            AccessLoc::LinearRange { .. } | AccessLoc::WholeSpace | AccessLoc::Unknown => None,
        }
    }

    pub fn trackable_linear_range(
        &mut self,
        func: &Function,
        access: &sonatina_ir::MemoryAccess,
    ) -> Option<LinearRangeKey> {
        let AccessLoc::LinearRange { addr, len } = &access.loc else {
            return None;
        };

        let addr = self.canonical_linear_addr(func, *addr);
        if matches!(addr.base, BaseObject::Unknown(_)) {
            return None;
        }

        let bytes = self.value_const_i64(func, *len)?;
        if bytes < 0 {
            return None;
        }

        Some(LinearRangeKey {
            space: access.space,
            base: addr.base,
            offset: addr.offset,
            bytes,
        })
    }

    pub fn alias(&self, lhs: &TrackedLocKey, rhs: &TrackedLocKey) -> AliasResult {
        match (lhs, rhs) {
            (TrackedLocKey::Linear(lhs), TrackedLocKey::Linear(rhs)) => self.alias_linear(lhs, rhs),
            (TrackedLocKey::Keyed(lhs), TrackedLocKey::Keyed(rhs)) => self.alias_keyed(lhs, rhs),
            (TrackedLocKey::Linear(_), TrackedLocKey::Keyed(_))
            | (TrackedLocKey::Keyed(_), TrackedLocKey::Linear(_)) => AliasResult::NoAlias,
        }
    }

    pub fn range_may_alias_key(&self, range: &LinearRangeKey, key: &TrackedLocKey) -> bool {
        match key {
            TrackedLocKey::Linear(key) => self.ranges_may_alias(range, &key.range()),
            TrackedLocKey::Keyed(_) => false,
        }
    }

    pub fn ranges_may_alias(&self, lhs: &LinearRangeKey, rhs: &LinearRangeKey) -> bool {
        self.write_coverage(lhs, rhs) != RangeCoverage::NoOverlap
    }

    pub fn access_may_alias_key(
        &mut self,
        func: &Function,
        access: &sonatina_ir::MemoryAccess,
        key: &TrackedLocKey,
    ) -> bool {
        if access.space != key.space() {
            return false;
        }

        match (key, &access.loc) {
            (_, AccessLoc::WholeSpace | AccessLoc::Unknown) => true,
            (TrackedLocKey::Linear(_), AccessLoc::LinearRange { .. }) => self
                .trackable_linear_range(func, access)
                .is_none_or(|range| self.range_may_alias_key(&range, key)),
            (TrackedLocKey::Keyed(_), AccessLoc::LinearRange { .. }) => false,
            (TrackedLocKey::Linear(_), AccessLoc::KeyedExact { .. })
            | (
                TrackedLocKey::Keyed(_),
                AccessLoc::LinearExact { .. } | AccessLoc::LinearExactImm { .. },
            ) => false,
            (
                _,
                AccessLoc::LinearExact { .. }
                | AccessLoc::LinearExactImm { .. }
                | AccessLoc::KeyedExact { .. },
            ) => self
                .trackable_exact_loc(func, access)
                .is_none_or(|other| self.alias(key, &other) != AliasResult::NoAlias),
        }
    }

    pub(crate) fn exact_malloc_addr(
        &mut self,
        func: &Function,
        value: ValueId,
    ) -> Option<(InstId, i64)> {
        let canonical = self.canonical_linear_addr(func, value);
        match canonical.base {
            BaseObject::Malloc(root) => Some((root, canonical.offset)),
            _ => None,
        }
    }

    pub fn exact_local_addr(&mut self, func: &Function, value: ValueId) -> Option<ExactLocalAddr> {
        let canonical = self.canonical_linear_addr(func, value);
        let BaseObject::Alloca(root_alloca) = canonical.base else {
            return None;
        };
        Some(ExactLocalAddr {
            root_alloca,
            offset_bytes: canonical.offset,
        })
    }

    fn alias_linear(&self, lhs: &LinearLocKey, rhs: &LinearLocKey) -> AliasResult {
        if lhs.space != rhs.space {
            return AliasResult::NoAlias;
        }

        if let Some(alias) = absolute_linear_alias(lhs, rhs) {
            return alias;
        }

        if reserved_meta_shortcut_applies(
            &lhs.base,
            lhs.offset,
            i64::from(lhs.bytes),
            &rhs.base,
            rhs.offset,
            i64::from(rhs.bytes),
        ) {
            return AliasResult::NoAlias;
        }

        match self.alias_linear_bases(&lhs.base, &rhs.base) {
            AliasResult::MustAlias => self.alias_same_base_linear(lhs, rhs),
            alias => alias,
        }
    }

    fn alias_same_base_linear(&self, lhs: &LinearLocKey, rhs: &LinearLocKey) -> AliasResult {
        let Some(lhs_end) = lhs.offset.checked_add(i64::from(lhs.bytes)) else {
            return AliasResult::MayAlias;
        };
        let Some(rhs_end) = rhs.offset.checked_add(i64::from(rhs.bytes)) else {
            return AliasResult::MayAlias;
        };

        if lhs_end <= rhs.offset || rhs_end <= lhs.offset {
            return AliasResult::NoAlias;
        }

        if lhs.base == rhs.base && lhs.offset == rhs.offset && lhs.bytes == rhs.bytes {
            return AliasResult::MustAlias;
        }

        AliasResult::MayAlias
    }

    fn alias_keyed(&self, lhs: &KeyedLocKey, rhs: &KeyedLocKey) -> AliasResult {
        if lhs.space != rhs.space {
            return AliasResult::NoAlias;
        }

        if lhs.key == rhs.key && lhs.bytes == rhs.bytes {
            return AliasResult::MustAlias;
        }

        match (self.key_node(lhs.key), self.key_node(rhs.key)) {
            (KeyNode::Imm(lhs), KeyNode::Imm(rhs)) if lhs != rhs => AliasResult::NoAlias,
            _ => AliasResult::MayAlias,
        }
    }

    /// How much of `range` a write of all of `write` overwrites.
    pub fn write_coverage(&self, range: &LinearRangeKey, write: &LinearRangeKey) -> RangeCoverage {
        if range.space != write.space || range.bytes == 0 || write.bytes == 0 {
            return RangeCoverage::NoOverlap;
        }

        if let Some(((range_start, range_end), (write_start, write_end))) =
            range.absolute_interval().zip(write.absolute_interval())
        {
            return self.coverage_from_intervals(
                range,
                range_start,
                range_end,
                write_start,
                write_end,
            );
        }

        if reserved_meta_shortcut_applies(
            &range.base,
            range.offset,
            range.bytes,
            &write.base,
            write.offset,
            write.bytes,
        ) {
            return RangeCoverage::NoOverlap;
        }

        match self.alias_linear_bases(&range.base, &write.base) {
            AliasResult::NoAlias => RangeCoverage::NoOverlap,
            AliasResult::MayAlias => RangeCoverage::Unknown,
            AliasResult::MustAlias => range
                .offset
                .checked_add(range.bytes)
                .zip(write.offset.checked_add(write.bytes))
                .map_or(RangeCoverage::Unknown, |(range_end, write_end)| {
                    self.coverage_from_intervals(
                        range,
                        range.offset,
                        range_end,
                        write.offset,
                        write_end,
                    )
                }),
        }
    }

    fn coverage_from_intervals(
        &self,
        range: &LinearRangeKey,
        range_start: i64,
        range_end: i64,
        key_start: i64,
        key_end: i64,
    ) -> RangeCoverage {
        if !byte_ranges_overlap(range_start, range_end, key_start, key_end) {
            return RangeCoverage::NoOverlap;
        }

        if key_start <= range_start && range_end <= key_end {
            return RangeCoverage::FullyCovered;
        }

        let before = if range_start < key_start {
            let bytes = match key_start.checked_sub(range_start) {
                Some(bytes) => bytes,
                None => return RangeCoverage::Unknown,
            };
            Some(LinearRangeKey {
                space: range.space,
                base: range.base.clone(),
                offset: range.offset,
                bytes,
            })
        } else {
            None
        };
        let after = if key_end < range_end {
            let delta = match key_end.checked_sub(range_start) {
                Some(delta) => delta,
                None => return RangeCoverage::Unknown,
            };
            let bytes = match range_end.checked_sub(key_end) {
                Some(bytes) => bytes,
                None => return RangeCoverage::Unknown,
            };
            let offset = match range.offset.checked_add(delta) {
                Some(offset) => offset,
                None => return RangeCoverage::Unknown,
            };
            Some(LinearRangeKey {
                space: range.space,
                base: range.base.clone(),
                offset,
                bytes,
            })
        } else {
            None
        };

        RangeCoverage::PartiallyCovered { before, after }
    }

    fn alias_linear_bases(&self, lhs: &BaseObject, rhs: &BaseObject) -> AliasResult {
        match (lhs, rhs) {
            _ if lhs == rhs => AliasResult::MustAlias,
            (BaseObject::Alloca(a), BaseObject::Alloca(b)) if a != b => AliasResult::NoAlias,
            (BaseObject::Alloca(_), BaseObject::Global(_))
            | (BaseObject::Global(_), BaseObject::Alloca(_))
            | (BaseObject::Alloca(_), BaseObject::Arg(_))
            | (BaseObject::Arg(_), BaseObject::Alloca(_))
            | (BaseObject::Alloca(_), BaseObject::Malloc(_))
            | (BaseObject::Malloc(_), BaseObject::Alloca(_))
            | (BaseObject::Global(_), BaseObject::Malloc(_))
            | (BaseObject::Malloc(_), BaseObject::Global(_)) => AliasResult::NoAlias,
            (BaseObject::Global(a), BaseObject::Global(b)) if a != b => AliasResult::NoAlias,
            (BaseObject::Malloc(a), BaseObject::Malloc(b)) if a != b => AliasResult::NoAlias,
            (BaseObject::Unknown(_), _) | (_, BaseObject::Unknown(_)) => AliasResult::MayAlias,
            _ => AliasResult::MayAlias,
        }
    }

    pub(crate) fn canonical_linear_addr(
        &mut self,
        func: &Function,
        addr: ValueId,
    ) -> CanonicalAddr {
        // A depth-first walk over the values each address is derived from. Address chains through
        // phis and arithmetic can be arbitrarily long, so pending values live on an explicit stack
        // rather than the call stack. A value reached again while it is still being resolved is on
        // a cycle, and its address is unknown.
        let mut visiting = FxHashSet::default();
        let mut frames: Vec<(ValueId, AddrFrame)> = Vec::new();
        let mut next = addr;
        loop {
            let mut canonical = if let Some(canonical) = self.canonical_addrs.get(&next) {
                canonical.clone()
            } else if !visiting.insert(next) {
                CanonicalAddr::unknown(next)
            } else {
                match self.canonical_addr_step(func, next) {
                    ControlFlow::Break(canonical) => {
                        visiting.remove(&next);
                        self.canonical_addrs.insert(next, canonical.clone());
                        canonical
                    }
                    ControlFlow::Continue((operand, frame)) => {
                        frames.push((next, frame));
                        next = operand;
                        continue;
                    }
                }
            };

            // Hand the resolved address to the values waiting on it.
            loop {
                let Some((value, frame)) = frames.last_mut() else {
                    return canonical;
                };
                let value = *value;
                let resolved = match frame {
                    AddrFrame::Offset(offset) => canonical
                        .with_offset(*offset)
                        .unwrap_or_else(|| CanonicalAddr::unknown(value)),
                    AddrFrame::Phi { first, rest } => {
                        if first.as_ref().is_some_and(|first| *first != canonical) {
                            CanonicalAddr::unknown(value)
                        } else if let Some(operand) = rest.pop() {
                            first.get_or_insert(canonical);
                            next = operand;
                            break;
                        } else {
                            first.take().unwrap_or(canonical)
                        }
                    }
                };
                frames.pop();
                visiting.remove(&value);
                self.canonical_addrs.insert(value, resolved.clone());
                canonical = resolved;
            }
        }
    }

    /// Resolves `value`'s canonical address directly, or continues with the operand the address
    /// derives from.
    fn canonical_addr_step(
        &self,
        func: &Function,
        value: ValueId,
    ) -> ControlFlow<CanonicalAddr, (ValueId, AddrFrame)> {
        let inst = match func.dfg.get_value(value) {
            Some(Value::Immediate { imm, .. }) => {
                return ControlFlow::Break(CanonicalAddr {
                    base: BaseObject::Absolute(*imm),
                    offset: 0,
                });
            }
            Some(Value::Global { gv, .. }) => {
                return ControlFlow::Break(CanonicalAddr {
                    base: BaseObject::Global(*gv),
                    offset: 0,
                });
            }
            Some(Value::Arg { .. }) => {
                return ControlFlow::Break(CanonicalAddr {
                    base: BaseObject::Arg(value),
                    offset: 0,
                });
            }
            Some(Value::Inst { inst, .. }) => *inst,
            Some(Value::Zero { .. }) | None => {
                return ControlFlow::Break(CanonicalAddr::unknown(value));
            }
        };
        let inst_data = func.dfg.inst(inst);
        let is = func.inst_set();

        if <&Alloca as InstDowncast>::downcast(is, inst_data).is_some() {
            return ControlFlow::Break(CanonicalAddr {
                base: BaseObject::Alloca(inst),
                offset: 0,
            });
        }

        if <&EvmMalloc as InstDowncast>::downcast(is, inst_data).is_some() {
            return ControlFlow::Break(CanonicalAddr {
                base: BaseObject::Malloc(inst),
                offset: 0,
            });
        }

        if let Some(gep) = <&Gep as InstDowncast>::downcast(is, inst_data)
            && let Some((&base, indices)) = gep.values().split_first()
            && let Some(offset) = self.const_gep_offset(func, base, indices)
        {
            return ControlFlow::Continue((base, AddrFrame::Offset(offset)));
        }

        if let Some(bitcast) = <&Bitcast as InstDowncast>::downcast(is, inst_data) {
            return ControlFlow::Continue((*bitcast.from(), AddrFrame::Offset(0)));
        }

        if let Some(int_to_ptr) = <&IntToPtr as InstDowncast>::downcast(is, inst_data) {
            return ControlFlow::Continue((*int_to_ptr.from(), AddrFrame::Offset(0)));
        }

        if let Some(ptr_to_int) = <&PtrToInt as InstDowncast>::downcast(is, inst_data) {
            return ControlFlow::Continue((*ptr_to_int.from(), AddrFrame::Offset(0)));
        }

        if let Some(add) = <&Add as InstDowncast>::downcast(is, inst_data) {
            if let Some(offset) = self.value_const_i64(func, *add.rhs()) {
                return ControlFlow::Continue((*add.lhs(), AddrFrame::Offset(offset)));
            }
            if let Some(offset) = self.value_const_i64(func, *add.lhs()) {
                return ControlFlow::Continue((*add.rhs(), AddrFrame::Offset(offset)));
            }
        }

        // A representable operand can have an unrepresentable negation. Such displacements must
        // remain unknown to the address analysis.
        if let Some(sub) = <&Sub as InstDowncast>::downcast(is, inst_data)
            && let Some(offset) = self
                .value_const_i64(func, *sub.rhs())
                .and_then(i64::checked_neg)
        {
            return ControlFlow::Continue((*sub.lhs(), AddrFrame::Offset(offset)));
        }

        if let Some(phi) = <&Phi as InstDowncast>::downcast(is, inst_data)
            && let Some((&(first, _), rest)) = phi.args().split_first()
        {
            let rest = rest.iter().rev().map(|&(arg, _)| arg).collect();
            return ControlFlow::Continue((first, AddrFrame::Phi { first: None, rest }));
        }

        ControlFlow::Break(CanonicalAddr::unknown(value))
    }

    fn trackable_value_key(&mut self, func: &Function, value: ValueId) -> Option<ValueKey> {
        self.trackable_value_key_rec(func, value, &mut FxHashSet::default())
    }

    fn trackable_value_key_rec(
        &mut self,
        func: &Function,
        value: ValueId,
        visiting: &mut FxHashSet<ValueId>,
    ) -> Option<ValueKey> {
        if let Some(&key) = self.value_keys.get(&value) {
            return key;
        }

        if !visiting.insert(value) {
            return None;
        }

        // `None` means the value cannot be rebuilt from runtime-invariant leaves and must stay
        // out of exact keyed forwarding. Structural expression equality is not enough once phi
        // nodes or loop-carried values can vary across executions.
        let key = match func.dfg.get_value(value) {
            Some(Value::Immediate { imm, .. }) => Some(self.intern(KeyNode::Imm(*imm))),
            Some(Value::Arg { .. }) => Some(self.intern(KeyNode::Arg(value))),
            Some(Value::Inst {
                inst,
                result_idx,
                ty,
            }) => self.inst_value_key(func, *inst, *result_idx, *ty, visiting),
            Some(Value::Global { .. } | Value::Zero { .. }) | None => None,
        };

        visiting.remove(&value);
        self.value_keys.insert(value, key);
        key
    }

    fn inst_value_key(
        &mut self,
        func: &Function,
        inst: InstId,
        result_idx: u16,
        ty: Type,
        visiting: &mut FxHashSet<ValueId>,
    ) -> Option<ValueKey> {
        let results = func.dfg.try_inst_results(inst)?;
        let result_tys = results
            .iter()
            .map(|&result| {
                func.dfg
                    .get_value(result)
                    .map(|_| func.dfg.value_ty(result))
            })
            .collect::<Option<Vec<_>>>();
        let result_tys = result_tys?;
        let inst_data = func.dfg.get_inst(inst)?;
        let key = inst_data.owned_key(&result_tys);

        match key.kind() {
            InstClassKind::Unary(_) => {
                let arg = key
                    .unary_arg()
                    .and_then(|arg| self.trackable_value_key_rec(func, arg, visiting))?;
                Some(self.intern(KeyNode::Unary {
                    opcode: key.opcode_text(),
                    result_idx,
                    ty,
                    arg,
                }))
            }
            InstClassKind::Binary(_) => {
                let (lhs, rhs) = key.binary_args()?;
                let mut lhs = self.trackable_value_key_rec(func, lhs, visiting)?;
                let mut rhs = self.trackable_value_key_rec(func, rhs, visiting)?;
                if key.is_commutative_binary() && rhs < lhs {
                    std::mem::swap(&mut lhs, &mut rhs);
                }
                Some(self.intern(KeyNode::Binary {
                    opcode: key.opcode_text(),
                    result_idx,
                    ty,
                    extra_ty: key.extra_ty(),
                    lhs,
                    rhs,
                }))
            }
            InstClassKind::Cast(_) => {
                let (arg, _) = key.cast_arg_ty()?;
                let arg = self.trackable_value_key_rec(func, arg, visiting)?;
                Some(self.intern(KeyNode::Cast {
                    opcode: key.opcode_text(),
                    result_idx,
                    ty,
                    arg,
                }))
            }
            InstClassKind::Phi => {
                let phi_args = key.phi_args()?;
                let mut args = phi_args
                    .iter()
                    .map(|(arg, _)| self.trackable_value_key_rec(func, *arg, visiting));
                let first = args.next().flatten()?;
                if args.all(|arg| arg == Some(first)) {
                    Some(first)
                } else {
                    None
                }
            }
            InstClassKind::Opaque => self.opaque_value_key(func, inst, &key, visiting),
        }
    }

    /// The key of a single-result opaque instruction whose operands determine its result within
    /// a function: a word hash, or a must-happen exact read of an immutable space.
    fn opaque_value_key(
        &mut self,
        func: &Function,
        inst: InstId,
        key: &OwnedInstKey,
        visiting: &mut FxHashSet<ValueId>,
    ) -> Option<ValueKey> {
        if key.result_tys().len() != 1 {
            return None;
        }
        if func.dfg.downcast::<&EvmKeccak256Words>(inst).is_some() {
            let words = key
                .values()
                .iter()
                .map(|&word| self.trackable_value_key_rec(func, word, visiting))
                .collect::<Option<_>>()?;
            return Some(self.intern(KeyNode::Keccak256Words { words }));
        }

        let effects = func.dfg.effects(inst);
        let [access] = effects.accesses.as_slice() else {
            return None;
        };
        if !effects.other.is_empty()
            || access.kind != AccessKind::Read
            || !access.must_happen
            || !func.ctx().address_spaces().desc(access.space).immutable
        {
            return None;
        }
        let (addr, bytes, ty) = match access.loc {
            AccessLoc::LinearExact { addr, bytes, ty } => (
                self.trackable_value_key_rec(func, addr, visiting)?,
                bytes,
                ty,
            ),
            AccessLoc::LinearExactImm { addr, bytes, ty } => {
                (self.intern(KeyNode::Imm(addr)), bytes, ty)
            }
            _ => return None,
        };
        Some(self.intern(KeyNode::ImmutableRead {
            space: access.space,
            addr,
            bytes,
            ty,
        }))
    }

    fn const_gep_offset(&self, func: &Function, base: ValueId, indices: &[ValueId]) -> Option<i64> {
        func.dfg.get_value(base)?;
        let mut current_ty = func.dfg.value_ty(base);
        if !current_ty.is_pointer(func.ctx()) {
            return None;
        }

        let mut total = 0i64;
        for &idx_value in indices {
            let idx = self.value_const_i64(func, idx_value)?;
            match current_ty.resolve_compound(func.ctx())? {
                CompoundType::Ptr(elem_ty) => {
                    let elem_size = i64::try_from(func.ctx().size_of_unchecked(elem_ty)).ok()?;
                    total = total.checked_add(elem_size.checked_mul(idx)?)?;
                    current_ty = elem_ty;
                }
                CompoundType::Array { elem, .. } => {
                    let elem_size = i64::try_from(func.ctx().size_of_unchecked(elem)).ok()?;
                    total = total.checked_add(elem_size.checked_mul(idx)?)?;
                    current_ty = elem;
                }
                CompoundType::Struct(s) => {
                    let idx = usize::try_from(idx).ok()?;
                    let (field_offset, field_ty) =
                        shape::struct_field_offset_bytes(&s.fields, s.packed, idx, func.ctx())?;
                    total = total.checked_add(i64::from(field_offset))?;
                    current_ty = field_ty;
                }
                CompoundType::Enum(_)
                | CompoundType::ObjRef(_)
                | CompoundType::ConstRef(_)
                | CompoundType::Func { .. } => {
                    return None;
                }
            }
        }

        Some(total)
    }

    fn value_const_i64(&self, func: &Function, value: ValueId) -> Option<i64> {
        func.dfg.get_value(value)?;
        immediate_i64(func.dfg.value_imm(value)?)
    }
}

impl Default for MemoryAccessAnalysis {
    fn default() -> Self {
        Self::new()
    }
}

impl CanonicalAddr {
    fn unknown(value: ValueId) -> Self {
        Self {
            base: BaseObject::Unknown(value),
            offset: 0,
        }
    }

    fn with_offset(mut self, delta: i64) -> Option<Self> {
        self.offset = self.offset.checked_add(delta)?;
        Some(self)
    }
}

pub(crate) fn absolute_byte_range(
    base: &BaseObject,
    offset: i64,
    bytes: i64,
) -> Option<(i64, i64)> {
    let BaseObject::Absolute(base) = base else {
        return None;
    };

    let start = immediate_i64(*base)?.checked_add(offset)?;
    let end = start.checked_add(bytes)?;
    Some((start, end))
}

fn absolute_linear_alias(lhs: &LinearLocKey, rhs: &LinearLocKey) -> Option<AliasResult> {
    let ((lhs_start, lhs_end), (rhs_start, rhs_end)) =
        absolute_byte_range(&lhs.base, lhs.offset, i64::from(lhs.bytes)).zip(
            absolute_byte_range(&rhs.base, rhs.offset, i64::from(rhs.bytes)),
        )?;

    Some(
        if !byte_ranges_overlap(lhs_start, lhs_end, rhs_start, rhs_end) {
            AliasResult::NoAlias
        } else if lhs_start == rhs_start && lhs_end == rhs_end {
            AliasResult::MustAlias
        } else {
            AliasResult::MayAlias
        },
    )
}

/// The range of an access at a literal address in `[0, 0xa0)`, which no
/// allocation overlaps (`docs/memory.md`, E2). Alias queries see allocations
/// only before machine lowering, where they are still `Alloca`/`Malloc`
/// bases. There a defined access with no allocation origin lies in the fixed
/// region, and the backend keeps every allocation off it: a literal range is
/// reserved exactly, any other one below the arena floor. That holds for any
/// declared region, so the bound is the default region, not the module's: it
/// only keeps undeclared literal accesses above `0xa0`, which E2 does not
/// define, out of the shortcut.
fn reserved_evm_meta_interval(base: &BaseObject, offset: i64, bytes: i64) -> Option<(i64, i64)> {
    let (start, end) = absolute_byte_range(base, offset, bytes)?;
    (end <= i64::from(STATIC_BASE)).then_some((start, end))
}

fn reserved_meta_shortcut_applies(
    lhs_base: &BaseObject,
    lhs_offset: i64,
    lhs_bytes: i64,
    rhs_base: &BaseObject,
    rhs_offset: i64,
    rhs_bytes: i64,
) -> bool {
    reserved_evm_meta_interval(lhs_base, lhs_offset, lhs_bytes)
        .is_some_and(|_| allocator_managed_access_cannot_reach_reserved_meta(rhs_base, rhs_offset))
        || reserved_evm_meta_interval(rhs_base, rhs_offset, rhs_bytes).is_some_and(|_| {
            allocator_managed_access_cannot_reach_reserved_meta(lhs_base, lhs_offset)
        })
}

fn is_allocator_managed_base(base: &BaseObject) -> bool {
    matches!(base, BaseObject::Alloca(_) | BaseObject::Malloc(_))
}

fn allocator_managed_access_cannot_reach_reserved_meta(base: &BaseObject, offset: i64) -> bool {
    is_allocator_managed_base(base) && offset >= 0
}

fn byte_ranges_overlap(lhs_start: i64, lhs_end: i64, rhs_start: i64, rhs_end: i64) -> bool {
    lhs_start < rhs_end && rhs_start < lhs_end
}

fn immediate_i64(imm: Immediate) -> Option<i64> {
    let value = imm.as_i256();
    if value < I256::from(i64::MIN) || value > I256::from(i64::MAX) {
        return None;
    }

    Some(value.trunc_to_i64())
}

#[cfg(test)]
mod tests {
    use super::*;
    use smallvec::smallvec;
    use sonatina_ir::{
        AccessKind, AccessLoc, MemoryAccess, Type,
        builder::{FunctionBuilder, test_util::*},
        func_cursor::InstInserter,
        inst::{
            arith::Add,
            cast::{Bitcast, PtrToInt},
            control_flow::{Br, Jump, Return},
            data::{Alloca, Gep, Mload},
            evm::{EvmMalloc, EvmSload, EvmUaddsat},
        },
        isa::Isa,
    };

    /// Keys are interned: compare them only through the analysis that made them.
    fn single_key(
        analysis: &mut MemoryAccessAnalysis,
        func: &Function,
        inst: InstId,
    ) -> TrackedLocKey {
        maybe_single_key(analysis, func, inst).expect("access should be trackable")
    }

    fn maybe_single_key(
        analysis: &mut MemoryAccessAnalysis,
        func: &Function,
        inst: InstId,
    ) -> Option<TrackedLocKey> {
        let effects = func.dfg.effects(inst);
        let access = effects.accesses.first().expect("expected one access");
        analysis.trackable_exact_loc(func, access)
    }

    fn range_access(space: AddressSpaceId, addr: ValueId, len: ValueId) -> MemoryAccess {
        MemoryAccess {
            space,
            kind: AccessKind::Read,
            must_happen: false,
            loc: AccessLoc::LinearRange { addr, len },
        }
    }

    fn exact_imm_access(space: AddressSpaceId, addr: Immediate) -> MemoryAccess {
        MemoryAccess {
            space,
            kind: AccessKind::Read,
            must_happen: true,
            loc: AccessLoc::LinearExactImm {
                addr,
                bytes: 32,
                ty: Type::I256,
            },
        }
    }

    #[derive(Clone, Copy)]
    enum AllocatorBaseKind {
        Alloca,
        Malloc,
    }

    fn insert_allocator_base<I>(
        builder: &mut FunctionBuilder<InstInserter>,
        is: &I,
        kind: AllocatorBaseKind,
        ptr_ty: Type,
    ) -> ValueId
    where
        I: sonatina_ir::InstSetBase
            + sonatina_ir::HasInst<Alloca>
            + sonatina_ir::HasInst<EvmMalloc>,
    {
        match kind {
            AllocatorBaseKind::Alloca => {
                builder.insert_inst_with(|| Alloca::new(is, Type::I8), ptr_ty)
            }
            AllocatorBaseKind::Malloc => {
                let size = builder.make_imm_value(I256::from(32));
                builder.insert_inst_with(|| EvmMalloc::new(is, size), ptr_ty)
            }
        }
    }

    fn insert_allocator_offset_ptr<I>(
        builder: &mut FunctionBuilder<InstInserter>,
        is: &I,
        kind: AllocatorBaseKind,
        ptr_ty: Type,
        offset: i64,
    ) -> ValueId
    where
        I: sonatina_ir::InstSetBase
            + sonatina_ir::HasInst<Add>
            + sonatina_ir::HasInst<Sub>
            + sonatina_ir::HasInst<Alloca>
            + sonatina_ir::HasInst<IntToPtr>
            + sonatina_ir::HasInst<PtrToInt>
            + sonatina_ir::HasInst<EvmMalloc>,
    {
        let addr = insert_allocator_base(builder, is, kind, ptr_ty);
        if offset == 0 {
            return addr;
        }

        let addr_i256 =
            builder.insert_inst_with(|| PtrToInt::new(is, addr, Type::I256), Type::I256);
        let delta = builder.make_imm_value(I256::from(offset.unsigned_abs()));
        let shifted = if offset > 0 {
            builder.insert_inst_with(|| Add::new(is, addr_i256, delta), Type::I256)
        } else {
            builder.insert_inst_with(|| Sub::new(is, addr_i256, delta), Type::I256)
        };
        builder.insert_inst_with(|| IntToPtr::new(is, shifted, ptr_ty), ptr_ty)
    }

    #[test]
    fn subtraction_canonicalization_checks_signed_displacement_bounds() {
        for kind in [AllocatorBaseKind::Alloca, AllocatorBaseKind::Malloc] {
            for (delta, expected) in [
                (i64::MIN, None),
                (i64::MIN + 1, Some(i64::MAX)),
                (i64::MAX, Some(i64::MIN + 1)),
                (-32, Some(32)),
                (32, Some(-32)),
            ] {
                let mb = test_module_builder();
                let (evm, mut builder) = test_func_builder(&mb, &[], Type::Unit);
                let is = evm.inst_set();
                let block = builder.append_block();
                builder.switch_to_block(block);
                let ptr_ty = builder.ptr_type(Type::I8);
                let base = insert_allocator_base(&mut builder, is, kind, ptr_ty);
                let addr =
                    builder.insert_inst_with(|| PtrToInt::new(is, base, Type::I256), Type::I256);
                let delta_value = builder.make_imm_value(I256::from(delta));
                let shifted =
                    builder.insert_inst_with(|| Sub::new(is, addr, delta_value), Type::I256);
                builder.insert_inst_no_result_with(|| Return::new_unit(is));
                builder.seal_all();
                let mut analysis = MemoryAccessAnalysis::new();
                let canonical = analysis.canonical_linear_addr(&builder.func, shifted);
                if let Some(offset) = expected {
                    assert_eq!(
                        canonical.base,
                        analysis.canonical_linear_addr(&builder.func, base).base
                    );
                    assert_eq!(canonical.offset, offset, "delta {delta}");
                } else {
                    assert_eq!(canonical, CanonicalAddr::unknown(shifted));
                }
            }
        }
    }

    #[test]
    fn alias_distinguishes_allocas() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[], Type::Unit);
        let is = evm.inst_set();

        let block = builder.append_block();
        builder.switch_to_block(block);

        let ptr_ty = builder.ptr_type(Type::I256);
        let addr0 = builder.insert_inst_with(|| Alloca::new(is, Type::I256), ptr_ty);
        let addr1 = builder.insert_inst_with(|| Alloca::new(is, Type::I256), ptr_ty);
        let load0 = builder.insert_inst_with(|| Mload::new(is, addr0, Type::I256), Type::I256);
        let load1 = builder.insert_inst_with(|| Mload::new(is, addr1, Type::I256), Type::I256);
        let _ = (load0, load1);
        builder.insert_inst_no_result_with(|| Return::new_unit(is));
        builder.seal_all();

        let insts: Vec<_> = builder.func.layout.iter_inst(block).collect();
        let mut analysis = MemoryAccessAnalysis::new();
        let key0 = single_key(&mut analysis, &builder.func, insts[2]);
        let key1 = single_key(&mut analysis, &builder.func, insts[3]);

        assert_eq!(analysis.alias(&key0, &key1), AliasResult::NoAlias);
    }

    #[test]
    fn keyed_immediates_must_and_do_not_alias() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[], Type::Unit);
        let is = evm.inst_set();

        let block = builder.append_block();
        builder.switch_to_block(block);

        let k0 = builder.make_imm_value(1i32);
        let k1 = builder.make_imm_value(2i32);
        let load0 = builder.insert_inst_with(|| EvmSload::new(is, k0), Type::I256);
        let load1 = builder.insert_inst_with(|| EvmSload::new(is, k0), Type::I256);
        let load2 = builder.insert_inst_with(|| EvmSload::new(is, k1), Type::I256);
        let _ = (load0, load1, load2);
        builder.insert_inst_no_result_with(|| Return::new_unit(is));
        builder.seal_all();

        let insts: Vec<_> = builder.func.layout.iter_inst(block).collect();
        let mut analysis = MemoryAccessAnalysis::new();
        let key0 = single_key(&mut analysis, &builder.func, insts[0]);
        let key1 = single_key(&mut analysis, &builder.func, insts[1]);
        let key2 = single_key(&mut analysis, &builder.func, insts[2]);

        assert_eq!(analysis.alias(&key0, &key1), AliasResult::MustAlias);
        assert_eq!(analysis.alias(&key0, &key2), AliasResult::NoAlias);
    }

    #[test]
    fn exact_local_addr_tracks_constant_gep_cast_chains() {
        let mb = test_module_builder();
        let arr_ty = mb.declare_array_type(Type::I256, 8);
        let ptr_ty = mb.ptr_type(arr_ty);
        let elem_ptr_ty = mb.ptr_type(Type::I256);
        let (evm, mut builder) = test_func_builder(&mb, &[], Type::Unit);
        let is = evm.inst_set();

        let block = builder.append_block();
        builder.switch_to_block(block);

        let base = builder.insert_inst_with(|| Alloca::new(is, arr_ty), ptr_ty);
        let zero = builder.make_imm_value(I256::from(0u8));
        let two = builder.make_imm_value(I256::from(2u8));
        let gep =
            builder.insert_inst_with(|| Gep::new(is, smallvec![base, zero, two]), elem_ptr_ty);
        let widened = builder.insert_inst_with(|| Bitcast::new(is, gep, ptr_ty), ptr_ty);
        let addr = builder.insert_inst_with(|| PtrToInt::new(is, widened, Type::I256), Type::I256);
        builder.insert_inst_no_result_with(|| Return::new_unit(is));
        builder.seal_all();

        let mut analysis = MemoryAccessAnalysis::new();
        let exact = analysis
            .exact_local_addr(&builder.func, addr)
            .expect("expected exact local addr");

        let alloca_inst = builder
            .func
            .layout
            .iter_inst(block)
            .find(|&inst| builder.func.dfg.inst_result(inst) == Some(base))
            .expect("alloca inst exists");
        assert_eq!(exact.root_alloca, alloca_inst);
        assert_eq!(exact.offset_bytes, 64);
    }

    #[test]
    fn exact_local_addr_follows_long_address_chains() {
        // Each step adds a value to resolve before reaching the alloca, far more than the native
        // stack could hold as nested calls.
        const STEPS: i64 = 100_000;
        let mb = test_module_builder();
        let ptr_ty = mb.ptr_type(Type::I256);
        let (evm, mut builder) = test_func_builder(&mb, &[], Type::Unit);
        let is = evm.inst_set();
        let block = builder.append_block();
        builder.switch_to_block(block);

        let base = builder.insert_inst_with(|| Alloca::new(is, Type::I256), ptr_ty);
        let one = builder.make_imm_value(I256::from(1));
        let mut addr = builder.insert_inst_with(|| PtrToInt::new(is, base, Type::I256), Type::I256);
        for _ in 0..STEPS {
            addr = builder.insert_inst_with(|| Add::new(is, addr, one), Type::I256);
        }
        builder.insert_inst_no_result_with(|| Return::new_unit(is));
        builder.seal_all();

        let exact = MemoryAccessAnalysis::new()
            .exact_local_addr(&builder.func, addr)
            .expect("expected exact local addr");
        assert_eq!(exact.offset_bytes, STEPS);
    }

    #[test]
    fn exact_local_addr_accepts_identical_phi_paths() {
        let mb = test_module_builder();
        let ptr_ty = mb.ptr_type(Type::I256);
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I1], Type::Unit);
        let is = evm.inst_set();
        let entry = builder.append_block();
        let left = builder.append_block();
        let right = builder.append_block();
        let join = builder.append_block();

        builder.switch_to_block(entry);
        let base = builder.insert_inst_with(|| Alloca::new(is, Type::I256), ptr_ty);
        let cond = builder.args()[0];
        builder.insert_inst_no_result_with(|| Br::new(is, cond, left, right));

        builder.switch_to_block(left);
        builder.insert_inst_no_result_with(|| Jump::new(is, join));

        builder.switch_to_block(right);
        builder.insert_inst_no_result_with(|| Jump::new(is, join));

        builder.switch_to_block(join);
        let phi = builder.insert_inst_with(
            || Phi::new(is, smallvec![(base, left), (base, right)]),
            ptr_ty,
        );
        let addr = builder.insert_inst_with(|| PtrToInt::new(is, phi, Type::I256), Type::I256);
        builder.insert_inst_no_result_with(|| Return::new_unit(is));
        builder.seal_all();

        let mut analysis = MemoryAccessAnalysis::new();
        let exact = analysis
            .exact_local_addr(&builder.func, addr)
            .expect("expected exact local addr");

        let alloca_inst = builder
            .func
            .layout
            .iter_inst(entry)
            .find(|&inst| builder.func.dfg.inst_result(inst) == Some(base))
            .expect("alloca inst exists");
        assert_eq!(exact.root_alloca, alloca_inst);
        assert_eq!(exact.offset_bytes, 0);
    }

    #[test]
    fn exact_local_addr_rejects_loaded_local_pointers() {
        let mb = test_module_builder();
        let ptr_ty = mb.ptr_type(Type::I256);
        let slot_ptr_ty = mb.ptr_type(ptr_ty);
        let (evm, mut builder) = test_func_builder(&mb, &[], Type::Unit);
        let is = evm.inst_set();

        let block = builder.append_block();
        builder.switch_to_block(block);

        let slot = builder.insert_inst_with(|| Alloca::new(is, ptr_ty), slot_ptr_ty);
        let loaded = builder.insert_inst_with(|| Mload::new(is, slot, ptr_ty), ptr_ty);
        let addr = builder.insert_inst_with(|| PtrToInt::new(is, loaded, Type::I256), Type::I256);
        builder.insert_inst_no_result_with(|| Return::new_unit(is));
        builder.seal_all();

        assert_eq!(
            MemoryAccessAnalysis::new().exact_local_addr(&builder.func, addr),
            None
        );
    }

    #[test]
    fn pointer_args_stay_may_alias() {
        let mb = test_module_builder();
        let ptr_ty = mb.ptr_type(Type::I256);
        let (evm, mut builder) = test_func_builder(&mb, &[ptr_ty, ptr_ty], Type::Unit);
        let is = evm.inst_set();

        let block = builder.append_block();
        builder.switch_to_block(block);

        let arg0 = builder.args()[0];
        let arg1 = builder.args()[1];
        let load0 = builder.insert_inst_with(|| Mload::new(is, arg0, Type::I256), Type::I256);
        let load1 = builder.insert_inst_with(|| Mload::new(is, arg1, Type::I256), Type::I256);
        let _ = (load0, load1);
        builder.insert_inst_no_result_with(|| Return::new_unit(is));
        builder.seal_all();

        let insts: Vec<_> = builder.func.layout.iter_inst(block).collect();
        let mut analysis = MemoryAccessAnalysis::new();
        let key0 = single_key(&mut analysis, &builder.func, insts[0]);
        let key1 = single_key(&mut analysis, &builder.func, insts[1]);

        assert_eq!(analysis.alias(&key0, &key1), AliasResult::MayAlias);
    }

    #[test]
    fn different_spaces_do_not_alias() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[], Type::Unit);
        let is = evm.inst_set();

        let block = builder.append_block();
        builder.switch_to_block(block);

        let ptr_ty = builder.ptr_type(Type::I256);
        let addr = builder.insert_inst_with(|| Alloca::new(is, Type::I256), ptr_ty);
        let mload = builder.insert_inst_with(|| Mload::new(is, addr, Type::I256), Type::I256);
        let key = builder.make_imm_value(1i32);
        let sload = builder.insert_inst_with(|| EvmSload::new(is, key), Type::I256);
        let _ = (mload, sload);
        builder.insert_inst_no_result_with(|| Return::new_unit(is));
        builder.seal_all();

        let insts: Vec<_> = builder.func.layout.iter_inst(block).collect();
        let mut analysis = MemoryAccessAnalysis::new();
        let memory_key = single_key(&mut analysis, &builder.func, insts[1]);
        let storage_key = single_key(&mut analysis, &builder.func, insts[2]);

        assert_eq!(
            analysis.alias(&memory_key, &storage_key),
            AliasResult::NoAlias
        );
    }

    #[test]
    fn dynamic_linear_address_is_not_trackable() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I256, Type::I256], Type::Unit);
        let is = evm.inst_set();

        let block = builder.append_block();
        builder.switch_to_block(block);

        let lhs = builder.args()[0];
        let rhs = builder.args()[1];
        let addr = builder.insert_inst_with(|| Add::new(is, lhs, rhs), Type::I256);
        let load = builder.insert_inst_with(|| Mload::new(is, addr, Type::I256), Type::I256);
        let _ = load;
        builder.insert_inst_no_result_with(|| Return::new_unit(is));
        builder.seal_all();

        let insts: Vec<_> = builder.func.layout.iter_inst(block).collect();
        let mut analysis = MemoryAccessAnalysis::new();
        assert!(maybe_single_key(&mut analysis, &builder.func, insts[1]).is_none());
    }

    #[test]
    fn dynamic_keyed_access_reuses_same_ssa_key() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I256, Type::I256], Type::Unit);
        let is = evm.inst_set();

        let block = builder.append_block();
        builder.switch_to_block(block);

        let lhs = builder.args()[0];
        let rhs = builder.args()[1];
        let key = builder.insert_inst_with(|| Add::new(is, lhs, rhs), Type::I256);
        let load0 = builder.insert_inst_with(|| EvmSload::new(is, key), Type::I256);
        let load1 = builder.insert_inst_with(|| EvmSload::new(is, key), Type::I256);
        let _ = (load0, load1);
        builder.insert_inst_no_result_with(|| Return::new_unit(is));
        builder.seal_all();

        let insts: Vec<_> = builder.func.layout.iter_inst(block).collect();
        let mut analysis = MemoryAccessAnalysis::new();
        let key0 = single_key(&mut analysis, &builder.func, insts[1]);
        let key1 = single_key(&mut analysis, &builder.func, insts[2]);

        assert_eq!(analysis.alias(&key0, &key1), AliasResult::MustAlias);
    }

    #[test]
    fn loop_variant_dynamic_keyed_access_is_not_trackable() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I1, Type::I256], Type::I256);
        let is = evm.inst_set();
        let carried = builder.declare_var(Type::I256);

        let entry = builder.append_block();
        let header = builder.append_block();
        let body = builder.append_block();
        let exit = builder.append_block();

        builder.switch_to_block(entry);
        let cond = builder.args()[0];
        let base = builder.args()[1];
        let zero = builder.make_imm_value(I256::from(0));
        let one = builder.make_imm_value(I256::from(1));
        builder.def_var(carried, zero);
        builder.insert_inst_no_result_with(|| Jump::new(is, header));

        builder.switch_to_block(header);
        let idx = builder.use_var(carried);
        let key = builder.insert_inst_with(|| Add::new(is, base, idx), Type::I256);
        let load = builder.insert_inst_with(|| EvmSload::new(is, key), Type::I256);
        let _ = load;
        builder.insert_inst_no_result_with(|| Br::new(is, cond, exit, body));

        builder.switch_to_block(body);
        let next = builder.insert_inst_with(|| Add::new(is, idx, one), Type::I256);
        builder.def_var(carried, next);
        builder.insert_inst_no_result_with(|| Jump::new(is, header));

        builder.switch_to_block(exit);
        builder.insert_inst_no_result_with(|| Return::new_single(is, zero));
        builder.seal_all();

        let load_inst = builder
            .func
            .dfg
            .value_inst(load)
            .expect("loop load should stay defined by a load");
        let mut analysis = MemoryAccessAnalysis::new();
        assert!(maybe_single_key(&mut analysis, &builder.func, load_inst).is_none());
    }

    #[test]
    fn structurally_equivalent_dynamic_keyed_accesses_must_alias() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I256, Type::I256], Type::Unit);
        let is = evm.inst_set();

        let block = builder.append_block();
        builder.switch_to_block(block);

        let lhs = builder.args()[0];
        let rhs = builder.args()[1];
        let key0 = builder.insert_inst_with(|| Add::new(is, lhs, rhs), Type::I256);
        let key1 = builder.insert_inst_with(|| Add::new(is, lhs, rhs), Type::I256);
        let load0 = builder.insert_inst_with(|| EvmSload::new(is, key0), Type::I256);
        let load1 = builder.insert_inst_with(|| EvmSload::new(is, key1), Type::I256);
        let _ = (load0, load1);
        builder.insert_inst_no_result_with(|| Return::new_unit(is));
        builder.seal_all();

        let insts: Vec<_> = builder.func.layout.iter_inst(block).collect();
        let mut analysis = MemoryAccessAnalysis::new();
        let key0 = single_key(&mut analysis, &builder.func, insts[2]);
        let key1 = single_key(&mut analysis, &builder.func, insts[3]);

        assert_eq!(analysis.alias(&key0, &key1), AliasResult::MustAlias);
    }

    #[test]
    fn keyed_access_distinguishes_width_sensitive_evm_saturating_exprs() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[Type::I256, Type::I256], Type::Unit);
        let is = evm.inst_set();

        let block = builder.append_block();
        builder.switch_to_block(block);

        let lhs = builder.args()[0];
        let rhs = builder.args()[1];
        let key0 = builder.insert_inst_with(|| EvmUaddsat::new(is, lhs, rhs, Type::I8), Type::I256);
        let key1 =
            builder.insert_inst_with(|| EvmUaddsat::new(is, lhs, rhs, Type::I16), Type::I256);
        let load0 = builder.insert_inst_with(|| EvmSload::new(is, key0), Type::I256);
        let load1 = builder.insert_inst_with(|| EvmSload::new(is, key1), Type::I256);
        let _ = (load0, load1);
        builder.insert_inst_no_result_with(|| Return::new_unit(is));
        builder.seal_all();

        let insts: Vec<_> = builder.func.layout.iter_inst(block).collect();
        let mut analysis = MemoryAccessAnalysis::new();
        let key0 = single_key(&mut analysis, &builder.func, insts[2]);
        let key1 = single_key(&mut analysis, &builder.func, insts[3]);

        assert_eq!(analysis.alias(&key0, &key1), AliasResult::MayAlias);
    }

    #[test]
    fn zero_length_linear_range_does_not_alias_exact_linear_key() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[], Type::Unit);
        let is = evm.inst_set();

        let block = builder.append_block();
        builder.switch_to_block(block);

        let addr = builder.make_imm_value(I256::from(64));
        let load = builder.insert_inst_with(|| Mload::new(is, addr, Type::I256), Type::I256);
        let _ = load;
        builder.insert_inst_no_result_with(|| Return::new_unit(is));
        builder.seal_all();

        let inst = builder.func.layout.first_inst_of(block).expect("load");
        let mut analysis = MemoryAccessAnalysis::new();
        let key = single_key(&mut analysis, &builder.func, inst);
        let zero = builder.make_imm_value(I256::from(0));
        let range = analysis
            .trackable_linear_range(
                &builder.func,
                &range_access(
                    builder.func.ctx().address_spaces().default_space(),
                    addr,
                    zero,
                ),
            )
            .expect("zero-length range should be trackable");

        assert!(!analysis.range_may_alias_key(&range, &key));
    }

    #[test]
    fn deleted_range_length_is_not_trackable() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[], Type::Unit);
        let is = evm.inst_set();

        let block = builder.append_block();
        builder.switch_to_block(block);

        let addr = builder.make_imm_value(I256::from(64));
        let one = builder.make_imm_value(I256::from(1));
        let len = builder.insert_inst_with(|| Add::new(is, one, one), Type::I256);
        builder.insert_inst_no_result_with(|| Return::new_unit(is));
        builder.seal_all();

        let len_inst = builder
            .func
            .dfg
            .value_inst(len)
            .expect("len should come from add");
        builder.func.layout.remove_inst(len_inst);
        builder.func.erase_inst(len_inst);

        let mut analysis = MemoryAccessAnalysis::new();
        assert_eq!(
            analysis.trackable_linear_range(
                &builder.func,
                &range_access(
                    builder.func.ctx().address_spaces().default_space(),
                    addr,
                    len
                ),
            ),
            None
        );
    }

    #[test]
    fn disjoint_absolute_linear_range_does_not_alias_exact_linear_key() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[], Type::Unit);
        let is = evm.inst_set();

        let block = builder.append_block();
        builder.switch_to_block(block);

        let addr = builder.make_imm_value(I256::from(64));
        let load = builder.insert_inst_with(|| Mload::new(is, addr, Type::I256), Type::I256);
        let _ = load;
        builder.insert_inst_no_result_with(|| Return::new_unit(is));
        builder.seal_all();

        let inst = builder.func.layout.first_inst_of(block).expect("load");
        let mut analysis = MemoryAccessAnalysis::new();
        let key = single_key(&mut analysis, &builder.func, inst);
        let range_addr = builder.make_imm_value(I256::from(0));
        let range_len = builder.make_imm_value(I256::from(32));
        let range = analysis
            .trackable_linear_range(
                &builder.func,
                &range_access(
                    builder.func.ctx().address_spaces().default_space(),
                    range_addr,
                    range_len,
                ),
            )
            .expect("range should be trackable");

        assert!(!analysis.range_may_alias_key(&range, &key));
    }

    #[test]
    fn overlapping_absolute_linear_range_aliases_exact_linear_key() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[], Type::Unit);
        let is = evm.inst_set();

        let block = builder.append_block();
        builder.switch_to_block(block);

        let addr = builder.make_imm_value(I256::from(64));
        let load = builder.insert_inst_with(|| Mload::new(is, addr, Type::I256), Type::I256);
        let _ = load;
        builder.insert_inst_no_result_with(|| Return::new_unit(is));
        builder.seal_all();

        let inst = builder.func.layout.first_inst_of(block).expect("load");
        let mut analysis = MemoryAccessAnalysis::new();
        let key = single_key(&mut analysis, &builder.func, inst);
        let range_len = builder.make_imm_value(I256::from(32));
        let range = analysis
            .trackable_linear_range(
                &builder.func,
                &range_access(
                    builder.func.ctx().address_spaces().default_space(),
                    addr,
                    range_len,
                ),
            )
            .expect("range should be trackable");

        assert!(analysis.range_may_alias_key(&range, &key));
    }

    #[test]
    fn immediate_exact_linear_access_tracks_as_absolute_key() {
        let mb = test_module_builder();
        let (_evm, builder) = test_func_builder(&mb, &[], Type::Unit);
        let mut analysis = MemoryAccessAnalysis::new();
        let addr = Immediate::from_i256(I256::from(64), Type::I256);

        let key = analysis
            .trackable_exact_loc(
                &builder.func,
                &exact_imm_access(builder.func.ctx().address_spaces().default_space(), addr),
            )
            .expect("immediate exact access should be trackable");

        assert_eq!(
            key,
            TrackedLocKey::Linear(LinearLocKey {
                space: builder.func.ctx().address_spaces().default_space(),
                base: BaseObject::Absolute(addr),
                offset: 0,
                bytes: 32,
                ty: Type::I256,
            })
        );
    }

    #[test]
    fn reserved_absolute_meta_access_does_not_alias_malloc_key() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[], Type::Unit);
        let is = evm.inst_set();

        let block = builder.append_block();
        builder.switch_to_block(block);

        let size = builder.make_imm_value(I256::from(32));
        let ptr_ty = builder.ptr_type(Type::I8);
        let addr = builder.insert_inst_with(|| EvmMalloc::new(is, size), ptr_ty);
        let load = builder.insert_inst_with(|| Mload::new(is, addr, Type::I256), Type::I256);
        let _ = load;
        builder.insert_inst_no_result_with(|| Return::new_unit(is));
        builder.seal_all();

        let insts: Vec<_> = builder.func.layout.iter_inst(block).collect();
        let mut analysis = MemoryAccessAnalysis::new();
        let malloc_key = single_key(&mut analysis, &builder.func, insts[1]);
        let free_ptr = Immediate::from_i256(I256::from(64), Type::I256);
        let absolute_key = analysis
            .trackable_exact_loc(
                &builder.func,
                &exact_imm_access(
                    builder.func.ctx().address_spaces().default_space(),
                    free_ptr,
                ),
            )
            .expect("free pointer access should be trackable");

        assert_eq!(
            analysis.alias(&malloc_key, &absolute_key),
            AliasResult::NoAlias
        );
    }

    #[test]
    fn reserved_absolute_meta_access_does_not_alias_alloca_key() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[], Type::Unit);
        let is = evm.inst_set();

        let block = builder.append_block();
        builder.switch_to_block(block);

        let ptr_ty = builder.ptr_type(Type::I8);
        let addr =
            insert_allocator_offset_ptr(&mut builder, is, AllocatorBaseKind::Alloca, ptr_ty, 32);
        let load = builder.insert_inst_with(|| Mload::new(is, addr, Type::I256), Type::I256);
        let _ = load;
        builder.insert_inst_no_result_with(|| Return::new_unit(is));
        builder.seal_all();

        let load_inst = builder
            .func
            .dfg
            .value_inst(load)
            .expect("load should stay defined by an instruction");
        let mut analysis = MemoryAccessAnalysis::new();
        let alloca_key = single_key(&mut analysis, &builder.func, load_inst);
        let free_ptr = Immediate::from_i256(I256::from(64), Type::I256);
        let absolute_key = analysis
            .trackable_exact_loc(
                &builder.func,
                &exact_imm_access(
                    builder.func.ctx().address_spaces().default_space(),
                    free_ptr,
                ),
            )
            .expect("free pointer access should be trackable");

        assert_eq!(
            analysis.alias(&alloca_key, &absolute_key),
            AliasResult::NoAlias
        );
    }

    #[test]
    fn absolute_access_at_static_base_may_alias_malloc_key() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[], Type::Unit);
        let is = evm.inst_set();

        let block = builder.append_block();
        builder.switch_to_block(block);

        let size = builder.make_imm_value(I256::from(32));
        let ptr_ty = builder.ptr_type(Type::I8);
        let addr = builder.insert_inst_with(|| EvmMalloc::new(is, size), ptr_ty);
        let load = builder.insert_inst_with(|| Mload::new(is, addr, Type::I256), Type::I256);
        let _ = load;
        builder.insert_inst_no_result_with(|| Return::new_unit(is));
        builder.seal_all();

        let insts: Vec<_> = builder.func.layout.iter_inst(block).collect();
        let mut analysis = MemoryAccessAnalysis::new();
        let malloc_key = single_key(&mut analysis, &builder.func, insts[1]);
        let heap_addr = Immediate::from_i256(I256::from(STATIC_BASE), Type::I256);
        let absolute_key = analysis
            .trackable_exact_loc(
                &builder.func,
                &exact_imm_access(
                    builder.func.ctx().address_spaces().default_space(),
                    heap_addr,
                ),
            )
            .expect("heap access should be trackable");

        assert_eq!(
            analysis.alias(&malloc_key, &absolute_key),
            AliasResult::MayAlias
        );
    }

    #[test]
    fn malloc_negative_offset_into_meta_may_alias_absolute() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[], Type::Unit);
        let is = evm.inst_set();

        let block = builder.append_block();
        builder.switch_to_block(block);

        let size = builder.make_imm_value(I256::from(32));
        let ptr_ty = builder.ptr_type(Type::I8);
        let addr = builder.insert_inst_with(|| EvmMalloc::new(is, size), ptr_ty);
        let addr_i256 =
            builder.insert_inst_with(|| PtrToInt::new(is, addr, Type::I256), Type::I256);
        let delta = builder.make_imm_value(I256::from(i64::from(STATIC_BASE) - 64));
        let meta_addr_i256 =
            builder.insert_inst_with(|| Sub::new(is, addr_i256, delta), Type::I256);
        let meta_addr =
            builder.insert_inst_with(|| IntToPtr::new(is, meta_addr_i256, ptr_ty), ptr_ty);
        let load = builder.insert_inst_with(|| Mload::new(is, meta_addr, Type::I256), Type::I256);
        let _ = load;
        builder.insert_inst_no_result_with(|| Return::new_unit(is));
        builder.seal_all();

        let load_inst = builder
            .func
            .dfg
            .value_inst(load)
            .expect("load should stay defined by an instruction");
        let mut analysis = MemoryAccessAnalysis::new();
        let malloc_key = single_key(&mut analysis, &builder.func, load_inst);
        let absolute_key = analysis
            .trackable_exact_loc(
                &builder.func,
                &exact_imm_access(
                    builder.func.ctx().address_spaces().default_space(),
                    Immediate::from_i256(I256::from(64), Type::I256),
                ),
            )
            .expect("absolute meta access should be trackable");

        assert_eq!(
            analysis.alias(&malloc_key, &absolute_key),
            AliasResult::MayAlias
        );
    }

    #[test]
    fn malloc_negative_offset_into_meta_write_coverage_is_unknown() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[], Type::Unit);
        let is = evm.inst_set();

        let block = builder.append_block();
        builder.switch_to_block(block);

        let size = builder.make_imm_value(I256::from(32));
        let ptr_ty = builder.ptr_type(Type::I8);
        let addr = builder.insert_inst_with(|| EvmMalloc::new(is, size), ptr_ty);
        let addr_i256 =
            builder.insert_inst_with(|| PtrToInt::new(is, addr, Type::I256), Type::I256);
        let delta = builder.make_imm_value(I256::from(i64::from(STATIC_BASE) - 64));
        let meta_addr_i256 =
            builder.insert_inst_with(|| Sub::new(is, addr_i256, delta), Type::I256);
        let meta_addr =
            builder.insert_inst_with(|| IntToPtr::new(is, meta_addr_i256, ptr_ty), ptr_ty);
        let load = builder.insert_inst_with(|| Mload::new(is, meta_addr, Type::I256), Type::I256);
        let _ = load;
        builder.insert_inst_no_result_with(|| Return::new_unit(is));
        builder.seal_all();

        let load_inst = builder
            .func
            .dfg
            .value_inst(load)
            .expect("load should stay defined by an instruction");
        let mut analysis = MemoryAccessAnalysis::new();
        let TrackedLocKey::Linear(key) = single_key(&mut analysis, &builder.func, load_inst) else {
            panic!("expected a linear key");
        };
        let range_addr = builder.make_imm_value(I256::from(64));
        let range_len = builder.make_imm_value(I256::from(32));
        let range = analysis
            .trackable_linear_range(
                &builder.func,
                &range_access(
                    builder.func.ctx().address_spaces().default_space(),
                    range_addr,
                    range_len,
                ),
            )
            .expect("absolute meta range should be trackable");

        assert_eq!(
            analysis.write_coverage(&range, &key.range()),
            RangeCoverage::Unknown
        );
    }

    #[test]
    fn positive_allocator_offsets_stay_disjoint_from_reserved_meta_write_coverage() {
        for kind in [AllocatorBaseKind::Malloc, AllocatorBaseKind::Alloca] {
            let mb = test_module_builder();
            let (evm, mut builder) = test_func_builder(&mb, &[], Type::Unit);
            let is = evm.inst_set();

            let block = builder.append_block();
            builder.switch_to_block(block);

            let ptr_ty = builder.ptr_type(Type::I8);
            let addr = insert_allocator_offset_ptr(&mut builder, is, kind, ptr_ty, 32);
            let load = builder.insert_inst_with(|| Mload::new(is, addr, Type::I256), Type::I256);
            let _ = load;
            builder.insert_inst_no_result_with(|| Return::new_unit(is));
            builder.seal_all();

            let load_inst = builder
                .func
                .dfg
                .value_inst(load)
                .expect("load should stay defined by an instruction");
            let mut analysis = MemoryAccessAnalysis::new();
            let TrackedLocKey::Linear(key) = single_key(&mut analysis, &builder.func, load_inst)
            else {
                panic!("expected a linear key");
            };
            let range_addr = builder.make_imm_value(I256::from(64));
            let range_len = builder.make_imm_value(I256::from(32));
            let range = analysis
                .trackable_linear_range(
                    &builder.func,
                    &range_access(
                        builder.func.ctx().address_spaces().default_space(),
                        range_addr,
                        range_len,
                    ),
                )
                .expect("absolute meta range should be trackable");

            assert_eq!(
                analysis.write_coverage(&range, &key.range()),
                RangeCoverage::NoOverlap
            );
        }
    }

    #[test]
    fn alloca_negative_offset_into_meta_may_alias_absolute() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[], Type::Unit);
        let is = evm.inst_set();

        let block = builder.append_block();
        builder.switch_to_block(block);

        let ptr_ty = builder.ptr_type(Type::I8);
        let addr =
            insert_allocator_offset_ptr(&mut builder, is, AllocatorBaseKind::Alloca, ptr_ty, -64);
        let load = builder.insert_inst_with(|| Mload::new(is, addr, Type::I256), Type::I256);
        let _ = load;
        builder.insert_inst_no_result_with(|| Return::new_unit(is));
        builder.seal_all();

        let load_inst = builder
            .func
            .dfg
            .value_inst(load)
            .expect("load should stay defined by an instruction");
        let mut analysis = MemoryAccessAnalysis::new();
        let alloca_key = single_key(&mut analysis, &builder.func, load_inst);
        let absolute_key = analysis
            .trackable_exact_loc(
                &builder.func,
                &exact_imm_access(
                    builder.func.ctx().address_spaces().default_space(),
                    Immediate::from_i256(I256::from(64), Type::I256),
                ),
            )
            .expect("absolute meta access should be trackable");

        assert_eq!(
            analysis.alias(&alloca_key, &absolute_key),
            AliasResult::MayAlias
        );
    }

    #[test]
    fn alloca_negative_offset_into_meta_write_coverage_is_unknown() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[], Type::Unit);
        let is = evm.inst_set();

        let block = builder.append_block();
        builder.switch_to_block(block);

        let ptr_ty = builder.ptr_type(Type::I8);
        let addr =
            insert_allocator_offset_ptr(&mut builder, is, AllocatorBaseKind::Alloca, ptr_ty, -64);
        let load = builder.insert_inst_with(|| Mload::new(is, addr, Type::I256), Type::I256);
        let _ = load;
        builder.insert_inst_no_result_with(|| Return::new_unit(is));
        builder.seal_all();

        let load_inst = builder
            .func
            .dfg
            .value_inst(load)
            .expect("load should stay defined by an instruction");
        let mut analysis = MemoryAccessAnalysis::new();
        let TrackedLocKey::Linear(key) = single_key(&mut analysis, &builder.func, load_inst) else {
            panic!("expected a linear key");
        };
        let range_addr = builder.make_imm_value(I256::from(64));
        let range_len = builder.make_imm_value(I256::from(32));
        let range = analysis
            .trackable_linear_range(
                &builder.func,
                &range_access(
                    builder.func.ctx().address_spaces().default_space(),
                    range_addr,
                    range_len,
                ),
            )
            .expect("absolute meta range should be trackable");

        assert_eq!(
            analysis.write_coverage(&range, &key.range()),
            RangeCoverage::Unknown
        );
    }

    #[test]
    fn exact_write_fully_covers_linear_range() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[], Type::Unit);
        let is = evm.inst_set();

        let block = builder.append_block();
        builder.switch_to_block(block);

        let addr = builder.make_imm_value(I256::from(64));
        let load = builder.insert_inst_with(|| Mload::new(is, addr, Type::I256), Type::I256);
        let _ = load;
        builder.insert_inst_no_result_with(|| Return::new_unit(is));
        builder.seal_all();

        let inst = builder.func.layout.first_inst_of(block).expect("load");
        let mut analysis = MemoryAccessAnalysis::new();
        let TrackedLocKey::Linear(key) = single_key(&mut analysis, &builder.func, inst) else {
            panic!("expected a linear key");
        };
        let range_len = builder.make_imm_value(I256::from(32));
        let range = analysis
            .trackable_linear_range(
                &builder.func,
                &range_access(
                    builder.func.ctx().address_spaces().default_space(),
                    addr,
                    range_len,
                ),
            )
            .expect("range should be trackable");

        assert_eq!(
            analysis.write_coverage(&range, &key.range()),
            RangeCoverage::FullyCovered
        );
    }

    #[test]
    fn exact_write_partially_covers_linear_range() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[], Type::Unit);
        let is = evm.inst_set();

        let block = builder.append_block();
        builder.switch_to_block(block);

        let key_addr = builder.make_imm_value(I256::from(80));
        let load = builder.insert_inst_with(|| Mload::new(is, key_addr, Type::I256), Type::I256);
        let _ = load;
        builder.insert_inst_no_result_with(|| Return::new_unit(is));
        builder.seal_all();

        let inst = builder.func.layout.first_inst_of(block).expect("load");
        let mut analysis = MemoryAccessAnalysis::new();
        let TrackedLocKey::Linear(key) = single_key(&mut analysis, &builder.func, inst) else {
            panic!("expected a linear key");
        };
        let range_addr = builder.make_imm_value(I256::from(64));
        let range_len = builder.make_imm_value(I256::from(32));
        let range = analysis
            .trackable_linear_range(
                &builder.func,
                &range_access(
                    builder.func.ctx().address_spaces().default_space(),
                    range_addr,
                    range_len,
                ),
            )
            .expect("range should be trackable");

        assert_eq!(
            analysis.write_coverage(&range, &key.range()),
            RangeCoverage::PartiallyCovered {
                before: Some(LinearRangeKey {
                    space: range.space,
                    base: range.base.clone(),
                    offset: range.offset,
                    bytes: 16,
                }),
                after: None,
            }
        );
    }

    #[test]
    fn exact_write_disjoint_from_linear_range() {
        let mb = test_module_builder();
        let (evm, mut builder) = test_func_builder(&mb, &[], Type::Unit);
        let is = evm.inst_set();

        let block = builder.append_block();
        builder.switch_to_block(block);

        let key_addr = builder.make_imm_value(I256::from(96));
        let load = builder.insert_inst_with(|| Mload::new(is, key_addr, Type::I256), Type::I256);
        let _ = load;
        builder.insert_inst_no_result_with(|| Return::new_unit(is));
        builder.seal_all();

        let inst = builder.func.layout.first_inst_of(block).expect("load");
        let mut analysis = MemoryAccessAnalysis::new();
        let TrackedLocKey::Linear(key) = single_key(&mut analysis, &builder.func, inst) else {
            panic!("expected a linear key");
        };
        let range_addr = builder.make_imm_value(I256::from(64));
        let range_len = builder.make_imm_value(I256::from(32));
        let range = analysis
            .trackable_linear_range(
                &builder.func,
                &range_access(
                    builder.func.ctx().address_spaces().default_space(),
                    range_addr,
                    range_len,
                ),
            )
            .expect("range should be trackable");

        assert_eq!(
            analysis.write_coverage(&range, &key.range()),
            RangeCoverage::NoOverlap
        );
    }
}
