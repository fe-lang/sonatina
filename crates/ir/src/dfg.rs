//! This module contains Sonatine IR data flow graph.
use std::{any::TypeId, io};

use cranelift_entity::{PrimaryMap, SecondaryMap, entity_impl};
use dyn_clone::clone_box;
use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;
use vec_collections::VecSet;

use super::{Immediate, Type, Value, ValueId, ValueLabel};
use crate::{
    EffectCostClass, GlobalVariableRef, Inst, InstDowncast, InstDowncastMut, InstEffectSummary,
    InstEffects, InstSetBase,
    effects::{classify_inst_effects, summarize_inst_effects},
    inst::{
        InstId,
        arith::{Sdiv, Smod, Udiv, Umod},
        cast::IntToPtr,
        control_flow::{self, BranchInfo, CallInfo, Jump, Phi},
        data::{ConstIndex, ConstLoad, ConstProj, ConstRef, EnumExtract, Gep, ObjIndex},
        downcast,
    },
    ir_writer::{FuncWriteCtx, IrWrite},
    module::ModuleCtx,
    types::CompoundType,
};

type UserSet = VecSet<[InstId; 2]>;

#[derive(Clone, Debug, PartialEq, Eq)]
struct ValueUsers(UserSet);

impl Default for ValueUsers {
    fn default() -> Self {
        Self(VecSet::empty())
    }
}

impl ValueUsers {
    fn as_slice(&self) -> &[InstId] {
        self.0.as_ref()
    }

    fn insert(&mut self, inst: InstId) {
        self.0.insert(inst);
    }

    fn iter(&self) -> impl Iterator<Item = &InstId> {
        self.0.iter()
    }

    fn len(&self) -> usize {
        self.0.len()
    }

    fn remove(&mut self, inst: &InstId) {
        self.0.remove(inst);
    }
}

pub struct DataFlowGraph {
    pub ctx: ModuleCtx,
    #[doc(hidden)]
    pub blocks: PrimaryMap<BlockId, Block>,
    live_blocks: SecondaryMap<BlockId, bool>,
    #[doc(hidden)]
    pub values: PrimaryMap<ValueId, Value>,
    live_values: SecondaryMap<ValueId, bool>,
    insts: PrimaryMap<InstId, InstSlot>,
    live_insts: SecondaryMap<InstId, bool>,
    inst_results: SecondaryMap<InstId, SmallVec<[ValueId; 1]>>,
    #[doc(hidden)]
    pub immediates: FxHashMap<Immediate, ValueId>,
    #[doc(hidden)]
    pub globals: FxHashMap<GlobalVariableRef, ValueId>,
    #[doc(hidden)]
    pub zeros: FxHashMap<Type, ValueId>,
    users: SecondaryMap<ValueId, ValueUsers>,
    /// Front-end labels per value, each list sorted and without duplicates. Only
    /// labelled values have an entry. The table lives in the graph, not beside the
    /// instruction attribution of a `Function`, because `change_to_alias` is the
    /// place where passes replace one value by another.
    value_labels: FxHashMap<ValueId, SmallVec<[ValueLabel; 1]>>,
}

/// An instruction with its concrete type, which downcasts compare instead of
/// asking the instruction.
struct InstSlot {
    type_id: TypeId,
    inst: Box<dyn Inst>,
}

impl InstSlot {
    fn new(inst: Box<dyn Inst>) -> Self {
        let type_id = inst.as_ref().type_id();
        Self { type_id, inst }
    }
}

impl Clone for DataFlowGraph {
    fn clone(&self) -> Self {
        let mut insts = PrimaryMap::with_capacity(self.insts.len());
        for slot in self.insts.values() {
            insts.push(InstSlot {
                type_id: slot.type_id,
                inst: clone_box(slot.inst.as_ref()),
            });
        }

        Self {
            ctx: self.ctx.clone(),
            blocks: self.blocks.clone(),
            live_blocks: self.live_blocks.clone(),
            values: self.values.clone(),
            live_values: self.live_values.clone(),
            insts,
            live_insts: self.live_insts.clone(),
            inst_results: self.inst_results.clone(),
            immediates: self.immediates.clone(),
            globals: self.globals.clone(),
            zeros: self.zeros.clone(),
            users: self.users.clone(),
            value_labels: self.value_labels.clone(),
        }
    }
}

impl DataFlowGraph {
    pub fn new(ctx: ModuleCtx) -> Self {
        Self {
            ctx,
            blocks: PrimaryMap::default(),
            live_blocks: SecondaryMap::default(),
            values: PrimaryMap::default(),
            live_values: SecondaryMap::default(),
            insts: PrimaryMap::default(),
            live_insts: SecondaryMap::default(),
            inst_results: SecondaryMap::default(),
            immediates: FxHashMap::default(),
            globals: FxHashMap::default(),
            zeros: FxHashMap::default(),
            users: SecondaryMap::default(),
            value_labels: FxHashMap::default(),
        }
    }

    pub fn make_block(&mut self) -> BlockId {
        let block = self.blocks.push(Block::new());
        self.live_blocks[block] = true;
        block
    }

    pub fn make_value(&mut self, value: Value) -> ValueId {
        let value_id = self.values.push(value);
        self.live_values[value_id] = true;
        value_id
    }

    pub fn make_inst<I: Inst>(&mut self, inst: I) -> InstId {
        self.make_inst_dyn(Box::new(inst))
    }

    pub fn make_inst_dyn(&mut self, inst: Box<dyn Inst>) -> InstId {
        let inst_id = self.insts.push(InstSlot::new(inst));
        self.live_insts[inst_id] = true;
        self.attach_user(inst_id);
        inst_id
    }

    pub fn clone_inst(&self, inst_id: InstId) -> Box<dyn Inst> {
        clone_box(self.inst(inst_id))
    }

    pub fn make_imm_value<Imm>(&mut self, imm: Imm) -> ValueId
    where
        Imm: Into<Immediate>,
    {
        let imm: Immediate = imm.into();
        if let Some(&value) = self.immediates.get(&imm) {
            return value;
        }

        let ty = imm.ty();
        let value_data = Value::Immediate { imm, ty };
        let value = self.make_value(value_data);
        self.immediates.insert(imm, value);
        value
    }

    /// The constant `zero.ty`: the value of `ty` whose bits are all zero.
    pub fn make_zero_value(&mut self, ty: Type) -> ValueId {
        if let Some(&value) = self.zeros.get(&ty) {
            return value;
        }
        let value = self.make_value(Value::Zero { ty });
        self.zeros.insert(ty, value);
        value
    }

    /// The canonical zero constant of `ty`: an immediate for integral and
    /// enum-tag types, and interned `zero.ty` for unit and compound types.
    pub fn make_zero_const(&mut self, ty: Type) -> ValueId {
        if ty.is_integral() || ty.is_enum_tag() {
            self.make_imm_value(Immediate::zero(ty))
        } else {
            self.make_zero_value(ty)
        }
    }

    /// Returns inst if the value is originated from inst.
    pub fn value_inst(&self, value: ValueId) -> Option<InstId> {
        match self.value(value) {
            Value::Inst { inst, .. } => Some(*inst),
            _ => None,
        }
    }

    /// Returns `(inst, result_idx)` if the value is defined by an instruction result.
    pub fn value_inst_result(&self, value: ValueId) -> Option<(InstId, usize)> {
        match self.value(value) {
            Value::Inst {
                inst, result_idx, ..
            } => Some((*inst, usize::from(*result_idx))),
            _ => None,
        }
    }

    pub fn value_result_idx(&self, value: ValueId) -> Option<usize> {
        self.value_inst_result(value)
            .map(|(_, result_idx)| result_idx)
    }

    /// Returns immediate if the value is immediate value.
    pub fn value_imm(&self, value: ValueId) -> Option<Immediate> {
        match self.value(value) {
            Value::Immediate { imm, .. } => Some(*imm),
            _ => None,
        }
    }

    pub fn make_global_value(&mut self, gv: GlobalVariableRef) -> ValueId {
        if let Some(&value) = self.globals.get(&gv) {
            return value;
        }

        let gv_ty = self.ctx.with_gv_store(|s| s.ty(gv));
        let ty = self.ctx.with_ty_store_mut(|s| s.make_ptr(gv_ty));
        let value_data = Value::Global { gv, ty };
        let value = self.make_value(value_data);
        self.globals.insert(gv, value);
        value
    }

    pub fn replace_inst(&mut self, inst_id: InstId, new: Box<dyn Inst>) {
        self.replace_inst_preserving_results(inst_id, new);
    }

    /// Replaces an instruction in place while preserving the existing result mapping.
    ///
    /// Callers must ensure the replacement preserves result count, ordering, and types.
    pub fn replace_inst_preserving_results(&mut self, inst_id: InstId, new: Box<dyn Inst>) {
        let old = std::mem::replace(&mut self.insts[inst_id], InstSlot::new(new));

        // Remove the arguments of the old inst from the user set.
        old.inst.for_each_value(&mut |value| {
            self.remove_user(value, inst_id);
        });

        // Attach new inst.
        self.attach_user(inst_id);
    }

    pub fn attach_results(&mut self, inst_id: InstId, values: &[ValueId]) {
        assert!(
            self.inst_results[inst_id].is_empty(),
            "results for {inst_id:?} are already attached"
        );
        for (result_idx, value_id) in values.iter().copied().enumerate() {
            assert!(
                matches!(
                    self.value(value_id),
                    Value::Inst {
                        inst,
                        result_idx: value_result_idx,
                        ..
                    } if *inst == inst_id && usize::from(*value_result_idx) == result_idx
                ),
                "attached result value {value_id:?} does not match {inst_id:?}[{result_idx}]"
            );
        }
        self.inst_results[inst_id] = SmallVec::from_slice(values);
    }

    pub fn append_result(&mut self, inst_id: InstId, value_id: ValueId) {
        let result_idx = self.inst_results[inst_id].len();
        assert!(
            matches!(
                self.value(value_id),
                Value::Inst {
                    inst,
                    result_idx: value_result_idx,
                    ..
                } if *inst == inst_id && usize::from(*value_result_idx) == result_idx
            ),
            "appended result value {value_id:?} does not match {inst_id:?}[{result_idx}]"
        );
        self.inst_results[inst_id].push(value_id);
    }

    pub fn attach_result(&mut self, inst_id: InstId, value_id: ValueId) {
        self.attach_results(inst_id, &[value_id]);
    }

    /// Retains selected results of an instruction and compacts their result indices.
    ///
    /// Removed results must have no users. The instruction itself is preserved, so
    /// this is suitable for signature rewrites that remove dead call result lanes
    /// without discarding the instruction's effects.
    pub fn retain_inst_results(&mut self, inst_id: InstId, keep: &[bool]) {
        assert_eq!(
            self.inst_results(inst_id).len(),
            keep.len(),
            "result retention mask must match the instruction result count"
        );

        let old_results = std::mem::take(&mut self.inst_results[inst_id]);
        let mut retained = SmallVec::<[ValueId; 1]>::new();
        for (value_id, keep_result) in old_results.into_iter().zip(keep.iter().copied()) {
            if keep_result {
                let result_idx = u16::try_from(retained.len())
                    .expect("instruction result count must fit in u16");
                let ty = self.value_ty(value_id);
                self.values[value_id] = Value::Inst {
                    inst: inst_id,
                    result_idx,
                    ty,
                };
                retained.push(value_id);
            } else {
                self.delete_value(value_id);
            }
        }
        self.inst_results[inst_id] = retained;
    }

    pub fn make_arg_value(&mut self, ty: Type, idx: usize) -> Value {
        Value::Arg { ty, idx }
    }

    pub fn has_block(&self, block: BlockId) -> bool {
        self.has_block_slot(block) && self.live_blocks[block]
    }

    pub fn has_block_slot(&self, block: BlockId) -> bool {
        (block.as_u32() as usize) < self.blocks.len()
    }

    pub fn has_value(&self, value: ValueId) -> bool {
        self.has_value_slot(value) && self.live_values[value]
    }

    pub fn has_value_slot(&self, value: ValueId) -> bool {
        (value.as_u32() as usize) < self.values.len()
    }

    pub fn has_inst(&self, inst: InstId) -> bool {
        self.has_inst_slot(inst) && self.live_insts[inst]
    }

    pub fn has_inst_slot(&self, inst: InstId) -> bool {
        (inst.as_u32() as usize) < self.insts.len()
    }

    pub fn block_ids(&self) -> impl Iterator<Item = BlockId> + '_ {
        self.blocks.keys().filter(|block| self.live_blocks[*block])
    }

    pub fn value_ids(&self) -> impl Iterator<Item = ValueId> + '_ {
        self.values.keys().filter(|value| self.live_values[*value])
    }

    pub fn inst_ids(&self) -> impl Iterator<Item = InstId> + '_ {
        self.insts.keys().filter(|inst| self.live_insts[*inst])
    }

    pub fn values_iter(&self) -> impl Iterator<Item = (ValueId, &Value)> + '_ {
        self.values
            .iter()
            .filter(|(value, _)| self.live_values[*value])
    }

    pub fn get_inst(&self, inst_id: InstId) -> Option<&dyn Inst> {
        if !self.has_inst(inst_id) {
            return None;
        }
        Some(self.insts[inst_id].inst.as_ref())
    }

    pub fn inst(&self, inst_id: InstId) -> &dyn Inst {
        debug_assert!(self.has_inst(inst_id));
        self.insts[inst_id].inst.as_ref()
    }

    pub fn inst_mut(&mut self, inst_id: InstId) -> &mut dyn Inst {
        debug_assert!(self.has_inst(inst_id));
        self.insts[inst_id].inst.as_mut()
    }

    /// Every instruction made, removed ones included.
    pub fn all_insts_mut(&mut self) -> impl Iterator<Item = &mut dyn Inst> {
        self.insts.values_mut().map(|slot| slot.inst.as_mut())
    }

    pub fn get_inst_mut(&mut self, inst_id: InstId) -> Option<&mut dyn Inst> {
        if !self.has_inst(inst_id) {
            return None;
        }
        Some(self.insts[inst_id].inst.as_mut())
    }

    pub fn get_value(&self, value_id: ValueId) -> Option<&Value> {
        if !self.has_value(value_id) {
            return None;
        }
        Some(&self.values[value_id])
    }

    pub fn value(&self, value_id: ValueId) -> &Value {
        debug_assert!(self.has_value(value_id));
        &self.values[value_id]
    }

    pub fn value_ty(&self, value_id: ValueId) -> Type {
        match self.value(value_id) {
            Value::Inst { ty, .. }
            | Value::Arg { ty, .. }
            | Value::Immediate { ty, .. }
            | Value::Global { ty, .. }
            | Value::Zero { ty } => *ty,
        }
    }

    pub fn retype_value(&mut self, value_id: ValueId, new_ty: Type) {
        match &mut self.values[value_id] {
            Value::Immediate { imm, ty } => {
                assert_eq!(
                    imm.ty(),
                    new_ty,
                    "cannot retype immediate from {:?} to {new_ty:?}",
                    imm.ty()
                );
                *ty = new_ty;
            }
            Value::Inst { ty, .. }
            | Value::Arg { ty, .. }
            | Value::Global { ty, .. }
            | Value::Zero { ty } => *ty = new_ty,
        }
    }

    pub fn value_is_imm(&self, value_id: ValueId) -> bool {
        matches!(self.value(value_id), Value::Immediate { .. })
    }

    pub fn value_is_zero(&self, value_id: ValueId) -> bool {
        matches!(self.value(value_id), Value::Zero { .. })
    }

    /// Returns the immediate value represented by `value_id`, including
    /// integral and enum-tag `zero.ty` constants.
    pub fn value_const_imm(&self, value_id: ValueId) -> Option<Immediate> {
        match self.value(value_id) {
            Value::Immediate { imm, .. } => Some(*imm),
            Value::Zero { ty } if ty.is_integral() || ty.is_enum_tag() => {
                Some(Immediate::zero(*ty))
            }
            _ => None,
        }
    }

    pub fn attach_user(&mut self, inst_id: InstId) {
        let inst = &self.insts[inst_id].inst;
        inst.for_each_value(&mut |value| {
            self.users[value].insert(inst_id);
        })
    }

    pub fn untrack_inst(&mut self, inst_id: InstId) {
        let inst = &self.insts[inst_id].inst;
        inst.for_each_value(&mut |value| {
            self.users[value].remove(&inst_id);
        })
    }

    pub fn remove_user(&mut self, value: ValueId, user: InstId) {
        self.users[value].remove(&user);
    }

    /// Returns the all instructions that use the `value_id`.
    pub fn users(&self, value_id: ValueId) -> impl Iterator<Item = &InstId> {
        self.users[value_id].iter()
    }

    /// Returns the number of instructions that use the `value_id`.
    pub fn users_num(&self, value_id: ValueId) -> usize {
        self.users[value_id].len()
    }

    /// Clear all user sets. Used before `rebuild_users` on `Function`.
    pub fn clear_users(&mut self) {
        self.users.clear();
    }

    pub fn users_set(&self, value_id: ValueId) -> Option<&[InstId]> {
        self.users.get(value_id).map(ValueUsers::as_slice)
    }

    pub fn inst_results(&self, inst_id: InstId) -> &[ValueId] {
        debug_assert!(self.has_inst(inst_id));
        self.inst_results[inst_id].as_slice()
    }

    pub fn try_inst_results(&self, inst_id: InstId) -> Option<&[ValueId]> {
        if !self.has_inst(inst_id) {
            return None;
        }
        Some(self.inst_results[inst_id].as_slice())
    }

    pub fn inst_result_at(&self, inst_id: InstId, idx: usize) -> Option<ValueId> {
        self.inst_results(inst_id).get(idx).copied()
    }

    pub fn single_inst_result(&self, inst_id: InstId) -> Option<ValueId> {
        let results = self.inst_results(inst_id);
        assert!(
            results.len() <= 1,
            "single_inst_result called on multi-result instruction {inst_id:?}"
        );
        results.first().copied()
    }

    pub fn try_single_inst_result(&self, inst_id: InstId) -> Option<Option<ValueId>> {
        self.try_inst_results(inst_id).map(|results| {
            assert!(
                results.len() <= 1,
                "try_single_inst_result called on multi-result instruction {inst_id:?}"
            );
            results.first().copied()
        })
    }

    pub fn inst_result(&self, inst_id: InstId) -> Option<ValueId> {
        self.single_inst_result(inst_id)
    }

    pub fn try_inst_result(&self, inst_id: InstId) -> Option<Option<ValueId>> {
        self.try_single_inst_result(inst_id)
    }

    /// `inst_id`'s instruction as `T`, comparing the type recorded with the
    /// instruction rather than asking the instruction for it.
    pub fn downcast<'a, T: InstDowncast<'a>>(&'a self, inst_id: InstId) -> Option<T> {
        let slot = &self.insts[inst_id];
        // SAFETY: a slot's type is its instruction's (`InstSlot::new`).
        unsafe { T::downcast_typed(self.ctx.inst_set, slot.inst.as_ref(), slot.type_id) }
    }

    pub fn branch_info(&self, inst_id: InstId) -> Option<&dyn BranchInfo> {
        self.downcast(inst_id)
    }

    pub fn is_terminator(&self, inst_id: InstId) -> bool {
        self.inst(inst_id).is_terminator()
    }

    pub fn is_exit(&self, inst_id: InstId) -> bool {
        self.is_terminator(inst_id) && self.branch_info(inst_id).is_none()
    }

    pub fn append_phi_arg(&mut self, inst_id: InstId, value: ValueId, block: BlockId) {
        let Some(phi) = self.cast_phi_mut(inst_id) else {
            return;
        };
        phi.append_phi_arg(value, block);
        self.users[value].insert(inst_id);
    }

    pub fn edit_phi<R>(
        &mut self,
        inst_id: InstId,
        f: impl FnOnce(&mut control_flow::Phi) -> R,
    ) -> R {
        self.untrack_inst(inst_id);
        let phi = self
            .cast_phi_mut(inst_id)
            .unwrap_or_else(|| panic!("{inst_id:?} is not a phi"));
        let result = f(phi);
        self.attach_user(inst_id);
        result
    }

    pub fn inst_set(&self) -> &'static dyn InstSetBase {
        self.ctx.inst_set
    }

    pub fn cast_phi(&self, inst_id: InstId) -> Option<&control_flow::Phi> {
        self.downcast(inst_id)
    }

    fn cast_phi_mut(&mut self, inst_id: InstId) -> Option<&mut control_flow::Phi> {
        let is = self.inst_set();
        let inst = self.inst_mut(inst_id);
        InstDowncastMut::downcast_mut(is, inst)
    }

    pub fn call_info(&self, inst_id: InstId) -> Option<&dyn CallInfo> {
        self.downcast(inst_id)
    }

    pub fn cast_jump(&self, inst_id: InstId) -> Option<&control_flow::Jump> {
        self.downcast(inst_id)
    }

    pub fn cast_jump_mut(&mut self, inst_id: InstId) -> Option<&mut control_flow::Jump> {
        let is = self.inst_set();
        let inst = self.inst_mut(inst_id);
        InstDowncastMut::downcast_mut(is, inst)
    }

    pub fn cast_call(&self, inst_id: InstId) -> Option<&control_flow::Call> {
        self.downcast(inst_id)
    }

    pub fn cast_br_table(&self, inst_id: InstId) -> Option<&control_flow::BrTable> {
        self.downcast(inst_id)
    }

    pub fn make_phi(&self, args: control_flow::PhiArgs) -> Phi {
        Phi::new(self.inst_set().phi(), args)
    }

    pub fn make_jump(&self, to: BlockId) -> Jump {
        Jump::new(self.inst_set().jump(), to)
    }

    /// Attaches a front-end `label` to `value`.
    ///
    /// Labels are opaque to Sonatina, which stores and merges them but never
    /// reads one to make a decision, so a label cannot change generated code. A
    /// value keeps a set of labels: adding a label it already has does nothing.
    ///
    /// When [`Self::change_to_alias`] replaces a value, the labels of the
    /// replaced value are added to the surviving one. A value that is deleted
    /// loses its labels. Immediate, global and `zero.ty` values are shared by every use, so
    /// they take no labels: labelling one does nothing, and replacing a value by
    /// one drops the labels of the replaced value. A value with no label has no
    /// claim made about it; a label that is missing means "unknown", not "none".
    ///
    /// The IR text format neither prints nor parses labels, so a module that is printed and
    /// parsed again has none.
    pub fn add_value_label(&mut self, value: ValueId, label: ValueLabel) {
        debug_assert!(self.has_value(value));
        if self.is_shared_value(value) {
            return;
        }
        let labels = self.value_labels.entry(value).or_default();
        if let Err(idx) = labels.binary_search(&label) {
            labels.insert(idx, label);
        }
    }

    /// The labels attached to `value`, in ascending order. Empty when unlabelled.
    pub fn value_labels(&self, value: ValueId) -> &[ValueLabel] {
        self.value_labels
            .get(&value)
            .map_or(&[], SmallVec::as_slice)
    }

    /// Adds the labels that `source` has in `from` to `value`, where `from` is
    /// the graph that `value` was derived from, such as the source function of
    /// a lowering. Does nothing for a shared value (see [`Self::add_value_label`]).
    pub fn import_value_labels_from(
        &mut self,
        from: &DataFlowGraph,
        source: ValueId,
        value: ValueId,
    ) {
        for &label in from.value_labels(source) {
            self.add_value_label(value, label);
        }
    }

    /// Whether `value` is one that every use of an immediate, a global or an interned
    /// `zero.ty` constant shares.
    fn is_shared_value(&self, value: ValueId) -> bool {
        matches!(
            self.values[value],
            Value::Immediate { .. } | Value::Global { .. } | Value::Zero { .. }
        )
    }

    /// Moves the labels of `from` onto `to`, which stands in for `from` from now on.
    fn merge_value_labels(&mut self, from: ValueId, to: ValueId) {
        if from == to {
            return;
        }
        let Some(labels) = self.value_labels.remove(&from) else {
            return;
        };
        for label in labels {
            self.add_value_label(to, label);
        }
    }

    /// Rewrites every use of `value` to `alias` and returns the rewritten instructions.
    ///
    /// The labels of `value` are added to `alias` (see [`Self::add_value_label`]).
    pub fn change_to_alias(&mut self, value: ValueId, alias: ValueId) -> SmallVec<[InstId; 4]> {
        self.merge_value_labels(value, alias);
        let users = std::mem::take(&mut self.users[value]);
        let mut modified = SmallVec::new();
        for &inst in users.iter() {
            if !self.has_inst(inst) {
                continue;
            }

            let mut uses_value = false;
            self.insts[inst].inst.for_each_value_mut(&mut |user_value| {
                if *user_value == value {
                    *user_value = alias;
                    uses_value = true;
                }
            });
            if uses_value {
                self.users[alias].insert(inst);
                modified.push(inst);
            }
        }
        modified
    }

    pub fn delete_inst(&mut self, inst_id: InstId) {
        assert!(
            self.has_inst(inst_id),
            "cannot delete missing inst {inst_id:?}"
        );

        self.untrack_inst(inst_id);

        let results = std::mem::take(&mut self.inst_results[inst_id]);
        let inst_text = self.insts[inst_id].inst.as_text();
        for value_id in results {
            let users = self.users[value_id]
                .iter()
                .map(|&user| format!("{user:?}:{}", self.insts[user].inst.as_text()))
                .collect::<Vec<_>>();
            assert!(
                self.users_num(value_id) == 0,
                "cannot delete inst {inst_id:?} ({inst_text}) with live result users: result={value_id:?} ty={:?} users={users:?}",
                self.value_ty(value_id),
            );
            self.delete_value(value_id);
        }

        self.live_insts[inst_id] = false;
    }

    pub fn delete_block(&mut self, block: BlockId) {
        assert!(
            self.has_block(block),
            "cannot delete missing block {block:?}"
        );
        self.live_blocks[block] = false;
    }

    pub fn delete_value(&mut self, value_id: ValueId) {
        assert!(
            self.has_value(value_id),
            "cannot delete missing value {value_id:?}"
        );
        assert!(
            self.users_num(value_id) == 0,
            "cannot delete value {value_id:?} with live users"
        );

        match self.values[value_id] {
            Value::Immediate { imm, .. } if self.immediates.get(&imm) == Some(&value_id) => {
                self.immediates.remove(&imm);
            }
            Value::Global { gv, .. } if self.globals.get(&gv) == Some(&value_id) => {
                self.globals.remove(&gv);
            }
            Value::Zero { ty } if self.zeros.get(&ty) == Some(&value_id) => {
                self.zeros.remove(&ty);
            }
            _ => {}
        }

        self.value_labels.remove(&value_id);
        self.live_values[value_id] = false;
    }

    pub fn num_blocks(&self) -> usize {
        self.blocks.len()
    }

    pub fn num_values(&self) -> usize {
        self.values.len()
    }

    pub fn num_insts(&self) -> usize {
        self.insts.len()
    }

    /// Rebuilds the constant caches after constants were rewritten in place.
    /// Constants that became equal merge into the first value: every live
    /// instruction that used a later one uses the first instead.
    pub fn rebuild_value_caches(&mut self) {
        self.immediates.clear();
        self.globals.clear();
        self.zeros.clear();
        let value_ids: Vec<_> = self.value_ids().collect();
        let mut dups = FxHashMap::default();
        for value_id in value_ids {
            let canonical = match self.values[value_id] {
                Value::Immediate { imm, .. } => *self.immediates.entry(imm).or_insert(value_id),
                Value::Global { gv, .. } => *self.globals.entry(gv).or_insert(value_id),
                Value::Zero { ty } => *self.zeros.entry(ty).or_insert(value_id),
                Value::Inst { .. } | Value::Arg { .. } => continue,
            };
            if canonical != value_id {
                dups.insert(value_id, canonical);
            }
        }
        if dups.is_empty() {
            return;
        }
        // Scan the instructions rather than trust `users`: a use missing from
        // it would keep a deleted value.
        let live_insts = &self.live_insts;
        for (inst, slot) in self.insts.iter_mut().filter(|(inst, _)| live_insts[*inst]) {
            slot.inst.for_each_value_mut(&mut |value| {
                if let Some(&canonical) = dups.get(value) {
                    *value = canonical;
                    self.users[canonical].insert(inst);
                }
            });
        }
        for dup in dups.into_keys() {
            self.users[dup] = ValueUsers::default();
            self.delete_value(dup);
        }
    }

    pub fn effect_summary(&self, inst_id: InstId) -> InstEffectSummary {
        summarize_inst_effects(self, inst_id)
    }

    pub fn effects(&self, inst_id: InstId) -> InstEffects {
        classify_inst_effects(self, inst_id)
    }

    pub fn may_read_memory(&self, inst_id: InstId) -> bool {
        self.effect_summary(inst_id).may_read_memory()
    }

    pub fn may_write_memory(&self, inst_id: InstId) -> bool {
        self.effect_summary(inst_id).may_write_memory()
    }

    pub fn may_observe_state(&self, inst_id: InstId) -> bool {
        self.effect_summary(inst_id).may_observe_state()
    }

    pub fn may_mutate_state(&self, inst_id: InstId) -> bool {
        self.effect_summary(inst_id).may_mutate_state()
    }

    pub fn may_transfer_control(&self, inst_id: InstId) -> bool {
        self.effect_summary(inst_id).may_transfer_control()
    }

    pub fn has_value_semantics(&self, inst_id: InstId) -> bool {
        !self.effect_summary(inst_id).has_effect()
            && !self.is_branch(inst_id)
            && !self.is_phi(inst_id)
            && !self.is_terminator(inst_id)
    }

    pub fn can_drop_if_unused(&self, inst_id: InstId) -> bool {
        !self.inst_results(inst_id).is_empty()
            && !self.is_terminator(inst_id)
            && !self.effect_summary(inst_id).has_effect()
    }

    /// Whether `inst_id` may also run on paths that did not run it, such as
    /// when hoisted above a branch. Moving it only to positions its old one
    /// dominates needs [`Self::has_value_semantics`] alone.
    pub fn can_speculate(&self, inst_id: InstId) -> bool {
        // Payload extraction and unchecked narrowing are pure, but require an
        // active-variant / high-bits-zero proof at their use site, which
        // hoisting above a branch or assumption can lose. A call to a pure
        // function runs its callee, which may fault on the arguments a guard
        // excluded, and costs what the callee does.
        self.has_value_semantics(inst_id)
            && !self.is_call(inst_id)
            && downcast::<&EnumExtract>(self.inst_set(), self.inst(inst_id)).is_none()
            && downcast::<&crate::inst::cast::TruncNuw>(self.inst_set(), self.inst(inst_id))
                .is_none()
            && !self.may_fault(inst_id)
    }

    /// Whether `inst_id` is undefined for some values of its operands: a
    /// division or remainder whose divisor may be zero, a `const.load` that
    /// may read outside its constant, or an address made from an integer
    /// wider than a pointer, which may not fit. Backends may trap on these.
    fn may_fault(&self, inst_id: InstId) -> bool {
        let (is, inst) = (self.inst_set(), self.inst(inst_id));
        let narrowed: &[ValueId] = if let Some(gep) = downcast::<&Gep>(is, inst) {
            &gep.values()[1..]
        } else if let Some(cast) = downcast::<&IntToPtr>(is, inst) {
            std::slice::from_ref(cast.from())
        } else if let Some(index) = downcast::<&ObjIndex>(is, inst) {
            std::slice::from_ref(index.index())
        } else if let Some(index) = downcast::<&ConstIndex>(is, inst) {
            std::slice::from_ref(index.index())
        } else {
            &[]
        };
        let pointer_bytes = self
            .ctx
            .size_of_unchecked(self.ctx.type_layout.pointer_repl());
        // A constant that fits in 31 bits is an address on every target.
        let fits = |value| {
            let imm = self
                .value_imm(value)
                .and_then(Immediate::to_nonnegative_usize);
            self.ctx.size_of_unchecked(self.value_ty(value)) <= pointer_bytes
                || imm.is_some_and(|imm| imm <= i32::MAX as usize)
        };
        if !narrowed.iter().all(|&value| fits(value)) {
            return true;
        }
        let divisor = downcast::<&Udiv>(is, inst)
            .map(|inst| *inst.rhs())
            .or_else(|| downcast::<&Sdiv>(is, inst).map(|inst| *inst.rhs()))
            .or_else(|| downcast::<&Umod>(is, inst).map(|inst| *inst.rhs()))
            .or_else(|| downcast::<&Smod>(is, inst).map(|inst| *inst.rhs()));
        if let Some(divisor) = divisor {
            return self.value_imm(divisor).is_none_or(Immediate::is_zero);
        }
        downcast::<&ConstLoad>(is, inst)
            .is_some_and(|load| !self.const_ref_is_in_bounds(*load.object()))
    }

    /// Whether `object` is a `const.ref` or a part of one that field
    /// projections and constant indices below the array length select.
    fn const_ref_is_in_bounds(&self, mut object: ValueId) -> bool {
        let is = self.inst_set();
        loop {
            let Some(inst) = self.value_inst(object).map(|inst_id| self.inst(inst_id)) else {
                return false;
            };
            if let Some(proj) = downcast::<&ConstProj>(is, inst) {
                object = proj.values()[0];
            } else if let Some(index) = downcast::<&ConstIndex>(is, inst) {
                let len = self.ctx.with_ty_store(|store| {
                    let Type::Compound(reference) = self.value_ty(*index.object()) else {
                        return None;
                    };
                    let CompoundType::ConstRef(array) = store.get_compound(reference)? else {
                        return None;
                    };
                    store.array_def(*array).map(|(_, len)| len)
                });
                let index_imm = self
                    .value_imm(*index.index())
                    .and_then(Immediate::to_nonnegative_usize);
                if index_imm.zip(len).is_none_or(|(index, len)| index >= len) {
                    return false;
                }
                object = *index.object();
            } else {
                return downcast::<&ConstRef>(is, inst).is_some();
            }
        }
    }

    pub fn effect_cost_class(&self, inst_id: InstId) -> EffectCostClass {
        let summary = self.effect_summary(inst_id);
        if self.is_return(inst_id) {
            EffectCostClass::Return
        } else if summary.may_transfer_control() {
            EffectCostClass::Control
        } else if summary.may_mutate_state() {
            EffectCostClass::Mutate
        } else if summary.may_observe_state() {
            EffectCostClass::Observe
        } else {
            EffectCostClass::Pure
        }
    }

    pub fn is_branch(&self, inst_id: InstId) -> bool {
        self.branch_info(inst_id).is_some()
    }

    pub fn is_phi(&self, inst_id: InstId) -> bool {
        self.cast_phi(inst_id).is_some()
    }

    pub fn is_call(&self, inst_id: InstId) -> bool {
        self.cast_call(inst_id).is_some()
    }

    pub fn is_return(&self, inst_id: InstId) -> bool {
        self.downcast::<&control_flow::Return>(inst_id).is_some()
    }

    pub fn return_args(&self, inst: InstId) -> Option<&[ValueId]> {
        let r: &control_flow::Return = self.downcast(inst)?;
        Some(r.args().as_slice())
    }

    pub fn rewrite_branch_edges_to_block(&mut self, inst_id: InstId, from: BlockId, to: BlockId) {
        let inst_set = self.ctx.inst_set;
        let Some(branch) = self.branch_info(inst_id) else {
            return;
        };

        let new_inst = branch.rewrite_edges_to_block(inst_set, from, to);
        self.remove_old_users(inst_id, new_inst.as_ref());

        self.insts[inst_id] = InstSlot::new(new_inst);
    }

    pub fn remove_branch_edges_to_block(&mut self, inst_id: InstId, dest: BlockId) {
        let inst_set = self.ctx.inst_set;
        let Some(branch) = self.branch_info(inst_id) else {
            return;
        };

        let new_inst = branch.remove_edges_to_block(inst_set, dest);
        self.remove_old_users(inst_id, new_inst.as_ref());

        self.insts[inst_id] = InstSlot::new(new_inst);
    }

    pub fn rewrite_branch_edge_dest(&mut self, inst_id: InstId, edge_idx: usize, to: BlockId) {
        let inst_set = self.ctx.inst_set;
        let Some(branch) = self.branch_info(inst_id) else {
            return;
        };

        let new_inst = branch.rewrite_edge_dest(inst_set, edge_idx, to);
        self.remove_old_users(inst_id, new_inst.as_ref());

        self.insts[inst_id] = InstSlot::new(new_inst);
    }

    pub fn remove_branch_edge(&mut self, inst_id: InstId, edge_idx: usize) {
        let inst_set = self.ctx.inst_set;
        let Some(branch) = self.branch_info(inst_id) else {
            return;
        };

        let new_inst = branch.remove_edge(inst_set, edge_idx);
        self.remove_old_users(inst_id, new_inst.as_ref());

        self.insts[inst_id] = InstSlot::new(new_inst);
    }

    pub fn retain_branch_edges(&mut self, inst_id: InstId, keep_mask: &[bool]) {
        let inst_set = self.ctx.inst_set;
        let Some(branch) = self.branch_info(inst_id) else {
            return;
        };

        let new_inst = branch.retain_edges(inst_set, keep_mask);
        self.remove_old_users(inst_id, new_inst.as_ref());

        self.insts[inst_id] = InstSlot::new(new_inst);
    }

    fn remove_old_users(&mut self, inst_id: InstId, new: &dyn Inst) {
        let mut old_values = FxHashSet::default();
        let mut new_values = FxHashSet::default();

        self.inst(inst_id).for_each_value(&mut |value| {
            old_values.insert(value);
        });
        new.for_each_value(&mut |value| {
            new_values.insert(value);
        });

        assert!(old_values.is_superset(&new_values));

        let removed_values = old_values.difference(&new_values);
        for &removed in removed_values {
            self.users[removed].remove(&inst_id);
        }
    }
}

/// An opaque reference to [`Block`]
#[derive(Clone, PartialEq, Eq, Copy, Hash, PartialOrd, Ord)]
pub struct BlockId(pub u32);
entity_impl!(BlockId, "block");

impl<'a> IrWrite<FuncWriteCtx<'a>> for BlockId {
    fn write<W>(&self, w: &mut W, _ctx: &FuncWriteCtx<'a>) -> io::Result<()>
    where
        W: io::Write + ?Sized,
    {
        write!(w, "block{}", self.0)
    }
}

/// A block data definition.
/// A Block data doesn't hold any information for layout of a program. It is
/// managed by [`super::layout::Layout`].
#[derive(Debug, Clone, Default)]
pub struct Block {}

impl Block {
    pub fn new() -> Self {
        Self::default()
    }
}

#[cfg(test)]
mod tests {
    use smallvec::smallvec;

    use super::*;
    use crate::{
        Type,
        builder::test_util::test_isa,
        inst::{
            arith::{Add, Uaddo},
            control_flow::{BrTable, Phi},
        },
        module::ModuleCtx,
    };

    #[test]
    fn retype_value_updates_non_immediate_type() {
        let isa = test_isa();
        let mut dfg = DataFlowGraph::new(ModuleCtx::new(&isa));
        let value = dfg.make_value(Value::Arg {
            ty: Type::I8,
            idx: 0,
        });

        dfg.retype_value(value, Type::I16);

        assert_eq!(dfg.value_ty(value), Type::I16);
    }

    #[test]
    fn retype_value_preserves_immediate_interning() {
        let isa = test_isa();
        let mut dfg = DataFlowGraph::new(ModuleCtx::new(&isa));
        let value = dfg.make_imm_value(Immediate::I32(1));

        dfg.retype_value(value, Type::I32);

        assert_eq!(dfg.make_imm_value(Immediate::I32(1)), value);
    }

    #[test]
    #[should_panic(expected = "cannot retype immediate")]
    fn retype_value_rejects_immediate_type_changes() {
        let isa = test_isa();
        let mut dfg = DataFlowGraph::new(ModuleCtx::new(&isa));
        let value = dfg.make_imm_value(Immediate::I32(1));

        dfg.retype_value(value, Type::I64);
    }

    #[test]
    fn inst_results_track_order_and_result_slots() {
        let isa = test_isa();
        let mut dfg = DataFlowGraph::new(ModuleCtx::new(&isa));
        let lhs = dfg.make_imm_value(Immediate::I32(1));
        let rhs = dfg.make_imm_value(Immediate::I32(2));
        let inst = dfg.make_inst(Uaddo::new(dfg.inst_set().has_uaddo().unwrap(), lhs, rhs));

        assert!(dfg.inst_results(inst).is_empty());

        let sum = dfg.make_value(Value::Inst {
            inst,
            result_idx: 0,
            ty: Type::I32,
        });
        let overflow = dfg.make_value(Value::Inst {
            inst,
            result_idx: 1,
            ty: Type::I1,
        });
        dfg.attach_results(inst, &[sum, overflow]);

        assert_eq!(dfg.inst_results(inst), &[sum, overflow]);
        assert_eq!(dfg.inst_result_at(inst, 0), Some(sum));
        assert_eq!(dfg.inst_result_at(inst, 1), Some(overflow));
        assert_eq!(dfg.value_inst_result(sum), Some((inst, 0)));
        assert_eq!(dfg.value_inst_result(overflow), Some((inst, 1)));
        assert_eq!(dfg.value_result_idx(sum), Some(0));
        assert_eq!(dfg.value_result_idx(overflow), Some(1));
    }

    #[test]
    #[should_panic(expected = "single_inst_result called on multi-result instruction")]
    fn single_inst_result_panics_on_multi_result() {
        let isa = test_isa();
        let mut dfg = DataFlowGraph::new(ModuleCtx::new(&isa));
        let lhs = dfg.make_imm_value(Immediate::I32(1));
        let rhs = dfg.make_imm_value(Immediate::I32(2));
        let inst = dfg.make_inst(Uaddo::new(dfg.inst_set().has_uaddo().unwrap(), lhs, rhs));
        let sum = dfg.make_value(Value::Inst {
            inst,
            result_idx: 0,
            ty: Type::I32,
        });
        let overflow = dfg.make_value(Value::Inst {
            inst,
            result_idx: 1,
            ty: Type::I1,
        });
        dfg.attach_results(inst, &[sum, overflow]);

        let _ = dfg.single_inst_result(inst);
    }

    #[test]
    fn delete_inst_tombstones_results_and_live_iterators_skip_deleted_entities() {
        let isa = test_isa();
        let mut dfg = DataFlowGraph::new(ModuleCtx::new(&isa));
        let live_block = dfg.make_block();
        let dead_block = dfg.make_block();
        let lhs = dfg.make_imm_value(Immediate::I32(1));
        let rhs = dfg.make_imm_value(Immediate::I32(2));
        let inst = dfg.make_inst(Uaddo::new(dfg.inst_set().has_uaddo().unwrap(), lhs, rhs));
        let sum = dfg.make_value(Value::Inst {
            inst,
            result_idx: 0,
            ty: Type::I32,
        });
        let overflow = dfg.make_value(Value::Inst {
            inst,
            result_idx: 1,
            ty: Type::I1,
        });
        dfg.attach_results(inst, &[sum, overflow]);

        dfg.delete_block(dead_block);
        dfg.delete_inst(inst);

        assert!(dfg.has_block(live_block));
        assert!(!dfg.has_block(dead_block));
        assert!(dfg.has_block_slot(dead_block));
        assert_eq!(dfg.block_ids().collect::<Vec<_>>(), vec![live_block]);

        assert!(!dfg.has_inst(inst));
        assert!(dfg.has_inst_slot(inst));
        assert!(dfg.get_inst(inst).is_none());
        assert!(dfg.try_inst_results(inst).is_none());
        assert!(dfg.inst_ids().next().is_none());

        assert!(dfg.has_value(lhs));
        assert!(dfg.has_value(rhs));
        assert!(!dfg.has_value(sum));
        assert!(!dfg.has_value(overflow));
        assert!(dfg.has_value_slot(sum));
        assert!(dfg.has_value_slot(overflow));
        assert!(dfg.get_value(sum).is_none());

        let live_values: Vec<_> = dfg.value_ids().collect();
        assert_eq!(live_values, vec![lhs, rhs]);
        let iterated_values: Vec<_> = dfg.values_iter().map(|(value, _)| value).collect();
        assert_eq!(iterated_values, live_values);
    }

    #[test]
    fn edit_phi_retracks_replaced_args() {
        let isa = test_isa();
        let mut dfg = DataFlowGraph::new(ModuleCtx::new(&isa));
        let block0 = dfg.make_block();
        let block1 = dfg.make_block();
        let block2 = dfg.make_block();
        let kept = dfg.make_imm_value(Immediate::I32(1));
        let removed = dfg.make_imm_value(Immediate::I32(2));
        let added = dfg.make_imm_value(Immediate::I32(3));
        let phi = dfg.make_inst(Phi::new(
            dfg.inst_set().has_phi().unwrap(),
            smallvec![(kept, block0), (removed, block1)],
        ));

        let removed_value = dfg.edit_phi(phi, |phi| {
            let removed_value = phi.remove_phi_arg(block1);
            phi.append_phi_arg(added, block2);
            removed_value
        });

        assert_eq!(removed_value, Some(removed));
        assert!(dfg.users(kept).any(|&user| user == phi));
        assert!(dfg.users(added).any(|&user| user == phi));
        assert!(!dfg.users(removed).any(|&user| user == phi));
    }

    #[test]
    #[should_panic(expected = "cannot delete inst")]
    fn delete_inst_rejects_live_result_users() {
        let isa = test_isa();
        let mut dfg = DataFlowGraph::new(ModuleCtx::new(&isa));
        let lhs = dfg.make_imm_value(Immediate::I32(1));
        let rhs = dfg.make_imm_value(Immediate::I32(2));

        let producer = dfg.make_inst(Add::new(dfg.inst_set().has_add().unwrap(), lhs, rhs));
        let produced = dfg.make_value(Value::Inst {
            inst: producer,
            result_idx: 0,
            ty: Type::I32,
        });
        dfg.attach_result(producer, produced);

        let consumer = dfg.make_inst(Add::new(dfg.inst_set().has_add().unwrap(), produced, lhs));
        let consumer_result = dfg.make_value(Value::Inst {
            inst: consumer,
            result_idx: 0,
            ty: Type::I32,
        });
        dfg.attach_result(consumer, consumer_result);

        dfg.delete_inst(producer);
    }

    #[test]
    fn retain_inst_results_compacts_indices_and_removes_dead_values() {
        let isa = test_isa();
        let mut dfg = DataFlowGraph::new(ModuleCtx::new(&isa));
        let lhs = dfg.make_imm_value(Immediate::I32(1));
        let rhs = dfg.make_imm_value(Immediate::I32(2));
        let inst = dfg.make_inst(Uaddo::new_unchecked(dfg.inst_set(), lhs, rhs));
        let sum = dfg.make_value(Value::Inst {
            inst,
            result_idx: 0,
            ty: Type::I32,
        });
        let overflow = dfg.make_value(Value::Inst {
            inst,
            result_idx: 1,
            ty: Type::I1,
        });
        dfg.attach_results(inst, &[sum, overflow]);

        dfg.retain_inst_results(inst, &[false, true]);

        assert!(!dfg.has_value(sum));
        assert_eq!(dfg.inst_results(inst), &[overflow]);
        assert_eq!(dfg.value_inst_result(overflow), Some((inst, 0)));
    }

    #[test]
    fn make_zero_value_interns_and_rebuild_coalesces_duplicates() {
        let isa = test_isa();
        let mut dfg = DataFlowGraph::new(ModuleCtx::new(&isa));
        let z1 = dfg.make_zero_value(Type::I8);
        let z2 = dfg.make_zero_value(Type::I8);
        assert_eq!(z1, z2);

        // Simulate a many-to-one type rewrite making two zero constants equal.
        let z_other = dfg.make_zero_value(Type::I16);
        assert_ne!(z1, z_other);
        let user = dfg.make_inst(Add::new(
            dfg.inst_set().has_add().unwrap(),
            z_other,
            z_other,
        ));
        dfg.retype_value(z_other, Type::I8);
        dfg.rebuild_value_caches();

        assert!(dfg.has_value(z1));
        assert!(!dfg.has_value(z_other));
        assert_eq!(dfg.make_zero_value(Type::I8), z1);
        assert!(dfg.users(z1).any(|&inst| inst == user));
        assert_eq!(dfg.inst(user).collect_values().as_slice(), &[z1, z1]);
    }

    #[test]
    fn rebuild_value_caches_merges_rewritten_immediates_and_globals() {
        let isa = test_isa();
        let mut dfg = DataFlowGraph::new(ModuleCtx::new(&isa));
        let add = dfg.inst_set().has_add().unwrap();
        let gv = GlobalVariableRef::from_u32(0);
        let imm = dfg.make_imm_value(1i8);
        let imm_dup = dfg.make_imm_value(2i8);
        let global = dfg.make_value(Value::Global { gv, ty: Type::I8 });
        let global_dup = dfg.make_value(Value::Global { gv, ty: Type::I8 });
        let pairs = [(imm, imm_dup), (global, global_dup)];
        let users = pairs.map(|(value, dup)| dfg.make_inst(Add::new(add, value, dup)));

        // Simulate an in-place rewrite making two immediates equal.
        dfg.values[imm_dup] = Value::Immediate {
            imm: 1i8.into(),
            ty: Type::I8,
        };
        dfg.rebuild_value_caches();

        for ((value, dup), user) in pairs.into_iter().zip(users) {
            assert!(!dfg.has_value(dup));
            assert!(dfg.users(value).any(|&inst| inst == user));
            assert_eq!(dfg.inst(user).collect_values().as_slice(), &[value, value]);
        }
        assert_eq!(dfg.make_imm_value(1i8), imm);
        assert_eq!(dfg.globals.get(&gv), Some(&global));
    }

    #[test]
    fn rebuild_value_caches_rewrites_phi_and_br_table_uses() {
        let isa = test_isa();
        let mut dfg = DataFlowGraph::new(ModuleCtx::new(&isa));
        let [block0, block1, block2] = [(); 3].map(|()| dfg.make_block());
        let one = dfg.make_imm_value(1i8);
        let dup = dfg.make_imm_value(2i8);
        let three = dfg.make_imm_value(3i8);
        let phi = dfg.make_inst(Phi::new(
            dfg.inst_set().has_phi().unwrap(),
            smallvec![(dup, block0), (dup, block1)],
        ));
        let br_table = dfg.make_inst(BrTable::new(
            dfg.inst_set().has_br_table().unwrap(),
            three,
            Some(block0),
            vec![(dup, block1), (three, block2)],
        ));

        dfg.values[dup] = Value::Immediate {
            imm: 1i8.into(),
            ty: Type::I8,
        };
        dfg.rebuild_value_caches();

        assert!(!dfg.has_value(dup));
        assert_eq!(dfg.inst(phi).collect_values().as_slice(), &[one, one]);
        assert_eq!(
            dfg.inst(br_table).collect_values().as_slice(),
            &[three, one, three]
        );
        assert_eq!(dfg.users(one).copied().collect::<Vec<_>>(), [phi, br_table]);
    }

    #[test]
    fn rebuild_value_caches_rewrites_uses_missing_from_users() {
        let isa = test_isa();
        let mut dfg = DataFlowGraph::new(ModuleCtx::new(&isa));
        let one = dfg.make_imm_value(1i8);
        let dup = dfg.make_imm_value(2i8);
        let user = dfg.make_inst(Add::new(dfg.inst_set().has_add().unwrap(), dup, dup));
        dfg.remove_user(dup, user);

        dfg.values[dup] = Value::Immediate {
            imm: 1i8.into(),
            ty: Type::I8,
        };
        dfg.rebuild_value_caches();

        assert!(!dfg.has_value(dup));
        assert_eq!(dfg.inst(user).collect_values().as_slice(), &[one, one]);
        assert!(dfg.users(one).any(|&inst| inst == user));
    }

    /// Makes `add lhs, rhs` and returns its result.
    fn make_add(dfg: &mut DataFlowGraph, lhs: ValueId, rhs: ValueId) -> ValueId {
        let inst = dfg.make_inst(Add::new(dfg.inst_set().has_add().unwrap(), lhs, rhs));
        let value = dfg.make_value(Value::Inst {
            inst,
            result_idx: 0,
            ty: Type::I32,
        });
        dfg.attach_result(inst, value);
        value
    }

    #[test]
    fn value_labels_are_sorted_and_deduplicated() {
        let isa = test_isa();
        let mut dfg = DataFlowGraph::new(ModuleCtx::new(&isa));
        let one = dfg.make_imm_value(Immediate::I32(1));
        let value = make_add(&mut dfg, one, one);

        assert!(dfg.value_labels(value).is_empty());

        dfg.add_value_label(value, ValueLabel(20));
        dfg.add_value_label(value, ValueLabel(19));
        dfg.add_value_label(value, ValueLabel(20));

        assert_eq!(dfg.value_labels(value), &[ValueLabel(19), ValueLabel(20)]);
    }

    #[test]
    fn change_to_alias_merges_labels_onto_the_surviving_value() {
        let isa = test_isa();
        let mut dfg = DataFlowGraph::new(ModuleCtx::new(&isa));
        let one = dfg.make_imm_value(Immediate::I32(1));
        let replaced = make_add(&mut dfg, one, one);
        let survivor = make_add(&mut dfg, one, one);
        let user = make_add(&mut dfg, replaced, one);
        dfg.add_value_label(replaced, ValueLabel(11));
        dfg.add_value_label(replaced, ValueLabel(33));
        dfg.add_value_label(survivor, ValueLabel(22));
        dfg.add_value_label(survivor, ValueLabel(33));

        let modified = dfg.change_to_alias(replaced, survivor);

        assert_eq!(modified.as_slice(), &[dfg.value_inst(user).unwrap()]);
        assert_eq!(
            dfg.value_labels(survivor),
            &[ValueLabel(11), ValueLabel(22), ValueLabel(33)]
        );
        assert!(dfg.value_labels(replaced).is_empty());
    }

    #[test]
    fn change_to_alias_keeps_labels_when_the_replacement_is_unlabelled() {
        let isa = test_isa();
        let mut dfg = DataFlowGraph::new(ModuleCtx::new(&isa));
        let one = dfg.make_imm_value(Immediate::I32(1));
        let replaced = make_add(&mut dfg, one, one);
        let survivor = make_add(&mut dfg, one, one);
        dfg.add_value_label(replaced, ValueLabel(11));

        dfg.change_to_alias(replaced, survivor);
        // Replacing a value by itself must not lose its labels.
        dfg.change_to_alias(survivor, survivor);

        assert_eq!(dfg.value_labels(survivor), &[ValueLabel(11)]);
    }

    #[test]
    fn shared_values_take_no_labels() {
        let isa = test_isa();
        let mut dfg = DataFlowGraph::new(ModuleCtx::new(&isa));
        let one = dfg.make_imm_value(Immediate::I32(1));
        let labelled = make_add(&mut dfg, one, one);
        dfg.add_value_label(labelled, ValueLabel(11));

        dfg.add_value_label(one, ValueLabel(77));
        assert!(dfg.value_labels(one).is_empty());

        // A value folded to an immediate loses its labels; the immediate stays unlabelled.
        dfg.change_to_alias(labelled, one);
        assert!(dfg.value_labels(labelled).is_empty());
        assert!(dfg.value_labels(one).is_empty());

        // An interned `zero.ty` constant is shared too.
        let zero = dfg.make_zero_value(Type::I8);
        dfg.add_value_label(zero, ValueLabel(77));
        assert!(dfg.value_labels(zero).is_empty());
    }

    #[test]
    fn deleted_values_lose_labels_and_clones_keep_them() {
        let isa = test_isa();
        let mut dfg = DataFlowGraph::new(ModuleCtx::new(&isa));
        let one = dfg.make_imm_value(Immediate::I32(1));
        let value = make_add(&mut dfg, one, one);
        dfg.add_value_label(value, ValueLabel(56));

        let cloned = dfg.clone();
        dfg.delete_inst(dfg.value_inst(value).unwrap());

        assert!(dfg.value_labels(value).is_empty());
        assert_eq!(cloned.value_labels(value), &[ValueLabel(56)]);
    }

    #[test]
    fn import_value_labels_from_adds_labels_of_the_source_value() {
        let isa = test_isa();
        let mut source = DataFlowGraph::new(ModuleCtx::new(&isa));
        let mut target = DataFlowGraph::new(ModuleCtx::new(&isa));
        let one = source.make_imm_value(Immediate::I32(1));
        let from = make_add(&mut source, one, one);
        source.add_value_label(from, ValueLabel(44));
        let one = target.make_imm_value(Immediate::I32(1));
        let to = make_add(&mut target, one, one);
        target.add_value_label(to, ValueLabel(88));

        target.import_value_labels_from(&source, from, to);

        assert_eq!(target.value_labels(to), &[ValueLabel(44), ValueLabel(88)]);
    }
}
