use cranelift_entity::SecondaryMap;
use rustc_hash::{FxHashMap, FxHashSet};
use sonatina_ir::{BlockId, Function, InstId, ValueId};

use super::sym_stack::StackItem;
use crate::{
    bitset::BitSet,
    isa::evm::static_arena_alloc::StackObjId,
    stackalloc::{Action, Actions, Allocator, SpillWord},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SpillStorage {
    Scratch(u32),
    Object(StackObjId),
    Rematerialized,
}

impl SpillStorage {
    /// The action that stores `value` from the stack top into this storage.
    /// `None` for storage materialized without a store.
    pub(super) fn store_action(self, value: ValueId) -> Option<Action> {
        match self {
            SpillStorage::Scratch(slot) => {
                Some(Action::SpillStore(value, SpillWord::Abs(slot * 32)))
            }
            SpillStorage::Object(obj) => Some(Action::SpillStore(value, SpillWord::Obj(obj))),
            SpillStorage::Rematerialized => None,
        }
    }
}

#[derive(Clone, Default)]
pub struct StackifyAlloc {
    pub(super) pre_actions: SecondaryMap<InstId, Actions>,
    pub(super) post_actions: SecondaryMap<InstId, Actions>,

    /// `br_table` lowering uses per-case action sequences stored in IR case order.
    pub(super) brtable_actions: SecondaryMap<InstId, Vec<Actions>>,

    /// `br_table` instructions lowered through a packed jump table instead of
    /// per-case equality comparisons.
    pub(super) jump_table_insts: BitSet<InstId>,

    /// Finalized storage for every spilled value. Single source of truth; the
    /// object/scratch projections below are derived from it on demand.
    pub(crate) spill_storage: SecondaryMap<ValueId, Option<SpillStorage>>,
    pub(crate) remat_actions: SecondaryMap<ValueId, Option<Action>>,

    /// The stack each planned block starts with, top first, when the builder
    /// records it: values are canonical aliases, so equal immediates share one.
    /// Below the last item the stack is the caller's, or unused.
    pub(crate) entry_stacks: SecondaryMap<BlockId, Option<Vec<StackItem>>>,
}

impl StackifyAlloc {
    #[cfg(test)]
    pub(crate) fn set_object_spill_for_test(&mut self, value: ValueId, obj: StackObjId) {
        self.set_spill_object(value, obj);
    }

    /// The scratch slot of each value spilled to one.
    pub(crate) fn scratch_slots(&self) -> impl Iterator<Item = u32> + '_ {
        self.spill_storage
            .values()
            .filter_map(|storage| match storage {
                Some(SpillStorage::Scratch(slot)) => Some(*slot),
                _ => None,
            })
    }

    pub(crate) fn uses_scratch_spills(&self) -> bool {
        self.scratch_slots().next().is_some()
    }

    pub(crate) fn storage_for_value(&self, value: ValueId) -> Option<SpillStorage> {
        self.spill_storage[value]
    }

    #[cfg(test)]
    pub(crate) fn spill_obj(&self, value: ValueId) -> Option<StackObjId> {
        match self.spill_storage[value] {
            Some(SpillStorage::Object(obj)) => Some(obj),
            _ => None,
        }
    }

    /// Appends `action` to the actions that run before `inst`.
    #[cfg(test)]
    pub(crate) fn push_pre_action_for_test(&mut self, inst: InstId, action: Action) {
        self.pre_actions[inst].push(action);
    }

    pub(crate) fn scratch_slot(&self, value: ValueId) -> Option<u32> {
        match self.spill_storage[value] {
            Some(SpillStorage::Scratch(slot)) => Some(slot),
            _ => None,
        }
    }

    /// Iterate `(value, obj)` pairs for every object-stored spill.
    pub(crate) fn object_spills(&self) -> impl Iterator<Item = (ValueId, StackObjId)> + '_ {
        self.spill_storage.iter().filter_map(|(value, storage)| {
            if let Some(SpillStorage::Object(obj)) = storage {
                Some((value, *obj))
            } else {
                None
            }
        })
    }

    /// The one mutation downstream needs (final spill re-homing).
    pub(crate) fn set_spill_object(&mut self, value: ValueId, obj: StackObjId) {
        self.spill_storage[value] = Some(SpillStorage::Object(obj));
    }

    pub(crate) fn for_each_action(&self, mut f: impl FnMut(&Action)) {
        for actions in self.pre_actions.values() {
            for action in actions {
                f(action);
            }
        }
        for actions in self.post_actions.values() {
            for action in actions {
                f(action);
            }
        }
        for cases in self.brtable_actions.values() {
            for actions in cases {
                for action in actions {
                    f(action);
                }
            }
        }
    }

    pub(crate) fn validate_spill_storage(&self) {
        let objects: FxHashSet<StackObjId> = self.object_spills().map(|(_, obj)| obj).collect();
        self.for_each_action(|action| {
            if let Action::SpillLoad(_, SpillWord::Obj(id))
            | Action::SpillStore(_, SpillWord::Obj(id)) = action
            {
                assert!(
                    objects.contains(id),
                    "stackify emitted object action for non-object spill {}",
                    id.as_u32()
                );
            }
        });
    }
    /// Ensure `inst`'s pre/post action entries exist (empty if never planned), so that map-wide
    /// transforms like [`Self::rewrite_action_lists`] visit them.
    pub(crate) fn touch_inst_actions(&mut self, inst: InstId) {
        let _ = &mut self.pre_actions[inst];
        let _ = &mut self.post_actions[inst];
    }

    /// Replace every stored pre/post/`br_table` action list in place with the result of the
    /// given transforms (each consumes the old list and returns the rewritten one).
    pub(crate) fn rewrite_action_lists(
        &mut self,
        mut pre: impl FnMut(InstId, Actions) -> Actions,
        mut post: impl FnMut(InstId, Actions) -> Actions,
        mut br_case: impl FnMut(Actions) -> Actions,
    ) {
        for (inst, actions) in self.pre_actions.iter_mut() {
            *actions = pre(inst, std::mem::take(actions));
        }
        for (inst, actions) in self.post_actions.iter_mut() {
            *actions = post(inst, std::mem::take(actions));
        }
        for cases in self.brtable_actions.values_mut() {
            for actions in cases.iter_mut() {
                *actions = br_case(std::mem::take(actions));
            }
        }
    }

    pub(crate) fn remap_stack_objects(&mut self, remap: &FxHashMap<StackObjId, StackObjId>) {
        fn remap_actions(actions: &mut Actions, remap: &FxHashMap<StackObjId, StackObjId>) {
            for action in actions {
                if let Action::SpillLoad(_, SpillWord::Obj(obj))
                | Action::SpillStore(_, SpillWord::Obj(obj)) = action
                    && let Some(new_obj) = remap.get(obj)
                {
                    *obj = *new_obj;
                }
            }
        }

        for actions in self.pre_actions.values_mut() {
            remap_actions(actions, remap);
        }
        for actions in self.post_actions.values_mut() {
            remap_actions(actions, remap);
        }
        for cases in self.brtable_actions.values_mut() {
            for actions in cases {
                remap_actions(actions, remap);
            }
        }
        for storage in self.spill_storage.values_mut() {
            if let Some(SpillStorage::Object(obj)) = storage
                && let Some(new_obj) = remap.get(obj)
            {
                *obj = *new_obj;
            }
        }
    }
}

impl Allocator for StackifyAlloc {
    fn enter_function(&self, function: &Function) -> Actions {
        let mut act = Actions::new();
        for (idx, &arg) in function.arg_values.iter().enumerate() {
            debug_assert!(
                idx < super::DUP_MAX,
                "function arg depth exceeds DUP16 reach"
            );
            if let Some(store) = self
                .storage_for_value(arg)
                .and_then(|storage| storage.store_action(arg))
            {
                act.push(Action::StackDup(idx as u8));
                act.push(store);
            }
        }
        act
    }

    fn pre_inst(&self, inst: InstId) -> &Actions {
        &self.pre_actions[inst]
    }

    fn br_table_case(&self, inst: InstId, case_index: usize) -> &Actions {
        self.brtable_actions[inst]
            .get(case_index)
            .unwrap_or_else(|| {
                panic!(
                    "missing br_table case actions for inst {} case {}",
                    inst.as_u32(),
                    case_index
                )
            })
    }

    fn post_inst(&self, inst: InstId) -> &Actions {
        &self.post_actions[inst]
    }

    fn br_table_uses_jump_table(&self, inst: InstId) -> bool {
        self.jump_table_insts.contains(inst)
    }
}
