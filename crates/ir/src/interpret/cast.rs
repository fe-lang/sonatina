use super::{Action, EvalValue, Interpret, State, imm_ty, single_result};
use crate::inst::cast::*;

impl Interpret for Sext {
    fn interpret(&self, state: &mut dyn State) -> super::EvalResults {
        state.set_action(Action::Continue);

        let value = state.lookup_val(*self.from());
        let ty = self.ty();

        single_result(value.with_imm(|value| value.sext(*ty)))
    }
}

impl Interpret for Zext {
    fn interpret(&self, state: &mut dyn State) -> super::EvalResults {
        state.set_action(Action::Continue);

        let value = state.lookup_val(*self.from());
        let ty = self.ty();

        single_result(value.with_imm(|value| value.zext(*ty)))
    }
}

impl Interpret for Trunc {
    fn interpret(&self, state: &mut dyn State) -> super::EvalResults {
        let value = state.lookup_val(*self.from());
        let ty = self.ty();
        state.set_action(Action::Continue);

        single_result(value.with_imm(|value| value.trunc(*ty)))
    }
}

impl Interpret for TruncNuw {
    fn interpret(&self, state: &mut dyn State) -> super::EvalResults {
        let value = state.lookup_val(*self.from());
        let ty = self.ty();
        state.set_action(Action::Continue);

        single_result(value.with_imm(|value| value.trunc(*ty)))
    }
}

impl Interpret for Bitcast {
    fn interpret(&self, state: &mut dyn State) -> super::EvalResults {
        state.set_action(Action::Continue);
        let value = state.lookup_val(*self.from());
        let from = state.dfg().value_ty(*self.from());
        let to = *self.ty();
        if value.is_unknown() || from == to {
            return single_result(value);
        }
        let repr = imm_ty(&state.dfg().ctx, to);
        if let EvalValue::Imm(imm) = value
            && repr.is_immediate()
        {
            single_result(imm.bitcast(repr).into())
        } else {
            single_result(state.bitcast_aggregate(value, from, to))
        }
    }
}

impl Interpret for IntToPtr {
    fn interpret(&self, state: &mut dyn State) -> super::EvalResults {
        state.set_action(Action::Continue);
        let value = state.lookup_val(*self.from());
        let from_ty = state.dfg().value_ty(*self.from());

        single_result(value.with_imm(|value| {
            let ptr_repr = state.dfg().ctx.type_layout.pointer_repl();
            if from_ty > ptr_repr {
                value.trunc(ptr_repr)
            } else {
                value.zext(ptr_repr)
            }
        }))
    }
}

impl Interpret for PtrToInt {
    fn interpret(&self, state: &mut dyn State) -> super::EvalResults {
        state.set_action(Action::Continue);
        let value = state.lookup_val(*self.from());
        let ty = self.ty();

        single_result(value.with_imm(|value| {
            let ptr_repr = state.dfg().ctx.type_layout.pointer_repl();
            if *ty > ptr_repr {
                value.zext(*ty)
            } else {
                value.trunc(*ty)
            }
        }))
    }
}
