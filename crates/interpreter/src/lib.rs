use std::mem;

use cranelift_entity::SecondaryMap;
use sonatina_ir::{
    BlockId, DataFlowGraph, Function, I256, Immediate, InstId, Module, Type, Value, ValueId,
    interpret::{Action, EvalResults, EvalValue, Interpret, State, imm_ty},
    isa::Endian,
    module::{FuncRef, ModuleCtx, RoFuncStore},
    prelude::*,
    types::CompoundType,
};

pub struct Machine {
    frames: Vec<Frame>,
    pc: InstId,
    action: Action,
    pub funcs: RoFuncStore,
    pub module_ctx: ModuleCtx,
    memory: Vec<u8>,
    free_region: usize,
}

impl Machine {
    pub fn new(module: Module) -> Self {
        Self {
            frames: Vec::new(),
            // Dummy pc
            pc: InstId(0),
            action: Action::Continue,
            funcs: module.func_store.into_read_only(),
            module_ctx: module.ctx,
            memory: Vec::new(),
            free_region: 0,
        }
    }

    pub fn run(&mut self, func_ref: FuncRef, args: Vec<EvalValue>) -> EvalValue {
        let results = self.run_results(func_ref, args);
        match results.as_slice() {
            [] => EvalValue::Unknown,
            [value] => value.clone(),
            _ => panic!("run called on multi-return function {func_ref:?}"),
        }
    }

    pub fn run_results(&mut self, func_ref: FuncRef, args: Vec<EvalValue>) -> EvalResults {
        let func = self.funcs.get(&func_ref).unwrap();
        let frame = Frame::new(func_ref, func, args);
        self.frames.push(frame);
        self.action = Action::Continue;
        self.run_on_func()
    }

    pub fn clear_state(&mut self) {
        self.frames.clear();
        self.memory.clear();
    }

    fn top_frame(&self) -> &Frame {
        self.frames.last().unwrap()
    }

    fn top_frame_mut(&mut self) -> &mut Frame {
        self.frames.last_mut().unwrap()
    }

    fn top_func(&self) -> &Function {
        self.funcs.get(&self.top_frame().func).unwrap()
    }

    fn run_on_func(&mut self) -> EvalResults {
        let layout = &self.top_func().layout;
        let entry_block = layout.entry_block().unwrap();
        let first_inst = layout.first_inst_of(entry_block).unwrap();
        self.pc = first_inst;

        loop {
            let inst = self.top_func().dfg.inst(self.pc);
            let inst = dyn_clone::clone_box(inst);
            let Some(interpretable): Option<&dyn Interpret> =
                InstDowncast::downcast(self.top_func().inst_set(), inst.as_ref())
            else {
                panic!("`Intepret is not yet implemented for `{}`", inst.as_text());
            };

            let eval_results = interpretable.interpret(self);
            let ir_results = self.top_func().dfg.inst_results(self.pc).to_vec();
            assert_eq!(
                eval_results.len(),
                ir_results.len(),
                "interpreter result count mismatch for {:?}",
                self.pc
            );
            for (value, eval) in ir_results.iter().zip(eval_results) {
                self.top_frame_mut().map_val(*value, eval);
            }

            match self.action.clone() {
                Action::Continue => {
                    self.pc = self.top_func().layout.next_inst_of(self.pc).unwrap();
                }

                Action::JumpTo(next_block) => {
                    let current_block = self.top_func().layout.inst_block(self.pc);
                    self.top_frame_mut().prev_block = Some(current_block);
                    self.pc = self.top_func().layout.first_inst_of(next_block).unwrap();
                }

                Action::FallThrough => {
                    panic!("fall through detected!")
                }

                Action::Return(results) => return results,
            }
        }
    }
}

pub struct Frame {
    func: FuncRef,
    locals: SecondaryMap<ValueId, EvalValue>,
    prev_block: Option<BlockId>,
}

impl Frame {
    fn new(func_ref: FuncRef, func: &Function, arg_e_values: Vec<EvalValue>) -> Self {
        let arg_values = &func.arg_values;
        assert_eq!(arg_values.len(), arg_e_values.len());

        let mut frame = Self {
            func: func_ref,
            locals: SecondaryMap::default(),
            prev_block: None,
        };

        for (arg_val, arg_e_val) in arg_values.iter().zip(arg_e_values) {
            frame.map_val(
                *arg_val,
                arg_e_val.fixed(func.ctx(), func.dfg.value_ty(*arg_val)),
            );
        }

        frame
    }

    fn map_val(&mut self, val: ValueId, e_val: EvalValue) {
        self.locals[val] = e_val;
    }
}

impl State for Machine {
    fn lookup_val(&mut self, value_id: ValueId) -> EvalValue {
        let value = self.top_func().dfg.value(value_id);
        match value {
            Value::Immediate { imm, .. } => (*imm).into(),
            // Fixing the unspecified value gives each part zero.
            Value::Zero { ty } => {
                let ty = *ty;
                EvalValue::Unknown.fixed(&self.module_ctx, ty)
            }
            Value::Global { .. } => {
                todo!()
            }
            _ => self.top_frame().locals[value_id].clone(),
        }
    }

    fn call_func(&mut self, func_ref: FuncRef, args: Vec<EvalValue>) -> EvalResults {
        let ret_addr = self.pc;
        let caller_action = mem::replace(&mut self.action, Action::Continue);

        let func = self.funcs.get(&func_ref).unwrap();
        if func.layout.entry_block().is_none() {
            let name = self
                .module_ctx
                .func_sig(func_ref, |sig| sig.name().to_string());
            panic!("the interpreter cannot call %{name}, which has no body");
        }
        let new_frame = Frame::new(func_ref, func, args);
        self.frames.push(new_frame);

        let ret_tys = self
            .module_ctx
            .func_sig(func_ref, |sig| sig.ret_tys().to_vec());
        let result = self
            .run_on_func()
            .into_iter()
            .zip(ret_tys)
            .map(|(value, ty)| value.fixed(&self.module_ctx, ty))
            .collect();

        self.frames.pop();
        self.pc = ret_addr;
        self.action = caller_action;

        result
    }

    fn set_action(&mut self, action: Action) {
        self.action = action
    }

    fn prev_block(&mut self) -> BlockId {
        let frame = self.top_frame();
        frame.prev_block.unwrap()
    }

    // Memory never written reads as zero, which refines the unspecified value
    // it holds.
    fn load(&mut self, addr: EvalValue, ty: Type) -> EvalValue {
        let Some(addr) = addr.as_imm().and_then(nonnegative_imm_usize) else {
            return EvalValue::Unknown.fixed(&self.module_ctx, ty);
        };
        let size = self.module_ctx.size_of_unchecked(ty);

        // Load a value of aggregate type.
        if !(ty.is_integral() || ty.is_float() || ty.is_pointer(&self.module_ctx)) {
            let mut fields = Vec::new();

            match ty.resolve_compound(&self.module_ctx).unwrap() {
                CompoundType::Array { .. } | CompoundType::Struct(_) => {
                    let field_count = self
                        .module_ctx
                        .aggregate_len(ty)
                        .expect("aggregate types must have a field count");
                    for idx in 0..field_count {
                        let (field_offset, field_ty) = self
                            .module_ctx
                            .aggregate_elem_offset(ty, idx)
                            .expect("aggregate types must have field offsets");
                        let elem_addr =
                            EvalValue::Imm(Immediate::I256(I256::from(addr + field_offset)));
                        let elem = self.load(elem_addr, field_ty);
                        fields.push(elem);
                    }
                }

                CompoundType::Ptr(_) => {
                    unreachable!()
                }

                CompoundType::ObjRef(_) => {
                    panic!("object references can't be loaded from raw memory");
                }

                CompoundType::ConstRef(_) => {
                    panic!("const references can't be loaded from raw memory");
                }

                CompoundType::Func { .. } => {
                    panic!("function type can't be placed in memory");
                }

                CompoundType::Enum(_) => {
                    panic!("enum values must be lowered before raw-memory loads");
                }
            }

            return EvalValue::Aggregate { fields, ty };
        }

        // Load the scalar's storage bits.
        let mut bytes = vec![0; size];
        let available = self.memory.len().saturating_sub(addr).min(size);
        if available > 0 {
            bytes[..available].copy_from_slice(&self.memory[addr..addr + available]);
        }
        let value_i256 = match self.module_ctx.endian() {
            Endian::Be => I256::from_be_bytes(&bytes),
            Endian::Le => I256::from_le_bytes(&bytes),
        };

        EvalValue::Imm(Immediate::from_bits(
            value_i256.to_u256(),
            imm_ty(&self.module_ctx, ty),
        ))
    }

    fn store(&mut self, addr: EvalValue, value: EvalValue, ty: Type) -> EvalValue {
        if value.is_unknown() {
            return EvalValue::Unknown;
        }

        let Some(addr) = addr.as_imm() else {
            panic!("store to a non-immediate address")
        };
        let Some(addr) = nonnegative_imm_usize(addr) else {
            return EvalValue::Unknown;
        };
        let size = self.module_ctx.size_of_unchecked(ty);
        if addr + size > self.memory.len() {
            self.memory.resize(addr + size, 0);
        }

        // Store a value of aggregate type.
        if !(ty.is_integral() || ty.is_float() || ty.is_pointer(&self.module_ctx)) {
            let EvalValue::Aggregate {
                fields,
                ty: value_ty,
            } = value
            else {
                unreachable!();
            };
            debug_assert_eq!(value_ty, ty, "aggregate store type mismatch");

            match ty.resolve_compound(&self.module_ctx).unwrap() {
                CompoundType::Array { .. } | CompoundType::Struct(_) => {
                    let field_count = self
                        .module_ctx
                        .aggregate_len(ty)
                        .expect("aggregate types must have a field count");
                    if fields.len() != field_count {
                        debug_assert_eq!(
                            fields.len(),
                            field_count,
                            "aggregate value field count must match type"
                        );
                        return EvalValue::Unknown;
                    }

                    for (idx, field) in fields.iter().enumerate() {
                        let (field_offset, field_ty) = self
                            .module_ctx
                            .aggregate_elem_offset(ty, idx)
                            .expect("aggregate types must have field offsets");
                        let elem_addr =
                            EvalValue::Imm(Immediate::I256(I256::from(addr + field_offset)));
                        let _ = self.store(elem_addr, field.clone(), field_ty);
                    }
                }

                CompoundType::Ptr(_) => {
                    unreachable!()
                }

                CompoundType::ObjRef(_) => {
                    panic!("object references can't be stored in raw memory");
                }

                CompoundType::ConstRef(_) => {
                    panic!("const references can't be stored in raw memory");
                }

                CompoundType::Func { .. } => {
                    panic!("Function can't be stored in memory");
                }

                CompoundType::Enum(_) => {
                    panic!("enum values must be lowered before raw-memory stores");
                }
            }

            return EvalValue::Unknown;
        }

        // Store the scalar's storage bits.
        let Some(value) = value.as_imm() else {
            panic!("non-immediate value in a scalar store");
        };
        match self.module_ctx.endian() {
            Endian::Be => {
                // EVM stores the sign-extended value in a full word.
                let v = value.as_i256().to_u256();
                let bytes = v.to_big_endian();
                let slice = &bytes[bytes.len() - size..];
                self.memory[addr..addr + size].copy_from_slice(slice);
            }
            Endian::Le => {
                let bytes = value.to_bits().to_little_endian();
                let slice = &bytes[..size];
                self.memory[addr..addr + size].copy_from_slice(slice);
            }
        }

        EvalValue::Unknown
    }

    fn bitcast_aggregate(&mut self, value: EvalValue, from: Type, to: Type) -> EvalValue {
        let ctx = &self.module_ctx;
        for ty in [from, to] {
            let repr = imm_ty(ctx, ty);
            if !repr.is_integral() && !repr.is_float() && ctx.aggregate_len(ty).is_none() {
                return EvalValue::Unknown;
            }
        }
        // Reuse the target's store/load layout in zero-filled scratch space.
        // No address escapes and repeated casts consume no guest allocations.
        let start = self.memory.len();
        let addr = EvalValue::Imm(Immediate::I256(start.into()));
        self.store(addr.clone(), value, from);
        let result = self.load(addr, to);
        self.memory.truncate(start);
        result
    }

    fn alloca(&mut self, ty: Type) -> EvalValue {
        let ptr = self.free_region;
        self.free_region += self.module_ctx.size_of_unchecked(ty);
        EvalValue::Imm(Immediate::I256(I256::from(ptr)))
    }

    fn dfg(&self) -> &DataFlowGraph {
        &self.top_func().dfg
    }
}

fn nonnegative_imm_usize(imm: Immediate) -> Option<usize> {
    imm.to_nonnegative_usize()
}

#[cfg(test)]
mod tests {
    use sonatina_ir::{builder::test_util::test_module_builder, interpret::EvalValue};

    use super::*;

    #[test]
    fn negative_memory_addresses_are_rejected() {
        let mut machine = Machine::new(test_module_builder().build());
        machine.memory = vec![1, 2, 3, 4];

        // Memory it cannot reach reads as zero.
        assert_eq!(
            machine.load(EvalValue::Imm(Immediate::I8(-1)), Type::I8),
            EvalValue::Imm(Immediate::I8(0))
        );

        let before = machine.memory.clone();
        assert_eq!(
            machine.store(
                EvalValue::Imm(Immediate::I8(-1)),
                EvalValue::Imm(Immediate::I8(9)),
                Type::I8,
            ),
            EvalValue::Unknown
        );
        assert_eq!(machine.memory, before);
    }
}
