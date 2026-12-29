//! A consecutive region of a binary network. At each layer, all lanes apply the same
//! total pair function to two data words and an optional parameter pair.
//! Field arithmetic, shape and parameter selection stay with the client.

use naga::{
    AddressSpace, ArraySize, Barrier, BinaryOperator as Op, Binding, Block, BuiltIn, EntryPoint,
    Expression as E, Function, FunctionArgument, GlobalVariable, Handle, Literal, Module, Scalar,
    ShaderStage, Statement, Type, TypeInner, VectorSize,
};
use sonatina_ir::{Module as IrModule, Type as IrType, inst::data::ExtractValue, module::FuncRef};

use super::{
    CheckedShaderProgram, LogicalAccess, StageBinding, TargetProfile, WorkgroupScratchPolicy,
    binding_key,
    lower::{SPAN, lower_pure_helpers, validate_workgroup_size},
};
use crate::transform::aggregate::shape::const_u32;

#[derive(Clone, Copy, Debug)]
pub struct PairPass {
    pub depth: u32,
    pub start: u32,
    pub width: u32,
    /// Bit i publishes the cut after local layer i. The last bit is mandatory.
    pub publish: u32,
}

/// A uniform helper or one total, ABI-compatible helper per local layer.
/// Host-side selection keeps calls uniform across the entire workgroup.
pub enum PairProgram {
    /// Run adjacent independent regions together. The low invocation
    /// digits select the region, the remaining digits its local lane.
    Interleaved {
        regions: u32,
        program: Box<PairProgram>,
    },
    Uniform(FuncRef),
    Layers(Vec<FuncRef>),
    /// One helper and a parameter index projection per layer. Pack the
    /// selected slot bits from low to high, then concatenate the tables.
    /// The caller must show that discarded bits cannot affect parameters.
    Projected(Vec<(FuncRef, u32)>),
    /// Stable partition of the input and final output address digits.
    /// Move selected bits low, retaining all remaining bits above them.
    /// Adjacent passes must agree on the mask at their common cut.
    /// Intermediate publications and parameters keep logical coordinates.
    Placed {
        layers: Vec<(FuncRef, u32)>,
        input_low: u32,
        output_low: u32,
        /// Bit i keeps the exchange after step i within an invocation.
        private: u32,
    },
}

impl From<FuncRef> for PairProgram {
    fn from(entry: FuncRef) -> Self {
        Self::Uniform(entry)
    }
}

impl PairPass {
    fn check(self, masks: Option<&[u32]>, regions: u32) -> Result<u32, String> {
        if !(1..=22).contains(&self.depth)
            || !(1..=11).contains(&self.width)
            || self.start > self.depth
            || self.width > self.depth - self.start
        {
            return Err("invalid pair region or more than 16 KiB of shared memory".into());
        }
        if self.publish >> (self.width - 1) != 1 {
            return Err("publication mask must end at the final cut".into());
        }
        if !regions.is_power_of_two()
            || regions > 256
            || regions > (1 << (self.depth - self.width))
            || regions > (2048 >> self.width)
        {
            return Err("invalid region count for dispatch or shared storage".into());
        }
        if ((1u32 << (self.depth - self.width)) / regions) > 65535 {
            return Err("pair region exceeds portable one-dimensional dispatch".into());
        }
        let n = 1u32 << self.depth;
        if n * self.publish.count_ones() > 1 << 25 {
            return Err("pair output exceeds 128 MiB".into());
        }
        let count = if let Some(masks) = masks {
            if masks.len() != self.width as usize || masks.iter().any(|&m| m >= n) {
                return Err("expected one in-range parameter projection per layer".into());
            }
            masks.iter().map(|m| 1u32 << m.count_ones()).sum()
        } else {
            n * self.width
        };
        if count > (1 << 25) {
            return Err("pair parameters exceed 128 MiB".into());
        }
        Ok(count)
    }
}

fn emit(func: &mut Function, expr: E) -> Handle<E> {
    let from = func.expressions.len();
    let handle = func.expressions.append(expr, SPAN);
    func.body
        .push(Statement::Emit(func.expressions.range_from(from)), SPAN);
    handle
}

// Place the bits of a constant batch number among the invocation bits.
fn scatter(mut value: u32, mut mask: u32) -> u32 {
    let mut slot = 0;
    while mask != 0 {
        slot |= (value & 1) << mask.trailing_zeros();
        value >>= 1;
        mask &= mask - 1;
    }
    slot
}

fn insert_zero(value: u32, bit: u32) -> u32 {
    value + (value & !((1 << bit) - 1))
}

// Each layer inserts its output digit. The next pair takes its two
// operands from slots differing only in the top bit. That bit must
// belong to the batch, or the operands belong to different invocations.
fn owners(width: u32, private: u32, regions: u32) -> Result<Vec<u32>, String> {
    if private >> (width - 1) != 0 {
        return Err("private cut outside pair region".into());
    }
    let lanes = 1 << (width - 1);
    let initial = lanes.min(256 / regions) - 1;
    let mut masks = vec![initial];
    for step in 0..width - 1 {
        let next = if private & (1 << step) == 0 {
            initial
        } else {
            insert_zero(masks[step as usize], step)
        };
        if next >= lanes {
            return Err("private exchange crosses invocations".into());
        }
        masks.push(next);
    }
    Ok(masks)
}

type X = Handle<E>;

#[derive(Default)]
struct Code(Function);

impl Code {
    fn literal(&mut self, v: u32) -> X {
        self.0.expressions.append(E::Literal(Literal::U32(v)), SPAN)
    }
    fn op(&mut self, op: Op, left: X, right: X) -> X {
        emit(&mut self.0, E::Binary { op, left, right })
    }
    fn imm(&mut self, op: Op, left: X, value: u32) -> X {
        let right = self.literal(value);
        self.op(op, left, right)
    }
    // Each maximal run contributes a disjoint digit to the packed index.
    fn project(&mut self, index: X, mut mask: u32) -> X {
        let mut packed = None;
        let mut bits = 0;
        while mask != 0 {
            let shift = mask.trailing_zeros();
            let width = (mask >> shift).trailing_ones();
            let run = ((1 << width) - 1) << shift;
            let mut digit = self.imm(Op::And, index, run);
            if shift != bits {
                digit = self.imm(Op::ShiftRight, digit, shift - bits);
            }
            packed = Some(match packed {
                None => digit,
                Some(lo) => self.op(Op::InclusiveOr, lo, digit),
            });
            mask ^= run;
            bits += width;
        }
        packed.unwrap_or_else(|| self.literal(0))
    }
    fn read(&mut self, base: X, index: X) -> X {
        let pointer = emit(&mut self.0, E::Access { base, index });
        emit(&mut self.0, E::Load { pointer })
    }
    fn store(&mut self, base: X, index: X, value: X) {
        let pointer = emit(&mut self.0, E::Access { base, index });
        self.0.body.push(Statement::Store { pointer, value }, SPAN);
    }
    fn owned_lane(&mut self, lane: X, mut mask: u32, fixed: u32) -> X {
        let mut digit = 0;
        let mut result = None;
        while mask != 0 {
            let start = mask.trailing_zeros();
            let run = ((1 << (mask >> start).trailing_ones()) - 1) << start;
            let mut part = lane;
            if start != digit {
                part = self.imm(Op::ShiftLeft, part, start - digit);
            }
            part = self.imm(Op::And, part, run);
            result = Some(match result {
                None => part,
                Some(prev) => self.op(Op::InclusiveOr, prev, part),
            });
            digit += run.count_ones();
            mask ^= run;
        }
        self.imm(Op::InclusiveOr, result.unwrap(), fixed)
    }
    fn place(&mut self, index: X, low: u32, full: u32) -> X {
        if low & (low + 1) == 0 {
            return index;
        }
        let lo = self.project(index, low);
        let hi = self.project(index, full ^ low);
        let shifted = self.imm(Op::ShiftLeft, hi, low.count_ones());
        self.op(Op::InclusiveOr, shifted, lo)
    }
    // Insert the completed local digit in the global index. The other
    // local bits still select input slices separated by 'stride'.
    fn embed(&mut self, region: X, k: X, stride: u32, start: u32, step: u32) -> X {
        let slice = self.imm(Op::ShiftRight, k, step);
        let offset = self.imm(Op::Multiply, slice, stride);
        let base = self.op(Op::Add, region, offset);
        let outer = self.imm(Op::ShiftRight, base, start);
        let high = self.imm(Op::ShiftLeft, outer, start + step);
        let digit = self.imm(Op::And, k, (1 << step) - 1);
        let mid = self.imm(Op::ShiftLeft, digit, start);
        let low = self.imm(Op::And, base, (1 << start) - 1);
        let top = self.op(Op::Add, high, mid);
        self.op(Op::Add, top, low)
    }
}

fn array(module: &mut Module, base: Handle<Type>, count: u32, name: Option<&str>) -> Handle<Type> {
    module.types.insert(
        Type {
            name: name.map(str::to_owned),
            inner: TypeInner::Array {
                base,
                size: ArraySize::Constant(count.try_into().unwrap()),
                stride: 4,
            },
        },
        SPAN,
    )
}

// Only omit a read when every use projects a known field. Passing the
// record on, returning it, or joining it through a phi needs both words.
// Leave the binding and row offsets unchanged even for a partial read.
fn parameter_fields(source: &IrModule, id: FuncRef) -> [bool; 2] {
    source.func_store.view(id, |body| {
        let Some(&arg) = body.arg_values.get(1) else {
            return [false; 2];
        };
        let mut used = [false; 2];
        for &user in body.dfg.users(arg) {
            let Some(extract) = body.dfg.downcast::<&ExtractValue>(user) else {
                return [true; 2];
            };
            let Some(index @ 0..=1) = const_u32(&body.dfg, *extract.idx()) else {
                return [true; 2];
            };
            used[index as usize] = true;
        }
        // An entirely unused record must still keep the declared binding
        // visible to reflection. Removing it would change the host ABI.
        if used == [false; 2] { [true; 2] } else { used }
    })
}

/// Validates the layer helpers and compiles one pass of a binary network.
///
/// Dispatch `(1 << (depth - width)) / regions` workgroups along X, with Y and Z
/// both 1. Use the reflected workgroup size. Only [`PairProgram::Interleaved`]
/// changes `regions` from 1.
///
/// Group 0 has three arrays of 32-bit words. Let `n = 1 << depth`.
///
/// - Binding 0 holds `n` input words.
/// - Binding 1 receives `n` words per set bit in `publish`, in layer order.
/// - Binding 2 holds the parameter tables in layer order. Each table has `n`
///   words, or `1 << mask.count_ones()` words for a projected layer.
///
/// At local layer `t` (starting at zero), pair logical indices `i` and
/// `i + n / 2` for each `i < n / 2`. Insert a bit at position `start + t` in
/// `i`, counting from the least significant bit. The first result goes to
/// the index with a zero inserted, the second to the index with a one.
/// The placement masks in [`PairProgram::Placed`] reorder the input and
/// final output. Intermediate publications keep their logical indices.
///
/// Keep the output range disjoint from both read ranges. Even an identity
/// helper maps `[0, 1, 2, 3]` to `[0, 2, 1, 3]` in one layer at `start = 0`.
/// An in-place launch could overwrite input 1 before its workgroup reads it.
pub fn compile_pair_pass(
    source: &IrModule,
    entry: impl Into<PairProgram>,
    pass: PairPass,
    profile: TargetProfile,
) -> Result<CheckedShaderProgram, String> {
    if profile.max_storage_buffers < 3 {
        return Err(format!(
            "pair pass uses 3 storage buffers, profile limit is {}",
            profile.max_storage_buffers
        ));
    }
    let (regions, program) = match entry.into() {
        PairProgram::Interleaved { regions, program } => (regions, *program),
        other => (1, other),
    };
    let projections = match &program {
        PairProgram::Projected(layers) | PairProgram::Placed { layers, .. } => {
            Some(layers.iter().map(|pair| pair.1).collect::<Vec<_>>())
        }
        _ => None,
    };
    let words = pass.check(projections.as_deref(), regions)?;
    let (input_low, output_low, private) = match &program {
        PairProgram::Placed {
            input_low,
            output_low,
            private,
            ..
        } => (*input_low, *output_low, *private),
        _ => (0, 0, 0),
    };
    if (input_low | output_low) >= 1 << pass.depth {
        return Err("address digit outside pair domain".into());
    }
    let entries: Vec<FuncRef> = match program {
        PairProgram::Projected(layers) | PairProgram::Placed { layers, .. } => {
            layers.into_iter().map(|pair| pair.0).collect()
        }
        PairProgram::Interleaved { .. } => {
            return Err("combine nested region counts before lowering".into());
        }
        PairProgram::Uniform(id) => vec![id; pass.width as usize],
        PairProgram::Layers(ids) if ids.len() == pass.width as usize => ids,
        PairProgram::Layers(_) => return Err("expected one helper per pair layer".into()),
    };

    let lanes = 1u32 << (pass.width - 1);
    let physical = lanes.min(256 / regions);
    let workgroup_size = [physical * regions, 1, 1];
    validate_workgroup_size(&profile, workgroup_size)?;

    let (mut module, word_ty, lowered_handles) = lower_pure_helpers(source, &entries)?;
    let mut targets = Vec::with_capacity(entries.len());
    for (id, target) in entries.into_iter().zip(lowered_handles) {
        let f = &module.functions[target];
        if !(1..=2).contains(&f.arguments.len()) {
            return Err("expected a data pair and optional parameter pair".into());
        }
        let result = f.result.as_ref().ok_or("missing pair result")?.ty;
        for ty in f.arguments.iter().map(|a| a.ty).chain([result]) {
            if !matches!(&module.types[ty].inner, TypeInner::Struct { members, span: 8 }
                if members.len() == 2 && members.iter().all(|m| m.ty == word_ty))
            {
                return Err("pair pass expects two-word records".into());
            }
        }
        targets.push((target, parameter_fields(source, id)));
    }

    let PairPass {
        depth,
        start,
        width,
        publish,
    } = pass;
    let n = 1 << depth;
    let stride = n >> width;
    let masks = owners(width, private, regions)?;
    let mut c = Code::default();
    let mut stage_bindings = Vec::with_capacity(3);
    let mut add_binding = |name: &str, binding_desc: StageBinding, count: u32| {
        let ty = array(&mut module, word_ty, count, None);
        let var = module.global_variables.append(
            GlobalVariable {
                name: Some(name.to_owned()),
                space: AddressSpace::Storage {
                    access: binding_desc.logical.wire_storage_access(),
                },
                binding: Some(binding_key(binding_desc.group, binding_desc.binding)),
                ty,
                init: None,
                memory_decorations: Default::default(),
            },
            SPAN,
        );
        stage_bindings.push((binding_desc, var));
        c.0.expressions.append(E::GlobalVariable(var), SPAN)
    };
    let input = add_binding(
        "inputs",
        StageBinding::new(0, IrType::I32, LogicalAccess::ReadOnly),
        n,
    );
    let output = add_binding(
        "outputs",
        StageBinding::new(1, IrType::I32, LogicalAccess::WriteOnly),
        n * publish.count_ones(),
    );
    let coefficients = add_binding(
        "parameters",
        StageBinding::new(2, IrType::I32, LogicalAccess::ReadOnly),
        words,
    );

    let mut banks = Vec::new();
    for _ in 0..(width - 1).min(2) {
        let ty = array(
            &mut module,
            word_ty,
            2 * lanes * regions,
            Some("PairExchange"),
        );
        let var = module.global_variables.append(
            GlobalVariable {
                name: None,
                space: AddressSpace::WorkGroup,
                binding: None,
                ty,
                init: None,
                memory_decorations: Default::default(),
            },
            SPAN,
        );
        banks.push(c.0.expressions.append(E::GlobalVariable(var), SPAN));
    }
    let vector = module.types.insert(
        Type {
            name: None,
            inner: TypeInner::Vector {
                size: VectorSize::Tri,
                scalar: Scalar::U32,
            },
        },
        SPAN,
    );
    for (ty, builtin) in [
        (vector, BuiltIn::WorkGroupId),
        (word_ty, BuiltIn::LocalInvocationIndex),
    ] {
        c.0.arguments.push(FunctionArgument {
            name: None,
            ty,
            binding: Some(Binding::BuiltIn(builtin)),
        });
    }
    let group = c.0.expressions.append(E::FunctionArgument(0), SPAN);
    let lane = c.0.expressions.append(E::FunctionArgument(1), SPAN);
    let region = emit(
        &mut c.0,
        E::AccessIndex {
            base: group,
            index: 0,
        },
    );
    for axis in 0..3 {
        let coord = emit(
            &mut c.0,
            E::AccessIndex {
                base: group,
                index: axis,
            },
        );
        let outside = c.imm(
            Op::GreaterEqual,
            coord,
            if axis == 0 { stride / regions } else { 1 },
        );
        c.0.body.push(
            Statement::If {
                condition: outside,
                accept: Block::from_vec(vec![Statement::Return { value: None }]),
                reject: Block::new(),
            },
            SPAN,
        );
    }

    // Global region = group * regions + stripe. For shared memory
    // use the same bijection with a local slot in place of the group.
    let stripe = if regions == 1 {
        None
    } else {
        Some(c.imm(Op::And, lane, regions - 1))
    };
    let interleave = |c: &mut Code, index| match stripe {
        None => index,
        Some(low) => {
            let high = c.imm(Op::ShiftLeft, index, regions.trailing_zeros());
            c.op(Op::InclusiveOr, high, low)
        }
    };
    let region = interleave(&mut c, region);
    let lane = if regions == 1 {
        lane
    } else {
        c.imm(Op::ShiftRight, lane, regions.trailing_zeros())
    };
    let mut exchange = 0usize;
    let mut local = Vec::<Option<X>>::new();
    let mut base = 0;
    for step in 0..width {
        let mask = projections.as_ref().map_or(n - 1, |m| m[step as usize]);
        let offset = base;
        base += 1 << mask.count_ones();
        let (target, fields) = targets[step as usize];
        let threads = masks[step as usize];
        let keep = private & (1 << step) != 0;
        let mut next = if keep {
            vec![None; (2 * lanes / physical) as usize]
        } else {
            Vec::new()
        };
        for batch in 0..lanes / physical {
            let fixed = scatter(batch, (lanes - 1) ^ threads);
            let lane = if threads != physical - 1 {
                c.owned_lane(lane, threads, fixed)
            } else if batch == 0 {
                lane
            } else {
                c.imm(Op::Add, lane, batch * physical)
            };
            let i = c.embed(region, lane, stride, start, step);
            let j = c.imm(Op::Add, i, n / 2);
            let words = if step == 0 {
                let left = c.place(i, input_low, n - 1);
                let right = c.place(j, input_low, n - 1);
                vec![c.read(input, left), c.read(input, right)]
            } else if !local.is_empty() {
                [batch, batch + lanes / physical]
                    .map(|i| local[i as usize].take().expect("unique private operand"))
                    .to_vec()
            } else {
                let prev = banks[(exchange - 1) % 2];
                let other = c.imm(Op::Add, lane, lanes);
                let a = interleave(&mut c, lane);
                let b = interleave(&mut c, other);
                vec![c.read(prev, a), c.read(prev, b)]
            };
            let signature = &module.functions[target].arguments;
            let data = emit(
                &mut c.0,
                E::Compose {
                    ty: signature[0].ty,
                    components: words,
                },
            );
            let mut arguments = vec![data];
            if let Some(params) = signature.get(1) {
                let factors = [0, 1].map(|field| {
                    if !fields[field] {
                        return c.literal(0);
                    }
                    let index = [i, j][field];
                    let slot = if mask == n - 1 {
                        index
                    } else {
                        c.project(index, mask)
                    };
                    let at = c.imm(Op::Add, slot, offset);
                    c.read(coefficients, at)
                });
                arguments.push(emit(
                    &mut c.0,
                    E::Compose {
                        ty: params.ty,
                        components: factors.to_vec(),
                    },
                ));
            }
            let pair = c.0.expressions.append(E::CallResult(target), SPAN);
            c.0.body.push(
                Statement::Call {
                    function: target,
                    arguments,
                    result: Some(pair),
                },
                SPAN,
            );
            let upper = c.imm(Op::And, lane, !((1 << step) - 1));
            let sum = c.op(Op::Add, lane, upper);
            let difference = c.imm(Op::Add, sum, 1 << step);
            for (index, k) in [sum, difference].into_iter().enumerate() {
                let value = emit(
                    &mut c.0,
                    E::AccessIndex {
                        base: pair,
                        index: index as u32,
                    },
                );
                if keep {
                    let address = insert_zero(fixed, step) | ((index as u32) << step);
                    let free = (2 * lanes - 1) ^ masks[(step + 1) as usize];
                    let slot = (0..next.len())
                        .find(|&i| scatter(i as u32, free) == address)
                        .expect("private destination");
                    assert!(next[slot].replace(value).is_none());
                } else if step + 1 < width {
                    let at = interleave(&mut c, k);
                    c.store(banks[exchange % 2], at, value);
                }
                if publish & (1 << step) != 0 {
                    let slot = c.embed(region, k, stride, start, step + 1);
                    let slot = if step + 1 == width {
                        c.place(slot, output_low, n - 1)
                    } else {
                        slot
                    };
                    let rank = (publish & ((1 << step) - 1)).count_ones();
                    let at = if rank == 0 {
                        slot
                    } else {
                        c.imm(Op::Add, slot, rank * n)
                    };
                    c.store(output, at, value);
                }
            }
        }
        local = next;
        // Alternate banks by actual shared exchanges, including across
        // intervening private steps. Never overwrite a bank still in use.
        if !keep && step + 1 < width {
            exchange += 1;
            c.0.body
                .push(Statement::ControlBarrier(Barrier::WORK_GROUP), SPAN);
        }
    }
    module.entry_points.push(EntryPoint {
        name: "pair_pass".into(),
        stage: ShaderStage::Compute,
        function: c.0,
        workgroup_size,
        workgroup_size_overrides: None,
        early_depth_test: None,
        mesh_info: None,
        task_payload: None,
        incoming_ray_payload: None,
    });

    let scratch = if banks.is_empty() {
        WorkgroupScratchPolicy::Absent
    } else {
        WorkgroupScratchPolicy::WrittenBeforeRead
    };
    CheckedShaderProgram::from_naga(
        module,
        "pair_pass".into(),
        workgroup_size,
        stage_bindings,
        None,
        profile,
        scratch,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::isa::shader::tests::{
        assert_err_contains, assert_spirv_header, validate_wgsl_roundtrip,
    };

    const SOURCE: &str = r#"
target = "shader-unknown-unknown"
type @pair = {i32, i32};
func public %step(v0.@pair, v1.@pair) -> @pair {
    block0:
        return v0;
}
"#;

    fn compile_default(
        source: &IrModule,
        entry: impl Into<PairProgram>,
        pass: PairPass,
    ) -> CheckedShaderProgram {
        compile_pair_pass(source, entry, pass, TargetProfile::default()).unwrap()
    }

    #[test]
    fn parameter_projection_preserves_record_uses() {
        let pass = PairPass {
            depth: 8,
            start: 0,
            width: 1,
            publish: 1,
        };
        for (body, count) in [
            ("return v0;", 2),
            ("return v1;", 2),
            (
                "v2.i32 = extract_value v1 0.i256; v3.@pair = agg.make @pair v2 v2; return v3;",
                1,
            ),
            (
                "v2.i32 = extract_value v1 1.i256; v3.@pair = agg.make @pair v2 v2; return v3;",
                1,
            ),
            ("v2.i32 = extract_value v1 1.i256; return v1;", 2),
            (
                "v2.i32 = extract_value v1 0.i256; v3.i32 = extract_value v1 1.i256; v4.@pair = agg.make @pair v3 v2; return v4;",
                2,
            ),
        ] {
            let text = SOURCE.replace("return v0;", &body.replace("; ", ";\n        "));
            let ir = sonatina_parser::parse_module(&text).unwrap().module;
            let prog = compile_default(&ir, ir.funcs()[0], pass);
            assert_eq!(prog.workgroup_scratch(), WorkgroupScratchPolicy::Absent);
            let wgsl = prog.wgsl().unwrap();
            validate_wgsl_roundtrip(&wgsl.wgsl);
            assert_eq!(wgsl.wgsl.matches("parameters[").count(), count, "{body}");
            assert_spirv_header(&prog.spirv().unwrap().words);
            prog.nvptx().unwrap();
        }
    }

    #[test]
    fn layer_program_checks_every_helper_and_count() {
        let text = format!(
            "{SOURCE}{}",
            r#"
func public %plain(v0.@pair) -> @pair {
    block0:
        return v0;
}
func public %bad(v0.@pair, v1.i32) -> @pair {
    block0:
        return v0;
}
"#
        );
        let ir = sonatina_parser::parse_module(&text).unwrap().module;
        let lookup = |name: &str| {
            ir.funcs()
                .into_iter()
                .find(|&id| ir.ctx.func_sig(id, |s| s.name() == name))
                .unwrap()
        };
        let (step, plain, bad) = (lookup("step"), lookup("plain"), lookup("bad"));
        let pass = PairPass {
            depth: 16,
            start: 0,
            width: 2,
            publish: 2,
        };
        let mixed = || PairProgram::Layers(vec![plain, step]);
        let prog = compile_default(&ir, mixed(), pass);
        validate_wgsl_roundtrip(&prog.wgsl().unwrap().wgsl);
        assert_spirv_header(&prog.spirv().unwrap().words);
        prog.nvptx().unwrap();

        for (ids, needle) in [
            (vec![], "expected one helper per pair layer"),
            (vec![step], "expected one helper per pair layer"),
            (
                vec![plain, step, plain],
                "expected one helper per pair layer",
            ),
            (vec![step, bad], "pair pass expects two-word records"),
        ] {
            assert_err_contains(
                compile_pair_pass(
                    &ir,
                    PairProgram::Layers(ids),
                    pass,
                    TargetProfile::default(),
                ),
                needle,
            );
        }
    }

    #[test]
    fn region_sizes_and_uniform_exchanges() {
        let ir = sonatina_parser::parse_module(SOURCE).unwrap().module;
        for width in 1..=11 {
            for publish in [1 << (width - 1), (1 << width) - 1, 1 | (1 << (width - 1))] {
                let pass = PairPass {
                    depth: 16,
                    start: 16 - width,
                    width,
                    publish,
                };
                let prog = compile_default(&ir, ir.funcs()[0], pass);
                assert_eq!(
                    prog.workgroup_scratch(),
                    if width == 1 {
                        WorkgroupScratchPolicy::Absent
                    } else {
                        WorkgroupScratchPolicy::WrittenBeforeRead
                    }
                );
                let refl = prog.reflection();
                assert_eq!(refl.entry_name, "pair_pass");
                assert_eq!(refl.workgroup_size, [(1u32 << (width - 1)).min(256), 1, 1]);
                assert_eq!(refl.bindings.len(), 3);
                assert_eq!(refl.bindings[0].logical, LogicalAccess::ReadOnly);
                assert_eq!(refl.bindings[1].logical, LogicalAccess::WriteOnly);
                assert_eq!(refl.bindings[2].logical, LogicalAccess::ReadOnly);
                assert_eq!(refl.fault_status, None);

                let wgsl = prog.wgsl().unwrap();
                validate_wgsl_roundtrip(&wgsl.wgsl);
                let module = naga::front::wgsl::parse_str(&wgsl.wgsl).unwrap();
                let entry = &module.entry_points[0];
                assert_eq!(entry.workgroup_size, [(1u32 << (width - 1)).min(256), 1, 1]);
                assert_eq!(
                    entry
                        .function
                        .body
                        .iter()
                        .filter(|s| matches!(s, Statement::ControlBarrier(_)))
                        .count() as u32,
                    width - 1
                );
                assert_eq!(
                    module
                        .global_variables
                        .iter()
                        .filter(|(_, g)| g.space == AddressSpace::WorkGroup)
                        .count() as u32,
                    (width - 1).min(2)
                );
            }
        }
    }

    #[test]
    fn vulkan_exchange_layout_is_independent_of_equal_sized_storage() {
        use spirv::{Decoration, Op, StorageClass};
        let ir = sonatina_parser::parse_module(SOURCE).unwrap().module;
        // With one workgroup, both the input and the exchange have 16 words.
        let pass = PairPass {
            depth: 4,
            start: 0,
            width: 4,
            publish: 8,
        };
        let prog = compile_default(&ir, ir.funcs()[0], pass);
        let words = prog.spirv().unwrap().words;
        assert_spirv_header(&words);
        let mut code = &words[5..];
        let mut decorated = Vec::new();
        let mut scratch = Vec::new();
        let mut barriers = 0;
        while !code.is_empty() {
            let (inst, tail) = code.split_at((code[0] >> 16) as usize);
            let op = inst[0] & 0xffff;
            if op == Op::Decorate as u32 && inst[2] == Decoration::ArrayStride as u32 {
                assert_eq!(inst[3], 4);
                decorated.push(inst[1]);
            }
            if op == Op::TypePointer as u32 && inst[2] == StorageClass::Workgroup as u32 {
                scratch.push(inst[3]);
            }
            if op == Op::ControlBarrier as u32 {
                barriers += 1;
            }
            code = tail;
        }
        assert_eq!(barriers, 3);
        assert!(!scratch.is_empty());
        assert!(scratch.iter().all(|id| !decorated.contains(id)));
        assert_eq!(decorated.len(), 2); // 16 data and 64 parameter words
    }

    #[test]
    fn projected_parameter_and_output_limits_are_independent() {
        let pass = PairPass {
            depth: 22,
            start: 0,
            width: 11,
            publish: 1024,
        };
        assert_err_contains(pass.check(None, 1), "128 MiB");
        assert_eq!(pass.check(Some(&[0b110011; 11]), 1).unwrap(), 11 * 16);
        assert_err_contains(
            pass.check(Some(&[0; 10]), 1),
            "in-range parameter projection",
        );
        assert_err_contains(
            pass.check(Some(&[1 << 22; 11]), 1),
            "in-range parameter projection",
        );
        assert_err_contains(pass.check(Some(&[(1 << 22) - 1; 11]), 1), "128 MiB");
        assert_err_contains(
            PairPass {
                publish: 2047,
                ..pass
            }
            .check(Some(&[0; 11]), 1),
            "128 MiB",
        );
        let ir = sonatina_parser::parse_module(SOURCE).unwrap().module;
        let program = || PairProgram::Projected(vec![(ir.funcs()[0], 0b110011); 11]);
        let prog = compile_default(&ir, program(), pass);
        validate_wgsl_roundtrip(&prog.wgsl().unwrap().wgsl);
        assert_spirv_header(&prog.spirv().unwrap().words);
        prog.nvptx().unwrap();
    }

    #[test]
    fn placement_preserves_the_full_address_domain() {
        let ir = sonatina_parser::parse_module(SOURCE).unwrap().module;
        let pass = PairPass {
            depth: 8,
            start: 2,
            width: 4,
            publish: 9,
        };
        let placed = |input_low, output_low| PairProgram::Placed {
            layers: vec![(ir.funcs()[0], 0x33); 4],
            input_low,
            output_low,
            private: 0,
        };
        assert_err_contains(
            compile_pair_pass(&ir, placed(256, 0), pass, TargetProfile::default()),
            "address digit outside pair domain",
        );
        assert_err_contains(
            compile_pair_pass(&ir, placed(0, 256), pass, TargetProfile::default()),
            "address digit outside pair domain",
        );
        let prog = compile_default(&ir, placed(0x55, 0x81), pass);
        validate_wgsl_roundtrip(&prog.wgsl().unwrap().wgsl);
        assert_spirv_header(&prog.spirv().unwrap().words);
        prog.nvptx().unwrap();
    }

    #[test]
    fn private_cut_capacity_and_publication() {
        // One, two and four pairs per invocation respectively.
        assert_err_contains(owners(9, 1, 1), "private exchange crosses invocations");
        assert!(owners(10, 1, 1).is_ok());
        assert_err_contains(owners(10, 3, 1), "private exchange crosses invocations");
        assert_err_contains(owners(11, 7, 1), "private exchange crosses invocations");
        assert_err_contains(owners(11, 1 << 10, 1), "private cut outside pair region");
        for bits in 0..1024 {
            let triple = bits & (bits >> 1) & (bits >> 2);
            if triple == 0 {
                assert!(owners(11, bits, 1).is_ok());
            } else {
                assert_err_contains(owners(11, bits, 1), "private exchange crosses invocations");
            }
        }
        let ir = sonatina_parser::parse_module(SOURCE).unwrap().module;
        // The first private result is also visible as a global snapshot.
        let pass = PairPass {
            depth: 16,
            start: 1,
            width: 11,
            publish: 1025,
        };
        let program = |private| PairProgram::Placed {
            layers: vec![(ir.funcs()[0], 1); 11],
            input_low: 0,
            output_low: 0x300,
            private,
        };
        assert_err_contains(
            compile_pair_pass(&ir, program(7), pass, TargetProfile::default()),
            "private exchange crosses invocations",
        );
        let cuts = 0b1011011011;
        let prog = compile_default(&ir, program(cuts), pass);
        let wgsl = prog.wgsl().unwrap().wgsl;
        validate_wgsl_roundtrip(&wgsl);
        assert_eq!(wgsl.matches("workgroupBarrier()").count(), 3);
        assert_spirv_header(&prog.spirv().unwrap().words);
        prog.nvptx().unwrap();
    }

    #[test]
    fn interleaved_regions_share_only_barriers() {
        let ir = sonatina_parser::parse_module(SOURCE).unwrap().module;
        let pass = PairPass {
            depth: 22,
            start: 7,
            width: 7,
            publish: 65,
        };
        let make = |regions, private| PairProgram::Interleaved {
            regions,
            program: Box::new(PairProgram::Placed {
                layers: vec![(ir.funcs()[0], 1); 7],
                input_low: 0,
                output_low: 0,
                private,
            }),
        };
        // Packing the first two logical regions brings 65536 groups
        // under the portable dispatch limit without changing the depth.
        let narrow = PairPass {
            depth: 22,
            start: 0,
            width: 6,
            publish: 32,
        };
        assert_err_contains(
            narrow.check(None, 1),
            "pair region exceeds portable one-dimensional dispatch",
        );
        assert!(narrow.check(None, 2).is_ok());
        for bad in [0, 3, 32, 1 << 31] {
            assert_err_contains(
                compile_pair_pass(&ir, make(bad, 0), pass, TargetProfile::default()),
                "invalid region count",
            );
        }
        assert_err_contains(
            compile_pair_pass(&ir, make(8, 3), pass, TargetProfile::default()),
            "private exchange crosses invocations",
        );
        assert_err_contains(
            compile_pair_pass(
                &ir,
                make(4, 0),
                PairPass {
                    depth: 8,
                    start: 0,
                    ..pass
                },
                TargetProfile::default(),
            ),
            "invalid region count",
        );
        assert_err_contains(
            compile_pair_pass(&ir, make(16, 7), pass, TargetProfile::default()),
            "private exchange crosses invocations",
        );
        for (regions, private) in [(2, 0), (4, 0), (8, 1), (16, 3)] {
            let prog = compile_default(&ir, make(regions, private), pass);
            assert_eq!(
                prog.reflection().workgroup_size,
                [256.min(64 * regions), 1, 1]
            );
            validate_wgsl_roundtrip(&prog.wgsl().unwrap().wgsl);
            assert_spirv_header(&prog.spirv().unwrap().words);
            let code = prog.nvptx().unwrap().llvm_ir;
            assert_eq!(
                code.matches("call void @llvm.nvvm.barrier0()").count(),
                6 - private.count_ones() as usize
            );
        }
    }

    #[test]
    fn rejects_oversize_and_empty_regions() {
        for (depth, start, width, needle) in [
            (0, 0, 1, "16 KiB of shared memory"),
            (16, 16, 1, "16 KiB of shared memory"),
            (16, 0, 0, "16 KiB of shared memory"),
            (16, 7, 10, "16 KiB of shared memory"),
            (16, 0, 12, "16 KiB of shared memory"),
            (
                22,
                0,
                6,
                "pair region exceeds portable one-dimensional dispatch",
            ),
            (22, 0, 9, "pair parameters exceed 128 MiB"),
            (16, u32::MAX, 1, "16 KiB of shared memory"),
            (u32::MAX, 0, 1, "16 KiB of shared memory"),
        ] {
            let check = PairPass {
                depth,
                start,
                width,
                publish: 1u32.checked_shl(width.wrapping_sub(1)).unwrap_or(0),
            }
            .check(None, 1);
            assert_err_contains(check, needle);
        }
    }

    #[test]
    fn refuses_missing_or_out_of_range_publications() {
        for publish in [0, 1, 3, 12] {
            assert_err_contains(
                PairPass {
                    depth: 16,
                    start: 1,
                    width: 3,
                    publish,
                }
                .check(None, 1),
                "publication mask must end at the final cut",
            );
        }
    }

    #[test]
    fn rejects_unresolved_effect_and_requires_shader_target() {
        let text = SOURCE
            .replace("func public", "declare external %effect(i32);\nfunc public")
            .replace("return v0;", "call %effect 1.i32;\n        return v0;");
        let ir = sonatina_parser::parse_module(&text).unwrap().module;
        let id = ir
            .funcs()
            .into_iter()
            .find(|&id| ir.ctx.func_sig(id, |s| s.name() == "step"))
            .unwrap();
        let pass = PairPass {
            depth: 16,
            start: 0,
            width: 7,
            publish: 1 << 6,
        };
        assert_err_contains(
            compile_pair_pass(&ir, id, pass, TargetProfile::default()),
            "unsupported external shader call `%effect`",
        );

        let wasm_ir = sonatina_parser::parse_module(
            &SOURCE.replace("shader-unknown-unknown", "wasm32-unknown-native"),
        )
        .unwrap()
        .module;
        assert_err_contains(
            compile_pair_pass(&wasm_ir, wasm_ir.funcs()[0], pass, TargetProfile::default()),
            "shader-unknown-unknown",
        );
    }

    #[test]
    fn enforces_target_profile_limits_and_spirv_preserve_loop_calls() {
        let ir = sonatina_parser::parse_module(SOURCE).unwrap().module;
        let pass = PairPass {
            depth: 8,
            start: 0,
            width: 7,
            publish: 1 << 6,
        };
        assert_err_contains(
            compile_pair_pass(
                &ir,
                ir.funcs()[0],
                pass,
                TargetProfile {
                    max_storage_buffers: 2,
                    ..TargetProfile::default()
                },
            ),
            "storage buffers, profile limit is 2",
        );
        assert_err_contains(
            compile_pair_pass(
                &ir,
                ir.funcs()[0],
                pass,
                TargetProfile {
                    max_workgroup_invocations: 32,
                    ..TargetProfile::default()
                },
            ),
            "workgroup invocations 64 exceeds limit 32",
        );
        let prog = compile_pair_pass(
            &ir,
            ir.funcs()[0],
            pass,
            TargetProfile {
                spv_preserve_loop_calls: true,
                ..TargetProfile::default()
            },
        )
        .unwrap();
        assert_spirv_header(&prog.spirv().unwrap().words);
    }
}
