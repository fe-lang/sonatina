//! LLVM NVPTX lowering of validated fault-free `CheckedShaderProgram` compute stages.
//! Pure straight-line helpers are inlined at each call; kernel-level workgroup barriers
//! and top-level uniform early returns are supported, while general control flow fails closed.

use std::{collections::HashMap, fmt::Write};

use naga::{
    AddressSpace, ArraySize, Barrier, BinaryOperator as Op, Binding, BuiltIn, Expression as E,
    Function, Handle, Literal, Module, Scalar, ShaderStage, Statement as S, TypeInner,
    UnaryOperator,
};
use product::Product;

use super::{CheckedShaderProgram, LogicalAccess, StageReflection, WorkgroupScratchPolicy};

mod product;

/// LLVM IR for one CUDA kernel. Pass one device pointer per entry in
/// `reflection.bindings`, in that order. Use `reflection.entry_name` for the
/// launch symbol and `reflection.workgroup_size` for the block dimensions.
/// The caller supplies the grid and buffers required by the stage.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NvptxArtifact {
    pub llvm_ir: String,
    pub reflection: StageReflection,
}

#[derive(Clone)]
enum Value {
    Word(String),
    Predicate(String),
    Record(Vec<Value>),
    Array(u8, String),
    Pointer(u8, String),
}

impl Value {
    fn word(&self) -> Result<&str, String> {
        match self {
            Self::Word(x) => Ok(x),
            _ => Err("expected unsigned CUDA word".into()),
        }
    }
    fn predicate(&self) -> Result<&str, String> {
        match self {
            Self::Predicate(x) => Ok(x),
            _ => Err("expected CUDA predicate".into()),
        }
    }
    fn pointer(&self) -> Result<String, String> {
        match self {
            Self::Pointer(space, p) => Ok(format!("ptr addrspace({space}) {p}")),
            _ => Err("expected CUDA element pointer".into()),
        }
    }
}

#[derive(Default)]
struct Writer {
    text: String,
    next: usize,
    arrays: Vec<Value>,
}

type Values = Vec<Option<Value>>;

fn get(values: &Values, id: Handle<E>) -> Result<&Value, String> {
    values[id.index()]
        .as_ref()
        .ok_or_else(|| format!("unbound NVPTX expression {id:?}"))
}

impl Writer {
    fn assign(&mut self, instruction: String) -> String {
        self.next += 1;
        let name = format!("%v{}", self.next);
        writeln!(self.text, "  {name} = {instruction}").unwrap();
        name
    }

    fn product(&mut self, product: Product, values: &Values) -> Result<Value, String> {
        let word = |id| get(values, id)?.word();
        let (x, y) = match product {
            Product::Low(x, y) => {
                return Ok(Value::Word(self.assign(format!(
                    "mul i32 {}, {}",
                    word(x)?,
                    word(y)?
                ))));
            }
            Product::High(x, y) => (x, self.assign(format!("zext i32 {} to i64", word(y)?))),
            Product::HighConstant(x, k) => (x, k.to_string()),
        };
        let a = self.assign(format!("zext i32 {} to i64", word(x)?));
        let wide = self.assign(format!("mul i64 {a}, {y}"));
        let upper = self.assign(format!("lshr i64 {wide}, 32"));
        Ok(Value::Word(
            self.assign(format!("trunc i64 {upper} to i32")),
        ))
    }

    fn expression(&mut self, exp: &E, values: &Values) -> Result<Value, String> {
        let at = |id| get(values, id);
        Ok(match exp {
            E::Compose { components, .. } => Value::Record(
                components
                    .iter()
                    .map(|&i| at(i).cloned())
                    .collect::<Result<_, _>>()?,
            ),
            E::AccessIndex { base, index } => {
                let Value::Record(fields) = at(*base)? else {
                    return Err("expected a CUDA record".into());
                };
                fields
                    .get(*index as usize)
                    .ok_or("invalid CUDA field index")?
                    .clone()
            }
            E::Access { base, index } => {
                let Value::Array(space, array) = at(*base)? else {
                    return Err("expected a CUDA array".into());
                };
                let index = self.assign(format!("zext i32 {} to i64", at(*index)?.word()?));
                let ptr = self.assign(format!(
                    "getelementptr i32, ptr addrspace({space}) {array}, i64 {index}"
                ));
                Value::Pointer(*space, ptr)
            }
            E::Load { pointer } => {
                Value::Word(self.assign(format!("load i32, {}, align 4", at(*pointer)?.pointer()?)))
            }
            E::Unary {
                op: UnaryOperator::BitwiseNot,
                expr,
            } => Value::Word(self.assign(format!("xor i32 {}, -1", at(*expr)?.word()?))),
            E::Unary {
                op: UnaryOperator::LogicalNot,
                expr,
            } => Value::Predicate(self.assign(format!("xor i1 {}, true", at(*expr)?.predicate()?))),
            E::Select {
                condition,
                accept,
                reject,
            } => Value::Word(self.assign(format!(
                "select i1 {}, i32 {}, i32 {}",
                at(*condition)?.predicate()?,
                at(*accept)?.word()?,
                at(*reject)?.word()?
            ))),
            E::Binary { op, left, right } => {
                let a = at(*left)?.word()?;
                let b = at(*right)?.word()?;
                // LLVM shifts and divisions have narrower defined domains.
                let literal = b.parse::<u32>().ok();
                let opcode = match op {
                    Op::Add => "add",
                    Op::Subtract => "sub",
                    Op::Multiply => "mul",
                    Op::And => "and",
                    Op::InclusiveOr => "or",
                    Op::ExclusiveOr => "xor",
                    Op::Divide if literal.is_some_and(|x| x != 0) => "udiv",
                    Op::Modulo if literal.is_some_and(|x| x != 0) => "urem",
                    Op::ShiftLeft if literal.is_some_and(|x| x < 32) => "shl",
                    Op::ShiftRight if literal.is_some_and(|x| x < 32) => "lshr",
                    Op::Equal => "icmp eq",
                    Op::NotEqual => "icmp ne",
                    Op::Less => "icmp ult",
                    Op::LessEqual => "icmp ule",
                    Op::Greater => "icmp ugt",
                    Op::GreaterEqual => "icmp uge",
                    _ => return Err(format!("unsupported NVPTX binary operation {op:?}")),
                };
                let name = self.assign(format!("{opcode} i32 {a}, {b}"));
                if opcode.starts_with("icmp") {
                    Value::Predicate(name)
                } else {
                    Value::Word(name)
                }
            }
            E::ArrayLength(_) => return Err("NVPTX does not support runtime array length".into()),
            _ => return Err(format!("unsupported NVPTX expression {exp:?}")),
        })
    }

    fn statements(
        &mut self,
        module: &Module,
        f: &Function,
        stmts: &[S],
        values: &mut Values,
        kernel: bool,
    ) -> Result<Option<Value>, String> {
        for (idx, s) in stmts.iter().enumerate() {
            match s {
                S::Emit(range) => {
                    for id in range.clone() {
                        let value = match product::recognize(f, id) {
                            Some(product) => self.product(product, values)?,
                            None => self.expression(&f.expressions[id], values)?,
                        };
                        values[id.index()] = Some(value);
                    }
                }
                S::Call {
                    function,
                    arguments,
                    result,
                } => {
                    let args = arguments
                        .iter()
                        .map(|&i| get(values, i).cloned())
                        .collect::<Result<_, _>>()?;
                    let ret = self.function(module, &module.functions[*function], args, false)?;
                    match (result, ret) {
                        (Some(id), Some(val)) => values[id.index()] = Some(val),
                        (Some(_), None) => return Err("missing NVPTX return".into()),
                        (None, None) => {}
                        (None, Some(_)) => {
                            return Err("NVPTX void call received unexpected return value".into());
                        }
                    }
                }
                S::Block(inner) => {
                    if let Some(val) = self.statements(module, f, inner, values, kernel)? {
                        return Ok(Some(val));
                    }
                }
                S::Return { value: Some(id) } if !kernel => {
                    if idx + 1 != stmts.len() {
                        return Err("unsupported NVPTX early value return".into());
                    }
                    return Ok(Some(get(values, *id)?.clone()));
                }
                S::Return { value: None } if !kernel => {
                    if idx + 1 != stmts.len() {
                        return Err("unsupported NVPTX early void return".into());
                    }
                    return Ok(None);
                }
                S::If {
                    condition,
                    accept,
                    reject,
                } if kernel
                    && reject.is_empty()
                    && matches!(&accept[..], [S::Return { value: None }]) =>
                {
                    // Uniform group-bounds guard exiting the kernel entry early.
                    self.next += 1;
                    let label = self.next;
                    writeln!(
                        self.text,
                        "  br i1 {}, label %done, label %next{label}\nnext{label}:",
                        get(values, *condition)?.predicate()?
                    )
                    .unwrap();
                }
                S::Store { pointer, value } => {
                    writeln!(
                        self.text,
                        "  store i32 {}, {}, align 4",
                        get(values, *value)?.word()?,
                        get(values, *pointer)?.pointer()?
                    )
                    .unwrap();
                }
                S::ControlBarrier(flags) if kernel && *flags == Barrier::WORK_GROUP => {
                    self.text.push_str("  call void @llvm.nvvm.barrier0()\n");
                }
                _ => return Err(format!("unsupported NVPTX statement {s:?}")),
            }
        }
        Ok(None)
    }

    fn function(
        &mut self,
        module: &Module,
        f: &Function,
        args: Vec<Value>,
        kernel: bool,
    ) -> Result<Option<Value>, String> {
        if !f.local_variables.is_empty() {
            return Err("NVPTX does not support local variables".into());
        }
        let mut values = vec![None; f.expressions.len()];
        for (id, exp) in f.expressions.iter() {
            values[id.index()] = match exp {
                E::Literal(Literal::U32(n)) => Some(Value::Word(n.to_string())),
                E::Literal(Literal::Bool(bit)) => Some(Value::Predicate(
                    if *bit { "true" } else { "false" }.to_owned(),
                )),
                E::FunctionArgument(i) => Some(args[*i as usize].clone()),
                E::GlobalVariable(g) => Some(self.arrays[g.index()].clone()),
                _ => None,
            };
        }
        self.statements(module, f, &f.body, &mut values, kernel)
    }
}

/// Emit LLVM NVPTX kernel IR for a validated fault-free [`CheckedShaderProgram`].
pub(super) fn emit_nvptx(program: &CheckedShaderProgram) -> Result<NvptxArtifact, String> {
    let reflection = program.reflection().clone();
    if reflection.fault_status.is_some() {
        return Err("NVPTX does not support fault status buffers".into());
    }
    if matches!(
        program.workgroup_scratch(),
        WorkgroupScratchPolicy::ZeroInit
    ) {
        return Err("NVPTX does not support zero-initialized workgroup scratch".into());
    }
    let module = program.module();
    if module.entry_points.len() != 1 {
        return Err("expected a single compute entry point for NVPTX".into());
    }
    let entry = &module.entry_points[0];
    if entry.stage != ShaderStage::Compute {
        return Err("NVPTX only supports compute shader stages".into());
    }

    // The launch symbol must use the same spelling in LLVM IR and PTX.
    let entry_name = &reflection.entry_name;
    let valid_start = matches!(
        entry_name.as_bytes(),
        [b'A'..=b'Z' | b'a'..=b'z', ..] | [b'_' | b'$', _, ..]
    );
    if !valid_start
        || !entry_name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'$'))
    {
        return Err(format!(
            "NVPTX kernel name {entry_name:?} has an unsupported PTX identifier spelling"
        ));
    }

    let binding_params: HashMap<(u32, u32), String> = reflection
        .bindings
        .iter()
        .enumerate()
        .map(|(idx, b)| ((b.group, b.binding), format!("%b{idx}")))
        .collect();

    let mut code = Writer::default();
    code.text
        .push_str("target triple = \"nvptx64-nvidia-cuda\"\n");
    for (id, g) in module.global_variables.iter() {
        let TypeInner::Array {
            base,
            size,
            stride: 4,
        } = module.types[g.ty].inner
        else {
            return Err("expected fixed CUDA array".into());
        };
        if module.types[base].inner != TypeInner::Scalar(Scalar::U32) {
            return Err("expected CUDA word array".into());
        }
        let value = match (g.space, g.binding, size) {
            (
                AddressSpace::Storage { .. },
                Some(b),
                ArraySize::Constant(_) | ArraySize::Dynamic,
            ) => {
                let param = binding_params
                    .get(&(b.group, b.binding))
                    .ok_or("unbound CUDA storage variable")?
                    .clone();
                Value::Array(1, param)
            }
            (AddressSpace::WorkGroup, None, ArraySize::Constant(n)) => {
                let name = format!("@bank{}", id.index());
                writeln!(
                    code.text,
                    "{name} = internal addrspace(3) global [{n} x i32] undef, align 4"
                )
                .unwrap();
                Value::Array(3, name)
            }
            (AddressSpace::WorkGroup, _, _) => {
                return Err("expected fixed CUDA workgroup array".into());
            }
            _ => return Err("unsupported CUDA address space".into()),
        };
        code.arrays.push(value);
    }

    let [wx, wy, wz] = reflection.workgroup_size;
    let uses_global_id = entry.function.arguments.iter().any(|arg| {
        matches!(
            arg.binding,
            Some(Binding::BuiltIn(BuiltIn::GlobalInvocationId))
        )
    });
    for reg in ["ctaid.x", "ctaid.y", "ctaid.z", "tid.x"] {
        writeln!(code.text, "declare i32 @llvm.nvvm.read.ptx.sreg.{reg}()").unwrap();
    }
    if uses_global_id && wy > 1 {
        writeln!(code.text, "declare i32 @llvm.nvvm.read.ptx.sreg.tid.y()").unwrap();
    }
    if uses_global_id && wz > 1 {
        writeln!(code.text, "declare i32 @llvm.nvvm.read.ptx.sreg.tid.z()").unwrap();
    }

    let params = reflection
        .bindings
        .iter()
        .enumerate()
        .map(|(idx, b)| {
            let attr = match b.logical {
                LogicalAccess::ReadOnly => " readonly",
                LogicalAccess::WriteOnly => " writeonly",
                LogicalAccess::ReadWrite => "",
            };
            format!("ptr addrspace(1){attr} %b{idx}")
        })
        .collect::<Vec<_>>()
        .join(", ");
    writeln!(
        code.text,
        "declare void @llvm.nvvm.barrier0()\ndefine ptx_kernel void @{entry_name}({params}) {{\nentry:",
    )
    .unwrap();

    let mut sreg = |reg: &str| code.assign(format!("call i32 @llvm.nvvm.read.ptx.sreg.{reg}()"));
    let group_regs = ["ctaid.x", "ctaid.y", "ctaid.z"].map(&mut sreg);
    let tid_x = sreg("tid.x");
    let tid_y = (uses_global_id && wy > 1).then(|| sreg("tid.y"));
    let tid_z = (uses_global_id && wz > 1).then(|| sreg("tid.z"));

    let mut args = Vec::with_capacity(entry.function.arguments.len());
    for arg in &entry.function.arguments {
        let val = match arg.binding {
            Some(Binding::BuiltIn(BuiltIn::WorkGroupId)) => Value::Record(
                group_regs
                    .iter()
                    .map(|reg| Value::Word(reg.clone()))
                    .collect(),
            ),
            Some(Binding::BuiltIn(BuiltIn::LocalInvocationIndex)) => {
                if wy != 1 || wz != 1 {
                    return Err("NVPTX LocalInvocationIndex requires 1D [x, 1, 1] workgroup".into());
                }
                Value::Word(tid_x.clone())
            }
            Some(Binding::BuiltIn(BuiltIn::GlobalInvocationId)) => {
                let mut global_coord = |cta: &str, tid: Option<String>, dim: u32| -> String {
                    match (dim, tid) {
                        (1, _) => cta.to_owned(),
                        (d, Some(t)) => {
                            let base = code.assign(format!("mul i32 {cta}, {d}"));
                            code.assign(format!("add i32 {base}, {t}"))
                        }
                        _ => unreachable!("checked tid registration"),
                    }
                };
                let gx = global_coord(&group_regs[0], Some(tid_x.clone()), wx);
                let gy = global_coord(&group_regs[1], tid_y.clone(), wy);
                let gz = global_coord(&group_regs[2], tid_z.clone(), wz);
                Value::Record(vec![Value::Word(gx), Value::Word(gy), Value::Word(gz)])
            }
            _ => return Err("unsupported NVPTX entry argument".into()),
        };
        args.push(val);
    }

    code.function(module, &entry.function, args, true)?;
    code.text
        .push_str("  br label %done\ndone:\n  ret void\n}\n");
    // LLVM 20 reads per-axis annotations. LLVM 21 upgrades them to nvvm.reqntid.
    writeln!(code.text, "!nvvm.annotations = !{{!0}}").unwrap();
    writeln!(
        code.text,
        "!0 = !{{ptr @{entry_name}, !\"reqntidx\", i32 {wx}, \
         !\"reqntidy\", i32 {wy}, !\"reqntidz\", i32 {wz}}}",
    )
    .unwrap();

    Ok(NvptxArtifact {
        llvm_ir: code.text,
        reflection,
    })
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use sonatina_ir::{Module as IrModule, Type as IrType, module::FuncRef};

    use crate::isa::shader::{
        BufferOp, FaultContract, FaultStatusMode, InvocationAccess, LogicalAccess, PairPass,
        ShaderStageDesc, StageBinding, StageKind, TargetProfile, compile_compute_stage,
        compile_pair_pass,
        tests::{assert_err_contains, assert_spirv_header, validate_wgsl_roundtrip},
    };

    const SOURCE: &str = r#"
target = "shader-unknown-unknown"
type @pair = {i32, i32};
func public %step(v0.@pair, v1.@pair) -> @pair {
    block0:
        v2.i32 = extract_value v0 0.i256;
        v3.i32 = extract_value v1 1.i256;
        v4.i32 = mul v2 v3;
        v5.@pair = agg.make @pair v4 v2;
        return v5;
}
"#;

    fn lookup(module: &IrModule, name: &str) -> FuncRef {
        module
            .funcs()
            .into_iter()
            .find(|&f| module.ctx.func_sig(f, |s| s.name() == name))
            .unwrap()
    }

    fn emit_pair_nvptx(source: &IrModule, pass: PairPass) -> Result<String, String> {
        let prog = compile_pair_pass(
            source,
            lookup(source, "step"),
            pass,
            TargetProfile::default(),
        )?;
        Ok(prog.nvptx()?.llvm_ir)
    }

    #[test]
    fn nvptx_kernel_symbol_matches_reflection() {
        use sonatina_ir::{
            Linkage, Signature, builder::ModuleBuilder, func_cursor::InstInserter,
            isa::shader::Shader, module::ModuleCtx,
        };

        use sonatina_triple::TargetTriple;

        let isa = Shader::new(TargetTriple::parse("shader-unknown-unknown").unwrap());
        let stage = |name| {
            let builder = ModuleBuilder::new(ModuleCtx::new(&isa));
            let entry = builder
                .declare_function(Signature::new_unit(name, Linkage::Public, &[]))
                .unwrap();
            let mut body = builder.func_builder::<InstInserter>(entry);
            let block = body.append_block();
            body.switch_to_block(block);
            body.insert_return_unit();
            body.seal_all();
            body.finish();
            compile_compute_stage(
                &builder.build(),
                &ShaderStageDesc {
                    entry,
                    kind: StageKind::Compute {
                        workgroup_size: [2, 3, 4],
                    },
                    bindings: vec![],
                    invocation: InvocationAccess::None,
                    buffer_ops: BTreeMap::new(),
                    fault: FaultContract::None,
                    profile: TargetProfile::default(),
                },
            )
            .unwrap()
        };
        for name in ["demo::step", "9step", "demo.step", "llvm.nvvm.barrier0"] {
            let program = stage(name);
            assert_eq!(program.reflection().entry_name, name);
            assert_err_contains(program.nvptx(), &format!("NVPTX kernel name {name:?}"));
        }
        for name in ["demo__step", "_step", "$step9", "bank3"] {
            let program = stage(name);
            let artifact = program.nvptx().unwrap();
            assert_eq!(artifact.reflection.entry_name, name);
            assert!(
                artifact
                    .llvm_ir
                    .contains(&format!("define ptx_kernel void @{name}("))
            );
            assert!(artifact.llvm_ir.contains(&format!(
                "!nvvm.annotations = !{{!0}}\n\
                 !0 = !{{ptr @{name}, !\"reqntidx\", i32 2, !\"reqntidy\", i32 3, !\"reqntidz\", i32 4}}"
            )));
        }

        // Pair passes own the kernel name and inline helpers, even when a
        // helper's name overlaps the kernel or a scratch symbol.
        for helper in ["pair_pass", "bank3"] {
            let source = SOURCE.replace("%step", &format!("%{helper}"));
            let module = sonatina_parser::parse_module(&source).unwrap().module;
            let program = compile_pair_pass(
                &module,
                lookup(&module, helper),
                PairPass {
                    depth: 16,
                    start: 0,
                    width: 2,
                    publish: 2,
                },
                TargetProfile::default(),
            )
            .unwrap();
            let artifact = program.nvptx().unwrap();
            assert_eq!(artifact.reflection.entry_name, "pair_pass");
            assert!(
                artifact
                    .llvm_ir
                    .contains("define ptx_kernel void @pair_pass(")
            );
            assert!(
                artifact
                    .llvm_ir
                    .contains("@bank3 = internal addrspace(3) global")
            );
            assert_eq!(artifact.llvm_ir.matches("define ").count(), 1);
        }
    }

    #[test]
    fn emits_uniform_cuda_regions_and_multiple_pairs_per_lane() {
        let ir = sonatina_parser::parse_module(SOURCE).unwrap().module;
        for width in [1, 4, 8, 10, 11] {
            let pass = PairPass {
                depth: 16,
                start: 0,
                width,
                publish: 1 | (1 << (width - 1)),
            };
            let code = emit_pair_nvptx(&ir, pass).unwrap();
            let lanes = (1u32 << (width - 1)).min(256);
            assert!(code.contains(&format!("!\"reqntidx\", i32 {lanes},")));
            assert!(code.contains(
                "define ptx_kernel void @pair_pass(ptr addrspace(1) readonly %b0, ptr addrspace(1) writeonly %b1, ptr addrspace(1) readonly %b2)"
            ));
            assert_eq!(
                code.matches("call void @llvm.nvvm.barrier0()").count() as u32,
                width - 1
            );
            assert_eq!(
                code.matches("internal addrspace(3)").count() as u32,
                (width - 1).min(2)
            );
            assert_eq!(
                code.matches("ptr addrspace(1) %v").count() as u32,
                (2 + width + 2 * pass.publish.count_ones()) * ((1 << (width - 1)) / lanes)
            );
        }
    }

    #[test]
    fn accepts_full_range_of_unsigned_remainder_divisors() {
        for d in [1, 2013265921, 0x7fff_ffff, 0x8000_0000, u32::MAX] {
            let text = SOURCE.replace("mul v2 v3", &format!("umod v2 {d}.i32"));
            let ir = sonatina_parser::parse_module(&text).unwrap().module;
            let pass = PairPass {
                depth: 16,
                start: 0,
                width: 1,
                publish: 1,
            };
            let code = emit_pair_nvptx(&ir, pass).unwrap();
            assert!(code.contains("urem i32"));
            assert!(code.contains(&format!(", {d}\n")));
        }
    }

    #[test]
    fn complement_flips_every_bit() {
        let code = emit_product("v4.i32 = not v2;");
        assert!(
            code.lines()
                .any(|line| line.contains("xor i32 ") && line.ends_with(", -1"))
        );
    }

    fn emit_product(body: &str) -> String {
        let text = SOURCE.replace("v4.i32 = mul v2 v3;", body);
        let ir = sonatina_parser::parse_module(&text).unwrap().module;
        emit_pair_nvptx(
            &ir,
            PairPass {
                depth: 16,
                start: 0,
                width: 1,
                publish: 1,
            },
        )
        .unwrap()
    }

    #[test]
    fn recovers_both_halves_only_for_matching_digits() {
        let body = r#"
        v6.i32 = and v2 65535.i32;
        v7.i32 = shr 16.i32 v2;
        v8.i32 = and v3 65535.i32;
        v9.i32 = shr 16.i32 v3;
        v10.i32 = mul v6 v8;
        v11.i32 = mul v6 v9;
        v12.i32 = mul v7 v8;
        v13.i32 = mul v7 v9;
        v14.i32 = shr 16.i32 v10;
        v15.i32 = and v11 65535.i32;
        v16.i32 = and v12 65535.i32;
        v17.i32 = add v14 v15;
        v18.i32 = add v17 v16;
        v19.i32 = shr 16.i32 v18;
        v20.i32 = shr 16.i32 v11;
        v21.i32 = shr 16.i32 v12;
        v22.i32 = add v13 v20;
        v23.i32 = add v22 v21;
        v24.i32 = add v23 v19;
        v25.i32 = and v10 65535.i32;
        v26.i32 = shl 16.i32 v18;
        v27.i32 = or v25 v26;
        v4.i32 = xor v24 v27;"#;
        let code = emit_product(body);
        assert!(code.contains("mul i64"));
        let swapped = body.replace("mul v7 v8", "mul v6 v8");
        let wrong = emit_product(&swapped);
        assert!(!wrong.contains("mul i64"));
        assert_eq!(
            code.matches("mul i32").count(),
            wrong.matches("mul i32").count() + 1
        );
        for (from, to) in [
            ("add v22 v21", "add v22 v20"),
            ("shr 16.i32 v18", "shr 15.i32 v18"),
            ("mul v7 v9", "mul v7 v8"),
            ("and v11 65535", "and v11 32767"),
        ] {
            assert!(!emit_product(&body.replace(from, to)).contains("mul i64"));
        }
        let low = emit_product(&body.replace("or v25 v26", "or v25 v19"));
        assert_eq!(
            low.matches("mul i32").count(),
            wrong.matches("mul i32").count()
        );
    }

    #[test]
    fn constant_high_requires_equal_bounded_factors() {
        let body = r#"
        v6.i32 = and v2 65535.i32;
        v7.i32 = shr 16.i32 v2;
        v8.i32 = mul v6 123.i32;
        v9.i32 = mul v7 123.i32;
        v10.i32 = shr 16.i32 v6;
        v11.i32 = and v8 65535.i32;
        v12.i32 = add v10 v11;
        v13.i32 = add v12 v7;
        v14.i32 = shr 16.i32 v8;
        v15.i32 = add v9 v14;
        v16.i32 = shr 16.i32 v13;
        v4.i32 = add v15 v16;"#;
        assert!(emit_product(body).contains(", 8060929\n"));
        assert!(emit_product(&body.replace("123.i32", "65535.i32")).contains("mul i64"));
        for (from, to) in [
            ("123.i32", "65536.i32"),
            ("v7 123", "v7 122"),
            ("add v12 v7", "add v12 v6"),
            ("shr 16.i32 v8", "shr 15.i32 v8"),
        ] {
            assert!(!emit_product(&body.replace(from, to)).contains("mul i64"));
        }
    }

    #[test]
    fn refuses_effectful_pair_before_emitting_cuda() {
        let text = SOURCE
            .replace("func public", "declare external %effect(i32);\nfunc public")
            .replace("return v5;", "call %effect v2;\n        return v5;");
        let ir = sonatina_parser::parse_module(&text).unwrap().module;
        assert_err_contains(
            emit_pair_nvptx(
                &ir,
                PairPass {
                    depth: 16,
                    start: 0,
                    width: 8,
                    publish: 128,
                },
            ),
            "unsupported external shader call `%effect`",
        );
    }

    #[test]
    fn fault_free_compute_stage_shares_wgsl_spirv_and_nvptx_emission() {
        let parsed = sonatina_parser::parse_module(
            r#"
target = "shader-unknown-unknown"

declare external %gx() -> i32;
declare external %load(i32, i32) -> i32;
declare external %store(i32, i32, i32);

func public %entry() {
    block0:
        v0.i32 = call %gx;
        v1.i32 = call %load 0.i32 v0;
        v2.i32 = add v1 1.i32;
        call %store 1.i32 v0 v2;
        return;
}
"#,
        )
        .unwrap();
        let m = &parsed.module;
        let desc = ShaderStageDesc {
            entry: lookup(m, "entry"),
            kind: StageKind::Compute {
                workgroup_size: [64, 1, 1],
            },
            bindings: vec![
                StageBinding::new(0, IrType::I32, LogicalAccess::ReadOnly),
                StageBinding::new(1, IrType::I32, LogicalAccess::WriteOnly),
            ],
            invocation: InvocationAccess::AllowGlobalX {
                callee: lookup(m, "gx"),
            },
            buffer_ops: BTreeMap::from([
                (
                    lookup(m, "load"),
                    BufferOp::LoadBySlot {
                        elem_ty: IrType::I32,
                    },
                ),
                (
                    lookup(m, "store"),
                    BufferOp::StoreBySlot {
                        elem_ty: IrType::I32,
                    },
                ),
            ]),
            fault: FaultContract::None,
            profile: TargetProfile::default(),
        };
        let prog = compile_compute_stage(m, &desc).unwrap();
        validate_wgsl_roundtrip(&prog.wgsl().unwrap().wgsl);
        assert_spirv_header(&prog.spirv().unwrap().words);
        let ptx = prog.nvptx().unwrap();
        assert!(ptx.llvm_ir.contains(
            "define ptx_kernel void @entry(ptr addrspace(1) readonly %b0, ptr addrspace(1) writeonly %b1)"
        ));
        assert!(ptx.llvm_ir.contains(
            "!{ptr @entry, !\"reqntidx\", i32 64, !\"reqntidy\", i32 1, !\"reqntidz\", i32 1}"
        ));
        assert!(ptx.llvm_ir.contains("llvm.nvvm.read.ptx.sreg.ctaid.x"));
        assert!(ptx.llvm_ir.contains("llvm.nvvm.read.ptx.sreg.tid.x"));
        assert!(ptx.llvm_ir.contains("load i32, ptr addrspace(1)"));
        assert!(ptx.llvm_ir.contains("add i32"));
        assert!(ptx.llvm_ir.contains("store i32"));
    }

    #[test]
    fn nvptx_derives_read_write_attributes_and_fails_closed() {
        let rw = sonatina_parser::parse_module(
            r#"
target = "shader-unknown-unknown"

declare external %gx() -> i32;
declare external %load(i32, i32) -> i32;
declare external %store(i32, i32, i32);

func public %rw_stage() {
    block0:
        v0.i32 = call %gx;
        v1.i32 = call %load 0.i32 v0;
        v2.i32 = add v1 1.i32;
        call %store 0.i32 v0 v2;
        return;
}
"#,
        )
        .unwrap();
        let rw_m = &rw.module;
        let rw_prog = compile_compute_stage(
            rw_m,
            &ShaderStageDesc {
                entry: lookup(rw_m, "rw_stage"),
                kind: StageKind::Compute {
                    workgroup_size: [64, 1, 1],
                },
                bindings: vec![StageBinding::new(0, IrType::I32, LogicalAccess::ReadWrite)],
                invocation: InvocationAccess::AllowGlobalX {
                    callee: lookup(rw_m, "gx"),
                },
                buffer_ops: BTreeMap::from([
                    (
                        lookup(rw_m, "load"),
                        BufferOp::LoadBySlot {
                            elem_ty: IrType::I32,
                        },
                    ),
                    (
                        lookup(rw_m, "store"),
                        BufferOp::StoreBySlot {
                            elem_ty: IrType::I32,
                        },
                    ),
                ]),
                fault: FaultContract::None,
                profile: TargetProfile::default(),
            },
        )
        .unwrap();
        let rw_ptx = rw_prog.nvptx().unwrap().llvm_ir;
        assert!(
            rw_ptx.contains("define ptx_kernel void @rw_stage(ptr addrspace(1) %b0)"),
            "{rw_ptx}"
        );

        let len_ir = sonatina_parser::parse_module(
            r#"
target = "shader-unknown-unknown"
declare external %gx() -> i32;
declare external %len(i32) -> i32;
declare external %store(i32, i32, i32);
func public %entry() {
    block0:
        v0.i32 = call %gx;
        v1.i32 = call %len 0.i32;
        call %store 0.i32 v0 v1;
        return;
}
"#,
        )
        .unwrap();
        let len_m = &len_ir.module;
        let len_prog = compile_compute_stage(
            len_m,
            &ShaderStageDesc {
                entry: lookup(len_m, "entry"),
                kind: StageKind::Compute {
                    workgroup_size: [64, 1, 1],
                },
                bindings: vec![StageBinding::new(0, IrType::I32, LogicalAccess::ReadWrite)],
                invocation: InvocationAccess::AllowGlobalX {
                    callee: lookup(len_m, "gx"),
                },
                buffer_ops: BTreeMap::from([
                    (lookup(len_m, "len"), BufferOp::LenBySlot),
                    (
                        lookup(len_m, "store"),
                        BufferOp::StoreBySlot {
                            elem_ty: IrType::I32,
                        },
                    ),
                ]),
                fault: FaultContract::None,
                profile: TargetProfile::default(),
            },
        )
        .unwrap();
        assert_err_contains(len_prog.nvptx(), "runtime array length");

        let loop_ir = sonatina_parser::parse_module(
            r#"
target = "shader-unknown-unknown"
declare external %store(i32, i32, i32);
func public %entry() {
    block0:
        jump block1;
    block1:
        v0.i32 = phi (0.i32 block0) (v1 block1);
        v1.i32 = add v0 1.i32;
        v2.i1 = lt v1 4.i32;
        br v2 block1 block2;
    block2:
        call %store 0.i32 0.i32 v1;
        return;
}
"#,
        )
        .unwrap();
        let loop_m = &loop_ir.module;
        let loop_prog = compile_compute_stage(
            loop_m,
            &ShaderStageDesc {
                entry: lookup(loop_m, "entry"),
                kind: StageKind::Compute {
                    workgroup_size: [64, 1, 1],
                },
                bindings: vec![StageBinding::new(0, IrType::I32, LogicalAccess::WriteOnly)],
                invocation: InvocationAccess::None,
                buffer_ops: BTreeMap::from([(
                    lookup(loop_m, "store"),
                    BufferOp::StoreBySlot {
                        elem_ty: IrType::I32,
                    },
                )]),
                fault: FaultContract::None,
                profile: TargetProfile::default(),
            },
        )
        .unwrap();
        assert_err_contains(loop_prog.nvptx(), "NVPTX does not support local variables");

        let branch_ir = sonatina_parser::parse_module(
            r#"
target = "shader-unknown-unknown"
declare external %gx() -> i32;
declare external %store(i32, i32, i32);
func public %entry() {
    block0:
        v0.i32 = call %gx;
        v1.i1 = eq v0 0.i32;
        br v1 block1 block2;
    block1:
        call %store 0.i32 0.i32 1.i32;
        jump block3;
    block2:
        call %store 0.i32 0.i32 2.i32;
        jump block3;
    block3:
        return;
}
"#,
        )
        .unwrap();
        let branch_m = &branch_ir.module;
        let branch_prog = compile_compute_stage(
            branch_m,
            &ShaderStageDesc {
                entry: lookup(branch_m, "entry"),
                kind: StageKind::Compute {
                    workgroup_size: [64, 1, 1],
                },
                bindings: vec![StageBinding::new(0, IrType::I32, LogicalAccess::WriteOnly)],
                invocation: InvocationAccess::AllowGlobalX {
                    callee: lookup(branch_m, "gx"),
                },
                buffer_ops: BTreeMap::from([(
                    lookup(branch_m, "store"),
                    BufferOp::StoreBySlot {
                        elem_ty: IrType::I32,
                    },
                )]),
                fault: FaultContract::None,
                profile: TargetProfile::default(),
            },
        )
        .unwrap();
        assert_err_contains(branch_prog.nvptx(), "unsupported NVPTX statement");

        let fault_ir = sonatina_parser::parse_module(
            r#"
target = "shader-unknown-unknown"
declare external %raise(i32);
func public %entry() {
    block0:
        call %raise 1.i32;
        unreachable;
}
"#,
        )
        .unwrap();
        let fault_m = &fault_ir.module;
        let fault_prog = compile_compute_stage(
            fault_m,
            &ShaderStageDesc {
                entry: lookup(fault_m, "entry"),
                kind: StageKind::Compute {
                    workgroup_size: [64, 1, 1],
                },
                bindings: vec![],
                invocation: InvocationAccess::None,
                buffer_ops: BTreeMap::new(),
                fault: FaultContract::StatusBuffer {
                    group: 1,
                    binding: 0,
                    mode: FaultStatusMode::SingleAtomicWord,
                    raise_callee: lookup(fault_m, "raise"),
                    unreachable_code: None,
                    div_by_zero_code: None,
                    invalid_variant_code: None,
                },
                profile: TargetProfile::default(),
            },
        )
        .unwrap();
        assert_err_contains(fault_prog.nvptx(), "fault status");
    }

    #[test]
    fn nvptx_omits_noalias_on_multi_binding_storage_params() {
        let parsed = sonatina_parser::parse_module(
            r#"
target = "shader-unknown-unknown"

declare external %gx() -> i32;
declare external %load(i32, i32) -> i32;
declare external %store(i32, i32, i32);

func public %aliasing_stage() {
    block0:
        v0.i32 = call %gx;
        v1.i32 = call %load 0.i32 v0;
        v2.i32 = add v1 1.i32;
        call %store 1.i32 v0 v2;
        v3.i32 = call %load 0.i32 v0;
        call %store 2.i32 v0 v3;
        return;
}
"#,
        )
        .unwrap();
        let m = &parsed.module;
        let prog = compile_compute_stage(
            m,
            &ShaderStageDesc {
                entry: lookup(m, "aliasing_stage"),
                kind: StageKind::Compute {
                    workgroup_size: [64, 1, 1],
                },
                bindings: vec![
                    StageBinding::new(0, IrType::I32, LogicalAccess::ReadOnly),
                    StageBinding::new(1, IrType::I32, LogicalAccess::WriteOnly),
                    StageBinding::new(2, IrType::I32, LogicalAccess::ReadWrite),
                ],
                invocation: InvocationAccess::AllowGlobalX {
                    callee: lookup(m, "gx"),
                },
                buffer_ops: BTreeMap::from([
                    (
                        lookup(m, "load"),
                        BufferOp::LoadBySlot {
                            elem_ty: IrType::I32,
                        },
                    ),
                    (
                        lookup(m, "store"),
                        BufferOp::StoreBySlot {
                            elem_ty: IrType::I32,
                        },
                    ),
                ]),
                fault: FaultContract::None,
                profile: TargetProfile::default(),
            },
        )
        .unwrap();
        let ptx = prog.nvptx().unwrap();
        assert!(
            ptx.llvm_ir.contains(
                "define ptx_kernel void @aliasing_stage(ptr addrspace(1) readonly %b0, ptr addrspace(1) writeonly %b1, ptr addrspace(1) %b2)"
            ),
            "{}",
            ptx.llvm_ir
        );
        assert!(!ptx.llvm_ir.contains("noalias"), "{}", ptx.llvm_ir);
        assert_eq!(ptx.llvm_ir.matches("load i32, ptr addrspace(1)").count(), 2);
        assert_eq!(ptx.llvm_ir.matches("store i32 ").count(), 2);
    }
}
