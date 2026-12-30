//! Typed, platform-agnostic shader backend emitting Naga-validated WGSL and SPIR-V.

use std::{
    collections::{BTreeMap, HashSet},
    num::NonZeroU32,
};

use naga::{
    AddressSpace, GlobalVariable, Handle, Module, ResourceBinding, StorageAccess, back::spv, valid,
};
use sonatina_ir::{Module as IrModule, Type as IrType, module::FuncRef};

mod lower;
mod nvptx;
mod pair_pass;

pub use nvptx::NvptxArtifact;
pub use pair_pass::{PairPass, PairProgram, compile_pair_pass};

/// Compute dispatch geometry for a shader stage.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StageKind {
    Compute { workgroup_size: [u32; 3] },
}

/// Source-level buffer authority, preserved separately from coarse wire access.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LogicalAccess {
    ReadOnly,
    WriteOnly,
    ReadWrite,
}

impl LogicalAccess {
    pub const fn allows_read(self) -> bool {
        matches!(self, Self::ReadOnly | Self::ReadWrite)
    }

    pub const fn allows_write(self) -> bool {
        matches!(self, Self::WriteOnly | Self::ReadWrite)
    }

    /// Projects source permissions onto Naga wire storage flags.
    /// WGSL/SPIR-V storage buffers have no write-only mode, so writable buffers
    /// require `LOAD | STORE` on the wire while reads of `WriteOnly` slots remain
    /// rejected pre-emission.
    pub const fn wire_storage_access(self) -> StorageAccess {
        match self {
            Self::ReadOnly => StorageAccess::LOAD,
            Self::WriteOnly | Self::ReadWrite => StorageAccess::from_bits_retain(
                StorageAccess::LOAD.bits() | StorageAccess::STORE.bits(),
            ),
        }
    }
}

/// One typed storage buffer binding declared by a compute stage.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StageBinding {
    pub slot: u32,
    pub group: u32,
    pub binding: u32,
    pub elem_ty: IrType,
    pub logical: LogicalAccess,
}

impl StageBinding {
    pub const fn new(slot: u32, elem_ty: IrType, logical: LogicalAccess) -> Self {
        Self {
            slot,
            group: 0,
            binding: slot,
            elem_ty,
            logical,
        }
    }
}

/// External call roles representing typed buffer operations.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BufferOp {
    /// `(slot: i32) -> i32`
    LenBySlot,
    /// `(slot: i32, index: i32) -> elem_ty`
    LoadBySlot { elem_ty: IrType },
    /// `(slot: i32, index: i32, value: elem_ty) -> ()`
    StoreBySlot { elem_ty: IrType },
    /// `() -> i32`
    Len { slot: u32 },
    /// `(index: i32) -> elem_ty`
    Load { slot: u32 },
    /// `(index: i32, value: elem_ty) -> ()`
    Store { slot: u32 },
}

/// Access to the invocation's global x coordinate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InvocationAccess {
    None,
    /// Recognizes an external `() -> i32` helper returning `global_invocation_id.x`.
    AllowGlobalX {
        callee: FuncRef,
    },
}

/// Wire encoding for per-invocation fault reporting.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum FaultStatusMode {
    /// One `atomic<u32>` status cell (`atomicStore` when any invocation faults).
    #[default]
    SingleAtomicWord,
    /// One `u32` element per invocation, indexed with X varying fastest, then Y, then Z.
    /// Invocations beyond the status buffer length skip the status write.
    PerInvocationArray,
}

/// Explicit per-invocation fault contract.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FaultContract {
    /// Faults are disallowed; any reachable fault site is rejected pre-emission
    /// and no status buffer binding is emitted.
    None,
    /// Faults short-circuit execution in program order (first fault wins) and
    /// write to the configured status buffer binding when reachable.
    StatusBuffer {
        group: u32,
        binding: u32,
        mode: FaultStatusMode,
        /// External `(i32) -> ()` call raising a nonzero fault code. Constant `0`
        /// is rejected pre-emission; dynamic `0` at runtime is coerced to `1`.
        raise_callee: FuncRef,
        /// Nonzero code for unguarded `unreachable` terminators, or reject if `None`.
        unreachable_code: Option<NonZeroU32>,
        /// Nonzero code for dynamic `udiv`/`umod` by zero, or reject if `None`.
        div_by_zero_code: Option<NonZeroU32>,
        /// Nonzero code for failed `enum.extract` / `enum.assert_variant`, or reject if `None`.
        invalid_variant_code: Option<NonZeroU32>,
    },
}

/// Explicit target limits and codegen switches.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TargetProfile {
    pub max_storage_buffers: usize,
    pub max_workgroup_invocations: u32,
    pub max_workgroup_dims: [u32; 3],
    pub spv_version: (u8, u8),
    /// Opt-in SPIR-V workaround marking helpers called inside loops `DontInline`.
    pub spv_preserve_loop_calls: bool,
}

impl Default for TargetProfile {
    fn default() -> Self {
        Self {
            max_storage_buffers: 8,
            max_workgroup_invocations: 256,
            max_workgroup_dims: [256, 256, 64],
            spv_version: (1, 3),
            spv_preserve_loop_calls: false,
        }
    }
}

/// Complete typed description of one compute shader stage.
#[derive(Clone, Debug)]
pub struct ShaderStageDesc {
    pub entry: FuncRef,
    pub kind: StageKind,
    pub bindings: Vec<StageBinding>,
    pub invocation: InvocationAccess,
    pub buffer_ops: BTreeMap<FuncRef, BufferOp>,
    pub fault: FaultContract,
    pub profile: TargetProfile,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BindingReflection {
    pub slot: u32,
    pub group: u32,
    pub binding: u32,
    pub elem_ty: IrType,
    pub logical: LogicalAccess,
    pub wire_access: StorageAccess,
    pub usage: valid::GlobalUse,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FaultStatusReflection {
    pub group: u32,
    pub binding: u32,
    pub mode: FaultStatusMode,
    pub wire_access: StorageAccess,
    pub usage: valid::GlobalUse,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StageReflection {
    pub entry_name: String,
    pub workgroup_size: [u32; 3],
    pub bindings: Vec<BindingReflection>,
    pub fault_status: Option<FaultStatusReflection>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WgslArtifact {
    pub wgsl: String,
    pub reflection: StageReflection,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpirvArtifact {
    pub words: Vec<u32>,
    pub reflection: StageReflection,
}

/// Initialization policy for `AddressSpace::WorkGroup` variables in SPIR-V.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WorkgroupScratchPolicy {
    /// No workgroup-shared variables are declared.
    Absent,
    /// Every workgroup-shared lane is written before any barrier read.
    WrittenBeforeRead,
    /// Emit SPIR-V zero-initialization for workgroup memory.
    ZeroInit,
}

/// Validated, target-independent shader program ready for WGSL, SPIR-V, or NVPTX emission.
pub struct CheckedShaderProgram {
    module: Module,
    info: valid::ModuleInfo,
    reflection: StageReflection,
    profile: TargetProfile,
    workgroup_scratch: WorkgroupScratchPolicy,
}

impl CheckedShaderProgram {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn from_naga(
        module: Module,
        entry_name: String,
        workgroup_size: [u32; 3],
        bindings: impl IntoIterator<Item = (StageBinding, Handle<GlobalVariable>)>,
        fault_status: Option<(u32, u32, FaultStatusMode, Handle<GlobalVariable>)>,
        profile: TargetProfile,
        workgroup_scratch: WorkgroupScratchPolicy,
    ) -> Result<Self, String> {
        if module.entry_points.len() != 1 {
            return Err(format!(
                "expected exactly 1 shader entry point, found {}",
                module.entry_points.len()
            ));
        }
        let entry = &module.entry_points[0];
        if entry.name != entry_name {
            return Err(format!(
                "entry point name `{}` does not match metadata `{entry_name}`",
                entry.name
            ));
        }
        if entry.workgroup_size != workgroup_size {
            return Err(format!(
                "entry point workgroup size {:?} does not match metadata {workgroup_size:?}",
                entry.workgroup_size
            ));
        }
        if matches!(workgroup_scratch, WorkgroupScratchPolicy::Absent)
            && module
                .global_variables
                .iter()
                .any(|(_, var)| var.space == AddressSpace::WorkGroup)
        {
            return Err("unexpected workgroup storage in scratch-free shader".into());
        }
        let mut validator =
            valid::Validator::new(valid::ValidationFlags::all(), valid::Capabilities::empty());
        let info = validator
            .validate(&module)
            .map_err(|error| format!("invalid generated shader module: {error}"))?;

        let ep_uses = info.get_entry_point(0);
        let bindings = bindings
            .into_iter()
            .map(|(b, var)| BindingReflection {
                slot: b.slot,
                group: b.group,
                binding: b.binding,
                elem_ty: b.elem_ty,
                logical: b.logical,
                wire_access: b.logical.wire_storage_access(),
                usage: ep_uses[var],
            })
            .collect();
        let fault_status = fault_status.map(|(group, binding, mode, var)| FaultStatusReflection {
            group,
            binding,
            mode,
            wire_access: StorageAccess::LOAD | StorageAccess::STORE,
            usage: ep_uses[var],
        });

        Ok(Self {
            module,
            info,
            reflection: StageReflection {
                entry_name,
                workgroup_size,
                bindings,
                fault_status,
            },
            profile,
            workgroup_scratch,
        })
    }

    pub fn reflection(&self) -> &StageReflection {
        &self.reflection
    }

    pub fn workgroup_scratch(&self) -> WorkgroupScratchPolicy {
        self.workgroup_scratch
    }

    pub(super) fn module(&self) -> &Module {
        &self.module
    }

    pub fn wgsl(&self) -> Result<WgslArtifact, String> {
        let mut names = naga::FastHashMap::default();
        naga::proc::Namer::default().reset(
            &self.module,
            &naga::keywords::wgsl::RESERVED_SET,
            &naga::keywords::wgsl::BUILTIN_IDENTIFIER_SET,
            naga::proc::CaseInsensitiveKeywordSet::empty(),
            &["__", "_naga"],
            &mut names,
        );
        let mut reflection = self.reflection.clone();
        reflection.entry_name = names[&naga::proc::NameKey::EntryPoint(0)].clone();
        let wgsl = naga::back::wgsl::write_string(
            &self.module,
            &self.info,
            naga::back::wgsl::WriterFlags::empty(),
        )
        .map_err(|error| format!("WGSL emission failed: {error}"))?;
        Ok(WgslArtifact { wgsl, reflection })
    }

    pub fn spirv(&self) -> Result<SpirvArtifact, String> {
        let zero_init = match self.workgroup_scratch {
            WorkgroupScratchPolicy::Absent | WorkgroupScratchPolicy::WrittenBeforeRead => {
                spv::ZeroInitializeWorkgroupMemoryMode::None
            }
            WorkgroupScratchPolicy::ZeroInit => spv::ZeroInitializeWorkgroupMemoryMode::Polyfill,
        };
        let mut options = spv::Options {
            lang_version: self.profile.spv_version,
            fake_missing_bindings: false,
            zero_initialize_workgroup_memory: zero_init,
            ..Default::default()
        };
        for (_, var) in self.module.global_variables.iter() {
            if let Some(binding) = var.binding {
                options.binding_map.insert(
                    binding,
                    spv::BindingInfo {
                        descriptor_set: binding.group,
                        binding: binding.binding,
                        binding_array_size: None,
                    },
                );
            }
        }
        let mut words = spv::write_vec(&self.module, &self.info, &options, None)
            .map_err(|error| format!("SPIR-V emission failed: {error}"))?;
        if self.profile.spv_preserve_loop_calls {
            preserve_loop_calls(&mut words)?;
        }
        if !matches!(self.workgroup_scratch, WorkgroupScratchPolicy::Absent) {
            words = implicit_exchange_layout(&words)?;
        }
        Ok(SpirvArtifact {
            words,
            reflection: self.reflection.clone(),
        })
    }

    pub fn nvptx(&self) -> Result<NvptxArtifact, String> {
        nvptx::emit_nvptx(self)
    }
}

/// Validates and lowers one compute stage described by `desc`.
pub fn compile_compute_stage(
    source: &IrModule,
    desc: &ShaderStageDesc,
) -> Result<CheckedShaderProgram, String> {
    lower::compile_compute_stage(source, desc)
}

pub(super) fn binding_key(group: u32, binding: u32) -> ResourceBinding {
    ResourceBinding { group, binding }
}

type SpirvInst<'a> = (usize, u32, &'a [u32]);

fn spirv_instructions(words: &[u32]) -> Result<Vec<SpirvInst<'_>>, String> {
    if words.len() < 5 {
        return Err("invalid SPIR-V header".into());
    }
    let mut insts = Vec::new();
    let mut start = 5;
    while start < words.len() {
        let count = (words[start] >> 16) as usize;
        if count == 0 || count > words.len() - start {
            return Err("invalid SPIR-V instruction size".into());
        }
        let ins = &words[start..start + count];
        insts.push((start, ins[0] & 0xffff, ins));
        start += count;
    }
    Ok(insts)
}

// Opt-in SPIR-V workaround applying `DontInline` single-hop to direct callees invoked inside loops.
fn preserve_loop_calls(words: &mut [u32]) -> Result<(), String> {
    use spirv::{FunctionControl, Op};

    let mut loops = HashSet::new();
    let mut looping = BTreeMap::new();
    let mut called = HashSet::new();
    let mut function = None;
    for (start, op, ins) in spirv_instructions(words)? {
        let count = ins.len();
        if op == Op::Function as u32 {
            if count < 4 {
                return Err("truncated SPIR-V OpFunction instruction".into());
            }
            function = Some((ins[2], start + 3));
            loops.clear();
        } else if op == Op::LoopMerge as u32 {
            if count < 2 {
                return Err("truncated SPIR-V OpLoopMerge instruction".into());
            }
            let (id, control) = function.ok_or("loop outside SPIR-V function")?;
            looping.insert(id, control);
            loops.insert(ins[1]);
        } else if op == Op::Label as u32 {
            if count < 2 {
                return Err("truncated SPIR-V OpLabel instruction".into());
            }
            loops.remove(&ins[1]);
        } else if op == Op::FunctionCall as u32 && !loops.is_empty() {
            if count < 4 {
                return Err("truncated SPIR-V OpFunctionCall instruction".into());
            }
            called.insert(ins[3]);
        }
    }
    for id in called {
        if let Some(&control) = looping.get(&id) {
            words[control] &= !FunctionControl::INLINE.bits();
            words[control] |= FunctionControl::DONT_INLINE.bits();
        }
    }
    Ok(())
}

// Naga 29 decorates every array with ArrayStride. Under Vulkan 1.1
// workgroup memory has implicit layout (VUID-StandaloneSpirv-None-10684).
// This pass handles flat workgroup array globals and fails closed if any
// workgroup-pointed ArrayStride type ID is also reachable from any
// non-workgroup pointer (including StorageBuffer/Uniform Block wrappers).
fn implicit_exchange_layout(words: &[u32]) -> Result<Vec<u32>, String> {
    use spirv::{Decoration, Op, StorageClass};

    let insts = spirv_instructions(words)?;
    let mut shared = HashSet::new();
    let mut non_workgroup_stack = Vec::new();
    let mut children: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
    for &(_, op, ins) in &insts {
        if op == Op::TypePointer as u32 {
            if ins.len() < 4 {
                return Err("truncated SPIR-V OpTypePointer instruction".into());
            }
            if ins[2] == StorageClass::Workgroup as u32 {
                shared.insert(ins[3]);
            } else {
                non_workgroup_stack.push(ins[3]);
            }
        } else if op == Op::TypeStruct as u32 {
            if ins.len() < 2 {
                return Err("truncated SPIR-V OpTypeStruct instruction".into());
            }
            children.insert(ins[1], ins[2..].to_vec());
        } else if op == Op::TypeArray as u32 || op == Op::TypeRuntimeArray as u32 {
            if ins.len() < 3 {
                return Err("truncated SPIR-V OpTypeArray instruction".into());
            }
            children.insert(ins[1], vec![ins[2]]);
        }
    }
    let mut non_workgroup_reachable = HashSet::new();
    while let Some(ty_id) = non_workgroup_stack.pop() {
        if non_workgroup_reachable.insert(ty_id)
            && let Some(sub) = children.get(&ty_id)
        {
            non_workgroup_stack.extend(sub.iter().copied());
        }
    }
    let mut out = words[..5].to_vec();
    for (_, op, ins) in insts {
        if op == Op::Decorate as u32 {
            if ins.len() < 3 {
                return Err("truncated SPIR-V OpDecorate instruction".into());
            }
            if ins[2] == Decoration::ArrayStride as u32 && shared.contains(&ins[1]) {
                if non_workgroup_reachable.contains(&ins[1]) {
                    return Err(
                        "SPIR-V workgroup array type is shared with a non-workgroup storage type"
                            .into(),
                    );
                }
                continue;
            }
        }
        out.extend_from_slice(ins);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use sonatina_parser::parse_module;

    fn lookup(module: &IrModule, name: &str) -> FuncRef {
        module
            .funcs()
            .into_iter()
            .find(|&f| module.ctx.func_sig(f, |s| s.name() == name))
            .unwrap_or_else(|| panic!("missing func %{name}"))
    }

    pub(super) fn validate_wgsl_roundtrip(wgsl: &str) -> Module {
        let module = naga::front::wgsl::parse_str(wgsl)
            .unwrap_or_else(|e| panic!("WGSL reparse failed:\n{wgsl}\nerror: {e:?}"));
        let mut validator =
            valid::Validator::new(valid::ValidationFlags::all(), valid::Capabilities::empty());
        validator
            .validate(&module)
            .unwrap_or_else(|e| panic!("WGSL validation failed:\n{wgsl}\nerror: {e}"));
        module
    }

    pub(super) fn assert_spirv_header(words: &[u32]) {
        assert!(words.len() >= 5, "SPIR-V output too short");
        assert_eq!(words[0], 0x0723_0203, "bad SPIR-V magic");
    }

    pub(super) fn assert_err_contains<T>(res: Result<T, String>, needle: &str) {
        let err = res
            .err()
            .unwrap_or_else(|| panic!("expected error containing `{needle}`, got Ok"));
        assert!(
            err.contains(needle),
            "expected error containing `{needle}`, got `{err}`"
        );
    }

    fn constant_arithmetic(instructions: &str, faulting: bool) -> CheckedShaderProgram {
        let tail = if faulting {
            "call %fault 27.i32;\n        unreachable;"
        } else {
            "return;"
        };
        let text = format!(
            r#"
target = "shader-unknown-unknown"
declare external %gx() -> i32;
declare external %store(i32, i32);
declare external %fault(i32);
func public %entry() {{
    block0:
        {instructions}
        call %store 0.i32 v1;
        {tail}
}}
"#
        );
        let parsed = parse_module(&text).unwrap();
        let m = &parsed.module;
        let fault = if faulting {
            FaultContract::StatusBuffer {
                group: 0,
                binding: 1,
                mode: FaultStatusMode::SingleAtomicWord,
                raise_callee: lookup(m, "fault"),
                unreachable_code: None,
                div_by_zero_code: NonZeroU32::new(18),
                invalid_variant_code: None,
            }
        } else {
            FaultContract::None
        };
        let desc = ShaderStageDesc {
            entry: lookup(m, "entry"),
            kind: StageKind::Compute {
                workgroup_size: [1, 1, 1],
            },
            bindings: vec![StageBinding::new(0, IrType::I32, LogicalAccess::WriteOnly)],
            invocation: InvocationAccess::AllowGlobalX {
                callee: lookup(m, "gx"),
            },
            buffer_ops: BTreeMap::from([(lookup(m, "store"), BufferOp::Store { slot: 0 })]),
            fault,
            profile: TargetProfile::default(),
        };
        compile_compute_stage(m, &desc).expect("constant arithmetic should compile")
    }

    #[test]
    fn constant_arithmetic_wrapping_left_shift() {
        for (name, code) in [
            ("shift-literals", "v1.i32 = shl 1.i32 -1.i32;"),
            (
                "shift-computed-value",
                "v0.i32 = add -2.i32 1.i32;\n        v1.i32 = shl 1.i32 v0;",
            ),
            (
                "shift-computed-count",
                "v0.i32 = add 0.i32 1.i32;\n        v1.i32 = shl v0 -1.i32;",
            ),
            (
                "shift-checked-sum",
                "(v0.i32, v2.i1) = uaddo -1.i32 2.i32;\n        v1.i32 = shl v0 -1.i32;",
            ),
        ] {
            let shader = constant_arithmetic(code, false);
            let wgsl = shader.wgsl().unwrap().wgsl;
            validate_wgsl_roundtrip(&wgsl);
            assert!(wgsl.contains(" << "), "{wgsl}");
            assert_spirv_header(&shader.spirv().unwrap().words);
            println!("BEGIN WGSL {name}\n{wgsl}END WGSL {name}");
        }
    }

    #[test]
    fn constant_arithmetic_zero_divisor_keeps_the_fault_path_valid() {
        use naga::{BinaryOperator, Expression, Literal};

        for (name, code) in [
            ("divide-literal-zero", "v1.i32 = udiv 1.i32 0.i32;"),
            ("remainder-literal-zero", "v1.i32 = umod 1.i32 0.i32;"),
            (
                "divide-computed-numerator",
                "v0.i32 = add 3.i32 4.i32;\n        v1.i32 = udiv v0 0.i32;",
            ),
            (
                "remainder-runtime-numerator",
                "v0.i32 = call %gx;\n        v1.i32 = umod v0 0.i32;",
            ),
            (
                "divide-checked-zero",
                "(v0.i32, v2.i1) = umulo -1.i32 0.i32;\n        v1.i32 = udiv 1.i32 v0;",
            ),
            (
                "remainder-computed-zero",
                "v0.i32 = sub 2.i32 2.i32;\n        v1.i32 = umod 1.i32 v0;",
            ),
        ] {
            let shader = constant_arithmetic(code, true);
            let wgsl = shader.wgsl().unwrap().wgsl;
            let module = validate_wgsl_roundtrip(&wgsl);
            for (_, function) in module.functions.iter() {
                for (_, expr) in function.expressions.iter() {
                    if let Expression::Binary {
                        op: BinaryOperator::Divide | BinaryOperator::Modulo,
                        right,
                        ..
                    } = expr
                    {
                        // Chromium rejects a literal zero divisor even with a runtime dividend.
                        assert_ne!(
                            function.expressions[*right],
                            Expression::Literal(Literal::U32(0)),
                            "{wgsl}"
                        );
                    }
                }
            }
            let divide_fault = wgsl.find(" = 18u;").expect("zero-divisor fault");
            let store = wgsl.find("] = ").expect("result store");
            let later_fault = wgsl.find(" = 27u;").expect("subsequent explicit fault");
            assert!(divide_fault < store && store < later_fault, "{wgsl}");
            assert!(wgsl[divide_fault..store].contains("return;"), "{wgsl}");
            assert_spirv_header(&shader.spirv().unwrap().words);
            println!("BEGIN WGSL {name}\n{wgsl}END WGSL {name}");
        }
    }

    #[test]
    fn minimal_compute_stage_separates_logical_and_wire_permissions() {
        let parsed = parse_module(
            r#"
target = "shader-unknown-unknown"

declare external %gx() -> i32;
declare external %len(i32) -> i32;
declare external %load(i32, i32) -> i32;
declare external %store(i32, i32, i32);

func public %entry() {
    block0:
        v0.i32 = call %gx;
        v1.i32 = call %len 0.i32;
        v2.i1 = lt v0 v1;
        br v2 block1 block2;

    block1:
        v3.i32 = call %load 0.i32 v0;
        v4.i32 = add v3 1.i32;
        call %store 1.i32 v0 v4;
        jump block2;

    block2:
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
                (lookup(m, "len"), BufferOp::LenBySlot),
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

        let prog = compile_compute_stage(m, &desc).expect("minimal stage should compile");
        let refl = prog.reflection();
        assert_eq!(refl.fault_status, None);
        assert_eq!(refl.bindings.len(), 2);
        assert_eq!(refl.bindings[0].logical, LogicalAccess::ReadOnly);
        assert_eq!(refl.bindings[0].wire_access, StorageAccess::LOAD);
        assert_eq!(refl.bindings[1].logical, LogicalAccess::WriteOnly);
        assert_eq!(
            refl.bindings[1].wire_access,
            LogicalAccess::WriteOnly.wire_storage_access()
        );

        let wgsl = prog.wgsl().expect("wgsl").wgsl;
        validate_wgsl_roundtrip(&wgsl);
        let spv = prog.spirv().expect("spirv").words;
        assert_spirv_header(&spv);
    }

    #[test]
    fn heterogeneous_nested_record_and_fixed_array_bindings_validate() {
        let parsed = parse_module(
            r#"
target = "shader-unknown-unknown"

type @Inner = { i32, i32 };
type @Record = { @Inner, [i32; 2] };

declare external %gx() -> i32;
declare external %len0() -> i32;
declare external %load_i32(i32, i32) -> i32;
declare external %load_rec(i32, i32) -> @Record;
declare external %store_rec(i32, i32, @Record);

func public %entry() {
    block0:
        v0.i32 = call %gx;
        v1.i32 = call %len0;
        v2.i1 = lt v0 v1;
        br v2 block1 block2;

    block1:
        v3.i32 = call %load_i32 0.i32 v0;
        v4.@Record = call %load_rec 1.i32 v0;
        v5.objref<@Record> = obj.alloc @Record;
        obj.store v5 v4;
        v6.objref<@Inner> = obj.proj v5 0.i8;
        v7.objref<i32> = obj.proj v6 1.i8;
        v8.i32 = obj.load v7;
        v9.i32 = add v8 v3;
        obj.store v7 v9;
        v10.@Record = obj.load v5;
        call %store_rec 2.i32 v0 v10;
        jump block2;

    block2:
        return;
}
"#,
        )
        .unwrap();
        let m = &parsed.module;
        let rec_ty = m
            .ctx
            .func_sig(lookup(m, "load_rec"), |sig| sig.ret_tys().first().copied())
            .unwrap();
        let desc = ShaderStageDesc {
            entry: lookup(m, "entry"),
            kind: StageKind::Compute {
                workgroup_size: [16, 1, 1],
            },
            bindings: vec![
                StageBinding::new(0, IrType::I32, LogicalAccess::ReadOnly),
                StageBinding::new(1, rec_ty, LogicalAccess::ReadOnly),
                StageBinding::new(2, rec_ty, LogicalAccess::WriteOnly),
            ],
            invocation: InvocationAccess::AllowGlobalX {
                callee: lookup(m, "gx"),
            },
            buffer_ops: BTreeMap::from([
                (lookup(m, "len0"), BufferOp::Len { slot: 0 }),
                (
                    lookup(m, "load_i32"),
                    BufferOp::LoadBySlot {
                        elem_ty: IrType::I32,
                    },
                ),
                (
                    lookup(m, "load_rec"),
                    BufferOp::LoadBySlot { elem_ty: rec_ty },
                ),
                (
                    lookup(m, "store_rec"),
                    BufferOp::StoreBySlot { elem_ty: rec_ty },
                ),
            ]),
            fault: FaultContract::None,
            profile: TargetProfile::default(),
        };

        let prog =
            compile_compute_stage(m, &desc).expect("heterogeneous record stage should compile");
        validate_wgsl_roundtrip(&prog.wgsl().unwrap().wgsl);
        assert_spirv_header(&prog.spirv().unwrap().words);
    }

    #[test]
    fn structured_loop_switch_and_readonly_borrow_helper_validate() {
        let parsed = parse_module(
            r#"
target = "shader-unknown-unknown"

declare external %gx() -> i32;
declare external %load(i32) -> i32;
declare external %store(i32, i32);

func private %sum_array(nocapture readonly v0.objref<[i32; 4]>, v1.i32) -> i32 {
    block0:
        jump block1;

    block1:
        v2.i32 = phi (0.i32 block0) (v8 block2);
        v3.i32 = phi (0.i32 block0) (v7 block2);
        v4.i1 = lt v2 4.i32;
        br v4 block2 block3;

    block2:
        v5.objref<i32> = obj.index v0 v2;
        v6.i32 = obj.load v5;
        v7.i32 = add v3 v6;
        v8.i32 = add v2 1.i32;
        jump block1;

    block3:
        br_table v1 block4 (0.i32 block4) (1.i32 block5);

    block4:
        return v3;

    block5:
        v9.i32 = add v3 10.i32;
        return v9;
}

func public %entry() {
    block0:
        v0.i32 = call %gx;
        v1.i32 = call %load v0;
        v2.objref<[i32; 4]> = obj.alloc [i32; 4];
        v3.[i32; 4] = agg.make [i32; 4] v1 2.i32 3.i32 4.i32;
        obj.store v2 v3;
        v4.i32 = call %sum_array v2 v1;
        call %store v0 v4;
        return;
}
"#,
        )
        .unwrap();
        let m = &parsed.module;
        let desc = ShaderStageDesc {
            entry: lookup(m, "entry"),
            kind: StageKind::Compute {
                workgroup_size: [32, 1, 1],
            },
            bindings: vec![
                StageBinding::new(0, IrType::I32, LogicalAccess::ReadOnly),
                StageBinding::new(1, IrType::I32, LogicalAccess::WriteOnly),
            ],
            invocation: InvocationAccess::AllowGlobalX {
                callee: lookup(m, "gx"),
            },
            buffer_ops: BTreeMap::from([
                (lookup(m, "load"), BufferOp::Load { slot: 0 }),
                (lookup(m, "store"), BufferOp::Store { slot: 1 }),
            ]),
            fault: FaultContract::None,
            profile: TargetProfile::default(),
        };
        let prog =
            compile_compute_stage(m, &desc).expect("structured flow + borrow should compile");
        validate_wgsl_roundtrip(&prog.wgsl().unwrap().wgsl);
        assert_spirv_header(&prog.spirv().unwrap().words);
    }

    #[test]
    fn fault_ordering_and_modes_short_circuit_and_omit_when_unreachable() {
        let parsed = parse_module(
            r#"
target = "shader-unknown-unknown"

declare external %gx() -> i32;
declare external %load(i32) -> i32;
declare external %store(i32, i32);
declare external %fault(i32);

func private %check_positive(v0.i32) -> i32 {
    block0:
        v1.i1 = lt v0 1.i32;
        br v1 block1 block2;

    block1:
        call %fault 11.i32;
        unreachable;

    block2:
        v2.i1 = gt v0 100.i32;
        br v2 block3 block4;

    block3:
        call %fault 22.i32;
        unreachable;

    block4:
        return v0;
}

func public %entry_checked() {
    block0:
        v0.i32 = call %gx;
        v1.i32 = call %load v0;
        v2.i32 = call %check_positive v1;
        call %store v0 v2;
        return;
}

func public %entry_pure() {
    block0:
        v0.i32 = call %gx;
        v1.i32 = call %load v0;
        call %store v0 v1;
        return;
}
"#,
        )
        .unwrap();
        let m = &parsed.module;

        // 1. Reachable faults omit nothing & emit SingleAtomicWord with early return before store.
        for mode in [
            FaultStatusMode::SingleAtomicWord,
            FaultStatusMode::PerInvocationArray,
        ] {
            let desc = ShaderStageDesc {
                entry: lookup(m, "entry_checked"),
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
                    (lookup(m, "load"), BufferOp::Load { slot: 0 }),
                    (lookup(m, "store"), BufferOp::Store { slot: 1 }),
                ]),
                fault: FaultContract::StatusBuffer {
                    group: 1,
                    binding: 0,
                    mode,
                    raise_callee: lookup(m, "fault"),
                    unreachable_code: None,
                    div_by_zero_code: None,
                    invalid_variant_code: None,
                },
                profile: TargetProfile::default(),
            };
            let prog = compile_compute_stage(m, &desc).expect("checked stage should compile");
            let fs = prog.reflection().fault_status.expect("fault status active");
            assert_eq!(fs.mode, mode);
            assert_eq!(fs.group, 1);
            assert_eq!(fs.binding, 0);
            let wgsl = prog.wgsl().unwrap().wgsl;
            validate_wgsl_roundtrip(&wgsl);
            if mode == FaultStatusMode::SingleAtomicWord {
                assert!(wgsl.contains("atomic<u32>"), "{wgsl}");
                assert!(wgsl.contains("atomicStore"), "{wgsl}");
                assert!(!wgsl.contains("@builtin(num_workgroups)"), "{wgsl}");
            } else {
                assert!(!wgsl.contains("atomic<u32>"), "{wgsl}");
                assert!(wgsl.contains("@builtin(num_workgroups)"), "{wgsl}");
                let cmp_pos = wgsl
                    .find(" < arrayLength(")
                    .expect("linear index bounds guard");
                assert!(wgsl[cmp_pos..].contains("] = "), "{wgsl}");
            }
            // Verify helper call fault check precedes store in entry_checked_body.
            let check_pos = wgsl
                .find("check_positive_body")
                .expect("helper call emitted");
            let ret_after_check = wgsl[check_pos..]
                .find("return;")
                .expect("short-circuit return after check_positive");
            let store_pos = wgsl[check_pos..]
                .find("] = ")
                .expect("buffer store emitted");
            assert!(
                ret_after_check < store_pos,
                "fault check must precede store:\n{wgsl}"
            );
            assert_spirv_header(&prog.spirv().unwrap().words);
        }

        // 2. Unreachable faults omit status binding even when FaultContract::StatusBuffer is set.
        let desc_pure = ShaderStageDesc {
            entry: lookup(m, "entry_pure"),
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
                (lookup(m, "load"), BufferOp::Load { slot: 0 }),
                (lookup(m, "store"), BufferOp::Store { slot: 1 }),
            ]),
            fault: FaultContract::StatusBuffer {
                group: 1,
                binding: 0,
                mode: FaultStatusMode::SingleAtomicWord,
                raise_callee: lookup(m, "fault"),
                unreachable_code: None,
                div_by_zero_code: None,
                invalid_variant_code: None,
            },
            profile: TargetProfile::default(),
        };
        let prog_pure = compile_compute_stage(m, &desc_pure).unwrap();
        assert_eq!(prog_pure.reflection().fault_status, None);
    }

    #[test]
    fn fault_status_linearizes_invocations() {
        let parsed = parse_module(
            r#"
target = "shader-unknown-unknown"
declare external %gx() -> i32;
declare external %fault(i32);
declare external %store(i32, i32);

func public %fault_only() {
    block0:
        call %fault 7.i32;
        unreachable;
}

func private %fail(v0.i32) {
    block0:
        call %fault v0;
        unreachable;
}

func public %fault_with_x() {
    block0:
        v0.i32 = call %gx;
        v1.i32 = add v0 7.i32;
        call %fail v1;
        call %store v0 99.i32;
        return;
}
"#,
        )
        .unwrap();
        let m = &parsed.module;
        for (name, workgroup_size, uses_global_x) in [
            ("unit-workgroup", [1, 1, 1], false),
            ("two-rows", [1, 2, 1], false),
            ("global-x", [2, 2, 2], true),
        ] {
            let (entry, bindings, invocation, buffer_ops) = if uses_global_x {
                (
                    "fault_with_x",
                    vec![StageBinding::new(1, IrType::I32, LogicalAccess::WriteOnly)],
                    InvocationAccess::AllowGlobalX {
                        callee: lookup(m, "gx"),
                    },
                    BTreeMap::from([(lookup(m, "store"), BufferOp::Store { slot: 1 })]),
                )
            } else {
                (
                    "fault_only",
                    vec![],
                    InvocationAccess::None,
                    BTreeMap::new(),
                )
            };
            let desc = ShaderStageDesc {
                entry: lookup(m, entry),
                kind: StageKind::Compute { workgroup_size },
                bindings,
                invocation,
                buffer_ops,
                fault: FaultContract::StatusBuffer {
                    group: 0,
                    binding: 0,
                    mode: FaultStatusMode::PerInvocationArray,
                    raise_callee: lookup(m, "fault"),
                    unreachable_code: None,
                    div_by_zero_code: None,
                    invalid_variant_code: None,
                },
                profile: TargetProfile::default(),
            };
            let shader = compile_compute_stage(m, &desc).expect("fault stage should compile");
            let wgsl = shader.wgsl().unwrap().wgsl;
            validate_wgsl_roundtrip(&wgsl);
            assert!(wgsl.contains("@builtin(num_workgroups)"), "{wgsl}");
            assert_eq!(
                wgsl.contains("@builtin(workgroup_id)"),
                workgroup_size != [1, 1, 1]
            );
            assert!(wgsl.contains(" < arrayLength("), "{wgsl}");
            if uses_global_x {
                assert!(wgsl.contains("fault_with_x_body(global_id.x,"), "{wgsl}");
            }
            assert_spirv_header(&shader.spirv().unwrap().words);
            println!("BEGIN WGSL {name}\n{wgsl}END WGSL {name}");
        }
    }

    #[test]
    fn spv_preserve_loop_calls_profile_flag_controls_dont_inline() {
        let parsed = parse_module(
            r#"
target = "shader-unknown-unknown"

declare external %gx() -> i32;
declare external %store(i32, i32);

func private %inner_loop(v0.i32) -> i32 {
    block0:
        jump block1;

    block1:
        v1.i32 = phi (0.i32 block0) (v4 block2);
        v2.i32 = phi (v0 block0) (v3 block2);
        v5.i1 = lt v1 3.i32;
        br v5 block2 block3;

    block2:
        v3.i32 = add v2 1.i32;
        v4.i32 = add v1 1.i32;
        jump block1;

    block3:
        return v2;
}

func public %entry() {
    block0:
        v0.i32 = call %gx;
        jump block1;

    block1:
        v1.i32 = phi (0.i32 block0) (v5 block2);
        v2.i32 = phi (v0 block0) (v4 block2);
        v3.i1 = lt v1 2.i32;
        br v3 block2 block3;

    block2:
        v4.i32 = call %inner_loop v2;
        v5.i32 = add v1 1.i32;
        jump block1;

    block3:
        call %store v0 v2;
        return;
}
"#,
        )
        .unwrap();
        let m = &parsed.module;
        let has_dont_inline = |words: &[u32]| {
            let mut i = 5;
            while i < words.len() {
                let count = (words[i] >> 16) as usize;
                let op = words[i] & 0xffff;
                if op == spirv::Op::Function as u32
                    && (words[i + 3] & spirv::FunctionControl::DONT_INLINE.bits()) != 0
                {
                    return true;
                }
                i += count;
            }
            false
        };

        let mut desc = ShaderStageDesc {
            entry: lookup(m, "entry"),
            kind: StageKind::Compute {
                workgroup_size: [16, 1, 1],
            },
            bindings: vec![StageBinding::new(0, IrType::I32, LogicalAccess::WriteOnly)],
            invocation: InvocationAccess::AllowGlobalX {
                callee: lookup(m, "gx"),
            },
            buffer_ops: BTreeMap::from([(lookup(m, "store"), BufferOp::Store { slot: 0 })]),
            fault: FaultContract::None,
            profile: TargetProfile::default(),
        };
        let default_spv = compile_compute_stage(m, &desc)
            .unwrap()
            .spirv()
            .unwrap()
            .words;
        assert!(!has_dont_inline(&default_spv));

        desc.profile.spv_preserve_loop_calls = true;
        let preserved_spv = compile_compute_stage(m, &desc)
            .unwrap()
            .spirv()
            .unwrap()
            .words;
        assert!(has_dont_inline(&preserved_spv));
    }

    #[test]
    fn negative_pre_emission_rejections() {
        // 1. Read from WriteOnly & write to ReadOnly (both BySlot and fixed-slot).
        {
            let parsed = parse_module(
                r#"
target = "shader-unknown-unknown"
declare external %load(i32, i32) -> i32;
declare external %store(i32, i32, i32);
func public %bad_read() {
    block0:
        v0.i32 = call %load 0.i32 0.i32;
        call %store 0.i32 0.i32 v0;
        return;
}
func public %bad_write() {
    block0:
        v0.i32 = call %load 1.i32 0.i32;
        call %store 1.i32 0.i32 v0;
        return;
}
"#,
            )
            .unwrap();
            let m = &parsed.module;
            let base_desc = |entry| ShaderStageDesc {
                entry,
                kind: StageKind::Compute {
                    workgroup_size: [1, 1, 1],
                },
                bindings: vec![
                    StageBinding::new(0, IrType::I32, LogicalAccess::WriteOnly),
                    StageBinding::new(1, IrType::I32, LogicalAccess::ReadOnly),
                ],
                invocation: InvocationAccess::None,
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
            let err_r = compile_compute_stage(m, &base_desc(lookup(m, "bad_read")))
                .err()
                .expect("reading WriteOnly must fail");
            assert!(err_r.contains("write-only"), "{err_r}");
            let err_w = compile_compute_stage(m, &base_desc(lookup(m, "bad_write")))
                .err()
                .expect("writing ReadOnly must fail");
            assert!(err_w.contains("read-only"), "{err_w}");
        }

        // 2. Undeclared slot, element type mismatch, missing Invocation, unknown external, int_to_ptr.
        {
            let parsed = parse_module(
                r#"
target = "shader-unknown-unknown"
type @Pair = { i32, i32 };
declare external %gx() -> i32;
declare external %load_i32(i32, i32) -> i32;
declare external %unknown_ext();
func public %bad_slot() {
    block0:
        v0.i32 = call %load_i32 9.i32 0.i32;
        return;
}
func public %bad_ty() {
    block0:
        v0.i32 = call %load_i32 0.i32 0.i32;
        return;
}
func public %no_gx() {
    block0:
        v0.i32 = call %gx;
        return;
}
func public %unknown_call() {
    block0:
        call %unknown_ext;
        return;
}
func public %bad_ptr() {
    block0:
        v0.*i32 = int_to_ptr 0.i32 *i32;
        return;
}
"#,
            )
            .unwrap();
            let m = &parsed.module;
            let pair_ty = m
                .ctx
                .with_ty_store(|s| IrType::Compound(s.all_compounds().next().unwrap().0));
            let d_slot = ShaderStageDesc {
                entry: lookup(m, "bad_slot"),
                kind: StageKind::Compute {
                    workgroup_size: [1, 1, 1],
                },
                bindings: vec![StageBinding::new(0, pair_ty, LogicalAccess::ReadOnly)],
                invocation: InvocationAccess::None,
                buffer_ops: BTreeMap::from([(
                    lookup(m, "load_i32"),
                    BufferOp::LoadBySlot {
                        elem_ty: IrType::I32,
                    },
                )]),
                fault: FaultContract::None,
                profile: TargetProfile::default(),
            };
            assert_err_contains(
                compile_compute_stage(m, &d_slot),
                "undeclared shader buffer slot 9",
            );
            let mut d_ty = d_slot.clone();
            d_ty.entry = lookup(m, "bad_ty");
            assert_err_contains(compile_compute_stage(m, &d_ty), "buffer type mismatch");
            let mut d_gx = d_slot.clone();
            d_gx.entry = lookup(m, "no_gx");
            assert_err_contains(
                compile_compute_stage(m, &d_gx),
                "unsupported external shader call",
            );
            let mut d_ext = d_slot.clone();
            d_ext.entry = lookup(m, "unknown_call");
            assert_err_contains(
                compile_compute_stage(m, &d_ext),
                "unsupported external shader call",
            );
            let mut d_ptr = d_slot;
            d_ptr.entry = lookup(m, "bad_ptr");
            assert_err_contains(
                compile_compute_stage(m, &d_ptr),
                "unsupported shader value type",
            );
        }

        // 3. Direct & mutual recursion + irreducible CFG.
        {
            let parsed = parse_module(
                r#"
target = "shader-unknown-unknown"
func private %rec(v0.i32) -> i32 {
    block0:
        v1.i32 = call %rec v0;
        return v1;
}
func public %calls_rec() {
    block0:
        v0.i32 = call %rec 1.i32;
        return;
}
func private %mut_a(v0.i32) -> i32 {
    block0:
        v1.i32 = call %mut_b v0;
        return v1;
}
func private %mut_b(v0.i32) -> i32 {
    block0:
        v1.i32 = call %mut_a v0;
        return v1;
}
func public %calls_mut_rec() {
    block0:
        v0.i32 = call %mut_a 1.i32;
        return;
}
func public %irreducible(v0.i1) {
    block0:
        br v0 block1 block2;
    block1:
        br v0 block2 block3;
    block2:
        jump block1;
    block3:
        return;
}
func public %calls_irred() {
    block0:
        call %irreducible 1.i1;
        return;
}
"#,
            )
            .unwrap();
            let m = &parsed.module;
            let make = |name| ShaderStageDesc {
                entry: lookup(m, name),
                kind: StageKind::Compute {
                    workgroup_size: [1, 1, 1],
                },
                bindings: vec![],
                invocation: InvocationAccess::None,
                buffer_ops: BTreeMap::new(),
                fault: FaultContract::None,
                profile: TargetProfile::default(),
            };
            assert_err_contains(compile_compute_stage(m, &make("calls_rec")), "recursive");
            assert_err_contains(
                compile_compute_stage(m, &make("calls_mut_rec")),
                "recursive",
            );
            assert_err_contains(
                compile_compute_stage(m, &make("calls_irred")),
                "irreducible",
            );
        }

        // 4. Faults under FaultContract::None (unreachable, udiv, umod) & storage buffer limit overflow.
        {
            let parsed = parse_module(
                r#"
target = "shader-unknown-unknown"
declare external %fault(i32);
declare external %store0(i32, i32);
func public %unreach() {
    block0:
        unreachable;
}
func public %div_zero(v0.i32, v1.i32) -> i32 {
    block0:
        v2.i32 = udiv v0 v1;
        return v2;
}
func public %calls_div() {
    block0:
        v0.i32 = call %div_zero 8.i32 0.i32;
        call %store0 0.i32 v0;
        return;
}
func public %umod_zero(v0.i32, v1.i32) -> i32 {
    block0:
        v2.i32 = umod v0 v1;
        return v2;
}
func public %calls_umod() {
    block0:
        v0.i32 = call %umod_zero 8.i32 0.i32;
        call %store0 0.i32 v0;
        return;
}
func public %raises() {
    block0:
        call %fault 5.i32;
        unreachable;
}
"#,
            )
            .unwrap();
            let m = &parsed.module;
            let none_desc = |entry| ShaderStageDesc {
                entry,
                kind: StageKind::Compute {
                    workgroup_size: [1, 1, 1],
                },
                bindings: vec![StageBinding::new(0, IrType::I32, LogicalAccess::WriteOnly)],
                invocation: InvocationAccess::None,
                buffer_ops: BTreeMap::from([(lookup(m, "store0"), BufferOp::Store { slot: 0 })]),
                fault: FaultContract::None,
                profile: TargetProfile::default(),
            };
            assert_err_contains(
                compile_compute_stage(m, &none_desc(lookup(m, "unreach"))),
                "unreachable_code",
            );
            assert_err_contains(
                compile_compute_stage(m, &none_desc(lookup(m, "calls_div"))),
                "div_by_zero_code",
            );
            assert_err_contains(
                compile_compute_stage(m, &none_desc(lookup(m, "calls_umod"))),
                "div_by_zero_code",
            );

            // 8 user bindings + 1 active status buffer = 9 > default 8 -> rejected!
            let over_limit = ShaderStageDesc {
                entry: lookup(m, "raises"),
                kind: StageKind::Compute {
                    workgroup_size: [1, 1, 1],
                },
                bindings: (0..8)
                    .map(|i| StageBinding::new(i, IrType::I32, LogicalAccess::ReadOnly))
                    .collect(),
                invocation: InvocationAccess::None,
                buffer_ops: BTreeMap::new(),
                fault: FaultContract::StatusBuffer {
                    group: 1,
                    binding: 0,
                    mode: FaultStatusMode::SingleAtomicWord,
                    raise_callee: lookup(m, "fault"),
                    unreachable_code: None,
                    div_by_zero_code: None,
                    invalid_variant_code: None,
                },
                profile: TargetProfile::default(),
            };
            let err = compile_compute_stage(m, &over_limit)
                .err()
                .expect("9 storage buffers should exceed default limit");
            assert!(err.contains("storage buffers"), "{err}");
        }

        // 5. Returning objref & aliasing mutable borrow.
        {
            let parsed = parse_module(
                r#"
target = "shader-unknown-unknown"
func private %ret_ref() -> objref<[i32; 2]> {
    block0:
        v0.objref<[i32; 2]> = obj.alloc [i32; 2];
        return v0;
}
func public %calls_ret_ref() {
    block0:
        v0.objref<[i32; 2]> = call %ret_ref;
        return;
}
func private %alias_pair(noalias nocapture v0.objref<[i32; 2]>, nocapture readonly v1.objref<[i32; 2]>) -> i32 {
    block0:
        v2.objref<i32> = obj.index v1 0.i32;
        v3.i32 = obj.load v2;
        return v3;
}
func public %calls_aliased() {
    block0:
        v0.objref<[i32; 2]> = obj.alloc [i32; 2];
        v1.[i32; 2] = agg.make [i32; 2] 1.i32 2.i32;
        obj.store v0 v1;
        v2.i32 = call %alias_pair v0 v0;
        return;
}
"#,
            )
            .unwrap();
            let m = &parsed.module;
            let make = |name| ShaderStageDesc {
                entry: lookup(m, name),
                kind: StageKind::Compute {
                    workgroup_size: [1, 1, 1],
                },
                bindings: vec![],
                invocation: InvocationAccess::None,
                buffer_ops: BTreeMap::new(),
                fault: FaultContract::None,
                profile: TargetProfile::default(),
            };
            assert_err_contains(
                compile_compute_stage(m, &make("calls_ret_ref")),
                "shader object references require local alloc, projection or immutable join",
            );
            assert_err_contains(compile_compute_stage(m, &make("calls_aliased")), "aliases");
        }
    }

    #[test]
    fn duplicate_branch_target_preserves_dominated_merge() {
        let parsed = parse_module(
            r#"
target = "shader-unknown-unknown"

declare external %gx() -> i32;
declare external %load(i32) -> i32;
declare external %store(i32, i32);

func public %entry() {
    block0:
        v0.i32 = call %gx;
        v1.i32 = call %load v0;
        v2.i1 = lt v1 10.i32;
        br v2 block1 block1;

    block1:
        v3.i1 = eq v1 0.i32;
        br v3 block2 block3;

    block2:
        v4.i32 = add v1 5.i32;
        jump block4;

    block3:
        v5.i32 = add v1 9.i32;
        jump block4;

    block4:
        v6.i32 = phi (v4 block2) (v5 block3);
        call %store v0 v6;
        return;
}
"#,
        )
        .unwrap();
        let m = &parsed.module;
        let desc = ShaderStageDesc {
            entry: lookup(m, "entry"),
            kind: StageKind::Compute {
                workgroup_size: [16, 1, 1],
            },
            bindings: vec![
                StageBinding::new(0, IrType::I32, LogicalAccess::ReadOnly),
                StageBinding::new(1, IrType::I32, LogicalAccess::WriteOnly),
            ],
            invocation: InvocationAccess::AllowGlobalX {
                callee: lookup(m, "gx"),
            },
            buffer_ops: BTreeMap::from([
                (lookup(m, "load"), BufferOp::Load { slot: 0 }),
                (lookup(m, "store"), BufferOp::Store { slot: 1 }),
            ]),
            fault: FaultContract::None,
            profile: TargetProfile::default(),
        };
        let prog = compile_compute_stage(m, &desc)
            .expect("duplicate branch targets should lower cleanly without dropping block4");
        let wgsl = prog.wgsl().unwrap().wgsl;
        validate_wgsl_roundtrip(&wgsl);
        assert_eq!(
            wgsl.matches("] = ").count(),
            1,
            "must emit merge store once:\n{wgsl}"
        );
        assert_spirv_header(&prog.spirv().unwrap().words);
    }

    #[test]
    fn nested_enum_in_struct_rejected_as_storage_and_valid_locally() {
        let parsed = parse_module(
            r#"
target = "shader-unknown-unknown"

type @E = enum {
    #A(i32),
    #B(i32),
};
type @Wrap = { @E, i32 };
type @OuterEnum = enum {
    #Wrap(@E),
    #Empty,
};

declare external %gx() -> i32;
declare external %load(i32) -> i32;
declare external %store(i32, i32);
declare external %fault(i32);
func private %dummy_arr(v0.[@E; 2]) {
    block0:
        return;
}

func public %entry() {
    block0:
        v0.i32 = call %gx;
        v1.i32 = call %load v0;
        v2.i1 = lt v1 5.i32;
        br v2 block1 block2;

    block1:
        v3.@E = enum.make @E #A (v1);
        jump block3;

    block2:
        v4.@E = enum.make @E #B (v1);
        jump block3;

    block3:
        v5.@E = phi (v3 block1) (v4 block2);
        v6.objref<@Wrap> = obj.alloc @Wrap;
        v7.@Wrap = agg.make @Wrap v5 7.i32;
        obj.store v6 v7;
        v8.objref<@E> = obj.proj v6 0.i8;
        v9.@E = obj.load v8;
        v10.i1 = enum.is_variant v9 #A;
        br v10 block4 block5;

    block4:
        enum.assert_variant v9 #A;
        v11.i32 = enum.extract v9 #A 0.i8;
        jump block6;

    block5:
        v12.i32 = enum.extract v9 #B 0.i8;
        jump block6;

    block6:
        v13.i32 = phi (v11 block4) (v12 block5);
        v14.objref<i32> = obj.proj v6 1.i8;
        v15.i32 = obj.load v14;
        v16.i32 = add v13 v15;
        call %store v0 v16;
        return;
}
"#,
        )
        .unwrap();
        let m = &parsed.module;
        let find_compound = |name: &str| {
            m.ctx.with_ty_store(|s| {
                s.all_compounds()
                    .find_map(|(id, data)| match data {
                        sonatina_ir::types::CompoundType::Struct(st) if st.name == name => {
                            Some(IrType::Compound(id))
                        }
                        sonatina_ir::types::CompoundType::Enum(en) if en.name == name => {
                            Some(IrType::Compound(id))
                        }
                        _ => None,
                    })
                    .unwrap()
            })
        };
        let wrap_ty = find_compound("Wrap");
        let outer_enum_ty = find_compound("OuterEnum");
        let arr_ty = m.ctx.func_sig(lookup(m, "dummy_arr"), |s| s.args()[0]);

        // 1. Struct, array, and outer enum wrapping an enum must be rejected recursively as storage bindings.
        for bad_ty in [wrap_ty, arr_ty, outer_enum_ty] {
            let bad_storage = ShaderStageDesc {
                entry: lookup(m, "entry"),
                kind: StageKind::Compute {
                    workgroup_size: [16, 1, 1],
                },
                bindings: vec![
                    StageBinding::new(0, bad_ty, LogicalAccess::ReadOnly),
                    StageBinding::new(1, IrType::I32, LogicalAccess::WriteOnly),
                ],
                invocation: InvocationAccess::AllowGlobalX {
                    callee: lookup(m, "gx"),
                },
                buffer_ops: BTreeMap::from([
                    (lookup(m, "load"), BufferOp::Load { slot: 0 }),
                    (lookup(m, "store"), BufferOp::Store { slot: 1 }),
                ]),
                fault: FaultContract::StatusBuffer {
                    group: 1,
                    binding: 0,
                    mode: FaultStatusMode::SingleAtomicWord,
                    raise_callee: lookup(m, "fault"),
                    unreachable_code: None,
                    div_by_zero_code: None,
                    invalid_variant_code: NonZeroU32::new(2),
                },
                profile: TargetProfile::default(),
            };
            assert_err_contains(
                compile_compute_stage(m, &bad_storage),
                "unsupported shader storage element type",
            );
        }

        // 2. Local Struct { @E, i32 } with enum ops gets exact Naga span and validates.
        let good_local = ShaderStageDesc {
            entry: lookup(m, "entry"),
            kind: StageKind::Compute {
                workgroup_size: [16, 1, 1],
            },
            bindings: vec![
                StageBinding::new(0, IrType::I32, LogicalAccess::ReadOnly),
                StageBinding::new(1, IrType::I32, LogicalAccess::WriteOnly),
            ],
            invocation: InvocationAccess::AllowGlobalX {
                callee: lookup(m, "gx"),
            },
            buffer_ops: BTreeMap::from([
                (lookup(m, "load"), BufferOp::Load { slot: 0 }),
                (lookup(m, "store"), BufferOp::Store { slot: 1 }),
            ]),
            fault: FaultContract::StatusBuffer {
                group: 1,
                binding: 0,
                mode: FaultStatusMode::SingleAtomicWord,
                raise_callee: lookup(m, "fault"),
                unreachable_code: None,
                div_by_zero_code: None,
                invalid_variant_code: NonZeroU32::new(2),
            },
            profile: TargetProfile::default(),
        };
        let prog = compile_compute_stage(m, &good_local).expect("local Wrap with nested Enum");
        validate_wgsl_roundtrip(&prog.wgsl().unwrap().wgsl);
        assert_spirv_header(&prog.spirv().unwrap().words);
    }

    #[test]
    fn local_fault_mechanisms_suppress_subsequent_stores() {
        let parsed = parse_module(
            r#"
target = "shader-unknown-unknown"

type @Opt = enum { #None, #Some(i32) };

declare external %gx() -> i32;
declare external %load(i32) -> i32;
declare external %store(i32, i32);
declare external %fault(i32);

func public %local_raise() {
    block0:
        v0.i32 = call %gx;
        call %fault 9.i32;
        unreachable;
}

func public %local_div() {
    block0:
        v0.i32 = call %gx;
        v1.i32 = call %load v0;
        v2.i32 = udiv 100.i32 v1;
        call %store v0 v2;
        return;
}

func public %local_enum_assert_and_extract() {
    block0:
        v0.i32 = call %gx;
        v1.i32 = call %load v0;
        v2.@Opt = enum.make @Opt #Some (v1);
        enum.assert_variant v2 #Some;
        v3.i32 = enum.extract v2 #Some 0.i8;
        call %store v0 v3;
        return;
}

func public %local_unreachable() {
    block0:
        v0.i32 = call %gx;
        v1.i32 = call %load v0;
        v2.i1 = lt v1 10.i32;
        br v2 block1 block2;
    block1:
        call %store v0 v1;
        return;
    block2:
        unreachable;
}

func public %local_umod() {
    block0:
        v0.i32 = call %gx;
        v1.i32 = call %load v0;
        v2.i32 = umod 100.i32 v1;
        call %store v0 v2;
        return;
}

func public %sequential_two_faults() {
    block0:
        v0.i32 = call %gx;
        v1.i32 = call %load v0;
        v2.i32 = udiv 100.i32 v1;
        v3.@Opt = enum.make @Opt #Some (v2);
        enum.assert_variant v3 #Some;
        v4.i32 = enum.extract v3 #Some 0.i8;
        call %store v0 v4;
        return;
}

func public %branch_local_fault_before_merge_store() {
    block0:
        v0.i32 = call %gx;
        v1.i32 = call %load v0;
        v2.i1 = lt v1 10.i32;
        br v2 block1 block2;
    block1:
        call %fault 77.i32;
        unreachable;
    block2:
        jump block3;
    block3:
        call %store v0 v1;
        return;
}
"#,
        )
        .unwrap();
        let m = &parsed.module;
        let run = |name| {
            let desc = ShaderStageDesc {
                entry: lookup(m, name),
                kind: StageKind::Compute {
                    workgroup_size: [16, 1, 1],
                },
                bindings: vec![
                    StageBinding::new(0, IrType::I32, LogicalAccess::ReadOnly),
                    StageBinding::new(1, IrType::I32, LogicalAccess::WriteOnly),
                ],
                invocation: InvocationAccess::AllowGlobalX {
                    callee: lookup(m, "gx"),
                },
                buffer_ops: BTreeMap::from([
                    (lookup(m, "load"), BufferOp::Load { slot: 0 }),
                    (lookup(m, "store"), BufferOp::Store { slot: 1 }),
                ]),
                fault: FaultContract::StatusBuffer {
                    group: 1,
                    binding: 0,
                    mode: FaultStatusMode::SingleAtomicWord,
                    raise_callee: lookup(m, "fault"),
                    unreachable_code: NonZeroU32::new(2),
                    div_by_zero_code: NonZeroU32::new(18),
                    invalid_variant_code: NonZeroU32::new(22),
                },
                profile: TargetProfile::default(),
            };
            let prog = compile_compute_stage(m, &desc).unwrap();
            let wgsl = prog.wgsl().unwrap().wgsl;
            validate_wgsl_roundtrip(&wgsl);
            assert_spirv_header(&prog.spirv().unwrap().words);
            wgsl
        };

        let w_raise = run("local_raise");
        assert!(
            w_raise.contains("= 9u;") && w_raise.contains("return;"),
            "{w_raise}"
        );

        let w_div = run("local_div");
        let div_guard = w_div.find("18u").expect("div fault guard");
        let div_store = w_div.find("] = ").expect("store");
        assert!(
            div_guard < div_store,
            "div guard must precede store:\n{w_div}"
        );

        let w_enum = run("local_enum_assert_and_extract");
        assert!(w_enum.matches("return;").count() >= 2, "{w_enum}");
        let enum_guard = w_enum.find("return;").unwrap();
        let enum_store = w_enum.find("] = ").unwrap();
        assert!(
            enum_guard < enum_store,
            "enum fault must precede store:\n{w_enum}"
        );

        let w_unreach = run("local_unreachable");
        assert!(w_unreach.contains("2u"), "{w_unreach}");

        let w_umod = run("local_umod");
        let umod_guard = w_umod.find("18u").expect("umod fault guard");
        let umod_store = w_umod.find("] = ").expect("umod store");
        assert!(w_umod.contains('%') && umod_guard < umod_store, "{w_umod}");

        let w_seq = run("sequential_two_faults");
        let first_fault = w_seq.find("18u").expect("first div fault code");
        let first_ret = w_seq[first_fault..]
            .find("return;")
            .map(|rel| first_fault + rel)
            .expect("first return");
        let second_fault = w_seq.find("22u").expect("second enum fault code");
        let seq_store = w_seq.find("] = ").expect("sequential store");
        assert!(
            w_seq.contains("== 0u")
                && first_fault < first_ret
                && first_ret < second_fault
                && second_fault < seq_store,
            "first fault must short-circuit before second fault and store:\n{w_seq}"
        );

        let w_br_fault = run("branch_local_fault_before_merge_store");
        let br_fault = w_br_fault.find("77u").expect("branch fault code");
        let br_ret = w_br_fault[br_fault..]
            .find("return;")
            .map(|rel| br_fault + rel)
            .expect("branch return");
        let br_store = w_br_fault.find("] = ").expect("merge store");
        assert!(
            br_fault < br_ret && br_ret < br_store,
            "branch-local fault must precede merge store:\n{w_br_fault}"
        );
    }

    #[test]
    fn const_agg_arith_shift_zext_select_and_read_write_validate() {
        let parsed = parse_module(
            r#"
target = "shader-unknown-unknown"

type @PairConst = { i32, i32 };

global private const [i32; 4] $K = [3, 5, 7, 11];
global private const @PairConst $C = { 13, 17 };

declare external %gx() -> i32;
declare external %len(i32) -> i32;
declare external %load(i32, i32) -> i32;
declare external %store(i32, i32, i32);

func public %entry() {
    block0:
        v0.i32 = call %gx;
        v1.i32 = call %len 0.i32;
        v2.i1 = lt v0 v1;
        br v2 block1 block2;

    block1:
        v3.constref<[i32; 4]> = const.ref $K;
        v4.[i32; 4] = const.load v3;
        v5.i32 = and v0 3.i32;
        v6.constref<i32> = const.index v3 v5;
        v22.i32 = const.load v6;
        v23.constref<@PairConst> = const.ref $C;
        v24.constref<i32> = const.proj v23 1.i8;
        v25.i32 = const.load v24;
        v7.i32 = call %load 0.i32 v0;
        (v8.i32, v9.i1) = uaddo v7 1.i32;
        (v10.i32, v11.i1) = usubo v8 1.i32;
        (v12.i32, v13.i1) = umulo v10 v5;
        v14.i32 = shl 1.i32 v12;
        v15.i32 = shr 1.i32 v14;
        v16.i32 = zext v9 i32;
        v17.i32 = select v11 v15 v16;
        v18.i32 = extract_value v4 0.i256;
        v19.i32 = add v17 v18;
        v20.i32 = zext v13 i32;
        v21.i32 = add v19 v20;
        v26.i32 = add v21 v22;
        v27.i32 = add v26 v25;
        call %store 0.i32 v0 v27;
        jump block2;

    block2:
        return;
}
"#,
        )
        .unwrap();
        let m = &parsed.module;
        let desc = ShaderStageDesc {
            entry: lookup(m, "entry"),
            kind: StageKind::Compute {
                workgroup_size: [16, 1, 1],
            },
            bindings: vec![StageBinding::new(0, IrType::I32, LogicalAccess::ReadWrite)],
            invocation: InvocationAccess::AllowGlobalX {
                callee: lookup(m, "gx"),
            },
            buffer_ops: BTreeMap::from([
                (lookup(m, "len"), BufferOp::LenBySlot),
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
        let prog = compile_compute_stage(m, &desc).expect("ReadWrite + arith/const/shift stage");
        assert_eq!(
            prog.reflection().bindings[0].logical,
            LogicalAccess::ReadWrite
        );
        assert_eq!(
            prog.reflection().bindings[0].wire_access,
            LogicalAccess::ReadWrite.wire_storage_access()
        );
        validate_wgsl_roundtrip(&prog.wgsl().unwrap().wgsl);
        assert_spirv_header(&prog.spirv().unwrap().words);
    }

    #[test]
    fn nested_multi_exit_loops_and_guarded_merges_validate() {
        let parsed = parse_module(
            r#"
target = "shader-unknown-unknown"

declare external %gx() -> i32;
declare external %load(i32) -> i32;
declare external %store(i32, i32);

func public %entry() {
    block0:
        v0.i32 = call %gx;
        v1.i32 = call %load v0;
        jump block1;

    block1:
        v2.i32 = phi (0.i32 block0) (v8 block5);
        v3.i1 = lt v2 2.i32;
        br v3 block2 block6;

    block2:
        v4.i32 = phi (0.i32 block1) (v6 block4);
        v5.i1 = eq v4 v1;
        br v5 block6 block3;

    block3:
        v6.i32 = add v4 1.i32;
        v7.i1 = lt v6 2.i32;
        br v7 block4 block5;

    block4:
        jump block2;

    block5:
        v8.i32 = add v2 1.i32;
        jump block1;

    block6:
        v9.i32 = phi (1.i32 block1) (2.i32 block2);
        call %store v0 v9;
        return;
}

func public %guarded_merge_entry() {
    block0:
        v0.i32 = call %gx;
        v1.i32 = call %load v0;
        v2.i1 = lt v1 10.i32;
        br v2 block1 block2;

    block1:
        v3.i1 = eq v1 0.i32;
        br v3 block3 block4;

    block2:
        v4.i1 = eq v1 20.i32;
        br v4 block3 block4;

    block3:
        v5.i32 = add v1 1.i32;
        jump block5;

    block4:
        v6.i32 = add v1 2.i32;
        jump block5;

    block5:
        v7.i32 = phi (v5 block3) (v6 block4);
        call %store v0 v7;
        return;
}
"#,
        )
        .unwrap();
        let m = &parsed.module;
        let run = |name| {
            let desc = ShaderStageDesc {
                entry: lookup(m, name),
                kind: StageKind::Compute {
                    workgroup_size: [16, 1, 1],
                },
                bindings: vec![
                    StageBinding::new(0, IrType::I32, LogicalAccess::ReadOnly),
                    StageBinding::new(1, IrType::I32, LogicalAccess::WriteOnly),
                ],
                invocation: InvocationAccess::AllowGlobalX {
                    callee: lookup(m, "gx"),
                },
                buffer_ops: BTreeMap::from([
                    (lookup(m, "load"), BufferOp::Load { slot: 0 }),
                    (lookup(m, "store"), BufferOp::Store { slot: 1 }),
                ]),
                fault: FaultContract::None,
                profile: TargetProfile::default(),
            };
            let prog = compile_compute_stage(m, &desc).expect("structured flow compiles");
            let wgsl = prog.wgsl().unwrap().wgsl;
            validate_wgsl_roundtrip(&wgsl);
            assert_spirv_header(&prog.spirv().unwrap().words);
            wgsl
        };
        let _ = run("entry");
        let w_guarded = run("guarded_merge_entry");
        assert!(
            w_guarded.contains("== 4u") && w_guarded.contains("== 5u"),
            "guarded merge selector checks missing:\n{w_guarded}"
        );
        assert_eq!(
            w_guarded.matches("] = ").count(),
            1,
            "guarded merge must emit store once:\n{w_guarded}"
        );
    }

    #[test]
    fn additional_contract_and_cfg_rejections() {
        let parsed = parse_module(
            r#"
target = "shader-unknown-unknown"

declare external %load0(i32) -> i32;
declare external %store0(i32, i32);
declare external %fault(i32);

func private %helper_not_external(v0.i32) -> i32 {
    block0:
        return v0;
}

func public %bad_fixed_load() {
    block0:
        v0.i32 = call %load0 0.i32;
        return;
}

func public %bad_fixed_store() {
    block0:
        call %store0 0.i32 1.i32;
        return;
}

func public %infinite_loop() {
    block0:
        jump block1;
    block1:
        jump block1;
}

func private %loop_entry_below_header(v0.i1) {
    block0:
        br v0 block1 block2;
    block1:
        jump block2;
    block2:
        br v0 block1 block3;
    block3:
        return;
}

func public %calls_loop_entry_below_header() {
    block0:
        call %loop_entry_below_header 1.i1;
        return;
}

func private %escaping_objref(v0.i1) {
    block0:
        jump block1;
    block1:
        v1.objref<[i32; 2]> = obj.alloc [i32; 2];
        v2.[i32; 2] = agg.make [i32; 2] 1.i32 2.i32;
        obj.store v1 v2;
        br v0 block1 block2;
    block2:
        v3.objref<i32> = obj.index v1 0.i32;
        v4.i32 = obj.load v3;
        return;
}

func public %calls_escaping_objref() {
    block0:
        call %escaping_objref 1.i1;
        return;
}

func public %bad_entry_sig(v0.i1) {
    block0:
        return;
}

func private %bad_shift(v0.i1, v1.i1) -> i1 {
    block0:
        v2.i1 = shl v0 v1;
        return v2;
}

func public %calls_bad_shift() {
    block0:
        v0.i1 = call %bad_shift 1.i1 1.i1;
        return;
}

func public %empty_entry() {
    block0:
        return;
}
"#,
        )
        .unwrap();
        let m = &parsed.module;

        // Fixed-slot permission errors.
        let d_bad_load = ShaderStageDesc {
            entry: lookup(m, "bad_fixed_load"),
            kind: StageKind::Compute {
                workgroup_size: [1, 1, 1],
            },
            bindings: vec![StageBinding::new(0, IrType::I32, LogicalAccess::WriteOnly)],
            invocation: InvocationAccess::None,
            buffer_ops: BTreeMap::from([(lookup(m, "load0"), BufferOp::Load { slot: 0 })]),
            fault: FaultContract::None,
            profile: TargetProfile::default(),
        };
        assert_err_contains(compile_compute_stage(m, &d_bad_load), "write-only");

        let d_bad_store = ShaderStageDesc {
            entry: lookup(m, "bad_fixed_store"),
            kind: StageKind::Compute {
                workgroup_size: [1, 1, 1],
            },
            bindings: vec![StageBinding::new(0, IrType::I32, LogicalAccess::ReadOnly)],
            invocation: InvocationAccess::None,
            buffer_ops: BTreeMap::from([(lookup(m, "store0"), BufferOp::Store { slot: 0 })]),
            fault: FaultContract::None,
            profile: TargetProfile::default(),
        };
        assert_err_contains(compile_compute_stage(m, &d_bad_store), "read-only");

        // Entry signature, shift count, infinite loop, loop entry below header, escaping objref.
        for (name, needle) in [
            (
                "bad_entry_sig",
                "compute stage entry must take () and return ()",
            ),
            (
                "calls_bad_shift",
                "shader logical shift requires an i32 count",
            ),
            ("infinite_loop", "has no continuation"),
            ("calls_loop_entry_below_header", "irreducible"),
            ("calls_escaping_objref", "cannot escape a loop scope"),
        ] {
            let desc = ShaderStageDesc {
                entry: lookup(m, name),
                kind: StageKind::Compute {
                    workgroup_size: [1, 1, 1],
                },
                bindings: vec![],
                invocation: InvocationAccess::None,
                buffer_ops: BTreeMap::new(),
                fault: FaultContract::None,
                profile: TargetProfile::default(),
            };
            assert_err_contains(compile_compute_stage(m, &desc), needle);
        }

        // Fault status binding collision with user binding (group 0, binding 0).
        let collision = ShaderStageDesc {
            entry: lookup(m, "empty_entry"),
            kind: StageKind::Compute {
                workgroup_size: [1, 1, 1],
            },
            bindings: vec![StageBinding::new(0, IrType::I32, LogicalAccess::ReadOnly)],
            invocation: InvocationAccess::None,
            buffer_ops: BTreeMap::new(),
            fault: FaultContract::StatusBuffer {
                group: 0,
                binding: 0,
                mode: FaultStatusMode::SingleAtomicWord,
                raise_callee: lookup(m, "fault"),
                unreachable_code: None,
                div_by_zero_code: None,
                invalid_variant_code: None,
            },
            profile: TargetProfile::default(),
        };
        assert_err_contains(
            compile_compute_stage(m, &collision),
            "collides with buffer binding",
        );

        // Workgroup zero dim, dim overflow, invocation total overflow.
        let large_dims = TargetProfile {
            max_workgroup_dims: [u32::MAX; 3],
            ..TargetProfile::default()
        };
        for (wg, profile, needle) in [
            ([0, 1, 1], TargetProfile::default(), "must be positive"),
            ([512, 1, 1], TargetProfile::default(), "exceeds max dims"),
            ([256, 2, 1], TargetProfile::default(), "exceeds limit"),
            ([u32::MAX, 2, 1], large_dims, "exceeds limit"),
        ] {
            let bad_wg = ShaderStageDesc {
                entry: lookup(m, "empty_entry"),
                kind: StageKind::Compute { workgroup_size: wg },
                bindings: vec![],
                invocation: InvocationAccess::None,
                buffer_ops: BTreeMap::new(),
                fault: FaultContract::None,
                profile,
            };
            assert_err_contains(compile_compute_stage(m, &bad_wg), needle);
        }

        // Non-external FuncRef in role position must fail.
        let non_ext = ShaderStageDesc {
            entry: lookup(m, "empty_entry"),
            kind: StageKind::Compute {
                workgroup_size: [1, 1, 1],
            },
            bindings: vec![],
            invocation: InvocationAccess::None,
            buffer_ops: BTreeMap::from([(lookup(m, "helper_not_external"), BufferOp::LenBySlot)]),
            fault: FaultContract::None,
            profile: TargetProfile::default(),
        };
        assert_err_contains(
            compile_compute_stage(m, &non_ext),
            "must be an external declaration",
        );
    }

    #[test]
    fn rejects_recursive_reference_types_without_overflow() {
        for (source, needle) in [
            (
                r#"
target = "shader-unknown-unknown"

type @List = enum {
    #Nil,
    #Cons(i32, objref<@List>),
};

func public %entry() {
    block0:
        v0.objref<@List> = obj.alloc @List;
        return;
}
"#,
                "recursive shader type is unsupported",
            ),
            (
                r#"
target = "shader-unknown-unknown"

type @Node = { i32, objref<@Node> };

func public %entry() {
    block0:
        v0.objref<@Node> = obj.alloc @Node;
        return;
}
"#,
                "recursive shader type is unsupported",
            ),
            (
                r#"
target = "shader-unknown-unknown"

type @Ping = { objref<@Pong> };
type @Pong = { objref<@Ping> };

func public %entry() {
    block0:
        v0.objref<@Ping> = obj.alloc @Ping;
        return;
}
"#,
                "recursive shader type is unsupported",
            ),
        ] {
            let parsed = parse_module(source).unwrap();
            let desc = ShaderStageDesc {
                entry: lookup(&parsed.module, "entry"),
                kind: StageKind::Compute {
                    workgroup_size: [1, 1, 1],
                },
                bindings: vec![],
                invocation: InvocationAccess::None,
                buffer_ops: BTreeMap::new(),
                fault: FaultContract::None,
                profile: TargetProfile::default(),
            };
            assert_err_contains(compile_compute_stage(&parsed.module, &desc), needle);
        }
    }

    #[test]
    fn workgroup_scratch_policy_enforces_absent_and_zero_init_contracts() {
        use spirv::{Decoration, Op, StorageClass};

        const WGSL: &str = r#"
var<workgroup> scratch: array<u32, 4>;
@group(0) @binding(0) var<storage, read_write> out: array<u32, 4>;

@compute @workgroup_size(1, 1, 1)
fn scratch_test() {
    out[0u] = scratch[0u];
}
"#;
        let parse = || naga::front::wgsl::parse_str(WGSL).unwrap();
        let out_var_of = |module: &Module| {
            module
                .global_variables
                .iter()
                .find(|(_, v)| matches!(v.space, AddressSpace::Storage { .. }))
                .map(|(h, _)| h)
                .unwrap()
        };
        let distinct = || {
            let mut module = parse();
            let (scratch_var, orig_ty) = module
                .global_variables
                .iter()
                .find(|(_, v)| v.space == AddressSpace::WorkGroup)
                .map(|(h, v)| (h, v.ty))
                .unwrap();
            let inner = module.types[orig_ty].inner.clone();
            let scratch_ty = module.types.insert(
                naga::Type {
                    name: Some("ScratchArray".into()),
                    inner,
                },
                lower::SPAN,
            );
            module.global_variables[scratch_var].ty = scratch_ty;
            let out_var = out_var_of(&module);
            (module, out_var)
        };
        let binding_for = |out_var| {
            [(
                StageBinding::new(0, IrType::I32, LogicalAccess::ReadWrite),
                out_var,
            )]
        };

        let (mut no_ep, out_var) = distinct();
        no_ep.entry_points.clear();
        assert_err_contains(
            CheckedShaderProgram::from_naga(
                no_ep,
                "scratch_test".into(),
                [1, 1, 1],
                binding_for(out_var),
                None,
                TargetProfile::default(),
                WorkgroupScratchPolicy::ZeroInit,
            ),
            "expected exactly 1 shader entry point",
        );

        let (m_name, out_var) = distinct();
        assert_err_contains(
            CheckedShaderProgram::from_naga(
                m_name,
                "wrong_name".into(),
                [1, 1, 1],
                binding_for(out_var),
                None,
                TargetProfile::default(),
                WorkgroupScratchPolicy::ZeroInit,
            ),
            "does not match metadata",
        );

        let (m_size, out_var) = distinct();
        assert_err_contains(
            CheckedShaderProgram::from_naga(
                m_size,
                "scratch_test".into(),
                [2, 1, 1],
                binding_for(out_var),
                None,
                TargetProfile::default(),
                WorkgroupScratchPolicy::ZeroInit,
            ),
            "does not match metadata",
        );

        let (m_absent, out_var) = distinct();
        assert_err_contains(
            CheckedShaderProgram::from_naga(
                m_absent,
                "scratch_test".into(),
                [1, 1, 1],
                binding_for(out_var),
                None,
                TargetProfile::default(),
                WorkgroupScratchPolicy::Absent,
            ),
            "unexpected workgroup storage in scratch-free shader",
        );

        let (m_zero, out_var) = distinct();
        let zero_prog = CheckedShaderProgram::from_naga(
            m_zero,
            "scratch_test".into(),
            [1, 1, 1],
            binding_for(out_var),
            None,
            TargetProfile::default(),
            WorkgroupScratchPolicy::ZeroInit,
        )
        .unwrap();
        let words = zero_prog.spirv().unwrap().words;
        assert_spirv_header(&words);
        let mut decorated = Vec::new();
        let mut scratch_ptrs = Vec::new();
        for (_, op, ins) in spirv_instructions(&words).unwrap() {
            if op == Op::Decorate as u32 && ins[2] == Decoration::ArrayStride as u32 {
                decorated.push(ins[1]);
            }
            if op == Op::TypePointer as u32 && ins[2] == StorageClass::Workgroup as u32 {
                scratch_ptrs.push(ins[3]);
            }
        }
        assert!(!scratch_ptrs.is_empty());
        assert!(scratch_ptrs.iter().all(|id| !decorated.contains(id)));
        assert_eq!(decorated.len(), 1);
        assert_err_contains(
            zero_prog.nvptx(),
            "NVPTX does not support zero-initialized workgroup scratch",
        );

        let shared_ty_module = parse();
        let out_var = out_var_of(&shared_ty_module);
        let shared_prog = CheckedShaderProgram::from_naga(
            shared_ty_module,
            "scratch_test".into(),
            [1, 1, 1],
            binding_for(out_var),
            None,
            TargetProfile::default(),
            WorkgroupScratchPolicy::WrittenBeforeRead,
        )
        .unwrap();
        assert_err_contains(
            shared_prog.spirv(),
            "shared with a non-workgroup storage type",
        );
    }
}
