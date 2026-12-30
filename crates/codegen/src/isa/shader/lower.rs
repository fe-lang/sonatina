use std::{
    collections::{BTreeMap, HashMap, HashSet},
    num::NonZeroU32,
};

use naga::{
    ArraySize, BinaryOperator, Binding, Block, BuiltIn, Constant, EntryPoint, Expression,
    FastIndexMap, Function, FunctionArgument, FunctionResult, GlobalVariable, Handle, Literal,
    LocalVariable, Module, Scalar, ShaderStage, Span, Statement, StorageAccess, StructMember, Type,
    TypeInner, UnaryOperator, VectorSize,
};
use sonatina_ir::{
    BlockId, ControlFlowGraph, Function as IrFunction, Immediate, InstId, Module as IrModule,
    Type as IrType, ValueId,
    global_variable::{GlobalVariableRef, GvInitializer},
    inst::{
        BinaryInstKind, CastInstKind, InstClassKind, UnaryInstKind,
        arith::{Uaddo, Umulo, Usubo},
        cast::Zext,
        control_flow::{Br, BrTable, Call, Jump, Phi, Return, Unreachable},
        data::{
            AggMake, ConstIndex, ConstLoad, ConstProj, ConstRef, EnumAssertVariant, EnumExtract,
            EnumIsVariant, EnumMake, ExtractValue, ObjAlloc, ObjIndex, ObjLoad, ObjProj, ObjStore,
        },
        logic::Select,
    },
    module::{FuncRef, ModuleCtx},
    types::CompoundType,
};
use sonatina_triple::Architecture;
use sonatina_verifier::{VerificationLevel, VerifierConfig, verify_module};

use super::{
    BufferOp, CheckedShaderProgram, FaultContract, FaultStatusMode, InvocationAccess,
    ShaderStageDesc, StageBinding, StageKind, TargetProfile, WorkgroupScratchPolicy, binding_key,
};
use crate::{
    domtree::DomTree,
    loop_analysis::{Loop, LoopTree},
    transform::aggregate::shape::const_u32,
};

pub(super) const SPAN: Span = Span::UNDEFINED;

#[derive(Clone, Copy)]
struct ActiveFault {
    binding: (u32, u32),
    mode: FaultStatusMode,
    raise_callee: FuncRef,
    unreachable_code: Option<NonZeroU32>,
    div_by_zero_code: Option<NonZeroU32>,
    invalid_variant_code: Option<NonZeroU32>,
}

#[derive(Clone, Copy)]
enum BufferOpKind {
    Len,
    Load,
    Store,
}

struct BufferCall {
    slot: u32,
    kind: BufferOpKind,
    index: Option<ValueId>,
    value: Option<ValueId>,
}

impl BufferOp {
    fn check_signature(
        self,
        ctx: &ModuleCtx,
        callee: FuncRef,
        bindings: &BTreeMap<u32, StageBinding>,
    ) -> Result<(), String> {
        let sig = ctx.get_sig(callee).ok_or("missing buffer op signature")?;
        let ok = match self {
            Self::LenBySlot => sig.args() == [IrType::I32] && sig.ret_tys() == [IrType::I32],
            Self::LoadBySlot { elem_ty } => {
                sig.args() == [IrType::I32, IrType::I32] && sig.ret_tys() == [elem_ty]
            }
            Self::StoreBySlot { elem_ty } => {
                sig.args() == [IrType::I32, IrType::I32, elem_ty] && sig.ret_tys().is_empty()
            }
            Self::Len { slot } => {
                bindings
                    .get(&slot)
                    .ok_or_else(|| format!("undeclared buffer slot {slot}"))?;
                sig.args().is_empty() && sig.ret_tys() == [IrType::I32]
            }
            Self::Load { slot } => {
                let b = bindings
                    .get(&slot)
                    .ok_or_else(|| format!("undeclared buffer slot {slot}"))?;
                sig.args() == [IrType::I32] && sig.ret_tys() == [b.elem_ty]
            }
            Self::Store { slot } => {
                let b = bindings
                    .get(&slot)
                    .ok_or_else(|| format!("undeclared buffer slot {slot}"))?;
                sig.args() == [IrType::I32, b.elem_ty] && sig.ret_tys().is_empty()
            }
        };
        if !ok {
            return Err(format!(
                "buffer op `{}` signature does not match {self:?}",
                sig.name()
            ));
        }
        Ok(())
    }

    fn decode(
        self,
        body: &IrFunction,
        call: &Call,
        bindings: &BTreeMap<u32, StageBinding>,
    ) -> Result<BufferCall, String> {
        let const_slot = |idx: usize| {
            call.args()
                .get(idx)
                .and_then(|&v| const_u32(&body.dfg, v))
                .ok_or_else(|| "buffer slot argument must be constant".to_string())
        };
        let (slot, expected_ty, index, value) = match self {
            Self::LenBySlot => (const_slot(0)?, None, None, None),
            Self::LoadBySlot { elem_ty } => {
                (const_slot(0)?, Some(elem_ty), Some(call.args()[1]), None)
            }
            Self::StoreBySlot { elem_ty } => (
                const_slot(0)?,
                Some(elem_ty),
                Some(call.args()[1]),
                Some(call.args()[2]),
            ),
            Self::Len { slot } => (slot, None, None, None),
            Self::Load { slot } => (slot, None, Some(call.args()[0]), None),
            Self::Store { slot } => (slot, None, Some(call.args()[0]), Some(call.args()[1])),
        };
        let binding = bindings
            .get(&slot)
            .ok_or_else(|| format!("undeclared shader buffer slot {slot}"))?;
        if let Some(ty) = expected_ty
            && binding.elem_ty != ty
        {
            return Err(format!(
                "buffer type mismatch on slot {slot}: expected {:?}, got {ty:?}",
                binding.elem_ty
            ));
        }
        let kind = match self {
            Self::LenBySlot | Self::Len { .. } => BufferOpKind::Len,
            Self::LoadBySlot { .. } | Self::Load { .. } => {
                if !binding.logical.allows_read() {
                    return Err(format!(
                        "cannot read from write-only shader binding slot {slot}"
                    ));
                }
                BufferOpKind::Load
            }
            Self::StoreBySlot { .. } | Self::Store { .. } => {
                if !binding.logical.allows_write() {
                    return Err(format!(
                        "cannot write to read-only shader binding slot {slot}"
                    ));
                }
                BufferOpKind::Store
            }
        };
        Ok(BufferCall {
            slot,
            kind,
            index,
            value,
        })
    }
}

#[derive(Clone, Copy)]
struct LayoutedType {
    ty: Handle<Type>,
    span: u32,
    storage_ok: bool,
}

struct EnumLayout {
    handle: Handle<Type>,
    slots: Vec<std::ops::Range<usize>>,
    payloads: Vec<Handle<Type>>,
}

struct ShaderTypes {
    word: Handle<Type>,
    boolean: Handle<Type>,
    atomic_word: Option<Handle<Type>>,
    status_pointer: Option<Handle<Type>>,
    cache: HashMap<IrType, LayoutedType>,
    visiting: HashSet<IrType>,
    enums: HashMap<IrType, EnumLayout>,
    constants: HashMap<GlobalVariableRef, Handle<Constant>>,
}

impl ShaderTypes {
    fn new(module: &mut Module) -> Self {
        let mut insert_scalar = |scalar| {
            module.types.insert(
                Type {
                    name: None,
                    inner: TypeInner::Scalar(scalar),
                },
                SPAN,
            )
        };
        Self {
            word: insert_scalar(Scalar::U32),
            boolean: insert_scalar(Scalar::BOOL),
            atomic_word: None,
            status_pointer: None,
            cache: HashMap::new(),
            visiting: HashSet::new(),
            enums: HashMap::new(),
            constants: HashMap::new(),
        }
    }

    fn get(&self, ty: IrType) -> Option<Handle<Type>> {
        match ty {
            IrType::I32 => Some(self.word),
            IrType::I1 => Some(self.boolean),
            _ => self.cache.get(&ty).map(|l| l.ty),
        }
    }

    fn atomic_word(&mut self, module: &mut Module) -> Handle<Type> {
        *self.atomic_word.get_or_insert_with(|| {
            module.types.insert(
                Type {
                    name: None,
                    inner: TypeInner::Atomic(Scalar::U32),
                },
                SPAN,
            )
        })
    }

    fn status_pointer(&mut self, module: &mut Module) -> Handle<Type> {
        let word = self.word;
        *self.status_pointer.get_or_insert_with(|| {
            module.types.insert(
                Type {
                    name: None,
                    inner: TypeInner::Pointer {
                        base: word,
                        space: naga::AddressSpace::Function,
                    },
                },
                SPAN,
            )
        })
    }

    fn intern(
        &mut self,
        ctx: &ModuleCtx,
        module: &mut Module,
        ty: IrType,
    ) -> Result<LayoutedType, String> {
        if ty == IrType::I32 {
            return Ok(LayoutedType {
                ty: self.word,
                span: 4,
                storage_ok: true,
            });
        }
        if ty == IrType::I1 {
            return Ok(LayoutedType {
                ty: self.boolean,
                span: 0,
                storage_ok: false,
            });
        }
        if let Some(&cached) = self.cache.get(&ty) {
            return Ok(cached);
        }
        if !self.visiting.insert(ty) {
            return Err(format!("recursive shader type is unsupported: {ty:?}"));
        }

        let result = self.intern_uncached(ctx, module, ty);
        self.visiting.remove(&ty);
        let layout = result?;
        self.cache.insert(ty, layout);
        Ok(layout)
    }

    fn intern_uncached(
        &mut self,
        ctx: &ModuleCtx,
        module: &mut Module,
        ty: IrType,
    ) -> Result<LayoutedType, String> {
        let layout = match ty.resolve_compound(ctx) {
            Some(CompoundType::ConstRef(target) | CompoundType::ObjRef(target)) => {
                let inner = self.intern(ctx, module, target)?;
                LayoutedType {
                    storage_ok: false,
                    ..inner
                }
            }
            Some(CompoundType::Array { elem, len }) => {
                let count = u32::try_from(len)
                    .ok()
                    .and_then(NonZeroU32::new)
                    .ok_or("shader array length must fit a positive u32")?;
                let elem_l = self.intern(ctx, module, elem)?;
                if elem_l.span == 0 {
                    return Err(format!("unsupported shader array element type: {elem:?}"));
                }
                let span = elem_l
                    .span
                    .checked_mul(count.get())
                    .ok_or("shader array exceeds layout size")?;
                let handle = module.types.insert(
                    Type {
                        name: None,
                        inner: TypeInner::Array {
                            base: elem_l.ty,
                            size: ArraySize::Constant(count),
                            stride: elem_l.span,
                        },
                    },
                    SPAN,
                );
                LayoutedType {
                    ty: handle,
                    span,
                    storage_ok: elem_l.storage_ok,
                }
            }
            Some(CompoundType::Struct(record)) if !record.packed && !record.fields.is_empty() => {
                let mut members = Vec::with_capacity(record.fields.len());
                let mut span = 0u32;
                let mut storage_ok = true;
                for (index, field) in record.fields.iter().copied().enumerate() {
                    let field_l = self.intern(ctx, module, field)?;
                    if field_l.span == 0 {
                        return Err(format!("unsupported shader record field type: {field:?}"));
                    }
                    members.push(StructMember {
                        name: Some(format!("field_{index}")),
                        ty: field_l.ty,
                        binding: None,
                        offset: span,
                    });
                    span = span
                        .checked_add(field_l.span)
                        .ok_or("shader record exceeds layout size")?;
                    storage_ok &= field_l.storage_ok;
                }
                let handle = module.types.insert(
                    Type {
                        name: Some(record.name),
                        inner: TypeInner::Struct { span, members },
                    },
                    SPAN,
                );
                LayoutedType {
                    ty: handle,
                    span,
                    storage_ok,
                }
            }
            Some(CompoundType::Struct(data)) => {
                return Err(format!(
                    "shader cannot represent empty or packed record @{}",
                    data.name
                ));
            }
            Some(CompoundType::Enum(data)) => {
                let mut members = vec![StructMember {
                    name: Some("tag".into()),
                    ty: self.word,
                    binding: None,
                    offset: 0,
                }];
                let mut span = 4u32;
                let mut slots = Vec::new();
                let mut payloads = Vec::new();
                for (i, v) in data.variants.iter().enumerate() {
                    let start = payloads.len();
                    for (j, &field) in v.fields.iter().enumerate() {
                        let field_l = self.intern(ctx, module, field)?;
                        if field_l.span == 0 {
                            return Err(format!("unsupported shader enum field type: {field:?}"));
                        }
                        members.push(StructMember {
                            name: Some(format!("variant_{i}_{j}")),
                            ty: field_l.ty,
                            binding: None,
                            offset: span,
                        });
                        payloads.push(field_l.ty);
                        span = span
                            .checked_add(field_l.span)
                            .ok_or("enum payload exceeds shader layout")?;
                    }
                    slots.push(start..payloads.len());
                }
                let handle = module.types.insert(
                    Type {
                        name: Some(data.name),
                        inner: TypeInner::Struct { span, members },
                    },
                    SPAN,
                );
                self.enums.insert(
                    ty,
                    EnumLayout {
                        handle,
                        slots,
                        payloads,
                    },
                );
                LayoutedType {
                    ty: handle,
                    span,
                    storage_ok: false,
                }
            }
            _ => return Err(format!("unsupported shader value type: {ty:?}")),
        };
        Ok(layout)
    }

    fn intern_storage(
        &mut self,
        ctx: &ModuleCtx,
        module: &mut Module,
        ty: IrType,
    ) -> Result<LayoutedType, String> {
        let layout = self.intern(ctx, module, ty)?;
        if !layout.storage_ok || layout.span == 0 {
            return Err(format!("unsupported shader storage element type: {ty:?}"));
        }
        Ok(layout)
    }

    fn intern_constant(
        &mut self,
        ctx: &ModuleCtx,
        module: &mut Module,
        reference: GlobalVariableRef,
    ) -> Result<(), String> {
        if self.constants.contains_key(&reference) {
            return Ok(());
        }
        let global = ctx
            .with_gv_store(|store| store.get(reference).cloned())
            .ok_or("missing shader constant")?;
        let Some(initializer) = global.initializer.filter(|_| global.is_const) else {
            return Err("shader constant reference requires an immutable initializer".into());
        };
        let layout = self.intern(ctx, module, global.ty)?;
        let init = constant_initializer(module, layout.ty, initializer)?;
        let handle = module.constants.append(
            Constant {
                name: Some(global.symbol),
                ty: layout.ty,
                init,
            },
            SPAN,
        );
        self.constants.insert(reference, handle);
        Ok(())
    }
}

fn constant_initializer(
    module: &mut Module,
    ty: Handle<Type>,
    initializer: GvInitializer,
) -> Result<Handle<Expression>, String> {
    let expr = match initializer {
        GvInitializer::Immediate(Immediate::I1(bit)) => Expression::Literal(Literal::Bool(bit)),
        GvInitializer::Immediate(Immediate::I32(bits)) => {
            Expression::Literal(Literal::U32(bits as u32))
        }
        GvInitializer::Array(items) => {
            let TypeInner::Array { base, size, .. } = module.types[ty].inner else {
                return Err("shader constant array needs a fixed array type".into());
            };
            let ArraySize::Constant(expected) = size else {
                return Err("shader constant array has no constant length".into());
            };
            if items.len() != expected.get() as usize {
                return Err("shader constant array has the wrong length".into());
            }
            let components = items
                .into_iter()
                .map(|item| constant_initializer(module, base, item))
                .collect::<Result<_, String>>()?;
            Expression::Compose { ty, components }
        }
        GvInitializer::Struct(items) => {
            let members = match &module.types[ty].inner {
                TypeInner::Struct { members, .. } => members.clone(),
                _ => return Err("shader constant record needs a record type".into()),
            };
            if items.len() != members.len() {
                return Err("shader constant record has the wrong field count".into());
            }
            let components = members
                .into_iter()
                .zip(items)
                .map(|(member, item)| constant_initializer(module, member.ty, item))
                .collect::<Result<_, String>>()?;
            Expression::Compose { ty, components }
        }
        _ => return Err("shader constant must contain i1, i32 or record values".into()),
    };
    Ok(module.global_expressions.append(expr, SPAN))
}

struct FuncAnalysis {
    entry: BlockId,
    blocks: Vec<BlockId>,
    flow: ForwardFlow,
    escaping: HashSet<ValueId>,
    callees: Vec<FuncRef>,
    uses_gx: bool,
    may_fault: bool,
}

struct AdmittedStage<'a> {
    buffer_ops: &'a BTreeMap<FuncRef, BufferOp>,
    bindings_by_slot: BTreeMap<u32, StageBinding>,
    binding_vars: BTreeMap<u32, Handle<GlobalVariable>>,
    global_x_callee: Option<FuncRef>,
    fault: Option<ActiveFault>,
    status_var: Option<Handle<GlobalVariable>>,
    uses_global_x: HashSet<FuncRef>,
    may_fault: HashSet<FuncRef>,
    analyses: HashMap<FuncRef, FuncAnalysis>,
    module: Module,
    types: ShaderTypes,
}

fn verify_shader_source(source: &IrModule) -> Result<(), String> {
    if source.ctx.triple.architecture != Architecture::Shader {
        return Err("shader compilation requires target `shader-unknown-unknown`".into());
    }
    let ir_report = verify_module(source, &VerifierConfig::for_level(VerificationLevel::Full));
    if ir_report.has_errors() {
        return Err(format!("invalid shader input IR: {ir_report}"));
    }
    Ok(())
}

fn ensure_external_decl(source: &IrModule, callee: FuncRef, role: &str) -> Result<(), String> {
    let sig = source
        .ctx
        .get_sig(callee)
        .ok_or_else(|| format!("missing {role} signature"))?;
    let has_body = source
        .func_store
        .try_view(callee, |b| b.layout.entry_block().is_some())
        .unwrap_or(false);
    if !sig.linkage().is_external() || has_body {
        return Err(format!(
            "{role} `{}` must be an external declaration",
            sig.name()
        ));
    }
    Ok(())
}

fn is_nonzero_i32_const(body: &IrFunction, value: ValueId) -> bool {
    matches!(body.dfg.value_imm(value), Some(Immediate::I32(bits)) if bits != 0)
}

impl<'a> AdmittedStage<'a> {
    fn admit(source: &IrModule, desc: &'a ShaderStageDesc) -> Result<Self, String> {
        verify_shader_source(source)?;

        let StageKind::Compute { workgroup_size } = desc.kind;
        validate_workgroup_size(&desc.profile, workgroup_size)?;

        let mut module = Module::default();
        let mut types = ShaderTypes::new(&mut module);
        let mut bindings_by_slot = BTreeMap::new();
        let mut seen_res = HashSet::new();
        let mut binding_vars = BTreeMap::new();
        for &b in &desc.bindings {
            if bindings_by_slot.insert(b.slot, b).is_some() {
                return Err(format!("duplicate shader binding slot {}", b.slot));
            }
            if !seen_res.insert((b.group, b.binding)) {
                return Err(format!(
                    "duplicate shader resource binding ({}, {})",
                    b.group, b.binding
                ));
            }
            let layout = types.intern_storage(&source.ctx, &mut module, b.elem_ty)?;
            let array_ty = module.types.insert(
                Type {
                    name: None,
                    inner: TypeInner::Array {
                        base: layout.ty,
                        size: ArraySize::Dynamic,
                        stride: layout.span,
                    },
                },
                SPAN,
            );
            let var = module.global_variables.append(
                GlobalVariable {
                    name: Some(format!("buf_{}", b.slot)),
                    binding: Some(binding_key(b.group, b.binding)),
                    ty: array_ty,
                    space: naga::AddressSpace::Storage {
                        access: b.logical.wire_storage_access(),
                    },
                    init: None,
                    memory_decorations: Default::default(),
                },
                SPAN,
            );
            binding_vars.insert(b.slot, var);
        }

        let global_x_callee = match desc.invocation {
            InvocationAccess::None => None,
            InvocationAccess::AllowGlobalX { callee } => {
                ensure_external_decl(source, callee, "global_x callee")?;
                let sig = source.ctx.get_sig(callee).unwrap();
                if !sig.args().is_empty() || sig.ret_tys() != [IrType::I32] {
                    return Err("global_x callee must have signature () -> i32".into());
                }
                Some(callee)
            }
        };

        let fault = match desc.fault {
            FaultContract::None => None,
            FaultContract::StatusBuffer {
                group,
                binding,
                mode,
                raise_callee,
                unreachable_code,
                div_by_zero_code,
                invalid_variant_code,
            } => {
                if seen_res.contains(&(group, binding)) {
                    return Err(format!(
                        "fault status binding ({group}, {binding}) collides with buffer binding"
                    ));
                }
                ensure_external_decl(source, raise_callee, "fault raise_callee")?;
                let sig = source.ctx.get_sig(raise_callee).unwrap();
                if sig.args() != [IrType::I32] || !sig.ret_tys().is_empty() {
                    return Err("fault raise_callee must have signature (i32) -> ()".into());
                }
                Some(ActiveFault {
                    binding: (group, binding),
                    mode,
                    raise_callee,
                    unreachable_code,
                    div_by_zero_code,
                    invalid_variant_code,
                })
            }
        };

        for (&f, &op) in &desc.buffer_ops {
            if f == desc.entry
                || Some(f) == global_x_callee
                || fault.is_some_and(|fc| fc.raise_callee == f)
            {
                return Err("FuncRef assigned conflicting shader role".into());
            }
            ensure_external_decl(source, f, "buffer op")?;
            if let BufferOp::LoadBySlot { elem_ty } | BufferOp::StoreBySlot { elem_ty } = op {
                types.intern_storage(&source.ctx, &mut module, elem_ty)?;
            }
            op.check_signature(&source.ctx, f, &bindings_by_slot)?;
        }

        let entry_sig = source
            .ctx
            .get_sig(desc.entry)
            .ok_or("missing entry signature")?;
        if !entry_sig.args().is_empty() || !entry_sig.ret_tys().is_empty() {
            return Err("compute stage entry must take () and return ()".into());
        }

        let mut stage = Self {
            buffer_ops: &desc.buffer_ops,
            bindings_by_slot,
            binding_vars,
            global_x_callee,
            fault,
            status_var: None,
            uses_global_x: HashSet::new(),
            may_fault: HashSet::new(),
            analyses: HashMap::new(),
            module,
            types,
        };

        let mut active = HashSet::new();
        stage.admit_func(source, desc.entry, &mut active)?;

        let entry_faults = stage.may_fault.contains(&desc.entry);
        let total_storage = desc.bindings.len() + usize::from(entry_faults);
        if total_storage > desc.profile.max_storage_buffers {
            return Err(format!(
                "stage uses {total_storage} storage buffers, profile limit is {}",
                desc.profile.max_storage_buffers
            ));
        }

        if entry_faults {
            let fc = stage.fault.expect("entry_faults implies ActiveFault");
            let ty = match fc.mode {
                FaultStatusMode::SingleAtomicWord => {
                    let atomic_ty = stage.types.atomic_word(&mut stage.module);
                    stage.module.types.insert(
                        Type {
                            name: Some("FaultStatus".into()),
                            inner: TypeInner::Struct {
                                span: 4,
                                members: vec![StructMember {
                                    name: Some("code".into()),
                                    ty: atomic_ty,
                                    binding: None,
                                    offset: 0,
                                }],
                            },
                        },
                        SPAN,
                    )
                }
                FaultStatusMode::PerInvocationArray => stage.module.types.insert(
                    Type {
                        name: None,
                        inner: TypeInner::Array {
                            base: stage.types.word,
                            size: ArraySize::Dynamic,
                            stride: 4,
                        },
                    },
                    SPAN,
                ),
            };
            stage.status_var = Some(stage.module.global_variables.append(
                GlobalVariable {
                    name: Some("fault_status".into()),
                    binding: Some(binding_key(fc.binding.0, fc.binding.1)),
                    ty,
                    space: naga::AddressSpace::Storage {
                        access: StorageAccess::LOAD | StorageAccess::STORE,
                    },
                    init: None,
                    memory_decorations: Default::default(),
                },
                SPAN,
            ));
        }

        Ok(stage)
    }

    fn admit_func(
        &mut self,
        source: &IrModule,
        id: FuncRef,
        active: &mut HashSet<FuncRef>,
    ) -> Result<(), String> {
        if active.contains(&id) {
            return Err("recursive calls are unsupported in a shader stage".into());
        }
        if self.analyses.contains_key(&id) {
            return Ok(());
        }
        active.insert(id);

        let sig = source.ctx.get_sig(id).ok_or("missing function signature")?;
        if sig.ret_tys().len() > 1 {
            return Err(format!(
                "shader function `{}` requires at most one result",
                sig.name()
            ));
        }
        for &ret_ty in sig.ret_tys() {
            if ret_ty.is_obj_ref(&source.ctx) {
                return Err("shader functions cannot return mutable object references".into());
            }
            self.types.intern(&source.ctx, &mut self.module, ret_ty)?;
        }

        let Some(res) = source.func_store.try_view(id, |body| {
            let entry = body
                .layout
                .entry_block()
                .ok_or("shader function has no entry block")?;
            let mut cfg = ControlFlowGraph::new();
            cfg.compute(body);
            let mut dom = DomTree::new();
            dom.compute(&cfg);
            let blocks = reachable_blocks(&cfg, entry);
            let flow = ForwardFlow::new(body, &cfg, &dom)?;
            check_frozen_joins(body, &blocks, &flow.loops)?;

            for (index, &arg_val) in body.arg_values.iter().enumerate() {
                let ty = body.dfg.value_ty(arg_val);
                self.types.intern(&source.ctx, &mut self.module, ty)?;
                if ty.is_obj_ref(&source.ctx)
                    && (!sig.is_nocapture_arg(index)
                        || !(sig.is_readonly_arg(index) || body.is_noalias_arg(arg_val)))
                {
                    return Err(
                        "shader object arguments require nocapture with readonly or noalias".into(),
                    );
                }
            }

            let escaping = flow.loops.escaping_values(body, &blocks);
            let mut callees = Vec::new();
            let mut uses_gx = false;
            let mut faults = false;
            let raise_callee = self.fault.map(|f| f.raise_callee);

            for &block in &blocks {
                let insts: Vec<_> = body.layout.iter_inst(block).collect();
                let Some(&term) = insts.last() else {
                    return Err("empty shader block".into());
                };
                let ends_unreach = body.dfg.downcast::<&Unreachable>(term).is_some();
                if ends_unreach {
                    faults = true;
                }

                for (pos, &inst_id) in insts.iter().enumerate() {
                    if let Some(reference) = body.dfg.downcast::<&ConstRef>(inst_id) {
                        self.types.intern_constant(
                            &source.ctx,
                            &mut self.module,
                            reference.global().gv(),
                        )?;
                    }
                    for &val in body.dfg.inst_results(inst_id) {
                        let ty = body.dfg.value_ty(val);
                        self.types.intern(&source.ctx, &mut self.module, ty)?;
                        if escaping.contains(&val) && ty.is_obj_ref(&source.ctx) {
                            return Err(
                                "shader object reference cannot escape a loop scope".into(),
                            );
                        }
                        if ty.is_obj_ref(&source.ctx) {
                            let is_alloc = body.dfg.downcast::<&ObjAlloc>(inst_id).is_some();
                            if is_alloc
                                && block != entry
                                && initial_store(body, inst_id, val).is_none()
                                && !dominating_initialization(body, val, &dom)
                            {
                                return Err(
                                    "non-entry shader allocation needs a whole-object store before use"
                                        .into(),
                                );
                            }
                            if !(is_alloc
                                || body.dfg.is_phi(inst_id)
                                || body.dfg.downcast::<&ObjIndex>(inst_id).is_some()
                                || body.dfg.downcast::<&ObjProj>(inst_id).is_some())
                            {
                                return Err(
                                    "shader object references require local alloc, projection or immutable join"
                                        .into(),
                                );
                            }
                        }
                    }

                    if let Some(call) = body.dfg.downcast::<&Call>(inst_id) {
                        let callee = *call.callee();
                        if Some(callee) == self.global_x_callee {
                            uses_gx = true;
                            continue;
                        }
                        if Some(callee) == raise_callee {
                            if let Some(Immediate::I32(0)) = body.dfg.value_imm(call.args()[0]) {
                                return Err("shader fault code must be nonzero".into());
                            }
                            if pos + 2 != insts.len() || !ends_unreach {
                                return Err(
                                    "fault raise_callee must immediately precede unreachable terminator"
                                        .into(),
                                );
                            }
                            faults = true;
                            continue;
                        }
                        if let Some(&op) = self.buffer_ops.get(&callee) {
                            op.decode(body, call, &self.bindings_by_slot)?;
                            continue;
                        }
                        let callee_sig =
                            source.ctx.get_sig(callee).ok_or("missing shader callee")?;
                        let has_body = source
                            .func_store
                            .try_view(callee, |b| b.layout.entry_block().is_some())
                            .unwrap_or(false);
                        if callee_sig.linkage().is_external() || !has_body {
                            return Err(format!(
                                "unsupported external shader call `%{}`",
                                callee_sig.name()
                            ));
                        }
                        let mut borrows = HashMap::new();
                        for (index, &val) in call.args().iter().enumerate() {
                            if body.dfg.value_ty(val).is_obj_ref(&source.ctx) {
                                if body
                                    .dfg
                                    .value_inst(val)
                                    .and_then(|d| body.dfg.downcast::<&ObjAlloc>(d))
                                    .is_none()
                                {
                                    return Err(
                                        "shader borrow requires a whole local allocation".into(),
                                    );
                                }
                                let writes = !callee_sig.is_readonly_arg(index);
                                if let Some(prev) = borrows.insert(val, writes)
                                    && (writes || prev)
                                {
                                    return Err(
                                        "mutable shader borrow aliases another argument".into(),
                                    );
                                }
                            }
                        }
                        callees.push(callee);
                        continue;
                    }

                    if inst_id == term {
                        if ends_unreach {
                            let prev_raise = insts
                                .iter()
                                .rev()
                                .nth(1)
                                .and_then(|&x| body.dfg.downcast::<&Call>(x))
                                .is_some_and(|c| Some(*c.callee()) == raise_callee);
                            if !prev_raise
                                && self.fault.and_then(|f| f.unreachable_code).is_none()
                            {
                                return Err(
                                    "unguarded unreachable requires FaultContract::unreachable_code"
                                        .into(),
                                );
                            }
                        } else if !(body.dfg.downcast::<&Return>(inst_id).is_some()
                            || body.dfg.downcast::<&Jump>(inst_id).is_some()
                            || body.dfg.downcast::<&Br>(inst_id).is_some()
                            || body.dfg.downcast::<&BrTable>(inst_id).is_some())
                        {
                            return Err(format!(
                                "unsupported shader terminator: {}",
                                body.dfg.inst(inst_id).as_text()
                            ));
                        }
                        if let Some(table) = body.dfg.downcast::<&BrTable>(inst_id)
                            && table.default().is_none()
                        {
                            return Err("shader branch table requires a default arm".into());
                        }
                        continue;
                    }

                    match body.dfg.inst(inst_id).kind() {
                        InstClassKind::Binary(BinaryInstKind::Udiv | BinaryInstKind::Umod) => {
                            let vals = body.dfg.inst(inst_id).collect_values();
                            if !vals
                                .get(1)
                                .is_some_and(|&rhs| is_nonzero_i32_const(body, rhs))
                            {
                                if self.fault.and_then(|f| f.div_by_zero_code).is_none() {
                                    return Err(
                                        "dynamic unsigned division requires FaultContract::div_by_zero_code"
                                            .into(),
                                    );
                                }
                                faults = true;
                            }
                        }
                        InstClassKind::Binary(BinaryInstKind::Shl | BinaryInstKind::Shr) => {
                            let vals = body.dfg.inst(inst_id).collect_values();
                            if vals.first().is_some_and(|&amount| {
                                const_u32(&body.dfg, amount).is_none()
                                    && body.dfg.value_ty(amount) != IrType::I32
                            }) {
                                return Err("shader logical shift requires an i32 count".into());
                            }
                        }
                        _ if body.dfg.downcast::<&EnumAssertVariant>(inst_id).is_some()
                            || body.dfg.downcast::<&EnumExtract>(inst_id).is_some() =>
                        {
                            if self.fault.and_then(|f| f.invalid_variant_code).is_none() {
                                return Err(
                                    "checked enum access requires FaultContract::invalid_variant_code"
                                        .into(),
                                );
                            }
                            faults = true;
                        }
                        k if is_admitted_non_call_inst(body, inst_id, k) => {}
                        _ => {
                            return Err(format!(
                                "unsupported shader instruction: {}",
                                body.dfg.inst(inst_id).as_text()
                            ));
                        }
                    }
                }
            }

            Ok::<_, String>(FuncAnalysis {
                entry,
                blocks,
                flow,
                escaping,
                callees,
                uses_gx,
                may_fault: faults,
            })
        }) else {
            return Err("shader function has no body".into());
        };
        let analysis = res?;
        let mut uses_gx = analysis.uses_gx;
        let mut faults = analysis.may_fault;
        for &callee in &analysis.callees {
            self.admit_func(source, callee, active)?;
            uses_gx |= self.uses_global_x.contains(&callee);
            faults |= self.may_fault.contains(&callee);
        }
        if uses_gx {
            self.uses_global_x.insert(id);
        }
        if faults {
            self.may_fault.insert(id);
        }
        self.analyses.insert(id, analysis);
        active.remove(&id);
        Ok(())
    }
}

fn is_admitted_non_call_inst(body: &IrFunction, id: InstId, kind: InstClassKind) -> bool {
    match kind {
        InstClassKind::Binary(
            BinaryInstKind::Eq
            | BinaryInstKind::Ne
            | BinaryInstKind::Lt
            | BinaryInstKind::Le
            | BinaryInstKind::Gt
            | BinaryInstKind::Ge
            | BinaryInstKind::Add
            | BinaryInstKind::Sub
            | BinaryInstKind::Mul
            | BinaryInstKind::Udiv
            | BinaryInstKind::Umod
            | BinaryInstKind::And
            | BinaryInstKind::Or
            | BinaryInstKind::Xor
            | BinaryInstKind::Shl
            | BinaryInstKind::Shr
            | BinaryInstKind::Uaddo
            | BinaryInstKind::Usubo
            | BinaryInstKind::Umulo,
        )
        | InstClassKind::Unary(UnaryInstKind::Not | UnaryInstKind::IsZero) => true,
        InstClassKind::Cast(CastInstKind::Zext) => body
            .dfg
            .downcast::<&Zext>(id)
            .is_some_and(|z| body.dfg.value_ty(*z.from()) == IrType::I1 && *z.ty() == IrType::I32),
        InstClassKind::Phi => true,
        InstClassKind::Opaque => {
            body.dfg.downcast::<&Select>(id).is_some()
                || body.dfg.downcast::<&ObjAlloc>(id).is_some()
                || body.dfg.downcast::<&ObjStore>(id).is_some()
                || body.dfg.downcast::<&ObjLoad>(id).is_some()
                || body.dfg.downcast::<&ObjIndex>(id).is_some()
                || body.dfg.downcast::<&ObjProj>(id).is_some()
                || body.dfg.downcast::<&ConstRef>(id).is_some()
                || body.dfg.downcast::<&ConstLoad>(id).is_some()
                || body.dfg.downcast::<&ConstIndex>(id).is_some()
                || body.dfg.downcast::<&ConstProj>(id).is_some()
                || body.dfg.downcast::<&EnumMake>(id).is_some()
                || body.dfg.downcast::<&EnumIsVariant>(id).is_some()
                || body.dfg.downcast::<&AggMake>(id).is_some()
                || body.dfg.downcast::<&ExtractValue>(id).is_some()
        }
        _ => false,
    }
}

pub(super) fn compile_compute_stage(
    source: &IrModule,
    desc: &ShaderStageDesc,
) -> Result<CheckedShaderProgram, String> {
    let mut stage = AdmittedStage::admit(source, desc)?;
    let mut lowered = HashMap::new();
    let entry_body = lower_function(source, desc.entry, &mut stage, &mut lowered)?;

    let StageKind::Compute { workgroup_size } = desc.kind;
    let entry_name = source
        .ctx
        .func_sig(desc.entry, |sig| sig.name().to_string());
    let fault_info = stage
        .status_var
        .map(|v| (v, stage.fault.expect("active fault").mode));
    append_compute_entry(
        &mut stage.module,
        &mut stage.types,
        entry_body,
        entry_name.clone(),
        workgroup_size,
        stage.uses_global_x.contains(&desc.entry),
        fault_info,
    );

    let bindings = stage
        .bindings_by_slot
        .iter()
        .map(|(&slot, &b)| (b, stage.binding_vars[&slot]))
        .collect::<Vec<_>>();
    let fault_status = fault_info.map(|(var, mode)| {
        let (group, binding) = stage.fault.expect("active fault").binding;
        (group, binding, mode, var)
    });

    CheckedShaderProgram::from_naga(
        stage.module,
        entry_name,
        workgroup_size,
        bindings,
        fault_status,
        desc.profile,
        WorkgroupScratchPolicy::Absent,
    )
}

pub(super) type LoweredHelpers = (Module, Handle<Type>, Vec<Handle<Function>>);

pub(super) fn lower_pure_helpers(
    source: &IrModule,
    roots: &[FuncRef],
) -> Result<LoweredHelpers, String> {
    verify_shader_source(source)?;
    let empty_ops = BTreeMap::new();
    let mut module = Module::default();
    let types = ShaderTypes::new(&mut module);
    let mut stage = AdmittedStage {
        buffer_ops: &empty_ops,
        bindings_by_slot: BTreeMap::new(),
        binding_vars: BTreeMap::new(),
        global_x_callee: None,
        fault: None,
        status_var: None,
        uses_global_x: HashSet::new(),
        may_fault: HashSet::new(),
        analyses: HashMap::new(),
        module,
        types,
    };
    let mut active = HashSet::new();
    for &id in roots {
        stage.admit_func(source, id, &mut active)?;
        if stage.may_fault.contains(&id) || stage.uses_global_x.contains(&id) {
            return Err("pure shader helper must not fault or read invocation coordinates".into());
        }
    }
    let mut lowered = HashMap::new();
    let mut handles = Vec::with_capacity(roots.len());
    for &id in roots {
        handles.push(lower_function(source, id, &mut stage, &mut lowered)?);
    }
    let word = stage.types.word;
    Ok((stage.module, word, handles))
}

pub(super) fn validate_workgroup_size(
    profile: &TargetProfile,
    size: [u32; 3],
) -> Result<(), String> {
    let [x, y, z] = size;
    let [mx, my, mz] = profile.max_workgroup_dims;
    if x == 0 || y == 0 || z == 0 {
        return Err("compute workgroup dimensions must be positive".into());
    }
    if x > mx || y > my || z > mz {
        return Err(format!(
            "workgroup size {:?} exceeds max dims {:?}",
            size, profile.max_workgroup_dims
        ));
    }
    let total = x
        .checked_mul(y)
        .and_then(|xy| xy.checked_mul(z))
        .unwrap_or(u32::MAX);
    if total > profile.max_workgroup_invocations {
        return Err(format!(
            "workgroup invocations {total} exceeds limit {}",
            profile.max_workgroup_invocations
        ));
    }
    Ok(())
}

fn lower_function(
    source: &IrModule,
    id: FuncRef,
    stage: &mut AdmittedStage<'_>,
    lowered: &mut HashMap<FuncRef, Handle<Function>>,
) -> Result<Handle<Function>, String> {
    if let Some(&f) = lowered.get(&id) {
        return Ok(f);
    }
    let analysis = stage
        .analyses
        .remove(&id)
        .ok_or("missing admitted function analysis")?;
    for &callee in &analysis.callees {
        lower_function(source, callee, stage, lowered)?;
    }

    let signature = source.ctx.get_sig(id).expect("admitted signature");
    let helper_faults = stage.may_fault.contains(&id);
    let helper_gx = stage.uses_global_x.contains(&id);
    let result_naga_ty = signature
        .ret_tys()
        .first()
        .map(|&ty| stage.types.get(ty).expect("interned result"));

    let func = source.func_store.view(id, |ir_body| {
        let mut function = Function {
            name: Some(format!("{}_body", signature.name())),
            result: result_naga_ty.map(|ty| FunctionResult { ty, binding: None }),
            ..Default::default()
        };
        let mut arguments = Vec::new();
        for &arg_val in &ir_body.arg_values {
            let ty = ir_body.dfg.value_ty(arg_val);
            let base = stage.types.get(ty).expect("interned arg");
            let naga_ty = if ty.is_obj_ref(&source.ctx) {
                stage.module.types.insert(
                    Type {
                        name: None,
                        inner: TypeInner::Pointer {
                            base,
                            space: naga::AddressSpace::Function,
                        },
                    },
                    SPAN,
                )
            } else {
                base
            };
            let arg_idx = function.arguments.len() as u32;
            function.arguments.push(FunctionArgument {
                name: None,
                ty: naga_ty,
                binding: None,
            });
            arguments.push(
                function
                    .expressions
                    .append(Expression::FunctionArgument(arg_idx), SPAN),
            );
        }
        let mut push_extra = |name: &str, ty: Handle<Type>| {
            let idx = function.arguments.len() as u32;
            function.arguments.push(FunctionArgument {
                name: Some(name.into()),
                ty,
                binding: None,
            });
            function
                .expressions
                .append(Expression::FunctionArgument(idx), SPAN)
        };
        let global_x = helper_gx.then(|| push_extra("global_x", stage.types.word));
        let status = helper_faults.then(|| {
            let ptr_ty = stage.types.status_pointer(&mut stage.module);
            push_extra("fault_status", ptr_ty)
        });
        lower_body(
            ir_body, analysis, stage, lowered, function, &arguments, global_x, status,
        )
    })?;

    let handle = stage.module.functions.append(func, SPAN);
    lowered.insert(id, handle);
    Ok(handle)
}

struct NagaBuilder<'a> {
    exprs: &'a mut naga::Arena<Expression>,
    body: &'a mut Block,
}

impl<'a> NagaBuilder<'a> {
    fn emit(&mut self, expr: Expression) -> Handle<Expression> {
        let from = self.exprs.len();
        let handle = self.exprs.append(expr, SPAN);
        self.body
            .push(Statement::Emit(self.exprs.range_from(from)), SPAN);
        handle
    }

    fn u32(&mut self, v: u32) -> Handle<Expression> {
        self.exprs
            .append(Expression::Literal(Literal::U32(v)), SPAN)
    }

    fn bin(
        &mut self,
        op: BinaryOperator,
        left: Handle<Expression>,
        right: Handle<Expression>,
    ) -> Handle<Expression> {
        self.emit(Expression::Binary { op, left, right })
    }

    fn un(&mut self, op: UnaryOperator, expr: Handle<Expression>) -> Handle<Expression> {
        self.emit(Expression::Unary { op, expr })
    }

    fn load(&mut self, pointer: Handle<Expression>) -> Handle<Expression> {
        self.emit(Expression::Load { pointer })
    }

    fn store(&mut self, pointer: Handle<Expression>, value: Handle<Expression>) {
        self.body.push(Statement::Store { pointer, value }, SPAN);
    }

    fn access_idx(&mut self, base: Handle<Expression>, index: u32) -> Handle<Expression> {
        self.emit(Expression::AccessIndex { base, index })
    }

    fn access_dyn(
        &mut self,
        base: Handle<Expression>,
        index: Handle<Expression>,
    ) -> Handle<Expression> {
        self.emit(Expression::Access { base, index })
    }

    fn select(
        &mut self,
        condition: Handle<Expression>,
        accept: Handle<Expression>,
        reject: Handle<Expression>,
    ) -> Handle<Expression> {
        self.emit(Expression::Select {
            condition,
            accept,
            reject,
        })
    }

    fn saturating_mul_add(
        &mut self,
        factor: Handle<Expression>,
        stride: Handle<Expression>,
        offset: Handle<Expression>,
    ) -> Handle<Expression> {
        let max = self.u32(u32::MAX);
        let room = self.bin(BinaryOperator::Subtract, max, offset);
        let max_factor = self.bin(BinaryOperator::Divide, room, stride);
        let fits = self.bin(BinaryOperator::LessEqual, factor, max_factor);
        let product = self.bin(BinaryOperator::Multiply, factor, stride);
        let index = self.bin(BinaryOperator::Add, product, offset);
        self.select(fits, index, max)
    }

    fn if_then(&mut self, condition: Handle<Expression>, build: impl FnOnce(&mut NagaBuilder<'_>)) {
        let mut accept = Block::new();
        build(&mut NagaBuilder {
            exprs: self.exprs,
            body: &mut accept,
        });
        self.body.push(
            Statement::If {
                condition,
                accept,
                reject: Block::new(),
            },
            SPAN,
        );
    }
}

fn append_builtin(
    function: &mut Function,
    ty: Handle<Type>,
    builtin: BuiltIn,
    name: &str,
) -> Handle<Expression> {
    let position = function.arguments.len() as u32;
    function.arguments.push(FunctionArgument {
        name: Some(name.into()),
        ty,
        binding: Some(Binding::BuiltIn(builtin)),
    });
    function
        .expressions
        .append(Expression::FunctionArgument(position), SPAN)
}

fn fault_status_index(
    b: &mut NagaBuilder<'_>,
    workgroup_size: [u32; 3],
    global_id: Handle<Expression>,
    num_workgroups: Handle<Expression>,
    local_geometry: Option<(Handle<Expression>, Handle<Expression>)>,
) -> Handle<Expression> {
    // An active invocation has positive launch extents. Saturating at u32::MAX
    // preserves every index below arrayLength and leaves oversized indices out of bounds.
    let [x, y, z] = std::array::from_fn(|axis| {
        let size = workgroup_size[axis];
        let axis = axis as u32;
        if size == 1 {
            b.access_idx(global_id, axis)
        } else {
            // Compute the coordinate before it could wrap in GlobalInvocationId.
            let (group_id, local_id) = local_geometry.expect("multilane fault status inputs");
            let group = b.access_idx(group_id, axis);
            let local = b.access_idx(local_id, axis);
            let size = b.u32(size);
            b.saturating_mul_add(group, size, local)
        }
    });
    let [width, height] = [0, 1].map(|axis| {
        let groups = b.access_idx(num_workgroups, axis as u32);
        let size = workgroup_size[axis];
        if size == 1 {
            groups
        } else {
            let size = b.u32(size);
            let zero = b.u32(0);
            b.saturating_mul_add(groups, size, zero)
        }
    });
    let row = b.saturating_mul_add(z, height, y);
    b.saturating_mul_add(row, width, x)
}

fn append_compute_entry(
    module: &mut Module,
    types: &mut ShaderTypes,
    entry_body: Handle<Function>,
    name: String,
    workgroup_size: [u32; 3],
    uses_global_x: bool,
    status: Option<(Handle<GlobalVariable>, FaultStatusMode)>,
) {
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
    let mut function = Function::default();
    let global_id = append_builtin(
        &mut function,
        vector,
        BuiltIn::GlobalInvocationId,
        "global_id",
    );
    let per_invocation = matches!(status, Some((_, FaultStatusMode::PerInvocationArray)));
    let num_workgroups = per_invocation.then(|| {
        append_builtin(
            &mut function,
            vector,
            BuiltIn::NumWorkGroups,
            "num_workgroups",
        )
    });
    let local_geometry = (per_invocation && workgroup_size != [1, 1, 1]).then(|| {
        let group = append_builtin(&mut function, vector, BuiltIn::WorkGroupId, "group_id");
        let local = append_builtin(
            &mut function,
            vector,
            BuiltIn::LocalInvocationId,
            "local_id",
        );
        (group, local)
    });
    let fault_local = status.map(|_| {
        let zero = function
            .expressions
            .append(Expression::Literal(Literal::U32(0)), SPAN);
        let local = function.local_variables.append(
            LocalVariable {
                name: Some("fault_code".into()),
                ty: types.word,
                init: Some(zero),
            },
            SPAN,
        );
        function
            .expressions
            .append(Expression::LocalVariable(local), SPAN)
    });

    {
        let mut b = NagaBuilder {
            exprs: &mut function.expressions,
            body: &mut function.body,
        };
        let mut args = Vec::new();
        if uses_global_x {
            args.push(b.access_idx(global_id, 0));
        }
        if let Some(ptr) = fault_local {
            args.push(ptr);
        }
        b.body.push(
            Statement::Call {
                function: entry_body,
                arguments: args,
                result: None,
            },
            SPAN,
        );

        if let Some((status_var, mode)) = status {
            let code = b.load(fault_local.expect("fault local"));
            let status_global = b.exprs.append(Expression::GlobalVariable(status_var), SPAN);
            match mode {
                FaultStatusMode::SingleAtomicWord => {
                    let zero = b.u32(0);
                    let has_fault = b.bin(BinaryOperator::NotEqual, code, zero);
                    b.if_then(has_fault, |b| {
                        let cell = b.access_idx(status_global, 0);
                        b.store(cell, code);
                    });
                }
                FaultStatusMode::PerInvocationArray => {
                    let index = fault_status_index(
                        &mut b,
                        workgroup_size,
                        global_id,
                        num_workgroups.expect("fault status launch extents"),
                        local_geometry,
                    );
                    let len = b.emit(Expression::ArrayLength(status_global));
                    let in_bounds = b.bin(BinaryOperator::Less, index, len);
                    b.if_then(in_bounds, |b| {
                        let elem_ptr = b.access_dyn(status_global, index);
                        b.store(elem_ptr, code);
                    });
                }
            }
        }
    }

    module.entry_points.push(EntryPoint {
        name,
        stage: ShaderStage::Compute,
        function,
        workgroup_size,
        workgroup_size_overrides: None,
        early_depth_test: None,
        mesh_info: None,
        task_payload: None,
        incoming_ray_payload: None,
    });
}

fn dominating_initialization(body: &IrFunction, value: ValueId, dom: &DomTree) -> bool {
    let users: Vec<_> = body.dfg.users(value).copied().collect();
    users.iter().any(|&id| {
        let Some(store) = body.dfg.downcast::<&ObjStore>(id) else {
            return false;
        };
        if *store.object() != value {
            return false;
        }
        let block = body.layout.inst_block(id);
        if body
            .layout
            .iter_inst(block)
            .take_while(|&inst| inst != id)
            .any(|inst| body.dfg.inst(inst).collect_values().contains(&value))
        {
            return false;
        }
        users.iter().all(|&user| {
            !body.dfg.is_phi(user) && dom.dominates(block, body.layout.inst_block(user))
        })
    })
}

fn initial_store(body: &IrFunction, alloc: InstId, value: ValueId) -> Option<InstId> {
    let first = body
        .layout
        .iter_inst(body.layout.inst_block(alloc))
        .skip_while(|&id| id != alloc)
        .skip(1)
        .find(|&id| body.dfg.inst(id).collect_values().contains(&value))?;
    let store = body.dfg.downcast::<&ObjStore>(first)?;
    (*store.object() == value).then_some(first)
}

fn check_frozen_joins(
    body: &IrFunction,
    blocks: &[BlockId],
    loops: &NaturalLoops,
) -> Result<(), String> {
    let dfg = &body.dfg;
    let mut pending: Vec<_> = blocks
        .iter()
        .flat_map(|&block| phi_instructions(body, block))
        .filter_map(|id| dfg.inst_result(id))
        .filter(|&v| dfg.value_ty(v).is_obj_ref(body.ctx()))
        .collect();
    let mut seen = HashSet::new();
    while let Some(value) = pending.pop() {
        if !seen.insert(value) {
            continue;
        }
        let def = dfg
            .value_inst(value)
            .ok_or("shader reference join needs local storage")?;
        let init = if dfg.downcast::<&ObjAlloc>(def).is_some() {
            if loops
                .tree
                .loop_of_block(body.layout.inst_block(def))
                .is_some()
            {
                return Err("shader reference join cannot snapshot a repeated allocation".into());
            }
            Some(
                initial_store(body, def, value)
                    .ok_or("shader reference join needs an initialized object")?,
            )
        } else {
            pending.extend(
                dfg.inst(def)
                    .collect_values()
                    .into_iter()
                    .filter(|&v| dfg.value_ty(v).is_obj_ref(body.ctx())),
            );
            None
        };
        for &user in dfg.users(value) {
            if Some(user) == init || dfg.downcast::<&ObjLoad>(user).is_some() {
                continue;
            }
            if dfg.is_phi(user)
                || dfg.downcast::<&ObjProj>(user).is_some()
                || dfg.downcast::<&ObjIndex>(user).is_some()
            {
                pending.push(
                    dfg.inst_result(user)
                        .ok_or("missing shader reference result")?,
                );
            } else {
                return Err("shader reference join requires immutable projections".into());
            }
        }
    }
    Ok(())
}

fn reachable_blocks(cfg: &ControlFlowGraph, entry: BlockId) -> Vec<BlockId> {
    let mut pending = vec![entry];
    let mut visited = HashSet::new();
    let mut blocks = Vec::new();
    while let Some(block) = pending.pop() {
        if visited.insert(block) {
            blocks.push(block);
            pending.extend(cfg.succs_as_slice(block).iter().rev().copied());
        }
    }
    blocks
}

#[allow(clippy::too_many_arguments)]
fn lower_body(
    source: &IrFunction,
    analysis: FuncAnalysis,
    stage: &AdmittedStage<'_>,
    lowered: &HashMap<FuncRef, Handle<Function>>,
    mut function: Function,
    arguments: &[Handle<Expression>],
    global_x: Option<Handle<Expression>>,
    status: Option<Handle<Expression>>,
) -> Result<Function, String> {
    let FuncAnalysis {
        entry,
        blocks,
        flow,
        escaping,
        ..
    } = analysis;
    let mut values: HashMap<ValueId, Handle<Expression>> = source
        .arg_values
        .iter()
        .copied()
        .zip(arguments.iter().copied())
        .collect();
    let mut append_local = |ty| {
        let local = function.local_variables.append(
            LocalVariable {
                name: None,
                ty,
                init: None,
            },
            SPAN,
        );
        function
            .expressions
            .append(Expression::LocalVariable(local), SPAN)
    };
    for id in blocks.iter().flat_map(|&b| source.layout.iter_inst(b)) {
        if let Some(allocate) = source.dfg.downcast::<&ObjAlloc>(id) {
            let result = source.dfg.inst_result(id).expect("object reference");
            let ty = stage.types.get(*allocate.ty()).expect("interned local");
            values.insert(result, append_local(ty));
        }
    }
    let mut phis = HashMap::new();
    for &block in &blocks {
        for id in phi_instructions(source, block) {
            let result = source.dfg.inst_result(id).expect("phi result");
            let ty = stage
                .types
                .get(source.dfg.value_ty(result))
                .expect("interned phi");
            phis.insert(id, append_local(ty));
        }
    }
    let mut spills = HashMap::new();
    for &block in &blocks {
        for id in source.layout.iter_inst(block) {
            for &value in source.dfg.inst_results(id) {
                if escaping.contains(&value) {
                    let ty = stage
                        .types
                        .get(source.dfg.value_ty(value))
                        .expect("interned loop value");
                    let owner = flow
                        .loops
                        .tree
                        .loop_of_block(block)
                        .expect("escaping loop value");
                    spills.insert(value, (owner, append_local(ty)));
                }
            }
        }
    }
    let selector = flow
        .targets
        .values()
        .any(Option::is_some)
        .then(|| append_local(stage.types.word));
    let exit_selector = flow
        .loops
        .exits
        .values()
        .any(|exits| exits.len() > 1)
        .then(|| append_local(stage.types.word));
    let result_ty = function.result.as_ref().map(|r| r.ty);
    let mut lowering = BodyLowering {
        source,
        stage,
        lowered,
        expressions: &mut function.expressions,
        named_expressions: &mut function.named_expressions,
        values,
        spills,
        phis,
        flow,
        selector,
        exit_selector,
        scope: None,
        global_x,
        status,
        result_ty,
    };
    lowering.region(entry, &mut function.body)?;
    Ok(function)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
struct ScopedBlock {
    scope: Option<Loop>,
    block: BlockId,
}

struct NaturalLoops {
    tree: LoopTree,
    entries: HashMap<BlockId, Loop>,
    exits: HashMap<Loop, Vec<BlockId>>,
}

impl NaturalLoops {
    fn new(cfg: &ControlFlowGraph, dom: &DomTree) -> Result<Self, String> {
        let mut tree = LoopTree::new();
        tree.compute(cfg, dom);
        let entries = tree.loops().map(|lp| (tree.loop_header(lp), lp)).collect();
        let mut exits = HashMap::<_, Vec<_>>::new();
        for &block in dom.rpo() {
            for &next in cfg.succs_of(block) {
                let mut scope = tree.loop_of_block(block);
                while let Some(lp) = scope {
                    if tree.is_in_loop(next, lp) {
                        break;
                    }
                    let targets = exits.entry(lp).or_default();
                    if !targets.contains(&next) {
                        targets.push(next);
                    }
                    scope = tree.parent_loop(lp);
                }
            }
        }
        for lp in tree.loops() {
            if !exits.contains_key(&lp) {
                return Err(format!(
                    "shader loop {:?} has no continuation",
                    tree.loop_header(lp)
                ));
            }
        }
        Ok(Self {
            tree,
            entries,
            exits,
        })
    }

    fn child(&self, block: ScopedBlock) -> Option<Loop> {
        let &lp = self.entries.get(&block.block)?;
        (self.tree.parent_loop(lp) == block.scope).then_some(lp)
    }

    fn boundary(&self, scope: Option<Loop>, target: BlockId) -> Option<Statement> {
        let lp = scope?;
        if self.tree.loop_header(lp) == target {
            Some(Statement::Continue)
        } else if !self.tree.is_in_loop(target, lp) {
            Some(Statement::Break)
        } else {
            None
        }
    }

    fn project(&self, mut block: BlockId, scope: Option<Loop>) -> Option<BlockId> {
        let mut owner = self.tree.loop_of_block(block);
        while owner != scope {
            let lp = owner?;
            block = self.tree.loop_header(lp);
            owner = self.tree.parent_loop(lp);
        }
        Some(block)
    }

    fn escaping_values(&self, source: &IrFunction, blocks: &[BlockId]) -> HashSet<ValueId> {
        let mut escaping = HashSet::new();
        if self.entries.is_empty() {
            return escaping;
        }
        let mut visit = |value, used_in| {
            let Some(definition) = source.dfg.value_inst(value) else {
                return;
            };
            let defined_in = source.layout.inst_block(definition);
            if let Some(lp) = self.tree.loop_of_block(defined_in)
                && !self.tree.is_in_loop(used_in, lp)
            {
                escaping.insert(value);
            }
        };
        for &block in blocks {
            for inst in source.layout.iter_inst(block) {
                if let Some(phi) = source.dfg.downcast::<&Phi>(inst) {
                    for &(value, pred) in phi.args() {
                        visit(value, pred);
                    }
                } else {
                    source
                        .dfg
                        .inst(inst)
                        .for_each_value(&mut |value| visit(value, block));
                }
            }
        }
        escaping
    }
}

struct ForwardFlow {
    loops: NaturalLoops,
    merges: HashMap<ScopedBlock, Vec<BlockId>>,
    targets: HashMap<ScopedBlock, Option<NonZeroU32>>,
    guarded_scopes: HashSet<Option<Loop>>,
}

impl ForwardFlow {
    fn new(source: &IrFunction, cfg: &ControlFlowGraph, dom: &DomTree) -> Result<Self, String> {
        let rank: HashMap<_, _> = dom
            .rpo()
            .iter()
            .copied()
            .enumerate()
            .map(|(i, b)| (b, i))
            .collect();
        for &block in dom.rpo() {
            if cfg
                .succs_of(block)
                .any(|&next| rank[&next] <= rank[&block] && !dom.dominates(next, block))
            {
                return Err("irreducible shader control flow".into());
            }
        }
        let loops = NaturalLoops::new(cfg, dom)?;
        let mut order = Vec::new();
        for &block in dom.rpo() {
            if let Some(&lp) = loops.entries.get(&block) {
                order.push(ScopedBlock {
                    scope: loops.tree.parent_loop(lp),
                    block,
                });
            }
            order.push(ScopedBlock {
                scope: loops.tree.loop_of_block(block),
                block,
            });
        }
        let mut successors = HashMap::new();
        let mut predecessors = HashMap::<ScopedBlock, usize>::new();
        for &node in &order {
            let edges = match loops.child(node) {
                Some(child) => loops.exits[&child].as_slice(),
                None => cfg.succs_as_slice(node.block),
            };
            let mut forward = Vec::new();
            for &target in edges {
                if loops.boundary(node.scope, target).is_some() {
                    continue;
                }
                if loops.project(target, node.scope) != Some(target) {
                    return Err("shader branch enters a loop below its header".into());
                }
                let next = ScopedBlock {
                    scope: node.scope,
                    block: target,
                };
                forward.push(next);
                *predecessors.entry(next).or_default() += 1;
            }
            successors.insert(node, forward);
        }
        let mut merges = HashMap::<ScopedBlock, Vec<BlockId>>::new();
        let mut targets = HashMap::new();
        for (index, &node) in order.iter().enumerate() {
            if predecessors.get(&node).copied().unwrap_or(0) < 2 {
                continue;
            }
            let owner = dom
                .idom_of(node.block)
                .and_then(|owner| loops.project(owner, node.scope))
                .ok_or("shader merge has no dominator in its region")?;
            merges
                .entry(ScopedBlock {
                    scope: node.scope,
                    block: owner,
                })
                .or_default()
                .push(node.block);
            let label = NonZeroU32::new(index as u32 + 1).expect("nonzero merge label");
            targets.insert(node, Some(label));
        }
        let mut exits = HashMap::<ScopedBlock, HashSet<ScopedBlock>>::new();
        let mut guarded_scopes = HashSet::new();
        for &node in order.iter().rev() {
            let mut pending = HashSet::new();
            for &next in &successors[&node] {
                if targets.contains_key(&next) {
                    pending.insert(next);
                } else {
                    pending.extend(exits.remove(&next).expect("single-predecessor subtree"));
                }
            }
            for &block in merges.get(&node).into_iter().flatten() {
                let merge = ScopedBlock {
                    scope: node.scope,
                    block,
                };
                assert!(pending.remove(&merge), "merge reachable from dominator");
                if pending.is_empty() {
                    targets.insert(merge, None);
                } else {
                    guarded_scopes.insert(node.scope);
                }
                pending.extend(exits.remove(&merge).expect("merge subtree"));
            }
            exits.insert(node, pending);
        }
        let _ = source;
        Ok(Self {
            loops,
            merges,
            targets,
            guarded_scopes,
        })
    }
}

fn phi_instructions(source: &IrFunction, block: BlockId) -> impl Iterator<Item = InstId> + '_ {
    source
        .layout
        .iter_inst(block)
        .filter(|&id| source.dfg.downcast::<&Phi>(id).is_some())
}

struct BodyLowering<'a> {
    source: &'a IrFunction,
    stage: &'a AdmittedStage<'a>,
    lowered: &'a HashMap<FuncRef, Handle<Function>>,
    expressions: &'a mut naga::Arena<Expression>,
    named_expressions: &'a mut FastIndexMap<Handle<Expression>, String>,
    values: HashMap<ValueId, Handle<Expression>>,
    spills: HashMap<ValueId, (Loop, Handle<Expression>)>,
    phis: HashMap<InstId, Handle<Expression>>,
    flow: ForwardFlow,
    selector: Option<Handle<Expression>>,
    exit_selector: Option<Handle<Expression>>,
    scope: Option<Loop>,
    global_x: Option<Handle<Expression>>,
    status: Option<Handle<Expression>>,
    result_ty: Option<Handle<Type>>,
}

impl BodyLowering<'_> {
    fn builder<'b>(&'b mut self, body: &'b mut Block) -> NagaBuilder<'b> {
        NagaBuilder {
            exprs: self.expressions,
            body,
        }
    }

    fn set_fault_expr(
        &mut self,
        value: Handle<Expression>,
        body: &mut Block,
    ) -> Result<(), String> {
        let pointer = self.status.ok_or("faulting helper has no status pointer")?;
        let mut b = self.builder(body);
        let current = b.load(pointer);
        let zero = b.u32(0);
        let empty = b.bin(BinaryOperator::Equal, current, zero);
        b.if_then(empty, |b| b.store(pointer, value));
        Ok(())
    }

    fn set_fault_code(&mut self, code: NonZeroU32, body: &mut Block) -> Result<(), String> {
        let value = self
            .expressions
            .append(Expression::Literal(Literal::U32(code.get())), SPAN);
        self.set_fault_expr(value, body)
    }

    fn index_expr(
        &mut self,
        base: Handle<Expression>,
        index: ValueId,
        body: &mut Block,
    ) -> Result<Handle<Expression>, String> {
        let expr = if let Some(idx) = const_u32(&self.source.dfg, index) {
            Expression::AccessIndex { base, index: idx }
        } else {
            let index = self.operand(index, body)?;
            Expression::Access { base, index }
        };
        Ok(self.builder(body).emit(expr))
    }

    fn region(&mut self, mut block: BlockId, body: &mut Block) -> Result<(), String> {
        let source = self.source;
        loop {
            let node = ScopedBlock {
                scope: self.scope,
                block,
            };
            if let Some(child) = self.flow.loops.child(node) {
                self.loop_body(child, body)?;
                if let [exit] = self.flow.loops.exits[&child].as_slice() {
                    let exit = *exit;
                    if self.route(exit, body) {
                        return Ok(());
                    }
                    block = exit;
                    continue;
                }
                self.loop_choices(child, body)?;
                return self.forward_merges(node, body);
            }
            let terminator = source
                .layout
                .last_inst_of(block)
                .expect("admitted block has terminator");
            for id in source
                .layout
                .iter_inst(block)
                .take_while(|&id| id != terminator)
            {
                if self.instruction(id, body)? {
                    return Ok(());
                }
            }
            if let Some(ret) = source.dfg.downcast::<&Return>(terminator) {
                let value = ret
                    .args()
                    .first()
                    .map(|&v| self.operand(v, body))
                    .transpose()?;
                body.push(Statement::Return { value }, SPAN);
                return Ok(());
            }
            if source.dfg.downcast::<&Unreachable>(terminator).is_some() {
                let code = self
                    .stage
                    .fault
                    .and_then(|f| f.unreachable_code)
                    .expect("admitted unreachable code");
                self.set_fault_code(code, body)?;
                let ret = self.fault_return();
                body.push(ret, SPAN);
                return Ok(());
            }
            let jump_dest = source
                .dfg
                .downcast::<&Jump>(terminator)
                .map(|j| *j.dest())
                .or_else(|| {
                    source
                        .dfg
                        .downcast::<&Br>(terminator)
                        .and_then(|b| (b.nz_dest() == b.z_dest()).then_some(*b.nz_dest()))
                });
            if let Some(target) = jump_dest {
                if self.transfer(block, target, body)? {
                    return Ok(());
                }
                block = target;
                continue;
            }
            if let Some(branch) = source.dfg.downcast::<&Br>(terminator) {
                let condition = self.operand(*branch.cond(), body)?;
                let accept = self.branch_arm(block, *branch.nz_dest())?;
                let reject = self.branch_arm(block, *branch.z_dest())?;
                body.push(
                    Statement::If {
                        condition,
                        accept,
                        reject,
                    },
                    SPAN,
                );
            } else if let Some(table) = source.dfg.downcast::<&BrTable>(terminator) {
                self.branch_table(block, table, body)?;
            } else {
                unreachable!("admitted terminator");
            }
            return self.forward_merges(node, body);
        }
    }

    fn forward_merges(&mut self, node: ScopedBlock, body: &mut Block) -> Result<(), String> {
        for merge in self.flow.merges.remove(&node).unwrap_or_default() {
            let target = ScopedBlock {
                scope: node.scope,
                block: merge,
            };
            if let Some(label) = self.flow.targets[&target] {
                let pointer = self.selector.expect("guarded merge selector");
                let condition = self.label_matches(pointer, label.get(), body);
                let mut accept = Block::new();
                self.region(merge, &mut accept)?;
                body.push(
                    Statement::If {
                        condition,
                        accept,
                        reject: Block::new(),
                    },
                    SPAN,
                );
            } else {
                self.region(merge, body)?;
            }
        }
        Ok(())
    }

    fn loop_body(&mut self, child: Loop, body: &mut Block) -> Result<(), String> {
        let mut iteration = Block::new();
        if self.flow.guarded_scopes.contains(&Some(child)) {
            let pointer = self.selector.expect("guarded merge selector");
            self.store_label(pointer, 0, &mut iteration);
        }
        let parent = self.scope.replace(child);
        let header = self.flow.loops.tree.loop_header(child);
        self.region(header, &mut iteration)?;
        self.scope = parent;
        body.push(
            Statement::Loop {
                body: iteration,
                continuing: Block::new(),
                break_if: None,
            },
            SPAN,
        );
        Ok(())
    }

    fn loop_choices(&mut self, child: Loop, body: &mut Block) -> Result<(), String> {
        let exits = self.flow.loops.exits[&child].clone();
        let (&last, others) = exits.split_last().expect("loop exit");
        let pointer = self.exit_selector.expect("multi-exit selector");
        let mut reject = self.continuation_arm(last)?;
        for &target in others.iter().rev() {
            let mut choice = Block::new();
            let condition = self.label_matches(pointer, target.0, &mut choice);
            let accept = self.continuation_arm(target)?;
            choice.push(
                Statement::If {
                    condition,
                    accept,
                    reject,
                },
                SPAN,
            );
            reject = choice;
        }
        body.extend_block(reject);
        Ok(())
    }

    fn continuation_arm(&mut self, target: BlockId) -> Result<Block, String> {
        let mut arm = Block::new();
        if !self.route(target, &mut arm) {
            self.region(target, &mut arm)?;
        }
        Ok(arm)
    }

    fn branch_arm(&mut self, from: BlockId, target: BlockId) -> Result<Block, String> {
        let mut arm = Block::new();
        if !self.transfer(from, target, &mut arm)? {
            self.region(target, &mut arm)?;
        }
        Ok(arm)
    }

    fn branch_table(
        &mut self,
        from: BlockId,
        table: &BrTable,
        body: &mut Block,
    ) -> Result<(), String> {
        let default = table.default().expect("admitted default arm");
        let scrutinee = self.operand(*table.scrutinee(), body)?;
        let mut by_dest = BTreeMap::<_, Vec<_>>::new();
        for &(key, dest) in table.table() {
            if dest != default {
                by_dest.entry(dest).or_default().push(key);
            }
        }
        let mut arms = Vec::with_capacity(by_dest.len());
        for (dest, keys) in by_dest {
            let mut cond = None;
            for key in keys {
                let key = self.operand(key, body)?;
                let eq = self
                    .builder(body)
                    .bin(BinaryOperator::Equal, scrutinee, key);
                cond = Some(match cond {
                    None => eq,
                    Some(prev) => self.builder(body).bin(BinaryOperator::LogicalOr, prev, eq),
                });
            }
            arms.push((cond.expect("nonempty arm"), self.branch_arm(from, dest)?));
        }
        let mut reject = self.branch_arm(from, default)?;
        for (condition, accept) in arms.into_iter().rev() {
            let mut arm = Block::new();
            arm.push(
                Statement::If {
                    condition,
                    accept,
                    reject,
                },
                SPAN,
            );
            reject = arm;
        }
        body.extend_block(reject);
        Ok(())
    }

    fn transfer(
        &mut self,
        from: BlockId,
        target: BlockId,
        body: &mut Block,
    ) -> Result<bool, String> {
        self.store_edge(from, target, body)?;
        Ok(self.route(target, body))
    }

    fn route(&mut self, target: BlockId, body: &mut Block) -> bool {
        if let Some(transfer) = self.flow.loops.boundary(self.scope, target) {
            if matches!(transfer, Statement::Break)
                && self.flow.loops.exits[&self.scope.expect("loop scope")].len() > 1
            {
                let pointer = self.exit_selector.expect("multi-exit selector");
                self.store_label(pointer, target.0, body);
            }
            body.push(transfer, SPAN);
            return true;
        }
        let node = ScopedBlock {
            scope: self.scope,
            block: target,
        };
        let Some(&label) = self.flow.targets.get(&node) else {
            return false;
        };
        if let Some(label) = label {
            let pointer = self.selector.expect("guarded merge selector");
            self.store_label(pointer, label.get(), body);
        }
        true
    }

    fn store_label(&mut self, pointer: Handle<Expression>, label: u32, body: &mut Block) {
        let mut b = self.builder(body);
        let value = b.u32(label);
        b.store(pointer, value);
    }

    fn label_matches(
        &mut self,
        pointer: Handle<Expression>,
        label: u32,
        body: &mut Block,
    ) -> Handle<Expression> {
        let mut b = self.builder(body);
        let right = b.u32(label);
        let selected = b.load(pointer);
        b.bin(BinaryOperator::Equal, selected, right)
    }

    fn store_edge(
        &mut self,
        from: BlockId,
        target: BlockId,
        body: &mut Block,
    ) -> Result<(), String> {
        let mut incoming = Vec::new();
        for id in phi_instructions(self.source, target) {
            let phi = self
                .source
                .dfg
                .downcast::<&Phi>(id)
                .expect("phi instruction");
            let &(val, _) = phi
                .args()
                .iter()
                .find(|(_, b)| *b == from)
                .ok_or("missing shader phi input")?;
            let expr = self.operand(val, body)?;
            let value = if self.source.dfg.value_ty(val).is_obj_ref(self.source.ctx()) {
                self.builder(body).load(expr)
            } else {
                expr
            };
            incoming.push((self.phis[&id], value));
        }
        for (pointer, value) in incoming {
            self.builder(body).store(pointer, value);
        }
        Ok(())
    }

    /// Returns `true` when the block immediately terminated (e.g., via `raise_callee`).
    fn instruction(&mut self, id: InstId, body: &mut Block) -> Result<bool, String> {
        let source = self.source;
        let inst = source.dfg.inst(id);
        if source.dfg.downcast::<&ObjAlloc>(id).is_some() {
            return Ok(false);
        }
        if let Some(assertion) = source.dfg.downcast::<&EnumAssertVariant>(id) {
            let code = self
                .stage
                .fault
                .and_then(|f| f.invalid_variant_code)
                .expect("admitted invalid_variant_code");
            let base = self.operand(*assertion.value(), body)?;
            let invalid = self.compare_tag(
                base,
                assertion.variant().index(),
                BinaryOperator::NotEqual,
                body,
            );
            self.fault_if(invalid, code, body)?;
            return Ok(false);
        }
        if let Some(store) = source.dfg.downcast::<&ObjStore>(id) {
            let pointer = self.operand(*store.object(), body)?;
            let value = self.operand(*store.value(), body)?;
            self.builder(body).store(pointer, value);
            return Ok(false);
        }
        if let Some(sub) = source.dfg.downcast::<&Usubo>(id) {
            let &[diff, borrow] = source.dfg.inst_results(id) else {
                unreachable!("verified usubo results");
            };
            let left = self.operand(*sub.lhs(), body)?;
            let right = self.operand(*sub.rhs(), body)?;
            let diff_expr = self
                .builder(body)
                .bin(BinaryOperator::Subtract, left, right);
            let borrow_expr = self.builder(body).bin(BinaryOperator::Less, left, right);
            self.define(diff, diff_expr, body);
            self.define(borrow, borrow_expr, body);
            return Ok(false);
        }
        if let Some(mul) = source.dfg.downcast::<&Umulo>(id) {
            let &[prod, ovf] = source.dfg.inst_results(id) else {
                unreachable!("verified umulo results");
            };
            let (mut a, mut b_val) = (*mul.lhs(), *mul.rhs());
            if source.dfg.value_imm(a).is_some() {
                std::mem::swap(&mut a, &mut b_val);
            }
            let left = self.operand(a, body)?;
            let right = self.operand(b_val, body)?;
            let limit = if let Some(Immediate::I32(bits)) = source.dfg.value_imm(b_val) {
                self.builder(body).u32(u32::MAX / (bits as u32).max(1))
            } else {
                let mut nb = self.builder(body);
                let one = nb.u32(1);
                let max = nb.u32(u32::MAX);
                let divisor = nb.emit(Expression::Math {
                    fun: naga::MathFunction::Max,
                    arg: right,
                    arg1: Some(one),
                    arg2: None,
                    arg3: None,
                });
                nb.bin(BinaryOperator::Divide, max, divisor)
            };
            let value = self
                .builder(body)
                .bin(BinaryOperator::Multiply, left, right);
            let flag = self.builder(body).bin(BinaryOperator::Greater, left, limit);
            self.define(prod, value, body);
            self.define(ovf, flag, body);
            return Ok(false);
        }
        if let Some(add) = source.dfg.downcast::<&Uaddo>(id) {
            let &[sum, ovf] = source.dfg.inst_results(id) else {
                unreachable!("verified uaddo results");
            };
            let left = self.operand(*add.lhs(), body)?;
            let right = self.operand(*add.rhs(), body)?;
            let sum_v = self.builder(body).bin(BinaryOperator::Add, left, right);
            let ovf_v = self.builder(body).bin(BinaryOperator::Less, sum_v, left);
            self.define(sum, sum_v, body);
            self.define(ovf, ovf_v, body);
            return Ok(false);
        }
        if let Some(call) = source.dfg.downcast::<&Call>(id) {
            return self.lower_call(id, call, body);
        }

        let &[result] = source.dfg.inst_results(id) else {
            unreachable!("admitted inst result count");
        };
        if let Some(&pointer) = self.phis.get(&id) {
            let value = if source.dfg.value_ty(result).is_obj_ref(source.ctx()) {
                pointer
            } else {
                self.builder(body).load(pointer)
            };
            self.define(result, value, body);
            return Ok(false);
        }

        let mut ops = inst.collect_values().into_iter();
        let output = if let Some(r) = source.dfg.downcast::<&ConstRef>(id) {
            let handle = self.stage.types.constants[&r.global().gv()];
            self.expressions.append(Expression::Constant(handle), SPAN)
        } else if let Some(load) = source.dfg.downcast::<&ConstLoad>(id) {
            self.operand(*load.object(), body)?
        } else if let Some(idx) = source.dfg.downcast::<&ConstIndex>(id) {
            let base = self.operand(*idx.object(), body)?;
            self.index_expr(base, *idx.index(), body)?
        } else if let Some(load) = source.dfg.downcast::<&ObjLoad>(id) {
            let pointer = self.operand(*load.object(), body)?;
            self.builder(body).load(pointer)
        } else if let Some(idx) = source.dfg.downcast::<&ObjIndex>(id) {
            let base = self.operand(*idx.object(), body)?;
            self.index_expr(base, *idx.index(), body)?
        } else if let Some(proj) = source
            .dfg
            .downcast::<&ConstProj>(id)
            .map(ConstProj::values)
            .or_else(|| source.dfg.downcast::<&ObjProj>(id).map(ObjProj::values))
        {
            let (&base_val, indices) = proj.split_first().ok_or("empty shader projection")?;
            let mut base = self.operand(base_val, body)?;
            for &idx_val in indices {
                let idx = const_u32(&source.dfg, idx_val)
                    .ok_or("shader projection needs constant field")?;
                base = self.builder(body).access_idx(base, idx);
            }
            base
        } else if let Some(make) = source.dfg.downcast::<&EnumMake>(id) {
            let layout = self
                .stage
                .types
                .enums
                .get(make.ty())
                .ok_or("missing enum layout")?;
            let tag = make.variant().index();
            let active = &layout.slots[tag as usize];
            let mut components = vec![self.builder(body).u32(tag)];
            for (i, &ty) in layout.payloads.iter().enumerate() {
                components.push(if active.contains(&i) {
                    self.operand(make.values()[i - active.start], body)?
                } else {
                    self.expressions.append(Expression::ZeroValue(ty), SPAN)
                });
            }
            self.builder(body).emit(Expression::Compose {
                ty: layout.handle,
                components,
            })
        } else if let Some(test) = source.dfg.downcast::<&EnumIsVariant>(id) {
            let base = self.operand(*test.value(), body)?;
            self.compare_tag(base, test.variant().index(), BinaryOperator::Equal, body)
        } else if let Some(get) = source.dfg.downcast::<&EnumExtract>(id) {
            let code = self
                .stage
                .fault
                .and_then(|f| f.invalid_variant_code)
                .expect("admitted invalid_variant_code");
            let base = self.operand(*get.value(), body)?;
            let tag = get.variant().index();
            let invalid = self.compare_tag(base, tag, BinaryOperator::NotEqual, body);
            self.fault_if(invalid, code, body)?;
            let field = const_u32(&source.dfg, *get.field()).ok_or("constant enum field")?;
            let layout = &self.stage.types.enums[&source.dfg.value_ty(*get.value())];
            let index = 1 + layout.slots[tag as usize].start as u32 + field;
            self.builder(body).access_idx(base, index)
        } else if let Some(make) = source.dfg.downcast::<&AggMake>(id) {
            let components = make
                .values()
                .iter()
                .map(|&v| self.operand(v, body))
                .collect::<Result<_, _>>()?;
            let ty = self.stage.types.get(*make.ty()).expect("interned agg");
            self.builder(body)
                .emit(Expression::Compose { ty, components })
        } else if let Some(extract) = source.dfg.downcast::<&ExtractValue>(id) {
            let base = self.operand(*extract.dest(), body)?;
            let idx = const_u32(&source.dfg, *extract.idx()).ok_or("constant record idx")?;
            self.builder(body).access_idx(base, idx)
        } else if let Some(sel) = source.dfg.downcast::<&Select>(id) {
            let c = self.operand(*sel.cond(), body)?;
            let a = self.operand(*sel.then_value(), body)?;
            let r = self.operand(*sel.else_value(), body)?;
            self.builder(body).select(c, a, r)
        } else if let Some(ext) = source.dfg.downcast::<&Zext>(id) {
            let c = self.operand(*ext.from(), body)?;
            let mut b = self.builder(body);
            let one = b.u32(1);
            let zero = b.u32(0);
            b.select(c, one, zero)
        } else if inst.kind() == InstClassKind::Unary(UnaryInstKind::Not) {
            let val = ops.next().expect("unary arg");
            let op = if source.dfg.value_ty(val) == IrType::I1 {
                UnaryOperator::LogicalNot
            } else {
                UnaryOperator::BitwiseNot
            };
            let expr = self.operand(val, body)?;
            self.builder(body).un(op, expr)
        } else if inst.kind() == InstClassKind::Unary(UnaryInstKind::IsZero) {
            let val = ops.next().expect("unary arg");
            let is_bool = source.dfg.value_ty(val) == IrType::I1;
            let expr = self.operand(val, body)?;
            if is_bool {
                self.builder(body).un(UnaryOperator::LogicalNot, expr)
            } else {
                let mut b = self.builder(body);
                let zero = b.u32(0);
                b.bin(BinaryOperator::Equal, expr, zero)
            }
        } else if let InstClassKind::Binary(kind) = inst.kind() {
            let op = match kind {
                BinaryInstKind::Eq => BinaryOperator::Equal,
                BinaryInstKind::Ne => BinaryOperator::NotEqual,
                BinaryInstKind::Lt => BinaryOperator::Less,
                BinaryInstKind::Le => BinaryOperator::LessEqual,
                BinaryInstKind::Gt => BinaryOperator::Greater,
                BinaryInstKind::Ge => BinaryOperator::GreaterEqual,
                BinaryInstKind::Add => BinaryOperator::Add,
                BinaryInstKind::Sub => BinaryOperator::Subtract,
                BinaryInstKind::Mul => BinaryOperator::Multiply,
                BinaryInstKind::Udiv => BinaryOperator::Divide,
                BinaryInstKind::Umod => BinaryOperator::Modulo,
                BinaryInstKind::And => BinaryOperator::And,
                BinaryInstKind::Or => BinaryOperator::InclusiveOr,
                BinaryInstKind::Xor => BinaryOperator::ExclusiveOr,
                BinaryInstKind::Shl => BinaryOperator::ShiftLeft,
                BinaryInstKind::Shr => BinaryOperator::ShiftRight,
                _ => unreachable!("admitted binary kind"),
            };
            let (left, right) = (ops.next().expect("lhs"), ops.next().expect("rhs"));
            if matches!(kind, BinaryInstKind::Shl | BinaryInstKind::Shr) {
                self.logical_shift(op, right, left, body)?
            } else {
                let mut r = self.operand(right, body)?;
                if matches!(kind, BinaryInstKind::Udiv | BinaryInstKind::Umod)
                    && !is_nonzero_i32_const(source, right)
                {
                    let code = self
                        .stage
                        .fault
                        .and_then(|f| f.div_by_zero_code)
                        .expect("admitted div_by_zero_code");
                    let mut b = self.builder(body);
                    let zero = b.u32(0);
                    let is_zero = b.bin(BinaryOperator::Equal, r, zero);
                    self.fault_if(is_zero, code, body)?;
                    // WGSL can reject a constant zero divisor in unreachable code.
                    // The guard returns on zero, so substitution cannot affect a result.
                    let mut b = self.builder(body);
                    let one = b.u32(1);
                    r = b.select(is_zero, one, r);
                }
                let l = self.operand(left, body)?;
                self.builder(body).bin(op, l, r)
            }
        } else {
            unreachable!("admitted inst")
        };
        self.define(result, output, body);
        Ok(false)
    }

    fn lower_call(&mut self, id: InstId, call: &Call, body: &mut Block) -> Result<bool, String> {
        let source = self.source;
        let callee_ref = *call.callee();

        if Some(callee_ref) == self.stage.global_x_callee {
            let &[result] = source.dfg.inst_results(id) else {
                unreachable!("verified global_x");
            };
            let gx = self.global_x.expect("global_x param");
            self.define(result, gx, body);
            return Ok(false);
        }

        if self
            .stage
            .fault
            .is_some_and(|f| f.raise_callee == callee_ref)
        {
            let code_val = call.args()[0];
            let code_expr = if let Some(Immediate::I32(bits)) = source.dfg.value_imm(code_val) {
                self.builder(body).u32(bits as u32)
            } else {
                let raw = self.operand(code_val, body)?;
                let mut b = self.builder(body);
                let zero = b.u32(0);
                let one = b.u32(1);
                let nz = b.bin(BinaryOperator::NotEqual, raw, zero);
                b.select(nz, raw, one)
            };
            self.set_fault_expr(code_expr, body)?;
            let ret = self.fault_return();
            body.push(ret, SPAN);
            return Ok(true);
        }

        if let Some(&op) = self.stage.buffer_ops.get(&callee_ref) {
            let decoded = op.decode(source, call, &self.stage.bindings_by_slot)?;
            let var = self.stage.binding_vars[&decoded.slot];
            let buf_expr = self
                .expressions
                .append(Expression::GlobalVariable(var), SPAN);
            match decoded.kind {
                BufferOpKind::Len => {
                    let &[result] = source.dfg.inst_results(id) else {
                        unreachable!("verified len");
                    };
                    let len = self.builder(body).emit(Expression::ArrayLength(buf_expr));
                    self.define(result, len, body);
                }
                BufferOpKind::Load => {
                    let &[result] = source.dfg.inst_results(id) else {
                        unreachable!("verified load");
                    };
                    let index = self.operand(decoded.index.expect("idx"), body)?;
                    let mut b = self.builder(body);
                    let ptr = b.access_dyn(buf_expr, index);
                    let loaded = b.load(ptr);
                    self.define(result, loaded, body);
                }
                BufferOpKind::Store => {
                    let index = self.operand(decoded.index.expect("idx"), body)?;
                    let value = self.operand(decoded.value.expect("val"), body)?;
                    let mut b = self.builder(body);
                    let ptr = b.access_dyn(buf_expr, index);
                    b.store(ptr, value);
                }
            }
            return Ok(false);
        }

        let callee = self.lowered[&callee_ref];
        let mut arguments = call
            .args()
            .iter()
            .map(|&v| self.operand(v, body))
            .collect::<Result<Vec<_>, _>>()?;
        if self.stage.uses_global_x.contains(&callee_ref) {
            arguments.push(self.global_x.expect("global_x param"));
        }
        let callee_faults = self.stage.may_fault.contains(&callee_ref);
        if callee_faults {
            arguments.push(self.status.expect("fault_status param"));
        }

        let result = source.dfg.inst_results(id).first().map(|&v| {
            (
                v,
                self.expressions
                    .append(Expression::CallResult(callee), SPAN),
            )
        });
        body.push(
            Statement::Call {
                function: callee,
                arguments,
                result: result.map(|(_, o)| o),
            },
            SPAN,
        );
        if callee_faults {
            let status_ptr = self.status.expect("fault_status param");
            let ret = self.fault_return();
            let mut b = self.builder(body);
            let cur = b.load(status_ptr);
            let zero = b.u32(0);
            let failed = b.bin(BinaryOperator::NotEqual, cur, zero);
            b.if_then(failed, |b| {
                b.body.push(ret, SPAN);
            });
        }
        if let Some((v, out)) = result {
            self.define(v, out, body);
        }
        Ok(false)
    }

    fn compare_tag(
        &mut self,
        base: Handle<Expression>,
        tag: u32,
        op: BinaryOperator,
        body: &mut Block,
    ) -> Handle<Expression> {
        let mut b = self.builder(body);
        let left = b.access_idx(base, 0);
        let right = b.u32(tag);
        b.bin(op, left, right)
    }

    fn fault_return(&mut self) -> Statement {
        let value = self
            .result_ty
            .map(|ty| self.expressions.append(Expression::ZeroValue(ty), SPAN));
        Statement::Return { value }
    }

    fn fault_if(
        &mut self,
        condition: Handle<Expression>,
        code: NonZeroU32,
        body: &mut Block,
    ) -> Result<(), String> {
        let mut accept = Block::new();
        self.set_fault_code(code, &mut accept)?;
        let ret = self.fault_return();
        accept.push(ret, SPAN);
        body.push(
            Statement::If {
                condition,
                accept,
                reject: Block::new(),
            },
            SPAN,
        );
        Ok(())
    }

    fn logical_shift(
        &mut self,
        op: BinaryOperator,
        value: ValueId,
        amount: ValueId,
        body: &mut Block,
    ) -> Result<Handle<Expression>, String> {
        if let Some(count) = const_u32(&self.source.dfg, amount) {
            if count >= 32 {
                return Ok(self.builder(body).u32(0));
            }
            let left = self.operand(value, body)?;
            let right = self.builder(body).u32(count);
            return Ok(self.shift_word(op, left, right, body));
        }
        let val = self.operand(value, body)?;
        let amt = self.operand(amount, body)?;
        let mut b = self.builder(body);
        let zero = b.u32(0);
        let mask = b.u32(31);
        let width = b.u32(32);
        let cond = b.bin(BinaryOperator::Less, amt, width);
        let count = b.bin(BinaryOperator::And, amt, mask);
        let shifted = self.shift_word(op, val, count, body);
        Ok(self.builder(body).select(cond, shifted, zero))
    }

    fn shift_word(
        &mut self,
        op: BinaryOperator,
        mut left: Handle<Expression>,
        right: Handle<Expression>,
        body: &mut Block,
    ) -> Handle<Expression> {
        if op == BinaryOperator::ShiftLeft {
            let operands = [left, right];
            let has_runtime_operand = operands.iter().any(|&operand| {
                self.named_expressions.contains_key(&operand)
                    || matches!(
                        self.expressions[operand],
                        Expression::FunctionArgument(_)
                            | Expression::Load { .. }
                            | Expression::CallResult(_)
                    )
            });
            if !has_runtime_operand {
                // WGSL's constant-expression rules reject an overflowing left shift.
                // Bind one operand with a runtime `let` to get wrapping semantics.
                let operand = if let Some(operand) = operands
                    .into_iter()
                    .find(|&operand| !self.expressions[operand].needs_pre_emit())
                {
                    operand
                } else {
                    // Literals and module constants have no Emit statement for the writer to name.
                    let mut b = self.builder(body);
                    let zero = b.u32(0);
                    left = b.bin(BinaryOperator::InclusiveOr, left, zero);
                    left
                };
                self.named_expressions
                    .insert(operand, "runtime_word".into());
            }
        }
        self.builder(body).bin(op, left, right)
    }

    fn define(&mut self, result: ValueId, value: Handle<Expression>, body: &mut Block) {
        self.values.insert(result, value);
        if let Some(&(_, pointer)) = self.spills.get(&result) {
            self.builder(body).store(pointer, value);
        }
    }

    fn operand(&mut self, value: ValueId, body: &mut Block) -> Result<Handle<Expression>, String> {
        if let Some(&(owner, pointer)) = self.spills.get(&value)
            && !std::iter::successors(self.scope, |&lp| self.flow.loops.tree.parent_loop(lp))
                .any(|s| s == owner)
        {
            return Ok(self.builder(body).load(pointer));
        }
        if let Some(&expr) = self.values.get(&value) {
            return Ok(expr);
        }
        let literal = match self.source.dfg.value_imm(value) {
            Some(Immediate::I1(bit)) => Literal::Bool(bit),
            Some(Immediate::I32(bits)) => Literal::U32(bits as u32),
            _ => return Err(format!("shader value {value:?} is not a defined i1 or i32")),
        };
        let handle = self.expressions.append(Expression::Literal(literal), SPAN);
        self.values.insert(value, handle);
        Ok(handle)
    }
}
