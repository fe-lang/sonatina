use std::hash::BuildHasherDefault;

use ast::{StmtKind, ValueDeclaration};
use cranelift_entity::SecondaryMap;
use inst::InstBuild;
use ir::{
    self, Function, GlobalVariableData, GlobalVariableRef, I256, Immediate, Signature, Type,
    builder::{FunctionBuilder, ModuleBuilder},
    func_cursor::{CursorLocation, FuncCursor, InstInserter},
    global_variable::GvInitializer,
    ir_writer::{DebugProvider, IrWrite},
    isa::evm::Evm,
    module::{FuncHints, FuncRef, Module, ModuleCtx},
};
use rustc_hash::{FxHashMap, FxHashSet, FxHasher};
use smallvec::SmallVec;
use smol_str::SmolStr;
use tracing::{debug_span, info_span};

pub mod ast;
pub mod syntax;
pub use error::{Error, UndefinedKind};
pub use objects::parse_object_file;
use sonatina_triple::{Architecture, TargetTriple};
pub use syntax::Span;

mod error;
mod inst;
pub mod objects;

type Bimap<K, V> = bimap::BiHashMap<K, V, BuildHasherDefault<FxHasher>>;
pub use pest::Parser as PestParser;

pub struct ParsedModule {
    pub module: Module,
    pub debug: DebugInfo,
}

pub fn parse_module(input: &str) -> Result<ParsedModule, Vec<Error>> {
    let line_count = input.lines().count();
    let _parse_span = info_span!(
        "sonatina.parse_module",
        input_bytes = input.len(),
        line_count
    )
    .entered();
    let ast = {
        let _span = debug_span!("sonatina.parse.ast").entered();
        ast::parse(input)?
    };

    let module_ctx = module_ctx_from_triple(ast.target.unwrap());
    let module_ctx = match ast.evm_fixed_memory_limit {
        Some(limit) => module_ctx.with_evm_fixed_memory_limit(limit),
        None => module_ctx,
    };
    let mut builder = ModuleBuilder::new(module_ctx);

    let mut ctx = BuildCtx::default();

    {
        let _span = debug_span!("sonatina.parse.declare_type_placeholders").entered();
        for st in &ast.struct_types {
            builder.declare_struct_type(&st.name.0, &[], false);
        }
        for enum_ in &ast.enum_types {
            builder.declare_enum_type(&enum_.name.0, &[], ir::types::EnumReprHint::Default);
        }
    }

    {
        let _span = debug_span!("sonatina.parse.define_structs").entered();
        for st in &ast.struct_types {
            let fields = st
                .fields
                .iter()
                .map(|t| ctx.type_(&builder, t))
                .collect::<Vec<_>>();
            builder.update_struct_fields(&st.name.0, &fields);
        }
    }

    {
        let _span = debug_span!("sonatina.parse.define_enums").entered();
        for enum_ in &ast.enum_types {
            let variants = enum_
                .variants
                .iter()
                .map(|variant| ir::types::VariantData {
                    name: variant.name.0.to_string(),
                    explicit_discriminant: None,
                    fields: variant
                        .fields
                        .iter()
                        .map(|t| ctx.type_(&builder, t))
                        .collect(),
                })
                .collect::<Vec<_>>();
            builder.update_enum_variants(
                &enum_.name.0,
                &variants,
                ir::types::EnumReprHint::Default,
            );
        }
    }

    {
        let _span = debug_span!("sonatina.parse.declare_globals").entered();
        for gv in ast.declared_gvs {
            ctx.declare_gv(&builder, &gv);
        }
    }

    {
        let _span = debug_span!("sonatina.parse.declare_declared_functions").entered();
        for func in ast.declared_functions {
            if !ctx.check_duplicated_func(&builder, &func.name) {
                continue;
            }

            let params = func
                .params
                .iter()
                .map(|param| ctx.type_(&builder, &param.ty))
                .collect::<Vec<_>>();
            let ret_tys = ctx.ret_tys(&builder, &func.ret_types);

            let mut sig = Signature::new(&func.name.name, func.linkage, &params, &ret_tys);
            sig.set_variadic(func.variadic);
            for (idx, param) in func.params.iter().enumerate() {
                if param.nocapture {
                    sig.set_nocapture_arg(idx);
                }
                if param.readonly {
                    sig.set_readonly_arg(idx);
                }
            }

            // Safe to unwrap: function name checked for duplicate above
            let func_ref = builder.declare_function(sig).unwrap();
            builder.ctx.set_inline_hint(func_ref, func.inline_hint);
            if func.cold {
                builder.ctx.set_func_hints(func_ref, FuncHints::COLD);
            }
        }
    }

    let defined_func_ids = {
        let _span = debug_span!("sonatina.parse.declare_defined_functions").entered();
        ast.functions
            .iter()
            .map(|func| {
                if !ctx.check_duplicated_func(&builder, &func.signature.name) {
                    return None;
                }

                let sig = &func.signature;
                let args = sig
                    .params
                    .iter()
                    .map(|param| ctx.type_(&builder, &param.decl.1))
                    .collect::<Vec<_>>();

                let ret_tys = ctx.ret_tys(&builder, &sig.ret_types);
                let params = &sig.params;
                let mut sig = Signature::new(&sig.name.name, sig.linkage, &args, &ret_tys);
                for (idx, param) in params.iter().enumerate() {
                    if param.nocapture {
                        sig.set_nocapture_arg(idx);
                    }
                    if param.readonly {
                        sig.set_readonly_arg(idx);
                    }
                }

                // Safe to unwrap: function name checked for duplicate above
                let func_ref = builder.declare_function(sig).unwrap();
                builder
                    .ctx
                    .set_inline_hint(func_ref, func.signature.inline_hint);
                if func.signature.cold {
                    builder.ctx.set_func_hints(func_ref, FuncHints::COLD);
                }
                Some(func_ref)
            })
            .collect::<Vec<_>>()
    };
    let func_order = defined_func_ids.iter().flatten().copied().collect();

    let mut func_comments = SecondaryMap::default();

    {
        let _span = debug_span!("sonatina.parse.build_functions").entered();
        for (func, id) in ast.functions.into_iter().zip(defined_func_ids) {
            let Some(id) = id else {
                continue;
            };
            ctx.build_func(builder.func_builder(id), id, &func);

            func_comments[id] = func.comments;
        }
    }

    {
        let _span = debug_span!("sonatina.parse.lower_objects").entered();
        for obj_def in ast.objects {
            let name = obj_def.object.name.0.clone();

            if let Some(object) = ctx.lower_object(&builder, obj_def.object, obj_def.span)
                && builder.declare_object(object).is_err()
            {
                ctx.errors
                    .push(Error::DuplicatedDeclaration(name, obj_def.span));
            }
        }
    }

    if !ctx.errors.is_empty() {
        return Err(ctx.errors);
    }

    let module = {
        let _span = debug_span!("sonatina.parse.build_module").entered();
        builder.build()
    };
    Ok(ParsedModule {
        module,
        debug: DebugInfo {
            func_order,
            module_comments: ast.comments,
            func_comments,
            value_names: ctx.value_names,
        },
    })
}

pub struct DebugInfo {
    pub func_order: Vec<FuncRef>,
    pub module_comments: Vec<String>,
    pub func_comments: SecondaryMap<FuncRef, Vec<String>>,
    pub value_names: FxHashMap<FuncRef, Bimap<ir::ValueId, SmolStr>>,
}

impl DebugInfo {
    pub fn value(&self, func: FuncRef, name: &str) -> Option<ir::ValueId> {
        self.value_names.get(&func)?.get_by_right(name).copied()
    }
}

impl DebugProvider for DebugInfo {
    fn value_name(&self, _func: &Function, func_ref: FuncRef, value: ir::ValueId) -> Option<&str> {
        let names = self.value_names.get(&func_ref)?;
        names.get_by_left(&value).map(|s| s.as_str())
    }
}

#[derive(Default)]
struct BuildCtx {
    errors: Vec<Error>,
    blocks: FxHashSet<ir::BlockId>,
    value_names: FxHashMap<FuncRef, Bimap<ir::ValueId, SmolStr>>,
    func_value_names: Bimap<ir::ValueId, SmolStr>,
}

impl BuildCtx {
    fn enum_variant(
        &mut self,
        mb: &ModuleBuilder,
        enum_ty: ir::Type,
        variant: &ast::VariantName,
        span: Span,
    ) -> ir::types::EnumVariantRef {
        let ir::Type::Compound(cmpd_ref) = enum_ty else {
            self.errors.push(Error::TypeError {
                expected: "enum type".to_string(),
                span,
            });
            return ir::types::EnumVariantRef::new(ir::types::CompoundTypeRef::from_u32(0), 0);
        };

        mb.ctx
            .with_ty_store(|store| store.enum_variant_ref(cmpd_ref, &variant.0))
            .unwrap_or_else(|| {
                self.errors.push(Error::Undefined(
                    UndefinedKind::Variant(variant.0.clone()),
                    span,
                ));
                ir::types::EnumVariantRef::new(cmpd_ref, 0)
            })
    }

    fn build_func(
        &mut self,
        mut fb: FunctionBuilder<InstInserter>,
        func_ref: FuncRef,
        func: &ast::Func,
    ) {
        self.blocks.clear();
        let mut assign_result_values: Vec<SmallVec<[Option<ir::ValueId>; 2]>> = Vec::new();

        for (i, param) in func.signature.params.iter().enumerate() {
            let value = fb.func.arg_values[i];
            self.name_value(value, &param.decl.0);
            if param.noalias {
                fb.func.set_noalias_arg(value);
            }
        }

        for stmt in func.blocks.iter().flat_map(|b| b.stmts.iter()) {
            if let StmtKind::Assign(values, _) = &stmt.kind {
                let declared_values: SmallVec<[Option<ir::ValueId>; 2]> = values
                    .iter()
                    .map(|ValueDeclaration(name, ty)| {
                        let ty = self.type_(&fb.module_builder, ty);
                        self.declare_value(&mut fb.func, name, ty)
                    })
                    .collect();
                assign_result_values.push(declared_values);
            }
        }
        let mut assign_result_values = assign_result_values.into_iter();

        // collect all defined block ids
        self.blocks
            .extend(func.blocks.iter().map(|b| ir::BlockId(b.id())));
        if let Some(max) = self.blocks.iter().max() {
            while fb.func.dfg.blocks.len() <= max.0 as usize {
                let block = fb.cursor.make_block(&mut fb.func);
                // Reserve textual IDs without introducing live blocks for gaps.
                if !self.blocks.contains(&block) {
                    fb.func.dfg.delete_block(block);
                }
            }
        }

        for block in &func.blocks {
            let block_id = ir::BlockId(block.id());
            fb.cursor.append_block(&mut fb.func, block_id);
            fb.cursor.set_location(CursorLocation::BlockTop(block_id));

            for stmt in &block.stmts {
                let inst_id = match &stmt.kind {
                    ast::StmtKind::Assign(values, ast_inst) => {
                        let declared_values = assign_result_values
                            .next()
                            .expect("predeclared assignment values must exist");
                        let inst: Box<dyn ir::Inst> =
                            match InstBuild::build(self, &mut fb, ast_inst) {
                                Ok(inst) => inst,
                                Err(err) => {
                                    self.errors.push(*err);
                                    continue;
                                }
                            };

                        let inst_id = fb.cursor.insert_inst_data_dyn(&mut fb.func, inst);
                        let result_values: SmallVec<[ir::ValueId; 2]> = values
                            .iter()
                            .zip(declared_values)
                            .enumerate()
                            .filter_map(|(result_idx, (ValueDeclaration(_, type_), value))| {
                                let value = value?;
                                let ty = self.type_(&fb.module_builder, type_);
                                fb.func.dfg.values[value] = ir::Value::Inst {
                                    inst: inst_id,
                                    result_idx: result_idx
                                        .try_into()
                                        .expect("too many instruction results"),
                                    ty,
                                };
                                Some(value)
                            })
                            .collect();
                        fb.cursor
                            .attach_results(&mut fb.func, inst_id, &result_values);
                        inst_id
                    }

                    ast::StmtKind::Inst(ast_inst) => {
                        let inst = match InstBuild::build(self, &mut fb, ast_inst) {
                            Ok(inst) => inst,
                            Err(err) => {
                                self.errors.push(*err);
                                continue;
                            }
                        };

                        fb.cursor.insert_inst_data_dyn(&mut fb.func, inst)
                    }
                };
                fb.cursor.set_location(CursorLocation::At(inst_id));
            }
        }

        let names = std::mem::take(&mut self.func_value_names);
        self.value_names.insert(func_ref, names);
        fb.seal_all();
        fb.finish();
    }

    fn func_ref(&mut self, mb: &mut ModuleBuilder, name: &ast::FunctionName) -> FuncRef {
        mb.lookup_func(&name.name).unwrap_or_else(|| {
            self.errors.push(Error::Undefined(
                UndefinedKind::Func(name.name.clone()),
                name.span,
            ));
            FuncRef::from_u32(0)
        })
    }

    fn block(&mut self, b: &ast::BlockId) -> ir::BlockId {
        let block = ir::BlockId(b.id.unwrap());
        if !self.blocks.contains(&block) {
            self.errors
                .push(Error::Undefined(UndefinedKind::Block(block), b.span));
        }
        block
    }

    fn declare_value(
        &mut self,
        func: &mut ir::Function,
        name: &ast::ValueName,
        ty: ir::Type,
    ) -> Option<ir::ValueId> {
        // Abusing Immediate here; we just need a dummy value with a given type.
        // The Value will be replaced when create the Inst that defines the value.
        let value = func.dfg.make_value(ir::Value::Immediate {
            imm: ir::Immediate::I128(424242),
            ty,
        });
        if self
            .func_value_names
            .insert_no_overwrite(value, name.string.clone())
            .is_err()
        {
            self.errors
                .push(Error::DuplicateValueName(name.string.clone(), name.span));
            None
        } else {
            Some(value)
        }
    }

    fn name_value(&mut self, value: ir::ValueId, name: &ast::ValueName) {
        if self.func_value_names.contains_right(&name.string) {
            self.errors
                .push(Error::DuplicateValueName(name.string.clone(), name.span));
        }
        self.func_value_names.insert(value, name.string.clone());
    }

    fn value(&mut self, fb: &mut FunctionBuilder<InstInserter>, val: &ast::Value) -> ir::ValueId {
        match &val.kind {
            ast::ValueKind::Immediate(imm) => fb.make_imm_value(*imm),
            ast::ValueKind::EnumTagImmediate { enum_ty, value } => fb.make_imm_value(
                fb.module_builder
                    .lookup_enum(&enum_ty.0)
                    .map(|enum_ty| ir::Immediate::EnumTag {
                        enum_ty,
                        value: *value,
                    })
                    .unwrap_or_else(|| {
                        self.errors.push(Error::Undefined(
                            UndefinedKind::Type(enum_ty.0.clone()),
                            val.span,
                        ));
                        ir::Immediate::I256(I256::zero())
                    }),
            ),
            ast::ValueKind::Named(name) => self
                .func_value_names
                .get_by_right(&name.string)
                .copied()
                .unwrap_or_else(|| {
                    self.errors.push(Error::Undefined(
                        UndefinedKind::Value(name.string.clone()),
                        name.span,
                    ));
                    ir::ValueId(0)
                }),
            ast::ValueKind::Zero(ty) => {
                let ty = self.type_(&fb.module_builder, ty);
                fb.make_zero_value(ty)
            }
            ast::ValueKind::Global(name) => {
                let Some(gv) = fb.module_builder.lookup_gv(&name.string) else {
                    self.errors.push(Error::Undefined(
                        UndefinedKind::Value(name.string.clone()),
                        val.span,
                    ));
                    return ir::ValueId(0);
                };

                fb.make_global_value(gv)
            }

            ast::ValueKind::Error => unreachable!(),
        }
    }

    fn type_(&mut self, mb: &ModuleBuilder, t: &ast::Type) -> ir::Type {
        match &t.kind {
            ast::TypeKind::Int(i) => (*i).into(),
            ast::TypeKind::Ptr(t) => {
                let t = self.type_(mb, t);
                mb.ptr_type(t)
            }
            ast::TypeKind::ObjRef(t) => {
                let t = self.type_(mb, t);
                mb.objref_type(t)
            }
            ast::TypeKind::ConstRef(t) => {
                let t = self.type_(mb, t);
                mb.constref_type(t)
            }
            ast::TypeKind::EnumTag(name) => mb
                .lookup_enum(&name.0)
                .map(ir::Type::EnumTag)
                .unwrap_or_else(|| {
                    self.errors.push(Error::Undefined(
                        UndefinedKind::Type(name.0.clone()),
                        t.span,
                    ));
                    ir::Type::Unit
                }),
            ast::TypeKind::Array(t, n) => {
                let elem = self.type_(mb, t);
                mb.declare_array_type(elem, *n)
            }
            ast::TypeKind::Unit => ir::Type::Unit,
            ast::TypeKind::Named(name) => mb
                .lookup_named_type(name)
                .map(Type::Compound)
                .unwrap_or_else(|| {
                    self.errors
                        .push(Error::Undefined(UndefinedKind::Type(name.clone()), t.span));
                    ir::Type::Unit
                }),

            ast::TypeKind::Func { args, ret_tys } => {
                let args: Vec<_> = args.iter().map(|t| self.type_(mb, t)).collect();
                let ret_tys = self.ret_tys(mb, ret_tys);
                mb.declare_func_type(&args, &ret_tys)
            }

            ast::TypeKind::Error => unreachable!(),
        }
    }

    fn check_duplicated_func(&mut self, mb: &ModuleBuilder, name: &ast::FunctionName) -> bool {
        if mb.lookup_func(&name.name).is_some() {
            self.errors
                .push(Error::DuplicatedDeclaration(name.name.clone(), name.span));
            false
        } else {
            true
        }
    }

    fn ret_tys(&mut self, mb: &ModuleBuilder, ret_tys: &[ast::Type]) -> Vec<ir::Type> {
        let ret_tys: Vec<_> = ret_tys.iter().map(|ty| self.type_(mb, ty)).collect();
        if ret_tys.as_slice() == [ir::Type::Unit] {
            vec![]
        } else {
            ret_tys
        }
    }

    fn declare_gv(
        &mut self,
        mb: &ModuleBuilder,
        ast_gv: &ast::GlobalVariable,
    ) -> GlobalVariableRef {
        let name = &ast_gv.name.string;
        if let Some(gv) = mb.lookup_gv(name) {
            self.errors
                .push(Error::DuplicatedDeclaration(name.clone(), ast_gv.name.span));
            return gv;
        }

        let ty = self.type_(mb, &ast_gv.ty);
        let linkage = ast_gv.linkage;
        let is_const = ast_gv.is_const;
        let init = ast_gv
            .init
            .as_ref()
            .and_then(|init| self.gv_initializer(mb, init, ty));
        let data = GlobalVariableData::new(name.to_string(), ty, linkage, is_const, init);
        mb.declare_gv(data)
    }

    fn gv_initializer(
        &mut self,
        mb: &ModuleBuilder,
        init: &ast::GvInitializer,
        ty: Type,
    ) -> Option<GvInitializer> {
        let mut type_error = |ty: Type| {
            let ty = ty.dump_string(&mb.ctx);
            self.errors.push(Error::TypeError {
                expected: ty,
                span: init.span,
            });
        };

        match &init.kind {
            ast::GvInitializerKind::FloatDecimal(text) => {
                let imm = match ty {
                    Type::F32 => text
                        .parse::<f32>()
                        .ok()
                        .map(|value| Immediate::F32(value.to_bits())),
                    Type::F64 => text
                        .parse::<f64>()
                        .ok()
                        .map(|value| Immediate::F64(value.to_bits())),
                    _ => {
                        type_error(ty);
                        return None;
                    }
                };
                match imm {
                    Some(imm) => Some(GvInitializer::Immediate(imm)),
                    None => {
                        self.errors.push(Error::NumberOutOfBounds(init.span));
                        None
                    }
                }
            }
            ast::GvInitializerKind::Hex(imm) if ty.is_float() => {
                let bits = imm.as_i256().to_u256();
                let float = match ty {
                    Type::F32 if bits <= u32::MAX.into() => Some(Immediate::F32(bits.low_u32())),
                    Type::F64 if bits <= u64::MAX.into() => Some(Immediate::F64(bits.low_u64())),
                    Type::F32 | Type::F64 => None,
                    _ => unreachable!(),
                };
                match float {
                    Some(imm) => Some(GvInitializer::Immediate(imm)),
                    None => {
                        self.errors.push(Error::ImmediateOutOfRange {
                            ty: ty.dump_string(&mb.ctx),
                            span: init.span,
                        });
                        None
                    }
                }
            }
            ast::GvInitializerKind::Immediate(imm) | ast::GvInitializerKind::Hex(imm) => {
                if ty.is_float() {
                    type_error(ty);
                    return None;
                }
                let ty = if ty.is_integral() {
                    ty
                } else if ty.is_pointer(&mb.ctx) {
                    mb.ctx.type_layout.pointer_repl()
                } else {
                    type_error(ty);
                    return None;
                };

                let inner = imm.as_i256();
                if !integer_fits(inner, ty) {
                    self.errors.push(Error::ImmediateOutOfRange {
                        ty: ty.dump_string(&mb.ctx),
                        span: init.span,
                    });
                    return None;
                }
                let imm = Immediate::from_i256(inner, ty);
                Some(GvInitializer::Immediate(imm))
            }

            ast::GvInitializerKind::Array(arr) => {
                let Some((ty, len)) = mb.ctx.with_ty_store(|s| s.array_def(ty)) else {
                    type_error(ty);
                    return None;
                };

                if arr.len() != len {
                    type_error(ty);
                    return None;
                }

                let elems = arr
                    .iter()
                    .map(|elem| self.gv_initializer(mb, elem, ty))
                    .collect::<Option<Vec<_>>>()?;
                Some(GvInitializer::make_array(elems))
            }

            ast::GvInitializerKind::Struct(fields) => {
                let Some(s_data) = mb.ctx.with_ty_store(|s| s.struct_def(ty).cloned()) else {
                    type_error(ty);
                    return None;
                };

                if fields.len() != s_data.fields.len() {
                    type_error(ty);
                    return None;
                }

                let elems = fields
                    .iter()
                    .zip(s_data.fields)
                    .map(|(elem, field_ty)| self.gv_initializer(mb, elem, field_ty))
                    .collect::<Option<Vec<_>>>()?;
                Some(GvInitializer::make_struct(elems))
            }

            &ast::GvInitializerKind::Error => {
                unreachable!();
            }
        }
    }

    fn lower_object(
        &mut self,
        mb: &ModuleBuilder,
        object: crate::objects::Object,
        span: Span,
    ) -> Option<ir::Object> {
        let mut has_error = false;

        let mut sections = Vec::with_capacity(object.sections.len());
        for section in object.sections {
            let mut directives = Vec::with_capacity(section.directives.len());
            for directive in section.directives {
                let lowered = match directive {
                    crate::objects::Directive::Entry(name) => {
                        match mb.lookup_func(name.0.as_str()) {
                            Some(func) => ir::object::Directive::Entry(func),
                            None => {
                                self.errors.push(Error::Undefined(
                                    UndefinedKind::Func(name.0.clone()),
                                    span,
                                ));
                                has_error = true;
                                ir::object::Directive::Entry(FuncRef::from_u32(0))
                            }
                        }
                    }
                    crate::objects::Directive::Include(name) => {
                        match mb.lookup_func(name.0.as_str()) {
                            Some(func) => ir::object::Directive::Include(func),
                            None => {
                                self.errors.push(Error::Undefined(
                                    UndefinedKind::Func(name.0.clone()),
                                    span,
                                ));
                                has_error = true;
                                ir::object::Directive::Include(FuncRef::from_u32(0))
                            }
                        }
                    }
                    crate::objects::Directive::Data(name) => match mb.lookup_gv(name.0.as_str()) {
                        Some(gv) => ir::object::Directive::Data(gv),
                        None => {
                            self.errors
                                .push(Error::Undefined(UndefinedKind::Value(name.0.clone()), span));
                            has_error = true;
                            ir::object::Directive::Data(GlobalVariableRef::from_u32(0))
                        }
                    },
                    crate::objects::Directive::Embed(embed) => ir::object::Directive::Embed(embed),
                    crate::objects::Directive::Trailer(name) => {
                        match mb.lookup_gv(name.0.as_str()) {
                            Some(gv) => ir::object::Directive::Trailer(gv),
                            None => {
                                self.errors.push(Error::Undefined(
                                    UndefinedKind::Value(name.0.clone()),
                                    span,
                                ));
                                has_error = true;
                                ir::object::Directive::Trailer(GlobalVariableRef::from_u32(0))
                            }
                        }
                    }
                };
                directives.push(lowered);
            }

            sections.push(ir::object::Section {
                name: section.name,
                directives,
            });
        }

        if has_error {
            return None;
        }

        Some(ir::object::Object {
            name: object.name,
            sections,
        })
    }
}

// TODO: Temporary stopgap solution.
// We need to have a proper ISA builder in the near future.
/// Returns true if `val` is representable in the integer type `ty`, either as a
/// signed value (`-2^(n-1)..2^(n-1)`) or as an unsigned value (`0..2^n`), matching
/// how function-body literals are accepted. Non-integer types are not checked here.
fn integer_fits(val: I256, ty: Type) -> bool {
    let bits: u32 = match ty {
        Type::I1 => 1,
        Type::I8 => 8,
        Type::I16 => 16,
        Type::I32 => 32,
        Type::I64 => 64,
        Type::I128 => 128,
        _ => return true,
    };
    let one = ir::U256::one();
    let half = one << (bits - 1);
    if val.is_negative() {
        val >= I256::make_negative(half)
    } else {
        val <= I256::from_u256((one << bits) - one)
    }
}

fn module_ctx_from_triple(triple: TargetTriple) -> ModuleCtx {
    match triple.architecture {
        Architecture::Evm => {
            let isa = Evm::new(triple);
            ModuleCtx::new(&isa)
        }
        Architecture::X86_64 | Architecture::Aarch64 | Architecture::Riscv64im => {
            let isa = ir::isa::native::Native::new(triple);
            ModuleCtx::new(&isa)
        }
        Architecture::Wasm32 => {
            let isa = ir::isa::wasm32::Wasm32::new(triple);
            ModuleCtx::new(&isa)
        }
        Architecture::Shader => ModuleCtx::new(&ir::isa::shader::Shader::new(triple)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir::ir_writer::ModuleWriter;

    #[test]
    fn wasm32_target_selects_32_bit_pointers() {
        let parsed = parse_module(
            r#"
target = "wasm32-unknown-native"
func public %f(v0.i32) -> i32 {
    block0:
        return v0;
}
"#,
        )
        .expect("a wasm32 module should parse");
        assert_eq!(parsed.module.ctx.type_layout.pointer_repl(), ir::Type::I32);
    }

    #[test]
    fn shader_target_selects_the_private_arena() {
        let parsed = parse_module(
            r#"
target = "shader-unknown-unknown"
func public %f(v0.i32) -> i32 {
    block0:
        return v0;
}
"#,
        )
        .expect("a shader module should parse");
        assert_eq!(parsed.module.ctx.type_layout.pointer_repl(), ir::Type::I32);
        let spaces = parsed.module.ctx.address_spaces();
        assert_eq!(spaces.desc(spaces.default_space()).name, "private_arena");
        assert!(TargetTriple::parse("shader-unknown-native").is_err());
    }

    #[test]
    fn evm_fixed_memory_limit_round_trips() {
        let source = "target = \"evm-ethereum-osaka\"\nevm_fixed_memory_limit = 0x24\n";
        let parsed = parse_module(source).unwrap();
        assert_eq!(parsed.module.ctx.evm_fixed_memory_limit(), Some(0x24));
        let written = ModuleWriter::new(&parsed.module).dump_string();
        assert!(
            written.contains("evm_fixed_memory_limit = 0x24\n"),
            "{written}"
        );
        let reparsed = parse_module(&written).unwrap();
        assert_eq!(reparsed.module.ctx.evm_fixed_memory_limit(), Some(0x24));

        let decimal = parse_module("target = \"evm-ethereum-osaka\"\nevm_fixed_memory_limit = 0\n");
        assert_eq!(
            decimal.unwrap().module.ctx.evm_fixed_memory_limit(),
            Some(0)
        );
        let undeclared = parse_module("target = \"evm-ethereum-osaka\"\n").unwrap();
        assert_eq!(undeclared.module.ctx.evm_fixed_memory_limit(), None);
        assert!(
            !ModuleWriter::new(&undeclared.module)
                .dump_string()
                .contains("evm_fixed_memory_limit")
        );
    }

    #[test]
    fn evm_fixed_memory_limit_must_end_within_u32_words() {
        for limit in ["0xffffffe1", "4294967296"] {
            let source =
                format!("target = \"evm-ethereum-osaka\"\nevm_fixed_memory_limit = {limit}\n");
            let errors = parse_module(&source).err().expect("limit out of bounds");
            assert!(
                matches!(errors[..], [Error::NumberOutOfBounds(_)]),
                "{limit}: {errors:?}"
            );
        }
        let source = "target = \"evm-ethereum-osaka\"\nevm_fixed_memory_limit = 0xffffffe0\n";
        assert_eq!(
            parse_module(source)
                .unwrap()
                .module
                .ctx
                .evm_fixed_memory_limit(),
            Some(0xffff_ffe0)
        );
    }

    #[test]
    fn missing_blocks_within_reserved_slots_are_undefined() {
        for inst in [
            "jump block3;",
            "br 1.i1 block9 block3;",
            "br_table 0.i32 block9 (1.i32 block3);",
            "v0.i32 = phi (1.i32 block3);\n        jump block9;",
        ] {
            let source = format!(
                r#"
target = "evm-ethereum-london"
func public %f() {{
    block1:
        {inst}
    block9:
        return;
}}
"#
            );
            let errors = parse_module(&source).err().expect("block3 is not declared");
            assert_eq!(errors.len(), 1, "{errors:?}");
            let Error::Undefined(UndefinedKind::Block(block), span) = &errors[0] else {
                panic!("expected an undefined block diagnostic: {errors:?}");
            };
            assert_eq!(block.as_u32(), 3);
            assert_eq!(&source[span.0 as usize..span.1 as usize], "block3");
        }
    }

    fn inst_arity_error(input: &str) -> (ir::InstArity, usize) {
        let errors = match parse_module(input) {
            Ok(_) => panic!("expected parser error"),
            Err(errors) => errors,
        };
        errors
            .into_iter()
            .find_map(|err| match err {
                Error::InstArgNumMismatch {
                    expected, actual, ..
                } => Some((expected, actual)),
                _ => None,
            })
            .expect("expected arity mismatch error")
    }

    fn has_unexpected_trailing_inst_arg(input: &str) -> bool {
        let errors = match parse_module(input) {
            Ok(_) => panic!("expected parser error"),
            Err(errors) => errors,
        };
        errors
            .into_iter()
            .any(|err| matches!(err, Error::UnexpectedTrailingInstArg(..)))
    }

    #[test]
    fn test_duplicate_name_identical_signature_should_fail() {
        let s = r#"
target = "evm-ethereum-london"

func public %foo() -> unit {
    block0:
        return;
}

func public %foo() -> unit {
    block 0:
        return;
}
"#;

        assert!(parse_module(s).is_err());
    }

    #[test]
    fn test_duplicate_name_diff_params_should_fail() {
        let s = r#"
target = "evm-ethereum-london"

func public %foo() -> unit {
    block0:
        return;
}

func public %foo(v0.i8) -> unit {
    block 0:
        return;
}
"#;

        assert!(parse_module(s).is_err());
    }

    #[test]
    fn test_enumtag_immediates_parse() {
        let s = r#"
target = "evm-ethereum-london"

type @E = enum {
    #A,
    #B,
};

func public %entry(v0.enumtag(@E)) -> unit {
    block0:
        br_table v0 block2 (1.enumtag(@E) block1) (0.enumtag(@E) block2);
    block1:
        return;
    block2:
        return;
}
"#;

        assert!(parse_module(s).is_ok());
    }

    #[test]
    fn test_compact_hash_comments_parse_outside_enum_declarations() {
        let s = r#"
target = "evm-ethereum-london"

#legacy_module_note
type @E = enum {
    #A,
    #B,
};

#legacy_function_note
func public %entry(v0.enumtag(@E)) -> unit {
    block0:
        return;
}
"#;

        assert!(parse_module(s).is_ok());
    }

    #[test]
    fn test_duplicate_name_diff_args_constant_return_panic_order1() {
        let s = r#"
target = "evm-ethereum-london"

func public %foo() -> unit {
    block0:
        return;
}

func public %foo(v0.i8) -> i8 {
    block0:
        return 0.i8;
}
"#;

        assert!(parse_module(s).is_err());
    }

    #[test]
    fn test_duplicate_name_diff_args_constant_return_order2() {
        // Reversing the function declarations from the test above does not panic
        let s = r#"
target = "evm-ethereum-london"

func public %foo(v0.i8) -> i8 {
    block0:
        return 0.i8;
}

func public %foo() -> unit {
    block0:
        return;
}
"#;
        assert!(parse_module(s).is_err());
    }

    #[test]
    fn test_duplicate_tuple_result_names_should_fail_without_panicking() {
        let s = r#"
target = "evm-ethereum-london"

func public %foo(v0.i8, v1.i8) -> i8 {
    block0:
        (v2.i8, v2.i1) = uaddo v0, v1;
        return v0;
}
"#;

        assert!(parse_module(s).is_err());
    }

    #[test]
    fn test_duplicate_name_different_constant_returns_should_fail() {
        let s = r#"
target = "evm-ethereum-london"

func public %no_args() -> unit {
    block0:
        return 0.i8;
}

func public %no_args() -> i8 {
    block0:
        return 1.i8;
}
"#;

        assert!(parse_module(s).is_err());
    }

    #[test]
    fn test_duplicate_name_no_args_constant_return_should_fail() {
        let s = r#"
target = "evm-ethereum-london"

func public %no_args() -> unit {
    block0:
        return;
}

func public %no_args() -> i8 {
    block0:
        return 42.i8;
}
"#;

        assert!(parse_module(s).is_err());
    }

    #[test]
    fn foo() {
        let s = "
target = \"evm-ethereum-london\"

# sameln: func public %simple(v0.i8) -> i8 {
# nextln:     block0:
# nextln:         return 2.i8;
func public %simple(v0.i8) -> i8 {
    block0:
        v1.i8 = sub v0 1.i8;
        v2.i8 = evm_udiv v1 v0;
        return 2.i8;
}
";

        assert!(parse_module(s).is_ok());
    }

    #[test]
    fn test_sym_addr_sym_size_parse_and_write() {
        let s = r#"
target = "evm-ethereum-london"

global public i8 $foo = 0;

func public %main() {
    block0:
        v0.i256 = sym_addr %main;
        v1.i256 = sym_size %main;
        v2.i256 = sym_addr $foo;
        v3.i256 = sym_size $foo;
        v4.i256 = sym_addr &runtime;
        v5.i256 = sym_size &runtime;
        v6.i256 = sym_addr .;
        v7.i256 = sym_size .;
        return;
}
"#;

        let parsed = parse_module(s).unwrap();
        let mut w = ir::ir_writer::ModuleWriter::with_debug_provider(&parsed.module, &parsed.debug);
        let printed = w.dump_string();
        assert!(printed.contains("sym_addr %main"));
        assert!(printed.contains("sym_size %main"));
        assert!(printed.contains("sym_addr $foo"));
        assert!(printed.contains("sym_size $foo"));
        assert!(printed.contains("sym_addr &runtime"));
        assert!(printed.contains("sym_size &runtime"));
        assert!(printed.contains("sym_addr ."));
        assert!(printed.contains("sym_size ."));
    }

    #[test]
    fn test_br_table_requires_at_least_one_destination() {
        let s = r#"
target = "evm-ethereum-london"

func public %main() {
    block0:
        br_table 0.i32;
}
"#;

        assert!(parse_module(s).is_err());
    }

    #[test]
    fn test_call_requires_callee_argument() {
        let s = r#"
target = "evm-ethereum-london"

func public %main() {
    block0:
        call;
        return;
}
"#;

        let (expected, actual) = inst_arity_error(s);
        assert_eq!(expected, ir::InstArity::AtLeast(1));
        assert_eq!(actual, 0);
    }

    #[test]
    fn test_return_rejects_multiple_arguments() {
        let s = r#"
target = "evm-ethereum-london"

func public %main() {
    block0:
        return 0.i8 1.i8;
}
"#;

        assert!(has_unexpected_trailing_inst_arg(s));
    }

    #[test]
    fn test_multi_return_signatures_and_return_tuples_roundtrip() {
        let s = r#"
target = "evm-ethereum-london"

declare private %takes_cb(*(i32, i32) -> (i32, i1));

func private %pair_add(v0.i32, v1.i32) -> (i32, i1) {
    block0:
        (v2.i32, v3.i1) = uaddo v0 v1;
        return (v2, v3);
}

func public %caller(v0.i32, v1.i32) -> (i32, i1) {
    block0:
        (v2.i32, v3.i1) = call %pair_add v0 v1;
        return (v2, v3);
}
"#;

        let parsed = parse_module(s).unwrap();
        let pair_add = parsed
            .module
            .ctx
            .declared_funcs
            .iter()
            .find_map(|entry| (entry.value().name() == "pair_add").then(|| *entry.key()))
            .expect("pair_add should be declared");
        assert_eq!(
            parsed
                .module
                .ctx
                .func_sig(pair_add, |sig| sig.ret_tys().to_vec()),
            vec![ir::Type::I32, ir::Type::I1]
        );

        let mut w = ir::ir_writer::ModuleWriter::with_debug_provider(&parsed.module, &parsed.debug);
        let printed = w.dump_string();
        assert!(printed.contains("declare private %takes_cb(*(i32, i32) -> (i32, i1));"));
        assert!(printed.contains("func private %pair_add(v0.i32, v1.i32) -> (i32, i1) {"));
        assert!(printed.contains("(v2.i32, v3.i1) = call %pair_add v0 v1;"));
        assert!(printed.contains("return (v2, v3);"));
    }

    #[test]
    fn test_inline_hints_roundtrip() {
        let s = r#"
target = "evm-ethereum-london"

declare inline(never) private %decl(i32);

func inline private %hint(v0.i32) -> i32 {
    block0:
        return v0;
}

func inline(always) private %always(v0.i32) -> i32 {
    block0:
        return v0;
}

func inline(never) private %never(v0.i32) -> i32 {
    block0:
        return v0;
}
"#;

        let parsed = parse_module(s).unwrap();
        let hint_for = |name: &str| {
            parsed
                .module
                .ctx
                .declared_funcs
                .iter()
                .find_map(|entry| (entry.value().name() == name).then(|| *entry.key()))
                .map(|func_ref| parsed.module.ctx.inline_hint(func_ref))
                .expect("function should be declared")
        };
        assert_eq!(hint_for("decl"), ir::InlineHint::Never);
        assert_eq!(hint_for("hint"), ir::InlineHint::Inline);
        assert_eq!(hint_for("always"), ir::InlineHint::Always);
        assert_eq!(hint_for("never"), ir::InlineHint::Never);

        let mut w = ir::ir_writer::ModuleWriter::with_debug_provider(&parsed.module, &parsed.debug);
        let printed = w.dump_string();
        assert!(printed.contains("declare inline(never) private %decl(i32);"));
        assert!(printed.contains("func inline private %hint(v0.i32) -> i32 {"));
        assert!(printed.contains("func inline(always) private %always(v0.i32) -> i32 {"));
        assert!(printed.contains("func inline(never) private %never(v0.i32) -> i32 {"));

        let reparsed = parse_module(&printed).unwrap();
        let reparsed_hint_for = |name: &str| {
            reparsed
                .module
                .ctx
                .declared_funcs
                .iter()
                .find_map(|entry| (entry.value().name() == name).then(|| *entry.key()))
                .map(|func_ref| reparsed.module.ctx.inline_hint(func_ref))
                .expect("function should be declared")
        };
        assert_eq!(reparsed_hint_for("decl"), ir::InlineHint::Never);
        assert_eq!(reparsed_hint_for("hint"), ir::InlineHint::Inline);
        assert_eq!(reparsed_hint_for("always"), ir::InlineHint::Always);
        assert_eq!(reparsed_hint_for("never"), ir::InlineHint::Never);
    }

    #[test]
    fn test_cold_hint_roundtrip() {
        let s = r#"
target = "evm-ethereum-london"

declare cold external %fail(i32);
declare inline(never) cold private %decl(i32);

func cold private %slow(v0.i32) -> i32 {
    block0:
        return v0;
}

func inline(always) cold private %forced(v0.i32) -> i32 {
    block0:
        return v0;
}

func private %plain(v0.i32) -> i32 {
    block0:
        return v0;
}
"#;
        let hints_of = |module: &Module| {
            let mut hints: Vec<_> = module
                .ctx
                .declared_funcs
                .iter()
                .map(|entry| {
                    let func_ref = *entry.key();
                    (
                        entry.value().name().to_string(),
                        module.ctx.func_hints(func_ref),
                        module.ctx.has_func_hints(func_ref),
                    )
                })
                .collect();
            hints.sort_by(|a, b| a.0.cmp(&b.0));
            hints
        };
        let expected = |name: &str, hints| (name.to_string(), hints, hints != FuncHints::empty());
        let expected = vec![
            expected("decl", FuncHints::NOINLINE | FuncHints::COLD),
            expected("fail", FuncHints::COLD),
            expected("forced", FuncHints::ALWAYSINLINE | FuncHints::COLD),
            expected("plain", FuncHints::empty()),
            expected("slow", FuncHints::COLD),
        ];

        let parsed = parse_module(s).unwrap();
        assert_eq!(hints_of(&parsed.module), expected);

        let mut w = ir::ir_writer::ModuleWriter::with_debug_provider(&parsed.module, &parsed.debug);
        let printed = w.dump_string();
        assert!(printed.contains("declare cold external %fail(i32);"));
        assert!(printed.contains("declare inline(never) cold private %decl(i32);"));
        assert!(printed.contains("func cold private %slow(v0.i32) -> i32 {"));
        assert!(printed.contains("func inline(always) cold private %forced(v0.i32) -> i32 {"));
        assert!(printed.contains("func private %plain(v0.i32) -> i32 {"));

        assert_eq!(hints_of(&parse_module(&printed).unwrap().module), expected);
    }

    #[test]
    fn test_argument_marks_roundtrip() {
        let s = r#"
target = "evm-ethereum-osaka"

declare external %decl(nocapture readonly objref<i256>, readonly objref<i256>, i256);

func private %read(noalias nocapture readonly v0.objref<i256>, readonly v1.objref<i256>, nocapture v2.objref<i256>) -> i256 {
    block0:
        v3.i256 = obj.load v0;
        return v3;
}
"#;

        let marks = |source: &str| {
            let parsed = parse_module(source).unwrap();
            let marks = ["decl", "read"].map(|name| {
                let func = parsed
                    .module
                    .ctx
                    .declared_funcs
                    .iter()
                    .find_map(|entry| (entry.value().name() == name).then(|| *entry.key()))
                    .expect("function should be declared");
                parsed.module.ctx.func_sig(func, |sig| {
                    (
                        sig.nocapture_args().collect::<Vec<_>>(),
                        sig.readonly_args().collect::<Vec<_>>(),
                    )
                })
            });
            let printed =
                ir::ir_writer::ModuleWriter::with_debug_provider(&parsed.module, &parsed.debug)
                    .dump_string();
            (marks, printed)
        };
        let (parsed, printed) = marks(s);
        assert_eq!(parsed, [(vec![0], vec![0, 1]), (vec![0, 2], vec![0, 1])]);
        assert!(printed.contains(
            "declare external %decl(nocapture readonly objref<i256>, readonly objref<i256>, i256);"
        ));
        assert!(printed.contains(
            "func private %read(noalias nocapture readonly v0.objref<i256>, readonly v1.objref<i256>, nocapture v2.objref<i256>) -> i256 {"
        ));
        assert_eq!(marks(&printed), (parsed, printed.clone()));
    }

    #[test]
    fn test_variadic_declarations_roundtrip() {
        let s = r#"
target = "x86_64-unknown-native"

declare external %fcntl(i32, i32, ...) -> i32;
declare external %any(...);
declare external %fixed(i32);

func public %nonblock(v0.i32) -> i32 {
    block0:
        v1.i32 = call %fcntl v0 4.i32 2048.i32;
        call %any;
        return v1;
}
"#;
        let variadic = |source: &str| {
            let parsed = parse_module(source).unwrap();
            let flags = ["fcntl", "any", "fixed"].map(|name| {
                let func = parsed
                    .module
                    .ctx
                    .declared_funcs
                    .iter()
                    .find_map(|entry| (entry.value().name() == name).then(|| *entry.key()))
                    .expect("function should be declared");
                parsed.module.ctx.func_sig(func, ir::Signature::is_variadic)
            });
            let printed =
                ir::ir_writer::ModuleWriter::with_debug_provider(&parsed.module, &parsed.debug)
                    .dump_string();
            (flags, printed)
        };
        let (flags, printed) = variadic(s);
        assert_eq!(flags, [true, true, false]);
        assert!(printed.contains("declare external %fcntl(i32, i32, ...) -> i32;"));
        assert!(printed.contains("declare external %any(...);"));
        assert!(printed.contains("declare external %fixed(i32);"));
        assert!(printed.contains("v1.i32 = call %fcntl v0 4.i32 2048.i32;"));
        assert_eq!(variadic(&printed), (flags, printed.clone()));

        for misplaced in ["(..., i32)", "(i32, ..., ...)", "(i32, ...,)", "(i32 ...)"] {
            let source =
                format!("target = \"x86_64-unknown-native\"\n\ndeclare external %f{misplaced};\n");
            assert!(parse_module(&source).is_err(), "{misplaced}");
        }
    }

    #[test]
    fn test_dotted_object_ops_roundtrip() {
        let s = r#"
target = "evm-ethereum-london"

type @pair = {i256, [i256; 2]};

func private %ops(v0.i256, v1.i256, v2.i256) -> i256 {
    block0:
        v3.objref<@pair> = obj.alloc @pair;
        v4.objref<i256> = obj.proj v3 0.i8;
        v5.objref<[i256; 2]> = obj.proj v3 1.i8;
        v6.objref<i256> = obj.index v5 0.i8;
        obj.store v4 v0;
        obj.store v6 v1;
        v7.i256 = obj.load v6;
        v8.*@pair = obj.materialize.stack v3;
        v9.*i8 = mem.alloc_dynamic v2;
        return v7;
}
"#;

        let parsed = parse_module(s).unwrap();
        let mut w = ir::ir_writer::ModuleWriter::with_debug_provider(&parsed.module, &parsed.debug);
        let printed = w.dump_string();
        assert!(printed.contains("obj.alloc @pair"));
        assert!(printed.contains("obj.proj v3 0.i8"));
        assert!(printed.contains("obj.index v5 0.i8"));
        assert!(printed.contains("obj.store v4 v0"));
        assert!(printed.contains("obj.load v6"));
        assert!(printed.contains("obj.materialize.stack v3"));
        assert!(printed.contains("mem.alloc_dynamic v2"));
    }

    #[test]
    fn test_constref_and_const_ops_roundtrip() {
        let s = r#"
target = "evm-ethereum-london"

type @pair = {i256, [i256; 2]};

global private const @pair $pair = {10, [11, 12]};

func private %ops() -> i256 {
    block0:
        v0.constref<@pair> = const.ref $pair;
        v1.constref<[i256; 2]> = const.proj v0 1.i8;
        v2.constref<i256> = const.index v1 0.i8;
        v3.i256 = const.load v2;
        v4.objref<@pair> = obj.alloc @pair;
        v5.@pair = const.load v0;
        obj.store v4 v5;
        return v3;
}
"#;

        let parsed = parse_module(s).unwrap();
        let mut w = ir::ir_writer::ModuleWriter::with_debug_provider(&parsed.module, &parsed.debug);
        let printed = w.dump_string();
        assert!(printed.contains("constref<@pair>"), "{printed}");
        assert!(printed.contains("const.ref $pair"), "{printed}");
        assert!(printed.contains("const.proj v0 1.i8"), "{printed}");
        assert!(printed.contains("const.index v1 0.i8"), "{printed}");
        assert!(printed.contains("const.load v2"), "{printed}");
        assert!(printed.contains("v5.@pair = const.load v0"), "{printed}");
        assert!(printed.contains("obj.store v4 v5"), "{printed}");
    }

    #[test]
    fn test_parse_overflow_ops() {
        let s = r#"
target = "evm-ethereum-london"

func public %ops(v0.i32, v1.i32) -> unit {
    block0:
        (v2.i32, v3.i1) = saddo v0 v1;
        (v4.i32, v5.i1) = usubo v0 v1;
        (v6.i32, v7.i1) = ssubo v0 v1;
        (v8.i32, v9.i1) = umulo v0 v1;
        (v10.i32, v11.i1) = smulo v0 v1;
        (v12.i32, v13.i1) = snego v0;
        (v14.i32, v15.i1) = evm_udivo v0 v1;
        (v16.i32, v17.i1) = evm_sdivo v0 v1;
        (v18.i32, v19.i1) = evm_umodo v0 v1;
        (v20.i32, v21.i1) = evm_smodo v0 v1;
        return;
}
"#;

        assert!(parse_module(s).is_ok());
    }

    #[test]
    fn test_parse_module_includes_objects() {
        let s = r#"
target = "evm-ethereum-london"

func public %factory() {
    block0:
        return;
}

object @Factory {
  section runtime { entry %factory; }
}
"#;

        let parsed = parse_module(s).unwrap();
        assert_eq!(parsed.module.objects.len(), 1);
        assert!(parsed.module.objects.contains_key("Factory"));
        let mut w = ir::ir_writer::ModuleWriter::with_debug_provider(&parsed.module, &parsed.debug);
        let printed = w.dump_string();
        assert!(printed.contains("object @Factory"));
    }

    #[test]
    fn test_parse_module_duplicate_objects_should_fail() {
        let s = r#"
target = "evm-ethereum-london"

func public %factory() {
    block0:
        return;
}

object @Factory {
  section runtime { entry %factory; }
}

object @Factory {
  section runtime { entry %factory; }
}
"#;

        let errors = match parse_module(s) {
            Ok(_) => panic!("Expected duplicate object definition error"),
            Err(errors) => errors,
        };
        assert!(errors.iter().any(|e| matches!(
            e,
            Error::DuplicatedDeclaration(name, _) if name.as_str() == "Factory"
        )));
    }

    #[test]
    fn native_target_triples_parse() {
        for target in [
            "x86_64-unknown-native",
            "aarch64-unknown-native",
            "riscv64im-succinct-zkvm-elf",
        ] {
            let source = format!(
                r#"
target = "{target}"

func public %entry() -> unit {{
    block0:
        return;
}}
"#
            );
            assert!(parse_module(&source).is_ok(), "failed to parse {target}");
        }
    }
}
