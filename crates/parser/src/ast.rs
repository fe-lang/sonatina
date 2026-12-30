use std::str::FromStr;

// `Span`s aren't printed in the Debug output because the pest
// code locations differ on windows vs *nix, which breaks the ast tests.
use derive_more::Debug as Dbg;
use either::Either;
use hex::decode_to_slice;
use ir::{EmbedSymbol, I256, ObjectName, U256};
pub use ir::{Immediate, InlineHint, Linkage};
use pest::Parser as _;
use smol_str::SmolStr;
pub use sonatina_triple::{InvalidTriple, TargetTriple};

use super::{Error, syntax::Node};
use crate::{
    Span,
    objects::Object,
    syntax::{FromSyntax, Parser, Rule},
};

pub fn parse(input: &str) -> Result<Module, Vec<Error>> {
    match Parser::parse(Rule::module, input) {
        Err(err) => Err(vec![Error::SyntaxError(err)]),
        Ok(mut pairs) => {
            let pair = pairs.next().unwrap();
            debug_assert_eq!(pair.as_rule(), Rule::module);
            let mut node = Node::new(pair);

            let module = Module::from_syntax(&mut node);

            if node.errors.is_empty() {
                Ok(module)
            } else {
                Err(node.errors)
            }
        }
    }
}

#[derive(Debug)]
pub struct Module {
    pub target: Option<TargetTriple>,
    pub evm_fixed_memory_limit: Option<u32>,
    pub declared_functions: Vec<FuncDeclaration>,
    pub declared_gvs: Vec<GlobalVariable>,
    pub struct_types: Vec<Struct>,
    pub enum_types: Vec<Enum>,
    pub functions: Vec<Func>,
    pub objects: Vec<ObjectDefinition>,
    pub comments: Vec<String>,
}

#[derive(Dbg)]
pub struct ObjectDefinition {
    pub object: Object,
    #[debug(skip)]
    pub span: Span,
}

impl FromSyntax<Error> for Module {
    fn from_syntax(node: &mut Node<Error>) -> Self {
        let target = node.single(Rule::target_triple);
        let evm_fixed_memory_limit = node
            .single_opt::<FixedMemoryLimit>(Rule::evm_fixed_memory_limit)
            .and_then(|limit| limit.0);

        let module_comments = node.map_while(|p| {
            if p.as_rule() == Rule::COMMENT && p.as_str().starts_with("#!") {
                Either::Right(p.as_str().into())
            } else {
                Either::Left(p)
            }
        });

        let mut struct_types = vec![];
        let mut enum_types = vec![];
        let mut declared_functions = vec![];
        let mut declared_gvs = vec![];
        let mut functions = vec![];
        let mut objects = vec![];

        loop {
            let comments = node.map_while(|p| {
                if p.as_rule() == Rule::COMMENT {
                    Either::Right(p.as_str().to_string())
                } else {
                    Either::Left(p)
                }
            });

            if let Some(struct_) = node.single_opt(Rule::struct_declaration) {
                struct_types.push(struct_);
            } else if let Some(enum_) = node.single_opt(Rule::enum_declaration) {
                enum_types.push(enum_);
            } else if let Some(func) = node.single_opt(Rule::function_declaration) {
                declared_functions.push(func);
            } else if let Some(gv) = node.single_opt(Rule::gv_declaration) {
                declared_gvs.push(gv)
            } else {
                match node.single_opt::<Func>(Rule::function) {
                    Some(mut func) => {
                        func.comments = comments;
                        functions.push(func);
                    }
                    None => {
                        if let Some(obj) = node.single_opt(Rule::object_definition) {
                            objects.push(obj);
                        } else {
                            break;
                        }
                    }
                }
            }
        }

        Module {
            target,
            evm_fixed_memory_limit,
            declared_functions,
            declared_gvs,
            struct_types,
            enum_types,
            functions,
            objects,
            comments: module_comments,
        }
    }
}

impl FromSyntax<Error> for ObjectDefinition {
    fn from_syntax(node: &mut Node<Error>) -> Self {
        let obj_ident = node.get(Rule::object_identifier);
        let span = {
            let s = obj_ident.as_span();
            Span::from_range(s.start()..s.end())
        };

        let mut ident_node = Node::new(obj_ident);
        let name = ObjectName::from_syntax(&mut ident_node);

        let sections = node.multi(Rule::object_section);
        let object = Object { name, sections };
        ObjectDefinition { object, span }
    }
}

/// The value of an `evm_fixed_memory_limit = N` header line, if it fits in a `u32`.
struct FixedMemoryLimit(Option<u32>);

impl FromSyntax<Error> for FixedMemoryLimit {
    fn from_syntax(node: &mut Node<Error>) -> Self {
        node.descend();
        let limit = match node.txt.strip_prefix("0x") {
            Some(hex) => u32::from_str_radix(hex, 16),
            None => node.txt.parse(),
        }
        .ok()
        // The backend reserves the region up to the next word.
        .filter(|limit: &u32| limit.checked_next_multiple_of(32).is_some());
        if limit.is_none() {
            node.error(Error::NumberOutOfBounds(node.span));
        }
        FixedMemoryLimit(limit)
    }
}

impl FromSyntax<Error> for Option<TargetTriple> {
    fn from_syntax(node: &mut Node<Error>) -> Self {
        match TargetTriple::parse(node.txt) {
            Ok(t) => Some(t),
            Err(e) => {
                node.error(Error::InvalidTarget(e, node.span));
                None
            }
        }
    }
}

impl FromSyntax<Error> for SmolStr {
    fn from_syntax(node: &mut Node<Error>) -> Self {
        node.txt.into()
    }
}

#[derive(Debug)]
pub struct FuncDeclaration {
    pub linkage: Linkage,
    pub inline_hint: InlineHint,
    pub cold: bool,
    pub name: FunctionName,
    pub params: Vec<FuncParamType>,
    pub variadic: bool,
    pub ret_types: Vec<Type>,
}

#[derive(Debug)]
pub struct FuncParamType {
    pub nocapture: bool,
    pub readonly: bool,
    pub ty: Type,
}

impl FromSyntax<Error> for FuncParamType {
    fn from_syntax(node: &mut Node<Error>) -> Self {
        FuncParamType {
            nocapture: node.get_opt(Rule::nocapture).is_some(),
            readonly: node.get_opt(Rule::readonly).is_some(),
            ty: node.single(Rule::type_name),
        }
    }
}

impl FromSyntax<Error> for FuncDeclaration {
    fn from_syntax(node: &mut Node<Error>) -> Self {
        let linkage = node.parse_str(Rule::linkage);
        let (params, variadic) = node.descend_into(Rule::function_param_type_list, |n| {
            (
                n.multi(Rule::function_param_type),
                n.get_opt(Rule::variadic).is_some(),
            )
        });

        FuncDeclaration {
            linkage,
            inline_hint: node.single_opt(Rule::inline_hint).unwrap_or_default(),
            cold: node.get_opt(Rule::cold).is_some(),
            name: node.single(Rule::function_identifier),
            params,
            variadic,
            ret_types: node
                .descend_into_opt(Rule::function_ret_type, |n| n.multi(Rule::type_name))
                .unwrap_or_default(),
        }
    }
}

#[derive(Debug)]
pub struct GlobalVariable {
    pub name: GvName,
    pub ty: Type,
    pub linkage: Linkage,
    pub is_const: bool,
    pub init: Option<GvInitializer>,
}

impl FromSyntax<Error> for GlobalVariable {
    fn from_syntax(node: &mut Node<Error>) -> Self {
        let linkage = node.parse_str(Rule::linkage);
        Self {
            name: node.single(Rule::gv_identifier),
            ty: node.single(Rule::type_name),
            linkage,
            is_const: node.get_opt(Rule::gv_const).is_some(),
            init: node.single_opt(Rule::gv_initializer),
        }
    }
}

/// Doesn't include `%` prefix.
#[derive(Dbg)]
pub struct GvName {
    pub string: SmolStr,
    #[debug(skip)]
    pub span: Span,
}

impl FromSyntax<Error> for GvName {
    fn from_syntax(node: &mut Node<Error>) -> Self {
        Self {
            string: node.parse_str(Rule::gv_name),
            span: node.span,
        }
    }
}

#[derive(Dbg)]
pub struct GvInitializer {
    pub kind: GvInitializerKind,
    #[debug(skip)]
    pub span: Span,
}

impl FromSyntax<Error> for GvInitializer {
    fn from_syntax(node: &mut Node<Error>) -> Self {
        node.descend();
        let kind = match node.rule {
            Rule::gv_value_imm => {
                node.descend();
                match node.rule {
                    Rule::decimal => parse_i256_gv_value(node, node.txt, false),
                    Rule::hex => parse_i256_gv_value(node, node.txt, true),
                    Rule::float_decimal => GvInitializerKind::FloatDecimal(node.txt.to_string()),
                    _ => unreachable!(),
                }
            }

            Rule::gv_value_array => GvInitializerKind::Array(node.multi(Rule::gv_initializer)),
            Rule::gv_value_struct => GvInitializerKind::Struct(node.multi(Rule::gv_initializer)),
            _ => unreachable!(),
        };

        Self {
            kind,
            span: node.span,
        }
    }
}

#[derive(Debug)]
pub enum GvInitializerKind {
    Immediate(Immediate),
    Hex(Immediate),
    FloatDecimal(String),
    Array(Vec<GvInitializer>),
    Struct(Vec<GvInitializer>),
    Error,
}

impl From<Immediate> for GvInitializerKind {
    fn from(value: Immediate) -> Self {
        Self::Immediate(value)
    }
}

#[derive(Debug)]
pub struct Struct {
    pub name: StructName,
    pub fields: Vec<Type>,
    pub packed: bool,
}

impl FromSyntax<Error> for Struct {
    fn from_syntax(node: &mut Node<Error>) -> Self {
        let name = node.single(Rule::struct_identifier);
        node.descend();
        let (fields, packed) = match node.rule {
            Rule::normal_field_list => (node.multi(Rule::type_name), false),
            Rule::packed_field_list => (node.multi(Rule::type_name), true),
            _ => unreachable!(),
        };

        Self {
            name,
            fields,
            packed,
        }
    }
}

#[derive(Clone, Debug)]
pub struct StructName(pub SmolStr);

impl FromSyntax<Error> for StructName {
    fn from_syntax(node: &mut Node<Error>) -> Self {
        Self(node.single(Rule::struct_name))
    }
}

#[derive(Debug)]
pub struct Enum {
    pub name: StructName,
    pub variants: Vec<Variant>,
}

impl FromSyntax<Error> for Enum {
    fn from_syntax(node: &mut Node<Error>) -> Self {
        Self {
            name: node.single(Rule::struct_identifier),
            variants: node.descend_into(Rule::enum_variant_list, |n| n.multi(Rule::enum_variant)),
        }
    }
}

#[derive(Debug)]
pub struct Variant {
    pub name: VariantName,
    pub fields: Vec<Type>,
}

impl FromSyntax<Error> for Variant {
    fn from_syntax(node: &mut Node<Error>) -> Self {
        Self {
            name: node.single(Rule::variant_identifier),
            fields: node
                .descend_into_opt(Rule::enum_variant_fields, |n| n.multi(Rule::type_name))
                .unwrap_or_default(),
        }
    }
}

#[derive(Debug)]
pub struct VariantName(pub SmolStr);

impl FromSyntax<Error> for VariantName {
    fn from_syntax(node: &mut Node<Error>) -> Self {
        Self(node.single(Rule::variant_name))
    }
}

#[derive(Debug)]
pub struct Func {
    pub signature: FuncSignature,
    pub blocks: Vec<Block>,
    pub comments: Vec<String>,
}

impl FromSyntax<Error> for Func {
    fn from_syntax(node: &mut Node<Error>) -> Self {
        Func {
            signature: node.single(Rule::function_signature),
            blocks: node.multi(Rule::block),
            comments: vec![],
        }
    }
}

#[derive(Debug)]
pub struct FuncSignature {
    pub linkage: Linkage,
    pub inline_hint: InlineHint,
    pub cold: bool,
    pub name: FunctionName,
    pub params: Vec<FuncParam>,
    pub ret_types: Vec<Type>,
}

#[derive(Debug)]
pub struct FuncParam {
    pub noalias: bool,
    pub nocapture: bool,
    pub readonly: bool,
    pub decl: ValueDeclaration,
}

impl FromSyntax<Error> for FuncParam {
    fn from_syntax(node: &mut Node<Error>) -> Self {
        FuncParam {
            noalias: node.get_opt(Rule::noalias).is_some(),
            nocapture: node.get_opt(Rule::nocapture).is_some(),
            readonly: node.get_opt(Rule::readonly).is_some(),
            decl: node.single(Rule::value_declaration),
        }
    }
}

impl FromSyntax<Error> for FuncSignature {
    fn from_syntax(node: &mut Node<Error>) -> Self {
        let linkage = node.parse_str(Rule::linkage);

        FuncSignature {
            linkage,
            inline_hint: node.single_opt(Rule::inline_hint).unwrap_or_default(),
            cold: node.get_opt(Rule::cold).is_some(),
            name: node.single(Rule::function_identifier),
            params: node.descend_into(Rule::function_params, |n| n.multi(Rule::function_param)),
            ret_types: node
                .descend_into_opt(Rule::function_ret_type, |n| n.multi(Rule::type_name))
                .unwrap_or_default(),
        }
    }
}

impl FromSyntax<Error> for InlineHint {
    fn from_syntax(node: &mut Node<Error>) -> Self {
        match node.txt.trim() {
            "inline" => Self::Inline,
            "inline(always)" => Self::Always,
            "inline(never)" => Self::Never,
            _ => unreachable!("unexpected inline hint syntax: {}", node.txt),
        }
    }
}

/// Doesn't include `%` prefix.
#[derive(Dbg)]
pub struct FunctionName {
    pub name: SmolStr,
    #[debug(skip)]
    pub span: Span,
}

impl FromSyntax<Error> for FunctionName {
    fn from_syntax(node: &mut Node<Error>) -> Self {
        FunctionName {
            name: node.parse_str(Rule::function_name),
            span: node.span,
        }
    }
}

#[derive(Debug)]
pub struct Block {
    pub id: BlockId,
    pub stmts: Vec<Stmt>,
}

impl Block {
    pub fn id(&self) -> u32 {
        self.id.id.unwrap()
    }
}
impl FromSyntax<Error> for Block {
    fn from_syntax(node: &mut Node<Error>) -> Self {
        Self {
            id: node.single(Rule::block_ident),
            stmts: node.multi(Rule::stmt),
        }
    }
}

#[derive(Dbg)]
pub struct BlockId {
    pub id: Option<u32>,
    #[debug(skip)]
    pub span: Span,
}

impl FromSyntax<Error> for BlockId {
    fn from_syntax(node: &mut Node<Error>) -> Self {
        let span = node.span;
        node.descend();
        debug_assert_eq!(node.rule, Rule::block_number);
        let id = node.txt.parse().ok();
        if id.is_none() {
            node.error(Error::NumberOutOfBounds(node.span));
        }
        BlockId { id, span }
    }
}

#[derive(Dbg)]
pub struct Stmt {
    pub kind: StmtKind,
    #[debug(skip)]
    pub span: Span,
}

impl FromSyntax<Error> for Stmt {
    fn from_syntax(node: &mut Node<Error>) -> Self {
        node.descend();
        let kind = match node.rule {
            Rule::assign_stmt => {
                StmtKind::Assign(node.multi(Rule::value_declaration), node.single(Rule::inst))
            }
            Rule::inst_stmt => StmtKind::Inst(node.single(Rule::inst)),
            _ => unreachable!(),
        };

        Stmt {
            kind,
            span: node.span,
        }
    }
}

#[derive(Debug)]
pub enum StmtKind {
    Assign(Vec<ValueDeclaration>, Inst),
    Inst(Inst),
}

#[derive(Dbg)]
pub struct Inst {
    pub name: InstName,
    pub args: Vec<InstArg>,
    #[debug(skip)]
    pub span: Span,
}

impl FromSyntax<Error> for Inst {
    fn from_syntax(node: &mut Node<Error>) -> Self {
        let name = node.single(Rule::inst_name);
        let args = node.multi(Rule::inst_arg);
        Self {
            name,
            args,
            span: node.span,
        }
    }
}

#[derive(Dbg)]
pub struct InstName {
    pub name: SmolStr,
    #[debug(skip)]
    pub span: Span,
}

impl FromSyntax<Error> for InstName {
    fn from_syntax(node: &mut Node<Error>) -> Self {
        InstName {
            name: node.parse_str(Rule::inst_identifier),
            span: node.span,
        }
    }
}

#[derive(Dbg)]
pub struct InstArg {
    pub kind: InstArgKind,
    #[debug(skip)]
    pub span: Span,
}

impl InstArg {
    pub fn expect_value(&self) -> Result<&Value, Box<Error>> {
        if let InstArgKind::Value(value) = &self.kind {
            Ok(value)
        } else {
            Err(Box::new(Error::InstArgKindMismatch {
                expected: "value".into(),
                actual: self.kind.discriminant_name().into(),
                span: self.span,
            }))
        }
    }
}

impl<'a> TryFrom<&'a InstArg> for &'a Value {
    type Error = Box<Error>;

    fn try_from(arg: &'a InstArg) -> Result<Self, Self::Error> {
        if let InstArgKind::Value(value) = &arg.kind {
            Ok(value)
        } else {
            Err(Box::new(Error::InstArgKindMismatch {
                expected: "value".into(),
                actual: arg.kind.discriminant_name().into(),
                span: arg.span,
            }))
        }
    }
}

impl<'a> TryFrom<&'a InstArg> for &'a Type {
    type Error = Box<Error>;

    fn try_from(arg: &'a InstArg) -> Result<Self, Self::Error> {
        if let InstArgKind::Ty(ty) = &arg.kind {
            Ok(ty)
        } else {
            Err(Box::new(Error::InstArgKindMismatch {
                expected: "type".into(),
                actual: arg.kind.discriminant_name().into(),
                span: arg.span,
            }))
        }
    }
}

impl<'a> TryFrom<&'a InstArg> for &'a BlockId {
    type Error = Box<Error>;

    fn try_from(arg: &'a InstArg) -> Result<Self, Self::Error> {
        if let InstArgKind::Block(block) = &arg.kind {
            Ok(block)
        } else {
            Err(Box::new(Error::InstArgKindMismatch {
                expected: "block".into(),
                actual: arg.kind.discriminant_name().into(),
                span: arg.span,
            }))
        }
    }
}

impl<'a> TryFrom<&'a InstArg> for (&'a Value, &'a BlockId) {
    type Error = Box<Error>;

    fn try_from(arg: &'a InstArg) -> Result<Self, Self::Error> {
        if let InstArgKind::ValueBlockMap(map) = &arg.kind {
            Ok((&map.0, &map.1))
        } else {
            Err(Box::new(Error::InstArgKindMismatch {
                expected: "(value, block)".into(),
                actual: arg.kind.discriminant_name().into(),
                span: arg.span,
            }))
        }
    }
}

impl<'a> TryFrom<&'a InstArg> for &'a FunctionName {
    type Error = Box<Error>;

    fn try_from(arg: &'a InstArg) -> Result<Self, Self::Error> {
        if let InstArgKind::FuncRef(name) = &arg.kind {
            Ok(name)
        } else {
            Err(Box::new(Error::InstArgKindMismatch {
                expected: "function name".into(),
                actual: arg.kind.discriminant_name().into(),
                span: arg.span,
            }))
        }
    }
}

impl<'a> TryFrom<&'a InstArg> for &'a VariantName {
    type Error = Box<Error>;

    fn try_from(arg: &'a InstArg) -> Result<Self, Self::Error> {
        if let InstArgKind::Variant(name) = &arg.kind {
            Ok(name)
        } else {
            Err(Box::new(Error::InstArgKindMismatch {
                expected: "variant name".into(),
                actual: arg.kind.discriminant_name().into(),
                span: arg.span,
            }))
        }
    }
}

impl FromSyntax<Error> for InstArg {
    fn from_syntax(node: &mut Node<Error>) -> Self {
        let kind = if let Some(value) = node.single_opt(Rule::value) {
            InstArgKind::Value(value)
        } else if let Some(values) =
            node.descend_into_opt(Rule::multi_value_list, |n| n.multi(Rule::value))
        {
            InstArgKind::MultiValue(values)
        } else if let Some(ty) = node.single_opt(Rule::type_name) {
            InstArgKind::Ty(ty)
        } else if let Some(variant) = node.single_opt(Rule::variant_identifier) {
            InstArgKind::Variant(variant)
        } else if let Some(block) = node.single_opt(Rule::block_ident) {
            InstArgKind::Block(block)
        } else if let Some(vb_map) = node.single_opt(Rule::value_block_map) {
            InstArgKind::ValueBlockMap(vb_map)
        } else if let Some(func) = node.single_opt(Rule::function_identifier) {
            InstArgKind::FuncRef(func)
        } else if let Some(sym) = node.single_opt(Rule::embed_symbol) {
            InstArgKind::EmbedSymbol(sym)
        } else if node.get_opt(Rule::current_section_symbol).is_some() {
            InstArgKind::CurrentSection
        } else {
            unreachable!()
        };

        Self {
            kind,
            span: node.span,
        }
    }
}

#[derive(Debug)]
pub enum InstArgKind {
    Value(Value),
    MultiValue(Vec<Value>),
    Ty(Type),
    Variant(VariantName),
    Block(BlockId),
    ValueBlockMap((Value, BlockId)),
    FuncRef(FunctionName),
    EmbedSymbol(EmbedSymbol),
    CurrentSection,
}

impl InstArgKind {
    fn discriminant_name(&self) -> SmolStr {
        match self {
            Self::Value(_) => "value",
            Self::MultiValue(_) => "(value, ...)",
            Self::Ty(_) => "type",
            Self::Variant(_) => "variant name",
            Self::Block(_) => "block",
            Self::ValueBlockMap(_) => "(value, block)",
            Self::FuncRef(_) => "function name",
            Self::EmbedSymbol(_) => "embed symbol",
            Self::CurrentSection => "current section symbol",
        }
        .into()
    }
}

impl FromSyntax<Error> for (Value, BlockId) {
    fn from_syntax(node: &mut Node<Error>) -> Self {
        (node.single(Rule::value), node.single(Rule::block_ident))
    }
}

#[derive(Dbg)]
pub struct Type {
    pub kind: TypeKind,
    #[debug(skip)]
    pub span: Span,
}

impl FromSyntax<Error> for Type {
    fn from_syntax(node: &mut Node<Error>) -> Self {
        node.descend();
        let kind = match node.rule {
            Rule::primitive_type => TypeKind::Int(IntType::from_str(node.txt).unwrap()),
            Rule::ptr_type => TypeKind::Ptr(Box::new(node.single(Rule::type_name))),
            Rule::objref_type => TypeKind::ObjRef(Box::new(node.single(Rule::type_name))),
            Rule::constref_type => TypeKind::ConstRef(Box::new(node.single(Rule::type_name))),
            Rule::enumtag_type => TypeKind::EnumTag(node.single(Rule::struct_identifier)),
            Rule::array_type => {
                let Ok(size) = usize::from_str(node.get(Rule::array_size).as_str()) else {
                    node.error(Error::NumberOutOfBounds(node.span));
                    return Type {
                        kind: TypeKind::Error,
                        span: node.span,
                    };
                };
                TypeKind::Array(Box::new(node.single(Rule::type_name)), size)
            }
            Rule::unit_type => TypeKind::Unit,
            Rule::struct_identifier => TypeKind::Named(node.parse_str(Rule::struct_name)),
            Rule::function_type => {
                let args = node.descend_into(Rule::function_type_arg, |n| n.multi(Rule::type_name));
                let ret_tys =
                    node.descend_into(Rule::function_ret_type, |n| n.multi(Rule::type_name));
                TypeKind::Func { args, ret_tys }
            }
            _ => unreachable!(),
        };
        Type {
            kind,
            span: node.span,
        }
    }
}

#[derive(Debug)]
pub enum TypeKind {
    Int(IntType),
    Ptr(Box<Type>),
    ObjRef(Box<Type>),
    ConstRef(Box<Type>),
    EnumTag(StructName),
    Array(Box<Type>, usize),
    Named(SmolStr),
    Func { args: Vec<Type>, ret_tys: Vec<Type> },
    Unit,
    Error,
}

#[derive(Debug, Clone, Copy)]
pub enum IntType {
    I1,
    I8,
    I16,
    I32,
    I64,
    I128,
    I256,
    F32,
    F64,
}

impl From<IntType> for ir::Type {
    fn from(value: IntType) -> Self {
        match value {
            IntType::I1 => ir::Type::I1,
            IntType::I8 => ir::Type::I8,
            IntType::I16 => ir::Type::I16,
            IntType::I32 => ir::Type::I32,
            IntType::I64 => ir::Type::I64,
            IntType::I128 => ir::Type::I128,
            IntType::I256 => ir::Type::I256,
            IntType::F32 => ir::Type::F32,
            IntType::F64 => ir::Type::F64,
        }
    }
}

#[derive(Dbg)]
pub struct ValueName {
    pub string: SmolStr,
    #[debug(skip)]
    pub span: Span,
}

impl FromSyntax<Error> for ValueName {
    fn from_syntax(node: &mut Node<Error>) -> Self {
        Self {
            string: node.txt.into(),
            span: node.span,
        }
    }
}

#[derive(Debug)]
pub struct ValueDeclaration(pub ValueName, pub Type);

impl FromSyntax<Error> for ValueDeclaration {
    fn from_syntax(node: &mut Node<Error>) -> Self {
        ValueDeclaration(node.single(Rule::value_name), node.single(Rule::type_name))
    }
}

#[derive(Dbg)]
pub struct Value {
    pub kind: ValueKind,
    #[debug(skip)]
    pub span: Span,
}

#[derive(Debug)]
pub enum ValueKind {
    Immediate(Immediate),
    EnumTagImmediate { enum_ty: StructName, value: I256 },
    Zero(Type),
    Named(ValueName),
    Global(GvName),
    Error,
}

impl From<Immediate> for ValueKind {
    fn from(value: Immediate) -> Self {
        Self::Immediate(value)
    }
}

macro_rules! parse_dec {
    ($node:ident, $imm:expr, $ity:ty, $uty:ty) => {
        match $node
            .txt
            .parse::<$ity>()
            .or_else(|_| $node.txt.parse::<$uty>().map(|v| v as $ity))
        {
            Ok(v) => ValueKind::Immediate($imm(v)),
            Err(_) => {
                $node.error(Error::NumberOutOfBounds($node.span));
                ValueKind::Error
            }
        }
    };
}

macro_rules! parse_hex {
    ($node:ident, $imm:expr, $ity:ty) => {
        if let Some(bytes) = hex_bytes($node.txt) {
            ValueKind::Immediate($imm(<$ity>::from_be_bytes(bytes)))
        } else {
            $node.error(Error::NumberOutOfBounds($node.span));
            ValueKind::Error
        }
    };
}

impl FromSyntax<Error> for Value {
    fn from_syntax(node: &mut Node<Error>) -> Self {
        node.descend();
        let kind = match node.rule {
            Rule::value_name => ValueKind::Named(ValueName::from_syntax(node)),
            Rule::imm_number => {
                let ty = if let Some(ty) = node.parse_str_opt::<IntType>(Rule::primitive_type) {
                    TypeKind::Int(ty)
                } else if let Some(enum_ty) = node.get_opt(Rule::enumtag_type) {
                    let mut enum_ty = Node::new(enum_ty);
                    TypeKind::EnumTag(enum_ty.single(Rule::struct_identifier))
                } else {
                    unreachable!()
                };
                let imm_from_i256 = |i256| match &ty {
                    TypeKind::Int(IntType::I256) => ValueKind::Immediate(Immediate::I256(i256)),
                    TypeKind::EnumTag(enum_ty) => ValueKind::EnumTagImmediate {
                        enum_ty: enum_ty.clone(),
                        value: i256,
                    },
                    _ => unreachable!(),
                };
                node.descend();
                let mut txt = node.txt;
                match node.rule {
                    Rule::float_decimal => match ty {
                        TypeKind::Int(IntType::F32) => {
                            parse_dec!(node, |v: f32| Immediate::F32(v.to_bits()), f32, f32)
                        }
                        TypeKind::Int(IntType::F64) => {
                            parse_dec!(node, |v: f64| Immediate::F64(v.to_bits()), f64, f64)
                        }
                        _ => {
                            node.error(Error::NumberOutOfBounds(node.span));
                            ValueKind::Error
                        }
                    },
                    Rule::decimal => match ty {
                        TypeKind::Int(IntType::I1) => imm_or_err(
                            node,
                            || {
                                let b = match u8::from_str(txt).ok()? {
                                    0 => false,
                                    1 => true,
                                    _ => return None,
                                };
                                Some(Immediate::I1(b))
                            },
                            ValueKind::Error,
                        ),
                        TypeKind::Int(IntType::I8) => parse_dec!(node, Immediate::I8, i8, u8),
                        TypeKind::Int(IntType::I16) => {
                            parse_dec!(node, Immediate::I16, i16, u16)
                        }
                        TypeKind::Int(IntType::I32) => {
                            parse_dec!(node, Immediate::I32, i32, u32)
                        }
                        TypeKind::Int(IntType::I64) => {
                            parse_dec!(node, Immediate::I64, i64, u64)
                        }
                        TypeKind::Int(IntType::I128) => {
                            parse_dec!(node, Immediate::I128, i128, u128)
                        }
                        TypeKind::Int(IntType::I256) | TypeKind::EnumTag(_) => {
                            let s = txt.strip_prefix('-');
                            let is_negative = s.is_some();
                            txt = s.unwrap_or(txt);

                            let Some(mut i256) = U256::from_dec_str(txt).ok().map(Into::into)
                            else {
                                node.error(Error::NumberOutOfBounds(node.span));
                                return Value {
                                    kind: ValueKind::Error,
                                    span: node.span,
                                };
                            };
                            if is_negative {
                                i256 = I256::zero().overflowing_sub(i256).0;
                            }
                            imm_from_i256(i256)
                        }
                        TypeKind::Int(IntType::F32) => {
                            parse_dec!(node, |v: f32| Immediate::F32(v.to_bits()), f32, f32)
                        }
                        TypeKind::Int(IntType::F64) => {
                            parse_dec!(node, |v: f64| Immediate::F64(v.to_bits()), f64, f64)
                        }
                        _ => unreachable!(),
                    },

                    Rule::hex => match ty {
                        TypeKind::Int(IntType::I1) => {
                            node.error(Error::NumberOutOfBounds(node.span));
                            ValueKind::Error
                        }
                        TypeKind::Int(IntType::I8) => parse_hex!(node, Immediate::I8, i8),
                        TypeKind::Int(IntType::I16) => {
                            parse_hex!(node, Immediate::I16, i16)
                        }
                        TypeKind::Int(IntType::I32) => {
                            parse_hex!(node, Immediate::I32, i32)
                        }
                        TypeKind::Int(IntType::I64) => {
                            parse_hex!(node, Immediate::I64, i64)
                        }
                        TypeKind::Int(IntType::I128) => {
                            parse_hex!(node, Immediate::I128, i128)
                        }
                        TypeKind::Int(IntType::F32) => parse_hex!(node, Immediate::F32, u32),
                        TypeKind::Int(IntType::F64) => parse_hex!(node, Immediate::F64, u64),
                        TypeKind::Int(IntType::I256) | TypeKind::EnumTag(_) => {
                            let s = txt.strip_prefix('-');
                            let is_negative = s.is_some();
                            txt = s.unwrap_or(txt);

                            if let Some(bytes) = hex_bytes::<32>(txt) {
                                let mut i256 = U256::from_big_endian(&bytes).into();
                                if is_negative {
                                    i256 = I256::zero().overflowing_sub(i256).0;
                                }
                                imm_from_i256(i256)
                            } else {
                                node.error(Error::NumberOutOfBounds(node.span));
                                ValueKind::Error
                            }
                        }
                        _ => unreachable!(),
                    },
                    _ => unreachable!(),
                }
            }

            Rule::zero => {
                let ty = node.single(Rule::type_name);
                ValueKind::Zero(ty)
            }

            Rule::global_value => {
                let name = node.single(Rule::gv_identifier);
                ValueKind::Global(name)
            }

            _ => unreachable!(),
        };
        Value {
            kind,
            span: node.span,
        }
    }
}

impl FromStr for IntType {
    type Err = ();

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        match s {
            "i1" => Ok(Self::I1),
            "i8" => Ok(Self::I8),
            "i16" => Ok(Self::I16),
            "i32" => Ok(Self::I32),
            "i64" => Ok(Self::I64),
            "i128" => Ok(Self::I128),
            "i256" => Ok(Self::I256),
            "f32" => Ok(Self::F32),
            "f64" => Ok(Self::F64),
            _ => Err(()),
        }
    }
}

fn imm_or_err<F, R>(node: &mut Node<Error>, f: F, default: R) -> R
where
    F: FnOnce() -> Option<Immediate>,
    R: From<Immediate>,
{
    let Some(imm) = f() else {
        let span = node.span;
        node.error(Error::NumberOutOfBounds(span));
        return default;
    };
    imm.into()
}

fn hex_bytes<const N: usize>(s: &str) -> Option<[u8; N]> {
    let digits = s.strip_prefix("0x")?;
    let byte_len = digits.len().div_ceil(2);
    if byte_len > N {
        return None;
    }

    let mut out = [0; N];
    let (head, tail) = digits.split_at(digits.len() % 2);
    if !head.is_empty() {
        out[N - byte_len] = u8::from_str_radix(head, 16).ok()?;
    }
    decode_to_slice(tail, &mut out[N - tail.len() / 2..]).ok()?;
    Some(out)
}

fn parse_i256_gv_value(node: &mut Node<Error>, mut txt: &str, is_hex: bool) -> GvInitializerKind {
    let s = txt.strip_prefix('-');
    let is_negative = s.is_some();
    txt = s.unwrap_or(txt);

    if is_hex {
        if let Some(bytes) = hex_bytes::<32>(txt) {
            let mut i256 = U256::from_big_endian(&bytes).into();
            if is_negative {
                i256 = I256::zero().overflowing_sub(i256).0;
            }
            GvInitializerKind::Hex(Immediate::I256(i256))
        } else {
            node.error(Error::NumberOutOfBounds(node.span));
            GvInitializerKind::Error
        }
    } else {
        imm_or_err(
            node,
            || {
                let mut i256 = U256::from_dec_str(txt).ok()?.into();
                if is_negative {
                    i256 = I256::zero().overflowing_sub(i256).0;
                }
                Some(Immediate::I256(i256))
            },
            GvInitializerKind::Error,
        )
    }
}
