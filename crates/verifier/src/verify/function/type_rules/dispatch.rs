use macros::inst_prop;
use rustc_hash::FxHashSet;
use sonatina_ir::{
    Inst, InstId, Type, U256, ValueId,
    inst::{
        arith, cast, cmp,
        control_flow::{self},
        data, evm, logic,
    },
    types::{CompoundType, CompoundTypeRef, EnumVariantRef},
};

use crate::{
    diagnostic::{Diagnostic, DiagnosticCode},
    verify::{
        module_invariants::{has_enum_in_signature, has_obj_ref_in_signature},
        type_utils::{
            is_const_ref_ty, is_integral_or_pointer, is_obj_ref_ty, is_pointer_ty,
            is_variadic_arg_ty,
        },
    },
};

use super::FunctionVerifier;

#[inst_prop]
pub(super) trait VerifyInst {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId);

    fn actual_arity(&self) -> Option<usize> {
        None
    }

    type Members = All;
}

macro_rules! impl_unary_integral_same_rule {
    ($($ty:ty => $opname:literal),+ $(,)?) => {
        $(
            impl VerifyInst for $ty {
                fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
                    verifier.verify_unary_integral_same(inst_id, *self.arg(), $opname);
                }
            }
        )+
    };
}

impl_unary_integral_same_rule!(
    arith::Neg => "neg",
    logic::Not => "not",
    logic::Clz => "clz",
    logic::Ctz => "ctz",
    data::BlackBox => "black_box",
);

fn verify_unary_float(
    verifier: &mut FunctionVerifier<'_>,
    inst_id: InstId,
    arg: ValueId,
    opname: &str,
) {
    let location = verifier.inst_location(inst_id);
    let Some(arg_ty) = verifier.value_ty(arg) else {
        return;
    };
    if !arg_ty.is_float() {
        verifier.emit(Diagnostic::error(
            DiagnosticCode::InstOperandTypeMismatch,
            format!("{opname} operand must be f32 or f64, found {arg_ty:?}"),
            location.clone(),
        ));
    }
    verifier.expect_result_ty(inst_id, arg_ty, location);
}

fn verify_binary_float(
    verifier: &mut FunctionVerifier<'_>,
    inst_id: InstId,
    lhs: ValueId,
    rhs: ValueId,
    comparison: bool,
    opname: &str,
) {
    let location = verifier.inst_location(inst_id);
    let (Some(lhs_ty), Some(rhs_ty)) = (verifier.value_ty(lhs), verifier.value_ty(rhs)) else {
        return;
    };
    if !lhs_ty.is_float() || lhs_ty != rhs_ty {
        verifier.emit(Diagnostic::error(
            DiagnosticCode::InstOperandTypeMismatch,
            format!("{opname} operands must have the same f32 or f64 type, found {lhs_ty:?} and {rhs_ty:?}"),
            location.clone(),
        ));
    }
    verifier.expect_result_ty(
        inst_id,
        if comparison { Type::I1 } else { lhs_ty },
        location,
    );
}

macro_rules! impl_unary_float_rule {
    ($($ty:ty => $name:literal),+ $(,)?) => {$ (
        impl VerifyInst for $ty {
            fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
                verify_unary_float(verifier, inst_id, *self.arg(), $name);
            }
        }
    )+ };
}

macro_rules! impl_binary_float_rule {
    ($comparison:expr; $($ty:ty => $name:literal),+ $(,)?) => {$ (
        impl VerifyInst for $ty {
            fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
                verify_binary_float(verifier, inst_id, *self.lhs(), *self.rhs(), $comparison, $name);
            }
        }
    )+ };
}

impl_unary_float_rule!(arith::Fneg => "fneg", arith::Fsqrt => "fsqrt");
impl_binary_float_rule!(false; arith::Fadd => "fadd", arith::Fsub => "fsub", arith::Fmul => "fmul", arith::Fdiv => "fdiv");
impl_binary_float_rule!(true; cmp::Feq => "feq", cmp::Flt => "flt", cmp::Fle => "fle");

impl VerifyInst for data::Sha256Compress {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        let words = |verifier: &FunctionVerifier<'_>, ty: Option<Type>, len: usize| {
            ty.is_some_and(|ty| {
                matches!(
                    ty.resolve_compound(verifier.ctx),
                    Some(CompoundType::Array { elem: Type::I32, len: found }) if found == len
                )
            })
        };
        for (value, len, what) in [(*self.state(), 8, "state"), (*self.block(), 16, "block")] {
            if !words(verifier, verifier.value_ty(value), len) {
                verifier.emit(Diagnostic::error(
                    DiagnosticCode::InstOperandTypeMismatch,
                    format!("sha256_compress {what} must be [i32; {len}]"),
                    location.clone(),
                ));
            }
        }
        if !words(verifier, verifier.inst_result_ty(inst_id), 8) {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstResultTypeMismatch,
                "sha256_compress result must be [i32; 8]",
                location,
            ));
        }
    }
}

impl VerifyInst for logic::Bswap {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        verifier.verify_unary_integral_same(inst_id, *self.arg(), "bswap");
        if verifier.value_ty(*self.arg()) == Some(Type::I1) {
            let location = verifier.inst_location(inst_id);
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                "bswap does not support i1 operands",
                location,
            ));
        }
    }
}

macro_rules! impl_binary_integral_same_rule {
    ($($ty:ty => $opname:literal),+ $(,)?) => {
        $(
            impl VerifyInst for $ty {
                fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
                    verifier.verify_binary_integral_same(inst_id, *self.lhs(), *self.rhs(), $opname);
                }
            }
        )+
    };
}

impl_binary_integral_same_rule!(
    arith::Add => "add",
    arith::Sub => "sub",
    arith::Mul => "mul",
    arith::Sdiv => "sdiv",
    arith::Udiv => "udiv",
    arith::Smod => "smod",
    arith::Umod => "umod",
    logic::And => "and",
    logic::Or => "or",
    logic::Xor => "xor",
);

impl VerifyInst for logic::Select {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        if let Some(cond_ty) = verifier.value_ty(*self.cond())
            && cond_ty != Type::I1
        {
            verifier.emit(
                Diagnostic::error(
                    DiagnosticCode::InstOperandTypeMismatch,
                    "select condition type must be i1",
                    location.clone(),
                )
                .with_note(format!("found condition type {cond_ty:?}")),
            );
        }
        let (Some(then_ty), Some(else_ty)) = (
            verifier.value_ty(*self.then_value()),
            verifier.value_ty(*self.else_value()),
        ) else {
            return;
        };
        if then_ty != else_ty || !is_integral_or_pointer(verifier.ctx, then_ty) {
            verifier.emit(
                Diagnostic::error(
                    DiagnosticCode::InstOperandTypeMismatch,
                    "select values must have one integral or pointer type",
                    location.clone(),
                )
                .with_note(format!("then {then_ty:?}, else {else_ty:?}")),
            );
        }
        verifier.expect_result_ty(inst_id, then_ty, location);
    }
}

fn verify_binary_overflow_inst(
    verifier: &mut FunctionVerifier<'_>,
    inst_id: InstId,
    lhs: ValueId,
    rhs: ValueId,
    opname: &str,
) {
    let location = verifier.inst_location(inst_id);
    let Some(lhs_ty) = verifier.value_ty(lhs) else {
        return;
    };
    let Some(rhs_ty) = verifier.value_ty(rhs) else {
        return;
    };

    if !lhs_ty.is_integral() || !rhs_ty.is_integral() {
        verifier.emit(
            Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                format!("{opname} operands must be integral"),
                location.clone(),
            )
            .with_note(format!("lhs {:?}, rhs {:?}", lhs_ty, rhs_ty)),
        );
    }
    if lhs_ty != rhs_ty {
        verifier.emit(
            Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                format!("{opname} operands must have identical types"),
                location.clone(),
            )
            .with_note(format!("lhs {:?}, rhs {:?}", lhs_ty, rhs_ty)),
        );
    }

    verifier.expect_result_tys(inst_id, &[lhs_ty, Type::I1], location);
}

fn verify_binary_saturating_inst(
    verifier: &mut FunctionVerifier<'_>,
    inst_id: InstId,
    lhs: ValueId,
    rhs: ValueId,
    opname: &str,
) {
    let location = verifier.inst_location(inst_id);
    let Some(lhs_ty) = verifier.value_ty(lhs) else {
        return;
    };
    let Some(rhs_ty) = verifier.value_ty(rhs) else {
        return;
    };

    if !lhs_ty.is_integral() || !rhs_ty.is_integral() {
        verifier.emit(
            Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                format!("{opname} operands must be integral"),
                location.clone(),
            )
            .with_note(format!("lhs {:?}, rhs {:?}", lhs_ty, rhs_ty)),
        );
    }
    if lhs_ty != rhs_ty {
        verifier.emit(
            Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                format!("{opname} operands must have identical types"),
                location.clone(),
            )
            .with_note(format!("lhs {:?}, rhs {:?}", lhs_ty, rhs_ty)),
        );
    }
    if lhs_ty == Type::I1 {
        verifier.emit(Diagnostic::error(
            DiagnosticCode::InstOperandTypeMismatch,
            format!("{opname} does not support i1 operands"),
            location.clone(),
        ));
    }

    verifier.expect_result_ty(inst_id, lhs_ty, location);
}

fn verify_unary_overflow_inst(
    verifier: &mut FunctionVerifier<'_>,
    inst_id: InstId,
    arg: ValueId,
    opname: &str,
) {
    let location = verifier.inst_location(inst_id);
    let Some(arg_ty) = verifier.value_ty(arg) else {
        return;
    };

    if !arg_ty.is_integral() {
        verifier.emit(
            Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                format!("{opname} operand must be integral"),
                location.clone(),
            )
            .with_note(format!("arg {:?}", arg_ty)),
        );
    }

    verifier.expect_result_tys(inst_id, &[arg_ty, Type::I1], location);
}

macro_rules! impl_binary_overflow_rule {
    ($($ty:ty => $opname:literal),+ $(,)?) => {
        $(
            impl VerifyInst for $ty {
                fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
                    verify_binary_overflow_inst(verifier, inst_id, *self.lhs(), *self.rhs(), $opname);
                }
            }
        )+
    };
}

impl_binary_overflow_rule!(
    arith::Uaddo => "uaddo",
    arith::Saddo => "saddo",
    arith::Usubo => "usubo",
    arith::Ssubo => "ssubo",
    arith::Umulo => "umulo",
    arith::Smulo => "smulo",
    evm::EvmUdivo => "evm_udivo",
    evm::EvmSdivo => "evm_sdivo",
    evm::EvmUmodo => "evm_umodo",
    evm::EvmSmodo => "evm_smodo",
);

macro_rules! impl_binary_saturating_rule {
    ($($ty:ty => $opname:literal),+ $(,)?) => {
        $(
            impl VerifyInst for $ty {
                fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
                    verify_binary_saturating_inst(verifier, inst_id, *self.lhs(), *self.rhs(), $opname);
                }
            }
        )+
    };
}

impl_binary_saturating_rule!(
    arith::Uaddsat => "uaddsat",
    arith::Saddsat => "saddsat",
    arith::Usubsat => "usubsat",
    arith::Ssubsat => "ssubsat",
    arith::Umulsat => "umulsat",
    arith::Smulsat => "smulsat",
);

macro_rules! impl_evm_binary_saturating_rule {
    ($($ty:ty => $opname:literal),+ $(,)?) => {
        $(
            impl VerifyInst for $ty {
                fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
                    let location = verifier.inst_location(inst_id);
                    let Some(lhs_ty) = verifier.value_ty(*self.lhs()) else {
                        return;
                    };
                    let Some(rhs_ty) = verifier.value_ty(*self.rhs()) else {
                        return;
                    };
                    let sat_ty = *self.ty();

                    if lhs_ty != Type::I256 || rhs_ty != Type::I256 {
                        verifier.emit(
                            Diagnostic::error(
                                DiagnosticCode::InstOperandTypeMismatch,
                                format!("{} operands must be legalized i256 values", $opname),
                                location.clone(),
                            )
                            .with_note(format!("lhs {:?}, rhs {:?}", lhs_ty, rhs_ty)),
                        );
                    }
                    if !sat_ty.is_integral() || matches!(sat_ty, Type::I1 | Type::I256) {
                        verifier.emit(
                            Diagnostic::error(
                                DiagnosticCode::InstOperandTypeMismatch,
                                format!("{} type must be a narrow non-i1 integer", $opname),
                                location.clone(),
                            )
                            .with_note(format!("type {:?}", sat_ty)),
                        );
                    }

                    verifier.expect_result_ty(inst_id, Type::I256, location);
                }
            }
        )+
    };
}

impl_evm_binary_saturating_rule!(
    evm::EvmUaddsat => "evm_uaddsat",
    evm::EvmSaddsat => "evm_saddsat",
    evm::EvmUsubsat => "evm_usubsat",
    evm::EvmSsubsat => "evm_ssubsat",
    evm::EvmUmulsat => "evm_umulsat",
    evm::EvmSmulsat => "evm_smulsat",
);

impl VerifyInst for arith::Snego {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        verify_unary_overflow_inst(verifier, inst_id, *self.arg(), "snego");
    }
}

macro_rules! impl_shift_rule {
    ($($ty:ty => $opname:literal),+ $(,)?) => {
        $(
            impl VerifyInst for $ty {
                fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
                    verifier.verify_shift(inst_id, *self.bits(), *self.value(), $opname);
                }
            }
        )+
    };
}

impl_shift_rule!(
    arith::Shl => "shl",
    arith::Shr => "shr",
    arith::Sar => "sar",
);

macro_rules! impl_cmp_rule {
    ($($ty:ty => $opname:literal),+ $(,)?) => {
        $(
            impl VerifyInst for $ty {
                fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
                    verifier.verify_cmp(inst_id, *self.lhs(), *self.rhs(), $opname);
                }
            }
        )+
    };
}

impl_cmp_rule!(
    cmp::Lt => "lt",
    cmp::Gt => "gt",
    cmp::Slt => "slt",
    cmp::Sgt => "sgt",
    cmp::Le => "le",
    cmp::Ge => "ge",
    cmp::Sle => "sle",
    cmp::Sge => "sge",
    cmp::Eq => "eq",
    cmp::Ne => "ne",
);

fn projected_field_ty(
    verifier: &mut FunctionVerifier<'_>,
    base_ty: Type,
    idx_value: ValueId,
    location: crate::diagnostic::Location,
    opname: &str,
    array_opname: &str,
) -> Option<Type> {
    let Type::Compound(cmpd_ref) = base_ty else {
        verifier.emit(Diagnostic::error(
            DiagnosticCode::InstOperandTypeMismatch,
            format!("{opname} requires a struct reference type"),
            location,
        ));
        return None;
    };

    let Some(cmpd) = verifier
        .ctx
        .with_ty_store(|store| store.get_compound(cmpd_ref).cloned())
    else {
        verifier.emit(Diagnostic::error(
            DiagnosticCode::InvalidTypeRef,
            format!("{opname} references unknown type"),
            location,
        ));
        return None;
    };

    match cmpd {
        CompoundType::Array { .. } => {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                format!("{opname} does not support array indexing; use {array_opname}"),
                location,
            ));
            None
        }
        CompoundType::Struct(s) => {
            let Some(imm) = verifier.value_imm(idx_value) else {
                verifier.emit(Diagnostic::error(
                    DiagnosticCode::InstOperandTypeMismatch,
                    format!("{opname} index must be an immediate value"),
                    location,
                ));
                return None;
            };
            let Some(index) = imm.to_nonnegative_usize() else {
                verifier.emit(
                    Diagnostic::error(
                        DiagnosticCode::InstOperandTypeMismatch,
                        format!("{opname} index must be a non-negative immediate value"),
                        location,
                    )
                    .with_note(format!("index immediate {:?}", imm)),
                );
                return None;
            };
            let Some(field_ty) = s.fields.get(index).copied() else {
                verifier.emit(
                    Diagnostic::error(
                        DiagnosticCode::InstOperandTypeMismatch,
                        format!("{opname} index is out of bounds"),
                        location,
                    )
                    .with_note(format!("index {index}, fields {}", s.fields.len())),
                );
                return None;
            };
            Some(field_ty)
        }
        CompoundType::Enum(_) => {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                format!("{opname} requires a struct reference type; use enum.proj for enums"),
                location,
            ));
            None
        }
        CompoundType::Ptr(_)
        | CompoundType::ObjRef(_)
        | CompoundType::ConstRef(_)
        | CompoundType::Func { .. } => {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                format!("{opname} requires a struct reference type"),
                location,
            ));
            None
        }
    }
}

fn verify_nonnegative_in_bounds_array_index(
    verifier: &mut FunctionVerifier<'_>,
    value: ValueId,
    len: usize,
    location: crate::diagnostic::Location,
    opname: &str,
) -> bool {
    let Some(imm) = verifier.value_imm(value) else {
        return true;
    };
    if imm.is_negative() {
        verifier.emit(
            Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                format!("{opname} index must be non-negative"),
                location,
            )
            .with_note(format!("index immediate {:?}", imm)),
        );
        return false;
    }

    if imm.as_i256().to_u256() >= U256::from(len) {
        verifier.emit(
            Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                format!("{opname} index is out of bounds"),
                location,
            )
            .with_note(format!("index immediate {:?}, length {}", imm, len)),
        );
        return false;
    }

    true
}

fn enum_value_ty(
    verifier: &mut FunctionVerifier<'_>,
    ty: Type,
    location: crate::diagnostic::Location,
    opname: &str,
) -> Option<CompoundTypeRef> {
    let Type::Compound(cmpd_ref) = ty else {
        verifier.emit(Diagnostic::error(
            DiagnosticCode::InstOperandTypeMismatch,
            format!("{opname} operand must have enum type"),
            location,
        ));
        return None;
    };

    let Some(cmpd) = verifier
        .ctx
        .with_ty_store(|store| store.get_compound(cmpd_ref).cloned())
    else {
        verifier.emit(Diagnostic::error(
            DiagnosticCode::InvalidTypeRef,
            format!("{opname} references unknown enum type"),
            location,
        ));
        return None;
    };

    if matches!(cmpd, CompoundType::Enum(_)) {
        Some(cmpd_ref)
    } else {
        verifier.emit(Diagnostic::error(
            DiagnosticCode::InstOperandTypeMismatch,
            format!("{opname} operand must have enum type"),
            location,
        ));
        None
    }
}

fn enum_object_ty(
    verifier: &mut FunctionVerifier<'_>,
    object_ty: Type,
    location: crate::diagnostic::Location,
    opname: &str,
) -> Option<CompoundTypeRef> {
    let Some(enum_ty) = verifier.objref_ty(object_ty) else {
        verifier.emit(Diagnostic::error(
            DiagnosticCode::InstOperandTypeMismatch,
            format!("{opname} operand must be an object reference to an enum"),
            location,
        ));
        return None;
    };
    enum_value_ty(verifier, enum_ty, location, opname)
}

fn enum_variant_field_ty(
    verifier: &mut FunctionVerifier<'_>,
    enum_ty: CompoundTypeRef,
    variant: EnumVariantRef,
    field_value: ValueId,
    location: crate::diagnostic::Location,
    opname: &str,
) -> Option<Type> {
    if variant.enum_ty() != enum_ty {
        verifier.emit(
            Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                format!("{opname} variant does not belong to the operand enum type"),
                location.clone(),
            )
            .with_note(format!(
                "expected enum {}, found variant for enum {}",
                enum_ty.as_u32(),
                variant.enum_ty().as_u32()
            )),
        );
        return None;
    }

    let Some(field_ty) = verifier.ctx.with_ty_store(|store| {
        let idx = store.enum_variant_data(variant).and_then(|variant_data| {
            let imm = verifier.value_imm(field_value)?;
            if imm.is_negative() {
                return None;
            }
            let index = imm.to_nonnegative_usize()?;
            variant_data.fields.get(index).copied()
        })?;
        Some(idx)
    }) else {
        let index_ty = verifier.value_ty(field_value)?;
        if !index_ty.is_integral() {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                format!("{opname} field index must be integral"),
                location,
            ));
            return None;
        }

        if let Some(imm) = verifier.value_imm(field_value)
            && imm.is_negative()
        {
            verifier.emit(
                Diagnostic::error(
                    DiagnosticCode::InstOperandTypeMismatch,
                    format!("{opname} field index must be non-negative"),
                    location,
                )
                .with_note(format!("index immediate {:?}", imm)),
            );
            return None;
        }

        verifier.emit(Diagnostic::error(
            DiagnosticCode::InstOperandTypeMismatch,
            format!("{opname} field index is out of bounds for the selected variant"),
            location,
        ));
        return None;
    };

    Some(field_ty)
}

fn variant_payload_tys(
    verifier: &mut FunctionVerifier<'_>,
    enum_ty: CompoundTypeRef,
    variant: EnumVariantRef,
    location: crate::diagnostic::Location,
    opname: &str,
) -> Option<Vec<Type>> {
    if variant.enum_ty() != enum_ty {
        verifier.emit(
            Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                format!("{opname} variant does not belong to the operand enum type"),
                location.clone(),
            )
            .with_note(format!(
                "expected enum {}, found variant for enum {}",
                enum_ty.as_u32(),
                variant.enum_ty().as_u32()
            )),
        );
        return None;
    }

    verifier.ctx.with_ty_store(|store| {
        store
            .enum_variant_data(variant)
            .map(|variant_data| variant_data.fields.clone())
    })
}

fn expect_objref_result(
    verifier: &mut FunctionVerifier<'_>,
    inst_id: InstId,
    elem_ty: Type,
    location: crate::diagnostic::Location,
    opname: &str,
) {
    let Some(result_ty) = verifier.inst_result_ty(inst_id) else {
        verifier.emit(Diagnostic::error(
            DiagnosticCode::InstResultTypeMismatch,
            format!("{opname} must produce an object-reference result"),
            location,
        ));
        return;
    };
    if verifier.objref_ty(result_ty) != Some(elem_ty) {
        verifier.emit(
            Diagnostic::error(
                DiagnosticCode::InstResultTypeMismatch,
                format!("{opname} result type must be objref<{elem_ty:?}>"),
                verifier.inst_location(inst_id),
            )
            .with_note(format!("found {:?}", result_ty)),
        );
    }
}

fn expect_constref_result(
    verifier: &mut FunctionVerifier<'_>,
    inst_id: InstId,
    elem_ty: Type,
    location: crate::diagnostic::Location,
    opname: &str,
) {
    let Some(result_ty) = verifier.inst_result_ty(inst_id) else {
        verifier.emit(Diagnostic::error(
            DiagnosticCode::InstResultTypeMismatch,
            format!("{opname} must produce a const-reference result"),
            location,
        ));
        return;
    };
    if verifier.constref_ty(result_ty) != Some(elem_ty) {
        verifier.emit(
            Diagnostic::error(
                DiagnosticCode::InstResultTypeMismatch,
                format!("{opname} result type must be constref<{elem_ty:?}>"),
                verifier.inst_location(inst_id),
            )
            .with_note(format!("found {:?}", result_ty)),
        );
    }
}

fn validate_const_data_ty(
    verifier: &mut FunctionVerifier<'_>,
    ty: Type,
    location: crate::diagnostic::Location,
    opname: &str,
) -> bool {
    if ty.is_pointer(verifier.ctx) {
        verifier.emit(Diagnostic::error(
            DiagnosticCode::InstOperandTypeMismatch,
            format!("{opname} does not support pointer-typed const data"),
            location,
        ));
        return false;
    }
    if ty.is_obj_ref(verifier.ctx) || ty.is_const_ref(verifier.ctx) || ty.is_enum_tag() {
        verifier.emit(Diagnostic::error(
            DiagnosticCode::InstOperandTypeMismatch,
            format!("{opname} does not support reference or enum-tag const data"),
            location,
        ));
        return false;
    }
    if ty.is_integral() || ty.is_float() {
        return true;
    }

    let Type::Compound(cmpd_ref) = ty else {
        verifier.emit(Diagnostic::error(
            DiagnosticCode::InstOperandTypeMismatch,
            format!("{opname} does not support this const-data type"),
            location,
        ));
        return false;
    };
    let Some(cmpd) = verifier
        .ctx
        .with_ty_store(|store| store.get_compound(cmpd_ref).cloned())
    else {
        verifier.emit(Diagnostic::error(
            DiagnosticCode::InvalidTypeRef,
            format!("{opname} references unknown const-data type"),
            location,
        ));
        return false;
    };

    match cmpd {
        CompoundType::Array { elem, .. } => {
            validate_const_data_ty(verifier, elem, location, opname)
        }
        CompoundType::Struct(s) => {
            if s.packed {
                verifier.emit(Diagnostic::error(
                    DiagnosticCode::InstOperandTypeMismatch,
                    format!("{opname} does not support packed-struct const data"),
                    location,
                ));
                return false;
            }
            s.fields
                .into_iter()
                .all(|field| validate_const_data_ty(verifier, field, location.clone(), opname))
        }
        CompoundType::Enum(_) | CompoundType::Func { .. } => {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                format!("{opname} does not support enum or function const data"),
                location,
            ));
            false
        }
        CompoundType::Ptr(_) | CompoundType::ObjRef(_) | CompoundType::ConstRef(_) => {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                format!("{opname} does not support reference-typed const data"),
                location,
            ));
            false
        }
    }
}

macro_rules! impl_ext_cast_rule {
    ($($ty:ty => ($is_ext:expr, $opname:literal)),+ $(,)?) => {
        $(
            impl VerifyInst for $ty {
                fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
                    verifier.verify_ext_cast(inst_id, *self.from(), *self.ty(), $is_ext, $opname);
                }
            }
        )+
    };
}

impl_ext_cast_rule!(
    cast::Sext => (true, "sext"),
    cast::Zext => (true, "zext"),
    cast::Trunc => (false, "trunc"),
    cast::TruncNuw => (false, "trunc_nuw"),
);

impl VerifyInst for cmp::IsZero {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        let Some(arg_ty) = verifier.value_ty(*self.lhs()) else {
            return;
        };
        if !arg_ty.is_integral() && !is_pointer_ty(verifier.ctx, arg_ty) {
            verifier.emit(
                Diagnostic::error(
                    DiagnosticCode::InstOperandTypeMismatch,
                    "iszero operand must be integral or pointer",
                    location.clone(),
                )
                .with_note(format!("found operand type {arg_ty:?}")),
            );
        }
        verifier.expect_result_ty(inst_id, Type::I1, location);
    }
}

impl VerifyInst for cast::Bitcast {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        let Some(from_ty) = verifier.value_ty(*self.from()) else {
            return;
        };
        let to_ty = *self.ty();
        if verifier.is_function_ty(from_ty) || verifier.is_function_ty(to_ty) {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                "bitcast does not allow function types",
                location.clone(),
            ));
        }
        // Object references have no implicit raw representation. Applying this
        // only at the top level lets an aggregate wrapper bypass the rule.
        let contains_object_reference = |ty| {
            let mut pending = vec![ty];
            let mut seen = FxHashSet::default();
            while let Some(ty) = pending.pop() {
                let Type::Compound(id) = ty else { continue };
                if !seen.insert(id) {
                    continue;
                }
                let Some(compound) = verifier
                    .ctx
                    .with_ty_store(|store| store.get_compound(id).cloned())
                else {
                    continue;
                };
                match compound {
                    CompoundType::ObjRef(_) => return true,
                    CompoundType::Array { elem, .. } => pending.push(elem),
                    CompoundType::Struct(record) => pending.extend(record.fields),
                    CompoundType::Enum(enumeration) => pending.extend(
                        enumeration
                            .variants
                            .into_iter()
                            .flat_map(|variant| variant.fields),
                    ),
                    _ => {}
                }
            }
            false
        };
        if contains_object_reference(from_ty) || contains_object_reference(to_ty) {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                "bitcast does not allow object-reference types",
                location.clone(),
            ));
        }

        let from_size = verifier.type_size(from_ty);
        let to_size = verifier.type_size(to_ty);
        if from_size.is_none() || to_size.is_none() || from_size != to_size {
            verifier.emit(
                Diagnostic::error(
                    DiagnosticCode::InstOperandTypeMismatch,
                    "bitcast requires source and target types with identical size",
                    location.clone(),
                )
                .with_note(format!(
                    "from {:?} ({from_size:?}), to {:?} ({to_size:?})",
                    from_ty, to_ty
                )),
            );
        }

        verifier.expect_result_ty(inst_id, to_ty, location);
    }
}

impl VerifyInst for cast::IntToPtr {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        let Some(from_ty) = verifier.value_ty(*self.from()) else {
            return;
        };
        let to_ty = *self.ty();
        if !from_ty.is_integral() || !is_pointer_ty(verifier.ctx, to_ty) {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                "int_to_ptr requires integral source and pointer target",
                location.clone(),
            ));
        }
        verifier.expect_result_ty(inst_id, to_ty, location);
    }
}

impl VerifyInst for cast::PtrToInt {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        let Some(from_ty) = verifier.value_ty(*self.from()) else {
            return;
        };
        let to_ty = *self.ty();
        if !is_pointer_ty(verifier.ctx, from_ty) || !to_ty.is_integral() {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                "ptr_to_int requires pointer source and integral target",
                location.clone(),
            ));
        }
        verifier.expect_result_ty(inst_id, to_ty, location);
    }
}

impl VerifyInst for data::Mload {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        let Some(addr_ty) = verifier.value_ty(*self.addr()) else {
            return;
        };
        if !is_integral_or_pointer(verifier.ctx, addr_ty) {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                "mload address must be integral or pointer",
                location.clone(),
            ));
        }
        if !verifier.is_storable_type(*self.ty()) {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::UnstorableTypeInMemoryOp,
                "mload type is not storable",
                location.clone(),
            ));
        }
        verifier.expect_result_ty(inst_id, *self.ty(), location);
    }
}

impl VerifyInst for data::Mstore {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        let Some(addr_ty) = verifier.value_ty(*self.addr()) else {
            return;
        };
        if !is_integral_or_pointer(verifier.ctx, addr_ty) {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                "mstore address must be integral or pointer",
                location.clone(),
            ));
        }
        if let Some(value_ty) = verifier.value_ty(*self.value())
            && value_ty != *self.ty()
        {
            verifier.emit(
                Diagnostic::error(
                    DiagnosticCode::InstOperandTypeMismatch,
                    "mstore value type must match explicit type",
                    location.clone(),
                )
                .with_note(format!(
                    "expected {:?}, found {:?}",
                    self.ty(),
                    value_ty
                )),
            );
        }
        if !verifier.is_storable_type(*self.ty()) {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::UnstorableTypeInMemoryOp,
                "mstore type is not storable",
                location.clone(),
            ));
        }
        verifier.expect_no_result(inst_id, location);
    }
}

impl VerifyInst for data::Alloca {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        if !verifier.is_storable_type(*self.ty()) {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::UnstorableTypeInMemoryOp,
                "alloca type is not storable",
                location.clone(),
            ));
        }
        let Some(result_ty) = verifier.inst_result_ty(inst_id) else {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstResultTypeMismatch,
                "alloca must produce a pointer result",
                location,
            ));
            return;
        };
        if verifier.pointee_ty(result_ty) != Some(*self.ty()) {
            verifier.emit(
                Diagnostic::error(
                    DiagnosticCode::InstResultTypeMismatch,
                    "alloca result type must be pointer to allocated type",
                    verifier.inst_location(inst_id),
                )
                .with_note(format!(
                    "expected pointer to {:?}, found {:?}",
                    self.ty(),
                    result_ty
                )),
            );
        }
    }
}

impl VerifyInst for data::ConstRef {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        let global_ref = self.global().gv();
        let Some(global) = verifier
            .ctx
            .with_gv_store(|store| store.get(global_ref).cloned())
        else {
            verifier.emit(
                Diagnostic::error(
                    DiagnosticCode::InvalidGlobalRef,
                    "const.ref references unknown global",
                    location.clone(),
                )
                .with_note(format!("missing global id {}", global_ref.as_u32())),
            );
            return;
        };
        if !global.is_const {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                "const.ref requires a const global",
                location.clone(),
            ));
        }
        if global.initializer.is_none() {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                "const.ref requires a global with an initializer",
                location.clone(),
            ));
        }
        validate_const_data_ty(verifier, global.ty, location.clone(), "const.ref");
        expect_constref_result(verifier, inst_id, global.ty, location, "const.ref");
    }
}

impl VerifyInst for data::ConstProj {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        let Some((&object, indices)) = self.values().split_first() else {
            return;
        };
        let Some(object_ty) = verifier.value_ty(object) else {
            return;
        };
        let Some(mut current_ty) = verifier.constref_ty(object_ty) else {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                "const.proj base must be a const reference",
                location.clone(),
            ));
            return;
        };
        for &idx_value in indices {
            let Some(idx_ty) = verifier.value_ty(idx_value) else {
                return;
            };
            if !idx_ty.is_integral() {
                verifier.emit(Diagnostic::error(
                    DiagnosticCode::InstOperandTypeMismatch,
                    "const projection indices must be integral",
                    location.clone(),
                ));
                return;
            }
            let Some(field_ty) = projected_field_ty(
                verifier,
                current_ty,
                idx_value,
                location.clone(),
                "const.proj",
                "const.index",
            ) else {
                return;
            };
            current_ty = field_ty;
        }
        expect_constref_result(verifier, inst_id, current_ty, location, "const.proj");
    }
}

impl VerifyInst for data::ConstIndex {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        let Some(object_ty) = verifier.value_ty(*self.object()) else {
            return;
        };
        let Some(index_ty) = verifier.value_ty(*self.index()) else {
            return;
        };
        let Some(base_ty) = verifier.constref_ty(object_ty) else {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                "const.index base must be a const reference",
                location.clone(),
            ));
            return;
        };
        if !index_ty.is_integral() {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                "const.index index must be integral",
                location.clone(),
            ));
            return;
        }
        let Some(Type::Compound(cmpd_ref)) = Some(base_ty) else {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                "const.index requires an array const-reference type",
                location.clone(),
            ));
            return;
        };
        let Some(cmpd) = verifier
            .ctx
            .with_ty_store(|store| store.get_compound(cmpd_ref).cloned())
        else {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InvalidTypeRef,
                "const.index references unknown const-data type",
                location.clone(),
            ));
            return;
        };
        let CompoundType::Array { elem, len } = cmpd else {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                "const.index requires an array const-reference type",
                location.clone(),
            ));
            return;
        };
        if !verify_nonnegative_in_bounds_array_index(
            verifier,
            *self.index(),
            len,
            location.clone(),
            "const.index",
        ) {
            return;
        }
        expect_constref_result(verifier, inst_id, elem, location, "const.index");
    }
}

impl VerifyInst for data::ConstLoad {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        let Some(object_ty) = verifier.value_ty(*self.object()) else {
            return;
        };
        let Some(value_ty) = verifier.constref_ty(object_ty) else {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                "const.load operand must be a const reference",
                location.clone(),
            ));
            return;
        };
        validate_const_data_ty(verifier, value_ty, location.clone(), "const.load");
        verifier.expect_result_ty(inst_id, value_ty, location);
    }
}

impl VerifyInst for data::ObjAlloc {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        if verifier.is_function_ty(*self.ty())
            || is_obj_ref_ty(verifier.ctx, *self.ty())
            || is_const_ref_ty(verifier.ctx, *self.ty())
        {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                "obj.alloc type must be a non-function, non-reference type",
                location.clone(),
            ));
        }
        if !verifier.is_type_valid(*self.ty()) {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InvalidTypeRef,
                "obj.alloc type is invalid",
                location.clone(),
            ));
        }
        expect_objref_result(verifier, inst_id, *self.ty(), location, "obj.alloc");
    }
}

impl VerifyInst for data::ObjProj {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        let Some((&object, indices)) = self.values().split_first() else {
            return;
        };
        let Some(object_ty) = verifier.value_ty(object) else {
            return;
        };
        let Some(mut current_ty) = verifier.objref_ty(object_ty) else {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                "obj.proj base must be an object reference",
                location.clone(),
            ));
            return;
        };
        for &idx_value in indices {
            let Some(idx_ty) = verifier.value_ty(idx_value) else {
                return;
            };
            if !idx_ty.is_integral() {
                verifier.emit(Diagnostic::error(
                    DiagnosticCode::InstOperandTypeMismatch,
                    "object projection indices must be integral",
                    location.clone(),
                ));
                return;
            }
            let Some(field_ty) = projected_field_ty(
                verifier,
                current_ty,
                idx_value,
                location.clone(),
                "obj.proj",
                "obj.index",
            ) else {
                return;
            };
            current_ty = field_ty;
        }
        expect_objref_result(verifier, inst_id, current_ty, location, "obj.proj");
    }
}

impl VerifyInst for data::ObjIndex {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        let Some(object_ty) = verifier.value_ty(*self.object()) else {
            return;
        };
        let Some(index_ty) = verifier.value_ty(*self.index()) else {
            return;
        };
        let Some(base_ty) = verifier.objref_ty(object_ty) else {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                "obj.index base must be an object reference",
                location.clone(),
            ));
            return;
        };
        if !index_ty.is_integral() {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                "obj.index index must be integral",
                location.clone(),
            ));
            return;
        }
        let Some(Type::Compound(cmpd_ref)) = Some(base_ty) else {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                "obj.index requires an array object type",
                location.clone(),
            ));
            return;
        };
        let Some(cmpd) = verifier
            .ctx
            .with_ty_store(|store| store.get_compound(cmpd_ref).cloned())
        else {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InvalidTypeRef,
                "obj.index references unknown object type",
                location.clone(),
            ));
            return;
        };
        let CompoundType::Array { elem, len } = cmpd else {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                "obj.index requires an array object type",
                location.clone(),
            ));
            return;
        };
        if !verify_nonnegative_in_bounds_array_index(
            verifier,
            *self.index(),
            len,
            location.clone(),
            "obj.index",
        ) {
            return;
        }
        expect_objref_result(verifier, inst_id, elem, location, "obj.index");
    }
}

impl VerifyInst for data::ObjLoad {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        let Some(object_ty) = verifier.value_ty(*self.object()) else {
            return;
        };
        let Some(value_ty) = verifier.objref_ty(object_ty) else {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                "obj.load operand must be an object reference",
                location.clone(),
            ));
            return;
        };
        if verifier.is_function_ty(value_ty) {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                "obj.load cannot load function values",
                location.clone(),
            ));
        }
        verifier.expect_result_ty(inst_id, value_ty, location);
    }
}

impl VerifyInst for data::ObjStore {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        let Some(object_ty) = verifier.value_ty(*self.object()) else {
            return;
        };
        let Some(expected_ty) = verifier.objref_ty(object_ty) else {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                "obj.store destination must be an object reference",
                location.clone(),
            ));
            return;
        };
        if verifier.is_function_ty(expected_ty) {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                "obj.store cannot store function values",
                location.clone(),
            ));
        }
        if let Some(value_ty) = verifier.value_ty(*self.value())
            && value_ty != expected_ty
        {
            verifier.emit(
                Diagnostic::error(
                    DiagnosticCode::InstOperandTypeMismatch,
                    "obj.store value type must match the referenced object field type",
                    location.clone(),
                )
                .with_note(format!("expected {:?}, found {:?}", expected_ty, value_ty)),
            );
        }
        verifier.expect_no_result(inst_id, location);
    }
}

impl VerifyInst for data::EnumMake {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        let Some(enum_ty) = enum_value_ty(verifier, *self.ty(), location.clone(), "enum.make")
        else {
            return;
        };
        let Some(payload_tys) = variant_payload_tys(
            verifier,
            enum_ty,
            *self.variant(),
            location.clone(),
            "enum.make",
        ) else {
            return;
        };

        if payload_tys.len() != self.values().len() {
            verifier.emit(
                Diagnostic::error(
                    DiagnosticCode::InstOperandTypeMismatch,
                    "enum.make payload arity does not match variant payload",
                    location.clone(),
                )
                .with_note(format!(
                    "expected {}, found {}",
                    payload_tys.len(),
                    self.values().len()
                )),
            );
        }

        for (&value, &expected_ty) in self.values().iter().zip(payload_tys.iter()) {
            let Some(actual_ty) = verifier.value_ty(value) else {
                return;
            };
            if actual_ty != expected_ty {
                verifier.emit(
                    Diagnostic::error(
                        DiagnosticCode::InstOperandTypeMismatch,
                        "enum.make payload type does not match the selected variant field type",
                        location.clone(),
                    )
                    .with_note(format!("expected {:?}, found {:?}", expected_ty, actual_ty)),
                );
            }
        }

        verifier.expect_result_ty(inst_id, *self.ty(), location);
    }
}

impl VerifyInst for data::EnumTag {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        let Some(value_ty) = verifier.value_ty(*self.value()) else {
            return;
        };
        let Some(enum_ty) = enum_value_ty(verifier, value_ty, location.clone(), "enum.tag") else {
            return;
        };
        verifier.expect_result_ty(inst_id, Type::EnumTag(enum_ty), location);
    }
}

impl VerifyInst for data::EnumIsVariant {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        let Some(value_ty) = verifier.value_ty(*self.value()) else {
            return;
        };
        let Some(enum_ty) = enum_value_ty(verifier, value_ty, location.clone(), "enum.is_variant")
        else {
            return;
        };
        if variant_payload_tys(
            verifier,
            enum_ty,
            *self.variant(),
            location.clone(),
            "enum.is_variant",
        )
        .is_none()
        {
            return;
        }
        verifier.expect_result_ty(inst_id, Type::I1, location);
    }
}

impl VerifyInst for data::EnumAssertVariant {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        let Some(value_ty) = verifier.value_ty(*self.value()) else {
            return;
        };
        let Some(enum_ty) =
            enum_value_ty(verifier, value_ty, location.clone(), "enum.assert_variant")
        else {
            return;
        };
        if variant_payload_tys(
            verifier,
            enum_ty,
            *self.variant(),
            location.clone(),
            "enum.assert_variant",
        )
        .is_none()
        {
            return;
        }
        verifier.expect_no_result(inst_id, location);
    }
}

impl VerifyInst for data::EnumExtract {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        let Some(value_ty) = verifier.value_ty(*self.value()) else {
            return;
        };
        let Some(enum_ty) = enum_value_ty(verifier, value_ty, location.clone(), "enum.extract")
        else {
            return;
        };
        let Some(field_ty) = enum_variant_field_ty(
            verifier,
            enum_ty,
            *self.variant(),
            *self.field(),
            location.clone(),
            "enum.extract",
        ) else {
            return;
        };

        verifier.expect_result_ty(inst_id, field_ty, location);
    }
}

impl VerifyInst for data::EnumAssertVariantRef {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        let Some(object_ty) = verifier.value_ty(*self.object()) else {
            return;
        };
        let Some(enum_ty) = enum_object_ty(
            verifier,
            object_ty,
            location.clone(),
            "enum.assert_variant_ref",
        ) else {
            return;
        };
        if variant_payload_tys(
            verifier,
            enum_ty,
            *self.variant(),
            location.clone(),
            "enum.assert_variant_ref",
        )
        .is_none()
        {
            return;
        }
        expect_objref_result(
            verifier,
            inst_id,
            Type::Compound(enum_ty),
            location,
            "enum.assert_variant_ref",
        );
    }
}

impl VerifyInst for data::EnumSetTag {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        let Some(object_ty) = verifier.value_ty(*self.object()) else {
            return;
        };
        let Some(enum_ty) = enum_object_ty(verifier, object_ty, location.clone(), "enum.set_tag")
        else {
            return;
        };
        if variant_payload_tys(
            verifier,
            enum_ty,
            *self.variant(),
            location.clone(),
            "enum.set_tag",
        )
        .is_none()
        {
            return;
        }
        verifier.expect_no_result(inst_id, location);
    }
}

impl VerifyInst for data::EnumWriteVariant {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        let Some(object_ty) = verifier.value_ty(*self.object()) else {
            return;
        };
        let Some(enum_ty) =
            enum_object_ty(verifier, object_ty, location.clone(), "enum.write_variant")
        else {
            return;
        };
        let Some(payload_tys) = variant_payload_tys(
            verifier,
            enum_ty,
            *self.variant(),
            location.clone(),
            "enum.write_variant",
        ) else {
            return;
        };

        if payload_tys.len() != self.values().len() {
            verifier.emit(
                Diagnostic::error(
                    DiagnosticCode::InstOperandTypeMismatch,
                    "enum.write_variant payload arity does not match variant payload",
                    location.clone(),
                )
                .with_note(format!(
                    "expected {}, found {}",
                    payload_tys.len(),
                    self.values().len()
                )),
            );
        }

        for (&value, &expected_ty) in self.values().iter().zip(payload_tys.iter()) {
            let Some(actual_ty) = verifier.value_ty(value) else {
                return;
            };
            if actual_ty != expected_ty {
                verifier.emit(
                    Diagnostic::error(
                        DiagnosticCode::InstOperandTypeMismatch,
                        "enum.write_variant payload type does not match the selected variant field type",
                        location.clone(),
                    )
                    .with_note(format!("expected {:?}, found {:?}", expected_ty, actual_ty)),
                );
            }
        }

        verifier.expect_no_result(inst_id, location);
    }
}

impl VerifyInst for data::EnumGetTag {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        let Some(object_ty) = verifier.value_ty(*self.object()) else {
            return;
        };
        let Some(enum_ty) = enum_object_ty(verifier, object_ty, location.clone(), "enum.get_tag")
        else {
            return;
        };
        verifier.expect_result_ty(inst_id, Type::EnumTag(enum_ty), location);
    }
}

impl VerifyInst for data::EnumProj {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        let Some(object_ty) = verifier.value_ty(*self.object()) else {
            return;
        };
        let Some(enum_ty) = enum_object_ty(verifier, object_ty, location.clone(), "enum.proj")
        else {
            return;
        };
        let Some(field_ty) = enum_variant_field_ty(
            verifier,
            enum_ty,
            *self.variant(),
            *self.field(),
            location.clone(),
            "enum.proj",
        ) else {
            return;
        };
        expect_objref_result(verifier, inst_id, field_ty, location, "enum.proj");
    }
}

impl VerifyInst for data::ObjMaterializeStack {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        let Some(object_ty) = verifier.value_ty(*self.object()) else {
            return;
        };
        let Some(elem_ty) = verifier.objref_ty(object_ty) else {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                "obj.materialize.stack operand must be an object reference",
                location.clone(),
            ));
            return;
        };
        if verifier.pointee_ty(verifier.inst_result_ty(inst_id).unwrap_or(Type::Unit))
            != Some(elem_ty)
        {
            verifier.emit(
                Diagnostic::error(
                    DiagnosticCode::InstResultTypeMismatch,
                    "obj.materialize.stack result must be a raw pointer to the object type",
                    verifier.inst_location(inst_id),
                )
                .with_note(format!(
                    "expected pointer to {:?}, found {:?}",
                    elem_ty,
                    verifier.inst_result_ty(inst_id)
                )),
            );
        }
    }
}

impl VerifyInst for data::ObjFromPtr {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        let Some(ptr_ty) = verifier.value_ty(*self.ptr()) else {
            return;
        };
        let Some(elem_ty) = verifier.pointee_ty(ptr_ty) else {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                "obj.from_ptr operand must be a raw pointer",
                location,
            ));
            return;
        };
        let result_ty = verifier.inst_result_ty(inst_id).unwrap_or(Type::Unit);
        if verifier.objref_ty(result_ty) != Some(elem_ty) {
            verifier.emit(
                Diagnostic::error(
                    DiagnosticCode::InstResultTypeMismatch,
                    "obj.from_ptr result must be an object reference to the pointee type",
                    location,
                )
                .with_note(format!(
                    "expected object reference to {elem_ty:?}, found {result_ty:?}"
                )),
            );
        }
    }
}

impl VerifyInst for data::MemAllocDynamic {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        let Some(size_ty) = verifier.value_ty(*self.size()) else {
            return;
        };
        if !size_ty.is_integral() {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                "mem.alloc_dynamic size must be integral",
                location.clone(),
            ));
        }
        let Some(result_ty) = verifier.inst_result_ty(inst_id) else {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstResultTypeMismatch,
                "mem.alloc_dynamic must produce a pointer result",
                location,
            ));
            return;
        };
        if !is_pointer_ty(verifier.ctx, result_ty) {
            verifier.emit(
                Diagnostic::error(
                    DiagnosticCode::InstResultTypeMismatch,
                    "mem.alloc_dynamic result must be a raw pointer",
                    verifier.inst_location(inst_id),
                )
                .with_note(format!("found {:?}", result_ty)),
            );
        }
    }
}

impl VerifyInst for data::Gep {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        let Some(expected_pointee) = verifier.gep_result_pointee(self.values(), location.clone())
        else {
            return;
        };
        let Some(result_ty) = verifier.inst_result_ty(inst_id) else {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstResultTypeMismatch,
                "gep must produce a pointer result",
                location,
            ));
            return;
        };
        if verifier.pointee_ty(result_ty) != Some(expected_pointee) {
            verifier.emit(
                Diagnostic::error(
                    DiagnosticCode::InstResultTypeMismatch,
                    "gep result type does not match computed pointee type",
                    verifier.inst_location(inst_id),
                )
                .with_note(format!(
                    "expected pointer to {:?}, found {:?}",
                    expected_pointee, result_ty
                )),
            );
        }
    }
}

impl VerifyInst for data::AggMake {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        let compound = match *self.ty() {
            Type::Compound(cmpd_ref) => verifier
                .ctx
                .with_ty_store(|store| store.get_compound(cmpd_ref).cloned()),
            _ => None,
        };
        // A struct's field types, or an array's element type for every index.
        let (count, fields, elem) = match compound {
            Some(CompoundType::Struct(data)) => (data.fields.len(), data.fields, Type::Unit),
            Some(CompoundType::Array { elem, len }) => (len, Vec::new(), elem),
            _ => {
                verifier.emit(
                    Diagnostic::error(
                        DiagnosticCode::InstOperandTypeMismatch,
                        "agg.make type must be a struct or array",
                        location,
                    )
                    .with_note(format!("found {:?}", self.ty())),
                );
                return;
            }
        };
        if count != self.values().len() {
            verifier.emit(
                Diagnostic::error(
                    DiagnosticCode::InstOperandTypeMismatch,
                    "agg.make operand count does not match the type's fields",
                    location.clone(),
                )
                .with_note(format!("expected {count}, found {}", self.values().len())),
            );
        }
        for (index, &value) in self.values().iter().enumerate().take(count) {
            let expected_ty = fields.get(index).copied().unwrap_or(elem);
            if let Some(actual_ty) = verifier.value_ty(value)
                && actual_ty != expected_ty
            {
                verifier.emit(
                    Diagnostic::error(
                        DiagnosticCode::InstOperandTypeMismatch,
                        "agg.make operand type does not match its field type",
                        location.clone(),
                    )
                    .with_note(format!(
                        "operand {index}: expected {expected_ty:?}, found {actual_ty:?}"
                    )),
                );
            }
        }
        verifier.expect_result_ty(inst_id, *self.ty(), location);
    }
}

impl VerifyInst for data::InsertValue {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        let Some(dest_ty) = verifier.value_ty(*self.dest()) else {
            return;
        };
        let Some(index_ty) = verifier.value_ty(*self.idx()) else {
            return;
        };
        if !index_ty.is_integral() {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                "insert_value index must be integral",
                location.clone(),
            ));
            return;
        }
        let Some(field_ty) =
            verifier.aggregate_field_ty(dest_ty, *self.idx(), true, location.clone())
        else {
            return;
        };
        if let Some(value_ty) = verifier.value_ty(*self.value())
            && value_ty != field_ty
        {
            verifier.emit(
                Diagnostic::error(
                    DiagnosticCode::InstOperandTypeMismatch,
                    "insert_value payload type does not match aggregate field type",
                    location.clone(),
                )
                .with_note(format!("expected {:?}, found {:?}", field_ty, value_ty)),
            );
        }
        verifier.expect_result_ty(inst_id, dest_ty, location);
    }
}

impl VerifyInst for data::ExtractValue {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        let Some(dest_ty) = verifier.value_ty(*self.dest()) else {
            return;
        };
        let Some(index_ty) = verifier.value_ty(*self.idx()) else {
            return;
        };
        if !index_ty.is_integral() {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                "extract_value index must be integral",
                location.clone(),
            ));
            return;
        }
        let Some(field_ty) =
            verifier.aggregate_field_ty(dest_ty, *self.idx(), false, location.clone())
        else {
            return;
        };
        verifier.expect_result_ty(inst_id, field_ty, location);
    }
}

impl VerifyInst for data::GetFunctionPtr {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        let Some(sig) = verifier.ctx.get_sig(*self.func()) else {
            verifier.emit(
                Diagnostic::error(
                    DiagnosticCode::InvalidFuncRef,
                    "get_function_ptr references unknown function",
                    location,
                )
                .with_note(format!("missing function id {}", self.func().as_u32())),
            );
            return;
        };
        if sig.is_variadic() {
            verifier.emit(
                Diagnostic::error(
                    DiagnosticCode::InstOperandTypeMismatch,
                    "get_function_ptr cannot take the address of a variadic function",
                    location,
                )
                .with_note(format!("callee is {}", sig.name())),
            );
            return;
        }
        let Some(result_ty) = verifier.inst_result_ty(inst_id) else {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstResultTypeMismatch,
                "get_function_ptr must produce a result",
                verifier.inst_location(inst_id),
            ));
            return;
        };
        let Some(Type::Compound(func_cmpd_ref)) = verifier.pointee_ty(result_ty) else {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstResultTypeMismatch,
                "get_function_ptr result must be a pointer to function type",
                verifier.inst_location(inst_id),
            ));
            return;
        };
        let matches = verifier.ctx.with_ty_store(|store| {
            let Some(cmpd) = store.get_compound(func_cmpd_ref) else {
                return false;
            };
            matches!(cmpd, CompoundType::Func { args, ret_tys } if args.as_slice() == sig.args() && ret_tys.as_slice() == sig.ret_tys())
        });
        if !matches {
            verifier.emit(
                Diagnostic::error(
                    DiagnosticCode::InstResultTypeMismatch,
                    "get_function_ptr result type does not match callee signature",
                    verifier.inst_location(inst_id),
                )
                .with_note(format!(
                    "callee signature is {}({:?}) -> {:?}",
                    sig.name(),
                    sig.args(),
                    sig.ret_tys()
                )),
            );
        }
    }
}

impl VerifyInst for data::SymAddr {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        verifier.verify_symbol_ref(self.sym(), location.clone());
        if let data::SymbolRef::Func(func) = self.sym()
            && let Some(sig) = verifier.ctx.get_sig(*func)
            && sig.is_variadic()
        {
            verifier.emit(
                Diagnostic::error(
                    DiagnosticCode::InstOperandTypeMismatch,
                    "sym_addr cannot take the address of a variadic function",
                    location.clone(),
                )
                .with_note(format!("function is {}", sig.name())),
            );
        }
        verifier.expect_result_ty(inst_id, verifier.ctx.type_layout.pointer_repl(), location);
    }

    fn actual_arity(&self) -> Option<usize> {
        Some(1)
    }
}

impl VerifyInst for data::SymSize {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        verifier.verify_symbol_ref(self.sym(), location.clone());
        verifier.expect_result_ty(inst_id, verifier.ctx.type_layout.pointer_repl(), location);
    }

    fn actual_arity(&self) -> Option<usize> {
        Some(1)
    }
}

impl VerifyInst for control_flow::Jump {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        verifier.expect_no_result(inst_id, verifier.inst_location(inst_id));
    }
}

impl VerifyInst for control_flow::Br {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        if let Some(cond_ty) = verifier.value_ty(*self.cond())
            && cond_ty != Type::I1
        {
            verifier.emit(
                Diagnostic::error(
                    DiagnosticCode::InstOperandTypeMismatch,
                    "branch condition type must be i1",
                    verifier.inst_location(inst_id),
                )
                .with_note(format!("found condition type {:?}", cond_ty)),
            );
        }
        verifier.expect_no_result(inst_id, verifier.inst_location(inst_id));
    }
}

impl VerifyInst for control_flow::BrTable {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        let Some(scrutinee_ty) = verifier.value_ty(*self.scrutinee()) else {
            verifier.expect_no_result(inst_id, location);
            return;
        };
        let enum_tag_scrutinee = scrutinee_ty.is_enum_tag();
        if !enum_tag_scrutinee && !scrutinee_ty.is_integral() {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                "br_table scrutinee must be integral or an enum tag",
                location.clone(),
            ));
        }
        let mut seen_keys = FxHashSet::default();
        for (key, _) in self.table() {
            let Some(key_ty) = verifier.value_ty(*key) else {
                continue;
            };
            if key_ty != scrutinee_ty {
                verifier.emit(
                    Diagnostic::error(
                        DiagnosticCode::InstOperandTypeMismatch,
                        "br_table key type must match scrutinee type",
                        location.clone(),
                    )
                    .with_note(format!("scrutinee {:?}, key {:?}", scrutinee_ty, key_ty)),
                );
            }
            let Some(imm) = verifier.value_imm(*key) else {
                verifier.emit(Diagnostic::error(
                    DiagnosticCode::InstOperandTypeMismatch,
                    "br_table keys must be immediate values",
                    location.clone(),
                ));
                continue;
            };
            if !seen_keys.insert(imm) {
                verifier.emit(Diagnostic::error(
                    DiagnosticCode::InstOperandTypeMismatch,
                    "br_table has duplicate key",
                    location.clone(),
                ));
            }
        }
        if self.default().is_none() {
            match scrutinee_ty {
                Type::EnumTag(enum_ref) => {
                    let variant_count = verifier.ctx.with_ty_store(|store| {
                        store.enum_data(enum_ref).map(|data| data.variants.len())
                    });
                    if let Some(variant_count) = variant_count {
                        let exhaustive = seen_keys.len() == variant_count
                            && seen_keys.iter().all(|imm| {
                                imm.to_nonnegative_usize()
                                    .is_some_and(|idx| idx < variant_count)
                            });
                        if !exhaustive {
                            verifier.emit(Diagnostic::error(
                                DiagnosticCode::NonExhaustiveBrTable,
                                "default-less br_table over enum tag must cover every variant",
                                location.clone(),
                            ));
                        }
                    }
                }
                _ => {
                    verifier.emit(Diagnostic::error(
                        DiagnosticCode::NonExhaustiveBrTable,
                        "br_table without a default requires an exhaustive enum tag scrutinee",
                        location.clone(),
                    ));
                }
            }
        }
        verifier.expect_no_result(inst_id, location);
    }

    fn actual_arity(&self) -> Option<usize> {
        Some(1 + usize::from(self.default().is_some()) + self.table().len())
    }
}

impl VerifyInst for control_flow::Phi {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let _ = verifier.ensure_result_exists(inst_id, verifier.inst_location(inst_id));
    }

    fn actual_arity(&self) -> Option<usize> {
        Some(self.args().len())
    }
}

impl VerifyInst for control_flow::Call {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        let Some(callee_sig) = verifier.ctx.get_sig(*self.callee()) else {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InvalidFuncRef,
                "call references unknown callee",
                location,
            ));
            return;
        };
        let (fixed, variadic) = (callee_sig.args().len(), callee_sig.is_variadic());
        if self.args().len() < fixed || !variadic && self.args().len() > fixed {
            let at_least = if variadic { "at least " } else { "" };
            verifier.emit(
                Diagnostic::error(
                    DiagnosticCode::CallArityMismatch,
                    "call argument count does not match callee signature",
                    verifier.inst_location(inst_id),
                )
                .with_note(format!(
                    "expected {at_least}{fixed}, found {}",
                    self.args().len()
                )),
            );
        }
        for (index, (arg, expected_ty)) in self.args().iter().zip(callee_sig.args()).enumerate() {
            if let Some(actual_ty) = verifier.value_ty(*arg)
                && actual_ty != *expected_ty
            {
                verifier.emit(
                    Diagnostic::error(
                        DiagnosticCode::CallArgTypeMismatch,
                        "call argument type does not match callee signature",
                        verifier.inst_location(inst_id),
                    )
                    .with_note(format!(
                        "arg {index}: expected {:?}, found {:?}",
                        expected_ty, actual_ty
                    )),
                );
            }
        }
        // Passes see no parameter for an extra argument of a variadic call,
        // so it must not carry an object reference.
        let extras = match self.args().get(fixed..) {
            Some(extras) if variadic => extras,
            _ => &[],
        };
        for (index, &arg) in (fixed..).zip(extras) {
            let Some(ty) = verifier.value_ty(arg) else {
                continue;
            };
            let message = if !is_variadic_arg_ty(verifier.ctx, ty) {
                "variadic call argument must be i32, i64 or a pointer"
            } else if has_obj_ref_in_signature(verifier.ctx, ty) {
                "variadic call argument must not point to object references"
            } else if has_enum_in_signature(verifier.ctx, ty) {
                "variadic call argument must not point to first-class enums or enum tags"
            } else {
                continue;
            };
            verifier.emit(
                Diagnostic::error(
                    DiagnosticCode::CallArgTypeMismatch,
                    message,
                    verifier.inst_location(inst_id),
                )
                .with_note(format!("arg {index}: found {ty:?}")),
            );
        }
        verifier.expect_result_tys(
            inst_id,
            callee_sig.ret_tys(),
            verifier.inst_location(inst_id),
        );
    }
}

impl VerifyInst for control_flow::Return {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        let expected_ret_tys = verifier
            .sig
            .as_ref()
            .map(|sig| sig.ret_tys().to_vec())
            .unwrap_or_default();
        let actual_args = self.args().as_slice();
        if expected_ret_tys.len() != actual_args.len() {
            verifier.emit(
                Diagnostic::error(
                    DiagnosticCode::ReturnTypeMismatch,
                    "return value count does not match function signature",
                    location,
                )
                .with_note(format!(
                    "expected {}, found {}",
                    expected_ret_tys.len(),
                    actual_args.len()
                )),
            );
        }
        for (index, (value, expected_ty)) in actual_args.iter().zip(expected_ret_tys).enumerate() {
            if let Some(actual_ty) = verifier.value_ty(*value)
                && actual_ty != expected_ty
            {
                verifier.emit(
                    Diagnostic::error(
                        DiagnosticCode::ReturnTypeMismatch,
                        "return value type does not match function return type",
                        verifier.inst_location(inst_id),
                    )
                    .with_note(format!(
                        "return {index}: expected {:?}, found {:?}",
                        expected_ty, actual_ty
                    )),
                );
            }
        }
        verifier.expect_no_result(inst_id, verifier.inst_location(inst_id));
    }
}

impl VerifyInst for data::Memzero {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        if let Some(dest_ty) = verifier.value_ty(*self.dest())
            && !is_integral_or_pointer(verifier.ctx, dest_ty)
        {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                "memzero destination must be integral or pointer",
                location.clone(),
            ));
        }
        if let Some(len_ty) = verifier.value_ty(*self.len())
            && !len_ty.is_integral()
        {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                "memzero length must be integral",
                location.clone(),
            ));
        }
        verifier.expect_no_result(inst_id, location);
    }
}

impl VerifyInst for data::Memcopy {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        for (address, role) in [(*self.dest(), "destination"), (*self.src(), "source")] {
            if let Some(ty) = verifier.value_ty(address)
                && !is_integral_or_pointer(verifier.ctx, ty)
            {
                verifier.emit(Diagnostic::error(
                    DiagnosticCode::InstOperandTypeMismatch,
                    format!("memcopy {role} must be integral or pointer"),
                    location.clone(),
                ));
            }
        }
        if let Some(len_ty) = verifier.value_ty(*self.len())
            && !len_ty.is_integral()
        {
            verifier.emit(Diagnostic::error(
                DiagnosticCode::InstOperandTypeMismatch,
                "memcopy length must be integral",
                location.clone(),
            ));
        }
        verifier.expect_no_result(inst_id, location);
    }
}

impl VerifyInst for control_flow::Unreachable {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        verifier.expect_no_result(inst_id, verifier.inst_location(inst_id));
    }
}

macro_rules! impl_evm_no_result_rule {
    ($($ty:ty),+ $(,)?) => {
        $(
            impl VerifyInst for $ty {
                fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
                    verifier.verify_evm_rule_common(inst_id, &self.collect_values(), true);
                }
            }
        )+
    };
}

impl_evm_no_result_rule!(
    evm::EvmStop,
    evm::EvmInvalid,
    evm::EvmCalldataCopy,
    evm::EvmCodeCopy,
    evm::EvmExtCodeCopy,
    evm::EvmReturnDataCopy,
    evm::EvmMstore,
    evm::EvmMstore8,
    evm::EvmSstore,
    evm::EvmTstore,
    evm::EvmMcopy,
    evm::EvmLog0,
    evm::EvmLog1,
    evm::EvmLog2,
    evm::EvmLog3,
    evm::EvmLog4,
    evm::EvmReturn,
    evm::EvmReturnCode,
    evm::EvmRevert,
    evm::EvmSelfDestruct,
);

/// `sel` is an `i32`, or the `i256` EVM legalization widens it to, and `word`
/// an `i256`.
impl VerifyInst for evm::EvmRevertWord {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        verifier.expect_no_result(inst_id, location.clone());
        for (value, tys, what) in [
            (
                *self.sel(),
                &[Type::I32, Type::I256][..],
                "selector must be i32 or i256",
            ),
            (*self.word(), &[Type::I256][..], "word must be i256"),
        ] {
            if let Some(ty) = verifier.value_ty(value)
                && !tys.contains(&ty)
            {
                verifier.emit(
                    Diagnostic::error(
                        DiagnosticCode::InstOperandTypeMismatch,
                        format!("evm_revert_word {what}"),
                        location.clone(),
                    )
                    .with_note(format!("operand v{} has type {ty:?}", value.as_u32())),
                );
            }
        }
    }
}

macro_rules! impl_evm_arithmetic_rule {
    ($($ty:ty),+ $(,)?) => {
        $(
            impl VerifyInst for $ty {
                fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
                    let operands = self.collect_values();
                    verifier.verify_evm_rule_common(inst_id, &operands, false);
                    verifier.verify_evm_arithmetic_rule(inst_id, &operands);
                }
            }
        )+
    };
}

impl_evm_arithmetic_rule!(
    evm::EvmUdiv,
    evm::EvmSdiv,
    evm::EvmUmod,
    evm::EvmSmod,
    evm::EvmExp,
    evm::EvmByte,
    evm::EvmAddMod,
    evm::EvmMulMod,
    evm::EvmSignExtend,
);

impl VerifyInst for evm::EvmKeccak256Words {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        let location = verifier.inst_location(inst_id);
        verifier.verify_evm_rule_common(inst_id, self.words(), false);
        for &word in self.words() {
            if let Some(ty) = verifier.value_ty(word)
                && ty != Type::I256
            {
                verifier.emit(
                    Diagnostic::error(
                        DiagnosticCode::InstOperandTypeMismatch,
                        "evm_keccak256_words operands must be i256 words",
                        location.clone(),
                    )
                    .with_note(format!("operand v{} has type {ty:?}", word.as_u32())),
                );
            }
        }
        verifier.expect_result_ty(inst_id, Type::I256, location);
    }
}

impl VerifyInst for evm::EvmCodeLoad {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        verifier.verify_evm_rule_common(inst_id, &self.collect_values(), false);
        verifier.expect_result_ty(inst_id, Type::I256, verifier.inst_location(inst_id));
    }
}

impl VerifyInst for evm::EvmMloadBytes {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        verifier.verify_evm_rule_common(inst_id, &self.collect_values(), false);
        verifier.expect_result_ty(inst_id, Type::I256, verifier.inst_location(inst_id));
        if let Some(len) = verifier.value_imm(*self.len())
            && len.as_i256().to_u256() > U256::from(32)
        {
            verifier.emit(
                Diagnostic::error(
                    DiagnosticCode::MloadBytesLengthOutOfRange,
                    "evm_mload_bytes length must be at most 32",
                    verifier.inst_location(inst_id),
                )
                .with_note(format!("length {}", len.as_i256().to_u256())),
            );
        }
    }
}

impl VerifyInst for evm::EvmMalloc {
    fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
        verifier.verify_evm_rule_common(inst_id, &self.collect_values(), false);
        verifier.verify_evm_malloc_rule(inst_id);
    }
}

macro_rules! impl_evm_general_result_rule {
    ($($ty:ty),+ $(,)?) => {
        $(
            impl VerifyInst for $ty {
                fn verify_inst(&self, verifier: &mut FunctionVerifier<'_>, inst_id: InstId) {
                    verifier.verify_evm_rule_common(inst_id, &self.collect_values(), false);
                    verifier.verify_evm_general_result_rule(inst_id);
                }
            }
        )+
    };
}

impl_evm_general_result_rule!(
    evm::EvmKeccak256,
    evm::EvmAddress,
    evm::EvmBalance,
    evm::EvmOrigin,
    evm::EvmCaller,
    evm::EvmCallValue,
    evm::EvmCalldataLoad,
    evm::EvmCalldataSize,
    evm::EvmCodeSize,
    evm::EvmGasPrice,
    evm::EvmExtCodeSize,
    evm::EvmReturnDataSize,
    evm::EvmExtCodeHash,
    evm::EvmBlockHash,
    evm::EvmCoinBase,
    evm::EvmTimestamp,
    evm::EvmNumber,
    evm::EvmPrevRandao,
    evm::EvmGasLimit,
    evm::EvmChainId,
    evm::EvmSelfBalance,
    evm::EvmBaseFee,
    evm::EvmBlobHash,
    evm::EvmBlobBaseFee,
    evm::EvmMload,
    evm::EvmSload,
    evm::EvmMsize,
    evm::EvmGas,
    evm::EvmTload,
    evm::EvmCreate,
    evm::EvmCall,
    evm::EvmCallCode,
    evm::EvmDelegateCall,
    evm::EvmCreate2,
    evm::EvmStaticCall,
);

impl FunctionVerifier<'_> {
    fn verify_evm_rule_common(&mut self, inst_id: InstId, operands: &[ValueId], no_result: bool) {
        let location = self.inst_location(inst_id);
        if no_result {
            self.expect_no_result(inst_id, location.clone());
        } else {
            let _ = self.ensure_result_exists(inst_id, location.clone());
        }

        for value in operands {
            let Some(ty) = self.value_ty(*value) else {
                continue;
            };
            if !is_integral_or_pointer(self.ctx, ty) {
                self.emit(
                    Diagnostic::error(
                        DiagnosticCode::InstOperandTypeMismatch,
                        "EVM instruction operands must be integral or pointer values",
                        location.clone(),
                    )
                    .with_note(format!(
                        "operand v{} has type {:?}",
                        value.as_u32(),
                        ty
                    )),
                );
            }
        }
    }

    fn verify_evm_arithmetic_rule(&mut self, inst_id: InstId, operands: &[ValueId]) {
        let location = self.inst_location(inst_id);
        let mut operand_ty = None;
        for value in operands {
            let Some(ty) = self.value_ty(*value) else {
                continue;
            };
            if !ty.is_integral() {
                self.emit(
                    Diagnostic::error(
                        DiagnosticCode::InstOperandTypeMismatch,
                        "EVM arithmetic operand must be integral",
                        location.clone(),
                    )
                    .with_note(format!(
                        "operand v{} has type {:?}",
                        value.as_u32(),
                        ty
                    )),
                );
            }

            if let Some(expected) = operand_ty {
                if expected != ty {
                    self.emit(
                        Diagnostic::error(
                            DiagnosticCode::InstOperandTypeMismatch,
                            "EVM arithmetic operands must have identical type",
                            location.clone(),
                        )
                        .with_note(format!("expected {:?}, found {:?}", expected, ty)),
                    );
                }
            } else {
                operand_ty = Some(ty);
            }
        }

        if let (Some(expected), Some(result_ty)) = (operand_ty, self.inst_result_ty(inst_id))
            && expected != result_ty
        {
            self.emit(
                Diagnostic::error(
                    DiagnosticCode::InstResultTypeMismatch,
                    "EVM arithmetic result type must match operand type",
                    location,
                )
                .with_note(format!("expected {:?}, found {:?}", expected, result_ty)),
            );
        }
    }

    fn verify_evm_malloc_rule(&mut self, inst_id: InstId) {
        let location = self.inst_location(inst_id);
        if let Some(result_ty) = self.inst_result_ty(inst_id)
            && !is_pointer_ty(self.ctx, result_ty)
        {
            self.emit(
                Diagnostic::error(
                    DiagnosticCode::InstResultTypeMismatch,
                    "evm_malloc result must be a pointer type",
                    location,
                )
                .with_note(format!("found result type {:?}", result_ty)),
            );
        }
    }

    fn verify_evm_general_result_rule(&mut self, inst_id: InstId) {
        let location = self.inst_location(inst_id);
        if let Some(result_ty) = self.inst_result_ty(inst_id)
            && !result_ty.is_integral()
            && !is_pointer_ty(self.ctx, result_ty)
        {
            self.emit(
                Diagnostic::error(
                    DiagnosticCode::InstResultTypeMismatch,
                    "EVM instruction result must be integral or pointer",
                    location,
                )
                .with_note(format!("found result type {:?}", result_ty)),
            );
        }
    }
}
