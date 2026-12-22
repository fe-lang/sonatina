use rustc_hash::FxHashSet;
use sonatina_ir::{
    Type, Value,
    inst::{data, downcast},
    module::ModuleCtx,
    types::{CompoundType, CompoundTypeRef},
};
use sonatina_triple::Architecture;

use crate::{
    diagnostic::{Diagnostic, DiagnosticCode, Location},
    verify::{
        module_invariants::has_by_value_function_type_in_signature,
        type_utils::{enum_tag_out_of_range, is_type_inhabited},
    },
};

use super::FunctionVerifier;

impl FunctionVerifier<'_> {
    pub(super) fn check_signature_and_values(&mut self) {
        let Some(sig) = self.sig.clone() else {
            self.emit(Diagnostic::error(
                DiagnosticCode::InvalidSignature,
                "function signature is missing in module context",
                Location::Function(self.func_ref),
            ));
            return;
        };

        if self.func.arg_values.len() != sig.args().len() {
            self.emit(
                Diagnostic::error(
                    DiagnosticCode::InvalidSignature,
                    "argument value count does not match function signature",
                    Location::Function(self.func_ref),
                )
                .with_note(format!(
                    "expected {}, found {}",
                    sig.args().len(),
                    self.func.arg_values.len()
                )),
            );
        }

        for (index, value) in self.func.arg_values.iter().enumerate() {
            let Some(value_data) = self.func.dfg.get_value(*value) else {
                self.emit(
                    Diagnostic::error(
                        DiagnosticCode::InvalidValueRef,
                        "function argument references missing value",
                        Location::Function(self.func_ref),
                    )
                    .with_note(format!(
                        "arg index {index} uses missing value {}",
                        value.as_u32()
                    )),
                );
                continue;
            };

            match value_data {
                Value::Arg { ty, idx } => {
                    if !self.is_type_valid(*ty) {
                        self.emit(
                            Diagnostic::error(
                                DiagnosticCode::InvalidTypeRef,
                                "argument value has an invalid type",
                                Location::Value {
                                    func: self.func_ref,
                                    value: *value,
                                },
                            )
                            .with_note(format!("arg index {index}")),
                        );
                    } else if !is_type_inhabited(self.ctx, *ty) {
                        self.emit(
                            Diagnostic::error(
                                DiagnosticCode::InvalidSignature,
                                "argument value has an uninhabited type",
                                Location::Value {
                                    func: self.func_ref,
                                    value: *value,
                                },
                            )
                            .with_note(format!("arg index {index}")),
                        );
                    }
                    if self.func.is_noalias_arg(*value) && !ty.is_obj_ref(self.ctx) {
                        self.emit(
                            Diagnostic::error(
                                DiagnosticCode::InvalidSignature,
                                "only an object reference argument can be noalias",
                                Location::Value {
                                    func: self.func_ref,
                                    value: *value,
                                },
                            )
                            .with_note(format!("arg index {index}")),
                        );
                    }
                    if has_by_value_function_type_in_signature(self.ctx, *ty) {
                        self.emit(
                            Diagnostic::error(
                                DiagnosticCode::InvalidSignature,
                                "argument value type contains a by-value function type",
                                Location::Value {
                                    func: self.func_ref,
                                    value: *value,
                                },
                            )
                            .with_note(format!("arg index {index}")),
                        );
                    }

                    if *idx != index {
                        self.emit(
                            Diagnostic::error(
                                DiagnosticCode::ValueTypeMismatch,
                                "argument value index does not match its position",
                                Location::Value {
                                    func: self.func_ref,
                                    value: *value,
                                },
                            )
                            .with_note(format!("expected index {index}, found {idx}")),
                        );
                    }

                    if let Some(expected) = sig.args().get(index)
                        && ty != expected
                    {
                        self.emit(
                            Diagnostic::error(
                                DiagnosticCode::ValueTypeMismatch,
                                "argument value type does not match function signature",
                                Location::Value {
                                    func: self.func_ref,
                                    value: *value,
                                },
                            )
                            .with_note(format!("expected {:?}, found {:?}", expected, ty)),
                        );
                    }
                }
                _ => {
                    self.emit(Diagnostic::error(
                        DiagnosticCode::ValueTypeMismatch,
                        "function argument table contains non-argument value",
                        Location::Value {
                            func: self.func_ref,
                            value: *value,
                        },
                    ));
                }
            }
        }

        for (value_id, value_data) in self.func.dfg.values_iter() {
            if matches!(self.ctx.triple.architecture, Architecture::Evm)
                && !matches!(value_data, Value::Arg { .. })
                && matches!(self.value_ty(value_id), Some(Type::F32 | Type::F64))
            {
                self.emit(Diagnostic::error(
                    DiagnosticCode::InvalidTypeRef,
                    "floating-point types are unsupported by the EVM target",
                    Location::Value {
                        func: self.func_ref,
                        value: value_id,
                    },
                ));
            }
            match value_data {
                Value::Immediate { imm, ty } => {
                    if imm.ty() != *ty {
                        self.emit(
                            Diagnostic::error(
                                DiagnosticCode::ValueTypeMismatch,
                                "immediate value stores mismatched type metadata",
                                Location::Value {
                                    func: self.func_ref,
                                    value: value_id,
                                },
                            )
                            .with_note(format!(
                                "immediate is {:?}, value type is {:?}",
                                imm.ty(),
                                ty
                            )),
                        );
                    }
                    if let Some(variants) = enum_tag_out_of_range(self.ctx, *imm) {
                        self.emit(
                            Diagnostic::error(
                                DiagnosticCode::EnumTagOutOfRange,
                                "enum tag immediate is not a variant index",
                                Location::Value {
                                    func: self.func_ref,
                                    value: value_id,
                                },
                            )
                            .with_note(format!("found tag {imm}, enum has {variants} variants")),
                        );
                    }
                    let message = if !self.is_type_valid(*ty) {
                        "immediate value has an invalid type"
                    } else if !is_type_inhabited(self.ctx, *ty) {
                        "SSA value has an uninhabited type"
                    } else {
                        continue;
                    };
                    self.emit(Diagnostic::error(
                        DiagnosticCode::InvalidTypeRef,
                        message,
                        Location::Value {
                            func: self.func_ref,
                            value: value_id,
                        },
                    ));
                }
                Value::Arg { ty, idx } => {
                    if !self.is_type_valid(*ty) {
                        self.emit(
                            Diagnostic::error(
                                DiagnosticCode::InvalidTypeRef,
                                "argument value has an invalid type",
                                Location::Value {
                                    func: self.func_ref,
                                    value: value_id,
                                },
                            )
                            .with_note(format!("arg index {}", idx)),
                        );
                    } else if !is_type_inhabited(self.ctx, *ty) {
                        self.emit(
                            Diagnostic::error(
                                DiagnosticCode::InvalidSignature,
                                "argument value has an uninhabited type",
                                Location::Value {
                                    func: self.func_ref,
                                    value: value_id,
                                },
                            )
                            .with_note(format!("arg index {}", idx)),
                        );
                    }
                    if has_by_value_function_type_in_signature(self.ctx, *ty) {
                        self.emit(
                            Diagnostic::error(
                                DiagnosticCode::InvalidSignature,
                                "argument value type contains a by-value function type",
                                Location::Value {
                                    func: self.func_ref,
                                    value: value_id,
                                },
                            )
                            .with_note(format!("arg index {}", idx)),
                        );
                    }

                    let expected = sig.args().get(*idx);
                    if expected.is_none() {
                        self.emit(
                            Diagnostic::error(
                                DiagnosticCode::ValueTypeMismatch,
                                "argument value index is out of signature bounds",
                                Location::Value {
                                    func: self.func_ref,
                                    value: value_id,
                                },
                            )
                            .with_note(format!("arg index {} is out of bounds", idx)),
                        );
                    } else if Some(ty) != expected {
                        self.emit(
                            Diagnostic::error(
                                DiagnosticCode::ValueTypeMismatch,
                                "argument value type does not match signature",
                                Location::Value {
                                    func: self.func_ref,
                                    value: value_id,
                                },
                            )
                            .with_note(format!("expected {:?}, found {:?}", expected, ty)),
                        );
                    }
                }
                Value::Inst { inst, ty, .. } => {
                    if !self.func.dfg.has_inst(*inst) {
                        self.emit(
                            Diagnostic::error(
                                DiagnosticCode::InvalidInstRef,
                                "value points to an instruction that does not exist",
                                Location::Value {
                                    func: self.func_ref,
                                    value: value_id,
                                },
                            )
                            .with_note(format!("missing instruction id {}", inst.as_u32())),
                        );
                    }
                    if !self.is_type_valid(*ty) {
                        self.emit(Diagnostic::error(
                            DiagnosticCode::InvalidTypeRef,
                            "instruction value has invalid type",
                            Location::Value {
                                func: self.func_ref,
                                value: value_id,
                            },
                        ));
                    } else if !is_type_inhabited(self.ctx, *ty) {
                        self.emit(Diagnostic::error(
                            DiagnosticCode::InvalidTypeRef,
                            "SSA value has an uninhabited type",
                            Location::Value {
                                func: self.func_ref,
                                value: value_id,
                            },
                        ));
                    }
                }
                Value::Global { gv, ty } => {
                    if self.ctx.with_gv_store(|store| store.get(*gv).is_none()) {
                        self.emit(
                            Diagnostic::error(
                                DiagnosticCode::InvalidGlobalRef,
                                "value references a global that does not exist",
                                Location::Value {
                                    func: self.func_ref,
                                    value: value_id,
                                },
                            )
                            .with_note(format!("missing global id {}", gv.as_u32())),
                        );
                    } else {
                        let expected_gv_ty = self.ctx.with_gv_store(|store| store.ty(*gv));
                        let matches = self
                            .pointee_ty(*ty)
                            .is_some_and(|pointee| pointee == expected_gv_ty);
                        if !matches {
                            self.emit(
                                Diagnostic::error(
                                    DiagnosticCode::ValueTypeMismatch,
                                    "global value does not have pointer-to-global type",
                                    Location::Value {
                                        func: self.func_ref,
                                        value: value_id,
                                    },
                                )
                                .with_note(format!(
                                    "global type is {:?}, value type is {:?}",
                                    expected_gv_ty, ty
                                )),
                            );
                        }
                    }
                }
                Value::Zero { ty } => {
                    let message = if !self.is_type_valid(*ty) {
                        "zero value has invalid type"
                    } else if !has_zero_value(self.ctx, *ty) {
                        "zero value of a type with no zero: an enum without variants or a function"
                    } else {
                        continue;
                    };
                    self.emit(Diagnostic::error(
                        DiagnosticCode::InvalidTypeRef,
                        message,
                        Location::Value {
                            func: self.func_ref,
                            value: value_id,
                        },
                    ));
                }
            }
        }
    }

    /// Rejects a store, tag write or variant write into the object of a
    /// `readonly` argument, made through the argument or its projections.
    /// Writes through other derived references, such as pointers, go
    /// unchecked.
    pub(super) fn check_readonly_args(&mut self) {
        let Some(sig) = &self.sig else {
            return;
        };
        let readonly: Vec<_> = sig
            .readonly_args()
            .filter_map(|idx| self.func.arg_values.get(idx).copied())
            .collect();
        if readonly.is_empty() {
            return;
        }
        let is = self.ctx.inst_set;
        let dfg = &self.func.dfg;
        let written: Vec<_> = self
            .block_order
            .iter()
            .flat_map(|block| &self.block_to_insts[block])
            .filter_map(|&inst| {
                let data = dfg.inst(inst);
                let mut object = downcast::<&data::ObjStore>(is, data)
                    .map(|store| *store.object())
                    .or_else(|| downcast::<&data::EnumSetTag>(is, data).map(|tag| *tag.object()))
                    .or_else(|| {
                        downcast::<&data::EnumWriteVariant>(is, data).map(|write| *write.object())
                    })?;
                // Dominance holds, so projection chains end.
                while let Some(base) = dfg.value_inst(object).and_then(|def| {
                    let data = dfg.inst(def);
                    downcast::<&data::ObjProj>(is, data)
                        .map(|proj| proj.values()[0])
                        .or_else(|| {
                            downcast::<&data::ObjIndex>(is, data).map(|index| *index.object())
                        })
                        .or_else(|| {
                            downcast::<&data::EnumProj>(is, data).map(|proj| *proj.object())
                        })
                }) {
                    object = base;
                }
                readonly.contains(&object).then_some(inst)
            })
            .collect();
        for inst in written {
            self.emit(Diagnostic::error(
                DiagnosticCode::InvalidSignature,
                "a readonly argument's object cannot be written",
                self.inst_location(inst),
            ));
        }
    }
}

/// Whether `ty` has a value whose bits are all zero, `zero.ty`: an enum or its
/// tag needs a variant 0, whose fields need one in turn, and a function type
/// has none.
fn has_zero_value(ctx: &ModuleCtx, ty: Type) -> bool {
    fn inner(ctx: &ModuleCtx, ty: Type, visiting: &mut FxHashSet<CompoundTypeRef>) -> bool {
        let compound_ref = match ty {
            Type::EnumTag(compound) => {
                return ctx.with_ty_store(|store| {
                    store.enum_data(compound).is_some_and(|data| {
                        data.variants.first().is_some_and(|variant| {
                            variant
                                .fields
                                .iter()
                                .all(|&field| is_type_inhabited(ctx, field))
                        })
                    })
                });
            }
            Type::Compound(compound) => compound,
            _ => return true,
        };
        if !visiting.insert(compound_ref) {
            return false;
        }
        let compound = ctx.with_ty_store(|store| store.resolve_compound(compound_ref).clone());
        let ok = match compound {
            CompoundType::Array { elem, len } => len == 0 || inner(ctx, elem, visiting),
            CompoundType::Struct(data) => {
                data.fields.iter().all(|&field| inner(ctx, field, visiting))
            }
            CompoundType::Enum(data) => data.variants.first().is_some_and(|variant| {
                variant
                    .fields
                    .iter()
                    .all(|&field| inner(ctx, field, visiting))
            }),
            CompoundType::Func { .. } => false,
            CompoundType::Ptr(_) | CompoundType::ObjRef(_) | CompoundType::ConstRef(_) => true,
        };
        visiting.remove(&compound_ref);
        ok
    }

    inner(ctx, ty, &mut FxHashSet::default())
}
