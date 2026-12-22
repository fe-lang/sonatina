//! Wasm and SP1 share the native IR vocabulary, but cannot lower its float types.
use sonatina_ir::{Module, Type, module::ModuleCtx};
use sonatina_triple::Architecture;

use super::type_utils::iter_nested_types;

fn float_restriction(ctx: &ModuleCtx) -> Option<&'static str> {
    match ctx.triple.architecture {
        Architecture::X86_64 | Architecture::Aarch64 => None,
        Architecture::Evm => Some("floating-point types are unsupported by the EVM target"),
        Architecture::Wasm32 => Some("floating-point types are unsupported by the wasm32 backend"),
        Architecture::Riscv64im => Some("floating-point types are unsupported by the SP1 target"),
    }
}

/// The verifier checks each type as it visits its declaration or use.
pub(super) fn unsupported_type(ctx: &ModuleCtx, ty: Type) -> Option<&'static str> {
    if ty.is_float() {
        float_restriction(ctx)
    } else {
        None
    }
}

/// Backends can receive unverified modules. Enforce the same target restriction
/// before legalization, independently of the optimizer and verification level.
pub fn check_target_types(module: &Module) -> Result<(), String> {
    let ctx = &module.ctx;
    let Some(message) = float_restriction(ctx) else {
        return Ok(());
    };
    // All nested types are interned, including pointees and recursive types.
    if let Some(id) = ctx.with_ty_store(|types| {
        types.all_compounds().find_map(|(id, compound)| {
            iter_nested_types(compound)
                .into_iter()
                .any(Type::is_float)
                .then_some(id)
        })
    }) {
        return Err(format!("{message} (compound type {id:?})"));
    }
    if let Some(name) = ctx.with_gv_store(|globals| {
        globals
            .all_gv_data()
            .find(|gv| gv.ty.is_float())
            .map(|gv| gv.symbol.clone())
    }) {
        return Err(format!("{message} (global `{name}`)"));
    }
    for func in ctx.declared_func_refs() {
        let in_signature = ctx.func_sig(func, |sig| {
            sig.args()
                .iter()
                .chain(sig.ret_tys())
                .any(|ty| ty.is_float())
        });
        if in_signature
            || module
                .func_store
                .try_view(func, |body| {
                    body.dfg
                        .values_iter()
                        .any(|(id, _)| body.dfg.value_ty(id).is_float())
                })
                .unwrap_or(false)
        {
            return Err(ctx.func_sig(func, |sig| format!("{message} (function `{}`)", sig.name())));
        }
    }
    Ok(())
}
