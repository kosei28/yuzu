//! Metadata field projection (`FieldMeta`, `VariantMeta`) and `std:type` reflection dispatch.

use yuzu_base::Span;
use yuzu_diagnostics::ErrorCode;
use yuzu_resolve::StdBuiltinFn;
use yuzu_ty::reflect::{
    ReflectEnv, eval_type_fields, eval_type_inner, eval_type_predicate, eval_type_variants,
    resolve_type_decl,
};
use yuzu_ty::{ComptimeHost, ComptimeValue, TyId};

use crate::DefaultComptimeEngine;
use crate::budget::ComptimeError;

pub(crate) fn eval_meta_field(
    val: ComptimeValue,
    fname: &str,
    span: Span,
) -> Result<ComptimeValue, ComptimeError> {
    match val {
        ComptimeValue::FieldMeta { name, ty } => match fname {
            "name" => Ok(ComptimeValue::String(name)),
            "ty" => Ok(ComptimeValue::TypeVal(ty)),
            _ => Err(ComptimeError::error(
                ErrorCode::E0310,
                format!("`FieldMeta` has no field `{fname}` (expected `name` or `ty`)"),
                span,
                "unknown field",
            )),
        },
        ComptimeValue::VariantMeta {
            tag,
            has_payload,
            payload_ty,
        } => match fname {
            "tag" => Ok(ComptimeValue::String(tag)),
            "hasPayload" => Ok(ComptimeValue::Bool(has_payload)),
            "payloadTy" => payload_ty.map(ComptimeValue::TypeVal).ok_or_else(|| {
                ComptimeError::error(
                    ErrorCode::E0510,
                    format!("variant `#{tag}` has no payload type"),
                    span,
                    "no payload on variant",
                )
            }),
            _ => Err(ComptimeError::error(
                ErrorCode::E0310,
                format!("`VariantMeta` has no field `{fname}`"),
                span,
                "unknown field",
            )),
        },
        _ => Err(ComptimeError::error(
            ErrorCode::E0503,
            format!("cannot access field `{fname}` on non-record comptime value"),
            span,
            "not a record",
        )),
    }
}

pub(crate) fn eval_type_builtin(
    engine: &mut DefaultComptimeEngine,
    host: &mut ComptimeHost<'_>,
    builtin: StdBuiltinFn,
    args: &[ComptimeValue],
    span: Span,
) -> Result<ComptimeValue, ComptimeError> {
    let target_ty = expect_type_val(args.first(), span)?;
    if let Some(pred) = eval_type_predicate(host.tys, host.interner, builtin, target_ty) {
        return Ok(ComptimeValue::Bool(pred));
    }
    match builtin {
        StdBuiltinFn::TypeFields => {
            let metas =
                eval_type_fields(host.tys, host.interner, target_ty, span, host.diagnostics)
                    .ok_or(ComptimeError::AlreadyReported)?;
            Ok(ComptimeValue::Array(metas))
        }
        StdBuiltinFn::TypeVariants => {
            let metas =
                eval_type_variants(host.tys, host.interner, target_ty, span, host.diagnostics)
                    .ok_or(ComptimeError::AlreadyReported)?;
            Ok(ComptimeValue::Array(metas))
        }
        StdBuiltinFn::TypeInner => {
            let inner = eval_type_inner(host.tys, host.interner, target_ty, span, host.diagnostics)
                .ok_or(ComptimeError::AlreadyReported)?;
            Ok(ComptimeValue::TypeVal(inner))
        }
        StdBuiltinFn::TypeHasDecl => {
            let Some(ComptimeValue::String(name)) = args.get(1) else {
                return Err(ComptimeError::error(
                    ErrorCode::E0510,
                    "`Type::hasDecl` expects a compile-time `String` declaration name",
                    span,
                    "expected `String`",
                ));
            };
            let mut env = ReflectEnv {
                resolved: host.resolved,
                tys: host.tys,
                interner: host.interner,
                transparent_scopes: host.transparent_scopes,
                diagnostics: host.diagnostics,
            };
            let found = resolve_type_decl(&mut env, target_ty, name, span, false).is_some();
            Ok(ComptimeValue::Bool(found))
        }
        StdBuiltinFn::TypeCallDecl => {
            let Some(ComptimeValue::String(name)) = args.get(1) else {
                return Err(ComptimeError::error(
                    ErrorCode::E0510,
                    "`Type::callDecl` expects a compile-time `String` declaration name",
                    span,
                    "expected `String`",
                ));
            };
            let mut env = ReflectEnv {
                resolved: host.resolved,
                tys: host.tys,
                interner: host.interner,
                transparent_scopes: host.transparent_scopes,
                diagnostics: host.diagnostics,
            };
            let def_id = resolve_type_decl(&mut env, target_ty, name, span, true)
                .ok_or(ComptimeError::AlreadyReported)?;
            let extra_args = args.get(2..).unwrap_or(&[]);
            engine.call_tir_fn(host, def_id, extra_args, span)
        }
        _ => Err(ComptimeError::error(
            ErrorCode::E0503,
            "standard library function cannot be evaluated during pure CTFE",
            span,
            "not supported in CTFE",
        )),
    }
}

fn expect_type_val(val: Option<&ComptimeValue>, span: Span) -> Result<TyId, ComptimeError> {
    match val {
        Some(ComptimeValue::TypeVal(ty)) => Ok(*ty),
        _ => Err(ComptimeError::error(
            ErrorCode::E0510,
            "type reflection function expects a compile-time `type` argument",
            span,
            "expected compile-time `type`",
        )),
    }
}
