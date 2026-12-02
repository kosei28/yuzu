//! Pure standard-library builtin evaluation during CTFE.

use yuzu_base::Span;
use yuzu_diagnostics::{Diagnostic, ErrorCode};
use yuzu_resolve::StdBuiltinFn;
use yuzu_ty::{ComptimeHost, ComptimeValue};

use crate::DefaultComptimeEngine;
use crate::budget::ComptimeError;
use crate::reflect::eval_type_builtin;

pub(crate) fn eval_std_builtin(
    engine: &mut DefaultComptimeEngine,
    host: &mut ComptimeHost<'_>,
    builtin: StdBuiltinFn,
    args: &[ComptimeValue],
    span: Span,
    call_span: Span,
) -> Result<ComptimeValue, ComptimeError> {
    match builtin {
        StdBuiltinFn::CompileError => {
            let msg = match args.first() {
                Some(ComptimeValue::String(s)) => s.clone(),
                _ => "compile-time error triggered".to_owned(),
            };
            Err(ComptimeError::diag(
                Diagnostic::error(ErrorCode::E0502, msg)
                    .with_primary_label(call_span, "compile-time check failed here")
                    .with_secondary_label(span, "`Compile::error` called here"),
            ))
        }
        StdBuiltinFn::IntDiv => match (args.first(), args.get(1)) {
            (Some(ComptimeValue::Int(a)), Some(ComptimeValue::Int(b))) => {
                if *b == 0 {
                    Ok(option_none(host))
                } else {
                    Ok(option_some(host, ComptimeValue::Int(a / b)))
                }
            }
            _ => Err(invalid_builtin_args("Int::div", span)),
        },
        StdBuiltinFn::IntRem => match (args.first(), args.get(1)) {
            (Some(ComptimeValue::Int(a)), Some(ComptimeValue::Int(b))) => {
                if *b == 0 {
                    Ok(option_none(host))
                } else {
                    Ok(option_some(host, ComptimeValue::Int(a % b)))
                }
            }
            _ => Err(invalid_builtin_args("Int::rem", span)),
        },
        StdBuiltinFn::StringLen => match args.first() {
            Some(ComptimeValue::String(s)) => {
                let len = i64::try_from(s.encode_utf16().count()).unwrap_or(i64::MAX);
                Ok(ComptimeValue::Int(len))
            }
            _ => Err(invalid_builtin_args("String::len", span)),
        },
        StdBuiltinFn::StringContains => match (args.first(), args.get(1)) {
            (Some(ComptimeValue::String(hay)), Some(ComptimeValue::String(needle))) => {
                Ok(ComptimeValue::Bool(hay.contains(needle.as_str())))
            }
            _ => Err(invalid_builtin_args("String::contains", span)),
        },
        StdBuiltinFn::ArrayLen => match args.first() {
            Some(ComptimeValue::Array(xs)) => {
                let len = i64::try_from(xs.len()).unwrap_or(i64::MAX);
                Ok(ComptimeValue::Int(len))
            }
            _ => Err(invalid_builtin_args("Array::len", span)),
        },
        StdBuiltinFn::ArrayGet => match (args.first(), args.get(1)) {
            (Some(ComptimeValue::Array(xs)), Some(ComptimeValue::Int(idx))) => {
                let item = usize::try_from(*idx).ok().and_then(|i| xs.get(i)).cloned();
                match item {
                    Some(v) => Ok(option_some(host, v)),
                    None => Ok(option_none(host)),
                }
            }
            _ => Err(invalid_builtin_args("Array::get", span)),
        },
        StdBuiltinFn::TypeIsOpaque
        | StdBuiltinFn::TypeIsRecord
        | StdBuiltinFn::TypeFields
        | StdBuiltinFn::TypeIsVariant
        | StdBuiltinFn::TypeVariants
        | StdBuiltinFn::TypeIsOption
        | StdBuiltinFn::TypeInner
        | StdBuiltinFn::TypeIsArray
        | StdBuiltinFn::TypeIsTuple
        | StdBuiltinFn::TypeIsDict
        | StdBuiltinFn::TypeIsPrimitive
        | StdBuiltinFn::TypeHasDecl
        | StdBuiltinFn::TypeCallDecl => eval_type_builtin(engine, host, builtin, args, span),
        _ => Err(ComptimeError::error(
            ErrorCode::E0503,
            "standard library function cannot be evaluated during pure CTFE",
            span,
            "not supported in CTFE",
        )),
    }
}

fn option_some(host: &mut ComptimeHost<'_>, val: ComptimeValue) -> ComptimeValue {
    let some = host.interner.intern("Some");
    ComptimeValue::Variant {
        tag: some,
        payload: Some(Box::new(val)),
    }
}

fn option_none(host: &mut ComptimeHost<'_>) -> ComptimeValue {
    let none = host.interner.intern("None");
    ComptimeValue::Variant {
        tag: none,
        payload: None,
    }
}

fn invalid_builtin_args(name: &str, span: Span) -> ComptimeError {
    ComptimeError::error(
        ErrorCode::E0503,
        format!("invalid arguments to `{name}` in compile-time evaluation"),
        span,
        "invalid comptime builtin arguments",
    )
}
