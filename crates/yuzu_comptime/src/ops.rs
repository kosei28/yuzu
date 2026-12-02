//! Resolved unary and binary operator semantics for deterministic CTFE.

use std::str::FromStr;

use num_bigint::BigInt;
use yuzu_base::Span;
use yuzu_diagnostics::ErrorCode;
use yuzu_ty::{ComptimeValue, ResolvedBinOp, ResolvedUnaryOp};

use crate::budget::{ComptimeError, EvalBudget};

const MAX_SAFE_INT: i128 = yuzu_base::MAX_SAFE_INT as i128;
const MAX_COMPTIME_BIGINT_BITS: u64 = 65_536;
const MAX_COMPTIME_STRING_BYTES: usize = 1_048_576;
const MAX_COMPTIME_ARRAY_LEN: usize = 65_536;

pub(crate) fn eval_unary(
    op: ResolvedUnaryOp,
    val: ComptimeValue,
    span: Span,
) -> Result<ComptimeValue, ComptimeError> {
    match (op, val) {
        (ResolvedUnaryOp::BoolNot, ComptimeValue::Bool(b)) => Ok(ComptimeValue::Bool(!b)),
        (ResolvedUnaryOp::IntNeg, ComptimeValue::Int(n)) => {
            checked_int_result(-i128::from(n), span)
        }
        (ResolvedUnaryOp::FloatNeg, ComptimeValue::Float(f)) => Ok(ComptimeValue::Float(-f)),
        (ResolvedUnaryOp::BigIntNeg, ComptimeValue::BigInt(raw)) => {
            let bi = BigInt::from_str(&raw).map_err(|_| {
                ComptimeError::error(
                    ErrorCode::E0503,
                    "invalid `BigInt` value in compile-time negation",
                    span,
                    "invalid `BigInt`",
                )
            })?;
            Ok(ComptimeValue::BigInt((-bi).to_string()))
        }
        _ => Err(ComptimeError::error(
            ErrorCode::E0503,
            "invalid unary operand in compile-time expression",
            span,
            "invalid comptime operand",
        )),
    }
}

pub(crate) fn eval_binary(
    budget: &mut EvalBudget,
    op: ResolvedBinOp,
    lhs: ComptimeValue,
    rhs: ComptimeValue,
    span: Span,
) -> Result<ComptimeValue, ComptimeError> {
    match (op, lhs, rhs) {
        (ResolvedBinOp::IntAdd, ComptimeValue::Int(a), ComptimeValue::Int(b)) => {
            checked_int_result(i128::from(a) + i128::from(b), span)
        }
        (ResolvedBinOp::IntSub, ComptimeValue::Int(a), ComptimeValue::Int(b)) => {
            checked_int_result(i128::from(a) - i128::from(b), span)
        }
        (ResolvedBinOp::IntMul, ComptimeValue::Int(a), ComptimeValue::Int(b)) => {
            checked_int_result(i128::from(a) * i128::from(b), span)
        }
        // Total Gleam-style integer division: division by 0 evaluates to 0 (matches JS runtime).
        (ResolvedBinOp::IntDiv, ComptimeValue::Int(a), ComptimeValue::Int(b)) => {
            Ok(ComptimeValue::Int(if b == 0 { 0 } else { a / b }))
        }
        (ResolvedBinOp::FloatAdd, ComptimeValue::Float(a), ComptimeValue::Float(b)) => {
            Ok(ComptimeValue::Float(a + b))
        }
        (ResolvedBinOp::FloatSub, ComptimeValue::Float(a), ComptimeValue::Float(b)) => {
            Ok(ComptimeValue::Float(a - b))
        }
        (ResolvedBinOp::FloatMul, ComptimeValue::Float(a), ComptimeValue::Float(b)) => {
            Ok(ComptimeValue::Float(a * b))
        }
        (ResolvedBinOp::FloatDiv, ComptimeValue::Float(a), ComptimeValue::Float(b)) => {
            Ok(ComptimeValue::Float(a / b))
        }
        (ResolvedBinOp::BigIntAdd, ComptimeValue::BigInt(a), ComptimeValue::BigInt(b)) => {
            bigint_binop(&a, &b, false, |x, y| x + y, span)
        }
        (ResolvedBinOp::BigIntSub, ComptimeValue::BigInt(a), ComptimeValue::BigInt(b)) => {
            bigint_binop(&a, &b, false, |x, y| x - y, span)
        }
        (ResolvedBinOp::BigIntMul, ComptimeValue::BigInt(a), ComptimeValue::BigInt(b)) => {
            bigint_binop(&a, &b, true, |x, y| x * y, span)
        }
        (ResolvedBinOp::StrConcat, ComptimeValue::String(a), ComptimeValue::String(b)) => {
            if a.len().saturating_add(b.len()) > MAX_COMPTIME_STRING_BYTES {
                return Err(ComptimeError::error(
                    ErrorCode::E0501,
                    "comptime `String` exceeded maximum compile-time length (1 MiB)",
                    span,
                    "comptime memory limit exceeded",
                ));
            }
            let val = ComptimeValue::String(format!("{a}{b}"));
            budget.charge_value_nodes(&val, span)?;
            Ok(val)
        }
        (ResolvedBinOp::ArrayConcat, ComptimeValue::Array(mut a), ComptimeValue::Array(b)) => {
            if a.len().saturating_add(b.len()) > MAX_COMPTIME_ARRAY_LEN {
                return Err(ComptimeError::error(
                    ErrorCode::E0501,
                    "comptime `Array` exceeded maximum compile-time length (65536 elements)",
                    span,
                    "comptime memory limit exceeded",
                ));
            }
            a.extend(b);
            let val = ComptimeValue::Array(a);
            budget.charge_value_nodes(&val, span)?;
            Ok(val)
        }
        (ResolvedBinOp::PrimEq | ResolvedBinOp::StructEq, a, b) => Ok(ComptimeValue::Bool(a == b)),
        (ResolvedBinOp::PrimNeq | ResolvedBinOp::StructNeq, a, b) => {
            Ok(ComptimeValue::Bool(a != b))
        }
        (ResolvedBinOp::Lt, ComptimeValue::Int(a), ComptimeValue::Int(b)) => {
            Ok(ComptimeValue::Bool(a < b))
        }
        (ResolvedBinOp::LtEq, ComptimeValue::Int(a), ComptimeValue::Int(b)) => {
            Ok(ComptimeValue::Bool(a <= b))
        }
        (ResolvedBinOp::Gt, ComptimeValue::Int(a), ComptimeValue::Int(b)) => {
            Ok(ComptimeValue::Bool(a > b))
        }
        (ResolvedBinOp::GtEq, ComptimeValue::Int(a), ComptimeValue::Int(b)) => {
            Ok(ComptimeValue::Bool(a >= b))
        }
        (ResolvedBinOp::Lt, ComptimeValue::Float(a), ComptimeValue::Float(b)) => {
            Ok(ComptimeValue::Bool(a < b))
        }
        (ResolvedBinOp::LtEq, ComptimeValue::Float(a), ComptimeValue::Float(b)) => {
            Ok(ComptimeValue::Bool(a <= b))
        }
        (ResolvedBinOp::Gt, ComptimeValue::Float(a), ComptimeValue::Float(b)) => {
            Ok(ComptimeValue::Bool(a > b))
        }
        (ResolvedBinOp::GtEq, ComptimeValue::Float(a), ComptimeValue::Float(b)) => {
            Ok(ComptimeValue::Bool(a >= b))
        }
        (ResolvedBinOp::Lt, ComptimeValue::String(a), ComptimeValue::String(b)) => Ok(
            ComptimeValue::Bool(a.encode_utf16().cmp(b.encode_utf16()).is_lt()),
        ),
        (ResolvedBinOp::LtEq, ComptimeValue::String(a), ComptimeValue::String(b)) => Ok(
            ComptimeValue::Bool(a.encode_utf16().cmp(b.encode_utf16()).is_le()),
        ),
        (ResolvedBinOp::Gt, ComptimeValue::String(a), ComptimeValue::String(b)) => Ok(
            ComptimeValue::Bool(a.encode_utf16().cmp(b.encode_utf16()).is_gt()),
        ),
        (ResolvedBinOp::GtEq, ComptimeValue::String(a), ComptimeValue::String(b)) => Ok(
            ComptimeValue::Bool(a.encode_utf16().cmp(b.encode_utf16()).is_ge()),
        ),
        (ResolvedBinOp::Lt, ComptimeValue::BigInt(a), ComptimeValue::BigInt(b)) => {
            bigint_cmp(&a, &b, |x, y| x < y, span)
        }
        (ResolvedBinOp::LtEq, ComptimeValue::BigInt(a), ComptimeValue::BigInt(b)) => {
            bigint_cmp(&a, &b, |x, y| x <= y, span)
        }
        (ResolvedBinOp::Gt, ComptimeValue::BigInt(a), ComptimeValue::BigInt(b)) => {
            bigint_cmp(&a, &b, |x, y| x > y, span)
        }
        (ResolvedBinOp::GtEq, ComptimeValue::BigInt(a), ComptimeValue::BigInt(b)) => {
            bigint_cmp(&a, &b, |x, y| x >= y, span)
        }
        _ => Err(ComptimeError::error(
            ErrorCode::E0503,
            "invalid binary operation in compile-time expression",
            span,
            "invalid comptime operator",
        )),
    }
}

fn checked_int_result(v: i128, span: Span) -> Result<ComptimeValue, ComptimeError> {
    if !(-MAX_SAFE_INT..=MAX_SAFE_INT).contains(&v) {
        return Err(ComptimeError::error(
            ErrorCode::E0503,
            "comptime `Int` arithmetic overflowed IEEE 754 safe integer range",
            span,
            "integer overflow",
        ));
    }
    Ok(ComptimeValue::Int(v as i64))
}

fn bigint_binop(
    a: &str,
    b: &str,
    is_mul: bool,
    f: impl FnOnce(BigInt, BigInt) -> BigInt,
    span: Span,
) -> Result<ComptimeValue, ComptimeError> {
    let (Ok(x), Ok(y)) = (BigInt::from_str(a), BigInt::from_str(b)) else {
        return Err(ComptimeError::error(
            ErrorCode::E0503,
            "invalid `BigInt` operand in compile-time arithmetic",
            span,
            "invalid `BigInt`",
        ));
    };
    if is_mul && x.bits().saturating_add(y.bits()) > MAX_COMPTIME_BIGINT_BITS {
        return Err(ComptimeError::error(
            ErrorCode::E0501,
            format!(
                "comptime `BigInt` exceeded maximum compile-time bit length ({MAX_COMPTIME_BIGINT_BITS} bits)"
            ),
            span,
            "comptime memory limit exceeded",
        ));
    }
    let out = f(x, y);
    if out.bits() > MAX_COMPTIME_BIGINT_BITS {
        return Err(ComptimeError::error(
            ErrorCode::E0501,
            format!(
                "comptime `BigInt` exceeded maximum compile-time bit length ({MAX_COMPTIME_BIGINT_BITS} bits)"
            ),
            span,
            "comptime memory limit exceeded",
        ));
    }
    Ok(ComptimeValue::BigInt(out.to_string()))
}

fn bigint_cmp(
    a: &str,
    b: &str,
    f: impl FnOnce(BigInt, BigInt) -> bool,
    span: Span,
) -> Result<ComptimeValue, ComptimeError> {
    let (Ok(x), Ok(y)) = (BigInt::from_str(a), BigInt::from_str(b)) else {
        return Err(ComptimeError::error(
            ErrorCode::E0503,
            "invalid `BigInt` operand in compile-time comparison",
            span,
            "invalid `BigInt`",
        ));
    };
    Ok(ComptimeValue::Bool(f(x, y)))
}
