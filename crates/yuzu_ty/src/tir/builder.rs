//! Ergonomic builder for synthesized TIR nodes (used by type inference and `std:json` specialization).

use yuzu_base::{Span, Symbol};
use yuzu_hir::Literal;
use yuzu_resolve::{DefId, LocalId, StdBuiltinFn};

use crate::tir::{
    ResolvedBinOp, ResolvedUnaryOp, TirExpr, TirExprKind, TirMatchArm, TirPat, TirStmt,
};
use crate::ty::{EffectAbi, TyId};

/// Span-bound constructor helpers for building [`TirExpr`] and [`TirStmt`] trees concisely.
#[derive(Copy, Clone, Debug)]
pub struct TirBuilder {
    span: Span,
}

impl TirBuilder {
    #[must_use]
    pub const fn new(span: Span) -> Self {
        Self { span }
    }

    #[must_use]
    pub const fn span(&self) -> Span {
        self.span
    }

    #[must_use]
    pub fn expr(&self, ty: TyId, kind: TirExprKind) -> TirExpr {
        TirExpr {
            ty,
            span: self.span,
            kind,
        }
    }

    #[must_use]
    pub fn unit(&self, unit_ty: TyId) -> TirExpr {
        self.expr(unit_ty, TirExprKind::Literal(Literal::Unit))
    }

    #[must_use]
    pub fn bool_lit(&self, bool_ty: TyId, value: bool) -> TirExpr {
        self.expr(bool_ty, TirExprKind::Literal(Literal::Bool(value)))
    }

    #[must_use]
    pub fn int_lit(&self, int_ty: TyId, value: i64) -> TirExpr {
        self.expr(int_ty, TirExprKind::Literal(Literal::Int(value)))
    }

    #[must_use]
    pub fn str_lit(&self, str_ty: TyId, value: impl Into<String>) -> TirExpr {
        self.expr(str_ty, TirExprKind::Literal(Literal::String(value.into())))
    }

    #[must_use]
    pub fn local(&self, ty: TyId, id: LocalId) -> TirExpr {
        self.expr(ty, TirExprKind::Local(id))
    }

    #[must_use]
    pub fn def_ref(&self, ty: TyId, def_id: DefId) -> TirExpr {
        self.expr(ty, TirExprKind::DefRef(def_id))
    }

    #[must_use]
    pub fn builtin(&self, ty: TyId, builtin: StdBuiltinFn) -> TirExpr {
        self.expr(ty, TirExprKind::StdBuiltin(builtin))
    }

    #[must_use]
    pub fn call_builtin(&self, ret_ty: TyId, builtin: StdBuiltinFn, args: Vec<TirExpr>) -> TirExpr {
        self.call_pure(ret_ty, self.builtin(ret_ty, builtin), args)
    }

    #[must_use]
    pub fn call_pure(&self, ret_ty: TyId, callee: TirExpr, args: Vec<TirExpr>) -> TirExpr {
        self.expr(
            ret_ty,
            TirExprKind::Call {
                callee: Box::new(callee),
                callee_abi: EffectAbi::Pure,
                is_async_call: false,
                immediate_await: false,
                args,
            },
        )
    }

    #[must_use]
    pub fn call(
        &self,
        ret_ty: TyId,
        callee: TirExpr,
        callee_abi: EffectAbi,
        is_async_call: bool,
        immediate_await: bool,
        args: Vec<TirExpr>,
    ) -> TirExpr {
        self.expr(
            ret_ty,
            TirExprKind::Call {
                callee: Box::new(callee),
                callee_abi,
                is_async_call,
                immediate_await,
                args,
            },
        )
    }

    #[must_use]
    pub fn variant(&self, ty: TyId, tag: Symbol, payload: Option<TirExpr>) -> TirExpr {
        self.expr(
            ty,
            TirExprKind::Variant {
                tag,
                payload: payload.map(Box::new),
            },
        )
    }

    #[must_use]
    pub fn record(
        &self,
        ty: TyId,
        spread: Option<TirExpr>,
        fields: Vec<(Symbol, TirExpr)>,
    ) -> TirExpr {
        self.expr(
            ty,
            TirExprKind::Record {
                spread: spread.map(Box::new),
                fields,
            },
        )
    }

    #[must_use]
    pub fn array(&self, ty: TyId, elems: Vec<TirExpr>) -> TirExpr {
        self.expr(ty, TirExprKind::Array(elems))
    }

    #[must_use]
    pub fn tuple(&self, ty: TyId, elems: Vec<TirExpr>) -> TirExpr {
        self.expr(ty, TirExprKind::Tuple(elems))
    }

    #[must_use]
    pub fn field(&self, ty: TyId, base: TirExpr, field: Symbol) -> TirExpr {
        self.expr(
            ty,
            TirExprKind::Field {
                base: Box::new(base),
                field,
            },
        )
    }

    #[must_use]
    pub fn unary(&self, ty: TyId, op: ResolvedUnaryOp, expr: TirExpr) -> TirExpr {
        self.expr(
            ty,
            TirExprKind::Unary {
                op,
                expr: Box::new(expr),
            },
        )
    }

    #[must_use]
    pub fn binary(&self, ty: TyId, op: ResolvedBinOp, lhs: TirExpr, rhs: TirExpr) -> TirExpr {
        self.expr(
            ty,
            TirExprKind::Binary {
                op,
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            },
        )
    }

    #[must_use]
    pub fn block(&self, ty: TyId, stmts: Vec<TirStmt>, tail: Option<TirExpr>) -> TirExpr {
        self.expr(
            ty,
            TirExprKind::Block {
                stmts,
                tail: tail.map(Box::new),
            },
        )
    }

    #[must_use]
    pub fn if_expr(
        &self,
        ty: TyId,
        cond: TirExpr,
        then_branch: TirExpr,
        else_branch: Option<TirExpr>,
    ) -> TirExpr {
        self.expr(
            ty,
            TirExprKind::If {
                cond: Box::new(cond),
                then_branch: Box::new(then_branch),
                else_branch: else_branch.map(Box::new),
            },
        )
    }

    #[must_use]
    pub fn match_expr(
        &self,
        ty: TyId,
        scrutinee: TirExpr,
        scrutinee_ty: TyId,
        arms: Vec<TirMatchArm>,
    ) -> TirExpr {
        self.expr(
            ty,
            TirExprKind::Match {
                scrutinee: Box::new(scrutinee),
                scrutinee_ty,
                arms,
            },
        )
    }

    #[must_use]
    pub fn throw(&self, never_ty: TyId, value: TirExpr) -> TirExpr {
        self.expr(never_ty, TirExprKind::Throw(Box::new(value)))
    }

    #[must_use]
    pub fn error(&self, error_ty: TyId) -> TirExpr {
        self.expr(error_ty, TirExprKind::Error)
    }

    #[must_use]
    pub fn arm(&self, pat: TirPat, guard: Option<TirExpr>, body: TirExpr) -> TirMatchArm {
        TirMatchArm {
            pat,
            guard,
            body,
            span: self.span,
        }
    }

    #[must_use]
    pub fn let_binding(&self, id: LocalId, name: Symbol, is_mut: bool, value: TirExpr) -> TirStmt {
        TirStmt::Let {
            is_mut,
            pat: TirPat::Ident(id, name),
            value,
        }
    }
}
