//! Immutable and mutable visitor traits over Typed IR (`TirItem`, `TirExpr`, `TirStmt`, `TirPat`).

use crate::tir::{TirExpr, TirExprKind, TirFn, TirItem, TirMatchArm, TirPat, TirStmt};

/// Immutable TIR traversal visitor. Override only the nodes of interest and delegate
/// to the corresponding `walk_*` function to recurse into children.
pub trait TirVisitor: Sized {
    fn visit_item(&mut self, item: &TirItem) {
        walk_item(self, item);
    }

    fn visit_fn(&mut self, func: &TirFn) {
        walk_fn(self, func);
    }

    fn visit_expr(&mut self, expr: &TirExpr) {
        walk_expr(self, expr);
    }

    fn visit_stmt(&mut self, stmt: &TirStmt) {
        walk_stmt(self, stmt);
    }

    fn visit_match_arm(&mut self, arm: &TirMatchArm) {
        walk_match_arm(self, arm);
    }

    fn visit_pat(&mut self, pat: &TirPat) {
        walk_pat(self, pat);
    }
}

pub fn walk_item<V: TirVisitor>(visitor: &mut V, item: &TirItem) {
    match item {
        TirItem::Mod(m) => {
            for child in &m.items {
                visitor.visit_item(child);
            }
        }
        TirItem::Fn(f) => visitor.visit_fn(f),
        TirItem::Const(c) => visitor.visit_expr(&c.value),
        TirItem::ExternBlock(_) => {}
    }
}

pub fn walk_fn<V: TirVisitor>(visitor: &mut V, func: &TirFn) {
    visitor.visit_expr(&func.body);
}

pub fn walk_expr<V: TirVisitor>(visitor: &mut V, expr: &TirExpr) {
    match &expr.kind {
        TirExprKind::Literal(_)
        | TirExprKind::Local(_)
        | TirExprKind::DefRef(_)
        | TirExprKind::StdBuiltin(_)
        | TirExprKind::PerformAsk
        | TirExprKind::Error => {}
        TirExprKind::Variant { payload, .. } => {
            if let Some(p) = payload {
                visitor.visit_expr(p);
            }
        }
        TirExprKind::Record { spread, fields } => {
            if let Some(s) = spread {
                visitor.visit_expr(s);
            }
            for (_, v) in fields {
                visitor.visit_expr(v);
            }
        }
        TirExprKind::Array(elems) | TirExprKind::Tuple(elems) => {
            for e in elems {
                visitor.visit_expr(e);
            }
        }
        TirExprKind::Unary { expr: inner, .. }
        | TirExprKind::Field { base: inner, .. }
        | TirExprKind::Throw(inner)
        | TirExprKind::Await(inner)
        | TirExprKind::EffectAdapt { inner, .. }
        | TirExprKind::Closure { body: inner, .. } => {
            visitor.visit_expr(inner);
        }
        TirExprKind::Binary { lhs, rhs, .. } => {
            visitor.visit_expr(lhs);
            visitor.visit_expr(rhs);
        }
        TirExprKind::Call { callee, args, .. } => {
            visitor.visit_expr(callee);
            for arg in args {
                visitor.visit_expr(arg);
            }
        }
        TirExprKind::Block { stmts, tail } => {
            for stmt in stmts {
                visitor.visit_stmt(stmt);
            }
            if let Some(t) = tail {
                visitor.visit_expr(t);
            }
        }
        TirExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            visitor.visit_expr(cond);
            visitor.visit_expr(then_branch);
            if let Some(el) = else_branch {
                visitor.visit_expr(el);
            }
        }
        TirExprKind::Match {
            scrutinee, arms, ..
        } => {
            visitor.visit_expr(scrutinee);
            for arm in arms {
                visitor.visit_match_arm(arm);
            }
        }
        TirExprKind::Try { body, arms, .. } => {
            visitor.visit_expr(body);
            for arm in arms {
                visitor.visit_match_arm(arm);
            }
        }
        TirExprKind::Provide { env, body, .. } => {
            visitor.visit_expr(env);
            visitor.visit_expr(body);
        }
    }
}

pub fn walk_stmt<V: TirVisitor>(visitor: &mut V, stmt: &TirStmt) {
    match stmt {
        TirStmt::Let { pat, value, .. } => {
            visitor.visit_pat(pat);
            visitor.visit_expr(value);
        }
        TirStmt::Assign { value, .. } | TirStmt::Throw(value) | TirStmt::Expr(value) => {
            visitor.visit_expr(value);
        }
        TirStmt::For { pat, iter, body } => {
            visitor.visit_pat(pat);
            visitor.visit_expr(iter);
            visitor.visit_expr(body);
        }
        TirStmt::While { cond, body } => {
            visitor.visit_expr(cond);
            visitor.visit_expr(body);
        }
        TirStmt::Return(expr) => {
            if let Some(e) = expr {
                visitor.visit_expr(e);
            }
        }
        TirStmt::Break | TirStmt::Continue => {}
    }
}

pub fn walk_match_arm<V: TirVisitor>(visitor: &mut V, arm: &TirMatchArm) {
    visitor.visit_pat(&arm.pat);
    if let Some(g) = &arm.guard {
        visitor.visit_expr(g);
    }
    visitor.visit_expr(&arm.body);
}

pub fn walk_pat<V: TirVisitor>(visitor: &mut V, pat: &TirPat) {
    match pat {
        TirPat::Wildcard | TirPat::Literal(_) | TirPat::Ident(_, _) => {}
        TirPat::Variant { payload, .. } => {
            if let Some(p) = payload {
                visitor.visit_pat(p);
            }
        }
        TirPat::Tuple(ps) | TirPat::Or(ps) => {
            for p in ps {
                visitor.visit_pat(p);
            }
        }
        TirPat::Record { fields, .. } => {
            for (_, p) in fields {
                visitor.visit_pat(p);
            }
        }
    }
}

/// Mutable TIR traversal visitor for in-place rewrites (e.g. post-inference type normalization).
pub trait TirMutVisitor: Sized {
    fn visit_item_mut(&mut self, item: &mut TirItem) {
        walk_item_mut(self, item);
    }

    fn visit_fn_mut(&mut self, func: &mut TirFn) {
        walk_fn_mut(self, func);
    }

    fn visit_expr_mut(&mut self, expr: &mut TirExpr) {
        walk_expr_mut(self, expr);
    }

    fn visit_stmt_mut(&mut self, stmt: &mut TirStmt) {
        walk_stmt_mut(self, stmt);
    }

    fn visit_match_arm_mut(&mut self, arm: &mut TirMatchArm) {
        walk_match_arm_mut(self, arm);
    }

    fn visit_pat_mut(&mut self, pat: &mut TirPat) {
        walk_pat_mut(self, pat);
    }
}

pub fn walk_item_mut<V: TirMutVisitor>(visitor: &mut V, item: &mut TirItem) {
    match item {
        TirItem::Mod(m) => {
            for child in &mut m.items {
                visitor.visit_item_mut(child);
            }
        }
        TirItem::Fn(f) => visitor.visit_fn_mut(f),
        TirItem::Const(c) => visitor.visit_expr_mut(&mut c.value),
        TirItem::ExternBlock(_) => {}
    }
}

pub fn walk_fn_mut<V: TirMutVisitor>(visitor: &mut V, func: &mut TirFn) {
    visitor.visit_expr_mut(&mut func.body);
}

pub fn walk_expr_mut<V: TirMutVisitor>(visitor: &mut V, expr: &mut TirExpr) {
    match &mut expr.kind {
        TirExprKind::Literal(_)
        | TirExprKind::Local(_)
        | TirExprKind::DefRef(_)
        | TirExprKind::StdBuiltin(_)
        | TirExprKind::PerformAsk
        | TirExprKind::Error => {}
        TirExprKind::Variant { payload, .. } => {
            if let Some(p) = payload {
                visitor.visit_expr_mut(p);
            }
        }
        TirExprKind::Record { spread, fields } => {
            if let Some(s) = spread {
                visitor.visit_expr_mut(s);
            }
            for (_, v) in fields {
                visitor.visit_expr_mut(v);
            }
        }
        TirExprKind::Array(elems) | TirExprKind::Tuple(elems) => {
            for e in elems {
                visitor.visit_expr_mut(e);
            }
        }
        TirExprKind::Unary { expr: inner, .. }
        | TirExprKind::Field { base: inner, .. }
        | TirExprKind::Throw(inner)
        | TirExprKind::Await(inner)
        | TirExprKind::EffectAdapt { inner, .. }
        | TirExprKind::Closure { body: inner, .. } => {
            visitor.visit_expr_mut(inner);
        }
        TirExprKind::Binary { lhs, rhs, .. } => {
            visitor.visit_expr_mut(lhs);
            visitor.visit_expr_mut(rhs);
        }
        TirExprKind::Call { callee, args, .. } => {
            visitor.visit_expr_mut(callee);
            for arg in args {
                visitor.visit_expr_mut(arg);
            }
        }
        TirExprKind::Block { stmts, tail } => {
            for stmt in stmts {
                visitor.visit_stmt_mut(stmt);
            }
            if let Some(t) = tail {
                visitor.visit_expr_mut(t);
            }
        }
        TirExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            visitor.visit_expr_mut(cond);
            visitor.visit_expr_mut(then_branch);
            if let Some(el) = else_branch {
                visitor.visit_expr_mut(el);
            }
        }
        TirExprKind::Match {
            scrutinee, arms, ..
        } => {
            visitor.visit_expr_mut(scrutinee);
            for arm in arms {
                visitor.visit_match_arm_mut(arm);
            }
        }
        TirExprKind::Try { body, arms, .. } => {
            visitor.visit_expr_mut(body);
            for arm in arms {
                visitor.visit_match_arm_mut(arm);
            }
        }
        TirExprKind::Provide { env, body, .. } => {
            visitor.visit_expr_mut(env);
            visitor.visit_expr_mut(body);
        }
    }
}

pub fn walk_stmt_mut<V: TirMutVisitor>(visitor: &mut V, stmt: &mut TirStmt) {
    match stmt {
        TirStmt::Let { pat, value, .. } => {
            visitor.visit_pat_mut(pat);
            visitor.visit_expr_mut(value);
        }
        TirStmt::Assign { value, .. } | TirStmt::Throw(value) | TirStmt::Expr(value) => {
            visitor.visit_expr_mut(value);
        }
        TirStmt::For { pat, iter, body } => {
            visitor.visit_pat_mut(pat);
            visitor.visit_expr_mut(iter);
            visitor.visit_expr_mut(body);
        }
        TirStmt::While { cond, body } => {
            visitor.visit_expr_mut(cond);
            visitor.visit_expr_mut(body);
        }
        TirStmt::Return(expr) => {
            if let Some(e) = expr {
                visitor.visit_expr_mut(e);
            }
        }
        TirStmt::Break | TirStmt::Continue => {}
    }
}

pub fn walk_match_arm_mut<V: TirMutVisitor>(visitor: &mut V, arm: &mut TirMatchArm) {
    visitor.visit_pat_mut(&mut arm.pat);
    if let Some(g) = &mut arm.guard {
        visitor.visit_expr_mut(g);
    }
    visitor.visit_expr_mut(&mut arm.body);
}

pub fn walk_pat_mut<V: TirMutVisitor>(visitor: &mut V, pat: &mut TirPat) {
    match pat {
        TirPat::Wildcard | TirPat::Literal(_) | TirPat::Ident(_, _) => {}
        TirPat::Variant { payload, .. } => {
            if let Some(p) = payload {
                visitor.visit_pat_mut(p);
            }
        }
        TirPat::Tuple(ps) | TirPat::Or(ps) => {
            for p in ps {
                visitor.visit_pat_mut(p);
            }
        }
        TirPat::Record { fields, .. } => {
            for (_, p) in fields {
                visitor.visit_pat_mut(p);
            }
        }
    }
}
