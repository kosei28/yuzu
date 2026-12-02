//! Compact `Copy` arena IDs for HIR nodes.

use la_arena::Idx;

use crate::hir::{Expr, Item, Pat, RowUse, Stmt, TypeExpr};

pub type ItemId = Idx<Item>;
pub type ExprId = Idx<Expr>;
pub type StmtId = Idx<Stmt>;
pub type PatId = Idx<Pat>;
pub type TypeExprId = Idx<TypeExpr>;
pub type RowUseId = Idx<RowUse>;
