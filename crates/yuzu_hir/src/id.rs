//! Compact `Copy` arena IDs for HIR nodes.

use la_arena::Idx;

use crate::hir::{Expr, Item, Pat, Stmt, TypeExpr};

/// Unique identifier for a compiled module (file or inline `mod`).
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ModuleId(pub u32);

pub type ItemId = Idx<Item>;
pub type ExprId = Idx<Expr>;
pub type StmtId = Idx<Stmt>;
pub type PatId = Idx<Pat>;
pub type TypeExprId = Idx<TypeExpr>;
