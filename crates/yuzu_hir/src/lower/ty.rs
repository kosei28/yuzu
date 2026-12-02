//! Lowering of type expressions and generic type arguments.

use yuzu_syntax::ast::{self, AstNode};

use crate::hir::{TypeArg, TypeExpr};
use crate::id::TypeExprId;

use super::LowerCtx;

impl LowerCtx<'_> {
    pub(super) fn lower_type(&mut self, node: &ast::Type) -> TypeExprId {
        let range = node.range();
        let ty = match node {
            ast::Type::Path(p) => {
                let segments = p.segments().into_iter().map(|s| self.intern(&s)).collect();
                let args = p
                    .type_args()
                    .map(|ta| self.lower_type_args(&ta))
                    .unwrap_or_default();
                TypeExpr::Path { segments, args }
            }
            ast::Type::Unit(_) => TypeExpr::Unit,
            ast::Type::Tuple(t) => {
                let elems = t.elements().map(|n| self.lower_type(&n)).collect();
                TypeExpr::Tuple(elems)
            }
            ast::Type::Record(r) => {
                let mut fields = Vec::new();
                for f in r.fields() {
                    if let Some(id) = f.name() {
                        let name = self.intern(id.text());
                        let f_range = f.range();
                        let ty = f
                            .ty()
                            .map(|n| self.lower_type(&n))
                            .unwrap_or_else(|| self.alloc_type(TypeExpr::Error, f_range));
                        fields.push((name, ty));
                    }
                }
                let tail = r.row_tail().and_then(|rt| {
                    let id = rt.name()?;
                    let sym = self.intern(id.text());
                    Some(self.alloc_row_use(sym, ast::token_range(&id)))
                });
                TypeExpr::Record { fields, tail }
            }
            ast::Type::Variant(v) => {
                let mut cases = Vec::new();
                for c in v.cases() {
                    if let Some(tag_tok) = c.tag() {
                        let tag = self.intern(tag_tok.text().trim_start_matches('#'));
                        let payload = c.payload().map(|n| self.lower_type(&n));
                        cases.push((tag, payload));
                    }
                }
                let tail = v.row_tail().and_then(|rt| {
                    let id = rt.name()?;
                    let sym = self.intern(id.text());
                    Some(self.alloc_row_use(sym, ast::token_range(&id)))
                });
                TypeExpr::Variant { cases, tail }
            }
            ast::Type::Fn(f) => {
                let is_async = f.is_async();
                let params = f
                    .param_types()
                    .map(|pt| pt.types().map(|n| self.lower_type(&n)).collect())
                    .unwrap_or_default();
                let ret = f
                    .ret_ty()
                    .map(|n| self.lower_type(&n))
                    .unwrap_or_else(|| self.alloc_type(TypeExpr::Error, range));
                let effects = f
                    .effect_clause()
                    .map(|ec| self.lower_effects(&ec))
                    .unwrap_or_default();
                TypeExpr::Fn {
                    is_async,
                    params,
                    ret,
                    effects,
                }
            }
        };
        self.alloc_type(ty, range)
    }

    pub(super) fn lower_type_args(&mut self, node: &ast::TypeArgs) -> Vec<TypeArg> {
        let mut out = Vec::new();
        for arg in node.args() {
            if arg.is_row_var() {
                if let Some(id) = arg.row_name() {
                    let sym = self.intern(id.text());
                    let row_use = self.alloc_row_use(sym, ast::token_range(&id));
                    out.push(TypeArg::RowVar(row_use));
                }
            } else if let Some(ty_node) = arg.ty() {
                out.push(TypeArg::Type(self.lower_type(&ty_node)));
            }
        }
        out
    }
}
