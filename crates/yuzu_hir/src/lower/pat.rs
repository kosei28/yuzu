//! Lowering of patterns.

use yuzu_syntax::ast::{self, AstNode};

use crate::hir::Pat;
use crate::id::PatId;

use super::LowerCtx;

impl LowerCtx<'_> {
    pub(super) fn lower_pat(&mut self, node: &ast::Pat) -> PatId {
        let range = node.range();
        let pat = match node {
            ast::Pat::Wildcard(_) => Pat::Wildcard,
            ast::Pat::Literal(l) => Pat::Literal(self.lower_literal(l.syntax(), l.is_negated())),
            ast::Pat::Ident(i) => match i.name() {
                Some(tok) => Pat::Ident(self.intern(tok.text())),
                None => Pat::Error,
            },
            ast::Pat::Variant(v) => match v.tag() {
                Some(tok) => {
                    let tag = self.intern(tok.text().trim_start_matches('#'));
                    let payload = v.payload().map(|p| self.lower_pat(&p));
                    Pat::Variant { tag, payload }
                }
                None => Pat::Error,
            },
            ast::Pat::Tuple(t) => {
                let elems: Vec<PatId> = t.elements().map(|p| self.lower_pat(&p)).collect();
                if elems.len() == 1 {
                    return elems[0];
                }
                Pat::Tuple(elems)
            }
            ast::Pat::Record(r) => {
                let has_rest = r.has_rest();
                let mut fields = Vec::new();
                for f in r.fields() {
                    if let Some(ident) = f.name() {
                        let sym = self.intern(ident.text());
                        let sub = f.pat().map(|p| self.lower_pat(&p)).unwrap_or_else(|| {
                            self.alloc_pat(Pat::Ident(sym), ast::token_range(&ident))
                        });
                        fields.push((sym, sub));
                    }
                }
                Pat::Record { fields, has_rest }
            }
            ast::Pat::Or(o) => {
                let alts = o.alternatives().map(|p| self.lower_pat(&p)).collect();
                Pat::Or(alts)
            }
        };
        self.alloc_pat(pat, range)
    }
}
