//! Lowering of top-level and module items, signatures, `use` trees, and effect clauses.

use yuzu_base::{Span, Symbol};
use yuzu_diagnostics::{Diagnostic, ErrorCode};
use yuzu_syntax::SyntaxKind;
use yuzu_syntax::ast::{self, AstNode};

use crate::hir::*;
use crate::id::ItemId;
use crate::source_map::ExprOrigin;

use super::LowerCtx;

impl LowerCtx<'_> {
    pub(super) fn lower_item(&mut self, item: &ast::Item) -> ItemId {
        let range = item.range();
        let visibility = if item.is_pub() {
            Visibility::Public
        } else {
            Visibility::Private
        };
        let docs = item.docs();

        let kind = match item {
            ast::Item::Mod(m) => {
                let name = m.name().map(|t| self.intern(t.text()));
                let items = m.items().map(|child| self.lower_item(&child)).collect();
                ItemKind::Mod(ModDecl { name, items })
            }
            ast::Item::Type(t) => {
                let name = t.name().map(|tok| self.intern(tok.text()));
                let type_params = t
                    .type_params()
                    .map(|tp| self.lower_type_params(&tp))
                    .unwrap_or_default();
                let ty = t
                    .ty()
                    .map(|n| self.lower_type(&n))
                    .unwrap_or_else(|| self.alloc_type(TypeExpr::Error, range));
                ItemKind::TypeAlias(TypeAliasDecl {
                    name,
                    type_params,
                    ty,
                })
            }
            ast::Item::Opaque(o) => {
                let name = o.name().map(|tok| self.intern(tok.text()));
                let type_params = o
                    .type_params()
                    .map(|tp| self.lower_type_params(&tp))
                    .unwrap_or_default();
                let underlying = o
                    .underlying()
                    .map(|n| self.lower_type(&n))
                    .unwrap_or_else(|| self.alloc_type(TypeExpr::Error, range));
                ItemKind::OpaqueType(OpaqueTypeDecl {
                    name,
                    type_params,
                    underlying,
                })
            }
            ast::Item::Const(c) => ItemKind::Const(self.lower_const_decl(c)),
            ast::Item::Use(u) => {
                let from = u.from_token().map(|tok| {
                    let tok_range = ast::token_range(&tok);
                    let specifier = self.decode_string_lit(tok.text(), tok_range);
                    ImportSource {
                        specifier,
                        range: tok_range,
                    }
                });
                let has_from = from.is_some();
                let mut bindings = Vec::new();
                if let Some(tree) = u.tree() {
                    self.flatten_use_tree(&tree, &mut Vec::new(), has_from, &mut bindings);
                }
                ItemKind::Use(UseDecl { from, bindings })
            }
            ast::Item::ExternType(e) => {
                let name = e.name().map(|tok| self.intern(tok.text()));
                let type_params = e
                    .type_params()
                    .map(|tp| self.lower_type_params(&tp))
                    .unwrap_or_default();
                ItemKind::ExternType(ExternTypeDecl { name, type_params })
            }
            ast::Item::ExternBlock(eb) => {
                let from = eb
                    .from_token()
                    .map(|tok| self.decode_string_lit(tok.text(), ast::token_range(&tok)))
                    .unwrap_or_default();
                let fns = eb.fns().map(|ef| self.lower_extern_fn(&ef)).collect();
                ItemKind::ExternBlock(ExternBlock { from, fns })
            }
            ast::Item::Fn(f) => {
                let fn_kind = if f.is_async() {
                    FnKind::Async
                } else if f.is_comptime() {
                    FnKind::Comptime
                } else {
                    FnKind::Normal
                };
                let name = f.name().map(|tok| self.intern(tok.text()));
                let sig = FnSig {
                    type_params: f
                        .type_params()
                        .map(|tp| self.lower_type_params(&tp))
                        .unwrap_or_default(),
                    params: f
                        .param_list()
                        .map(|pl| self.lower_params(&pl))
                        .unwrap_or_default(),
                    ret_ty: f.ret_ty().map(|n| self.lower_type(&n)).unwrap_or_else(|| {
                        let kind = if ast::has_token(f.syntax(), SyntaxKind::ARROW) {
                            TypeExpr::Error
                        } else {
                            TypeExpr::Unit
                        };
                        self.alloc_type(kind, range)
                    }),
                    effects: f
                        .effect_clause()
                        .map(|ec| self.lower_effects(&ec))
                        .unwrap_or_default(),
                };
                let body = f
                    .body()
                    .map(|b| self.lower_block(&b))
                    .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)));
                ItemKind::Fn(FnDecl {
                    kind: fn_kind,
                    name,
                    sig,
                    body,
                })
            }
        };

        self.alloc_item(
            Item {
                visibility,
                docs,
                kind,
            },
            range,
        )
    }

    pub(super) fn lower_const_decl(&mut self, decl: &ast::ConstDecl) -> ConstDecl {
        let range = decl.range();
        let name = decl.name().map(|tok| self.intern(tok.text()));
        let ty = decl
            .ty()
            .map(|n| self.lower_type(&n))
            .unwrap_or_else(|| self.alloc_type(TypeExpr::Error, range));
        let value = decl
            .value()
            .map(|n| self.lower_expr(&n))
            .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)));
        ConstDecl { name, ty, value }
    }

    fn lower_extern_fn(&mut self, ef: &ast::ExternFn) -> ExternFnDecl {
        let range = ef.range();
        let visibility = if ef.is_pub() {
            Visibility::Public
        } else {
            Visibility::Private
        };
        let is_async = ef.is_async();
        let name = ef.name().map(|tok| self.intern(tok.text()));
        let sig = FnSig {
            type_params: ef
                .type_params()
                .map(|tp| self.lower_type_params(&tp))
                .unwrap_or_default(),
            params: ef
                .param_list()
                .map(|pl| self.lower_params(&pl))
                .unwrap_or_default(),
            ret_ty: ef.ret_ty().map(|n| self.lower_type(&n)).unwrap_or_else(|| {
                let kind = if ast::has_token(ef.syntax(), SyntaxKind::ARROW) {
                    TypeExpr::Error
                } else {
                    TypeExpr::Unit
                };
                self.alloc_type(kind, range)
            }),
            effects: ef
                .effect_clause()
                .map(|ec| self.lower_effects(&ec))
                .unwrap_or_default(),
        };
        ExternFnDecl {
            visibility,
            is_async,
            name,
            sig,
            range,
        }
    }

    fn flatten_use_tree(
        &mut self,
        tree: &ast::UseTree,
        prefix: &mut Vec<Symbol>,
        is_root_from: bool,
        out: &mut Vec<ImportBinding>,
    ) {
        if tree.is_group() {
            for member in tree.members() {
                let idents: Vec<String> =
                    member.ident_tokens().map(|t| t.text().to_owned()).collect();
                if let Some(orig) = idents.first() {
                    let orig_sym = self.intern(orig);
                    let alias_sym = idents.get(1).map(|a| self.intern(a)).unwrap_or(orig_sym);
                    let mut path = prefix.clone();
                    path.push(orig_sym);
                    out.push(ImportBinding {
                        path,
                        alias: alias_sym,
                        is_namespace: false,
                        range: member.range(),
                    });
                }
            }
            return;
        }

        let idents: Vec<String> = tree.ident_tokens().map(|t| t.text().to_owned()).collect();
        if let Some(sub_tree) = tree.sub_tree() {
            if let Some(seg) = idents.first() {
                let sym = self.intern(seg);
                prefix.push(sym);
                self.flatten_use_tree(&sub_tree, prefix, false, out);
                prefix.pop();
            }
        } else if let Some(orig) = idents.first() {
            let orig_sym = self.intern(orig);
            let alias_sym = idents.get(1).map(|a| self.intern(a)).unwrap_or(orig_sym);
            let mut path = prefix.clone();
            path.push(orig_sym);
            out.push(ImportBinding {
                path,
                alias: alias_sym,
                is_namespace: is_root_from && prefix.is_empty(),
                range: tree.range(),
            });
        }
    }

    fn lower_type_params(&mut self, node: &ast::TypeParams) -> Vec<TypeParam> {
        let mut out = Vec::new();
        for tp in node.params() {
            let kind = if tp.is_row() {
                TypeParamKind::Row
            } else if tp.is_comptime() {
                TypeParamKind::ComptimeType
            } else {
                TypeParamKind::Type
            };
            if let Some(ident) = tp.name() {
                let name = self.intern(ident.text());
                out.push(TypeParam {
                    name,
                    kind,
                    range: tp.range(),
                });
            }
        }
        out
    }

    fn lower_params(&mut self, node: &ast::ParamList) -> Vec<Param> {
        let mut out = Vec::new();
        for p in node.params() {
            let range = p.range();
            let is_comptime = p.is_comptime();
            let name = p.name().map(|t| self.intern(t.text()));
            let ty = p
                .ty()
                .map(|n| self.lower_type(&n))
                .unwrap_or_else(|| self.alloc_type(TypeExpr::Error, range));
            out.push(Param {
                is_comptime,
                name,
                ty,
                range,
            });
        }
        out
    }

    pub(super) fn lower_effects(&mut self, clause: &ast::EffectClause) -> Vec<EffectItem> {
        let mut out = Vec::new();
        for item in clause.items() {
            if item.is_row_var() {
                if let Some(id) = item.name() {
                    let sym = self.intern(id.text());
                    let row_use = self.alloc_row_use(sym, ast::token_range(&id));
                    out.push(EffectItem::RowVar(row_use));
                }
            } else if let Some(id) = item.name() {
                let child_range = item.range();
                match id.text() {
                    "Ask" | "Throw" => {
                        let effect_name = id.text();
                        let type_args_node = item.type_args();
                        let type_args: Vec<ast::TypeArg> = type_args_node
                            .as_ref()
                            .map(|ta| ta.args().collect())
                            .unwrap_or_default();
                        let arg_ty = if type_args.len() == 1 {
                            type_args[0]
                                .ty()
                                .map(|t| self.lower_type(&t))
                                .unwrap_or_else(|| {
                                    self.diagnostics.push(
                                        Diagnostic::error(
                                            ErrorCode::E0104,
                                            format!(
                                                "effect `{effect_name}` expects a type argument"
                                            ),
                                        )
                                        .with_primary_label(
                                            Span::new(self.file, child_range),
                                            "invalid effect type argument",
                                        ),
                                    );
                                    self.alloc_type(TypeExpr::Error, child_range)
                                })
                        } else {
                            if type_args_node.is_some() {
                                self.diagnostics.push(
                                    Diagnostic::error(
                                        ErrorCode::E0104,
                                        format!(
                                            "effect `{effect_name}` expects exactly 1 type argument, found {}",
                                            type_args.len()
                                        ),
                                    )
                                    .with_primary_label(
                                        Span::new(self.file, child_range),
                                        "invalid effect arity",
                                    ),
                                );
                            }
                            self.alloc_type(TypeExpr::Error, child_range)
                        };
                        if effect_name == "Ask" {
                            out.push(EffectItem::Ask(arg_ty));
                        } else {
                            out.push(EffectItem::Throw(arg_ty));
                        }
                    }
                    _ => {}
                }
            }
        }
        out
    }
}
