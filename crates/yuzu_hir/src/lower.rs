//! AST-to-HIR lowering: desugaring `|>`, shorthand fields, `use` trees, and literal validation.

use la_arena::Arena;
use yuzu_base::{FileId, Interner, Span, Symbol, TextRange};
use yuzu_diagnostics::{Diagnostic, ErrorCode};
use yuzu_syntax::{SyntaxKind, SyntaxNode, ast};

use crate::hir::*;
use crate::id::{ExprId, ItemId, PatId, StmtId, TypeExprId};
use crate::source_map::{ExprOrigin, HirSourceMap};

/// IEEE 754 maximum safe integer (`2^53 - 1`).
pub const MAX_SAFE_INT: i64 = 9_007_199_254_740_991;

/// Output of lowering a CST root into [`ModuleHir`].
#[derive(Clone, Debug)]
pub struct LowerOutput {
    pub hir: ModuleHir,
    pub diagnostics: Vec<Diagnostic>,
}

/// Lower a parsed `SOURCE_FILE` CST root into [`ModuleHir`].
pub fn lower_file(file: FileId, root: &SyntaxNode, interner: &mut Interner) -> LowerOutput {
    let mut ctx = LowerCtx {
        file,
        interner,
        items: Arena::new(),
        exprs: Arena::new(),
        stmts: Arena::new(),
        pats: Arena::new(),
        types: Arena::new(),
        source_map: HirSourceMap::new(file),
        diagnostics: Vec::new(),
    };

    let mut root_items = Vec::new();
    for child in ast::child_nodes(root) {
        if let Some(id) = ctx.lower_item(&child) {
            root_items.push(id);
        }
    }

    let hir = ModuleHir {
        file,
        root_items,
        items: ctx.items,
        exprs: ctx.exprs,
        stmts: ctx.stmts,
        pats: ctx.pats,
        types: ctx.types,
        source_map: ctx.source_map,
    };

    LowerOutput {
        hir,
        diagnostics: ctx.diagnostics,
    }
}

struct LowerCtx<'a> {
    file: FileId,
    interner: &'a mut Interner,
    items: Arena<Item>,
    exprs: Arena<Expr>,
    stmts: Arena<Stmt>,
    pats: Arena<Pat>,
    types: Arena<TypeExpr>,
    source_map: HirSourceMap,
    diagnostics: Vec<Diagnostic>,
}

impl LowerCtx<'_> {
    fn intern(&mut self, s: &str) -> Symbol {
        self.interner.intern(s)
    }

    fn alloc_item(&mut self, item: Item, range: TextRange) -> ItemId {
        let id = self.items.alloc(item);
        self.source_map.items.insert(id, range);
        id
    }

    fn alloc_expr(&mut self, expr: Expr, origin: ExprOrigin) -> ExprId {
        let id = self.exprs.alloc(expr);
        self.source_map.exprs.insert(id, origin);
        id
    }

    fn alloc_stmt(&mut self, stmt: Stmt, range: TextRange) -> StmtId {
        let id = self.stmts.alloc(stmt);
        self.source_map.stmts.insert(id, range);
        id
    }

    fn alloc_pat(&mut self, pat: Pat, range: TextRange) -> PatId {
        let id = self.pats.alloc(pat);
        self.source_map.pats.insert(id, range);
        id
    }

    fn alloc_type(&mut self, ty: TypeExpr, range: TextRange) -> TypeExprId {
        let id = self.types.alloc(ty);
        self.source_map.types.insert(id, range);
        id
    }

    fn lower_item(&mut self, node: &SyntaxNode) -> Option<ItemId> {
        let range = ast::node_range(node);
        let visibility = if ast::has_token(node, SyntaxKind::KW_PUB) {
            Visibility::Public
        } else {
            Visibility::Private
        };
        let docs = ast::doc_comments(node);

        let kind = match node.kind() {
            SyntaxKind::MOD_DECL => {
                let name = ast::first_token(node, SyntaxKind::IDENT)
                    .map(|t| self.intern(t.text()))
                    .unwrap_or_else(|| self.intern("_error"));
                let mut items = Vec::new();
                for child in ast::child_nodes(node) {
                    if let Some(id) = self.lower_item(&child) {
                        items.push(id);
                    }
                }
                ItemKind::Mod(ModDecl { name, items })
            }
            SyntaxKind::TYPE_DECL => {
                let name = ast::first_token(node, SyntaxKind::IDENT)
                    .map(|t| self.intern(t.text()))
                    .unwrap_or_else(|| self.intern("_error"));
                let type_params = ast::first_child(node, SyntaxKind::TYPE_PARAMS)
                    .map(|tp| self.lower_type_params(&tp))
                    .unwrap_or_default();
                let ty = ast::child_nodes(node)
                    .find(|n| is_type_node(n.kind()))
                    .map(|n| self.lower_type(&n))
                    .unwrap_or_else(|| self.alloc_type(TypeExpr::Error, range));
                ItemKind::TypeAlias(TypeAliasDecl {
                    name,
                    type_params,
                    ty,
                })
            }
            SyntaxKind::OPAQUE_DECL => {
                let name = ast::first_token(node, SyntaxKind::IDENT)
                    .map(|t| self.intern(t.text()))
                    .unwrap_or_else(|| self.intern("_error"));
                let type_params = ast::first_child(node, SyntaxKind::TYPE_PARAMS)
                    .map(|tp| self.lower_type_params(&tp))
                    .unwrap_or_default();
                let underlying = ast::child_nodes(node)
                    .find(|n| is_type_node(n.kind()))
                    .map(|n| self.lower_type(&n))
                    .unwrap_or_else(|| self.alloc_type(TypeExpr::Error, range));
                ItemKind::OpaqueType(OpaqueTypeDecl {
                    name,
                    type_params,
                    underlying,
                })
            }
            SyntaxKind::CONST_DECL => ItemKind::Const(self.lower_const_decl(node)),
            SyntaxKind::USE_DECL => {
                let from_tok = ast::first_token(node, SyntaxKind::STRING_LIT);
                let from_range = from_tok.as_ref().map(ast::token_range);
                let from = from_tok.map(|t| self.decode_string_lit(t.text(), ast::token_range(&t)));
                let has_from = from.is_some();
                let mut bindings = Vec::new();
                if let Some(tree) = ast::first_child(node, SyntaxKind::USE_TREE) {
                    self.flatten_use_tree(&tree, &mut Vec::new(), has_from, &mut bindings);
                }
                ItemKind::Use(UseDecl {
                    from,
                    from_range,
                    bindings,
                })
            }
            SyntaxKind::EXTERN_DECL => {
                let name = ast::first_token(node, SyntaxKind::IDENT)
                    .map(|t| self.intern(t.text()))
                    .unwrap_or_else(|| self.intern("_error"));
                let type_params = ast::first_child(node, SyntaxKind::TYPE_PARAMS)
                    .map(|tp| self.lower_type_params(&tp))
                    .unwrap_or_default();
                ItemKind::ExternType(ExternTypeDecl { name, type_params })
            }
            SyntaxKind::EXTERN_BLOCK => {
                let from = ast::first_token(node, SyntaxKind::STRING_LIT)
                    .map(|t| self.decode_string_lit(t.text(), ast::token_range(&t)))
                    .unwrap_or_default();
                let mut fns = Vec::new();
                for child in ast::child_nodes(node) {
                    if child.kind() == SyntaxKind::EXTERN_FN {
                        fns.push(self.lower_extern_fn(&child));
                    }
                }
                ItemKind::ExternBlock(ExternBlock { from, fns })
            }
            SyntaxKind::FN_DECL => {
                let fn_kind = if ast::has_token(node, SyntaxKind::KW_ASYNC) {
                    FnKind::Async
                } else if ast::has_token(node, SyntaxKind::KW_COMPTIME) {
                    FnKind::Comptime
                } else {
                    FnKind::Normal
                };
                let name = ast::first_token(node, SyntaxKind::IDENT)
                    .map(|t| self.intern(t.text()))
                    .unwrap_or_else(|| self.intern("_error"));
                let type_params = ast::first_child(node, SyntaxKind::TYPE_PARAMS)
                    .map(|tp| self.lower_type_params(&tp))
                    .unwrap_or_default();
                let params = ast::first_child(node, SyntaxKind::PARAM_LIST)
                    .map(|pl| self.lower_params(&pl))
                    .unwrap_or_default();
                let ret_ty = ast::child_nodes(node)
                    .find(|n| is_type_node(n.kind()))
                    .map(|n| self.lower_type(&n))
                    .unwrap_or_else(|| self.alloc_type(TypeExpr::Unit, range));
                let effects = ast::first_child(node, SyntaxKind::EFFECT_CLAUSE)
                    .map(|ec| self.lower_effects(&ec))
                    .unwrap_or_default();
                let body = ast::first_child(node, SyntaxKind::BLOCK)
                    .map(|b| self.lower_block(&b))
                    .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)));
                ItemKind::Fn(FnDecl {
                    kind: fn_kind,
                    name,
                    type_params,
                    params,
                    ret_ty,
                    effects,
                    body,
                })
            }
            _ => return None,
        };

        Some(self.alloc_item(
            Item {
                visibility,
                docs,
                kind,
            },
            range,
        ))
    }

    fn lower_const_decl(&mut self, node: &SyntaxNode) -> ConstDecl {
        let range = ast::node_range(node);
        let name = ast::first_token(node, SyntaxKind::IDENT)
            .map(|t| self.intern(t.text()))
            .unwrap_or_else(|| self.intern("_error"));
        let ty = ast::child_nodes(node)
            .find(|n| is_type_node(n.kind()))
            .map(|n| self.lower_type(&n))
            .unwrap_or_else(|| self.alloc_type(TypeExpr::Error, range));
        let value = ast::child_nodes(node)
            .find(|n| is_expr_node(n.kind()))
            .map(|n| self.lower_expr(&n))
            .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)));
        ConstDecl { name, ty, value }
    }

    fn lower_extern_fn(&mut self, node: &SyntaxNode) -> ExternFnDecl {
        let range = ast::node_range(node);
        let visibility = if ast::has_token(node, SyntaxKind::KW_PUB) {
            Visibility::Public
        } else {
            Visibility::Private
        };
        let is_async = ast::has_token(node, SyntaxKind::KW_ASYNC);
        let name = ast::first_token(node, SyntaxKind::IDENT)
            .map(|t| self.intern(t.text()))
            .unwrap_or_else(|| self.intern("_error"));
        let type_params = ast::first_child(node, SyntaxKind::TYPE_PARAMS)
            .map(|tp| self.lower_type_params(&tp))
            .unwrap_or_default();
        let params = ast::first_child(node, SyntaxKind::PARAM_LIST)
            .map(|pl| self.lower_params(&pl))
            .unwrap_or_default();
        let ret_ty = ast::child_nodes(node)
            .find(|n| is_type_node(n.kind()))
            .map(|n| self.lower_type(&n))
            .unwrap_or_else(|| self.alloc_type(TypeExpr::Unit, range));
        let effects = ast::first_child(node, SyntaxKind::EFFECT_CLAUSE)
            .map(|ec| self.lower_effects(&ec))
            .unwrap_or_default();
        ExternFnDecl {
            visibility,
            is_async,
            name,
            type_params,
            params,
            ret_ty,
            effects,
            range,
        }
    }

    fn flatten_use_tree(
        &mut self,
        node: &SyntaxNode,
        prefix: &mut Vec<Symbol>,
        is_root_from: bool,
        out: &mut Vec<ImportBinding>,
    ) {
        if ast::has_token(node, SyntaxKind::L_BRACE) {
            for child in ast::child_nodes(node) {
                if child.kind() == SyntaxKind::USE_MEMBER {
                    let idents: Vec<String> = ast::direct_tokens(&child)
                        .filter(|t| t.kind() == SyntaxKind::IDENT)
                        .map(|t| t.text().to_owned())
                        .collect();
                    if let Some(orig) = idents.first() {
                        let orig_sym = self.intern(orig);
                        let alias_sym = idents.get(1).map(|a| self.intern(a)).unwrap_or(orig_sym);
                        let mut path = prefix.clone();
                        path.push(orig_sym);
                        out.push(ImportBinding {
                            path,
                            alias: alias_sym,
                            is_namespace: false,
                            range: ast::node_range(&child),
                        });
                    }
                }
            }
            return;
        }

        let idents: Vec<String> = ast::direct_tokens(node)
            .filter(|t| t.kind() == SyntaxKind::IDENT)
            .map(|t| t.text().to_owned())
            .collect();
        if let Some(sub_tree) = ast::first_child(node, SyntaxKind::USE_TREE) {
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
                range: ast::node_range(node),
            });
        }
    }

    fn lower_type_params(&mut self, node: &SyntaxNode) -> Vec<TypeParam> {
        let mut out = Vec::new();
        for child in ast::child_nodes(node) {
            if child.kind() != SyntaxKind::TYPE_PARAM {
                continue;
            }
            let kind = if ast::has_token(&child, SyntaxKind::DOT2) {
                TypeParamKind::Row
            } else if ast::has_token(&child, SyntaxKind::KW_COMPTIME) {
                TypeParamKind::ComptimeType
            } else {
                TypeParamKind::Type
            };
            if let Some(ident) = ast::first_token(&child, SyntaxKind::IDENT) {
                let name = self.intern(ident.text());
                out.push(TypeParam {
                    name,
                    kind,
                    range: ast::node_range(&child),
                });
            }
        }
        out
    }

    fn lower_params(&mut self, node: &SyntaxNode) -> Vec<Param> {
        let mut out = Vec::new();
        for child in ast::child_nodes(node) {
            if child.kind() != SyntaxKind::PARAM {
                continue;
            }
            let range = ast::node_range(&child);
            let is_comptime = ast::has_token(&child, SyntaxKind::KW_COMPTIME);
            let name = ast::first_token(&child, SyntaxKind::IDENT)
                .map(|t| self.intern(t.text()))
                .unwrap_or_else(|| self.intern("_error"));
            let ty = ast::child_nodes(&child)
                .find(|n| is_type_node(n.kind()))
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

    fn lower_effects(&mut self, node: &SyntaxNode) -> Vec<EffectItem> {
        let mut out = Vec::new();
        for child in ast::child_nodes(node) {
            if child.kind() != SyntaxKind::EFFECT_ITEM {
                continue;
            }
            if ast::has_token(&child, SyntaxKind::DOT2) {
                if let Some(id) = ast::first_token(&child, SyntaxKind::IDENT) {
                    out.push(EffectItem::RowVar(self.intern(id.text())));
                }
            } else if let Some(id) = ast::first_token(&child, SyntaxKind::IDENT) {
                let child_range = ast::node_range(&child);
                match id.text() {
                    "Ask" | "Throw" => {
                        let effect_name = id.text();
                        let type_args: Vec<SyntaxNode> =
                            ast::first_child(&child, SyntaxKind::TYPE_ARGS)
                                .map(|ta| {
                                    ast::child_nodes(&ta)
                                        .filter(|n| n.kind() == SyntaxKind::TYPE_ARG)
                                        .collect()
                                })
                                .unwrap_or_default();
                        let arg_ty = if type_args.len() == 1 {
                            ast::child_nodes(&type_args[0])
                                .find(|n| is_type_node(n.kind()))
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
                            if ast::first_child(&child, SyntaxKind::TYPE_ARGS).is_some() {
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

    fn lower_type(&mut self, node: &SyntaxNode) -> TypeExprId {
        let range = ast::node_range(node);
        let ty = match node.kind() {
            SyntaxKind::PATH_TYPE => {
                let segments: Vec<Symbol> = ast::path_segments(node)
                    .into_iter()
                    .map(|s| self.intern(&s))
                    .collect();
                let args = ast::first_child(node, SyntaxKind::TYPE_ARGS)
                    .map(|ta| self.lower_type_args(&ta))
                    .unwrap_or_default();
                TypeExpr::Path { segments, args }
            }
            SyntaxKind::UNIT_TYPE => TypeExpr::Unit,
            SyntaxKind::TUPLE_TYPE => {
                let elems = ast::child_nodes(node)
                    .filter(|n| is_type_node(n.kind()))
                    .map(|n| self.lower_type(&n))
                    .collect();
                TypeExpr::Tuple(elems)
            }
            SyntaxKind::RECORD_TYPE => {
                let mut fields = Vec::new();
                let mut tail = None;
                for child in ast::child_nodes(node) {
                    match child.kind() {
                        SyntaxKind::FIELD_TYPE => {
                            if let Some(id) = ast::first_token(&child, SyntaxKind::IDENT) {
                                let name = self.intern(id.text());
                                let ty = ast::child_nodes(&child)
                                    .find(|n| is_type_node(n.kind()))
                                    .map(|n| self.lower_type(&n))
                                    .unwrap_or_else(|| {
                                        self.alloc_type(TypeExpr::Error, ast::node_range(&child))
                                    });
                                fields.push((name, ty));
                            }
                        }
                        SyntaxKind::ROW_TAIL_TYPE => {
                            if let Some(id) = ast::first_token(&child, SyntaxKind::IDENT) {
                                tail = Some(self.intern(id.text()));
                            }
                        }
                        _ => {}
                    }
                }
                TypeExpr::Record { fields, tail }
            }
            SyntaxKind::VARIANT_TYPE => {
                let mut cases = Vec::new();
                let mut tail = None;
                for child in ast::child_nodes(node) {
                    match child.kind() {
                        SyntaxKind::VARIANT_CASE => {
                            if let Some(tag_tok) = ast::first_token(&child, SyntaxKind::VARIANT_TAG)
                            {
                                let tag = self.intern(tag_tok.text().trim_start_matches('#'));
                                let payload = ast::child_nodes(&child)
                                    .find(|n| is_type_node(n.kind()))
                                    .map(|n| self.lower_type(&n));
                                cases.push((tag, payload));
                            }
                        }
                        SyntaxKind::ROW_TAIL_TYPE => {
                            if let Some(id) = ast::first_token(&child, SyntaxKind::IDENT) {
                                tail = Some(self.intern(id.text()));
                            }
                        }
                        _ => {}
                    }
                }
                TypeExpr::Variant { cases, tail }
            }
            SyntaxKind::FN_TYPE => {
                let is_async = ast::has_token(node, SyntaxKind::KW_ASYNC);
                let mut all_tys: Vec<TypeExprId> = ast::child_nodes(node)
                    .filter(|n| is_type_node(n.kind()))
                    .map(|n| self.lower_type(&n))
                    .collect();
                let ret = all_tys
                    .pop()
                    .unwrap_or_else(|| self.alloc_type(TypeExpr::Error, range));
                let effects = ast::first_child(node, SyntaxKind::EFFECT_CLAUSE)
                    .map(|ec| self.lower_effects(&ec))
                    .unwrap_or_default();
                TypeExpr::Fn {
                    is_async,
                    params: all_tys,
                    ret,
                    effects,
                }
            }
            _ => TypeExpr::Error,
        };
        self.alloc_type(ty, range)
    }

    fn lower_type_args(&mut self, node: &SyntaxNode) -> Vec<TypeArg> {
        let mut out = Vec::new();
        for child in ast::child_nodes(node) {
            if child.kind() != SyntaxKind::TYPE_ARG {
                continue;
            }
            if ast::has_token(&child, SyntaxKind::DOT2) {
                if let Some(id) = ast::first_token(&child, SyntaxKind::IDENT) {
                    out.push(TypeArg::RowVar(self.intern(id.text())));
                }
            } else if let Some(ty_node) = ast::child_nodes(&child).find(|n| is_type_node(n.kind()))
            {
                out.push(TypeArg::Type(self.lower_type(&ty_node)));
            }
        }
        out
    }

    fn lower_block(&mut self, node: &SyntaxNode) -> ExprId {
        let range = ast::node_range(node);
        let mut stmts = Vec::new();
        let mut tail = None;
        for child in ast::child_nodes(node) {
            if is_stmt_node(child.kind()) {
                if let Some(stmt_id) = self.lower_stmt(&child) {
                    stmts.push(stmt_id);
                }
            } else if is_expr_node(child.kind()) {
                tail = Some(self.lower_expr(&child));
            }
        }
        self.alloc_expr(Expr::Block { stmts, tail }, ExprOrigin::Direct(range))
    }

    fn lower_stmt(&mut self, node: &SyntaxNode) -> Option<StmtId> {
        let range = ast::node_range(node);
        let stmt = match node.kind() {
            SyntaxKind::LET_STMT => {
                let is_mut = ast::has_token(node, SyntaxKind::KW_MUT);
                let pat = ast::child_nodes(node)
                    .find(|n| is_pat_node(n.kind()))
                    .map(|n| self.lower_pat(&n))
                    .unwrap_or_else(|| self.alloc_pat(Pat::Error, range));
                let ty = ast::child_nodes(node)
                    .find(|n| is_type_node(n.kind()))
                    .map(|n| self.lower_type(&n));
                let value = ast::child_nodes(node)
                    .find(|n| is_expr_node(n.kind()))
                    .map(|n| self.lower_expr(&n))
                    .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)));
                Stmt::Let {
                    is_mut,
                    pat,
                    ty,
                    value,
                }
            }
            SyntaxKind::CONST_DECL => Stmt::Const(self.lower_const_decl(node)),
            SyntaxKind::ASSIGN_STMT => {
                let (target, target_range) = ast::first_token(node, SyntaxKind::IDENT)
                    .map(|t| (self.intern(t.text()), ast::token_range(&t)))
                    .unwrap_or_else(|| (self.intern("_error"), range));
                let value = ast::child_nodes(node)
                    .find(|n| is_expr_node(n.kind()))
                    .map(|n| self.lower_expr(&n))
                    .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)));
                Stmt::Assign {
                    target,
                    target_range,
                    value,
                }
            }
            SyntaxKind::FOR_STMT => {
                let is_comptime = ast::has_token(node, SyntaxKind::KW_COMPTIME);
                let pat = ast::child_nodes(node)
                    .find(|n| is_pat_node(n.kind()))
                    .map(|n| self.lower_pat(&n))
                    .unwrap_or_else(|| self.alloc_pat(Pat::Error, range));
                let mut exprs = ast::child_nodes(node).filter(|n| is_expr_node(n.kind()));
                let iter = exprs
                    .next()
                    .map(|n| self.lower_expr(&n))
                    .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)));
                let body = exprs
                    .next()
                    .map(|n| self.lower_expr(&n))
                    .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)));
                Stmt::For {
                    is_comptime,
                    pat,
                    iter,
                    body,
                }
            }
            SyntaxKind::WHILE_STMT => {
                let mut exprs = ast::child_nodes(node).filter(|n| is_expr_node(n.kind()));
                let cond = exprs
                    .next()
                    .map(|n| self.lower_expr(&n))
                    .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)));
                let body = exprs
                    .next()
                    .map(|n| self.lower_expr(&n))
                    .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)));
                Stmt::While { cond, body }
            }
            SyntaxKind::DETACH_STMT => {
                let body = ast::first_child(node, SyntaxKind::BLOCK)
                    .map(|b| self.lower_block(&b))
                    .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)));
                Stmt::Detach { body }
            }
            SyntaxKind::RETURN_STMT => {
                let expr = ast::child_nodes(node)
                    .find(|n| is_expr_node(n.kind()))
                    .map(|n| self.lower_expr(&n));
                Stmt::Return(expr)
            }
            SyntaxKind::THROW_STMT => {
                let expr = ast::child_nodes(node)
                    .find(|n| is_expr_node(n.kind()))
                    .map(|n| self.lower_expr(&n))
                    .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)));
                Stmt::Throw(expr)
            }
            SyntaxKind::BREAK_STMT => Stmt::Break,
            SyntaxKind::CONTINUE_STMT => Stmt::Continue,
            SyntaxKind::EXPR_STMT => {
                let expr = ast::child_nodes(node)
                    .find(|n| is_expr_node(n.kind()))
                    .map(|n| self.lower_expr(&n))
                    .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)));
                Stmt::Expr(expr)
            }
            _ => return None,
        };
        Some(self.alloc_stmt(stmt, range))
    }

    fn lower_expr(&mut self, node: &SyntaxNode) -> ExprId {
        let range = ast::node_range(node);
        match node.kind() {
            SyntaxKind::PAREN_EXPR => ast::child_nodes(node)
                .find(|n| is_expr_node(n.kind()))
                .map(|n| self.lower_expr(&n))
                .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range))),
            SyntaxKind::UNIT_EXPR => {
                self.alloc_expr(Expr::Literal(Literal::Unit), ExprOrigin::Direct(range))
            }
            SyntaxKind::LITERAL_EXPR => {
                let lit = self.lower_literal(node, false);
                self.alloc_expr(Expr::Literal(lit), ExprOrigin::Direct(range))
            }
            SyntaxKind::PATH_EXPR => {
                let segs: Vec<Symbol> = ast::path_segments(node)
                    .into_iter()
                    .map(|s| self.intern(&s))
                    .collect();
                self.alloc_expr(Expr::Path(segs), ExprOrigin::Direct(range))
            }
            SyntaxKind::VARIANT_EXPR => {
                let tag = ast::first_token(node, SyntaxKind::VARIANT_TAG)
                    .map(|t| self.intern(t.text().trim_start_matches('#')))
                    .unwrap_or_else(|| self.intern("_error"));
                let payload = ast::child_nodes(node)
                    .find(|n| is_expr_node(n.kind()))
                    .map(|n| self.lower_expr(&n));
                self.alloc_expr(Expr::Variant { tag, payload }, ExprOrigin::Direct(range))
            }
            SyntaxKind::RECORD_EXPR => {
                let mut spread = None;
                let mut fields = Vec::new();
                for child in ast::child_nodes(node) {
                    match child.kind() {
                        SyntaxKind::RECORD_SPREAD => {
                            spread = ast::child_nodes(&child)
                                .find(|n| is_expr_node(n.kind()))
                                .map(|n| self.lower_expr(&n));
                        }
                        SyntaxKind::RECORD_FIELD => {
                            if let Some(ident) = ast::first_token(&child, SyntaxKind::IDENT) {
                                let field_sym = self.intern(ident.text());
                                let field_range = ast::token_range(&ident);
                                let val = ast::child_nodes(&child)
                                    .find(|n| is_expr_node(n.kind()))
                                    .map(|n| self.lower_expr(&n))
                                    .unwrap_or_else(|| {
                                        // Shorthand `{ id, count }` -> `{ id: id, count: count }`
                                        self.alloc_expr(
                                            Expr::Path(vec![field_sym]),
                                            ExprOrigin::RecordShorthand(field_range),
                                        )
                                    });
                                fields.push((field_sym, val));
                            }
                        }
                        _ => {}
                    }
                }
                self.alloc_expr(Expr::Record { spread, fields }, ExprOrigin::Direct(range))
            }
            SyntaxKind::ARRAY_EXPR => {
                let elems = ast::child_nodes(node)
                    .filter(|n| is_expr_node(n.kind()))
                    .map(|n| self.lower_expr(&n))
                    .collect();
                self.alloc_expr(Expr::Array(elems), ExprOrigin::Direct(range))
            }
            SyntaxKind::TUPLE_EXPR => {
                let elems = ast::child_nodes(node)
                    .filter(|n| is_expr_node(n.kind()))
                    .map(|n| self.lower_expr(&n))
                    .collect();
                self.alloc_expr(Expr::Tuple(elems), ExprOrigin::Direct(range))
            }
            SyntaxKind::UNARY_EXPR => {
                let op = if ast::has_token(node, SyntaxKind::BANG) {
                    UnaryOp::Not
                } else if ast::has_token(node, SyntaxKind::KW_AWAIT) {
                    UnaryOp::Await
                } else {
                    UnaryOp::Neg
                };
                // Special case: unary `-` directly applied to an integer literal allows `-9007199254740991`
                if op == UnaryOp::Neg
                    && let Some(inner) = ast::child_nodes(node).find(|n| is_expr_node(n.kind()))
                    && inner.kind() == SyntaxKind::LITERAL_EXPR
                    && ast::has_token(&inner, SyntaxKind::INT_LIT)
                {
                    let lit = self.lower_literal(&inner, true);
                    return self.alloc_expr(Expr::Literal(lit), ExprOrigin::Direct(range));
                }
                let inner = ast::child_nodes(node)
                    .find(|n| is_expr_node(n.kind()))
                    .map(|n| self.lower_expr(&n))
                    .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)));
                self.alloc_expr(Expr::Unary { op, expr: inner }, ExprOrigin::Direct(range))
            }
            SyntaxKind::BINARY_EXPR => {
                let op = ast::direct_tokens(node)
                    .find_map(|t| match t.kind() {
                        SyntaxKind::PLUS => Some(BinaryOp::Add),
                        SyntaxKind::MINUS => Some(BinaryOp::Sub),
                        SyntaxKind::STAR => Some(BinaryOp::Mul),
                        SyntaxKind::SLASH => Some(BinaryOp::Div),
                        SyntaxKind::PLUS2 => Some(BinaryOp::Concat),
                        SyntaxKind::EQ2 => Some(BinaryOp::Eq),
                        SyntaxKind::BANG_EQ => Some(BinaryOp::Neq),
                        SyntaxKind::LT => Some(BinaryOp::Lt),
                        SyntaxKind::LT_EQ => Some(BinaryOp::LtEq),
                        SyntaxKind::GT => Some(BinaryOp::Gt),
                        SyntaxKind::GT_EQ => Some(BinaryOp::GtEq),
                        SyntaxKind::AMP2 => Some(BinaryOp::And),
                        SyntaxKind::PIPE2 => Some(BinaryOp::Or),
                        _ => None,
                    })
                    .unwrap_or(BinaryOp::Add);
                let mut children = ast::child_nodes(node).filter(|n| is_expr_node(n.kind()));
                let lhs = children
                    .next()
                    .map(|n| self.lower_expr(&n))
                    .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)));
                let rhs = children
                    .next()
                    .map(|n| self.lower_expr(&n))
                    .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)));
                self.alloc_expr(Expr::Binary { op, lhs, rhs }, ExprOrigin::Direct(range))
            }
            SyntaxKind::PIPE_EXPR => {
                // Desugar `lhs |> callee(a, b)` -> `callee(lhs, a, b)`
                let mut children = ast::child_nodes(node).filter(|n| is_expr_node(n.kind()));
                let lhs = children
                    .next()
                    .map(|n| self.lower_expr(&n))
                    .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)));
                if let Some(rhs_node) = children.next() {
                    if rhs_node.kind() == SyntaxKind::CALL_EXPR {
                        let callee_node =
                            ast::child_nodes(&rhs_node).find(|n| is_expr_node(n.kind()));
                        let callee_range = callee_node.as_ref().map_or(range, ast::node_range);
                        let callee =
                            callee_node.map(|n| self.lower_expr(&n)).unwrap_or_else(|| {
                                self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range))
                            });
                        let type_args = ast::first_child(&rhs_node, SyntaxKind::TYPE_ARGS)
                            .map(|ta| self.lower_type_args(&ta))
                            .unwrap_or_default();
                        let mut args = vec![lhs];
                        if let Some(arg_list) = ast::first_child(&rhs_node, SyntaxKind::ARG_LIST) {
                            for arg_node in
                                ast::child_nodes(&arg_list).filter(|n| is_expr_node(n.kind()))
                            {
                                args.push(self.lower_expr(&arg_node));
                            }
                        }
                        return self.alloc_expr(
                            Expr::Call {
                                callee,
                                type_args,
                                args,
                            },
                            ExprOrigin::DesugaredPipe {
                                pipe_range: range,
                                callee_range,
                            },
                        );
                    }
                }
                self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range))
            }
            SyntaxKind::FIELD_EXPR => {
                let base = ast::child_nodes(node)
                    .find(|n| is_expr_node(n.kind()))
                    .map(|n| self.lower_expr(&n))
                    .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)));
                let field = ast::first_token(node, SyntaxKind::IDENT)
                    .map(|t| self.intern(t.text()))
                    .unwrap_or_else(|| self.intern("_error"));
                self.alloc_expr(Expr::Field { base, field }, ExprOrigin::Direct(range))
            }
            SyntaxKind::CALL_EXPR => {
                let callee = ast::child_nodes(node)
                    .find(|n| is_expr_node(n.kind()))
                    .map(|n| self.lower_expr(&n))
                    .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)));
                let type_args = ast::first_child(node, SyntaxKind::TYPE_ARGS)
                    .map(|ta| self.lower_type_args(&ta))
                    .unwrap_or_default();
                let args = ast::first_child(node, SyntaxKind::ARG_LIST)
                    .map(|al| {
                        ast::child_nodes(&al)
                            .filter(|n| is_expr_node(n.kind()))
                            .map(|n| self.lower_expr(&n))
                            .collect()
                    })
                    .unwrap_or_default();
                self.alloc_expr(
                    Expr::Call {
                        callee,
                        type_args,
                        args,
                    },
                    ExprOrigin::Direct(range),
                )
            }
            SyntaxKind::BLOCK => self.lower_block(node),
            SyntaxKind::IF_EXPR => {
                let is_comptime = ast::has_token(node, SyntaxKind::KW_COMPTIME);
                let mut exprs = ast::child_nodes(node).filter(|n| is_expr_node(n.kind()));
                let cond = exprs
                    .next()
                    .map(|n| self.lower_expr(&n))
                    .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)));
                let then_branch = exprs
                    .next()
                    .map(|n| self.lower_expr(&n))
                    .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)));
                let else_branch = exprs.next().map(|n| self.lower_expr(&n));
                self.alloc_expr(
                    Expr::If {
                        is_comptime,
                        cond,
                        then_branch,
                        else_branch,
                    },
                    ExprOrigin::Direct(range),
                )
            }
            SyntaxKind::MATCH_EXPR => {
                let scrutinee = ast::child_nodes(node)
                    .find(|n| is_expr_node(n.kind()))
                    .map(|n| self.lower_expr(&n))
                    .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)));
                let arms = ast::child_nodes(node)
                    .filter(|n| n.kind() == SyntaxKind::MATCH_ARM)
                    .map(|arm| self.lower_match_arm(&arm))
                    .collect();
                self.alloc_expr(Expr::Match { scrutinee, arms }, ExprOrigin::Direct(range))
            }
            SyntaxKind::TRY_EXPR => {
                let body = ast::first_child(node, SyntaxKind::BLOCK)
                    .map(|b| self.lower_block(&b))
                    .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)));
                let catch_binder =
                    ast::first_token(node, SyntaxKind::IDENT).map(|t| self.intern(t.text()));
                let arms = ast::child_nodes(node)
                    .filter(|n| n.kind() == SyntaxKind::MATCH_ARM)
                    .map(|arm| self.lower_match_arm(&arm))
                    .collect();
                self.alloc_expr(
                    Expr::Try {
                        body,
                        catch_binder,
                        arms,
                    },
                    ExprOrigin::Direct(range),
                )
            }
            SyntaxKind::PERFORM_ASK_EXPR => {
                self.alloc_expr(Expr::PerformAsk, ExprOrigin::Direct(range))
            }
            SyntaxKind::PROVIDE_EXPR => {
                let mut exprs = ast::child_nodes(node).filter(|n| is_expr_node(n.kind()));
                let env = exprs
                    .next()
                    .map(|n| self.lower_expr(&n))
                    .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)));
                let body = exprs
                    .next()
                    .map(|n| self.lower_expr(&n))
                    .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)));
                self.alloc_expr(Expr::Provide { env, body }, ExprOrigin::Direct(range))
            }
            SyntaxKind::THROW_EXPR => {
                let inner = ast::child_nodes(node)
                    .find(|n| is_expr_node(n.kind()))
                    .map(|n| self.lower_expr(&n))
                    .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)));
                self.alloc_expr(Expr::Throw(inner), ExprOrigin::Direct(range))
            }
            SyntaxKind::CLOSURE_EXPR => {
                let is_async = ast::has_token(node, SyntaxKind::KW_ASYNC);
                let params = ast::child_nodes(node)
                    .filter(|n| n.kind() == SyntaxKind::CLOSURE_PARAM)
                    .map(|p| {
                        let p_range = ast::node_range(&p);
                        let name = ast::first_token(&p, SyntaxKind::IDENT)
                            .map(|t| self.intern(t.text()))
                            .unwrap_or_else(|| self.intern("_error"));
                        let ty = ast::child_nodes(&p)
                            .find(|n| is_type_node(n.kind()))
                            .map(|n| self.lower_type(&n));
                        ClosureParam {
                            name,
                            ty,
                            range: p_range,
                        }
                    })
                    .collect();
                let ret_ty = ast::child_nodes(node)
                    .find(|n| is_type_node(n.kind()))
                    .map(|n| self.lower_type(&n));
                let effects = ast::first_child(node, SyntaxKind::EFFECT_CLAUSE)
                    .map(|ec| self.lower_effects(&ec))
                    .unwrap_or_default();
                let body = ast::child_nodes(node)
                    .find(|n| is_expr_node(n.kind()))
                    .map(|n| self.lower_expr(&n))
                    .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)));
                self.alloc_expr(
                    Expr::Closure {
                        is_async,
                        params,
                        ret_ty,
                        effects,
                        body,
                    },
                    ExprOrigin::Direct(range),
                )
            }
            _ => self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)),
        }
    }

    fn lower_match_arm(&mut self, node: &SyntaxNode) -> MatchArm {
        let range = ast::node_range(node);
        let pat = ast::child_nodes(node)
            .find(|n| is_pat_node(n.kind()))
            .map(|n| self.lower_pat(&n))
            .unwrap_or_else(|| self.alloc_pat(Pat::Error, range));
        let mut exprs: Vec<ExprId> = ast::child_nodes(node)
            .filter(|n| is_expr_node(n.kind()))
            .map(|n| self.lower_expr(&n))
            .collect();
        let (guard, body) = if ast::has_token(node, SyntaxKind::KW_IF) && exprs.len() >= 2 {
            let body = exprs
                .pop()
                .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)));
            let guard = exprs.pop();
            (guard, body)
        } else {
            let body = exprs
                .pop()
                .unwrap_or_else(|| self.alloc_expr(Expr::Missing, ExprOrigin::Direct(range)));
            (None, body)
        };
        MatchArm {
            pat,
            guard,
            body,
            range,
        }
    }

    fn lower_pat(&mut self, node: &SyntaxNode) -> PatId {
        let range = ast::node_range(node);
        let pat = match node.kind() {
            SyntaxKind::WILDCARD_PAT => Pat::Wildcard,
            SyntaxKind::LITERAL_PAT => {
                let negated = ast::has_token(node, SyntaxKind::MINUS);
                Pat::Literal(self.lower_literal(node, negated))
            }
            SyntaxKind::IDENT_PAT => {
                let sym = ast::first_token(node, SyntaxKind::IDENT)
                    .map(|t| self.intern(t.text()))
                    .unwrap_or_else(|| self.intern("_error"));
                Pat::Ident(sym)
            }
            SyntaxKind::VARIANT_PAT => {
                let tag = ast::first_token(node, SyntaxKind::VARIANT_TAG)
                    .map(|t| self.intern(t.text().trim_start_matches('#')))
                    .unwrap_or_else(|| self.intern("_error"));
                let payload = ast::child_nodes(node)
                    .find(|n| is_pat_node(n.kind()))
                    .map(|n| self.lower_pat(&n));
                Pat::Variant { tag, payload }
            }
            SyntaxKind::TUPLE_PAT => {
                let elems: Vec<PatId> = ast::child_nodes(node)
                    .filter(|n| is_pat_node(n.kind()))
                    .map(|n| self.lower_pat(&n))
                    .collect();
                if elems.len() == 1 {
                    return elems[0];
                }
                Pat::Tuple(elems)
            }
            SyntaxKind::RECORD_PAT => {
                let has_rest = ast::has_token(node, SyntaxKind::DOT2);
                let mut fields = Vec::new();
                for child in ast::child_nodes(node) {
                    if child.kind() == SyntaxKind::FIELD_PAT
                        && let Some(ident) = ast::first_token(&child, SyntaxKind::IDENT)
                    {
                        let sym = self.intern(ident.text());
                        let sub = ast::child_nodes(&child)
                            .find(|n| is_pat_node(n.kind()))
                            .map(|n| self.lower_pat(&n))
                            .unwrap_or_else(|| {
                                self.alloc_pat(Pat::Ident(sym), ast::token_range(&ident))
                            });
                        fields.push((sym, sub));
                    }
                }
                Pat::Record { fields, has_rest }
            }
            SyntaxKind::OR_PAT => {
                let alts = ast::child_nodes(node)
                    .filter(|n| is_pat_node(n.kind()))
                    .map(|n| self.lower_pat(&n))
                    .collect();
                Pat::Or(alts)
            }
            _ => Pat::Error,
        };
        self.alloc_pat(pat, range)
    }

    fn lower_literal(&mut self, node: &SyntaxNode, negated: bool) -> Literal {
        let range = ast::node_range(node);
        if ast::has_token(node, SyntaxKind::KW_TRUE) {
            return Literal::Bool(true);
        }
        if ast::has_token(node, SyntaxKind::KW_FALSE) {
            return Literal::Bool(false);
        }
        if let Some(tok) = ast::first_token(node, SyntaxKind::INT_LIT) {
            let cleaned: String = tok.text().chars().filter(|&c| c != '_').collect();
            let parsed = if let Some(hex) = cleaned
                .strip_prefix("0x")
                .or_else(|| cleaned.strip_prefix("0X"))
            {
                i128::from_str_radix(hex, 16)
            } else {
                cleaned.parse::<i128>()
            };
            match parsed {
                Ok(v) => {
                    let signed = if negated { -v } else { v };
                    if (-i128::from(MAX_SAFE_INT)..=i128::from(MAX_SAFE_INT)).contains(&signed) {
                        return Literal::Int(signed as i64);
                    }
                    self.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0106,
                            format!(
                                "integer literal `{signed}` exceeds IEEE 754 safe integer range (±{MAX_SAFE_INT})"
                            ),
                        )
                        .with_primary_label(Span::new(self.file, range), "out of safe `Int` range")
                        .with_note("use a `BigInt` literal with the `n` suffix for arbitrary-precision integers"),
                    );
                    return Literal::Int(0);
                }
                Err(_) => {
                    self.diagnostics.push(
                        Diagnostic::error(ErrorCode::E0106, "invalid integer literal")
                            .with_primary_label(Span::new(self.file, range), "invalid integer"),
                    );
                    return Literal::Int(0);
                }
            }
        }
        if let Some(tok) = ast::first_token(node, SyntaxKind::FLOAT_LIT) {
            let cleaned: String = tok.text().chars().filter(|&c| c != '_').collect();
            match cleaned.parse::<f64>() {
                Ok(val) => return Literal::Float(if negated { -val } else { val }),
                Err(_) => {
                    self.diagnostics.push(
                        Diagnostic::error(ErrorCode::E0106, "invalid float literal")
                            .with_primary_label(Span::new(self.file, range), "invalid float"),
                    );
                    return Literal::Float(0.0);
                }
            }
        }
        if let Some(tok) = ast::first_token(node, SyntaxKind::BIGINT_LIT) {
            let raw: String = tok
                .text()
                .trim_end_matches('n')
                .chars()
                .filter(|&c| c != '_')
                .collect();
            match canonicalize_bigint_literal(&raw, negated) {
                Ok(canonical) => return Literal::BigInt(canonical),
                Err(()) => {
                    self.diagnostics.push(
                        Diagnostic::error(ErrorCode::E0106, "invalid `BigInt` literal")
                            .with_primary_label(Span::new(self.file, range), "invalid `BigInt`"),
                    );
                    return Literal::BigInt("0".to_owned());
                }
            }
        }
        if let Some(tok) = ast::first_token(node, SyntaxKind::STRING_LIT) {
            let decoded = self.decode_string_lit(tok.text(), ast::token_range(&tok));
            return Literal::String(decoded);
        }
        Literal::Unit
    }

    fn decode_string_lit(&mut self, raw: &str, range: TextRange) -> String {
        let inner = raw
            .strip_prefix('"')
            .unwrap_or(raw)
            .strip_suffix('"')
            .unwrap_or(raw);
        let mut out = String::with_capacity(inner.len());
        let mut chars = inner.chars();
        while let Some(ch) = chars.next() {
            if ch != '\\' {
                out.push(ch);
                continue;
            }
            match chars.next() {
                Some('n') => out.push('\n'),
                Some('r') => out.push('\r'),
                Some('t') => out.push('\t'),
                Some('\\') => out.push('\\'),
                Some('"') => out.push('"'),
                Some('0') => out.push('\0'),
                Some('u') => {
                    if chars.next() == Some('{') {
                        let mut hex = String::new();
                        let mut closed = false;
                        for c in chars.by_ref() {
                            if c == '}' {
                                closed = true;
                                break;
                            }
                            hex.push(c);
                        }
                        if closed
                            && let Ok(code) = u32::from_str_radix(&hex, 16)
                            && let Some(decoded) = char::from_u32(code)
                        {
                            out.push(decoded);
                            continue;
                        }
                    }
                    self.diagnostics.push(
                        Diagnostic::error(ErrorCode::E0103, "invalid unicode escape sequence")
                            .with_primary_label(Span::new(self.file, range), "invalid escape"),
                    );
                }
                Some(other) => {
                    self.diagnostics.push(
                        Diagnostic::error(
                            ErrorCode::E0103,
                            format!("unknown escape sequence `\\{other}`"),
                        )
                        .with_primary_label(Span::new(self.file, range), "invalid escape"),
                    );
                }
                None => {}
            }
        }
        out
    }
}

fn is_type_node(kind: SyntaxKind) -> bool {
    matches!(
        kind,
        SyntaxKind::PATH_TYPE
            | SyntaxKind::UNIT_TYPE
            | SyntaxKind::TUPLE_TYPE
            | SyntaxKind::RECORD_TYPE
            | SyntaxKind::VARIANT_TYPE
            | SyntaxKind::FN_TYPE
    )
}

fn is_stmt_node(kind: SyntaxKind) -> bool {
    matches!(
        kind,
        SyntaxKind::LET_STMT
            | SyntaxKind::CONST_DECL
            | SyntaxKind::ASSIGN_STMT
            | SyntaxKind::FOR_STMT
            | SyntaxKind::WHILE_STMT
            | SyntaxKind::DETACH_STMT
            | SyntaxKind::RETURN_STMT
            | SyntaxKind::THROW_STMT
            | SyntaxKind::BREAK_STMT
            | SyntaxKind::CONTINUE_STMT
            | SyntaxKind::EXPR_STMT
    )
}

fn is_expr_node(kind: SyntaxKind) -> bool {
    matches!(
        kind,
        SyntaxKind::PIPE_EXPR
            | SyntaxKind::BINARY_EXPR
            | SyntaxKind::UNARY_EXPR
            | SyntaxKind::FIELD_EXPR
            | SyntaxKind::CALL_EXPR
            | SyntaxKind::PATH_EXPR
            | SyntaxKind::VARIANT_EXPR
            | SyntaxKind::RECORD_EXPR
            | SyntaxKind::ARRAY_EXPR
            | SyntaxKind::TUPLE_EXPR
            | SyntaxKind::PAREN_EXPR
            | SyntaxKind::UNIT_EXPR
            | SyntaxKind::IF_EXPR
            | SyntaxKind::MATCH_EXPR
            | SyntaxKind::TRY_EXPR
            | SyntaxKind::PERFORM_ASK_EXPR
            | SyntaxKind::PROVIDE_EXPR
            | SyntaxKind::THROW_EXPR
            | SyntaxKind::BLOCK
            | SyntaxKind::CLOSURE_EXPR
            | SyntaxKind::LITERAL_EXPR
    )
}

fn is_pat_node(kind: SyntaxKind) -> bool {
    matches!(
        kind,
        SyntaxKind::WILDCARD_PAT
            | SyntaxKind::LITERAL_PAT
            | SyntaxKind::IDENT_PAT
            | SyntaxKind::VARIANT_PAT
            | SyntaxKind::TUPLE_PAT
            | SyntaxKind::RECORD_PAT
            | SyntaxKind::OR_PAT
    )
}

/// Convert a stripped `BigInt` literal (`0x...`, `0b...`, `0o...`, or decimal with optional
/// leading zeros) into a canonical base-10 string (`"0"`, `"16"`, `"-16"`, etc.).
fn canonicalize_bigint_literal(raw: &str, negated: bool) -> Result<String, ()> {
    let (radix, digits) = if let Some(h) = raw.strip_prefix("0x").or_else(|| raw.strip_prefix("0X"))
    {
        (16u32, h)
    } else if let Some(b) = raw.strip_prefix("0b").or_else(|| raw.strip_prefix("0B")) {
        (2u32, b)
    } else if let Some(o) = raw.strip_prefix("0o").or_else(|| raw.strip_prefix("0O")) {
        (8u32, o)
    } else {
        (10u32, raw)
    };
    if digits.is_empty() {
        return Err(());
    }
    if radix == 10 {
        if !digits.bytes().all(|b| b.is_ascii_digit()) {
            return Err(());
        }
        let trimmed = digits.trim_start_matches('0');
        if trimmed.is_empty() {
            return Ok("0".to_owned());
        }
        return Ok(if negated {
            format!("-{trimmed}")
        } else {
            trimmed.to_owned()
        });
    }

    // Convert arbitrary-precision radix-2/8/16 integer to base-10^9 limbs
    const BASE: u64 = 1_000_000_000;
    let mut limbs: Vec<u32> = Vec::new();
    for ch in digits.chars() {
        let d = ch.to_digit(radix).ok_or(())?;
        let mut carry = u64::from(d);
        for limb in &mut limbs {
            let cur = u64::from(*limb) * u64::from(radix) + carry;
            *limb = (cur % BASE) as u32;
            carry = cur / BASE;
        }
        while carry > 0 {
            limbs.push((carry % BASE) as u32);
            carry /= BASE;
        }
    }
    while limbs.last() == Some(&0) {
        limbs.pop();
    }
    let Some(&top) = limbs.last() else {
        return Ok("0".to_owned());
    };
    let mut out = String::new();
    if negated {
        out.push('-');
    }
    out.push_str(&top.to_string());
    for &limb in limbs[..limbs.len() - 1].iter().rev() {
        use std::fmt::Write;
        let _ = write!(&mut out, "{limb:09}");
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use yuzu_syntax::parse;

    use super::*;

    #[test]
    fn desugars_pipe_and_validates_safe_int_bounds() {
        let mut interner = Interner::new();
        let src = r#"
pub fn f(x: Int) -> Int {
  let ok = -9007199254740991;
  let bad = 9007199254740992;
  x |> add(ok)
}
"#;
        let parsed = parse(FileId::new(0), src);
        assert!(parsed.diagnostics().is_empty());

        let lowered = lower_file(FileId::new(0), &parsed.syntax(), &mut interner);
        assert_eq!(lowered.diagnostics.len(), 1);
        assert_eq!(lowered.diagnostics[0].code, ErrorCode::E0106);

        let ItemKind::Fn(fn_decl) = &lowered.hir.items[lowered.hir.root_items[0]].kind else {
            panic!("expected fn");
        };
        let Expr::Block {
            tail: Some(tail), ..
        } = &lowered.hir.exprs[fn_decl.body]
        else {
            panic!("expected block tail");
        };
        assert!(matches!(
            &lowered.hir.exprs[*tail],
            Expr::Call { args, .. } if args.len() == 2
        ));
        assert!(matches!(
            lowered.hir.source_map.exprs.get(*tail),
            Some(ExprOrigin::DesugaredPipe { .. })
        ));
    }

    #[test]
    fn canonicalizes_bigint_literals_across_bases_and_signs() {
        assert_eq!(canonicalize_bigint_literal("0", false), Ok("0".to_owned()));
        assert_eq!(canonicalize_bigint_literal("0", true), Ok("0".to_owned()));
        assert_eq!(canonicalize_bigint_literal("000", true), Ok("0".to_owned()));
        assert_eq!(canonicalize_bigint_literal("01", false), Ok("1".to_owned()));
        assert_eq!(
            canonicalize_bigint_literal("0x10", false),
            Ok("16".to_owned())
        );
        assert_eq!(
            canonicalize_bigint_literal("0Xff", true),
            Ok("-255".to_owned())
        );
        assert_eq!(
            canonicalize_bigint_literal("0b1010", false),
            Ok("10".to_owned())
        );
        assert_eq!(
            canonicalize_bigint_literal("0o77", false),
            Ok("63".to_owned())
        );
        // 2^128 = 340282366920938463463374607431768211456
        assert_eq!(
            canonicalize_bigint_literal("0x100000000000000000000000000000000", false),
            Ok("340282366920938463463374607431768211456".to_owned())
        );
        assert!(canonicalize_bigint_literal("0x", false).is_err());
        assert!(canonicalize_bigint_literal("0b2", false).is_err());
        assert!(canonicalize_bigint_literal("0o8", false).is_err());
    }
}
