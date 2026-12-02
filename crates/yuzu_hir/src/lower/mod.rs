//! AST-to-HIR lowering: desugaring `|>`, shorthand fields, `use` trees, and literal validation.

mod expr;
mod item;
mod literal;
mod pat;
mod stmt;
mod ty;

use la_arena::Arena;
use yuzu_base::{FileId, Interner, Symbol, TextRange};
use yuzu_diagnostics::Diagnostic;
use yuzu_syntax::SyntaxNode;
use yuzu_syntax::ast::{self, AstNode};

use crate::hir::*;
use crate::id::{ExprId, ItemId, PatId, RowUseId, StmtId, TypeExprId};
use crate::source_map::{ExprOrigin, HirSourceMap};

pub use yuzu_base::MAX_SAFE_INT;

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
        row_uses: Arena::new(),
        source_map: HirSourceMap::new(file),
        diagnostics: Vec::new(),
    };

    let mut root_items = Vec::new();
    let mut root_stmts = Vec::new();
    if let Some(sf) = ast::SourceFile::cast(root.clone()) {
        for item in sf.items() {
            root_items.push(ctx.lower_item(&item));
        }
        for stmt in sf.stmts() {
            if let Some(sid) = ctx.lower_stmt(&stmt) {
                root_stmts.push(sid);
            }
        }
    }

    let hir = ModuleHir {
        file,
        root_items,
        root_stmts,
        items: ctx.items,
        exprs: ctx.exprs,
        stmts: ctx.stmts,
        pats: ctx.pats,
        types: ctx.types,
        row_uses: ctx.row_uses,
        source_map: ctx.source_map,
    };

    LowerOutput {
        hir,
        diagnostics: ctx.diagnostics,
    }
}

pub(super) struct LowerCtx<'a> {
    pub(super) file: FileId,
    pub(super) interner: &'a mut Interner,
    pub(super) items: Arena<Item>,
    pub(super) exprs: Arena<Expr>,
    pub(super) stmts: Arena<Stmt>,
    pub(super) pats: Arena<Pat>,
    pub(super) types: Arena<TypeExpr>,
    pub(super) row_uses: Arena<RowUse>,
    pub(super) source_map: HirSourceMap,
    pub(super) diagnostics: Vec<Diagnostic>,
}

impl LowerCtx<'_> {
    pub(super) fn intern(&mut self, s: &str) -> Symbol {
        self.interner.intern(s)
    }

    pub(super) fn alloc_item(&mut self, item: Item, range: TextRange) -> ItemId {
        let id = self.items.alloc(item);
        self.source_map.items.insert(id, range);
        id
    }

    pub(super) fn alloc_expr(&mut self, expr: Expr, origin: ExprOrigin) -> ExprId {
        let id = self.exprs.alloc(expr);
        self.source_map.exprs.insert(id, origin);
        id
    }

    pub(super) fn alloc_stmt(&mut self, stmt: Stmt, range: TextRange) -> StmtId {
        let id = self.stmts.alloc(stmt);
        self.source_map.stmts.insert(id, range);
        id
    }

    pub(super) fn alloc_pat(&mut self, pat: Pat, range: TextRange) -> PatId {
        let id = self.pats.alloc(pat);
        self.source_map.pats.insert(id, range);
        id
    }

    pub(super) fn alloc_type(&mut self, ty: TypeExpr, range: TextRange) -> TypeExprId {
        let id = self.types.alloc(ty);
        self.source_map.types.insert(id, range);
        id
    }

    pub(super) fn alloc_row_use(&mut self, name: Symbol, range: TextRange) -> RowUseId {
        self.row_uses.alloc(RowUse { name, range })
    }
}

#[cfg(test)]
mod tests {
    use yuzu_diagnostics::ErrorCode;
    use yuzu_syntax::parse;

    use super::literal::canonicalize_bigint_literal;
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
    fn recovers_cleanly_on_missing_names_fn_ret_match_body_and_unterminated_string() {
        let mut interner = Interner::new();

        // Missing decl names must produce `None` instead of fabricating `"_error"`.
        let src_names = "fn () {} fn () {}";
        let p_names = parse(FileId::new(0), src_names);
        let l_names = lower_file(FileId::new(0), &p_names.syntax(), &mut interner);
        assert_eq!(interner.lookup("_error"), None);
        for &id in &l_names.hir.root_items {
            if let ItemKind::Fn(f) = &l_names.hir.items[id].kind {
                assert_eq!(f.name, None);
            }
        }

        // Missing return type in fn type must NOT turn the last parameter type into `ret`.
        let src_fn_ty = "type F = (Int, String) -> ;";
        let p_fn_ty = parse(FileId::new(0), src_fn_ty);
        let l_fn_ty = lower_file(FileId::new(0), &p_fn_ty.syntax(), &mut interner);
        let ItemKind::TypeAlias(ta) = &l_fn_ty.hir.items[l_fn_ty.hir.root_items[0]].kind else {
            panic!("expected type alias");
        };
        let TypeExpr::Fn { params, ret, .. } = &l_fn_ty.hir.types[ta.ty] else {
            panic!("expected fn type");
        };
        assert_eq!(params.len(), 2);
        assert!(matches!(l_fn_ty.hir.types[*ret], TypeExpr::Error));

        // Missing match arm body after guard must NOT turn guard into body.
        let src_guard = "fn f(x: Int) -> Int { match x { n if n > 0 => } }";
        let p_guard = parse(FileId::new(0), src_guard);
        let l_guard = lower_file(FileId::new(0), &p_guard.syntax(), &mut interner);
        let ItemKind::Fn(f) = &l_guard.hir.items[l_guard.hir.root_items[0]].kind else {
            panic!("expected fn");
        };
        let Expr::Block { tail: Some(t), .. } = &l_guard.hir.exprs[f.body] else {
            panic!("expected block");
        };
        let Expr::Match { arms, .. } = &l_guard.hir.exprs[*t] else {
            panic!("expected match");
        };
        assert!(arms[0].guard.is_some());
        assert!(matches!(l_guard.hir.exprs[arms[0].body], Expr::Missing));

        // Unterminated string literal must strip leading `"` without re-attaching it.
        let src_str = "fn f() -> String { \"abc }";
        let p_str = parse(FileId::new(0), src_str);
        let l_str = lower_file(FileId::new(0), &p_str.syntax(), &mut interner);
        let has_leading_quote = l_str
            .hir
            .exprs
            .iter()
            .any(|(_, e)| matches!(e, Expr::Literal(Literal::String(s)) if s.starts_with('"')));
        assert!(
            !has_leading_quote,
            "unterminated string retained leading quote"
        );

        // Missing return type after explicit `->` must lower to `TypeExpr::Error` (not `Unit`)
        // for both `fn` and `extern fn`.
        let src_missing_ret = r#"
fn missing_fn_ret() -> ! {} { 1 }
from "./a.mjs" extern {
  fn missing_extern_ret() -> ;
}
"#;
        let p_missing_ret = parse(FileId::new(0), src_missing_ret);
        let l_missing_ret = lower_file(FileId::new(0), &p_missing_ret.syntax(), &mut interner);
        let ItemKind::Fn(fn_decl) = &l_missing_ret.hir.items[l_missing_ret.hir.root_items[0]].kind
        else {
            panic!("expected fn");
        };
        assert!(matches!(
            l_missing_ret.hir.types[fn_decl.sig.ret_ty],
            TypeExpr::Error
        ));
        let ItemKind::ExternBlock(eb) =
            &l_missing_ret.hir.items[l_missing_ret.hir.root_items[1]].kind
        else {
            panic!("expected extern block");
        };
        assert!(matches!(
            l_missing_ret.hir.types[eb.fns[0].sig.ret_ty],
            TypeExpr::Error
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
        assert_eq!(
            canonicalize_bigint_literal("0x100000000000000000000000000000000", false),
            Ok("340282366920938463463374607431768211456".to_owned())
        );
        assert!(canonicalize_bigint_literal("0x", false).is_err());
        assert!(canonicalize_bigint_literal("0b2", false).is_err());
        assert!(canonicalize_bigint_literal("0o8", false).is_err());
    }
}
