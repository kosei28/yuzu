//! Typed AST wrappers for top-level and module items.

use crate::{SyntaxKind, SyntaxNode, SyntaxToken};

use super::exprs::{BlockExpr, Expr};
use super::support::{
    AstNode, ast_node, child, child_after_token, children, direct_tokens, doc_comments,
    first_token, has_token,
};
use super::types::{EffectClause, Type};

ast_node!(SourceFile, SOURCE_FILE);
ast_node!(ModDecl, MOD_DECL);
ast_node!(TypeDecl, TYPE_DECL);
ast_node!(OpaqueDecl, OPAQUE_DECL);
ast_node!(ConstDecl, CONST_DECL);
ast_node!(UseDecl, USE_DECL);
ast_node!(UseTree, USE_TREE);
ast_node!(UseMember, USE_MEMBER);
ast_node!(ExternDecl, EXTERN_DECL);
ast_node!(ExternBlock, EXTERN_BLOCK);
ast_node!(ExternFn, EXTERN_FN);
ast_node!(FnDecl, FN_DECL);
ast_node!(TypeParams, TYPE_PARAMS);
ast_node!(TypeParam, TYPE_PARAM);
ast_node!(ParamList, PARAM_LIST);
ast_node!(Param, PARAM);

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Item {
    Mod(ModDecl),
    Type(TypeDecl),
    Opaque(OpaqueDecl),
    Const(ConstDecl),
    Use(UseDecl),
    ExternType(ExternDecl),
    ExternBlock(ExternBlock),
    Fn(FnDecl),
}

impl AstNode for Item {
    fn can_cast(kind: SyntaxKind) -> bool {
        kind.is_item_kind()
    }

    fn cast(node: SyntaxNode) -> Option<Self> {
        Some(match node.kind() {
            SyntaxKind::MOD_DECL => Self::Mod(ModDecl(node)),
            SyntaxKind::TYPE_DECL => Self::Type(TypeDecl(node)),
            SyntaxKind::OPAQUE_DECL => Self::Opaque(OpaqueDecl(node)),
            SyntaxKind::CONST_DECL => Self::Const(ConstDecl(node)),
            SyntaxKind::USE_DECL => Self::Use(UseDecl(node)),
            SyntaxKind::EXTERN_DECL => Self::ExternType(ExternDecl(node)),
            SyntaxKind::EXTERN_BLOCK => Self::ExternBlock(ExternBlock(node)),
            SyntaxKind::FN_DECL => Self::Fn(FnDecl(node)),
            _ => return None,
        })
    }

    fn syntax(&self) -> &SyntaxNode {
        match self {
            Self::Mod(n) => &n.0,
            Self::Type(n) => &n.0,
            Self::Opaque(n) => &n.0,
            Self::Const(n) => &n.0,
            Self::Use(n) => &n.0,
            Self::ExternType(n) => &n.0,
            Self::ExternBlock(n) => &n.0,
            Self::Fn(n) => &n.0,
        }
    }
}

impl Item {
    #[must_use]
    pub fn is_pub(&self) -> bool {
        has_token(self.syntax(), SyntaxKind::KW_PUB)
    }

    #[must_use]
    pub fn docs(&self) -> Vec<String> {
        doc_comments(self.syntax())
    }
}

impl SourceFile {
    pub fn items(&self) -> impl Iterator<Item = Item> {
        children(&self.0)
    }

    pub fn stmts(&self) -> impl Iterator<Item = super::stmts::Stmt> {
        // Top-level `CONST_DECL` is lowered as a module item via `items()`, not a statement.
        children::<super::stmts::Stmt>(&self.0)
            .filter(|s| !matches!(s, super::stmts::Stmt::Const(_)))
    }
}

impl ModDecl {
    #[must_use]
    pub fn name(&self) -> Option<SyntaxToken> {
        first_token(&self.0, SyntaxKind::IDENT)
    }

    pub fn items(&self) -> impl Iterator<Item = Item> {
        children(&self.0)
    }
}

impl TypeDecl {
    #[must_use]
    pub fn name(&self) -> Option<SyntaxToken> {
        first_token(&self.0, SyntaxKind::IDENT)
    }

    #[must_use]
    pub fn type_params(&self) -> Option<TypeParams> {
        child(&self.0)
    }

    #[must_use]
    pub fn ty(&self) -> Option<Type> {
        child_after_token(&self.0, SyntaxKind::EQ)
    }
}

impl OpaqueDecl {
    #[must_use]
    pub fn name(&self) -> Option<SyntaxToken> {
        first_token(&self.0, SyntaxKind::IDENT)
    }

    #[must_use]
    pub fn type_params(&self) -> Option<TypeParams> {
        child(&self.0)
    }

    #[must_use]
    pub fn underlying(&self) -> Option<Type> {
        child_after_token(&self.0, SyntaxKind::EQ)
    }
}

impl ConstDecl {
    #[must_use]
    pub fn name(&self) -> Option<SyntaxToken> {
        first_token(&self.0, SyntaxKind::IDENT)
    }

    #[must_use]
    pub fn ty(&self) -> Option<Type> {
        child(&self.0)
    }

    #[must_use]
    pub fn value(&self) -> Option<Expr> {
        child_after_token(&self.0, SyntaxKind::EQ)
    }
}

impl UseDecl {
    #[must_use]
    pub fn from_token(&self) -> Option<SyntaxToken> {
        first_token(&self.0, SyntaxKind::STRING_LIT)
    }

    #[must_use]
    pub fn tree(&self) -> Option<UseTree> {
        child(&self.0)
    }
}

impl UseTree {
    #[must_use]
    pub fn is_group(&self) -> bool {
        has_token(&self.0, SyntaxKind::L_BRACE)
    }

    pub fn members(&self) -> impl Iterator<Item = UseMember> {
        children(&self.0)
    }

    #[must_use]
    pub fn sub_tree(&self) -> Option<UseTree> {
        child(&self.0)
    }

    pub fn ident_tokens(&self) -> impl Iterator<Item = SyntaxToken> {
        direct_tokens(&self.0).filter(|t| t.kind() == SyntaxKind::IDENT)
    }
}

impl UseMember {
    pub fn ident_tokens(&self) -> impl Iterator<Item = SyntaxToken> {
        direct_tokens(&self.0).filter(|t| t.kind() == SyntaxKind::IDENT)
    }
}

impl ExternDecl {
    #[must_use]
    pub fn name(&self) -> Option<SyntaxToken> {
        first_token(&self.0, SyntaxKind::IDENT)
    }

    #[must_use]
    pub fn type_params(&self) -> Option<TypeParams> {
        child(&self.0)
    }
}

impl ExternBlock {
    #[must_use]
    pub fn from_token(&self) -> Option<SyntaxToken> {
        first_token(&self.0, SyntaxKind::STRING_LIT)
    }

    pub fn fns(&self) -> impl Iterator<Item = ExternFn> {
        children(&self.0)
    }
}

impl ExternFn {
    #[must_use]
    pub fn is_pub(&self) -> bool {
        has_token(&self.0, SyntaxKind::KW_PUB)
    }

    #[must_use]
    pub fn is_async(&self) -> bool {
        has_token(&self.0, SyntaxKind::KW_ASYNC)
    }

    #[must_use]
    pub fn name(&self) -> Option<SyntaxToken> {
        first_token(&self.0, SyntaxKind::IDENT)
    }

    #[must_use]
    pub fn type_params(&self) -> Option<TypeParams> {
        child(&self.0)
    }

    #[must_use]
    pub fn param_list(&self) -> Option<ParamList> {
        child(&self.0)
    }

    #[must_use]
    pub fn ret_ty(&self) -> Option<Type> {
        child_after_token(&self.0, SyntaxKind::ARROW)
    }

    #[must_use]
    pub fn effect_clause(&self) -> Option<EffectClause> {
        child(&self.0)
    }
}

impl FnDecl {
    #[must_use]
    pub fn is_async(&self) -> bool {
        has_token(&self.0, SyntaxKind::KW_ASYNC)
    }

    #[must_use]
    pub fn is_comptime(&self) -> bool {
        has_token(&self.0, SyntaxKind::KW_COMPTIME)
    }

    #[must_use]
    pub fn name(&self) -> Option<SyntaxToken> {
        first_token(&self.0, SyntaxKind::IDENT)
    }

    #[must_use]
    pub fn type_params(&self) -> Option<TypeParams> {
        child(&self.0)
    }

    #[must_use]
    pub fn param_list(&self) -> Option<ParamList> {
        child(&self.0)
    }

    #[must_use]
    pub fn ret_ty(&self) -> Option<Type> {
        child_after_token(&self.0, SyntaxKind::ARROW)
    }

    #[must_use]
    pub fn effect_clause(&self) -> Option<EffectClause> {
        child(&self.0)
    }

    #[must_use]
    pub fn body(&self) -> Option<BlockExpr> {
        child(&self.0)
    }
}

impl TypeParams {
    pub fn params(&self) -> impl Iterator<Item = TypeParam> {
        children(&self.0)
    }
}

impl TypeParam {
    #[must_use]
    pub fn is_row(&self) -> bool {
        has_token(&self.0, SyntaxKind::DOT2)
    }

    #[must_use]
    pub fn is_comptime(&self) -> bool {
        has_token(&self.0, SyntaxKind::KW_COMPTIME)
    }

    #[must_use]
    pub fn name(&self) -> Option<SyntaxToken> {
        first_token(&self.0, SyntaxKind::IDENT)
    }
}

impl ParamList {
    pub fn params(&self) -> impl Iterator<Item = Param> {
        children(&self.0)
    }
}

impl Param {
    #[must_use]
    pub fn is_comptime(&self) -> bool {
        has_token(&self.0, SyntaxKind::KW_COMPTIME)
    }

    #[must_use]
    pub fn name(&self) -> Option<SyntaxToken> {
        first_token(&self.0, SyntaxKind::IDENT)
    }

    #[must_use]
    pub fn ty(&self) -> Option<Type> {
        child(&self.0)
    }
}
