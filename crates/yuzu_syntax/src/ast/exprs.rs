//! Typed AST wrappers for expressions.

use crate::{SyntaxKind, SyntaxNode, SyntaxToken};

use super::pats::Pat;
use super::stmts::Stmt;
use super::support::{
    AstNode, ast_node, child, child_after_token, child_before_token, children, direct_tokens,
    first_token, has_token, path_segments,
};
use super::types::{EffectClause, Type, TypeArgs};

ast_node!(PipeExpr, PIPE_EXPR);
ast_node!(BinaryExpr, BINARY_EXPR);
ast_node!(UnaryExpr, UNARY_EXPR);
ast_node!(FieldExpr, FIELD_EXPR);
ast_node!(CallExpr, CALL_EXPR);
ast_node!(ArgList, ARG_LIST);
ast_node!(PathExpr, PATH_EXPR);
ast_node!(VariantExpr, VARIANT_EXPR);
ast_node!(RecordExpr, RECORD_EXPR);
ast_node!(RecordField, RECORD_FIELD);
ast_node!(RecordSpread, RECORD_SPREAD);
ast_node!(ArrayExpr, ARRAY_EXPR);
ast_node!(TupleExpr, TUPLE_EXPR);
ast_node!(ParenExpr, PAREN_EXPR);
ast_node!(UnitExpr, UNIT_EXPR);
ast_node!(IfExpr, IF_EXPR);
ast_node!(MatchExpr, MATCH_EXPR);
ast_node!(MatchArm, MATCH_ARM);
ast_node!(MatchGuard, MATCH_GUARD);
ast_node!(TryExpr, TRY_EXPR);
ast_node!(PerformAskExpr, PERFORM_ASK_EXPR);
ast_node!(ProvideExpr, PROVIDE_EXPR);
ast_node!(ThrowExpr, THROW_EXPR);
ast_node!(BlockExpr, BLOCK);
ast_node!(ClosureExpr, CLOSURE_EXPR);
ast_node!(ClosureParam, CLOSURE_PARAM);
ast_node!(LiteralExpr, LITERAL_EXPR);

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Expr {
    Pipe(PipeExpr),
    Binary(BinaryExpr),
    Unary(UnaryExpr),
    Field(FieldExpr),
    Call(CallExpr),
    Path(PathExpr),
    Variant(VariantExpr),
    Record(RecordExpr),
    Array(ArrayExpr),
    Tuple(TupleExpr),
    Paren(ParenExpr),
    Unit(UnitExpr),
    If(IfExpr),
    Match(MatchExpr),
    Try(TryExpr),
    PerformAsk(PerformAskExpr),
    Provide(ProvideExpr),
    Throw(ThrowExpr),
    Block(BlockExpr),
    Closure(ClosureExpr),
    Literal(LiteralExpr),
}

impl AstNode for Expr {
    fn can_cast(kind: SyntaxKind) -> bool {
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

    fn cast(node: SyntaxNode) -> Option<Self> {
        Some(match node.kind() {
            SyntaxKind::PIPE_EXPR => Self::Pipe(PipeExpr(node)),
            SyntaxKind::BINARY_EXPR => Self::Binary(BinaryExpr(node)),
            SyntaxKind::UNARY_EXPR => Self::Unary(UnaryExpr(node)),
            SyntaxKind::FIELD_EXPR => Self::Field(FieldExpr(node)),
            SyntaxKind::CALL_EXPR => Self::Call(CallExpr(node)),
            SyntaxKind::PATH_EXPR => Self::Path(PathExpr(node)),
            SyntaxKind::VARIANT_EXPR => Self::Variant(VariantExpr(node)),
            SyntaxKind::RECORD_EXPR => Self::Record(RecordExpr(node)),
            SyntaxKind::ARRAY_EXPR => Self::Array(ArrayExpr(node)),
            SyntaxKind::TUPLE_EXPR => Self::Tuple(TupleExpr(node)),
            SyntaxKind::PAREN_EXPR => Self::Paren(ParenExpr(node)),
            SyntaxKind::UNIT_EXPR => Self::Unit(UnitExpr(node)),
            SyntaxKind::IF_EXPR => Self::If(IfExpr(node)),
            SyntaxKind::MATCH_EXPR => Self::Match(MatchExpr(node)),
            SyntaxKind::TRY_EXPR => Self::Try(TryExpr(node)),
            SyntaxKind::PERFORM_ASK_EXPR => Self::PerformAsk(PerformAskExpr(node)),
            SyntaxKind::PROVIDE_EXPR => Self::Provide(ProvideExpr(node)),
            SyntaxKind::THROW_EXPR => Self::Throw(ThrowExpr(node)),
            SyntaxKind::BLOCK => Self::Block(BlockExpr(node)),
            SyntaxKind::CLOSURE_EXPR => Self::Closure(ClosureExpr(node)),
            SyntaxKind::LITERAL_EXPR => Self::Literal(LiteralExpr(node)),
            _ => return None,
        })
    }

    fn syntax(&self) -> &SyntaxNode {
        match self {
            Self::Pipe(n) => &n.0,
            Self::Binary(n) => &n.0,
            Self::Unary(n) => &n.0,
            Self::Field(n) => &n.0,
            Self::Call(n) => &n.0,
            Self::Path(n) => &n.0,
            Self::Variant(n) => &n.0,
            Self::Record(n) => &n.0,
            Self::Array(n) => &n.0,
            Self::Tuple(n) => &n.0,
            Self::Paren(n) => &n.0,
            Self::Unit(n) => &n.0,
            Self::If(n) => &n.0,
            Self::Match(n) => &n.0,
            Self::Try(n) => &n.0,
            Self::PerformAsk(n) => &n.0,
            Self::Provide(n) => &n.0,
            Self::Throw(n) => &n.0,
            Self::Block(n) => &n.0,
            Self::Closure(n) => &n.0,
            Self::Literal(n) => &n.0,
        }
    }
}

impl ParenExpr {
    #[must_use]
    pub fn expr(&self) -> Option<Expr> {
        child(&self.0)
    }
}

impl PathExpr {
    #[must_use]
    pub fn segments(&self) -> Vec<String> {
        path_segments(&self.0)
    }
}

impl VariantExpr {
    #[must_use]
    pub fn tag(&self) -> Option<SyntaxToken> {
        first_token(&self.0, SyntaxKind::VARIANT_TAG)
    }

    #[must_use]
    pub fn payload(&self) -> Option<Expr> {
        child(&self.0)
    }
}

impl RecordExpr {
    #[must_use]
    pub fn spread(&self) -> Option<RecordSpread> {
        child(&self.0)
    }

    pub fn fields(&self) -> impl Iterator<Item = RecordField> {
        children(&self.0)
    }
}

impl RecordSpread {
    #[must_use]
    pub fn expr(&self) -> Option<Expr> {
        child(&self.0)
    }
}

impl RecordField {
    #[must_use]
    pub fn name(&self) -> Option<SyntaxToken> {
        first_token(&self.0, SyntaxKind::IDENT)
    }

    #[must_use]
    pub fn value(&self) -> Option<Expr> {
        child(&self.0)
    }
}

impl ArrayExpr {
    pub fn elements(&self) -> impl Iterator<Item = Expr> {
        children(&self.0)
    }
}

impl TupleExpr {
    pub fn elements(&self) -> impl Iterator<Item = Expr> {
        children(&self.0)
    }
}

impl UnaryExpr {
    #[must_use]
    pub fn op_token(&self) -> Option<SyntaxToken> {
        direct_tokens(&self.0).find(|t| {
            matches!(
                t.kind(),
                SyntaxKind::BANG | SyntaxKind::MINUS | SyntaxKind::KW_AWAIT
            )
        })
    }

    #[must_use]
    pub fn expr(&self) -> Option<Expr> {
        child(&self.0)
    }
}

impl BinaryExpr {
    #[must_use]
    pub fn op_token(&self) -> Option<SyntaxToken> {
        direct_tokens(&self.0).find(|t| {
            matches!(
                t.kind(),
                SyntaxKind::PLUS
                    | SyntaxKind::MINUS
                    | SyntaxKind::STAR
                    | SyntaxKind::SLASH
                    | SyntaxKind::PLUS2
                    | SyntaxKind::EQ2
                    | SyntaxKind::BANG_EQ
                    | SyntaxKind::LT
                    | SyntaxKind::LT_EQ
                    | SyntaxKind::GT
                    | SyntaxKind::GT_EQ
                    | SyntaxKind::AMP2
                    | SyntaxKind::PIPE2
            )
        })
    }

    #[must_use]
    pub fn lhs(&self) -> Option<Expr> {
        let op = self.op_token()?.kind();
        child_before_token(&self.0, op)
    }

    #[must_use]
    pub fn rhs(&self) -> Option<Expr> {
        let op = self.op_token()?.kind();
        child_after_token(&self.0, op)
    }
}

impl PipeExpr {
    #[must_use]
    pub fn lhs(&self) -> Option<Expr> {
        child_before_token(&self.0, SyntaxKind::PIPE_GT)
    }

    #[must_use]
    pub fn rhs(&self) -> Option<Expr> {
        child_after_token(&self.0, SyntaxKind::PIPE_GT)
    }
}

impl FieldExpr {
    #[must_use]
    pub fn base(&self) -> Option<Expr> {
        child(&self.0)
    }

    #[must_use]
    pub fn field(&self) -> Option<SyntaxToken> {
        first_token(&self.0, SyntaxKind::IDENT)
    }
}

impl CallExpr {
    #[must_use]
    pub fn callee(&self) -> Option<Expr> {
        child(&self.0)
    }

    #[must_use]
    pub fn type_args(&self) -> Option<TypeArgs> {
        child(&self.0)
    }

    #[must_use]
    pub fn arg_list(&self) -> Option<ArgList> {
        child(&self.0)
    }
}

impl ArgList {
    pub fn args(&self) -> impl Iterator<Item = Expr> {
        children(&self.0)
    }
}

impl BlockExpr {
    pub fn stmts(&self) -> impl Iterator<Item = Stmt> {
        children(&self.0)
    }

    #[must_use]
    pub fn tail_expr(&self) -> Option<Expr> {
        children::<Expr>(&self.0).last()
    }
}

impl IfExpr {
    fn pre_else_exprs(&self) -> Vec<Expr> {
        let mut out = Vec::new();
        for el in self.0.children_with_tokens() {
            match el {
                rowan::NodeOrToken::Token(t) if t.kind() == SyntaxKind::KW_ELSE => break,
                rowan::NodeOrToken::Node(n) => {
                    if let Some(expr) = Expr::cast(n) {
                        out.push(expr);
                    }
                }
                _ => {}
            }
        }
        out
    }

    #[must_use]
    pub fn is_comptime(&self) -> bool {
        has_token(&self.0, SyntaxKind::KW_COMPTIME)
    }

    #[must_use]
    pub fn cond(&self) -> Option<Expr> {
        let mut exprs = self.pre_else_exprs();
        if exprs.len() >= 2 || (exprs.len() == 1 && !matches!(exprs[0], Expr::Block(_))) {
            Some(exprs.remove(0))
        } else {
            None
        }
    }

    #[must_use]
    pub fn then_branch(&self) -> Option<BlockExpr> {
        let mut exprs = self.pre_else_exprs();
        if exprs.len() >= 2 {
            match exprs.remove(1) {
                Expr::Block(b) => Some(b),
                _ => None,
            }
        } else if exprs.len() == 1 {
            match exprs.remove(0) {
                Expr::Block(b) => Some(b),
                _ => None,
            }
        } else {
            None
        }
    }

    #[must_use]
    pub fn else_branch(&self) -> Option<Expr> {
        child_after_token(&self.0, SyntaxKind::KW_ELSE)
    }
}

impl MatchExpr {
    #[must_use]
    pub fn scrutinee(&self) -> Option<Expr> {
        child_before_token(&self.0, SyntaxKind::L_BRACE)
    }

    pub fn arms(&self) -> impl Iterator<Item = MatchArm> {
        children(&self.0)
    }
}

impl MatchArm {
    #[must_use]
    pub fn pat(&self) -> Option<Pat> {
        child(&self.0)
    }

    #[must_use]
    pub fn guard(&self) -> Option<MatchGuard> {
        child(&self.0)
    }

    #[must_use]
    pub fn body(&self) -> Option<Expr> {
        child_after_token(&self.0, SyntaxKind::FAT_ARROW)
    }
}

impl MatchGuard {
    #[must_use]
    pub fn expr(&self) -> Option<Expr> {
        child(&self.0)
    }
}

impl TryExpr {
    #[must_use]
    pub fn body(&self) -> Option<BlockExpr> {
        child_before_token(&self.0, SyntaxKind::KW_CATCH)
    }

    #[must_use]
    pub fn catch_binder(&self) -> Option<SyntaxToken> {
        first_token(&self.0, SyntaxKind::IDENT)
    }

    pub fn arms(&self) -> impl Iterator<Item = MatchArm> {
        children(&self.0)
    }
}

impl ProvideExpr {
    #[must_use]
    pub fn env(&self) -> Option<Expr> {
        // The body is the final direct `BLOCK`; the environment expression precedes it.
        let mut exprs: Vec<Expr> = children(&self.0).collect();
        if exprs.len() >= 2 || (exprs.len() == 1 && !matches!(exprs[0], Expr::Block(_))) {
            Some(exprs.remove(0))
        } else {
            None
        }
    }

    #[must_use]
    pub fn body(&self) -> Option<BlockExpr> {
        children::<BlockExpr>(&self.0).last()
    }
}

impl ThrowExpr {
    #[must_use]
    pub fn expr(&self) -> Option<Expr> {
        child(&self.0)
    }
}

impl ClosureExpr {
    #[must_use]
    pub fn is_async(&self) -> bool {
        has_token(&self.0, SyntaxKind::KW_ASYNC)
    }

    pub fn params(&self) -> impl Iterator<Item = ClosureParam> {
        children(&self.0)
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
    pub fn body(&self) -> Option<Expr> {
        child_after_token(&self.0, SyntaxKind::FAT_ARROW)
            .or_else(|| child::<BlockExpr>(&self.0).map(Expr::Block))
    }
}

impl ClosureParam {
    #[must_use]
    pub fn name(&self) -> Option<SyntaxToken> {
        first_token(&self.0, SyntaxKind::IDENT)
    }

    #[must_use]
    pub fn ty(&self) -> Option<Type> {
        child(&self.0)
    }
}
