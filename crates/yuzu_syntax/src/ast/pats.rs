//! Typed AST wrappers for patterns.

use crate::{SyntaxKind, SyntaxNode, SyntaxToken};

use super::support::{AstNode, ast_node, child, children, first_token, has_token};

ast_node!(WildcardPat, WILDCARD_PAT);
ast_node!(LiteralPat, LITERAL_PAT);
ast_node!(IdentPat, IDENT_PAT);
ast_node!(VariantPat, VARIANT_PAT);
ast_node!(TuplePat, TUPLE_PAT);
ast_node!(RecordPat, RECORD_PAT);
ast_node!(FieldPat, FIELD_PAT);
ast_node!(OrPat, OR_PAT);

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Pat {
    Wildcard(WildcardPat),
    Literal(LiteralPat),
    Ident(IdentPat),
    Variant(VariantPat),
    Tuple(TuplePat),
    Record(RecordPat),
    Or(OrPat),
}

impl AstNode for Pat {
    fn can_cast(kind: SyntaxKind) -> bool {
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

    fn cast(node: SyntaxNode) -> Option<Self> {
        Some(match node.kind() {
            SyntaxKind::WILDCARD_PAT => Self::Wildcard(WildcardPat(node)),
            SyntaxKind::LITERAL_PAT => Self::Literal(LiteralPat(node)),
            SyntaxKind::IDENT_PAT => Self::Ident(IdentPat(node)),
            SyntaxKind::VARIANT_PAT => Self::Variant(VariantPat(node)),
            SyntaxKind::TUPLE_PAT => Self::Tuple(TuplePat(node)),
            SyntaxKind::RECORD_PAT => Self::Record(RecordPat(node)),
            SyntaxKind::OR_PAT => Self::Or(OrPat(node)),
            _ => return None,
        })
    }

    fn syntax(&self) -> &SyntaxNode {
        match self {
            Self::Wildcard(n) => &n.0,
            Self::Literal(n) => &n.0,
            Self::Ident(n) => &n.0,
            Self::Variant(n) => &n.0,
            Self::Tuple(n) => &n.0,
            Self::Record(n) => &n.0,
            Self::Or(n) => &n.0,
        }
    }
}

impl LiteralPat {
    #[must_use]
    pub fn is_negated(&self) -> bool {
        has_token(&self.0, SyntaxKind::MINUS)
    }
}

impl IdentPat {
    #[must_use]
    pub fn name(&self) -> Option<SyntaxToken> {
        first_token(&self.0, SyntaxKind::IDENT)
    }
}

impl VariantPat {
    #[must_use]
    pub fn tag(&self) -> Option<SyntaxToken> {
        first_token(&self.0, SyntaxKind::VARIANT_TAG)
    }

    #[must_use]
    pub fn payload(&self) -> Option<Pat> {
        child(&self.0)
    }
}

impl TuplePat {
    pub fn elements(&self) -> impl Iterator<Item = Pat> {
        children(&self.0)
    }
}

impl RecordPat {
    #[must_use]
    pub fn has_rest(&self) -> bool {
        has_token(&self.0, SyntaxKind::DOT2)
    }

    pub fn fields(&self) -> impl Iterator<Item = FieldPat> {
        children(&self.0)
    }
}

impl FieldPat {
    #[must_use]
    pub fn name(&self) -> Option<SyntaxToken> {
        first_token(&self.0, SyntaxKind::IDENT)
    }

    #[must_use]
    pub fn pat(&self) -> Option<Pat> {
        child(&self.0)
    }
}

impl OrPat {
    pub fn alternatives(&self) -> impl Iterator<Item = Pat> {
        children(&self.0)
    }
}
