//! Shared `AstNode` trait and low-level CST traversal helpers encapsulating `rowan`.

use yuzu_base::{TextRange, TextSize};

use crate::{SyntaxKind, SyntaxNode, SyntaxToken};

pub trait AstNode: Sized {
    fn can_cast(kind: SyntaxKind) -> bool;
    fn cast(node: SyntaxNode) -> Option<Self>;
    fn syntax(&self) -> &SyntaxNode;

    #[must_use]
    fn range(&self) -> TextRange {
        node_range(self.syntax())
    }
}

macro_rules! ast_node {
    ($name:ident, $kind:ident) => {
        #[derive(Clone, Debug, PartialEq, Eq, Hash)]
        pub struct $name(pub(crate) crate::SyntaxNode);

        impl crate::ast::AstNode for $name {
            fn can_cast(kind: crate::SyntaxKind) -> bool {
                kind == crate::SyntaxKind::$kind
            }

            fn cast(node: crate::SyntaxNode) -> Option<Self> {
                Self::can_cast(node.kind()).then_some(Self(node))
            }

            fn syntax(&self) -> &crate::SyntaxNode {
                &self.0
            }
        }
    };
}

pub(crate) use ast_node;

#[must_use]
pub fn node_range(node: &SyntaxNode) -> TextRange {
    let r = node.text_range();
    TextRange::new(
        TextSize::from(u32::from(r.start())),
        TextSize::from(u32::from(r.end())),
    )
}

#[must_use]
pub fn token_range(tok: &SyntaxToken) -> TextRange {
    let r = tok.text_range();
    TextRange::new(
        TextSize::from(u32::from(r.start())),
        TextSize::from(u32::from(r.end())),
    )
}

pub fn children<N: AstNode>(node: &SyntaxNode) -> impl Iterator<Item = N> {
    node.children().filter_map(N::cast)
}

#[must_use]
pub fn child<N: AstNode>(node: &SyntaxNode) -> Option<N> {
    node.children().find_map(N::cast)
}

pub fn direct_tokens(node: &SyntaxNode) -> impl Iterator<Item = SyntaxToken> {
    node.children_with_tokens()
        .filter_map(rowan::NodeOrToken::into_token)
        .filter(|t| !t.kind().is_trivia())
}

pub fn doc_comments(node: &SyntaxNode) -> Vec<String> {
    node.children_with_tokens()
        .filter_map(rowan::NodeOrToken::into_token)
        .filter(|t| t.kind() == SyntaxKind::DOC_COMMENT)
        .map(|t| t.text().trim_start_matches("///").trim().to_owned())
        .collect()
}

#[must_use]
pub fn has_token(node: &SyntaxNode, kind: SyntaxKind) -> bool {
    direct_tokens(node).any(|t| t.kind() == kind)
}

#[must_use]
pub fn first_token(node: &SyntaxNode, kind: SyntaxKind) -> Option<SyntaxToken> {
    direct_tokens(node).find(|t| t.kind() == kind)
}

#[must_use]
pub fn path_segments(node: &SyntaxNode) -> Vec<String> {
    direct_tokens(node)
        .filter(|t| t.kind() == SyntaxKind::IDENT)
        .map(|t| t.text().to_owned())
        .collect()
}

/// Return the first direct child node of type `N` occurring strictly after the first token `tok_kind`.
#[must_use]
pub fn child_after_token<N: AstNode>(node: &SyntaxNode, tok_kind: SyntaxKind) -> Option<N> {
    let mut seen = false;
    for el in node.children_with_tokens() {
        match el {
            rowan::NodeOrToken::Token(t) if t.kind() == tok_kind => seen = true,
            rowan::NodeOrToken::Node(n) if seen => {
                if let Some(casted) = N::cast(n) {
                    return Some(casted);
                }
            }
            _ => {}
        }
    }
    None
}

/// Return the first direct child node of type `N` occurring strictly before the first token `tok_kind`.
#[must_use]
pub fn child_before_token<N: AstNode>(node: &SyntaxNode, tok_kind: SyntaxKind) -> Option<N> {
    for el in node.children_with_tokens() {
        match el {
            rowan::NodeOrToken::Token(t) if t.kind() == tok_kind => return None,
            rowan::NodeOrToken::Node(n) => {
                if let Some(casted) = N::cast(n) {
                    return Some(casted);
                }
            }
            _ => {}
        }
    }
    None
}
