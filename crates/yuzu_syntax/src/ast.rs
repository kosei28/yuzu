//! Thin `rowan`-encapsulating AST inspection helpers for `yuzu_hir` and future tools (`fmt`/`doc`).

use yuzu_base::{TextRange, TextSize};

use crate::{SyntaxKind, SyntaxNode, SyntaxToken};

/// Convert a `rowan::TextRange` into a `yuzu_base::TextRange` so downstream crates never need `rowan`.
#[must_use]
pub fn node_range(node: &SyntaxNode) -> TextRange {
    let r = node.text_range();
    TextRange::new(
        TextSize::from(u32::from(r.start())),
        TextSize::from(u32::from(r.end())),
    )
}

/// Convert a `rowan::SyntaxToken`'s range into a `yuzu_base::TextRange`.
#[must_use]
pub fn token_range(tok: &SyntaxToken) -> TextRange {
    let r = tok.text_range();
    TextRange::new(
        TextSize::from(u32::from(r.start())),
        TextSize::from(u32::from(r.end())),
    )
}

/// Return child composite nodes of `node`.
pub fn child_nodes(node: &SyntaxNode) -> impl Iterator<Item = SyntaxNode> {
    node.children()
}

/// Return direct non-trivia tokens of `node`.
pub fn direct_tokens(node: &SyntaxNode) -> impl Iterator<Item = SyntaxToken> {
    node.children_with_tokens()
        .filter_map(rowan::NodeOrToken::into_token)
        .filter(|t| !t.kind().is_trivia())
}

/// Return all direct `DOC_COMMENT` tokens attached to `node`.
pub fn doc_comments(node: &SyntaxNode) -> Vec<String> {
    node.children_with_tokens()
        .filter_map(rowan::NodeOrToken::into_token)
        .filter(|t| t.kind() == SyntaxKind::DOC_COMMENT)
        .map(|t| t.text().trim_start_matches("///").trim().to_owned())
        .collect()
}

/// Check if `node` has a direct token of `kind`.
#[must_use]
pub fn has_token(node: &SyntaxNode, kind: SyntaxKind) -> bool {
    direct_tokens(node).any(|t| t.kind() == kind)
}

/// Return the first direct token of `kind`.
#[must_use]
pub fn first_token(node: &SyntaxNode, kind: SyntaxKind) -> Option<SyntaxToken> {
    direct_tokens(node).find(|t| t.kind() == kind)
}

/// Return the first direct child node of `kind`.
#[must_use]
pub fn first_child(node: &SyntaxNode, kind: SyntaxKind) -> Option<SyntaxNode> {
    node.children().find(|n| n.kind() == kind)
}

/// Collect direct `IDENT` token texts separated by `::` inside a path node.
#[must_use]
pub fn path_segments(node: &SyntaxNode) -> Vec<String> {
    direct_tokens(node)
        .filter(|t| t.kind() == SyntaxKind::IDENT)
        .map(|t| t.text().to_owned())
        .collect()
}
