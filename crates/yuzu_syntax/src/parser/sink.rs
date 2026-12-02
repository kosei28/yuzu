//! Lossless `rowan::GreenNode` construction from parser events and raw tokens.

use rowan::{GreenNode, GreenNodeBuilder};
use yuzu_base::ice;

use crate::SyntaxKind;
use crate::lexer::Token;

use super::event::Event;

pub(super) fn build_green_tree(
    source: &str,
    tokens: &[Token],
    non_trivia: &[usize],
    mut events: Vec<Event>,
) -> GreenNode {
    let mut builder = GreenNodeBuilder::new();
    let mut raw_idx = 0usize;
    let mut byte_offset = 0usize;
    let mut non_trivia_cursor = 0usize;
    let mut started_root = false;

    let eat_trivia = |builder: &mut GreenNodeBuilder<'_>,
                      raw_idx: &mut usize,
                      byte_offset: &mut usize,
                      stop_at_doc: bool| {
        while let Some(tok) = tokens.get(*raw_idx) {
            if !tok.kind.is_trivia() {
                break;
            }
            if stop_at_doc && tok.kind == SyntaxKind::DOC_COMMENT {
                break;
            }
            let len = usize::from(tok.len);
            builder.token(tok.kind.into(), &source[*byte_offset..*byte_offset + len]);
            *byte_offset += len;
            *raw_idx += 1;
        }
    };

    for idx in 0..events.len() {
        let ev = std::mem::replace(&mut events[idx], Event::Tombstone);
        match ev {
            Event::Start {
                kind,
                forward_parent,
            } => {
                let mut kinds = vec![kind];
                let mut cur_idx = idx;
                let mut fp = forward_parent;
                while let Some(delta) = fp {
                    cur_idx += delta;
                    match std::mem::replace(&mut events[cur_idx], Event::Tombstone) {
                        Event::Start {
                            kind: parent_kind,
                            forward_parent: next_fp,
                        } => {
                            kinds.push(parent_kind);
                            fp = next_fp;
                        }
                        _ => ice!("forward_parent must point to Event::Start"),
                    }
                }
                if started_root {
                    let outermost = kinds.last().copied().unwrap_or(kind);
                    eat_trivia(
                        &mut builder,
                        &mut raw_idx,
                        &mut byte_offset,
                        outermost.is_item_kind(),
                    );
                } else {
                    started_root = true;
                }
                for k in kinds.into_iter().rev() {
                    builder.start_node(k.into());
                }
            }
            Event::Token => {
                if let Some(&target_raw) = non_trivia.get(non_trivia_cursor) {
                    while raw_idx < target_raw {
                        let tok = tokens[raw_idx];
                        let len = usize::from(tok.len);
                        builder.token(tok.kind.into(), &source[byte_offset..byte_offset + len]);
                        byte_offset += len;
                        raw_idx += 1;
                    }
                    let tok = tokens[raw_idx];
                    let len = usize::from(tok.len);
                    builder.token(tok.kind.into(), &source[byte_offset..byte_offset + len]);
                    byte_offset += len;
                    raw_idx += 1;
                    non_trivia_cursor += 1;
                }
            }
            Event::Finish => {
                // Flush trailing tokens/trivia before closing the root SOURCE_FILE node.
                if idx + 1 == events.len() {
                    while raw_idx < tokens.len() {
                        let tok = tokens[raw_idx];
                        let len = usize::from(tok.len);
                        builder.token(tok.kind.into(), &source[byte_offset..byte_offset + len]);
                        byte_offset += len;
                        raw_idx += 1;
                    }
                }
                builder.finish_node();
            }
            Event::Tombstone => {}
        }
    }

    builder.finish()
}
