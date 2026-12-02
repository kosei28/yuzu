//! Parser event stream and drop-checked node markers.

use crate::SyntaxKind;

#[derive(Debug)]
pub(super) enum Event {
    Start {
        kind: SyntaxKind,
        forward_parent: Option<usize>,
    },
    Finish,
    Token,
    Tombstone,
}

#[derive(Debug)]
pub(super) struct Marker {
    pub(super) pos: usize,
    completed: bool,
}

impl Marker {
    pub(super) fn new(pos: usize) -> Self {
        Self {
            pos,
            completed: false,
        }
    }

    pub(super) fn disarm(mut self) -> usize {
        self.completed = true;
        self.pos
    }
}

#[cfg(debug_assertions)]
impl Drop for Marker {
    fn drop(&mut self) {
        if !self.completed && !std::thread::panicking() {
            panic!(
                "parser Marker at event {} must be completed or abandoned",
                self.pos
            );
        }
    }
}

#[derive(Copy, Clone, Debug)]
pub(super) struct CompletedMarker {
    pub(super) pos: usize,
}
