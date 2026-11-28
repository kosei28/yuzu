//! Source spans combining a [`FileId`] and a UTF-8 byte [`TextRange`].

use serde::{Deserialize, Serialize};
pub use text_size::{TextRange, TextSize};

use crate::FileId;

/// Source code span tied to a specific [`FileId`].
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Span {
    /// File containing this span.
    pub file: FileId,
    /// Half-open UTF-8 byte range `[start, end)` within the file.
    pub range: TextRange,
}

impl Span {
    /// Construct a new [`Span`].
    #[must_use]
    pub const fn new(file: FileId, range: TextRange) -> Self {
        Self { file, range }
    }

    /// Construct a zero-length dummy span at the beginning of `file`.
    #[must_use]
    pub const fn dummy(file: FileId) -> Self {
        Self {
            file,
            range: TextRange::empty(TextSize::new(0)),
        }
    }

    /// Return the minimal covering span of `self` and `other` if they belong to the same file.
    #[must_use]
    pub fn merge(self, other: Self) -> Option<Self> {
        if self.file != other.file {
            return None;
        }
        Some(Self {
            file: self.file,
            range: self.range.cover(other.range),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn merge_same_and_different_files() {
        let f0 = FileId::new(0);
        let f1 = FileId::new(1);
        let a = Span::new(f0, TextRange::new(2.into(), 5.into()));
        let b = Span::new(f0, TextRange::new(8.into(), 12.into()));
        let c = Span::new(f1, TextRange::new(0.into(), 3.into()));

        assert_eq!(
            a.merge(b),
            Some(Span::new(f0, TextRange::new(2.into(), 12.into())))
        );
        assert_eq!(a.merge(c), None);
    }
}
