//! Source file identity, storage, and line/column offset indexing.

use serde::{Deserialize, Serialize};
use text_size::TextSize;

/// Opaque, compact identifier for a source file in a compilation session.
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct FileId(u32);

impl FileId {
    /// Create a [`FileId`] from a raw `u32` index.
    #[must_use]
    pub const fn new(raw: u32) -> Self {
        Self(raw)
    }

    /// Return the underlying raw index.
    #[must_use]
    pub const fn raw(self) -> u32 {
        self.0
    }
}

/// 0-based line and UTF-8 byte column within a line.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct LineCol {
    /// 0-based line number.
    pub line: u32,
    /// 0-based UTF-8 byte offset within the line.
    pub col: u32,
}

impl LineCol {
    /// Return 1-based `(line, col)` suitable for human-facing diagnostics.
    #[must_use]
    pub const fn to_one_based(self) -> (u32, u32) {
        (self.line + 1, self.col + 1)
    }
}

/// Precomputed line start byte offsets for O(log N) byte-offset to line/column lookup.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LineIndex {
    line_starts: Vec<TextSize>,
    text_len: TextSize,
}

impl LineIndex {
    /// Build a [`LineIndex`] for `text`.
    #[must_use]
    pub fn new(text: &str) -> Self {
        let mut line_starts = vec![TextSize::from(0)];
        for (idx, byte) in text.bytes().enumerate() {
            if byte == b'\n' {
                let next = u32::try_from(idx + 1).unwrap_or(u32::MAX);
                line_starts.push(TextSize::from(next));
            }
        }
        let text_len = TextSize::of(text);
        Self {
            line_starts,
            text_len,
        }
    }

    /// Total number of lines in the indexed text.
    #[must_use]
    pub fn line_count(&self) -> usize {
        self.line_starts.len()
    }

    /// Byte offset of the start of 0-based `line`, if it exists.
    #[must_use]
    pub fn line_start(&self, line: u32) -> Option<TextSize> {
        self.line_starts.get(line as usize).copied()
    }

    /// Convert a UTF-8 byte `offset` (clamped to text length) into a 0-based [`LineCol`].
    #[must_use]
    pub fn line_col(&self, offset: TextSize) -> LineCol {
        let clamped = offset.min(self.text_len);
        let line_idx = self
            .line_starts
            .partition_point(|&start| start <= clamped)
            .saturating_sub(1);
        let line_start = self
            .line_starts
            .get(line_idx)
            .copied()
            .unwrap_or_else(|| TextSize::from(0));
        let line = u32::try_from(line_idx).unwrap_or(u32::MAX);
        let col = u32::from(clamped - line_start);
        LineCol { line, col }
    }
}

/// Immutable source file held in memory.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SourceFile {
    id: FileId,
    name: String,
    text: String,
    line_index: LineIndex,
}

impl SourceFile {
    /// Construct a new [`SourceFile`] and precompute its [`LineIndex`].
    #[must_use]
    pub fn new(id: FileId, name: impl Into<String>, text: impl Into<String>) -> Self {
        let text = text.into();
        let line_index = LineIndex::new(&text);
        Self {
            id,
            name: name.into(),
            text,
            line_index,
        }
    }

    /// Return this file's [`FileId`].
    #[must_use]
    pub const fn id(&self) -> FileId {
        self.id
    }

    /// Display path / virtual URI (e.g. `src/main.yuzu` or `std:json`).
    #[must_use]
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Full UTF-8 source text.
    #[must_use]
    pub fn text(&self) -> &str {
        &self.text
    }

    /// Precomputed [`LineIndex`] for this file.
    #[must_use]
    pub const fn line_index(&self) -> &LineIndex {
        &self.line_index
    }

    /// Return the 0-based line slice without trailing `\n` / `\r\n`, if `line` is valid.
    #[must_use]
    pub fn line_text(&self, line: u32) -> Option<&str> {
        let start = usize::from(self.line_index.line_start(line)?);
        let end = self
            .line_index
            .line_start(line + 1)
            .map(usize::from)
            .unwrap_or(self.text.len());
        let raw = self.text.get(start..end)?;
        Some(raw.trim_end_matches(['\r', '\n']))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn line_index_handles_empty_lf_crlf_and_utf8() {
        let empty = LineIndex::new("");
        assert_eq!(empty.line_count(), 1);
        assert_eq!(
            empty.line_col(TextSize::from(0)),
            LineCol { line: 0, col: 0 }
        );

        let src = SourceFile::new(
            FileId::new(0),
            "test.yuzu",
            "let a = 1;\r\n// 日本語\nlet b = 2;",
        );
        assert_eq!(src.line_index().line_count(), 3);
        assert_eq!(src.line_text(0), Some("let a = 1;"));
        assert_eq!(src.line_text(1), Some("// 日本語"));
        assert_eq!(src.line_text(2), Some("let b = 2;"));
        assert_eq!(src.line_text(3), None);

        // Start of line 2 ("let b = 2;")
        let line2_start = src.line_index().line_start(2).unwrap();
        assert_eq!(
            src.line_index().line_col(line2_start).to_one_based(),
            (3, 1)
        );
        // Past EOF clamps cleanly
        assert_eq!(src.line_index().line_col(TextSize::from(9999)).line, 2);
    }
}
