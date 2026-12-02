//! Source file identity, storage, and line/column offset indexing.

use serde::{Deserialize, Serialize};
use text_size::{TextRange, TextSize};

use crate::ice;

#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct FileId(u32);

impl FileId {
    #[must_use]
    pub const fn new(raw: u32) -> Self {
        Self(raw)
    }

    #[must_use]
    pub const fn raw(self) -> u32 {
        self.0
    }
}

/// 0-based line and UTF-8 byte column within a line.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct LineCol {
    pub line: u32,
    pub col: u32,
}

impl LineCol {
    /// Return 1-based `(line, col)` for human-facing diagnostics.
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
    #[must_use]
    pub fn new(text: &str) -> Self {
        let text_len = TextSize::of(text);
        let mut line_starts = vec![TextSize::from(0)];
        for (idx, byte) in text.bytes().enumerate() {
            if byte == b'\n' {
                let next = u32::try_from(idx + 1).unwrap_or_else(|_| {
                    ice!("source file exceeds u32::MAX bytes");
                });
                line_starts.push(TextSize::from(next));
            }
        }
        Self {
            line_starts,
            text_len,
        }
    }

    #[must_use]
    pub fn line_count(&self) -> usize {
        self.line_starts.len()
    }

    #[must_use]
    pub fn line_start(&self, line: u32) -> Option<TextSize> {
        self.line_starts.get(line as usize).copied()
    }

    /// Half-open byte range `[start, next_line_start_or_eof)` for 0-based `line`.
    #[must_use]
    pub fn line_range(&self, line: u32) -> Option<TextRange> {
        let start = self.line_start(line)?;
        let end = line
            .checked_add(1)
            .and_then(|next| self.line_start(next))
            .unwrap_or(self.text_len);
        Some(TextRange::new(start, end))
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
        let line = u32::try_from(line_idx).unwrap_or_else(|_| {
            ice!("source line count exceeds u32::MAX");
        });
        let col = u32::from(clamped - line_start);
        LineCol { line, col }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SourceFile {
    id: FileId,
    name: String,
    text: String,
    line_index: LineIndex,
}

impl SourceFile {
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

    #[must_use]
    pub const fn id(&self) -> FileId {
        self.id
    }

    #[must_use]
    pub fn name(&self) -> &str {
        &self.name
    }

    #[must_use]
    pub fn text(&self) -> &str {
        &self.text
    }

    #[must_use]
    pub const fn line_index(&self) -> &LineIndex {
        &self.line_index
    }

    /// Return the 0-based line slice without trailing `\n` / `\r\n`, if `line` is valid.
    #[must_use]
    pub fn line_text(&self, line: u32) -> Option<&str> {
        let range = self.line_index.line_range(line)?;
        let raw = self
            .text
            .get(usize::from(range.start())..usize::from(range.end()))?;
        let stripped = raw
            .strip_suffix("\r\n")
            .or_else(|| raw.strip_suffix('\n'))
            .unwrap_or(raw);
        Some(stripped)
    }

    /// Convert a byte column within 0-based `line` to a 0-based Unicode scalar column,
    /// clamping safely to a UTF-8 char boundary.
    #[must_use]
    pub fn utf8_char_col(&self, line: u32, byte_col: u32) -> usize {
        let Some(src_line) = self.line_text(line) else {
            return 0;
        };
        let mut idx = (byte_col as usize).min(src_line.len());
        while idx > 0 && !src_line.is_char_boundary(idx) {
            idx -= 1;
        }
        src_line[..idx].chars().count()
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

        // On "// 日本語", byte 4 lies inside '日' (bytes 3..6) and clamps back to char col 3.
        assert_eq!(src.utf8_char_col(1, 3), 3);
        assert_eq!(src.utf8_char_col(1, 4), 3);
        assert_eq!(src.utf8_char_col(1, 6), 4);
        assert_eq!(src.utf8_char_col(1, 99), 6);

        let line2_start = src.line_index().line_start(2).unwrap();
        assert_eq!(
            src.line_index().line_col(line2_start).to_one_based(),
            (3, 1)
        );
        assert_eq!(src.line_index().line_col(TextSize::from(9999)).line, 2);

        let cr_src = SourceFile::new(FileId::new(1), "cr.yuzu", "a\r\r\nb\r\r\nc\r");
        assert_eq!(cr_src.line_text(0), Some("a\r"));
        assert_eq!(cr_src.line_text(1), Some("b\r"));
        assert_eq!(cr_src.line_text(2), Some("c\r"));
    }
}
