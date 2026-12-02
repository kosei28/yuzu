//! Zero-copy multi-file `ariadne` diagnostic renderer and JSON diagnostic formatter.

use std::fmt;

use ariadne::{Cache, Color, Config, IndexType, Label, Report, ReportKind, Source};
use clap::ValueEnum;
use yuzu_base::{FileId, FxIndexMap, SourceFile, fx_index_map};
use yuzu_diagnostics::{Diagnostic, LabelStyle, Severity};

#[derive(Copy, Clone, Debug, PartialEq, Eq, ValueEnum)]
pub(crate) enum MessageFormat {
    Human,
    Json,
}

struct MultiFileCache<'src> {
    sources: FxIndexMap<FileId, (&'src str, Source<&'src str>, &'src str)>,
}

impl<'src> MultiFileCache<'src> {
    fn from_files(files: &'src [SourceFile]) -> Self {
        let mut sources = fx_index_map();
        for f in files {
            let text = f.text();
            sources.insert(f.id(), (f.name(), Source::from(text), text));
        }
        Self { sources }
    }

    fn clamp_byte_offset(&self, id: FileId, raw: usize) -> usize {
        let Some((_, _, text)) = self.sources.get(&id) else {
            return 0;
        };
        let mut idx = raw.min(text.len());
        while idx > 0 && !text.is_char_boundary(idx) {
            idx -= 1;
        }
        idx
    }

    fn clamp_byte_span(&self, id: FileId, raw_start: usize, raw_end: usize) -> (usize, usize) {
        let Some((_, _, text)) = self.sources.get(&id) else {
            return (0, 0);
        };
        let len = text.len();
        let start = self.clamp_byte_offset(id, raw_start);
        let mut end = raw_end.min(len).max(start);
        while end < len && !text.is_char_boundary(end) {
            end += 1;
        }
        if end == start
            && start < len
            && let Some(ch) = text[start..].chars().next()
        {
            end = start + ch.len_utf8();
        }
        (start, end)
    }
}

impl<'src> Cache<FileId> for &mut MultiFileCache<'src> {
    type Storage = &'src str;

    fn fetch(&mut self, id: &FileId) -> Result<&Source<Self::Storage>, impl fmt::Debug> {
        self.sources
            .get(id)
            .map(|(_, s, _)| s)
            .ok_or_else(|| format!("unknown FileId({})", id.raw()))
    }

    fn display<'a>(&self, id: &'a FileId) -> Option<impl fmt::Display + 'a> {
        self.sources.get(id).map(|(name, _, _)| (*name).to_owned())
    }
}

pub(crate) fn render_diagnostics(
    files: &[SourceFile],
    diagnostics: &[Diagnostic],
    format: MessageFormat,
) -> anyhow::Result<()> {
    match format {
        MessageFormat::Json => {
            println!("{}", serde_json::to_string_pretty(diagnostics)?);
            Ok(())
        }
        MessageFormat::Human => {
            let mut cache = MultiFileCache::from_files(files);
            let fallback_file = files.first().map_or(FileId::new(0), SourceFile::id);
            for diag in diagnostics {
                let kind = match diag.severity {
                    Severity::Error => ReportKind::Error,
                    Severity::Warning => ReportKind::Warning,
                    Severity::Note => ReportKind::Advice,
                };
                let (prim_file, offset) =
                    diag.primary_span().map_or((fallback_file, 0usize), |s| {
                        (
                            s.file,
                            cache.clamp_byte_offset(s.file, usize::from(s.range.start())),
                        )
                    });
                let mut builder = Report::build(kind, (prim_file, offset..offset))
                    .with_config(Config::default().with_index_type(IndexType::Byte))
                    .with_code(diag.code.as_str())
                    .with_message(&diag.message);
                for lbl in &diag.labels {
                    let (start, end) = cache.clamp_byte_span(
                        lbl.span.file,
                        usize::from(lbl.span.range.start()),
                        usize::from(lbl.span.range.end()),
                    );
                    let color = match lbl.style {
                        LabelStyle::Primary => Color::Red,
                        LabelStyle::Secondary => Color::Blue,
                    };
                    builder = builder.with_label(
                        Label::new((lbl.span.file, start..end))
                            .with_message(&lbl.message)
                            .with_color(color),
                    );
                }
                for note in &diag.notes {
                    builder = builder.with_note(note);
                }
                let _ = builder.finish().eprint(&mut cache);
            }
            Ok(())
        }
    }
}
