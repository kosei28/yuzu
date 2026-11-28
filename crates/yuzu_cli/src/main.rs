//! `yuzu` CLI entrypoint (`check`, `build`, `run`, `explain`) with multi-file `ariadne` diagnostics.

#![forbid(unsafe_code)]
#![allow(clippy::print_stdout, clippy::print_stderr)]

use std::fmt;
use std::path::PathBuf;
use std::process::{Command, ExitCode};

use ariadne::{Cache, Color, Label, Report, ReportKind, Source};
use clap::{Parser, Subcommand, ValueEnum};
use yuzu_base::{FileId, FxIndexMap, SourceFile, fx_index_map};
use yuzu_diagnostics::{Diagnostic, ErrorCode, LabelStyle, Severity};
use yuzu_driver::{
    ComptimeBudget, build_file, build_file_with_budget, compile_project_entry_with_budget,
};

#[derive(Debug, Parser)]
#[command(name = "yuzu", version, about = "Yuzu programming language compiler")]
struct Cli {
    #[command(subcommand)]
    command: Commands,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, ValueEnum)]
enum MessageFormat {
    Human,
    Json,
}

#[derive(Debug, Subcommand)]
enum Commands {
    /// Type check a Yuzu file (and its imported modules) without emitting JavaScript
    Check {
        file: PathBuf,
        #[arg(long, value_enum, default_value_t = MessageFormat::Human)]
        message_format: MessageFormat,
        #[arg(long)]
        comptime_limit: Option<u64>,
    },
    /// Compile a Yuzu file (and its imported modules) to ES Modules (.mjs)
    Build {
        file: PathBuf,
        #[arg(long, default_value = "dist")]
        out_dir: PathBuf,
        #[arg(long, value_enum, default_value_t = MessageFormat::Human)]
        message_format: MessageFormat,
        #[arg(long)]
        comptime_limit: Option<u64>,
    },
    /// Compile and execute a Yuzu file's exported `main()` via Node.js
    Run { file: PathBuf },
    /// Explain a diagnostic error code (e.g. E0310)
    Explain { code: String },
}

fn main() -> ExitCode {
    let cli = Cli::parse();
    match run_cli(cli) {
        Ok(code) => code,
        Err(err) => {
            eprintln!("error: {err}");
            ExitCode::from(2)
        }
    }
}

fn run_cli(cli: Cli) -> anyhow::Result<ExitCode> {
    match cli.command {
        Commands::Check {
            file,
            message_format,
            comptime_limit,
        } => {
            let budget = comptime_limit
                .map_or_else(ComptimeBudget::default, ComptimeBudget::with_step_limit);
            let res = compile_project_entry_with_budget(&file, false, budget)?;
            render_diagnostics(&res.files, &res.diagnostics, message_format)?;
            Ok(if res.has_errors() {
                ExitCode::from(1)
            } else {
                ExitCode::SUCCESS
            })
        }
        Commands::Build {
            file,
            out_dir,
            message_format,
            comptime_limit,
        } => {
            let budget = comptime_limit
                .map_or_else(ComptimeBudget::default, ComptimeBudget::with_step_limit);
            let (res, out_path) = build_file_with_budget(&file, &out_dir, budget)?;
            render_diagnostics(&res.files, &res.diagnostics, message_format)?;
            if res.has_errors() {
                return Ok(ExitCode::from(1));
            }
            if let Some(path) = out_path
                && message_format == MessageFormat::Human
            {
                println!("Built {}", path.display());
            }
            Ok(ExitCode::SUCCESS)
        }
        Commands::Run { file } => {
            let tmp_dir = std::env::temp_dir().join("yuzu_run_tmp");
            let (res, out_path) = build_file(&file, &tmp_dir)?;
            render_diagnostics(&res.files, &res.diagnostics, MessageFormat::Human)?;
            let Some(mjs_path) = out_path else {
                return Ok(ExitCode::from(1));
            };
            let runner = format!(
                "import * as m from {}; if (typeof m.main === 'function') {{ const r = await m.main(); if (r !== undefined) console.log(r); }}",
                serde_json::to_string(&mjs_path.display().to_string())?
            );
            let status = Command::new("node")
                .args([
                    "--unhandled-rejections=throw",
                    "--input-type=module",
                    "-e",
                    &runner,
                ])
                .status()?;
            Ok(if status.success() {
                ExitCode::SUCCESS
            } else {
                ExitCode::from(1)
            })
        }
        Commands::Explain { code } => {
            if let Some(ec) = ErrorCode::parse(&code) {
                println!("{} ({:?}): {}", ec.as_str(), ec.phase(), ec.title());
                Ok(ExitCode::SUCCESS)
            } else {
                eprintln!("unknown error code `{code}`");
                Ok(ExitCode::from(2))
            }
        }
    }
}

struct MultiFileCache {
    sources: FxIndexMap<FileId, (String, Source<String>)>,
}

impl MultiFileCache {
    fn from_files(files: &[SourceFile]) -> Self {
        let mut sources = fx_index_map();
        for f in files {
            sources.insert(
                f.id(),
                (f.name().to_owned(), Source::from(f.text().to_owned())),
            );
        }
        Self { sources }
    }

    fn text_len(&self, id: FileId) -> usize {
        self.sources.get(&id).map_or(0, |(_, s)| s.len())
    }
}

impl Cache<FileId> for &mut MultiFileCache {
    type Storage = String;

    fn fetch(&mut self, id: &FileId) -> Result<&Source<Self::Storage>, impl fmt::Debug> {
        self.sources
            .get(id)
            .map(|(_, s)| s)
            .ok_or_else(|| format!("unknown FileId({})", id.raw()))
    }

    fn display<'a>(&self, id: &'a FileId) -> Option<impl fmt::Display + 'a> {
        self.sources.get(id).map(|(name, _)| name.clone())
    }
}

fn render_diagnostics(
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
                        (s.file, usize::from(s.range.start()))
                    });
                let mut builder = Report::build(kind, (prim_file, offset..offset))
                    .with_code(diag.code.as_str())
                    .with_message(&diag.message);
                for lbl in &diag.labels {
                    let max_len = cache.text_len(lbl.span.file);
                    let start = usize::from(lbl.span.range.start()).min(max_len);
                    let end = usize::from(lbl.span.range.end())
                        .max(start + 1)
                        .min(max_len.max(start));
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
