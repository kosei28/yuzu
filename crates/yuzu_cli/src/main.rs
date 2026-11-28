//! `yuzu` CLI entrypoint (`check`, `build`, `run`, `explain`) with `ariadne` diagnostics.

#![forbid(unsafe_code)]
#![allow(clippy::print_stdout, clippy::print_stderr)]

use std::path::PathBuf;
use std::process::{Command, ExitCode};

use ariadne::{Color, Label, Report, ReportKind, Source};
use clap::{Parser, Subcommand, ValueEnum};
use yuzu_base::SourceFile;
use yuzu_diagnostics::{Diagnostic, ErrorCode, LabelStyle, Severity};
use yuzu_driver::{build_file, compile_source};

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
    /// Type check a Yuzu file without emitting JavaScript
    Check {
        file: PathBuf,
        #[arg(long, value_enum, default_value_t = MessageFormat::Human)]
        message_format: MessageFormat,
    },
    /// Compile a Yuzu file to ES Module (.mjs)
    Build {
        file: PathBuf,
        #[arg(long, default_value = "dist")]
        out_dir: PathBuf,
        #[arg(long, value_enum, default_value_t = MessageFormat::Human)]
        message_format: MessageFormat,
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
        } => {
            let source = std::fs::read_to_string(&file)?;
            let res = compile_source(file.display().to_string(), source, false);
            render_diagnostics(&res.file, &res.diagnostics, message_format)?;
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
        } => {
            let (res, out_path) = build_file(&file, &out_dir)?;
            render_diagnostics(&res.file, &res.diagnostics, message_format)?;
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
            render_diagnostics(&res.file, &res.diagnostics, MessageFormat::Human)?;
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

fn render_diagnostics(
    file: &SourceFile,
    diagnostics: &[Diagnostic],
    format: MessageFormat,
) -> anyhow::Result<()> {
    match format {
        MessageFormat::Json => {
            println!("{}", serde_json::to_string_pretty(diagnostics)?);
            Ok(())
        }
        MessageFormat::Human => {
            let file_name = file.name().to_owned();
            for diag in diagnostics {
                let kind = match diag.severity {
                    Severity::Error => ReportKind::Error,
                    Severity::Warning => ReportKind::Warning,
                    Severity::Note => ReportKind::Advice,
                };
                let offset = diag
                    .primary_span()
                    .map_or(0usize, |s| usize::from(s.range.start()));
                let mut builder = Report::build(kind, (file_name.clone(), offset..offset))
                    .with_code(diag.code.as_str())
                    .with_message(&diag.message);
                for lbl in &diag.labels {
                    let start = usize::from(lbl.span.range.start());
                    let end = usize::from(lbl.span.range.end())
                        .max(start + 1)
                        .min(file.text().len().max(start));
                    let color = match lbl.style {
                        LabelStyle::Primary => Color::Red,
                        LabelStyle::Secondary => Color::Blue,
                    };
                    builder = builder.with_label(
                        Label::new((file_name.clone(), start..end))
                            .with_message(&lbl.message)
                            .with_color(color),
                    );
                }
                for note in &diag.notes {
                    builder = builder.with_note(note);
                }
                let _ = builder
                    .finish()
                    .eprint((file_name.clone(), Source::from(file.text())));
            }
            Ok(())
        }
    }
}
