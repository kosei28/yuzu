//! `yuzu` CLI entrypoint (`check`, `build`, `run`, `explain`) with multi-file `ariadne` diagnostics.

#![forbid(unsafe_code)]
#![allow(clippy::print_stdout, clippy::print_stderr)]

mod render;

use std::path::PathBuf;
use std::process::{Command, ExitCode};
use std::time::{SystemTime, UNIX_EPOCH};

use anyhow::Context as _;
use clap::{Parser, Subcommand};
use yuzu_diagnostics::ErrorCode;
use yuzu_driver::{ComptimeBudget, build_file_with_budget, compile_project_entry_with_budget};

use crate::render::{MessageFormat, render_diagnostics};

#[derive(Debug, Parser)]
#[command(name = "yuzu", version, about = "Yuzu programming language compiler")]
struct Cli {
    #[command(subcommand)]
    command: Commands,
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
        #[arg(long)]
        out_dir: Option<PathBuf>,
        #[arg(long, value_enum, default_value_t = MessageFormat::Human)]
        message_format: MessageFormat,
        #[arg(long)]
        comptime_limit: Option<u64>,
    },
    /// Compile and execute a Yuzu file's exported `main()` via Node.js
    Run {
        file: PathBuf,
        #[arg(long)]
        comptime_limit: Option<u64>,
    },
    /// Explain a diagnostic error code (e.g. E0310)
    Explain { code: String },
}

fn budget_from_limit(limit: Option<u64>) -> ComptimeBudget {
    limit.map_or_else(ComptimeBudget::default, ComptimeBudget::with_step_limit)
}

fn main() -> ExitCode {
    let cli = Cli::parse();
    match run_cli(cli) {
        Ok(code) => code,
        Err(err) => {
            eprintln!("error: {err:#}");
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
            let res =
                compile_project_entry_with_budget(&file, false, budget_from_limit(comptime_limit))?;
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
            let (res, out_path) = build_file_with_budget(
                &file,
                out_dir.as_deref(),
                budget_from_limit(comptime_limit),
            )?;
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
        Commands::Run {
            file,
            comptime_limit,
        } => {
            let nanos = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .map_or(0, |d| d.as_nanos());
            let tmp_dir =
                std::env::temp_dir().join(format!("yuzu_run_{}_{}", std::process::id(), nanos));
            let _cleanup = TempDirGuard(tmp_dir.clone());
            let (res, out_path) =
                build_file_with_budget(&file, Some(&tmp_dir), budget_from_limit(comptime_limit))?;
            render_diagnostics(&res.files, &res.diagnostics, MessageFormat::Human)?;
            let Some(mjs_path) = out_path else {
                return Ok(ExitCode::from(1));
            };
            let runner = format!(
                "import {{ pathToFileURL }} from 'node:url'; const m = await import(pathToFileURL({}).href); if (typeof m.main === 'function') {{ const r = await m.main(); if (r !== undefined) console.log(r); }}",
                serde_json::to_string(&mjs_path.to_string_lossy())?
            );
            let status = Command::new("node")
                .args([
                    "--unhandled-rejections=throw",
                    "--input-type=module",
                    "-e",
                    &runner,
                ])
                .status()
                .context("failed to spawn `node` (ensure Node.js >= 20 is installed on PATH)")?;
            if status.success() {
                Ok(ExitCode::SUCCESS)
            } else {
                let code = status
                    .code()
                    .and_then(|c| u8::try_from(c).ok())
                    .filter(|&c| c != 0)
                    .unwrap_or(1);
                Ok(ExitCode::from(code))
            }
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

struct TempDirGuard(PathBuf);

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}
