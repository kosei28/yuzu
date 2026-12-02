use std::fs;
use std::path::PathBuf;
use std::process::Command;

struct TestDir(PathBuf);

impl TestDir {
    fn new(tag: &str) -> Result<Self, Box<dyn std::error::Error>> {
        let path = std::env::temp_dir().join(format!("yuzu cli {tag} {}", std::process::id()));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(path.join("src"))?;
        Ok(Self(path))
    }
}

impl Drop for TestDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn cli_handles_utf8_diagnostics_manifest_out_dir_and_run_with_relative_extern()
-> Result<(), Box<dyn std::error::Error>> {
    let bin = env!("CARGO_BIN_EXE_yuzu");
    let root = TestDir::new("core")?;

    // Multibyte UTF-8 diagnostics must render accurately without panicking or offset shift.
    let utf8_file = root.0.join("src/utf8_err.yuzu");
    fs::write(
        &utf8_file,
        "// 日本語コメント 😀\npub fn bad() -> Int {\n  let s = \"あいうえお\";\n  s\n}\n",
    )?;
    let check_out = Command::new(bin).args(["check"]).arg(&utf8_file).output()?;
    assert!(!check_out.status.success());
    let stderr = String::from_utf8_lossy(&check_out.stderr);
    assert!(
        stderr.contains("E0300"),
        "expected E0300 diagnostic in stderr, got:\n{stderr}"
    );
    assert!(
        stderr.contains("s"),
        "expected accurate UTF-8 snippet in stderr, got:\n{stderr}"
    );

    // `yuzu build` without `--out-dir` honors `yuzu.json`'s `outDir`.
    fs::write(
        root.0.join("yuzu.json"),
        r#"{ "name": "cli_demo", "version": "0.1.0", "outDir": "custom_out" }"#,
    )?;
    fs::write(
        root.0.join("src/helper.mjs"),
        "export function doubleIt(n) { return n * 2; }\nexport function printInt(n) { console.log(n); }\n",
    )?;
    let entry = root.0.join("src/main.yuzu");
    fs::write(
        &entry,
        r#"
from "./helper.mjs" extern {
  fn doubleIt(n: Int) -> Int;
  fn printInt(n: Int) -> Unit;
}

pub fn main() -> Int {
  doubleIt(21)
}

printInt(main());
"#,
    )?;

    let build_out = Command::new(bin)
        .current_dir(&root.0)
        .args(["build"])
        .arg(&entry)
        .output()?;
    assert!(
        build_out.status.success(),
        "yuzu build failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&build_out.stdout),
        String::from_utf8_lossy(&build_out.stderr)
    );
    assert!(
        root.0.join("custom_out/main.mjs").is_file(),
        "expected output in custom_out/main.mjs per yuzu.json outDir"
    );
    assert!(
        root.0.join("custom_out/helper.mjs").is_file(),
        "expected relative extern helper.mjs copied into custom_out/"
    );
    assert!(
        !root.0.join("dist/main.mjs").exists(),
        "must not write to default dist/ when yuzu.json specifies custom_out"
    );

    // `yuzu run` handles paths containing spaces and resolves relative `./helper.mjs` externs.
    let run_out = Command::new(bin).args(["run"]).arg(&entry).output()?;
    assert!(
        run_out.status.success(),
        "yuzu run failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&run_out.stdout),
        String::from_utf8_lossy(&run_out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run_out.stdout).trim(), "42");
    Ok(())
}

#[test]
fn cli_supports_json_diagnostics_explain_comptime_limit_and_exit_code_propagation()
-> Result<(), Box<dyn std::error::Error>> {
    let bin = env!("CARGO_BIN_EXE_yuzu");
    let root = TestDir::new("flags")?;

    // `--message-format json` emits machine-readable JSON diagnostics.
    let bad_file = root.0.join("src/bad.yuzu");
    fs::write(&bad_file, "pub fn bad() -> Int { \"nope\" }\n")?;
    let json_out = Command::new(bin)
        .args(["check", "--message-format", "json"])
        .arg(&bad_file)
        .output()?;
    assert_eq!(json_out.status.code(), Some(1));
    let parsed: serde_json::Value = serde_json::from_slice(&json_out.stdout)?;
    let arr = parsed.as_array().expect("JSON diagnostic array");
    assert!(!arr.is_empty());
    assert_eq!(arr[0]["code"], "E0300");

    // `explain` prints known error codes and exits 2 on unknown codes.
    let explain_ok = Command::new(bin).args(["explain", "E0300"]).output()?;
    assert!(explain_ok.status.success());
    assert!(
        String::from_utf8_lossy(&explain_ok.stdout).contains("E0300"),
        "expected E0300 explanation"
    );
    let explain_bad = Command::new(bin).args(["explain", "E9999"]).output()?;
    assert_eq!(explain_bad.status.code(), Some(2));

    // `--comptime-limit` caps fuel for both `check` and `run`.
    fs::write(
        root.0.join("src/print_helper.mjs"),
        "export function printInt(n) { console.log(n); }\n",
    )?;
    let loop_file = root.0.join("src/loop_ctfe.yuzu");
    fs::write(
        &loop_file,
        r#"
from "./print_helper.mjs" extern {
  fn printInt(n: Int) -> Unit;
}

comptime fn sumUp(n: Int) -> Int {
  let mut i = 0;
  let mut acc = 0;
  while i < n {
    acc = acc + i;
    i = i + 1;
  }
  acc
}

pub const V: Int = sumUp(100);
printInt(V);
"#,
    )?;
    let low_limit = Command::new(bin)
        .args(["run", "--comptime-limit", "10"])
        .arg(&loop_file)
        .output()?;
    assert_eq!(low_limit.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&low_limit.stderr).contains("E0501"),
        "expected E0501 fuel limit exceeded, got:\n{}",
        String::from_utf8_lossy(&low_limit.stderr)
    );
    let ok_limit = Command::new(bin)
        .args(["run", "--comptime-limit", "50000"])
        .arg(&loop_file)
        .output()?;
    assert!(
        ok_limit.status.success(),
        "expected run with sufficient --comptime-limit to succeed:\n{}",
        String::from_utf8_lossy(&ok_limit.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&ok_limit.stdout).trim(), "4950");

    // `yuzu run` propagates non-zero Node.js process exit codes.
    fs::write(
        root.0.join("src/exit_helper.mjs"),
        "export function exitWith(code) { process.exit(code); }\n",
    )?;
    let exit_file = root.0.join("src/exit_main.yuzu");
    fs::write(
        &exit_file,
        r#"
from "./exit_helper.mjs" extern {
  fn exitWith(code: Int) -> Unit;
}

fn runExit() -> Unit {
  exitWith(42);
}

runExit();
"#,
    )?;
    let exit_out = Command::new(bin).args(["run"]).arg(&exit_file).output()?;
    assert_eq!(
        exit_out.status.code(),
        Some(42),
        "expected Node exit code 42 to propagate, got: {:?}",
        exit_out.status.code()
    );

    // `yuzu run` places its temporary build directory under the project root so Node.js resolves
    // local `node_modules` for `npm:*` imports, and cleans the temp directory up on exit.
    fs::create_dir_all(root.0.join("node_modules/demo-pkg"))?;
    fs::write(
        root.0.join("node_modules/demo-pkg/package.json"),
        r#"{ "name": "demo-pkg", "version": "1.0.0", "type": "module", "main": "./index.mjs" }"#,
    )?;
    fs::write(
        root.0.join("node_modules/demo-pkg/index.mjs"),
        "export function greet(name) { return `hello:${name}`; }\n",
    )?;
    fs::write(
        root.0.join("src/print_str.mjs"),
        "export function printStr(s) { console.log(s); }\n",
    )?;
    let npm_file = root.0.join("src/npm_main.yuzu");
    fs::write(
        &npm_file,
        r#"
from "npm:demo-pkg" extern {
  fn greet(name: String) -> String;
}
from "./print_str.mjs" extern {
  fn printStr(s: String) -> Unit;
}

printStr(greet("yuzu"));
"#,
    )?;
    let npm_out = Command::new(bin).args(["run"]).arg(&npm_file).output()?;
    assert!(
        npm_out.status.success(),
        "expected `yuzu run` to resolve local node_modules package, stderr:\n{}",
        String::from_utf8_lossy(&npm_out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&npm_out.stdout).trim(),
        "hello:yuzu"
    );
    let leftover_tmp = fs::read_dir(&root.0)?
        .filter_map(Result::ok)
        .any(|e| e.file_name().to_string_lossy().starts_with(".yuzu-run-"));
    assert!(
        !leftover_tmp,
        "`yuzu run` must clean up its temporary directory after execution"
    );
    Ok(())
}
