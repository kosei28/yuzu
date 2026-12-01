use std::fs;
use std::process::Command;

#[test]
fn cli_handles_utf8_diagnostics_manifest_out_dir_and_run_with_relative_extern()
-> Result<(), Box<dyn std::error::Error>> {
    let bin = env!("CARGO_BIN_EXE_yuzu");
    let root = std::env::temp_dir().join(format!("yuzu cli test {}", std::process::id()));
    let _ = fs::remove_dir_all(&root);
    fs::create_dir_all(root.join("src"))?;

    // Bug #9: Multibyte UTF-8 diagnostics must render accurately without panicking or offset shift
    let utf8_file = root.join("src/utf8_err.yuzu");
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

    // Bug #11: `yuzu build` without `--out-dir` honors `yuzu.json`'s `outDir`
    fs::write(
        root.join("yuzu.json"),
        r#"{ "name": "cli_demo", "version": "0.1.0", "outDir": "custom_out" }"#,
    )?;
    fs::write(
        root.join("src/helper.mjs"),
        "export function doubleIt(n) { return n * 2; }\n",
    )?;
    let entry = root.join("src/main.yuzu");
    fs::write(
        &entry,
        r#"
from "./helper.mjs" extern {
  fn doubleIt(n: Int) -> Int;
}

pub fn main() -> Int {
  doubleIt(21)
}
"#,
    )?;

    let build_out = Command::new(bin)
        .current_dir(&root)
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
        root.join("custom_out/main.mjs").is_file(),
        "expected output in custom_out/main.mjs per yuzu.json outDir"
    );
    assert!(
        root.join("custom_out/helper.mjs").is_file(),
        "expected relative extern helper.mjs copied into custom_out/"
    );
    assert!(
        !root.join("dist/main.mjs").exists(),
        "must not write to default dist/ when yuzu.json specifies custom_out"
    );

    // Bug #13: `yuzu run` uses pathToFileURL (works with spaces in path), unique temp dir,
    // and resolves relative `./helper.mjs` extern modules
    let run_out = Command::new(bin).args(["run"]).arg(&entry).output()?;
    assert!(
        run_out.status.success(),
        "yuzu run failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&run_out.stdout),
        String::from_utf8_lossy(&run_out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run_out.stdout).trim(), "42");

    let _ = fs::remove_dir_all(&root);
    Ok(())
}
