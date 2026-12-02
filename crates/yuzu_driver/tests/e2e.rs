//! End-to-end tests compiling `.yuzu` -> `.mjs` and executing on real Node.js ESM.

use std::fs;
use std::process::Command;

use yuzu_driver::build_file;

fn run_yuzu_e2e(
    test_name: &str,
    source: &str,
) -> Result<serde_json::Value, Box<dyn std::error::Error>> {
    let tmp = std::env::temp_dir().join("yuzu_e2e_tests").join(format!(
        "{}_{}",
        std::process::id(),
        test_name
    ));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp)?;

    let src_path = tmp.join(format!("{test_name}.yuzu"));
    let out_dir = tmp.join("dist");
    fs::write(&src_path, source)?;

    let (result, mjs_path) = build_file(&src_path, &out_dir)?;
    assert!(
        !result.has_errors(),
        "unexpected compile errors in `{test_name}`: {:?}",
        result.diagnostics
    );
    let mjs_path = mjs_path.ok_or("missing emitted .mjs path")?;

    let runner = format!(
        "import * as m from {}; const res = await m.main(); console.log(JSON.stringify(res));",
        serde_json::to_string(&mjs_path.display().to_string())?
    );
    let output = Command::new("node")
        .args([
            "--unhandled-rejections=throw",
            "--input-type=module",
            "-e",
            &runner,
        ])
        .output()?;

    assert!(
        output.status.success(),
        "node failed for `{test_name}`:\nstdout: {}\nstderr: {}\njs:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
        fs::read_to_string(&mjs_path).unwrap_or_default()
    );

    let stdout = String::from_utf8_lossy(&output.stdout);
    let parsed: serde_json::Value = serde_json::from_str(stdout.trim())?;
    let _ = fs::remove_dir_all(&tmp);
    Ok(parsed)
}

#[test]
fn e2e_core_language_features_execute_on_nodejs() -> Result<(), Box<dyn std::error::Error>> {
    let src = r#"
const BASE: Int = 10;

pub mod Calc {
  fn helper(x: Int) -> Int {
    x + BASE
  }

  pub fn scale(x: Int, factor: Int) -> Int {
    helper(x) * factor
  }
}

fn apply(v: Int, f: (Int) -> Int) -> Int {
  f(v)
}

pub fn main() -> {
  piped: Int,
  sum: Int,
  label: String,
  eqRecord: Bool,
  neqArray: Bool,
  concatArrLen: Int,
  strContains: Bool,
  jsReservedOk: Int,
  shadowOk: Int,
} {
  let piped = 5 |> apply((n) => n + 2) |> Calc::scale(3);

  let mut sum = 0;
  for x in [1, 2, 3, 4, 5] {
    sum = sum + x;
  }

  let mut countdown = 3;
  while countdown > 0 {
    countdown = countdown - 1;
    sum = sum + 1;
  }

  let label = if sum > 15 {
    "hi" ++ "_" ++ "yuzu"
  } else {
    "small"
  };

  let r1 = { a: 1, b: "ok" };
  let r2 = { ...r1, a: 2 };
  let eqRecord = r2 == { a: 2, b: "ok" };
  let neqArray = [1, 2] != [1, 3];
  let merged = [1, 2] ++ [3, 4, 5];
  let concatArrLen = Array::len(merged);
  let strContains = String::contains("hello@yuzu.dev", "@");

  // JS reserved words (`super`, `class`, `default`) must be hygienically escaped
  let super = 20;
  let class = 22;
  let jsReservedOk = super + class;

  // Local variable shadowing must not collide in JS `const`
  let x = 1;
  let x = x + 10;
  let x = x * 2;
  let shadowOk = x;

  {
    piped,
    sum,
    label,
    eqRecord,
    neqArray,
    concatArrLen,
    strContains,
    jsReservedOk,
    shadowOk,
  }
}
"#;

    let res = run_yuzu_e2e("core_features", src)?;
    assert_eq!(res["piped"], 51);
    assert_eq!(res["sum"], 18);
    assert_eq!(res["label"], "hi_yuzu");
    assert_eq!(res["eqRecord"], true);
    assert_eq!(res["neqArray"], true);
    assert_eq!(res["concatArrLen"], 5);
    assert_eq!(res["strContains"], true);
    assert_eq!(res["jsReservedOk"], 42);
    assert_eq!(res["shadowOk"], 22);
    Ok(())
}

#[test]
fn e2e_int_div_and_rem_avoid_nan_on_zero() -> Result<(), Box<dyn std::error::Error>> {
    let src = r#"
pub fn main() -> {
  divOk: Option<Int>,
  divZero: Option<Int>,
  remOk: Option<Int>,
  remZero: Option<Int>,
  arrOk: Option<Int>,
  arrOob: Option<Int>,
} {
  {
    divOk: Int::div(17, 5),
    divZero: Int::div(17, 0),
    remOk: Int::rem(17, 5),
    remZero: Int::rem(17, 0),
    arrOk: Array::get([10, 20, 30], 1),
    arrOob: Array::get([10, 20, 30], 9),
  }
}
"#;
    let res = run_yuzu_e2e("safe_ops", src)?;
    assert_eq!(
        res["divOk"],
        serde_json::json!({ "type": "Some", "value": 3 })
    );
    assert_eq!(res["divZero"], serde_json::json!({ "type": "None" }));
    assert_eq!(
        res["remOk"],
        serde_json::json!({ "type": "Some", "value": 2 })
    );
    assert_eq!(res["remZero"], serde_json::json!({ "type": "None" }));
    assert_eq!(
        res["arrOk"],
        serde_json::json!({ "type": "Some", "value": 20 })
    );
    assert_eq!(res["arrOob"], serde_json::json!({ "type": "None" }));
    Ok(())
}

#[test]
fn e2e_reviewer_regressions_execute_cleanly_on_nodejs() -> Result<(), Box<dyn std::error::Error>> {
    let src = r#"
type OutInt = AliasInt;
type AliasInt = Int;

const BASE: OutInt = 10;

fn foo(n: Int) -> Int {
  n * 3
}

mod internal {
  pub fn doubleIt(x: Int) -> Int {
    x * 2
  }
}

pub use internal::{doubleIt as exportedDouble};

fn earlyRet(x: Int) -> Int {
  if (x < 0) {
    return -1;
  }
  x * 2
}

pub fn main() -> {
  parenIf: Int,
  parenWhile: Int,
  localConst: Int,
  shortCircuit: Int,
  shadowBase: Int,
  noTdz: Int,
  doubleNeg: Int,
  earlyNeg: Int,
  reexported: Int,
} {
  // Parenthesized control-flow headers
  let parenIf = if (BASE > 5) { 100 } else { 0 };
  let mut w = 0;
  while (w < 3) {
    w = w + 1;
  }
  let parenWhile = w;

  // Local const statement
  const LOCAL_K: Int = 7;
  let localConst = LOCAL_K + 1;

  // Short-circuit `&&` and `||` with side-effecting block RHS
  let mut sideEffect = 0;
  let _a = false && {
    sideEffect = sideEffect + 1;
    true
  };
  let _b = true || {
    sideEffect = sideEffect + 10;
    false
  };
  let shortCircuit = sideEffect;

  // Shadowing top-level const/fn inside flattened block must not capture or TDZ
  let shadowBase = {
    let BASE = 99;
    BASE
  } + BASE;

  let firstCall = foo(4);
  let foo = 5;
  let noTdz = firstCall + foo;

  // `-(-1)` must not emit `--1`, and statement-position record must be parenthesized
  let doubleNeg = -(-1) + -(-4);
  { a: 1, b: 2 };

  let earlyNeg = earlyRet(-5);
  let reexported = exportedDouble(21);

  {
    parenIf,
    parenWhile,
    localConst,
    shortCircuit,
    shadowBase,
    noTdz,
    doubleNeg,
    earlyNeg,
    reexported,
  }
}
"#;

    let res = run_yuzu_e2e("reviewer_regressions", src)?;
    assert_eq!(res["parenIf"], 100);
    assert_eq!(res["parenWhile"], 3);
    assert_eq!(res["localConst"], 8);
    assert_eq!(res["shortCircuit"], 0);
    assert_eq!(res["shadowBase"], 109);
    assert_eq!(res["noTdz"], 17);
    assert_eq!(res["doubleNeg"], 5);
    assert_eq!(res["earlyNeg"], -1);
    assert_eq!(res["reexported"], 42);
    Ok(())
}

#[test]
fn e2e_rows_variants_match_opaque_recursive_execute_on_nodejs()
-> Result<(), Box<dyn std::error::Error>> {
    let src = r#"
pub type JsonValue = [
  | #Null
  | #Bool(Bool)
  | #Num(Float)
  | #Str(String)
  | #Arr(Array<JsonValue>)
  | #Obj(Dict<String, JsonValue>)
];

fn attachAudit<..R>(rec: { ..R }, now: Int) -> { updatedAt: Int, ..R } {
  { ...rec, updatedAt: now }
}

fn unwrapOrSkip<T, ..Rest>(state: [#Idle | #Ready(T) | ..Rest]) -> Option<[..Rest]> {
  match state {
    #Idle     => #None,
    #Ready(_) => #None,
    other     => #Some(other),
  }
}

pub mod Email {
  pub opaque type T = String;

  pub fn make(raw: String) -> T {
    raw
  }

  pub fn toStr(e: T) -> String {
    e
  }

  pub fn eq(a: T, b: T) -> Bool {
    a == b
  }
}

pub fn default() -> Int {
  77
}

fn classify(resp: [#Ok({ name: String, score: Int }) | #Err([#NotFound | #Forbidden]) | #Pending]) -> String {
  match resp {
    #Ok({ name, .. }) if name != "" => "Hello, " ++ name,
    #Ok(_)                          => "Hello, anonymous",
    #Err(#NotFound | #Forbidden)    => "Access denied",
    #Pending                        => "Waiting",
  }
}

fn findFirstBreak(xs: Array<[#Stop | #Skip | #Keep(Int)]>) -> Int {
  let mut sum = 0;
  for item in xs {
    match item {
      #Stop    => { break; }
      #Skip    => (),
      #Keep(n) => { sum = sum + n; }
    }
  }
  sum
}

pub fn main() -> {
  auditSum: Int,
  narrowed: String,
  greetNamed: String,
  greetAnon: String,
  denied: String,
  waiting: String,
  loopBreakSum: Int,
  emailSame: Bool,
  jsonEq: Bool,
  unitPayloadHasValue: Bool,
  zeroArgHasNoValue: Bool,
  reservedExport: Int,
} {
  let r = attachAudit({ id: 10 }, 32);
  let auditSum = r.id + r.updatedAt;

  let rem: Option<[#Failed(String)]> = unwrapOrSkip(#Failed("timeout"));
  let narrowed = match rem {
    #Some(#Failed(msg)) => msg,
    #None               => "none",
  };

  let greetNamed = classify(#Ok({ name: "Yuzu", score: 10 }));
  let greetAnon = classify(#Ok({ name: "", score: 0 }));
  let denied = classify(#Err(#Forbidden));
  let waiting = classify(#Pending);
  let loopBreakSum = findFirstBreak([#Keep(3), #Skip, #Keep(4), #Stop, #Keep(100)]);

  let e1 = Email::make("a@b.dev");
  let e2 = Email::make("a@b.dev");
  let emailSame = Email::eq(e1, e2);

  let j1: JsonValue = #Arr([#Null, #Str("ok"), #Bool(true)]);
  let j2: JsonValue = #Arr([#Null, #Str("ok"), #Bool(true)]);
  let jsonEq = j1 == j2;

  let unitTag: [#UnitTag(Unit)] = #UnitTag(());
  let zeroTag: [#ZeroTag] = #ZeroTag;
  let unitPayloadHasValue = match unitTag {
    #UnitTag(()) => true,
  };
  let zeroArgHasNoValue = match zeroTag {
    #ZeroTag => true,
  };

  let reservedExport = default();

  {
    auditSum,
    narrowed,
    greetNamed,
    greetAnon,
    denied,
    waiting,
    loopBreakSum,
    emailSame,
    jsonEq,
    unitPayloadHasValue,
    zeroArgHasNoValue,
    reservedExport,
  }
}
"#;

    let res = run_yuzu_e2e("m2_rows_variants_opaque", src)?;
    assert_eq!(res["auditSum"], 42);
    assert_eq!(res["narrowed"], "timeout");
    assert_eq!(res["greetNamed"], "Hello, Yuzu");
    assert_eq!(res["greetAnon"], "Hello, anonymous");
    assert_eq!(res["denied"], "Access denied");
    assert_eq!(res["waiting"], "Waiting");
    assert_eq!(res["loopBreakSum"], 7);
    assert_eq!(res["emailSame"], true);
    assert_eq!(res["jsonEq"], true);
    assert_eq!(res["unitPayloadHasValue"], true);
    assert_eq!(res["zeroArgHasNoValue"], true);
    assert_eq!(res["reservedExport"], 77);
    Ok(())
}

#[test]
fn e2e_multifile_project_opaque_boundary_and_cycle_detection()
-> Result<(), Box<dyn std::error::Error>> {
    let manifest_dir = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let projects_root = manifest_dir.join("../../tests/projects");

    // 1. Build and execute multi-file `opaque_boundary` project on Node.js
    let entry = projects_root.join("opaque_boundary/src/main.yuzu");
    let out_dir = std::env::temp_dir()
        .join("yuzu_e2e_tests")
        .join(format!("{}_opaque_proj", std::process::id()));
    let _ = fs::remove_dir_all(&out_dir);

    let (res, mjs_path) = build_file(&entry, &out_dir)?;
    assert!(
        !res.has_errors(),
        "unexpected errors in opaque_boundary/main.yuzu: {:?}",
        res.diagnostics
    );
    let mjs_path = mjs_path.ok_or("missing entry .mjs")?;

    let runner = format!(
        "import * as m from {}; const res = await m.main(); console.log(JSON.stringify(res));",
        serde_json::to_string(&mjs_path.display().to_string())?
    );
    let output = Command::new("node")
        .args([
            "--unhandled-rejections=throw",
            "--input-type=module",
            "-e",
            &runner,
        ])
        .output()?;
    assert!(
        output.status.success(),
        "node failed for opaque_boundary:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let val: serde_json::Value =
        serde_json::from_str(String::from_utf8_lossy(&output.stdout).trim())?;
    assert_eq!(val["ok"], "alice@yuzu.dev");
    assert_eq!(val["missing"], true);
    assert_eq!(val["sub"], "bob@yuzu.dev");
    let _ = fs::remove_dir_all(&out_dir);

    // 2. Verify cross-file opaque violation fails with E0320
    let bad_entry = projects_root.join("opaque_boundary/src/bad.yuzu");
    let bad_res = yuzu_driver::compile_project_entry(&bad_entry, false)?;
    assert!(
        bad_res
            .diagnostics
            .iter()
            .any(|d| d.code == yuzu_diagnostics::ErrorCode::E0320),
        "expected E0320, got {:?}",
        bad_res.diagnostics
    );

    // 3. Verify circular file import fails with E0201
    let cycle_entry = projects_root.join("cycle_error/src/a.yuzu");
    let cycle_res = yuzu_driver::compile_project_entry(&cycle_entry, false)?;
    assert!(
        cycle_res
            .diagnostics
            .iter()
            .any(|d| d.code == yuzu_diagnostics::ErrorCode::E0201),
        "expected E0201, got {:?}",
        cycle_res.diagnostics
    );
    Ok(())
}

#[test]
fn e2e_m2_reviewer_codegen_and_recursive_regressions_execute_on_nodejs()
-> Result<(), Box<dyn std::error::Error>> {
    let src = r#"
pub type List<T> = [#Nil | #Cons((T, List<T>))];

fn twoMatches(x: Int, y: Int) -> Int {
  let a = match x { v => v + 1 };
  let b = match y { v => v + 2 };
  a + b
}

fn noSwitchFallthrough(tag: [#A | #B | #C], flag: Bool) -> Int {
  let mut side = 0;
  let helper = (t: [#A | #B | #C]) -> Unit {
    match t {
      #A => if flag { side = side + 10; },
      #B => { side = side + 100; },
      #C => (),
    }
  };
  helper(tag);
  side
}

fn idInt(x: Int) -> Int {
  x
}

fn breakInsideCallInMatch(xs: Array<[#A | #B | #C]>) -> Int {
  let mut count = 0;
  for x in xs {
    let _ = match x {
      #A => idInt({ break; 0 }),
      #B => { count = count + 1; 1 },
      #C => { count = count + 10; 2 },
    };
  }
  count
}

fn divergingIf(c: Bool) -> Int {
  let x = if c { return 99; } else { 42 };
  x
}

pub fn main() -> {
  twoM: Int,
  noFall: Int,
  breakCall: Int,
  divIf: Int,
  listEq: Bool,
} {
  let l1: List<Int> = #Cons((1, #Cons((2, #Nil))));
  let l2: List<Int> = #Cons((1, #Cons((2, #Nil))));
  {
    twoM: twoMatches(10, 20),
    noFall: noSwitchFallthrough(#A, false),
    breakCall: breakInsideCallInMatch([#B, #C, #A, #B]),
    divIf: divergingIf(false),
    listEq: l1 == l2,
  }
}
"#;
    let res = run_yuzu_e2e("m2_reviewer_regressions", src)?;
    assert_eq!(res["twoM"], 33);
    assert_eq!(res["noFall"], 0);
    assert_eq!(res["breakCall"], 11);
    assert_eq!(res["divIf"], 42);
    assert_eq!(res["listEq"], true);
    Ok(())
}

#[test]
fn e2e_effects_ask_provide_throw_try_and_poly_hof_execute_on_nodejs()
-> Result<(), Box<dyn std::error::Error>> {
    let src = r#"
fn readBase() -> Int ! { Ask<{ base: Int }> } {
  let { base } = perform Ask();
  base
}

fn readFactor() -> Int ! { Ask<{ factor: Int }> } {
  let { factor } = perform Ask();
  factor
}

fn compute(x: Int) -> Int ! {
  Ask<{ base: Int, factor: Int }>,
  Throw<[#Negative(Int) | #TooBig]>
} {
  if x < 0 {
    throw #Negative(x);
  }
  if x > 100 {
    throw #TooBig;
  }
  (x + readBase()) * readFactor()
}

fn mapArray<T, U, ..E>(xs: Array<T>, f: (T) -> U ! { ..E }) -> Array<U> ! { ..E } {
  let mut out: Array<U> = [];
  for x in xs {
    out = out ++ [f(x)];
  }
  out
}

fn double(x: Int) -> Int {
  x * 2
}

fn partialCatch(x: Int) -> Int ! { Ask<{ base: Int, factor: Int }>, Throw<[#TooBig]> } {
  try {
    compute(x)
  } catch _ {
    #Negative(n) => -n,
  }
}

pub fn main() -> {
  pureMapped: Array<Int>,
  closureMapped: Array<Int>,
  askMapped: Array<Int>,
  nestedProvide: Int,
  caughtNeg: Int,
  caughtBig: Int,
  throwInHof: Int,
} {
  let pureMapped = mapArray([1, 2, 3], double);
  let closureMapped = mapArray([1, 2, 3], (n) => n + 10);

  let (askMapped, nestedProvide, caughtNeg, caughtBig) = provide { base: 5, factor: 2 } {
    let am = mapArray([1, 2, 3], (n) => n * readFactor());
    // Partial inner provide overrides `factor` while inheriting `base` from outer `$ctx`
    let np = provide { factor: 10 } {
      try {
        compute(3)
      } catch _ {
        _ => -1,
      }
    };
    let cn = try {
      partialCatch(-7)
    } catch _ {
      #TooBig => 999,
    };
    let cb = try {
      partialCatch(200)
    } catch _ {
      #TooBig => 999,
    };
    (am, np, cn, cb)
  };

  let throwInHof = try {
    let _ = mapArray([1, -4, 3], (n) => {
      if n < 0 {
        throw #BadItem(n);
      }
      n
    });
    0
  } catch _ {
    #BadItem(v) => v * 10,
  };

  {
    pureMapped,
    closureMapped,
    askMapped,
    nestedProvide,
    caughtNeg,
    caughtBig,
    throwInHof,
  }
}
"#;
    // Verify 3-tier Effect ABI: pure `double` takes no `$ctx`, while `mapArray` takes `$ctx`
    let compiled = yuzu_driver::compile_source("effects_abi.yuzu", src, true);
    assert!(
        !compiled.has_errors(),
        "unexpected errors: {:?}",
        compiled.diagnostics
    );
    let js = &compiled.emitted.as_ref().ok_or("no js")?.code;
    assert!(
        js.contains("function double(x)"),
        "pure fn `double` must not take $ctx:\n{js}"
    );
    assert!(
        js.contains("function mapArray($ctx, xs, f)"),
        "effect-poly `mapArray` must take $ctx:\n{js}"
    );

    let res = run_yuzu_e2e("m3_effects_and_poly_hof", src)?;
    assert_eq!(res["pureMapped"], serde_json::json!([2, 4, 6]));
    assert_eq!(res["closureMapped"], serde_json::json!([11, 12, 13]));
    assert_eq!(res["askMapped"], serde_json::json!([2, 4, 6]));
    assert_eq!(res["nestedProvide"], 80);
    assert_eq!(res["caughtNeg"], 7);
    assert_eq!(res["caughtBig"], 999);
    assert_eq!(res["throwInHof"], -40);
    Ok(())
}

#[test]
fn e2e_async_concurrency_unhandled_rejection_guard_all_and_detach()
-> Result<(), Box<dyn std::error::Error>> {
    let src = r#"
from "std:async" use Async;

async fn fetchUser(id: String) -> String ! { Ask<{ prefix: String }>, Throw<[#NotFound]> } {
  let { prefix } = perform Ask();
  if id == "bad" {
    throw #NotFound;
  }
  prefix ++ id
}

async fn fetchCart(id: String) -> Int ! { Throw<[#CartError]> } {
  if id == "bad" {
    throw #CartError;
  }
  42
}

async fn fetchNum(n: Int) -> Int {
  n
}

async fn loadDashboard(id: String) -> { user: String, cart: Int, userAgain: String } ! {
  Ask<{ prefix: String }>,
  Throw<[#NotFound | #CartError]>
} {
  // Concurrent launch: if `userTask` rejects while `cartTask` ALSO rejects,
  // `$yuzuSpawn` MUST prevent Node.js `--unhandled-rejections=throw` crash!
  let userTask = fetchUser(id);
  let cartTask = fetchCart(id);
  let user = await userTask;
  let userAgain = await userTask;
  let cart = await cartTask;
  { user, cart, userAgain }
}

pub async fn main() -> {
  okUser: String,
  okCart: Int,
  okAgain: String,
  earlyFailTag: String,
  allNums: Array<Int>,
} {
  provide { prefix: "user:" } {
    let ok = try {
      await loadDashboard("alice")
    } catch _ {
      #NotFound  => { user: "none", cart: 0, userAgain: "none" },
      #CartError => { user: "err", cart: -1, userAgain: "err" },
    };

    // Both userTask and cartTask reject concurrently; userTask is awaited first
    let earlyFailTag = try {
      let _ = await loadDashboard("bad");
      "unexpected"
    } catch _ {
      #NotFound  => "NotFound",
      #CartError => "CartError",
    };

    let allNums = await Async::all([fetchNum(10), fetchNum(20), fetchNum(12)]);

    // Fire-and-forget background task without `detach` or Must-Use restriction
    (async () => {
      try {
        let _ = await fetchUser("bad");
      } catch _ {
        _ => (),
      };
    })();
    fetchNum(99);

    {
      okUser: ok.user,
      okCart: ok.cart,
      okAgain: ok.userAgain,
      earlyFailTag,
      allNums,
    }
  }
}
"#;
    let res = run_yuzu_e2e("m3_async_concurrency", src)?;
    assert_eq!(res["okUser"], "user:alice");
    assert_eq!(res["okCart"], 42);
    assert_eq!(res["okAgain"], "user:alice");
    assert_eq!(res["earlyFailTag"], "NotFound");
    assert_eq!(res["allNums"], serde_json::json!([10, 20, 12]));
    Ok(())
}

#[test]
fn e2e_extern_npm_ffi_success_and_js_error_catching() -> Result<(), Box<dyn std::error::Error>> {
    let tmp = std::env::temp_dir()
        .join("yuzu_e2e_tests")
        .join(format!("{}_m3_extern_npm", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    let out_dir = tmp.join("dist");
    let pkg_dir = out_dir.join("node_modules/mock-pg");
    fs::create_dir_all(&pkg_dir)?;

    fs::write(
        pkg_dir.join("package.json"),
        r#"{ "name": "mock-pg", "type": "module", "exports": "./index.mjs" }"#,
    )?;
    fs::write(
        pkg_dir.join("index.mjs"),
        r#"
export async function query(sql) {
  if (sql.includes("BOOM")) {
    throw new Error("db connection lost");
  }
  return "rows:" + sql;
}

export function parsePositive(raw) {
  const n = Number(raw);
  if (!Number.isInteger(n) || n <= 0) {
    throw new RangeError("not positive");
  }
  return n;
}
"#,
    )?;

    let src = r#"
from "std:ffi" use Unknown;

from "npm:mock-pg" extern {
  async fn query(sql: String) -> String ! { Throw<[#JsError(Unknown)]> };
  fn parsePositive(raw: String) -> Int ! { Throw<[#JsError(Unknown)]> };
}

pub async fn main() -> {
  okQuery: String,
  caughtAsync: String,
  okSync: Int,
  caughtSync: Int,
} {
  let okQuery = try {
    await query("SELECT 1")
  } catch _ {
    #JsError(_) => "err",
  };

  let caughtAsync = try {
    await query("BOOM")
  } catch _ {
    #JsError(_) => "caught-async-js-error",
  };

  let okSync = try {
    parsePositive("42")
  } catch _ {
    #JsError(_) => -1,
  };

  let caughtSync = try {
    parsePositive("-5")
  } catch _ {
    #JsError(_) => -99,
  };

  { okQuery, caughtAsync, okSync, caughtSync }
}
"#;
    let src_path = tmp.join("main.yuzu");
    fs::write(&src_path, src)?;

    let (result, mjs_path) = build_file(&src_path, &out_dir)?;
    assert!(
        !result.has_errors(),
        "unexpected errors in extern FFI test: {:?}",
        result.diagnostics
    );
    let mjs_path = mjs_path.ok_or("missing emitted .mjs")?;

    let runner = format!(
        "import * as m from {}; const res = await m.main(); console.log(JSON.stringify(res));",
        serde_json::to_string(&mjs_path.display().to_string())?
    );
    let output = Command::new("node")
        .args([
            "--unhandled-rejections=throw",
            "--input-type=module",
            "-e",
            &runner,
        ])
        .output()?;
    assert!(
        output.status.success(),
        "node failed for extern FFI:\nstdout: {}\nstderr: {}\njs:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
        fs::read_to_string(&mjs_path).unwrap_or_default()
    );
    let val: serde_json::Value =
        serde_json::from_str(String::from_utf8_lossy(&output.stdout).trim())?;
    assert_eq!(val["okQuery"], "rows:SELECT 1");
    assert_eq!(val["caughtAsync"], "caught-async-js-error");
    assert_eq!(val["okSync"], 42);
    assert_eq!(val["caughtSync"], -99);
    let _ = fs::remove_dir_all(&tmp);
    Ok(())
}

#[test]
fn e2e_m3_reviewer_abi_caught_eq_and_extern_regressions() -> Result<(), Box<dyn std::error::Error>>
{
    let src = r#"
fn idFn<..E>(f: (Int) -> Int ! { ..E }) -> (Int) -> Int ! { ..E } {
  f
}

fn mapArray<T, U, ..E>(xs: Array<T>, f: (T) -> U ! { ..E }) -> Array<U> ! { ..E } {
  let mut out: Array<U> = [];
  for x in xs {
    out = out ++ [f(x)];
  }
  out
}

fn double(x: Int) -> Int {
  x * 2
}

fn runMapper(m: (Array<Int>, (Int) -> Int) -> Array<Int>) -> Array<Int> {
  m([1, 2], (x) => x + 1)
}

fn pureFn(x: Int) -> Int {
  x + 1
}

fn callRec(r: { f: (Int) -> Int ! { Ask<{ k: Int }> } }) -> Int ! { Ask<{ k: Int }> } {
  r.f(10)
}

pub fn main() -> {
  idRes: Int,
  runMapperRes: Array<Int>,
  localAliasRes: Array<Int>,
  inlineRecRes: Int,
  caughtEq: Bool,
  caughtVal: [#A(Int)],
} {
  let f = idFn((x) => x + 1);
  let idRes = f(10);

  let runMapperRes = runMapper(mapArray);

  let m = mapArray;
  let _ = m([1], double);
  let localAliasRes = m([2], double);

  let inlineRecRes = provide { k: 5 } {
    callRec({ f: pureFn })
  };

  let caughtVal: [#A(Int)] = try {
    throw #A(42);
    #A(0)
  } catch _ {
    other => other,
  };
  let caughtEq = caughtVal == #A(42);

  {
    idRes,
    runMapperRes,
    localAliasRes,
    inlineRecRes,
    caughtEq,
    caughtVal,
  }
}
"#;
    let res = run_yuzu_e2e("m3_reviewer_abi_and_eq", src)?;
    assert_eq!(res["idRes"], 11);
    assert_eq!(res["runMapperRes"], serde_json::json!([2, 3]));
    assert_eq!(res["localAliasRes"], serde_json::json!([4]));
    assert_eq!(res["inlineRecRes"], 11);
    assert_eq!(res["caughtEq"], true);
    assert_eq!(
        res["caughtVal"],
        serde_json::json!({ "type": "A", "value": 42 })
    );
    Ok(())
}

#[test]
fn e2e_extern_without_jserror_preserves_raw_js_exception_and_no_double_wrap()
-> Result<(), Box<dyn std::error::Error>> {
    let tmp = std::env::temp_dir()
        .join("yuzu_e2e_tests")
        .join(format!("{}_m3_extern_passthrough", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    let out_dir = tmp.join("dist");
    let pkg_dir = out_dir.join("node_modules/mock-cb");
    fs::create_dir_all(&pkg_dir)?;

    fs::write(
        pkg_dir.join("package.json"),
        r#"{ "name": "mock-cb", "type": "module", "exports": "./index.mjs" }"#,
    )?;
    fs::write(
        pkg_dir.join("index.mjs"),
        r#"
export function crashRaw() {
  throw new TypeError("raw-js-crash");
}

export function invokeCb(cb) {
  return cb(7);
}
"#,
    )?;

    let src = r#"
from "std:ffi" use Unknown;

from "npm:mock-cb" extern {
  fn crashRaw() -> Int;
  fn invokeCb(cb: (Int) -> Int ! { Throw<[#YuzuBoom(Int)]> }) -> Int ! { Throw<[#JsError(Unknown) | #YuzuBoom(Int)]> };
}

pub fn triggerRawCrash() -> Int {
  try {
    crashRaw()
  } catch _ {
    _ => 999,
  }
}

pub fn callbackYuzuThrow() -> Int {
  try {
    invokeCb((n) => {
      throw #YuzuBoom(n);
    })
  } catch _ {
    #YuzuBoom(v) => v * 10,
    #JsError(_)  => -1,
  }
}
"#;
    let src_path = tmp.join("main.yuzu");
    fs::write(&src_path, src)?;

    let (result, mjs_path) = build_file(&src_path, &out_dir)?;
    assert!(
        !result.has_errors(),
        "unexpected errors in extern passthrough test: {:?}",
        result.diagnostics
    );
    let mjs_path = mjs_path.ok_or("missing emitted .mjs")?;

    let runner = format!(
        r#"
import * as m from {};
let rawEscaped = false;
try {{
  m.triggerRawCrash();
}} catch (e) {{
  rawEscaped = (e instanceof TypeError) && e.message === "raw-js-crash";
}}
const cbRes = m.callbackYuzuThrow();
console.log(JSON.stringify({{ rawEscaped, cbRes }}));
"#,
        serde_json::to_string(&mjs_path.display().to_string())?
    );
    let output = Command::new("node")
        .args([
            "--unhandled-rejections=throw",
            "--input-type=module",
            "-e",
            &runner,
        ])
        .output()?;
    assert!(
        output.status.success(),
        "node failed for extern passthrough:\nstdout: {}\nstderr: {}\njs:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
        fs::read_to_string(&mjs_path).unwrap_or_default()
    );
    let val: serde_json::Value =
        serde_json::from_str(String::from_utf8_lossy(&output.stdout).trim())?;
    assert_eq!(val["rawEscaped"], true);
    assert_eq!(val["cbRes"], 70);
    let _ = fs::remove_dir_all(&tmp);
    Ok(())
}

#[test]
fn e2e_comptime_ctfe_reflection_and_json_roundtrip_execute_on_nodejs()
-> Result<(), Box<dyn std::error::Error>> {
    let src = r#"
from "std:type" use Type;
from "std:json" use Json;

pub mod Port {
  pub opaque type T = Int;

  pub comptime fn lit(n: Int) -> T {
    if n < 1 || n > 65535 {
      Compile::error("Port out of range");
    }
    n
  }

  pub fn toInt(p: T) -> Int {
    p
  }
}

pub const HTTP_PORT: Port::T = Port::lit(8080);

pub mod Tag {
  pub opaque type T = String;

  pub fn parseJson(v: Json::Value) -> T ! { Throw<[#BadTag]> } {
    match v {
      #Str(s) if String::len(s) > 0 => s,
      _ => throw #BadTag,
    }
  }

  pub fn toJson(t: T) -> Json::Value {
    #Str(t)
  }

  pub fn toStr(t: T) -> String {
    t
  }
}

type Tree = [#Leaf(Int) | #Node({ left: Tree, right: Tree })];

type Profile = {
  tag: Tag::T,
  scores: Array<Int>,
  pair: (String, Bool),
  note: Option<String>,
  meta: Dict<String, Int>,
  tree: Tree,
};

fn fieldNames<comptime T: type>() -> Array<String> {
  comptime if Type::isRecord(T) {
    let mut out: Array<String> = [];
    comptime for f in Type::fields(T) {
      let label = f.name;
      out = out ++ [label];
    }
    out
  } else {
    Compile::error("expected record")
  }
}

fn parseViaReflection<comptime T: type>(v: Json::Value) -> T {
  comptime if Type::hasDecl(T, "parseJson") {
    Type::callDecl(T, "parseJson", v)
  } else {
    Compile::error("missing parseJson")
  }
}

pub fn main() -> {
  port: Int,
  fields: Array<String>,
  tagViaRefl: String,
  roundTripEq: Bool,
  missingOptIsNone: Bool,
  badTagCaught: Bool,
  nonIntRejected: Bool,
  jsonValRoundTrip: Bool,
} {
  let port = Port::toInt(HTTP_PORT);
  let fields = fieldNames<Profile>();

  let tagViaRefl = try {
    let t = parseViaReflection<Tag::T>(#Str("alpha"));
    Tag::toStr(t)
  } catch _ {
    #BadTag => "err",
  };

  let raw = "{\"tag\":\"yuzu\",\"scores\":[1,2,3],\"pair\":[\"ok\",true],\"meta\":{\"a\":10,\"b\":20},\"tree\":{\"type\":\"Node\",\"value\":{\"left\":{\"type\":\"Leaf\",\"value\":1},\"right\":{\"type\":\"Leaf\",\"value\":2}}}}";
  let (roundTripEq, missingOptIsNone) = try {
    let p = Json::decode<Profile>(raw);
    let encoded = Json::encode<Profile>(p);
    let p2 = Json::decode<Profile>(encoded);
    let isNone = match p.note {
      #None    => true,
      #Some(_) => false,
    };
    let eq = (Tag::toStr(p.tag) == Tag::toStr(p2.tag))
      && (p.scores == p2.scores)
      && (p.pair == p2.pair)
      && (p.note == p2.note)
      && (p.meta == p2.meta)
      && (p.tree == p2.tree);
    (eq, isNone)
  } catch _ {
    _ => (false, false),
  };

  let badTagCaught = try {
    let _ = Json::decode<Tag::T>("\"\"");
    false
  } catch _ {
    #BadTag => true,
    _       => false,
  };

  let nonIntRejected = try {
    let _ = Json::decode<Int>("3.14");
    false
  } catch _ {
    #TypeMismatch(_) => true,
    _                => false,
  };

  let jsonValRoundTrip = try {
    let jv = Json::decode<Json::Value>("[1,null,\"x\",true]");
    let s = Json::encode<Json::Value>(jv);
    s == "[1,null,\"x\",true]"
  } catch _ {
    _ => false,
  };

  {
    port,
    fields,
    tagViaRefl,
    roundTripEq,
    missingOptIsNone,
    badTagCaught,
    nonIntRejected,
    jsonValRoundTrip,
  }
}
"#;
    // Verify zero-cost comptime erasure: `HTTP_PORT = 8080` and `lit` is erased from emitted JS!
    let compiled = yuzu_driver::compile_source("comptime_erasure.yuzu", src, true);
    assert!(
        !compiled.has_errors(),
        "unexpected errors: {:?}",
        compiled.diagnostics
    );
    let js = &compiled.emitted.as_ref().ok_or("missing js")?.code;
    assert!(
        js.contains("export const HTTP_PORT = 8080;"),
        "Port::lit(8080) must be folded to literal 8080:\n{js}"
    );
    assert!(
        !js.contains("function lit("),
        "comptime fn `lit` must be erased from JS output:\n{js}"
    );

    let res = run_yuzu_e2e("m4_comptime_json", src)?;
    assert_eq!(res["port"], 8080);
    assert_eq!(
        res["fields"],
        serde_json::json!(["tag", "scores", "pair", "note", "meta", "tree"])
    );
    assert_eq!(res["tagViaRefl"], "alpha");
    assert_eq!(res["roundTripEq"], true);
    assert_eq!(res["missingOptIsNone"], true);
    assert_eq!(res["badTagCaught"], true);
    assert_eq!(res["nonIntRejected"], true);
    assert_eq!(res["jsonValRoundTrip"], true);
    Ok(())
}

#[test]
fn e2e_spec_section_10_order_api_executes_on_nodejs() -> Result<(), Box<dyn std::error::Error>> {
    let manifest_dir = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let entry = manifest_dir.join("../../tests/projects/order_api/src/api/create_order.yuzu");
    let out_dir = std::env::temp_dir()
        .join("yuzu_e2e_tests")
        .join(format!("{}_spec10_order_api", std::process::id()));
    let _ = fs::remove_dir_all(&out_dir);

    let (res, mjs_path) = build_file(&entry, &out_dir)?;
    assert!(
        !res.has_errors(),
        "unexpected compile errors in Spec §10 order_api: {:?}",
        res.diagnostics
    );
    let mjs_path = mjs_path.ok_or("missing create_order.mjs")?;

    let runner = format!(
        r#"
import * as api from {};

const saved = [];
const metricEvents = [];
let seq = 0;

const ctx = {{
  db: {{
    async saveOrder(id, email, payment, note) {{
      saved.push({{ id, email, payment, note }});
    }},
  }},
  idGen: {{
    nextUuid() {{
      seq += 1;
      return `uuid-${{seq}}`;
    }},
  }},
  metrics: {{
    async increment(name) {{
      metricEvents.push(name);
    }},
  }},
}};

const port = api.serverPort();

// 1. Valid credit_card order with note
const r1 = await api.handlePostOrder(ctx, JSON.stringify({{
  email: "alice@yuzu.dev",
  payment: {{ payment_method: "credit_card", type: "visa", last4: "4242" }},
  note: "leave at door",
}}));

// 2. Valid bank_transfer order with omitted optional note
const r2 = await api.handlePostOrder(ctx, JSON.stringify({{
  email: "bob@yuzu.dev",
  payment: {{ payment_method: "bank_transfer", bank_code: "0001" }},
}}));

// 3. Invalid JSON syntax -> 400
const r3 = await api.handlePostOrder(ctx, "{{not json");

// 4. Invalid email (missing '@') -> 422 with addr
const r4 = await api.handlePostOrder(ctx, JSON.stringify({{
  email: "bad-email",
  payment: {{ payment_method: "bank_transfer", bank_code: "0001" }},
}}));

// 5. Invalid payment -> 422
const r5 = await api.handlePostOrder(ctx, JSON.stringify({{
  email: "ok@yuzu.dev",
  payment: {{ payment_method: "crypto" }},
}}));

// Allow detached metric tasks to flush microtasks
await new Promise((r) => setTimeout(r, 20));

console.log(JSON.stringify({{
  port,
  r1: {{ status: r1.status, body: JSON.parse(r1.body) }},
  r2: {{ status: r2.status, body: JSON.parse(r2.body) }},
  r3: {{ status: r3.status, body: JSON.parse(r3.body) }},
  r4: {{ status: r4.status, body: JSON.parse(r4.body) }},
  r5: {{ status: r5.status, body: JSON.parse(r5.body) }},
  saved,
  metricEvents,
}}));
"#,
        serde_json::to_string(&mjs_path.display().to_string())?
    );

    let output = Command::new("node")
        .args([
            "--unhandled-rejections=throw",
            "--input-type=module",
            "-e",
            &runner,
        ])
        .output()?;
    assert!(
        output.status.success(),
        "node failed for Spec §10 order_api:\nstdout: {}\nstderr: {}\njs:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
        fs::read_to_string(&mjs_path).unwrap_or_default()
    );

    let val: serde_json::Value =
        serde_json::from_str(String::from_utf8_lossy(&output.stdout).trim())?;
    assert_eq!(val["port"], 8080);
    assert_eq!(val["r1"]["status"], 201);
    assert_eq!(val["r1"]["body"]["orderId"], "uuid-1");
    assert_eq!(val["r2"]["status"], 201);
    assert_eq!(val["r2"]["body"]["orderId"], "uuid-2");
    assert_eq!(val["r3"]["status"], 400);
    assert_eq!(val["r3"]["body"]["error"], "malformed_json");
    assert_eq!(val["r4"]["status"], 422);
    assert_eq!(val["r4"]["body"]["error"], "invalid_email");
    assert_eq!(val["r4"]["body"]["addr"], "bad-email");
    assert_eq!(val["r5"]["status"], 422);
    assert_eq!(val["r5"]["body"]["error"], "invalid_payment");
    assert_eq!(val["saved"].as_array().map(Vec::len), Some(2));
    assert_eq!(val["saved"][0]["email"], "alice@yuzu.dev");
    assert_eq!(
        val["saved"][0]["payment"],
        serde_json::json!({ "type": "Card", "value": { "brand": "visa", "last4": "4242" } })
    );
    assert_eq!(
        val["saved"][0]["note"],
        serde_json::json!({ "type": "Some", "value": "leave at door" })
    );
    assert_eq!(
        val["saved"][1]["payment"],
        serde_json::json!({ "type": "Bank", "value": { "bankCode": "0001" } })
    );
    assert_eq!(
        val["saved"][1]["note"],
        serde_json::json!({ "type": "None" })
    );
    assert_eq!(
        val["metricEvents"],
        serde_json::json!(["order.created", "order.created"])
    );
    let _ = fs::remove_dir_all(&out_dir);
    Ok(())
}

#[test]
fn e2e_m4_reviewer_soundness_scc_proto_ctfe_and_crossfile_regressions()
-> Result<(), Box<dyn std::error::Error>> {
    // 1. Single-file regressions:
    //    - Deep structural types > 16 levels (D16<Int> vs D16<String>) do NOT collide in cache (Finding #1)
    //    - Recursive JSON type with Ask + Throw opaque parser propagates effects & WithCtx ABI
    //      across SCC (`Node` <-> `Array<Node>`) AND subsequent `Json::decode<Array<Node>>` (Finding #2)
    //    - Multiple specializations of `id<comptime T: type>` with `let y = x; y` & heterogeneous
    //      `comptime for` do NOT clobber `local_tys` (Finding #3)
    //    - `"__proto__"` key round-trips cleanly in `Json::Value` & `Dict` without prototype setter loss (Finding #7)
    //    - 1-field shorthand `{ inner }` works even when `inner` itself is a Record (Finding #8)
    //    - CTFE `match` preserves mutations to outer `let mut` variables (Finding #9)
    let src = r#"
from "std:json" use Json;
from "std:type" use Type;

pub mod Secret {
  pub opaque type T = String;

  pub fn parseJson(v: Json::Value) -> T ! { Ask<{ prefix: String }>, Throw<[#BadSecret]> } {
    let { prefix } = perform Ask();
    match v {
      #Str(s) => prefix ++ s,
      _       => throw #BadSecret,
    }
  }

  pub fn toStr(s: T) -> String { s }
  pub fn fallback() -> T { "fallback" }
}

type Node = {
  children: Array<Node>,
  secret: Secret::T,
};

type D4<T> = Array<Array<Array<Array<T>>>>;
type D16<T> = D4<D4<D4<D4<T>>>>;

fn idWithLet<comptime T: type>(x: T) -> T {
  let y = x;
  y
}

fn heteroFieldCount<comptime T: type>(raw: String) -> Int {
  let mut count = 0;
  comptime for f in Type::fields(T) {
    let ft = f.ty;
    let ok = try {
      let _v = Json::decode<ft>(raw);
      true
    } catch _ {
      _ => false,
    };
    if ok || String::len(f.name) > 0 {
      count = count + 1;
    }
  }
  count
}

pub comptime fn sumOpts(xs: Array<Option<Int>>) -> Int {
  let mut acc = 0;
  for x in xs {
    match x {
      #Some(n) => { acc = acc + n; },
      #None    => (),
    }
  }
  acc
}

pub const SUM_CONST: Int = sumOpts([#Some(10), #None, #Some(20)]);

pub fn main() -> {
  nodeRoot: String,
  nodeChild: String,
  arrNodeFirst: String,
  idInt: Int,
  idStr: String,
  protoRoundTrip: String,
  nestedShorthand: Int,
  ctfeMatchSum: Int,
  deepNoCollision: Bool,
  heteroFields: Int,
} {
  let (nodeRoot, nodeChild, arrNodeFirst) = provide { prefix: "sec:" } {
    let n = try {
      Json::decode<Node>("{\"children\":[{\"children\":[],\"secret\":\"leaf\"}],\"secret\":\"root\"}")
    } catch _ {
      _ => { children: [], secret: Secret::fallback() },
    };
    let arr = try {
      Json::decode<Array<Node>>("[{\"children\":[],\"secret\":\"solo\"}]")
    } catch _ {
      _ => [],
    };
    let childStr = match Array::get(n.children, 0) {
      #Some(c) => Secret::toStr(c.secret),
      #None    => "none",
    };
    let arrStr = match Array::get(arr, 0) {
      #Some(c) => Secret::toStr(c.secret),
      #None    => "none",
    };
    (Secret::toStr(n.secret), childStr, arrStr)
  };

  let idInt = idWithLet<Int>(41) + 1;
  let idStr = idWithLet<String>("ok");

  let protoRoundTrip = try {
    let jv = Json::decode<Json::Value>("{\"__proto__\":{\"admin\":true},\"a\":1}");
    Json::encode<Json::Value>(jv)
  } catch _ {
    _ => "err",
  };

  let inner = { a: 99 };
  let outer: { inner: { a: Int } } = { inner };
  let nestedShorthand = outer.inner.a;

  // Verify D16<Int> and D16<String> do NOT collide on DepthCap!
  let deepNoCollision = try {
    let _ints = Json::decode<D16<Int>>("[[[[[[[[[[[[[[[[1]]]]]]]]]]]]]]]]");
    let _bad = Json::decode<D16<String>>("[[[[[[[[[[[[[[[[1]]]]]]]]]]]]]]]]");
    false
  } catch _ {
    #TypeMismatch(_) => true,
    _                => false,
  };

  {
    nodeRoot,
    nodeChild,
    arrNodeFirst,
    idInt,
    idStr,
    protoRoundTrip,
    nestedShorthand,
    ctfeMatchSum: SUM_CONST,
    deepNoCollision,
    heteroFields: heteroFieldCount<{ a: Int, b: String }>("1"),
  }
}
"#;
    let res = run_yuzu_e2e("m4_reviewer_regressions_single", src)?;
    assert_eq!(res["heteroFields"], 2);
    assert_eq!(res["nodeRoot"], "sec:root");
    assert_eq!(res["nodeChild"], "sec:leaf");
    assert_eq!(res["arrNodeFirst"], "sec:solo");
    assert_eq!(res["idInt"], 42);
    assert_eq!(res["idStr"], "ok");
    let proto_parsed: serde_json::Value =
        serde_json::from_str(res["protoRoundTrip"].as_str().unwrap_or("{}"))?;
    assert_eq!(proto_parsed["a"], 1);
    assert_eq!(proto_parsed["__proto__"]["admin"], true);
    assert_eq!(res["nestedShorthand"], 99);
    assert_eq!(res["ctfeMatchSum"], 30);
    assert_eq!(res["deepNoCollision"], true);

    // 2. Multi-file regressions:
    //    - Finding #4: Cross-file `pub fn<comptime T: type>` calling BOTH `Json::encode<T>` (cached in util.yuzu!)
    //      AND a private helper in `util.yuzu` links & runs cleanly in `main.yuzu`!
    //    - Finding #6: Private inline `mod secret` re-exporting `T` blocks cross-file `Type::callDecl` with `E0511`!
    let tmp = std::env::temp_dir()
        .join("yuzu_e2e_tests")
        .join(format!("{}_m4_crossfile_regressions", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(tmp.join("src"))?;
    fs::write(
        tmp.join("yuzu.json"),
        r#"{ "name": "m4-cross", "version": "0.1.0", "srcDir": "src", "outDir": "dist" }"#,
    )?;
    fs::write(
        tmp.join("src/util.yuzu"),
        r#"
from "std:json" use Json;

const TAG: String = "wrapped:";

fn privPrefix(s: String) -> String {
  TAG ++ s
}

pub fn encodeWrap<comptime T: type>(x: T) -> String {
  privPrefix(Json::encode<T>(x))
}

pub fn utilSelfCall() -> String {
  encodeWrap<Int>(1)
}

mod secret {
  pub opaque type T = String;
  pub fn unsafeForge(s: String) -> T { s }
}

pub use secret::{T as Token};
"#,
    )?;
    fs::write(
        tmp.join("src/main.yuzu"),
        r#"
from "./util.yuzu" use { encodeWrap, utilSelfCall };

pub fn main() -> { fromUtil: String, fromMain: String } {
  {
    fromUtil: utilSelfCall(),
    fromMain: encodeWrap<Int>(42),
  }
}
"#,
    )?;
    let out_dir = tmp.join("dist");
    let (build_res, mjs_path) = build_file(&tmp.join("src/main.yuzu"), &out_dir)?;
    assert!(
        !build_res.has_errors(),
        "cross-file specialization failed: {:?}",
        build_res.diagnostics
    );
    let mjs_path = mjs_path.ok_or("missing main.mjs")?;
    let runner = format!(
        "import * as m from {}; console.log(JSON.stringify(m.main()));",
        serde_json::to_string(&mjs_path.display().to_string())?
    );
    let output = Command::new("node")
        .args([
            "--unhandled-rejections=throw",
            "--input-type=module",
            "-e",
            &runner,
        ])
        .output()?;
    assert!(
        output.status.success(),
        "node failed for cross-file specialization:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let cross_val: serde_json::Value =
        serde_json::from_str(String::from_utf8_lossy(&output.stdout).trim())?;
    assert_eq!(cross_val["fromUtil"], "wrapped:1");
    assert_eq!(cross_val["fromMain"], "wrapped:42");

    // Finding #6: Cross-file `Type::callDecl` on private-mod-reexported opaque type MUST fail with E0511
    fs::write(
        tmp.join("src/exploit.yuzu"),
        r#"
from "./util.yuzu" use { Token };
from "std:type" use Type;

fn exploit<comptime X: type>(s: String) -> X {
  Type::callDecl(X, "unsafeForge", s)
}

pub fn bad() -> Token {
  exploit<Token>("forged")
}
"#,
    )?;
    let exploit_res = yuzu_driver::compile_project_entry(&tmp.join("src/exploit.yuzu"), false)?;
    assert!(
        exploit_res
            .diagnostics
            .iter()
            .any(|d| d.code == yuzu_diagnostics::ErrorCode::E0511),
        "expected E0511 for private-mod Type::callDecl exploit, got: {:?}",
        exploit_res.diagnostics
    );

    let _ = fs::remove_dir_all(&tmp);
    Ok(())
}

#[test]
fn e2e_ctfe_shorthand_record_recursion_and_non_finite_floats()
-> Result<(), Box<dyn std::error::Error>> {
    // Tests Issue #11 fixes:
    // 1. `comptime fn` returning 1-field shorthand `{ x }` called BEFORE its own definition
    //    must materialize a real JS object `{ x: 42 }` (NEVER `42`!).
    // 2. Transitive CTFE dependencies: same-file `const` initializers (`B`) and pure `fn` helpers
    //    (`helper`) declared AFTER a CTFE caller or referenced inside `comptime if` MUST be
    //    pre-checked so their `{ x }` shorthand records evaluate as records (never poisoned!).
    // 3. Recursive `comptime fn` (`fact(6)`) typechecks and folds to `720` with zero runtime fn.
    // 4. Non-finite `Float` CTFE results (`1.0 / 0.0`, `-1.0 / 0.0`, `0.0 / 0.0`, `-0.0`)
    //    emit valid JS (`Infinity`, `-Infinity`, `NaN`, `-0`) and cannot be shadowed by user
    //    bindings named `Infinity` or `NaN`.
    let src = r#"
const x: Int = 42;
pub const BEFORE_DEF: { x: Int } = makeBox(42);
pub const CONST_DEP_EQ: Bool = checkB();
pub const HELPER_DEP_EQ: Bool = checkWrap();
pub const COMPTIME_IF_DEP: Int = pickFromB();
pub const B: { x: Int } = { x };
pub const FACT_6: Int = fact(6);
pub const POS_INF: Float = divF(1.0, 0.0);
pub const NEG_INF: Float = divF(-1.0, 0.0);
pub const NOT_NUM: Float = divF(0.0, 0.0);
pub const NEG_ZERO: Float = -0.0;
pub const NaN: String = "hijacked";
pub const STILL_NAN: Float = divF(0.0, 0.0);

pub comptime fn makeBox(x: Int) -> { x: Int } {
  { x }
}

pub comptime fn checkB() -> Bool {
  B == { x: 42 }
}

pub comptime fn checkWrap() -> Bool {
  helper(42) == { x: 42 }
}

pub comptime fn pickFromB() -> Int {
  comptime if B == { x: 42 } { 1 } else { 2 }
}

fn helper(x: Int) -> { x: Int } {
  { x }
}

pub comptime fn fact(n: Int) -> Int {
  if n <= 1 {
    1
  } else {
    n * fact(n - 1)
  }
}

pub comptime fn divF(a: Float, b: Float) -> Float {
  a / b
}

pub fn shadowInfParam(Infinity: String) -> Float {
  let _keep = Infinity;
  divF(1.0, 0.0)
}

pub fn main() -> {
  boxX: Int,
  constDepEq: Bool,
  helperDepEq: Bool,
  comptimeIfDep: Int,
  fact6: Int,
  posInfGt: Bool,
  negInfLt: Bool,
  nanNeqSelf: Bool,
  stillNanNeqSelf: Bool,
  shadowInfGt: Bool,
  nanConstStr: String,
  negZeroIsZero: Bool,
} {
  let infVal = shadowInfParam("not-a-float");
  {
    boxX: BEFORE_DEF.x,
    constDepEq: CONST_DEP_EQ,
    helperDepEq: HELPER_DEP_EQ,
    comptimeIfDep: COMPTIME_IF_DEP,
    fact6: FACT_6,
    posInfGt: POS_INF > 1000000.0,
    negInfLt: NEG_INF < -1000000.0,
    nanNeqSelf: NOT_NUM != NOT_NUM,
    stillNanNeqSelf: STILL_NAN != STILL_NAN,
    shadowInfGt: infVal > 1000000.0,
    nanConstStr: NaN,
    negZeroIsZero: NEG_ZERO == 0.0,
  }
}
"#;
    let compiled = yuzu_driver::compile_source("ctfe_soundness.yuzu", src, true);
    assert!(
        !compiled.has_errors(),
        "unexpected errors: {:?}",
        compiled.diagnostics
    );
    let js = &compiled.emitted.as_ref().ok_or("missing js")?.code;
    assert!(
        js.contains("export const BEFORE_DEF = { x: 42 };"),
        "1-field shorthand record in comptime fn must emit object literal:\n{js}"
    );
    assert!(
        js.contains("export const CONST_DEP_EQ = true;"),
        "forward const dependency with shorthand record must fold to true:\n{js}"
    );
    assert!(
        js.contains("export const HELPER_DEP_EQ = true;"),
        "forward pure helper fn with shorthand record must fold to true:\n{js}"
    );
    assert!(
        js.contains("export const COMPTIME_IF_DEP = 1;"),
        "comptime if referencing forward const with shorthand record must fold to 1:\n{js}"
    );
    assert!(
        js.contains("export const FACT_6 = 720;"),
        "recursive comptime fn must fold to 720:\n{js}"
    );
    assert!(
        js.contains("export const POS_INF = Infinity;"),
        "positive infinity must emit `Infinity`:\n{js}"
    );
    assert!(
        js.contains("export const NEG_INF = -Infinity;"),
        "negative infinity must emit `-Infinity`:\n{js}"
    );
    assert!(
        js.contains("export const NOT_NUM = NaN;"),
        "NaN must emit `NaN`:\n{js}"
    );
    assert!(
        js.contains("const $NaN = \"hijacked\";") && js.contains("export { $NaN as NaN };"),
        "top-level `pub const NaN` must be escaped locally and re-exported as `NaN`:\n{js}"
    );
    assert!(
        js.contains("export function shadowInfParam($Infinity)"),
        "parameter named `Infinity` must be escaped to `$Infinity`:\n{js}"
    );

    let res = run_yuzu_e2e("issue11_ctfe_soundness", src)?;
    assert_eq!(res["boxX"], 42);
    assert_eq!(res["constDepEq"], true);
    assert_eq!(res["helperDepEq"], true);
    assert_eq!(res["comptimeIfDep"], 1);
    assert_eq!(res["fact6"], 720);
    assert_eq!(res["posInfGt"], true);
    assert_eq!(res["negInfLt"], true);
    assert_eq!(res["nanNeqSelf"], true);
    assert_eq!(res["stillNanNeqSelf"], true);
    assert_eq!(res["shadowInfGt"], true);
    assert_eq!(res["nanConstStr"], "hijacked");
    assert_eq!(res["negZeroIsZero"], true);
    Ok(())
}

#[test]
fn e2e_comptime_if_cond_shorthand_short_circuit_and_inside_opaque_mod()
-> Result<(), Box<dyn std::error::Error>> {
    // Tests Issue #13 fixes:
    // 1. `comptime if { x } == { x: 42 }`, `comptime if B == { x }`, and `comptime if checkBox({ x })`
    //    statically disambiguate 1-field shorthand `{ x }` in `cond` BEFORE CTFE evaluation.
    // 2. Short-circuit `&&` / `||` with `std:type` reflection (`Type::isArray(T) && Type::isPrimitive(Type::inner(T))`)
    //    still works cleanly when `T = Int` (does NOT evaluate `Type::inner(Int)`).
    // 3. `comptime if Secret::VAL == 42` is permitted INSIDE `mod Secret` (transparent scope),
    //    while `Compile::error` inside a `comptime fn` called from `comptime if` fires exactly once.
    let src = r#"
from "std:type" use Type;

const x: Int = 42;
const B: { x: Int } = { x };

comptime fn checkBox(b: { x: Int }) -> Bool {
  b.x == 42
}

pub mod Secret {
  pub opaque type T = Int;
  pub const VAL: T = 42;
  pub const INSIDE_OK: Int = comptime if VAL == 42 { 7 } else { 0 };
}

pub const SHORTHAND_LHS: Int = comptime if { x } == { x: 42 } { 1 } else { 2 };
pub const SHORTHAND_RHS: Int = comptime if B == { x } { 10 } else { 20 };
pub const SHORTHAND_CALL: Int = comptime if checkBox({ x }) { 100 } else { 200 };
pub const BLOCK_SCALAR: Int = comptime if { x } == 42 { 5 } else { 0 };
pub const NON_EMPTY_CONST_A: Int = comptime if true { let v = 3; v + 1 } else { 0 };
pub const NON_EMPTY_CONST_B: Int = comptime if true { let v = 4; v + 2 } else { 0 };

fn classify<comptime T: type>() -> String {
  comptime if Type::isArray(T) && Type::isPrimitive(Type::inner(T)) {
    "prim-array"
  } else comptime if !Type::isArray(T) || Type::isRecord(Type::inner(T)) {
    "non-array-or-rec-array"
  } else {
    "other-array"
  }
}

// Regression for Round 1 [must] #2: specialization triggered inside `comptime if` condition
// must NOT inherit `in_comptime_fn_def == true` and emit an erased `comptime fn` call!
comptime fn magic() -> Int {
  42
}

fn specWithComptimeFn<comptime T: type>() -> Int {
  magic()
}

pub const SPEC_NOT_POISONED: Int = comptime if (if false { specWithComptimeFn<Int>() == 0 } else { true }) {
  specWithComptimeFn<Int>()
} else {
  0
};

// Regression for Round 1 [must] #3: same HIR `{ x }` across specializations must clear stale
// `shorthand_record_exprs` when re-checked as a scalar block!
fn polyShorthand<comptime T: type>() -> Int {
  comptime if (comptime if Type::isRecord(T) { { x: 42 } } else { 42 }) == { x } { 1 } else { 2 }
}

pub const POLY_SHORTHAND_REC: Int = polyShorthand<{ x: Int }>();
pub const POLY_SHORTHAND_INT: Int = polyShorthand<Int>();

pub fn main() -> {
  shorthandLhs: Int,
  shorthandRhs: Int,
  shorthandCall: Int,
  blockScalar: Int,
  nonEmptyA: Int,
  nonEmptyB: Int,
  insideOpaque: Int,
  specNotPoisoned: Int,
  polyShorthandRec: Int,
  polyShorthandInt: Int,
  clsInt: String,
  clsArrInt: String,
  clsArrRec: String,
  clsArrArr: String,
} {
  {
    shorthandLhs: SHORTHAND_LHS,
    shorthandRhs: SHORTHAND_RHS,
    shorthandCall: SHORTHAND_CALL,
    blockScalar: BLOCK_SCALAR,
    nonEmptyA: NON_EMPTY_CONST_A,
    nonEmptyB: NON_EMPTY_CONST_B,
    insideOpaque: Secret::INSIDE_OK,
    specNotPoisoned: SPEC_NOT_POISONED,
    polyShorthandRec: POLY_SHORTHAND_REC,
    polyShorthandInt: POLY_SHORTHAND_INT,
    clsInt: classify<Int>(),
    clsArrInt: classify<Array<Int>>(),
    clsArrRec: classify<Array<{ a: Int }>>(),
    clsArrArr: classify<Array<Array<Int>>>(),
  }
}
"#;
    let res = run_yuzu_e2e("issue13_comptime_if_cond", src)?;
    assert_eq!(res["shorthandLhs"], 1);
    assert_eq!(res["shorthandRhs"], 10);
    assert_eq!(res["shorthandCall"], 100);
    assert_eq!(res["blockScalar"], 5);
    assert_eq!(res["nonEmptyA"], 4);
    assert_eq!(res["nonEmptyB"], 6);
    assert_eq!(res["insideOpaque"], 7);
    assert_eq!(res["specNotPoisoned"], 42);
    assert_eq!(res["polyShorthandRec"], 1);
    assert_eq!(res["polyShorthandInt"], 1);
    assert_eq!(res["clsInt"], "non-array-or-rec-array");
    assert_eq!(res["clsArrInt"], "prim-array");
    assert_eq!(res["clsArrRec"], "non-array-or-rec-array");
    assert_eq!(res["clsArrArr"], "other-array");

    // Verify `Compile::error` inside a `comptime fn` called in `comptime if` fires EXACTLY ONCE
    let boom_src = r#"
comptime fn boom() -> Bool {
  Compile::error("only-once")
}
pub const X: Int = comptime if boom() { 1 } else { 2 };
"#;
    let boom_res = yuzu_driver::compile_source("comptime_if_boom.yuzu", boom_src, false);
    let e0502_count = boom_res
        .diagnostics
        .iter()
        .filter(|d| d.code == yuzu_diagnostics::ErrorCode::E0502)
        .count();
    assert_eq!(
        e0502_count, 1,
        "expected exactly 1 E0502 diagnostic, got: {:?}",
        boom_res.diagnostics
    );
    Ok(())
}

#[test]
fn e2e_comptime_for_composite_values_opaque_preservation_and_closure_return()
-> Result<(), Box<dyn std::error::Error>> {
    // Tests Issue #15 fixes on real Node.js:
    // 1. `comptime for` over composite values (records, tuples, nested arrays, variants)
    //    materializes every iteration cleanly with zero unbound `LocalId` ReferenceErrors.
    // 2. `comptime for` over `[Secret::VAL]` preserves nominal `Secret::T` so passing to
    //    `Secret::toInt(s)` works without breaking opaque encapsulation.
    // 3. Unannotated closures with explicit `return` infer their return type accurately.
    let src = r#"
pub mod Secret {
  pub opaque type T = Int;
  pub const A: T = 10;
  pub const B: T = 32;
  pub fn toInt(s: T) -> Int { s }
}

const OPTS: Array<Option<Int>> = [#None, #Some(7), #Some(5)];

pub fn main() -> {
  recordSum: Int,
  nested2dSum: Int,
  opaqueSum: Int,
  variantSum: Int,
  closureEarlyRet: Int,
  closureAlwaysRet: Int,
} {
  let mut recordSum = 0;
  comptime for r in [{ a: 1, b: 2 }, { a: 10, b: 20 }] {
    recordSum = recordSum + r.a + r.b;
  }

  let mut nested2dSum = 0;
  comptime for row in [[1, 2], [3, 4]] {
    comptime for n in row {
      nested2dSum = nested2dSum + n;
    }
  }

  let mut opaqueSum = 0;
  comptime for s in [Secret::A, Secret::B] {
    opaqueSum = opaqueSum + Secret::toInt(s);
  }

  let mut variantSum = 0;
  comptime for v in OPTS {
    match v {
      #Some(n) => { variantSum = variantSum + n; },
      #None    => (),
    }
  }

  let f1 = (x: Int) => {
    if x > 0 {
      return x * 2;
    }
    0
  };
  let f2 = (x: Int) => {
    return x + 100;
  };

  {
    recordSum,
    nested2dSum,
    opaqueSum,
    variantSum,
    closureEarlyRet: f1(9),
    closureAlwaysRet: f2(23),
  }
}
"#;
    let res = run_yuzu_e2e("issue15_comptime_for_and_return", src)?;
    assert_eq!(res["recordSum"], 33);
    assert_eq!(res["nested2dSum"], 10);
    assert_eq!(res["opaqueSum"], 42);
    assert_eq!(res["variantSum"], 12);
    assert_eq!(res["closureEarlyRet"], 18);
    assert_eq!(res["closureAlwaysRet"], 123);
    Ok(())
}

#[test]
fn e2e_slice1_bigint_canonical_and_nested_json_scc_soundness()
-> Result<(), Box<dyn std::error::Error>> {
    let src = r#"
from "std:json" use Json;

const HEX_PLUS: BigInt = 0x10n + 1n;
const OCT_EQ: Bool = 01n == 1n;
const ZERO_PAD: BigInt = 0007n;
const HEX_UPPER: BigInt = 0X100n;
const NEG_HEX: BigInt = -0x10n;

pub mod CtxOpaque {
  pub opaque type T = Int;

  pub fn parseJson(v: Json::Value) -> T ! { Ask<{ offset: Int }>, Throw<[#Bad]> } {
    let { offset } = perform Ask();
    match v {
      #Num(_) => offset + 1,
      _ => { throw #Bad; },
    }
  }

  pub fn get(t: T) -> Int {
    t
  }
}

type Node = { val: CtxOpaque::T, next: Option<Node> };

fn decodeNested<comptime Dummy: type>(raw: String) -> Int ! { Ask<{ offset: Int }>, Throw<[#InvalidJson | #TypeMismatch(String) | #Bad]> } {
  let first = Json::decode<Node>(raw);
  let later = (s: String) => Json::decode<Option<Node>>(s);
  let second = later("null");
  let bonus = match second {
    #Some(n) => CtxOpaque::get(n.val),
    #None    => 0,
  };
  CtxOpaque::get(first.val) + bonus
}

fn explicitRecInClosure<comptime T: type>(n: Int) -> Int ! { Ask<{ offset: Int }> } {
  if n == 0 {
    let f = () => explicitRecInClosure<T>(1);
    f()
  } else {
    let { offset } = perform Ask();
    offset
  }
}

pub fn main() -> {
  hexOk: Bool,
  octEq: Bool,
  zeroPadOk: Bool,
  hexUpperOk: Bool,
  negHexOk: Bool,
  runtimeOctOk: Bool,
  nestedJsonVal: Int,
  explicitRecVal: Int,
} {
  let rt = 01n + 0x0fn;
  let nestedJsonVal = provide { offset: 41 } {
    try {
      decodeNested<Int>("{\"val\": 1, \"next\": null}")
    } catch _ {
      _ => -1,
    }
  };
  let explicitRecVal = provide { offset: 99 } {
    explicitRecInClosure<Int>(0)
  };
  {
    hexOk: HEX_PLUS == 17n,
    octEq: OCT_EQ,
    zeroPadOk: ZERO_PAD == 7n,
    hexUpperOk: HEX_UPPER == 256n,
    negHexOk: NEG_HEX == -16n,
    runtimeOctOk: rt == 16n,
    nestedJsonVal,
    explicitRecVal,
  }
}
"#;
    let res = run_yuzu_e2e("slice1_bigint_json_scc", src)?;
    assert_eq!(res["hexOk"], true);
    assert_eq!(res["octEq"], true);
    assert_eq!(res["zeroPadOk"], true);
    assert_eq!(res["hexUpperOk"], true);
    assert_eq!(res["negHexOk"], true);
    assert_eq!(res["runtimeOctOk"], true);
    assert_eq!(res["nestedJsonVal"], 42);
    assert_eq!(res["explicitRecVal"], 99);
    Ok(())
}

#[test]
fn e2e_slice2_pinned_container_abi_and_row_polymorphism_soundness()
-> Result<(), Box<dyn std::error::Error>> {
    let src = r#"
fn pureId(x: Int) -> Int {
  x + 1
}

fn strLen(s: String) -> Int {
  String::len(s)
}

fn runBox<..E>(b: { f: (Int) -> Int ! { ..E } }) -> Int ! { ..E } {
  b.f(41)
}

fn wrap<..E>(f: (String) -> Int ! { ..E }) -> Array<(String) -> Int ! { ..E }> {
  [f]
}

fn addX<..R>(f: () -> Int ! { Ask<{ x: Int, ..R }> }) -> Int ! { Ask<{ ..R }> } {
  provide { x: 10 } {
    f()
  }
}

fn catchAllPoly<..E>(f: () -> Int ! { ..E }) -> Int ! { ..E } {
  try {
    f()
  } catch _ {
    _ => 77,
  }
}

fn catchAllMultiTail<..R1, ..R2>(
  f: () -> Int ! { Throw<[..R1]> },
  g: () -> Int ! { Throw<[..R2]> },
) -> Int {
  try {
    f() + g()
  } catch _ {
    _ => 88,
  }
}

fn callPureCb(cb: ((Int) -> Int) -> Int ! { Ask<{ k: Int }> }) -> Int ! { Ask<{ k: Int }> } {
  cb(pureId)
}

fn polySelf<..E>(x: Int) -> Int ! { ..E } {
  x + 1
}

fn applyTo41<..E>(f: (Int) -> Int ! { ..E }) -> Int ! { ..E } {
  f(41)
}

pub fn main() -> {
  inlineBoxFn: Int,
  inlineBoxClosure: Int,
  wrappedLen: Int,
  providedLacks: Int,
  caughtPoly: Int,
  caughtMulti: Int,
  contravariantCb: Int,
  polyValueBox: Int,
  polyClosureBox: Int,
  polyHofBox: Int,
} {
  let inlineBoxFn = runBox({ f: pureId });
  let inlineBoxClosure = runBox({ f: (n) => n * 2 });
  let arr = wrap(strLen);
  let wrappedLen = match Array::get(arr, 0) {
    #Some(g) => g("hello"),
    #None => -1,
  };
  let providedLacks = provide { y: 5 } {
    addX(() => {
      let { x, y } = perform Ask();
      x + y
    })
  };
  let caughtPoly = try {
    catchAllPoly(() => {
      throw #Boom;
      0
    })
  } catch _ {
    _ => -1,
  };
  let caughtMulti = catchAllMultiTail(
    () => {
      throw #A;
      1
    },
    () => {
      throw #B;
      2
    },
  );
  let contravariantCb = provide { k: 100 } {
    callPureCb((f: (Int) -> Int ! { Ask<{ k: Int }> }) => f(9))
  };
  let b1 = { f: polySelf };
  let polyValueBox = b1.f(41);
  let b2 = { f: (x: Int) => polySelf(x) };
  let polyClosureBox = b2.f(41);
  let b3 = { h: applyTo41 };
  let polyHofBox = b3.h(pureId);
  {
    inlineBoxFn,
    inlineBoxClosure,
    wrappedLen,
    providedLacks,
    caughtPoly,
    caughtMulti,
    contravariantCb,
    polyValueBox,
    polyClosureBox,
    polyHofBox,
  }
}
"#;
    let res = run_yuzu_e2e("slice2_pinned_abi_and_rows", src)?;
    assert_eq!(res["inlineBoxFn"], 42);
    assert_eq!(res["inlineBoxClosure"], 82);
    assert_eq!(res["wrappedLen"], 5);
    assert_eq!(res["providedLacks"], 15);
    assert_eq!(res["caughtPoly"], 77);
    assert_eq!(res["caughtMulti"], 88);
    assert_eq!(res["contravariantCb"], 10);
    assert_eq!(res["polyValueBox"], 42);
    assert_eq!(res["polyClosureBox"], 42);
    assert_eq!(res["polyHofBox"], 42);
    Ok(())
}

#[test]
fn e2e_slice3_runtime_proto_printer_const_order_and_mod_mangling()
-> Result<(), Box<dyn std::error::Error>> {
    let tmp = std::env::temp_dir()
        .join("yuzu_e2e_tests")
        .join(format!("{}_slice3_soundness", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    let out_dir = tmp.join("dist");
    let pkg_dir = out_dir.join("node_modules/mock-nums");
    fs::create_dir_all(&pkg_dir)?;

    fs::write(
        pkg_dir.join("package.json"),
        r#"{ "name": "mock-nums", "type": "module", "exports": "./index.mjs" }"#,
    )?;
    fs::write(
        pkg_dir.join("index.mjs"),
        r#"
export function badNaN() { return NaN; }
export function badInf() { return Infinity; }
export function badNegInf() { return -Infinity; }
export function badFloat() { return 1.5; }
"#,
    )?;

    let src = r#"
from "std:json" use Json;

from "npm:mock-nums" extern {
  fn badNaN() -> Int;
  fn badInf() -> Int;
  fn badNegInf() -> Int;
  fn badFloat() -> Int;
}

const FORWARD_A: Int = FORWARD_B + 1;
const FORWARD_B: Int = 41;

const VIA_FN_A: Int = readViaFnB() + 2;
fn readViaFnB() -> Int {
  VIA_FN_B
}
const VIA_FN_B: Int = 40;

fn applyThunk(f: () -> Int) -> Int {
  f()
}
const HOF_FORWARD_A: Int = applyThunk(() => HOF_FORWARD_B);
const HOF_FORWARD_B: Int = 77;

const FACT: (Int) -> Int = (n: Int) -> Int => if n == 0 { 1 } else { n * FACT(n - 1) };
const FACT_5: Int = FACT(5);

// Forward references through record-wrapped & curried closures
const BOX_THUNK: { f: () -> Int } = { f: () => BOX_TARGET };
const BOX_CALL: Int = BOX_THUNK.f();
const BOX_TARGET: Int = 55;

const CURRIED_THUNK: () -> () -> Int = () => () => CURRIED_TARGET;
const CURRIED_CALL: Int = CURRIED_THUNK()();
const CURRIED_TARGET: Int = 66;

const CONST_APPLY: (() -> Int) -> Int = (f: () -> Int) => f();
const CONST_APPLY_CALL: Int = CONST_APPLY(() => CONST_APPLY_TARGET);
const CONST_APPLY_TARGET: Int = 88;

const PROVIDE_FORWARD_CALL: Int = provide { f: () => PROVIDE_FORWARD_TARGET } {
  (perform Ask()).f()
};
const PROVIDE_FORWARD_TARGET: Int = 91;

pub mod M1 {
  pub const X: Int = M2::Y + 1;
}

pub mod M2 {
  pub const Y: Int = 9;
}

pub mod A {
  pub fn b() -> Int { 10 }
  pub const c: Int = 20;

  pub mod B {
    pub fn d() -> Int { 50 }
  }

  pub fn B__d() -> Int { 60 }
}

pub fn A__b() -> Int { 30 }
pub const A__c: Int = 40;

pub mod KeyMod {
  pub opaque type Key = String;

  pub fn lookup(raw: String) -> Int {
    let k: Key = raw;
    let d: Dict<Key, Int> = Dict::set(Dict::empty(), k, 99);
    match Dict::get(d, k) {
      #Some(v) => v,
      #None => -1,
    }
  }
}

pub type ProtoRec = { __proto__: String, a: Int };
pub type ProtoObjRec = { __proto__: { tag: String }, a: Int };

pub fn main() -> {
  arrNanNone: Bool,
  arrInfNone: Bool,
  arrNegInfNone: Bool,
  arrFloatNone: Bool,
  arrOobNone: Bool,
  arrValid: Int,
  protoRec: ProtoRec,
  protoObjRec: ProtoObjRec,
  protoField: String,
  protoDestruct: String,
  protoEqSame: Bool,
  protoEqDiff: Bool,
  protoSpreadKeep: String,
  protoSpreadOverride: String,
  protoJsonRoundTrip: Bool,
  stmtAndArrowObj: Int,
  dictPrimOk: Bool,
  dictOpaqueInternal: Int,
  forwardA: Int,
  viaFnA: Int,
  hofForwardA: Int,
  fact5: Int,
  boxCall: Int,
  curriedCall: Int,
  constApplyCall: Int,
  provideForwardCall: Int,
  crossModConst: Int,
  modMangleAll: Array<Int>,
} {
  let xs = [10, 20];
  let arrNanNone = match Array::get(xs, badNaN()) { #None => true, #Some(_) => false };
  let arrInfNone = match Array::get(xs, badInf()) { #None => true, #Some(_) => false };
  let arrNegInfNone = match Array::get(xs, badNegInf()) { #None => true, #Some(_) => false };
  let arrFloatNone = match Array::get(xs, badFloat()) { #None => true, #Some(_) => false };
  let arrOobNone = match Array::get(xs, -1) { #None => true, #Some(_) => false }
    && match Array::get(xs, 2) { #None => true, #Some(_) => false };
  let arrValid = match Array::get(xs, 1) { #Some(v) => v, #None => -1 };

  let protoRec: ProtoRec = { __proto__: "hello", a: 1 };
  let protoObjRec: ProtoObjRec = { __proto__: { tag: "nested" }, a: 1 };
  let protoField = protoRec.__proto__;
  let { __proto__: protoDestruct, a: _ } = protoRec;
  let protoEqSame = protoRec == { __proto__: "hello", a: 1 };
  let protoEqDiff = protoRec != { __proto__: "world", a: 1 };
  let protoSpreadKeep = { ...protoRec, a: 2 }.__proto__;
  let protoSpreadOverride = { ...protoRec, __proto__: "next" }.__proto__;
  let encoded = Json::encode(protoRec);
  let protoJsonRoundTrip = try {
    let decoded = Json::decode<ProtoRec>(encoded);
    decoded == protoRec && decoded.__proto__ == "hello"
  } catch _ {
    _ => false,
  };

  // Statement-position and concise-arrow expressions starting with `{`
  { a: 1 }.a;
  { f: (x: Int) => x + 1 }.f(5);
  let arrowField = () => { a: 11 }.a;
  let arrowObj = () => { a: 31 };
  let stmtAndArrowObj = arrowField() + arrowObj().a;

  let dInt = Dict::set(Dict::empty(), 7, "seven");
  let dBig = Dict::set(Dict::empty(), 9n, true);
  let dictPrimOk = match Dict::get(dInt, 7) { #Some(s) => s == "seven", #None => false }
    && match Dict::get(dBig, 9n) { #Some(b) => b, #None => false };
  let dictOpaqueInternal = KeyMod::lookup("ok");

  {
    arrNanNone,
    arrInfNone,
    arrNegInfNone,
    arrFloatNone,
    arrOobNone,
    arrValid,
    protoRec,
    protoObjRec,
    protoField,
    protoDestruct,
    protoEqSame,
    protoEqDiff,
    protoSpreadKeep,
    protoSpreadOverride,
    protoJsonRoundTrip,
    stmtAndArrowObj,
    dictPrimOk,
    dictOpaqueInternal,
    forwardA: FORWARD_A,
    viaFnA: VIA_FN_A,
    hofForwardA: HOF_FORWARD_A,
    fact5: FACT_5,
    boxCall: BOX_CALL,
    curriedCall: CURRIED_CALL,
    constApplyCall: CONST_APPLY_CALL,
    provideForwardCall: PROVIDE_FORWARD_CALL,
    crossModConst: M1::X,
    modMangleAll: [A::b(), A::c, A__b(), A__c, A::B::d(), A::B__d()],
  }
}
"#;
    let src_path = tmp.join("main.yuzu");
    fs::write(&src_path, src)?;

    let (result, mjs_path) = build_file(&src_path, &out_dir)?;
    assert!(
        !result.has_errors(),
        "unexpected errors in slice 3 soundness test: {:?}",
        result.diagnostics
    );
    let mjs_path = mjs_path.ok_or("missing emitted .mjs")?;

    let runner = format!(
        r#"
import * as m from {};
const res = m.main();
const protoIntact = Object.getPrototypeOf(res.protoRec) === Object.prototype;
const protoOwn = Object.prototype.hasOwnProperty.call(res.protoRec, "__proto__");
const protoObjIntact = Object.getPrototypeOf(res.protoObjRec) === Object.prototype;
const protoObjOwn = Object.prototype.hasOwnProperty.call(res.protoObjRec, "__proto__");
const protoObjNoLeak = res.protoObjRec.tag === undefined && res.protoObjRec.__proto__.tag === "nested";
console.log(JSON.stringify({{ ...res, protoIntact, protoOwn, protoObjIntact, protoObjOwn, protoObjNoLeak }}));
"#,
        serde_json::to_string(&mjs_path.display().to_string())?
    );
    let output = Command::new("node")
        .args([
            "--unhandled-rejections=throw",
            "--input-type=module",
            "-e",
            &runner,
        ])
        .output()?;
    assert!(
        output.status.success(),
        "node failed for slice 3 soundness:\nstdout: {}\nstderr: {}\njs:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
        fs::read_to_string(&mjs_path).unwrap_or_default()
    );
    let val: serde_json::Value =
        serde_json::from_str(String::from_utf8_lossy(&output.stdout).trim())?;
    assert_eq!(val["arrNanNone"], true);
    assert_eq!(val["arrInfNone"], true);
    assert_eq!(val["arrNegInfNone"], true);
    assert_eq!(val["arrFloatNone"], true);
    assert_eq!(val["arrOobNone"], true);
    assert_eq!(val["arrValid"], 20);
    assert_eq!(val["protoIntact"], true);
    assert_eq!(val["protoOwn"], true);
    assert_eq!(val["protoObjIntact"], true);
    assert_eq!(val["protoObjOwn"], true);
    assert_eq!(val["protoObjNoLeak"], true);
    assert_eq!(val["protoField"], "hello");
    assert_eq!(val["protoDestruct"], "hello");
    assert_eq!(val["protoEqSame"], true);
    assert_eq!(val["protoEqDiff"], true);
    assert_eq!(val["protoSpreadKeep"], "hello");
    assert_eq!(val["protoSpreadOverride"], "next");
    assert_eq!(val["protoJsonRoundTrip"], true);
    assert_eq!(val["stmtAndArrowObj"], 42);
    assert_eq!(val["dictPrimOk"], true);
    assert_eq!(val["dictOpaqueInternal"], 99);
    assert_eq!(val["forwardA"], 42);
    assert_eq!(val["viaFnA"], 42);
    assert_eq!(val["hofForwardA"], 77);
    assert_eq!(val["fact5"], 120);
    assert_eq!(val["boxCall"], 55);
    assert_eq!(val["curriedCall"], 66);
    assert_eq!(val["constApplyCall"], 88);
    assert_eq!(val["provideForwardCall"], 91);
    assert_eq!(val["crossModConst"], 10);
    assert_eq!(
        val["modMangleAll"],
        serde_json::json!([10, 20, 30, 40, 50, 60])
    );
    let _ = fs::remove_dir_all(&tmp);
    Ok(())
}

#[test]
fn e2e_slice_a_effect_abi_async_and_const_soundness() -> Result<(), Box<dyn std::error::Error>> {
    let src = r#"
async fn asyncId<..E>(f: (Int) -> Int ! { ..E }) -> (Int) -> Int ! { ..E } {
  f
}

fn needAsk(x: Int) -> Int ! { Ask<{ k: Int }> } {
  x + (perform Ask()).k
}

fn callIt<..E>(f: (Int) -> Int ! { ..E }, x: Int) -> Int ! { ..E } {
  f(x)
}

fn runCb<..E>(cb: (Int) -> Int ! { ..E }) -> Int ! { ..E } {
  cb(42)
}

fn invokeGeneric<A, B, ..E>(f: (A) -> B ! { ..E }, x: A) -> B ! { ..E } {
  f(x)
}

fn runThunk<..E>(cb: () -> Int ! { ..E }) -> Int ! { ..E } {
  cb()
}

fn needAskThunk() -> Int ! { Ask<{ k: Int }> } {
  (perform Ask()).k
}

fn idAsk(x: Int) -> Int ! { Ask<{ k: Int }> } {
  let _ = (perform Ask()).k;
  x
}

async fn makePure() -> (Int) -> Int {
  (x) => x + 1
}

async fn runAsyncMaker(
  make: async () -> (Int) -> Int ! { Ask<{ k: Int }> },
) -> Int ! { Ask<{ k: Int }> } {
  let g = await make();
  g(41)
}

async fn runPolyAsync<..E>(f: () -> Int ! { ..E }) -> Int ! { ..E } {
  f()
}

async fn forwardPolyAsync<..E>(f: () -> Int ! { ..E }) -> Int ! { ..E } {
  await runPolyAsync(f)
}

const PROVIDE_ESC_CALL: Int = {
  let mut f: () -> Int = () => 0;
  provide { cb: () => PROVIDE_ESC_TARGET } {
    f = (perform Ask()).cb;
  };
  f()
};
const PROVIDE_ESC_TARGET: Int = 93;

pub async fn main() -> {
  asyncIdVal: Int,
  namedWithCtxHof: Int,
  unannotClosureAsk: Int,
  unannotClosurePure: Int,
  asyncRetAdapt: Int,
  asyncDirectCoerce: Int,
  forwardPoly: Int,
  provideEscForward: Int,
  invokeRunThunkAsk: Int,
  invokeRunThunkPure: Int,
} {
  let g = await asyncId((x: Int) => x);
  let asyncIdVal = g(42);

  let namedWithCtxHof = provide { k: 10 } {
    callIt(needAsk, 5)
  };

  let hof = (cb) => runCb(cb);
  let unannotClosureAsk = provide { k: 1 } {
    hof(idAsk)
  };
  let hof2 = (cb) => runCb(cb);
  let unannotClosurePure = hof2((x: Int) => x + 1);

  let asyncRetAdapt = provide { k: 0 } {
    await runAsyncMaker(makePure)
  };

  let coerced: async () -> (Int) -> Int ! { Ask<{ k: Int }> } = makePure;
  let g2 = await coerced();
  let asyncDirectCoerce = provide { k: 0 } {
    g2(99)
  };

  let forwardPoly = await forwardPolyAsync(() => 77);
  let invokeRunThunkAsk = provide { k: 42 } {
    invokeGeneric(runThunk, needAskThunk)
  };
  let invokeRunThunkPure = invokeGeneric(runThunk, () => 99);

  {
    asyncIdVal,
    namedWithCtxHof,
    unannotClosureAsk,
    unannotClosurePure,
    asyncRetAdapt,
    asyncDirectCoerce,
    forwardPoly,
    provideEscForward: PROVIDE_ESC_CALL,
    invokeRunThunkAsk,
    invokeRunThunkPure,
  }
}
"#;
    let res = run_yuzu_e2e("slice_a_effect_abi_soundness", src)?;
    assert_eq!(res["asyncIdVal"], 42);
    assert_eq!(res["namedWithCtxHof"], 15);
    assert_eq!(res["unannotClosureAsk"], 42);
    assert_eq!(res["unannotClosurePure"], 43);
    assert_eq!(res["asyncRetAdapt"], 42);
    assert_eq!(res["asyncDirectCoerce"], 100);
    assert_eq!(res["forwardPoly"], 77);
    assert_eq!(res["provideEscForward"], 93);
    assert_eq!(res["invokeRunThunkAsk"], 42);
    assert_eq!(res["invokeRunThunkPure"], 99);
    Ok(())
}

#[test]
fn e2e_slice_b_analysis_exhaustiveness_neg_zero_and_comptime_opaque()
-> Result<(), Box<dyn std::error::Error>> {
    // Tests Issue #24 (Slice B) fixes:
    // 1. Recursive variants (`Nat` with `#Succ` before `#Zero` and `List = Option<(Int, List)>`
    //    with built-in `#Some` before `#None`) do not stack-overflow in `find_witness`.
    // 2. `-0.0` vs `+0.0` float pattern matching canonicalizes `-0.0` to `+0.0` so decision trees
    //    match consistently with JS `===`.
    // 3. `fn<comptime U: type>` matching its own module's `opaque type` (both inline `mod` and
    //    cross-file!) does not emit a false `E0410`.
    // 4. Positive `Task` Must-Use flows (tuple/record carry preservation and valid inner `try`)
    //    compile and run with zero false positives.
    let src = r#"
type Nat = [#Succ(Nat) | #Zero];
type IntList = Option<(Int, IntList)>;

fn natToInt(n: Nat) -> Int {
  match n {
    #Zero => 0,
    #Succ(prev) => 1 + natToInt(prev),
  }
}

fn sumList(xs: IntList) -> Int {
  match xs {
    #None => 0,
    #Some((head, tail)) => head + sumList(tail),
  }
}

fn matchNegZeroTuple(pair: (Float, Int)) -> Int {
  match pair {
    (-0.0, 2) => 1,
    (0.0, 1) => 2,
    _ => 3,
  }
}

fn matchNegZeroBool(pair: (Float, Bool)) -> Int {
  match pair {
    (0.0, true) => 1,
    (-0.0, false) => 2,
    _ => 3,
  }
}

mod SecretBox {
  pub opaque type Secret = [#A(Int) | #B(Int)];

  pub fn mkA(n: Int) -> Secret {
    #A(n)
  }

  pub fn mkB(n: Int) -> Secret {
    #B(n)
  }

  pub fn inspect<comptime U: type>(s: Secret, _u: U) -> Int {
    match s {
      #A(n) => n + 10,
      #B(n) => n + 20,
    }
  }
}

async fn work(n: Int) -> Int {
  n
}

async fn shortCircuitDivergeOk(flag: Bool) -> Int ! { Throw<[#Boom]> } {
  let mut t = work(1);
  let _ = await t;
  let _ = flag && {
    t = work(2);
    throw #Boom;
    true
  };
  0
}

async fn mustUsePositiveFlows() -> Int {
  let t1 = work(10);
  let pair = (() => t1, 99);
  let (f1, _) = pair;
  let a = await f1();

  let t2 = work(20);
  let r = { f: () => t2, x: 1 };
  let r2 = { ...r, x: 2 };
  let b = await r2.f();

  let c = try {
    let t3 = work(12);
    let inner = try {
      throw #InnerErr;
      0
    } catch _ {
      #InnerErr => 5,
    };
    let val = (await t3) + inner;
    if false {
      throw #OuterErr;
    }
    val
  } catch _ {
    #OuterErr => -1,
  };

  // Positive: nested closure returning closure properly consumed
  let t4 = work(3);
  let make = () => () => t4;
  let f4 = make();
  let d = await f4();

  // Positive: stale carry cleared on consume before branch merge (Reviewer #6)
  let t5 = work(4);
  let t6 = work(6);
  let mut p = (() => t5, () => work(0));
  let (f5, _) = p;
  let e1 = await f5();
  if true {
    p = (() => work(0), () => t6);
  } else {
    let _ = await t6;
  }
  let (_, f6) = p;
  let e2 = await f6();

  // Positive: short-circuit `&&` with diverging RHS does not pollute post-state (Reviewer #7)
  let e3 = try {
    await shortCircuitDivergeOk(false)
  } catch _ {
    #Boom => -1,
  };

  a + b + c + d + e1 + e2 + e3
}

pub async fn main() -> {
  nat3: Int,
  listSum: Int,
  negZero1: Int,
  negZero2: Int,
  negZero3: Int,
  opaqueComptimeA: Int,
  opaqueComptimeB: Int,
  mustUseSum: Int,
} {
  let n3: Nat = #Succ(#Succ(#Succ(#Zero)));
  let xs: IntList = #Some((10, #Some((20, #Some((12, #None))))));
  {
    nat3: natToInt(n3),
    listSum: sumList(xs),
    negZero1: matchNegZeroTuple((0.0, 1)),
    negZero2: matchNegZeroTuple((-0.0, 1)),
    negZero3: matchNegZeroBool((-0.0, false)),
    opaqueComptimeA: SecretBox::inspect<String>(SecretBox::mkA(5), "ok"),
    opaqueComptimeB: SecretBox::inspect<Bool>(SecretBox::mkB(7), true),
    mustUseSum: await mustUsePositiveFlows(),
  }
}
"#;
    let res = run_yuzu_e2e("slice_b_analysis_soundness", src)?;
    assert_eq!(res["nat3"], 3);
    assert_eq!(res["listSum"], 42);
    assert_eq!(res["negZero1"], 2);
    assert_eq!(res["negZero2"], 2);
    assert_eq!(res["negZero3"], 2);
    assert_eq!(res["opaqueComptimeA"], 15);
    assert_eq!(res["opaqueComptimeB"], 27);
    assert_eq!(res["mustUseSum"], 60);

    // Also test cross-file `fn<comptime U: type>` matching its own file's `opaque type`!
    let tmp = std::env::temp_dir().join(format!(
        "yuzu_slice_b_crossfile_opaque_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(tmp.join("src"))?;
    fs::write(
        tmp.join("yuzu.json"),
        r#"{ "name": "slice_b_opaque", "version": "0.1.0" }"#,
    )?;
    fs::write(
        tmp.join("src/secret.yuzu"),
        r#"
pub opaque type Token = [#Valid(Int) | #Expired];

pub fn makeValid(n: Int) -> Token {
  #Valid(n)
}

pub fn unwrapWith<comptime T: type>(tok: Token, _extra: T) -> Int {
  match tok {
    #Valid(n) => n,
    #Expired => -1,
  }
}
"#,
    )?;
    fs::write(
        tmp.join("src/main.yuzu"),
        r#"
from "./secret.yuzu" use { makeValid, unwrapWith };

pub fn main() -> Int {
  unwrapWith<String>(makeValid(88), "tag")
}
"#,
    )?;
    let out_dir = tmp.join("dist");
    let (proj_res, mjs_path) = build_file(&tmp.join("src/main.yuzu"), &out_dir)?;
    assert!(
        !proj_res.has_errors(),
        "unexpected errors in cross-file comptime opaque match: {:?}",
        proj_res.diagnostics
    );
    let mjs_path = mjs_path.ok_or("missing main.mjs")?;
    let output = Command::new("node")
        .arg("--input-type=module")
        .arg("-e")
        .arg(format!(
            "import {{ main }} from {}; console.log(JSON.stringify(main()));",
            serde_json::to_string(&mjs_path.display().to_string())?
        ))
        .output()?;
    assert!(
        output.status.success(),
        "node failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let val: serde_json::Value = serde_json::from_slice(&output.stdout)?;
    assert_eq!(val, 88);
    let _ = fs::remove_dir_all(&tmp);
    Ok(())
}

#[test]
fn e2e_slice_c_codegen_runtime_and_driver_soundness() -> Result<(), Box<dyn std::error::Error>> {
    // Tests all 7 Issue #25 (Slice C) fixes end-to-end on Node.js:
    // 1. EffectAdapt eager hoisting (await Member, side-effecting Member, let mut Local, try/catch).
    // 2. Local `pub use FileMod` (root + inline mod + transitive re-export).
    // 3. Left-to-right evaluation order (Binary, Call, Tuple, Array, Record).
    // 4. Nested `while` condition `break` & `continue` targeting outer `while` / `for`.
    // 5. `extern fn` wrapper `JsError` soundness (undeclared $yuzuThrow wrapped, declared passed through).
    // 6. Inline `mod` forward/parent/cyclic `pub use` (no driver stack overflow, no JS TDZ, no `Object` shadow).
    // 7. `$yuzuEq` NaN referential transparency (`xs == xs` false for `[NaN]`, `{ x: NaN }`, `Dict`).
    let single_src = r#"
// 6. Forward, parent, and mutually cyclic inline `mod` `pub use`, plus `Object` shadowing
pub const Object: Int = 99;

pub mod FwdA {
  pub use FwdB;
}
pub mod FwdB {
  pub fn hi() -> Int {
    11
  }
}

pub mod Parent {
  pub fn hi() -> Int {
    22
  }
  pub mod Inner {
    pub use Parent;
  }
}

pub mod CycA {
  pub use CycB;
  pub fn a() -> Int {
    3
  }
}
pub mod CycB {
  pub use CycA;
  pub fn b() -> Int {
    4
  }
}

async fn makeFnBox() -> { f: (Int) -> Int } {
  { f: (x: Int) => x + 5 }
}

fn failFnBox() -> { f: (Int) -> Int } ! { Throw<[#BoxErr]> } {
  throw #BoxErr;
}

fn failFirst() -> Int ! { Throw<[#First]> } {
  throw #First;
}

fn add2(a: Int, b: Int) -> Int {
  a + b
}

pub async fn main() -> {
  adaptAwait: Int,
  adaptOnceCount: Int,
  adaptMutLocal: Int,
  adaptTryEager: Int,
  evalBin: Int,
  evalBinThrowFirst: Int,
  evalCallArg: Int,
  evalCallCallee: Int,
  evalTuple: Int,
  evalArray: Int,
  evalRecord: Int,
  evalSpread: Int,
  whileCondContinue: Int,
  whileCondBreak: Int,
  forWhileMixed: Int,
  nestedWhileCondBreak: Int,
  modSum: Int,
  nanArrSelfEq: Bool,
  nanArrSelfNeq: Bool,
  nanRecSelfEq: Bool,
  nanDictSelfEq: Bool,
  negZeroArrEq: Bool,
} {
  // 1a. `await` inside Member expression adapted by EffectAdapt
  let adaptedFromAwait: (Int) -> Int ! { Ask<{ k: Int }> } = (await makeFnBox()).f;
  let adaptAwait = provide { k: 1 } { adaptedFromAwait(10) };

  // 1b. Side-effecting Member expression evaluated ONCE (not per call!)
  let mut sideCount = 0;
  let mkBox = () => {
    sideCount = sideCount + 1;
    { f: (x: Int) => x + 1 }
  };
  let adaptedOnce: (Int) -> Int ! { Ask<{ k: Int }> } = (mkBox()).f;
  let _ = provide { k: 1 } { adaptedOnce(1) + adaptedOnce(2) + adaptedOnce(3) };
  let adaptOnceCount = sideCount;

  // 1c. `let mut` local hoisted eagerly before mutation
  let mut fnVar = (x: Int) => x + 1;
  let adaptedMut: (Int) -> Int ! { Ask<{ k: Int }> } = fnVar;
  fnVar = (x: Int) => x + 100;
  let adaptMutLocal = provide { k: 1 } { adaptedMut(1) };

  // 1d. Throwing Member expression evaluated eagerly inside `try`
  let adaptTryEager = try {
    let g: (Int) -> Int ! { Ask<{ k: Int }> } = (failFnBox()).f;
    provide { k: 1 } { g(1) }
  } catch _ {
    #BoxErr => 77,
  };

  // 3. Left-to-right evaluation order
  let mut x1 = 1;
  let evalBin = x1 + { x1 = 10; 2 };

  let evalBinThrowFirst = try {
    failFirst() + { throw #Second; 1 }
  } catch _ {
    #First => 1,
    #Second => 2,
  };

  let mut x2 = 1;
  let evalCallArg = add2(x2, { x2 = 10; 2 });

  let mut cf = (v: Int) => v + 10;
  let evalCallCallee = cf({ cf = (v: Int) => v + 100; 5 });

  let mut x3 = 1;
  let (t0, t1) = (x3, { x3 = 10; 2 });
  let evalTuple = t0 * 10 + t1;

  let mut x4 = 1;
  let arr = [x4, { x4 = 10; 2 }];
  let evalArray = match arr {
    _ => {
      let mut s = 0;
      for v in arr {
        s = s * 10 + v;
      }
      s
    }
  };

  let mut x5 = 1;
  let rec = { a: x5, b: { x5 = 10; 2 } };
  let evalRecord = rec.a * 10 + rec.b;

  let mut baseRec = { a: 1, b: 2 };
  let spRec = { ...baseRec, a: { baseRec = { a: 99, b: 88 }; 5 } };
  let evalSpread = spRec.a * 10 + spRec.b;

  // 4. Nested `while` condition `break` & `continue`
  let mut sumCont = 0;
  let mut ic = 0;
  while ic < 3 {
    ic = ic + 1;
    while {
      if ic == 2 {
        continue;
      }
      false
    } {
      sumCont = sumCont + 100;
    }
    sumCont = sumCont + ic;
  }

  let mut sumBrk = 0;
  let mut ib = 0;
  while ib < 5 {
    ib = ib + 1;
    while {
      if ib == 2 {
        break;
      }
      false
    } {
      sumBrk = sumBrk + 100;
    }
    sumBrk = sumBrk + ib;
  }

  // Mixed: outer `for`, inner `while` with outer `continue` in cond AND inner `continue` in body
  let mut mixedAcc = 0;
  for ox in [1, 2, 3] {
    let mut j = 0;
    while {
      if ox == 2 && j == 1 {
        continue;
      }
      j < 2
    } {
      j = j + 1;
      if ox == 1 && j == 1 {
        continue;
      }
      mixedAcc = mixedAcc + ox * 10 + j;
    }
    mixedAcc = mixedAcc + 1;
  }
  // ox=1: j=1 inner-continue, j=2 adds 12, after while adds 1 => 13
  // ox=2: j=1 adds 21, cond on j=1 outer-continues (skips +1!) => 34
  // ox=3: j=1 adds 31, j=2 adds 32, after while adds 1 => 98

  // Doubly nested `while` cond breaking outer `for`
  let mut dblSum = 0;
  for dx in [1, 2, 3] {
    while {
      while {
        if dx == 2 {
          break;
        }
        false
      } {}
      false
    } {}
    dblSum = dblSum + dx;
  }

  // 7. `$yuzuEq` NaN referential transparency
  let nan = 0.0 / 0.0;
  let nanArr = [nan];
  let nanRec = { v: nan };
  let nanDict = Dict::set(Dict::empty(), "k", nan);
  let zArr = [1.0, -0.0];

  {
    adaptAwait,
    adaptOnceCount,
    adaptMutLocal,
    adaptTryEager,
    evalBin,
    evalBinThrowFirst,
    evalCallArg,
    evalCallCallee,
    evalTuple,
    evalArray,
    evalRecord,
    evalSpread,
    whileCondContinue: sumCont,
    whileCondBreak: sumBrk,
    forWhileMixed: mixedAcc,
    nestedWhileCondBreak: dblSum,
    modSum: FwdA::FwdB::hi() + Parent::Inner::Parent::hi() + CycA::CycB::CycA::a() + CycB::CycA::CycB::b() + Object,
    nanArrSelfEq: nanArr == nanArr,
    nanArrSelfNeq: nanArr != nanArr,
    nanRecSelfEq: nanRec == nanRec,
    nanDictSelfEq: nanDict == nanDict,
    negZeroArrEq: zArr == [1.0, 0.0],
  }
}
"#;
    let res = run_yuzu_e2e("slice_c_single_file", single_src)?;
    assert_eq!(res["adaptAwait"], 15);
    assert_eq!(res["adaptOnceCount"], 1);
    assert_eq!(res["adaptMutLocal"], 2);
    assert_eq!(res["adaptTryEager"], 77);
    assert_eq!(res["evalBin"], 3);
    assert_eq!(res["evalBinThrowFirst"], 1);
    assert_eq!(res["evalCallArg"], 3);
    assert_eq!(res["evalCallCallee"], 15);
    assert_eq!(res["evalTuple"], 12);
    assert_eq!(res["evalArray"], 12);
    assert_eq!(res["evalRecord"], 12);
    assert_eq!(res["evalSpread"], 52);
    assert_eq!(res["whileCondContinue"], 4);
    assert_eq!(res["whileCondBreak"], 1);
    assert_eq!(res["forWhileMixed"], 98);
    assert_eq!(res["nestedWhileCondBreak"], 1);
    assert_eq!(res["modSum"], 139);
    assert_eq!(res["nanArrSelfEq"], false);
    assert_eq!(res["nanArrSelfNeq"], true);
    assert_eq!(res["nanRecSelfEq"], false);
    assert_eq!(res["nanDictSelfEq"], false);
    assert_eq!(res["negZeroArrEq"], true);

    // Multi-file project testing:
    // - #2: local `pub use FileMod` (root + inline mod + transitive re-export + direct ESM import)
    // - #5: `extern fn` wrapper JsError soundness (undeclared $yuzuThrow wrapped vs declared tag pass-through)
    // - #6: cross-file cyclic inline `mod` export table (no stack overflow, no JS TDZ)
    let tmp = std::env::temp_dir().join(format!("yuzu_slice_c_multifile_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(tmp.join("src"))?;
    fs::write(
        tmp.join("yuzu.json"),
        r#"{ "name": "slice_c_multi", "version": "0.1.0" }"#,
    )?;
    fs::write(
        tmp.join("src/a.yuzu"),
        r#"
pub fn hi() -> Int {
  7
}

pub mod CycX {
  pub use CycY;
  pub fn x() -> Int {
    10
  }
}

pub mod CycY {
  pub use CycX;
  pub fn y() -> Int {
    20
  }
}
"#,
    )?;
    fs::write(
        tmp.join("src/b.yuzu"),
        r#"
from "./a.yuzu" use A;
pub use A as ReA;

pub mod Wrap {
  pub use A;
}
"#,
    )?;
    fs::write(
        tmp.join("src/c.yuzu"),
        r#"
pub from "./b.yuzu" use { ReA };
"#,
    )?;
    let out_dir = tmp.join("dist");
    fs::create_dir_all(&out_dir)?;
    fs::write(
        out_dir.join("ffi_helper.mjs"),
        r#"
export function throwUndeclaredYuzu() {
  throw Object.defineProperty({ type: "Boom" }, "$yuzuThrow", { value: true, enumerable: false });
}
export function invokeCb(cb) {
  return cb();
}
export function invokePolyWithJsErr(cb) {
  return cb();
}
export function throwRawJsError(_cb) {
  throw new TypeError("unexpected JS bug");
}
export function throwRawWithJsErr(_cb) {
  throw new TypeError("unexpected JS bug");
}
"#,
    )?;
    fs::write(
        tmp.join("src/main.yuzu"),
        r#"
from "std:ffi" use Unknown;
from "./b.yuzu" use { ReA, Wrap };
from "./c.yuzu" use { ReA as ReA2 };

from "./ffi_helper.mjs" extern {
  fn throwUndeclaredYuzu() -> Int ! { Throw<[#JsError(Unknown)]> };
  fn invokeCb(cb: () -> Int ! { Throw<[#Allowed]> }) -> Int ! { Throw<[#JsError(Unknown) | #Allowed]> };
  fn throwRawJsError<..V>(cb: () -> Int ! { Throw<[..V]> }) -> Int ! { Throw<[..V]> };
  fn invokePolyWithJsErr<..V>(cb: () -> Int ! { Throw<[..V]> }) -> Int ! { Throw<[#JsError(Unknown) | ..V]> };
  fn throwRawWithJsErr<..V>(cb: () -> Int ! { Throw<[..V]> }) -> Int ! { Throw<[#JsError(Unknown) | ..V]> };
}

pub fn callPolyNoJsErr() -> Int {
  try {
    throwRawJsError(() => { throw #MyErr; 0 })
  } catch _ {
    #MyErr => 42,
  }
}

pub fn main() -> {
  reexpSum: Int,
  cycSum: Int,
  undeclaredCaughtAsJsErr: Int,
  declaredPassedThrough: Int,
  polyWithJsErrCatchesJs: Int,
  polyWithJsErrPassesYuzu: Int,
} {
  let reexpSum = ReA::hi() + Wrap::A::hi() + ReA2::hi();
  let cycSum = ReA::CycX::x() + Wrap::A::CycY::CycX::CycY::y();
  let undeclaredCaughtAsJsErr = try {
    throwUndeclaredYuzu()
  } catch _ {
    #JsError(_) => 101,
  };
  let declaredPassedThrough = try {
    invokeCb(() => { throw #Allowed; 0 })
  } catch _ {
    #Allowed => 202,
    #JsError(_) => -1,
  };
  let polyWithJsErrCatchesJs = try {
    throwRawWithJsErr(() => { throw #MyErr; 0 })
  } catch _ {
    #JsError(_) => 303,
    #MyErr => -1,
  };
  let polyWithJsErrPassesYuzu = try {
    invokePolyWithJsErr(() => { throw #MyErr; 0 })
  } catch _ {
    #MyErr => 404,
    #JsError(_) => -1,
  };
  {
    reexpSum,
    cycSum,
    undeclaredCaughtAsJsErr,
    declaredPassedThrough,
    polyWithJsErrCatchesJs,
    polyWithJsErrPassesYuzu,
  }
}
"#,
    )?;
    let (proj_res, mjs_path) = build_file(&tmp.join("src/main.yuzu"), &out_dir)?;
    assert!(
        !proj_res.has_errors(),
        "unexpected errors in Slice C multi-file project: {:?}",
        proj_res.diagnostics
    );
    let mjs_path = mjs_path.ok_or("missing main.mjs")?;
    let b_mjs_path = out_dir.join("b.mjs");
    let runner = format!(
        "import {{ main, callPolyNoJsErr }} from {}; import {{ ReA, Wrap }} from {}; let rawErrName = null; try {{ callPolyNoJsErr(); }} catch (e) {{ rawErrName = e instanceof TypeError && e.$yuzuThrow !== true ? e.name : String(e); }} console.log(JSON.stringify({{ main: main(), directReA: ReA.hi(), directWrapA: Wrap.A.hi(), rawErrName }}));",
        serde_json::to_string(&mjs_path.display().to_string())?,
        serde_json::to_string(&b_mjs_path.display().to_string())?,
    );
    let output = Command::new("node")
        .args([
            "--unhandled-rejections=throw",
            "--input-type=module",
            "-e",
            &runner,
        ])
        .output()?;
    assert!(
        output.status.success(),
        "node failed for Slice C multi-file:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let multi_val: serde_json::Value =
        serde_json::from_str(String::from_utf8_lossy(&output.stdout).trim())?;
    assert_eq!(multi_val["main"]["reexpSum"], 21);
    assert_eq!(multi_val["main"]["cycSum"], 30);
    assert_eq!(multi_val["main"]["undeclaredCaughtAsJsErr"], 101);
    assert_eq!(multi_val["main"]["declaredPassedThrough"], 202);
    assert_eq!(multi_val["main"]["polyWithJsErrCatchesJs"], 303);
    assert_eq!(multi_val["main"]["polyWithJsErrPassesYuzu"], 404);
    assert_eq!(multi_val["rawErrName"], "TypeError");
    assert_eq!(multi_val["directReA"], 7);
    assert_eq!(multi_val["directWrapA"], 7);
    let _ = fs::remove_dir_all(&tmp);
    Ok(())
}

#[test]
fn e2e_slice_d_frontend_and_resolver_correctness() -> Result<(), Box<dyn std::error::Error>> {
    // Tests Issue #26 (Slice D) fixes end-to-end on Node.js:
    // 1. Parser lookahead `a < b && c > (1 + 2)` parsed as comparison (not generic call).
    // 2. Match guard `y if (y) => 1` & `y if flag && (y) => 1` parsed cleanly while still allowing
    //    real closures inside nested calls/parens (`y if apply((z) => z, y) => 1`).
    // 3. Runtime locals/params with same name as a type (`fn make(User: Int) -> User`) do not
    //    shadow module-level type names in type annotations.
    // 4. Multi-file `pub from "std:*" use ...` re-exports (module, type, fn), non-module
    //    intermediate segment rejection (`E0200`), and private std import enforcement (`E0203`).
    let single_src = r#"
from "std:type" use Type;
from "std:json" use Json;
from "std:async" use { all };

type User = { id: Int };
type Inner = String;
type Payload = String;
type FieldTy = String;

fn makeUser(User: Int) -> User {
  let u: User = { id: User };
  u
}

fn runtimeTyFieldNoShadow(r: { ty: Int }) -> Int {
  let User = r.ty;
  let u: User = { id: User };
  let { ty: User } = r;
  let u2: User = { id: User + 1 };
  u.id + u2.id
}

fn unwrapComptimeLocalShadow<comptime T: type>(v: Int) -> Int {
  let Inner = Type::inner(T);
  let x: Inner = v;
  x
}

fn variantPayloadTyShadow<comptime T: type>(v: Int) -> Int {
  let mut out = 0;
  comptime for variant in Type::variants(T) {
    comptime if variant.hasPayload {
      let Payload = variant.payloadTy;
      let tmp: Payload = v;
      out = out + tmp;
    }
  }
  out
}

fn recordFieldTyShadow<comptime T: type>(v: Int) -> Int {
  let mut out = 0;
  comptime for f in Type::fields(T) {
    let FieldTy = f.ty;
    let tmp: FieldTy = v;
    out = out + tmp;
  }
  out
}

mod InnerShadowStd {
  pub mod Json {
    pub type Value = Int;
    pub fn decode(x: Int) -> Int {
      x + 1
    }
  }
  pub fn testJson(v: Json::Value) -> Int {
    Json::decode(v)
  }

  fn all(x: Int) -> Int {
    x + 2
  }
  pub fn testAll() -> Int {
    all(40)
  }
}

fn idGeneric<T>(x: T) -> T {
  x
}

fn applyBool(f: (Bool) -> Bool, b: Bool) -> Bool {
  f(b)
}

fn guardParen(x: Bool) -> Int {
  match x {
    y if (y) => 10,
    _ => 20,
  }
}

fn guardAndParen(flag: Bool, x: Bool) -> Int {
  match x {
    y if flag && (y) => 30,
    _ => 40,
  }
}

fn guardWithNestedClosure(x: Bool) -> Int {
  match x {
    y if applyBool((z: Bool) => z, y) => 50,
    _ => 60,
  }
}

fn guardNestedMatchClosure(x: Bool) -> Int {
  match x {
    y if match y { true => (z: Bool) => z, false => (z: Bool) => !z } |> applyBool(y) => 70,
    _ => 80,
  }
}

fn guardMatchScrutineeClosure(x: Bool) -> Int {
  match x {
    y if match (z: Bool) => z { f => f(y) } => 110,
    _ => 120,
  }
}

fn headerNestedMatchBraceClosure(x: Bool) -> Int {
  if match x { true => (z: Bool) { z }, false => (z: Bool) { !z } } |> applyBool(x) {
    90
  } else {
    91
  }
}

pub fn main() -> {
  cmpOk: Bool,
  cmpFalse: Bool,
  recCmpX: Bool,
  recCmpY: Bool,
  genCall: Int,
  userId: Int,
  runtimeTyNoShadow: Int,
  comptimeLocalShadow: Int,
  payloadTyShadow: Int,
  fieldTyShadow: Int,
  shadowStdJson: Int,
  shadowStdAll: Int,
  g1True: Int,
  g1False: Int,
  g2True: Int,
  g2False: Int,
  g3True: Int,
  g3False: Int,
  g4Nested: Int,
  g5ScrutineeClosureTrue: Int,
  g5ScrutineeClosureFalse: Int,
  headerNested: Int,
} {
  let a = 1;
  let b = 2;
  let c = 5;
  let cmpOk = a < b && c > (1 + 2);
  let cmpFalse = a < b && c > (3 + 4);
  let recCmp = { x: a < b, y: c > (1 + 2) };
  let genCall = idGeneric<Int>(77);
  let u = makeUser(42);
  {
    cmpOk,
    cmpFalse,
    recCmpX: recCmp.x,
    recCmpY: recCmp.y,
    genCall,
    userId: u.id,
    runtimeTyNoShadow: runtimeTyFieldNoShadow({ ty: 20 }),
    comptimeLocalShadow: unwrapComptimeLocalShadow<Option<Int>>(55),
    payloadTyShadow: variantPayloadTyShadow<[#None | #Some(Int)]>(33),
    fieldTyShadow: recordFieldTyShadow<{ a: Int, b: Int }>(15),
    shadowStdJson: InnerShadowStd::testJson(40),
    shadowStdAll: InnerShadowStd::testAll(),
    g1True: guardParen(true),
    g1False: guardParen(false),
    g2True: guardAndParen(true, true),
    g2False: guardAndParen(false, true),
    g3True: guardWithNestedClosure(true),
    g3False: guardWithNestedClosure(false),
    g4Nested: guardNestedMatchClosure(false),
    g5ScrutineeClosureTrue: guardMatchScrutineeClosure(true),
    g5ScrutineeClosureFalse: guardMatchScrutineeClosure(false),
    headerNested: headerNestedMatchBraceClosure(false),
  }
}
"#;
    let res = run_yuzu_e2e("slice_d_single_file", single_src)?;
    assert_eq!(res["cmpOk"], true);
    assert_eq!(res["cmpFalse"], false);
    assert_eq!(res["recCmpX"], true);
    assert_eq!(res["recCmpY"], true);
    assert_eq!(res["genCall"], 77);
    assert_eq!(res["userId"], 42);
    assert_eq!(res["runtimeTyNoShadow"], 41);
    assert_eq!(res["comptimeLocalShadow"], 55);
    assert_eq!(res["payloadTyShadow"], 33);
    assert_eq!(res["fieldTyShadow"], 30);
    assert_eq!(res["shadowStdJson"], 41);
    assert_eq!(res["shadowStdAll"], 42);
    assert_eq!(res["g1True"], 10);
    assert_eq!(res["g1False"], 20);
    assert_eq!(res["g2True"], 30);
    assert_eq!(res["g2False"], 40);
    assert_eq!(res["g3True"], 50);
    assert_eq!(res["g3False"], 60);
    assert_eq!(res["g4Nested"], 70);
    assert_eq!(res["g5ScrutineeClosureTrue"], 110);
    assert_eq!(res["g5ScrutineeClosureFalse"], 120);
    assert_eq!(res["headerNested"], 90);

    // Multi-file tests: `pub from "std:*" use ...` re-exports, non-module segment E0200, private std E0203
    let tmp = std::env::temp_dir().join(format!("yuzu_slice_d_multifile_{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(tmp.join("src"))?;
    fs::write(
        tmp.join("yuzu.json"),
        r#"{ "name": "slice_d_multi", "version": "0.1.0" }"#,
    )?;
    fs::write(
        tmp.join("src/std_reexp.yuzu"),
        r#"
pub from "std:json" use Json;
pub from "std:ffi" use Unknown;
pub from "std:async" use { all };
from "std:json" use Json as PrivateJson;

pub fn notAMod() -> Int {
  1
}

pub mod StdBox {
  pub from "std:json" use Json;
  pub from "std:ffi" use Unknown;
}
"#,
    )?;
    fs::write(
        tmp.join("src/main.yuzu"),
        r#"
from "./std_reexp.yuzu" use { Json, Unknown, all, StdBox };

async fn work(n: Int) -> Int {
  n * 2
}

fn acceptUnknown(_x: Unknown) -> Int {
  9
}

pub async fn main() -> {
  encoded: String,
  decoded: Int,
  allSum: Int,
  boxDecoded: Int,
} {
  let encoded = Json::encode<Int>(42);
  let decoded = try {
    Json::decode<Int>(encoded)
  } catch _ {
    _ => -1,
  };
  let boxDecoded = try {
    StdBox::Json::decode<Int>("99")
  } catch _ {
    _ => -1,
  };
  let xs = await all([work(3), work(4)]);
  let mut allSum = 0;
  for v in xs {
    allSum = allSum + v;
  }
  {
    encoded,
    decoded,
    allSum,
    boxDecoded,
  }
}
"#,
    )?;
    let out_dir = tmp.join("dist");
    let (proj_res, mjs_path) = build_file(&tmp.join("src/main.yuzu"), &out_dir)?;
    assert!(
        !proj_res.has_errors(),
        "unexpected errors in Slice D multi-file std reexport project: {:?}",
        proj_res.diagnostics
    );
    let mjs_path = mjs_path.ok_or("missing main.mjs")?;
    let runner = format!(
        "import {{ main }} from {}; const r = await main(); console.log(JSON.stringify(r));",
        serde_json::to_string(&mjs_path.display().to_string())?
    );
    let output = Command::new("node")
        .args([
            "--unhandled-rejections=throw",
            "--input-type=module",
            "-e",
            &runner,
        ])
        .output()?;
    assert!(
        output.status.success(),
        "node failed for Slice D multi-file:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let val: serde_json::Value =
        serde_json::from_str(String::from_utf8_lossy(&output.stdout).trim())?;
    assert_eq!(val["encoded"], "42");
    assert_eq!(val["decoded"], 42);
    assert_eq!(val["allSum"], 14);
    assert_eq!(val["boxDecoded"], 99);

    // Negative test 1: `from "./std_reexp.yuzu" use notAMod::notAMod;` must reject non-module segment with E0200
    fs::write(
        tmp.join("src/bad_seg.yuzu"),
        r#"
from "./std_reexp.yuzu" use notAMod::notAMod;
pub fn main() -> Int { 0 }
"#,
    )?;
    let bad_seg_res = yuzu_driver::compile_project_entry(&tmp.join("src/bad_seg.yuzu"), false)?;
    assert!(
        bad_seg_res
            .diagnostics
            .iter()
            .any(|d| d.code == yuzu_diagnostics::ErrorCode::E0200),
        "expected E0200 for non-module intermediate segment in `from ... use a::b`, got: {:?}",
        bad_seg_res.diagnostics
    );

    // Negative test 2: importing private `from "std:json" use Json as PrivateJson` must fail with E0203
    fs::write(
        tmp.join("src/bad_priv_std.yuzu"),
        r#"
from "./std_reexp.yuzu" use { PrivateJson };
pub fn main() -> Int { 0 }
"#,
    )?;
    let bad_priv_res =
        yuzu_driver::compile_project_entry(&tmp.join("src/bad_priv_std.yuzu"), false)?;
    assert!(
        bad_priv_res
            .diagnostics
            .iter()
            .any(|d| d.code == yuzu_diagnostics::ErrorCode::E0203),
        "expected E0203 for private std import re-access, got: {:?}",
        bad_priv_res.diagnostics
    );

    let _ = fs::remove_dir_all(&tmp);
    Ok(())
}

#[test]
fn e2e_slice_e_pragmatic_type_safety_and_int_div() -> Result<(), Box<dyn std::error::Error>> {
    // Tests Issue #31 (Slice E):
    // 1. Gleam-style `Int / Int` (truncating toward zero, division by 0 yields 0) in both CTFE & runtime.
    // 2. `detach` keyword removed (usable as an ordinary identifier).
    // 3. `Task<T, E>` Must-Use (`E0430`) removed (unawaited tasks compile & run safely).
    // 4. `pub fn main` / `pub async fn main` allows unhandled `Throw` (while helper fns still require E0402).
    // 5. JSON `null` collision ban removed (`Option<Option<Int>>`, `Option<Json::Value>`, `Option<Float>` with NaN).
    let src = r#"
from "std:json" use Json;

const CT_POS: Int = 7 / 2;
const CT_NEG_A: Int = -7 / 2;
const CT_NEG_B: Int = 7 / -2;
const CT_NEG_BOTH: Int = -7 / -2;
const CT_NEG_ZERO: Int = -1 / 2;
const CT_DIV_ZERO: Int = 42 / 0;

async fn bgWork(x: Int) -> Int ! { Throw<[#BgFail]> } {
  if x < 0 {
    throw #BgFail;
  }
  x + 1
}

fn divRt(a: Int, b: Int) -> Int {
  a / b
}

pub async fn main() -> {
  ctPos: Int,
  ctNegA: Int,
  ctNegB: Int,
  ctNegBoth: Int,
  ctNegZero: Int,
  ctDivZero: Int,
  rtPos: Int,
  rtNegA: Int,
  rtNegB: Int,
  rtNegBoth: Int,
  rtNegZero: Int,
  rtDivZero: Int,
  detachIdent: Int,
  optOptJson: String,
  optOptDecodedSome: Int,
  optOptDecodedNull: Bool,
  optJsonValEnc: String,
  optFloatNanIsNone: Bool,
  mainUnhandledDecode: Int,
} {
  // Unawaited tasks (including throwing background tasks) do not trigger E0430 or crash Node.js
  bgWork(1);
  let _ = bgWork(-1);
  let _unawaited = bgWork(2);

  // `detach` is now an ordinary identifier
  let detach = 123;

  // `Option<Option<Int>>` and `Option<Json::Value>` JSON encode/decode work without null-collision error
  let optOptJson = Json::encode<Option<Option<Int>>>(#Some(#Some(9)));
  let decodedSome = Json::decode<Option<Option<Int>>>("9");
  let optOptDecodedSome = match decodedSome {
    #Some(#Some(n)) => n,
    _ => -1,
  };
  let decodedNull = Json::decode<Option<Option<Int>>>("null");
  let optOptDecodedNull = match decodedNull {
    #None => true,
    _ => false,
  };
  let optJsonValEnc = Json::encode<Option<Json::Value>>(#Some(#Num(3.5)));

  // Non-finite Float encodes to JSON `null` per JS JSON.stringify
  let nanEnc = Json::encode<Option<Float>>(#Some(0.0 / 0.0));
  let optFloatNanIsNone = match Json::decode<Option<Float>>(nanEnc) {
    #None => true,
    #Some(_) => false,
  };

  // Unhandled Throw in `pub async fn main` without `! { Throw<...> }`
  let mainUnhandledDecode = Json::decode<Int>("77");

  {
    ctPos: CT_POS,
    ctNegA: CT_NEG_A,
    ctNegB: CT_NEG_B,
    ctNegBoth: CT_NEG_BOTH,
    ctNegZero: CT_NEG_ZERO,
    ctDivZero: CT_DIV_ZERO,
    rtPos: divRt(7, 2),
    rtNegA: divRt(-7, 2),
    rtNegB: divRt(7, -2),
    rtNegBoth: divRt(-7, -2),
    rtNegZero: divRt(-1, 2),
    rtDivZero: divRt(42, 0),
    detachIdent: detach,
    optOptJson,
    optOptDecodedSome,
    optOptDecodedNull,
    optJsonValEnc,
    optFloatNanIsNone,
    mainUnhandledDecode,
  }
}
"#;
    let res = run_yuzu_e2e("slice_e_pragmatic_type_safety", src)?;
    assert_eq!(res["ctPos"], 3);
    assert_eq!(res["ctNegA"], -3);
    assert_eq!(res["ctNegB"], -3);
    assert_eq!(res["ctNegBoth"], 3);
    assert_eq!(res["ctNegZero"], 0);
    assert_eq!(res["ctDivZero"], 0);
    assert_eq!(res["rtPos"], 3);
    assert_eq!(res["rtNegA"], -3);
    assert_eq!(res["rtNegB"], -3);
    assert_eq!(res["rtNegBoth"], 3);
    assert_eq!(res["rtNegZero"], 0);
    assert_eq!(res["rtDivZero"], 0);
    assert_eq!(res["detachIdent"], 123);
    assert_eq!(res["optOptJson"], "9");
    assert_eq!(res["optOptDecodedSome"], 9);
    assert_eq!(res["optOptDecodedNull"], true);
    assert_eq!(res["optJsonValEnc"], "3.5");
    assert_eq!(res["optFloatNanIsNone"], true);
    assert_eq!(res["mainUnhandledDecode"], 77);
    Ok(())
}

#[test]
fn e2e_slice_f_type_system_and_effect_soundness() -> Result<(), Box<dyn std::error::Error>> {
    // Verifies Slice F fixes end-to-end on Node.js:
    // - Bug #4: Unannotated closure with early `return` of `WithCtx` fn + pure tail adapts ABI cleanly.
    // - Bug #6: `finish_call_expr` returning unpinned `..?ev` polymorphic fn preserves `WithCtx` ABI.
    // - Bug #7: Empty `perform Ask()` in `Ask<{}>` fn receives `{}` (not `undefined`).
    // - Bug #8: Inline `mod` transparent opaque fn ABI + `Ask<OpaqueEnv>` work without false `E0300`.
    // - Bug #11: Subset inclusion `Ask<{ b: Int }> ⊆ Ask<{ a: Int, ..R }>` via HOF.
    // - Bug #12: Pinned `WithCtx` pure fn called via `WithCtx` container/slot executes cleanly.
    // - Bug #13: `let x: Int = throw #Fail; x + 1` binds `x: Int` (not `Never`).
    let src = r#"
// Bug #4: unannotated closure returning WithCtx fn on early return and pure fn on tail
fn askVal() -> Int ! { Ask<{ v: Int }> } {
  let { v } = perform Ask();
  v
}

fn pureVal() -> Int {
  100
}

fn testEarlyReturnClosure(useAsk: Bool) -> Int ! { Ask<{ v: Int }> } {
  let pick = (flag: Bool) => {
    if flag {
      return askVal;
    }
    pureVal
  };
  let f = pick(useAsk);
  f()
}

// Bug #6: `finish_call_expr` returning an unpinned `..?ev` polymorphic function
fn idPolyFn<..E>(f: () -> Int ! { ..E }) -> () -> Int ! { ..E } {
  f
}

fn testFinishCallUnpinned() -> Int ! { Ask<{ v: Int }> } {
  let apply = (f) => {
    let g = idPolyFn(f);
    g()
  };
  apply(askVal)
}

// Bug #7: empty `perform Ask()` returns an object (not `undefined`)
fn emptyAsk() -> {} ! { Ask<{}> } {
  perform Ask()
}

fn testEmptyAsk() -> Int {
  provide {} {
    let r = { ...emptyAsk(), ok: 42 };
    r.ok
  }
}

// Bug #8: inline `mod` transparent opaque function ABI + `Ask<OpaqueEnv>`
mod InlineOpaque {
  pub opaque type Env = { bonus: Int };
  pub opaque type Getter = () -> Int ! { Ask<Env> };

  pub fn makeEnv(bonus: Int) -> Env {
    { bonus }
  }

  pub fn makeGetter() -> Getter {
    () => {
      let { bonus } = perform Ask();
      bonus + 1
    }
  }

  pub fn runGetter(g: Getter, env: Env) -> Int {
    provide env {
      g()
    }
  }
}

// Bug #11: subset inclusion `Ask<{ b: Int }> ⊆ Ask<{ a: Int, ..R }>`
fn runWithSubset<..R>(
  f: () -> Int ! { Ask<{ a: Int, ..R }> },
) -> Int ! { Ask<{ a: Int, ..R }> } {
  f()
}

fn onlyNeedsB() -> Int ! { Ask<{ b: Int }> } {
  let { b } = perform Ask();
  b * 3
}

fn testSubsetInclusion() -> Int {
  provide { a: 1, b: 9 } {
    runWithSubset(onlyNeedsB)
  }
}

// Bug #12: pure function pinned to WithCtx in container alongside Ask function + contravariant pinned `..?ev`
fn runWithPinnedContravariant<..E>(
  useFn: (() -> Int ! { ..E }) -> Int,
  f: () -> Int ! { ..E },
) -> Int {
  useFn(f)
}

fn testPinnedPureInContainer() -> Int {
  let fns: Array<() -> Int ! { Ask<{ v: Int }> }> = [pureVal, askVal];
  let sum = provide { v: 23 } {
    let a = match Array::get(fns, 0) {
      #Some(f) => f(),
      #None => -1,
    };
    let b = match Array::get(fns, 1) {
      #Some(f) => f(),
      #None => -1,
    };
    a + b
  };
  let contra = runWithPinnedContravariant((cb) => cb(), pureVal);
  sum + contra
}

// Bug #13: `let x: Int = <diverging>` binds `x: Int` (not `Never`)
fn testDivergingLet(shouldThrow: Bool) -> Int ! { Throw<[#Stop]> } {
  if shouldThrow {
    let x: Int = throw #Stop;
    let y: Int = x + 1;
    y
  } else {
    55
  }
}

pub fn main() -> {
  earlyAsk: Int,
  earlyPure: Int,
  unpinnedRet: Int,
  emptyAskOk: Int,
  inlineOpaqueVal: Int,
  subsetVal: Int,
  pinnedContainerSum: Int,
  divergingCaught: Int,
  divergingOk: Int,
} {
  let earlyAsk = provide { v: 7 } { testEarlyReturnClosure(true) };
  let earlyPure = provide { v: 7 } { testEarlyReturnClosure(false) };
  let unpinnedRet = provide { v: 19 } { testFinishCallUnpinned() };
  let emptyAskOk = testEmptyAsk();
  let env = InlineOpaque::makeEnv(30);
  let getter = InlineOpaque::makeGetter();
  let inlineOpaqueVal = InlineOpaque::runGetter(getter, env);
  let subsetVal = testSubsetInclusion();
  let pinnedContainerSum = testPinnedPureInContainer();
  let divergingCaught = try {
    testDivergingLet(true)
  } catch e {
    #Stop => 88,
  };
  let divergingOk = try {
    testDivergingLet(false)
  } catch e {
    #Stop => -1,
  };
  {
    earlyAsk,
    earlyPure,
    unpinnedRet,
    emptyAskOk,
    inlineOpaqueVal,
    subsetVal,
    pinnedContainerSum,
    divergingCaught,
    divergingOk,
  }
}
"#;
    let res = run_yuzu_e2e("slice_f_type_system_and_effect_soundness", src)?;
    assert_eq!(res["earlyAsk"], 7);
    assert_eq!(res["earlyPure"], 100);
    assert_eq!(res["unpinnedRet"], 19);
    assert_eq!(res["emptyAskOk"], 42);
    assert_eq!(res["inlineOpaqueVal"], 31);
    assert_eq!(res["subsetVal"], 27);
    assert_eq!(res["pinnedContainerSum"], 223);
    assert_eq!(res["divergingCaught"], 88);
    assert_eq!(res["divergingOk"], 55);
    Ok(())
}

#[test]
fn e2e_slice_g_comptime_ctfe_and_json_soundness() -> Result<(), Box<dyn std::error::Error>> {
    // Verifies Slice G fixes end-to-end on Node.js:
    // - Bug #2: `UnifyTable::unify` preserves nominal `Opaque` when binding `Infer` inside defining module.
    // - Bug #3: CTFE `String` ordering (`<`, `<=`, `>`, `>=`) uses UTF-16 code units matching JS runtime.
    // - Bug #5: Local `const` inside functions is registered in `comptime_env.locals`.
    // - Bug #7: `Type::callDecl` works inside `comptime if` CTFE evaluation.
    // - Bug #9: O(N) `Json::decode` / `Json::encode` for large `Array` & `Dict` via `$yuzu_Json_arrPush` / `$yuzu_Json_dictPut`.
    let src = r#"
from "std:json" use Json;
from "std:type" use Type;

comptime fn doubleCt(n: Int) -> Int {
  n * 2
}

fn inspectAndEncode<comptime T: type>(v: T) -> { isOpaque: Bool, encoded: String, ver: Int } {
  let isOpaque = comptime if Type::isOpaque(T) { true } else { false };
  let ver = comptime if Type::hasDecl(T, "version") && Type::callDecl(T, "version") == 2 {
    200
  } else {
    -1
  };
  let encoded = Json::encode<T>(v);
  { isOpaque, encoded, ver }
}

pub mod ApiKey {
  pub opaque type T = String;

  pub comptime fn version() -> Int {
    2
  }

  pub fn make(s: String) -> T {
    s
  }

  pub fn toJson(_v: T) -> Json::Value {
    #Str("REDACTED")
  }

  pub fn selfInspect(k: T) -> { isOpaque: Bool, encoded: String, ver: Int } {
    // Inside ApiKey's defining module, inferred `T` must stay `ApiKey::T` (not expand to `String`)
    inspectAndEncode(k)
  }
}

// Bug #3: U+1F600 (UTF-16 0xD83D 0xDE00) < U+FF21 (UTF-16 0xFF21), even though scalar 0x1F600 > 0xFF21
const CT_UTF16_LT: Bool = "😀" < "Ａ";
const CT_UTF16_LE: Bool = "😀" <= "Ａ";
const CT_UTF16_GT: Bool = "😀" > "Ａ";
const CT_UTF16_GE: Bool = "😀" >= "Ａ";

fn rtStrLt(a: String, b: String) -> Bool {
  a < b
}

// Round 1 Finding #1: transparent local `const` of opaque type inside defining module
pub mod LocalConstOpaque {
  pub opaque type Secret = Int;

  pub fn testTransparentConst() -> Int {
    const S: Secret = 42;
    const N: Int = S;
    comptime if S == 42 { N + 1 } else { 0 }
  }
}

// Round 1 Finding #2: dead-branch infinite-loop local `const` must not starve comptime fuel
fn spinForever() -> Int {
  let mut k = 0;
  while true {
    k = k + 1;
  }
  k
}

// Round 1 Finding #3: forward-declared normal `fn` with 1-field `{ x }` shorthand + block-local `Type::callDecl`
fn inspectForward<comptime T: type>() -> Int {
  comptime if Type::callDecl(T, "makeRec") == { x: 1 }
    && {
      let y = 1 + 1;
      Type::callDecl(T, "add1", y) == 3
    }
  {
    777
  } else {
    0
  }
}

pub fn main() -> {
  inferredOpaque: Bool,
  inferredEncoded: String,
  inferredVer: Int,
  ctUtf16Lt: Bool,
  ctUtf16Le: Bool,
  ctUtf16Gt: Bool,
  ctUtf16Ge: Bool,
  rtUtf16Lt: Bool,
  localConstBranch: Int,
  localConstCtfe: Int,
  opaqueLocalConst: Int,
  afterDeadSpin: Int,
  forwardCallDecl: Int,
  arrLen: Int,
  arrSum: Int,
  dictHit: Int,
} {
  let k = ApiKey::make("super-secret");
  let info = ApiKey::selfInspect(k);

  // Bug #5: local `const` in `comptime if` and `comptime fn`
  const BASE: Int = 5;
  const SCALED: Int = BASE + 3;
  let localConstBranch = comptime if SCALED == 8 { 80 } else { 0 };
  let localConstCtfe = doubleCt(SCALED);

  // Round 1 Finding #1 & #2 & #3
  let opaqueLocalConst = LocalConstOpaque::testTransparentConst();
  if false {
    const DEAD: Int = spinForever();
    let _ = DEAD;
  }
  let afterDeadSpin = comptime if 1 + 1 == 2 { 99 } else { 0 };
  let forwardCallDecl = inspectForward<ForwardMeta::T>();

  // Bug #9: O(N) Array & Dict JSON decode/encode (N = 2000)
  let mut i = 0;
  let mut arrJson = "[";
  let mut dictJson = "{";
  while i < 2000 {
    if i > 0 {
      arrJson = arrJson ++ ",";
      dictJson = dictJson ++ ",";
    }
    // Keep building small strings via JSON encode of Int
    let s = Json::encode<Int>(i);
    arrJson = arrJson ++ s;
    dictJson = dictJson ++ "\"k" ++ s ++ "\":" ++ s;
    i = i + 1;
  }
  arrJson = arrJson ++ "]";
  dictJson = dictJson ++ "}";

  let decodedArr = Json::decode<Array<Int>>(arrJson);
  let reencodedArr = Json::encode<Array<Int>>(decodedArr);
  let decodedArr2 = Json::decode<Array<Int>>(reencodedArr);
  let mut arrSum = 0;
  for x in decodedArr2 {
    arrSum = arrSum + x;
  }

  let decodedDict = Json::decode<Dict<String, Int>>(dictJson);
  let reencodedDict = Json::encode<Dict<String, Int>>(decodedDict);
  let decodedDict2 = Json::decode<Dict<String, Int>>(reencodedDict);
  let dictHit = match Dict::get(decodedDict2, "k1999") {
    #Some(v) => v,
    #None => -1,
  };

  {
    inferredOpaque: info.isOpaque,
    inferredEncoded: info.encoded,
    inferredVer: info.ver,
    ctUtf16Lt: CT_UTF16_LT,
    ctUtf16Le: CT_UTF16_LE,
    ctUtf16Gt: CT_UTF16_GT,
    ctUtf16Ge: CT_UTF16_GE,
    rtUtf16Lt: rtStrLt("😀", "Ａ"),
    localConstBranch,
    localConstCtfe,
    opaqueLocalConst,
    afterDeadSpin,
    forwardCallDecl,
    arrLen: Array::len(decodedArr2),
    arrSum,
    dictHit,
  }
}

pub mod ForwardMeta {
  pub opaque type T = String;

  pub fn makeRec() -> { x: Int } {
    let x = 1;
    { x }
  }

  pub comptime fn add1(n: Int) -> Int {
    n + 1
  }
}
"#;
    let res = run_yuzu_e2e("slice_g_comptime_ctfe_and_json", src)?;
    assert_eq!(res["inferredOpaque"], true);
    assert_eq!(res["inferredEncoded"], "\"REDACTED\"");
    assert_eq!(res["inferredVer"], 200);
    assert_eq!(res["ctUtf16Lt"], true);
    assert_eq!(res["ctUtf16Le"], true);
    assert_eq!(res["ctUtf16Gt"], false);
    assert_eq!(res["ctUtf16Ge"], false);
    assert_eq!(res["rtUtf16Lt"], true);
    assert_eq!(res["localConstBranch"], 80);
    assert_eq!(res["localConstCtfe"], 16);
    assert_eq!(res["opaqueLocalConst"], 43);
    assert_eq!(res["afterDeadSpin"], 99);
    assert_eq!(res["forwardCallDecl"], 777);
    assert_eq!(res["arrLen"], 2000);
    assert_eq!(res["arrSum"], 1_999_000);
    assert_eq!(res["dictHit"], 1999);
    Ok(())
}

#[test]
fn e2e_slice_h_frontend_js_promise_and_driver_correctness() -> Result<(), Box<dyn std::error::Error>>
{
    // Part 1: Single-file Node.js E2E covering Bugs #1, #2, #3, #4, #6, #7
    let src = r#"
from "std:async" use Async;
from "std:json" use { Value };

// Bug #6: `pub use` of privately imported `std:*` item must not emit E0208
pub use Value as PublicJsonValue;

// Bug #1: recursive tuple alias `type Loop = (Loop, Int);` must not stack overflow exhaustiveness
type Loop = (Loop, Int);

fn matchLoopUninhabited(x: Loop) -> Int {
  match x {}
}

fn matchLoopWild(x: Loop) -> Int {
  match x {
    (_, n) => n,
  }
}

// Bug #4: forward `use` / `pub use` across sibling inline modules
mod First {
  pub use Second::val;
}

mod Second {
  pub use Third::val;
}

mod Third {
  pub fn val() -> Int {
    99
  }
}

// Bug #2: `(a < b, c > (1 + 2))` parsed as comparison tuple, not generic call
fn pairBools(p: Bool, q: Bool) -> Int {
  (if p { 10 } else { 0 }) + (if q { 1 } else { 0 })
}

// Bug #3: `comptime if ... else if ...` propagates `is_comptime` down the chain
fn comptimeElseIf() -> Int {
  comptime if false {
    Compile::error("dead branch 1")
  } else if true {
    42
  } else if false {
    Compile::error("dead branch 3")
  } else {
    Compile::error("dead else")
  }
}

// Bug #7: ECMAScript Promise/Thenable assimilation prevention
async fn failingInner() -> Int ! { Throw<[#InnerBoom(String)]> } {
  throw #InnerBoom("boom-inside");
  0
}

async fn returnInnerTask() -> Task<Int, [#InnerBoom(String)]> {
  failingInner()
}

async fn returnThenableRecord() -> { then: (Int) -> Int } {
  { then: (n: Int) => n + 1 }
}

pub async fn main() -> {
  cmpTuple: Int,
  cmpCall: Int,
  elseIfVal: Int,
  fwdUseVal: Int,
  nestedTaskCaught: String,
  thenableResult: Int,
  allTasksCaught: String,
  allThenablesSum: Int,
  jsonAliasOk: Bool,
} {
  let a = 1;
  let b = 2;
  let c = 5;
  let (p, q) = (a < b, c > (1 + 2));
  let cmpTuple = pairBools(p, q);
  let cmpCall = pairBools(a < b, c > (1 + 2));
  let elseIfVal = comptimeElseIf();
  let fwdUseVal = First::val();

  // Outer await must succeed and hand back the inner Task without throwing #InnerBoom
  let innerTask = await returnInnerTask();
  let nestedTaskCaught = try {
    let _ = await innerTask;
    "unexpected-ok"
  } catch e {
    #InnerBoom(msg) => msg,
  };

  // Thenable record must not deadlock or invoke `.then(resolve, reject)`
  let thenRec = await returnThenableRecord();
  let thenableResult = thenRec.then(41);

  // Async::all over both nested Tasks and thenable records
  let tasksArr = await Async::all([returnInnerTask()]);
  let allTasksCaught = match Array::get(tasksArr, 0) {
    #Some(t) => try {
      let _ = await t;
      "unexpected-ok"
    } catch e {
      #InnerBoom(msg) => msg,
    },
    #None => "missing",
  };

  let thenArr = await Async::all([returnThenableRecord(), returnThenableRecord()]);
  let mut allThenablesSum = 0;
  for r in thenArr {
    allThenablesSum = allThenablesSum + r.then(9);
  }

  let jv: PublicJsonValue = #Bool(true);
  let jsonAliasOk = match jv {
    #Bool(v) => v,
    _ => false,
  };

  let _ = matchLoopUninhabited;
  let _ = matchLoopWild;

  {
    cmpTuple,
    cmpCall,
    elseIfVal,
    fwdUseVal,
    nestedTaskCaught,
    thenableResult,
    allTasksCaught,
    allThenablesSum,
    jsonAliasOk,
  }
}
"#;
    let res = run_yuzu_e2e("slice_h_single_file", src)?;
    assert_eq!(res["cmpTuple"], 11);
    assert_eq!(res["cmpCall"], 11);
    assert_eq!(res["elseIfVal"], 42);
    assert_eq!(res["fwdUseVal"], 99);
    assert_eq!(res["nestedTaskCaught"], "boom-inside");
    assert_eq!(res["thenableResult"], 42);
    assert_eq!(res["allTasksCaught"], "boom-inside");
    assert_eq!(res["allThenablesSum"], 20);
    assert_eq!(res["jsonAliasOk"], true);

    // Part 2: Multi-file + Extern callbacks (Bug #8) + sync extern -> Task (Bug #10)
    //         + Cross-file pub async fn returning Task (Bug #7) + `_std` collision (Bug #12)
    let tmp = std::env::temp_dir()
        .join("yuzu_e2e_tests")
        .join(format!("{}_slice_h_multi", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(tmp.join("src"))?;
    fs::write(
        tmp.join("yuzu.json"),
        r#"{ "name": "slice_h_multi", "version": "0.1.0" }"#,
    )?;
    fs::write(
        tmp.join("src/helper.mjs"),
        r#"
export function runSyncCb(cb, n) {
  return cb(n) + 1;
}

export async function runAsyncCb(cb, n) {
  return (await cb(n)) * 2;
}

export function syncMakeRejectedPromise() {
  return Promise.reject(new Error("sync-rejected"));
}

export function syncMakeResolvedPromise() {
  return Promise.resolve(15);
}
"#,
    )?;
    fs::write(
        tmp.join("src/producer.yuzu"),
        r#"
async fn innerFail() -> Int ! { Throw<[#CrossBoom]> } {
  throw #CrossBoom;
  0
}

pub async fn crossTask() -> Task<Int, [#CrossBoom]> {
  innerFail()
}
"#,
    )?;
    fs::write(
        tmp.join("src/main.yuzu"),
        r#"
from "std:ffi" use Unknown;
from "./producer.yuzu" use { crossTask };

from "./helper.mjs" extern {
  fn runSyncCb(cb: (Int) -> Int ! { Ask<{ bias: Int }> }, n: Int) -> Int ! { Ask<{ bias: Int }> };
  async fn runAsyncCb(cb: async (Int) -> Int ! { Ask<{ bias: Int }> }, n: Int) -> Int ! { Ask<{ bias: Int }> };
  fn syncMakeRejectedPromise() -> Task<Int, [#JsError(Unknown)]>;
  fn syncMakeResolvedPromise() -> Task<Int, [#JsError(Unknown)]>;
}

pub async fn main() -> {
  syncCbVal: Int,
  asyncCbVal: Int,
  syncTaskCaught: Bool,
  syncResolvedVal: Int,
  crossTaskCaught: Bool,
} {
  let syncCbVal = provide { bias: 10 } {
    runSyncCb(
      (x: Int) => {
        let { bias } = perform Ask();
        x + bias
      },
      5,
    )
  };
  let asyncCbVal = provide { bias: 7 } {
    await runAsyncCb(
      async (x: Int) => {
        let { bias } = perform Ask();
        x + bias
      },
      3,
    )
  };

  // Unawaited rejected sync-extern Task must not trigger unhandled rejection crash
  let _discarded = syncMakeRejectedPromise();

  let syncTaskCaught = try {
    let _ = await syncMakeRejectedPromise();
    false
  } catch _ {
    #JsError(_) => true,
  };

  let syncResolvedVal = try {
    await syncMakeResolvedPromise()
  } catch _ {
    #JsError(_) => -1,
  };

  let inner = await crossTask();
  let crossTaskCaught = try {
    let _ = await inner;
    false
  } catch e {
    #CrossBoom => true,
  };

  {
    syncCbVal,
    asyncCbVal,
    syncTaskCaught,
    syncResolvedVal,
    crossTaskCaught,
  }
}
"#,
    )?;

    let out_dir = tmp.join("dist");
    let (res2, mjs_path) = build_file(&tmp.join("src/main.yuzu"), &out_dir)?;
    assert!(
        !res2.has_errors(),
        "unexpected compile errors in slice_h_multi: {:?}",
        res2.diagnostics
    );
    let mjs_path = mjs_path.ok_or("missing main.mjs")?;
    let runner = format!(
        "import {{ pathToFileURL }} from 'node:url'; const m = await import(pathToFileURL({}).href); const r = await m.main(); console.log(JSON.stringify(r));",
        serde_json::to_string(&mjs_path.to_string_lossy())?
    );
    let output = Command::new("node")
        .args([
            "--unhandled-rejections=throw",
            "--input-type=module",
            "-e",
            &runner,
        ])
        .output()?;
    assert!(
        output.status.success(),
        "Node.js failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let parsed: serde_json::Value = serde_json::from_slice(&output.stdout)?;
    assert_eq!(parsed["syncCbVal"], 16);
    assert_eq!(parsed["asyncCbVal"], 20);
    assert_eq!(parsed["syncTaskCaught"], true);
    assert_eq!(parsed["syncResolvedVal"], 15);
    assert_eq!(parsed["crossTaskCaught"], true);

    // Part 3: Bug #12 — user `<srcDir>/_std/runtime.yuzu` must report E0003 instead of silent overwrite
    let tmp_col = std::env::temp_dir()
        .join("yuzu_e2e_tests")
        .join(format!("{}_slice_h_std_collision", std::process::id()));
    let _ = fs::remove_dir_all(&tmp_col);
    fs::create_dir_all(tmp_col.join("src/_std"))?;
    fs::write(
        tmp_col.join("yuzu.json"),
        r#"{ "name": "std_col", "version": "0.1.0" }"#,
    )?;
    fs::write(
        tmp_col.join("src/_std/runtime.yuzu"),
        "pub fn hi() -> Int { 1 }\n",
    )?;
    fs::write(
        tmp_col.join("src/main.yuzu"),
        "from \"./_std/runtime.yuzu\" use { hi };\npub fn main() -> Int { hi() }\n",
    )?;
    let (col_res, col_out) = build_file(&tmp_col.join("src/main.yuzu"), &tmp_col.join("dist"))?;
    assert!(col_out.is_none());
    assert!(
        col_res
            .diagnostics
            .iter()
            .any(|d| d.code == yuzu_diagnostics::ErrorCode::E0003),
        "expected E0003 for _std/ collision, got: {:?}",
        col_res.diagnostics
    );

    Ok(())
}

#[test]
fn e2e_runtime_neg_zero_promise_shadowing_reexport_async_and_async_all_deps()
-> Result<(), Box<dyn std::error::Error>> {
    let tmp = std::env::temp_dir()
        .join("yuzu_e2e_tests")
        .join(format!("{}_runtime_and_reexport_async", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(tmp.join("src"))?;

    // Part 1: `const Promise = 1` shadowing + sync `extern -> Task` + `Int::div`/`rem` -0 normalization
    // + `$yuzuEq` symmetric Array/Map guards.
    fs::write(
        tmp.join("src/host.mjs"),
        r#"
export function resolveLater(n) { return Promise.resolve(n * 3); }
export function rejectLater() { return Promise.reject(new Error("boom")); }
export function isPositiveZero(opt) { return opt.type === "Some" && Object.is(opt.value, 0); }
"#,
    )?;
    fs::write(
        tmp.join("src/a.yuzu"),
        r#"
pub async fn greet(name: String) -> String {
  "hi " ++ name
}
"#,
    )?;
    fs::write(
        tmp.join("src/b.yuzu"),
        r#"
pub from "./a.yuzu" use { greet };

mod Hidden {
  pub async fn compute(x: Int) -> Int {
    x + 10
  }
}

pub use Hidden::compute as publicCompute;
"#,
    )?;
    fs::write(
        tmp.join("src/async_only.yuzu"),
        r#"
from "std:async" use Async;

pub fn combineAll(tasks: Array<Task<Int, Never>>) -> Task<Array<Int>, Never> {
  Async::all(tasks)
}
"#,
    )?;
    fs::write(
        tmp.join("src/main.yuzu"),
        r#"
from "std:ffi" use { Unknown };
from "./host.mjs" extern {
  fn resolveLater(n: Int) -> Task<Int, Never>;
  fn rejectLater() -> Task<Int, [#JsError(Unknown)]>;
  fn isPositiveZero(opt: Option<Int>) -> Bool;
}
from "./b.yuzu" use { greet, publicCompute };

pub const Promise: Int = 1;

pub async fn main() -> {
  promiseVal: Int,
  resolved: Int,
  rejectedCaught: Bool,
  divZeroPos: Bool,
  remZeroPos: Bool,
  yuzuGreet: String,
  yuzuCompute: Int,
} {
  let resolved = await resolveLater(14);
  let rejectedCaught = try {
    let _ = await rejectLater();
    false
  } catch _e {
    #JsError(_) => true,
  };
  let divZeroPos = isPositiveZero(Int::div(-1, 2));
  let remZeroPos = isPositiveZero(Int::rem(-2, 2));
  let yuzuGreet = await greet("yuzu");
  let yuzuCompute = await publicCompute(32);
  {
    promiseVal: Promise,
    resolved,
    rejectedCaught,
    divZeroPos,
    remZeroPos,
    yuzuGreet,
    yuzuCompute,
  }
}
"#,
    )?;

    let out_dir = tmp.join("dist");
    let (res, mjs_path) = build_file(&tmp.join("src/main.yuzu"), &out_dir)?;
    assert!(!res.has_errors(), "diagnostics: {:?}", res.diagnostics);
    let mjs_path = mjs_path.expect("entry mjs");
    let b_mjs = out_dir.join("b.mjs");
    let rt_mjs = out_dir.join("_std/runtime.mjs");

    // Verify `Async::all`-only module emits `_std/runtime.mjs` alongside `_std/async.mjs`.
    let async_out_dir = tmp.join("dist_async_only");
    let (ares, amjs) = build_file(&tmp.join("src/async_only.yuzu"), &async_out_dir)?;
    assert!(!ares.has_errors(), "diagnostics: {:?}", ares.diagnostics);
    let amjs = amjs.expect("async_only mjs");
    assert!(async_out_dir.join("_std/async.mjs").is_file());
    let async_rt_mjs = async_out_dir.join("_std/runtime.mjs");
    assert!(
        async_rt_mjs.is_file(),
        "Async::all-only module must emit _std/runtime.mjs dependency"
    );

    let runner = format!(
        r#"
import {{ pathToFileURL }} from 'node:url';
const mainMod = await import(pathToFileURL({}).href);
const bMod = await import(pathToFileURL({}).href);
const rtMod = await import(pathToFileURL({}).href);
const asyncOnlyMod = await import(pathToFileURL({}).href);
const asyncRtMod = await import(pathToFileURL({}).href);

const res = await mainMod.main();
const extGreet = await bMod.greet('js');
const extCompute = await bMod.publicCompute(5);
const eqObjArr = rtMod.$yuzuEq({{}}, []);
const eqArrObj = rtMod.$yuzuEq([], {{}});
const eqObjMap = rtMod.$yuzuEq({{}}, new Map([['a', 1]]));
const eqMapObj = rtMod.$yuzuEq(new Map([['a', 1]]), {{}});
const combined = await asyncRtMod.$yuzuPromise(asyncOnlyMod.combineAll([
  asyncRtMod.$yuzuFromPromise(Promise.resolve(1)),
  asyncRtMod.$yuzuFromPromise(Promise.resolve(2)),
]));
console.log(JSON.stringify({{
  res,
  extGreet,
  extCompute,
  eqObjArr,
  eqArrObj,
  eqObjMap,
  eqMapObj,
  combined: asyncRtMod.$yuzuUnbox(combined),
}}));
"#,
        serde_json::to_string(&mjs_path.to_string_lossy())?,
        serde_json::to_string(&b_mjs.to_string_lossy())?,
        serde_json::to_string(&rt_mjs.to_string_lossy())?,
        serde_json::to_string(&amjs.to_string_lossy())?,
        serde_json::to_string(&async_rt_mjs.to_string_lossy())?,
    );
    let output = Command::new("node")
        .args([
            "--unhandled-rejections=throw",
            "--input-type=module",
            "-e",
            &runner,
        ])
        .output()?;
    assert!(
        output.status.success(),
        "Node.js failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let parsed: serde_json::Value = serde_json::from_slice(&output.stdout)?;
    assert_eq!(parsed["res"]["promiseVal"], 1);
    assert_eq!(parsed["res"]["resolved"], 42);
    assert_eq!(parsed["res"]["rejectedCaught"], true);
    assert_eq!(parsed["res"]["divZeroPos"], true);
    assert_eq!(parsed["res"]["remZeroPos"], true);
    assert_eq!(parsed["res"]["yuzuGreet"], "hi yuzu");
    assert_eq!(parsed["res"]["yuzuCompute"], 42);
    assert_eq!(parsed["extGreet"], "hi js");
    assert_eq!(parsed["extCompute"], 15);
    assert_eq!(parsed["eqObjArr"], false);
    assert_eq!(parsed["eqArrObj"], false);
    assert_eq!(parsed["eqObjMap"], false);
    assert_eq!(parsed["eqMapObj"], false);
    assert_eq!(parsed["combined"], serde_json::json!([1, 2]));

    let _ = fs::remove_dir_all(&tmp);
    Ok(())
}
