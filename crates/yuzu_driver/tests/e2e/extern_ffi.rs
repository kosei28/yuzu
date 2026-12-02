use crate::common::{TestTempDir, run_mjs_main, run_node_esm, run_yuzu_e2e};
use std::fs;
use yuzu_driver::build_file;

#[test]
fn e2e_extern_npm_ffi_success_and_js_error_catching() -> Result<(), Box<dyn std::error::Error>> {
    let tmp = TestTempDir::new("extern_npm")?;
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
    let val = run_mjs_main(&mjs_path)?;
    assert_eq!(val["okQuery"], "rows:SELECT 1");
    assert_eq!(val["caughtAsync"], "caught-async-js-error");
    assert_eq!(val["okSync"], 42);
    assert_eq!(val["caughtSync"], -99);
    Ok(())
}

#[test]
fn e2e_extern_without_jserror_preserves_raw_js_exception_and_no_double_wrap()
-> Result<(), Box<dyn std::error::Error>> {
    let tmp = TestTempDir::new("extern_passthrough")?;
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
import {{ pathToFileURL }} from 'node:url';
const m = await import(pathToFileURL({}).href);
let rawEscaped = false;
try {{
  m.triggerRawCrash();
}} catch (e) {{
  rawEscaped = (e instanceof TypeError) && e.message === "raw-js-crash";
}}
const cbRes = m.callbackYuzuThrow();
console.log(JSON.stringify({{ rawEscaped, cbRes }}));
"#,
        serde_json::to_string(&mjs_path.to_string_lossy())?
    );
    let output = run_node_esm(&runner)?;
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
    Ok(())
}

#[test]
fn e2e_extern_js_promise_callbacks_and_std_dir_collision() -> Result<(), Box<dyn std::error::Error>>
{
    // Part 1: Single-file frontend, exhaustiveness, comptime-if chain, and Promise/Thenable boxing.
    let src = r#"
from "std:async" use Async;
from "std:json" use { Value };

// `pub use` of privately imported `std:*` item is permitted without E0208.
pub use Value as PublicJsonValue;

// Recursive tuple alias `type Loop = (Loop, Int);` terminates cleanly in exhaustiveness.
type Loop = (Loop, Int);

fn matchLoopUninhabited(x: Loop) -> Int {
  match x {}
}

fn matchLoopWild(x: Loop) -> Int {
  match x {
    (_, n) => n,
  }
}

// Forward `use` / `pub use` across sibling inline modules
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

// `(a < b, c > (1 + 2))` parsed as comparison tuple, not generic call
fn pairBools(p: Bool, q: Bool) -> Int {
  (if p { 10 } else { 0 }) + (if q { 1 } else { 0 })
}

// `comptime if ... else if ...` propagates `is_comptime` down the chain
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

// ECMAScript Promise/Thenable assimilation prevention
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
    let res = run_yuzu_e2e("extern_promise_and_frontend_single", src)?;
    assert_eq!(res["cmpTuple"], 11);
    assert_eq!(res["cmpCall"], 11);
    assert_eq!(res["elseIfVal"], 42);
    assert_eq!(res["fwdUseVal"], 99);
    assert_eq!(res["nestedTaskCaught"], "boom-inside");
    assert_eq!(res["thenableResult"], 42);
    assert_eq!(res["allTasksCaught"], "boom-inside");
    assert_eq!(res["allThenablesSum"], 20);
    assert_eq!(res["jsonAliasOk"], true);

    // Part 2: Multi-file extern callbacks, sync extern -> Task, and cross-file pub async fn returning Task.
    let tmp = TestTempDir::new("extern_promise_multi")?;
    fs::create_dir_all(tmp.join("src"))?;
    fs::write(
        tmp.join("yuzu.json"),
        r#"{ "name": "extern_promise_multi", "version": "0.1.0" }"#,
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
        "unexpected compile errors in extern_promise_multi: {:?}",
        res2.diagnostics
    );
    let mjs_path = mjs_path.ok_or("missing main.mjs")?;
    let parsed = run_mjs_main(&mjs_path)?;
    assert_eq!(parsed["syncCbVal"], 16);
    assert_eq!(parsed["asyncCbVal"], 20);
    assert_eq!(parsed["syncTaskCaught"], true);
    assert_eq!(parsed["syncResolvedVal"], 15);
    assert_eq!(parsed["crossTaskCaught"], true);

    // Part 3: User `<srcDir>/_std/runtime.yuzu` reports E0003 instead of overwriting runtime output.
    let tmp_col = TestTempDir::new("std_dir_collision")?;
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
fn e2e_extern_higher_order_task_dual_export_try_rethrow_and_dict_nan_eq()
-> Result<(), Box<dyn std::error::Error>> {
    let tmp = TestTempDir::new("extern_abi_and_runtime_soundness")?;
    fs::create_dir_all(tmp.join("src"))?;
    fs::write(
        tmp.join("yuzu.json"),
        r#"{ "name": "abi_sound", "version": "0.1.0" }"#,
    )?;

    fs::write(
        tmp.join("src/host.mjs"),
        r#"
export async function doublePromise(p) {
  if (!(p instanceof Promise)) {
    throw new Error("expected standard JS Promise");
  }
  const v = await p;
  if (typeof v !== "number") {
    throw new Error("expected unboxed number, got " + typeof v);
  }
  return v * 2;
}

export async function runTaskCb(cb) {
  const p = cb(19);
  if (!(p instanceof Promise)) {
    throw new Error("expected callback returning standard JS Promise");
  }
  return await p;
}

export async function runCtxTaskCb(cb) {
  const p = cb(10);
  if (!(p instanceof Promise)) {
    throw new Error("expected ctx callback returning standard JS Promise");
  }
  return await p;
}

export function makeAsyncAdder() {
  return async (n) => {
    if (n < 0) throw new Error("async-neg");
    return n + 5;
  };
}

export function makeTaskAdder() {
  return (n) => {
    if (n < 0) return Promise.reject(new Error("task-neg"));
    return Promise.resolve(n + 7);
  };
}

export function makeCtxSyncedFn() {
  return (n) => {
    if (typeof n !== "number") {
      throw new Error("unexpected ctx leaked into arg 0");
    }
    if (n < 0) throw new Error("sync-neg");
    return n * 3;
  };
}

export function throwUnexpectedYuzuTag() {
  throw Object.defineProperty({ type: "Unexpected" }, "$yuzuThrow", {
    value: true,
    enumerable: false,
  });
}
"#,
    )?;

    fs::write(
        tmp.join("src/task_mod.yuzu"),
        r#"
pub type MyTask = Task<Int, Never>;

async fn inner42() -> Int { 42 }
async fn inner43() -> Int { 43 }
async fn inner44() -> Int { 44 }
async fn nestedInner() -> Task<Int, Never> { inner44() }

pub fn getDirectTask() -> Task<Int, Never> {
  inner42()
}

pub fn getAliasedTask() -> MyTask {
  inner43()
}

pub fn getNestedTask() -> Task<Task<Int, Never>, Never> {
  nestedInner()
}
"#,
    )?;

    fs::write(
        tmp.join("src/main.yuzu"),
        r#"
from "std:ffi" use Unknown;
from "./task_mod.yuzu" use { getDirectTask, getAliasedTask, getNestedTask };

type AsyncAdder = async (Int) -> Int ! { Throw<[#JsError(Unknown)]> };
type TaskAdder = (Int) -> Task<Int, [#JsError(Unknown)]>;
type CtxSyncedFn = (Int) -> Int ! { Ask<{ tag: Int }>, Throw<[#JsError(Unknown)]> };

from "./host.mjs" extern {
  fn doublePromise(p: Task<Int, Never>) -> Task<Int, Never>;
  fn runTaskCb(cb: (Int) -> Task<Int, Never>) -> Task<Int, Never>;
  fn runCtxTaskCb(
    cb: (Int) -> Task<Int, Never> ! { Ask<{ bonus: Int }> }
  ) -> Task<Int, Never> ! { Ask<{ bonus: Int }> };
  fn makeAsyncAdder() -> AsyncAdder;
  fn makeTaskAdder() -> TaskAdder;
  fn makeCtxSyncedFn() -> CtxSyncedFn;
  fn throwUnexpectedYuzuTag() -> Int ! { Throw<[#Expected]> };
}

async fn make21() -> Int { 21 }
async fn addOneAsync(n: Int) -> Int { n + 1 }
async fn addWithBonus(n: Int) -> Int ! { Ask<{ bonus: Int }> } {
  let env = perform Ask();
  n + env.bonus
}

fn makeTaskSync(n: Int) -> Task<Int, Never> {
  addOneAsync(n)
}

fn makeCtxTaskSync(n: Int) -> Task<Int, Never> ! { Ask<{ bonus: Int }> } {
  addWithBonus(n)
}

pub fn triggerUnexpectedCatch() -> Int {
  try {
    throwUnexpectedYuzuTag()
  } catch _ {
    #Expected => 1,
  }
}

pub async fn main() -> {
  doubled: Int,
  taskCbVal: Int,
  ctxTaskCbVal: Int,
  asyncFnOk: Int,
  asyncFnErr: Bool,
  taskFnOk: Int,
  taskFnErr: Bool,
  ctxFnOk: Int,
  ctxFnErr: Bool,
  crossDirect: Int,
  crossAliased: Int,
  crossNested: Int,
  dictNanEq: Bool,
  dictNanNeq: Bool,
  dictDiffEq: Bool,
  dictNormalEq: Bool,
} {
  let doubled = await doublePromise(make21());
  let taskCbVal = await runTaskCb(makeTaskSync);
  let ctxTaskCbVal = provide { bonus: 25 } {
    await runCtxTaskCb(makeCtxTaskSync)
  };

  let asyncAdder = makeAsyncAdder();
  let asyncFnOk = try {
    await asyncAdder(10)
  } catch _ {
    #JsError(_) => -1,
  };
  let asyncFnErr = try {
    let _ = await asyncAdder(-1);
    false
  } catch _ {
    #JsError(_) => true,
  };

  let taskAdder = makeTaskAdder();
  let taskFnOk = try {
    await taskAdder(10)
  } catch _ {
    #JsError(_) => -1,
  };
  let taskFnErr = try {
    let _ = await taskAdder(-1);
    false
  } catch _ {
    #JsError(_) => true,
  };

  let ctxFn = makeCtxSyncedFn();
  let (ctxFnOk, ctxFnErr) = provide { tag: 99 } {
    let ok = try {
      ctxFn(6)
    } catch _ {
      #JsError(_) => -1,
    };
    let err = try {
      let _ = ctxFn(-2);
      false
    } catch _ {
      #JsError(_) => true,
    };
    (ok, err)
  };

  let crossDirect = await getDirectTask();
  let crossAliased = await getAliasedTask();
  let nestedInner = await getNestedTask();
  let crossNested = await nestedInner;

  let dInt1 = Dict::set(Dict::empty(), 1, 10);
  let dInt2 = Dict::set(Dict::empty(), 1, 10);
  let dIntDiff = Dict::set(Dict::empty(), 1, 20);
  let dNanVal1 = Dict::set(Dict::empty(), "k", 0.0 / 0.0);
  let dNanVal2 = Dict::set(Dict::empty(), "k", 0.0 / 0.0);

  {
    doubled,
    taskCbVal,
    ctxTaskCbVal,
    asyncFnOk,
    asyncFnErr,
    taskFnOk,
    taskFnErr,
    ctxFnOk,
    ctxFnErr,
    crossDirect,
    crossAliased,
    crossNested,
    dictNanEq: dNanVal1 == dNanVal2,
    dictNanNeq: dNanVal1 != dNanVal2,
    dictDiffEq: dInt1 == dIntDiff,
    dictNormalEq: dInt1 == dInt2,
  }
}
"#,
    )?;

    let out_dir = tmp.join("dist");
    let (res, mjs_path) = build_file(&tmp.join("src/main.yuzu"), &out_dir)?;
    assert!(
        !res.has_errors(),
        "unexpected compile errors: {:?}",
        res.diagnostics
    );
    let mjs_path = mjs_path.ok_or("missing main.mjs")?;
    let val = run_mjs_main(&mjs_path)?;
    assert_eq!(val["doubled"], 42);
    assert_eq!(val["taskCbVal"], 20);
    assert_eq!(val["ctxTaskCbVal"], 35);
    assert_eq!(val["asyncFnOk"], 15);
    assert_eq!(val["asyncFnErr"], true);
    assert_eq!(val["taskFnOk"], 17);
    assert_eq!(val["taskFnErr"], true);
    assert_eq!(val["ctxFnOk"], 18);
    assert_eq!(val["ctxFnErr"], true);
    assert_eq!(val["crossDirect"], 42);
    assert_eq!(val["crossAliased"], 43);
    assert_eq!(val["crossNested"], 44);
    assert_eq!(val["dictNanEq"], false);
    assert_eq!(val["dictNanNeq"], true);
    assert_eq!(val["dictDiffEq"], false);
    assert_eq!(val["dictNormalEq"], true);

    // Verify external JS callers receive standard JS Promises from `pub fn ... -> Task`
    // and that exhaustive `try/catch` rethrows unexpected `$yuzuThrow` tags instead of returning undefined.
    let task_mod_mjs = out_dir.join("task_mod.mjs");
    let js_probe = run_node_esm(&format!(
        r#"
import {{ pathToFileURL }} from 'node:url';
const tm = await import(pathToFileURL({task_mod}).href);
const mainMod = await import(pathToFileURL({main_mod}).href);
const p1 = tm.getDirectTask();
const p2 = tm.getAliasedTask();
if (!(p1 instanceof Promise) || !(p2 instanceof Promise)) {{
  throw new Error('pub fn -> Task must export a standard JS Promise wrapper');
}}
const v1 = await p1;
const v2 = await p2;
let rethrownTag = null;
try {{
  mainMod.triggerUnexpectedCatch();
}} catch (e) {{
  rethrownTag = e && e.type;
}}
console.log(JSON.stringify({{ v1, v2, rethrownTag }}));
"#,
        task_mod = serde_json::to_string(&task_mod_mjs.to_string_lossy())?,
        main_mod = serde_json::to_string(&mjs_path.to_string_lossy())?,
    ))?;
    assert!(
        js_probe.status.success(),
        "js_probe failed: {}",
        String::from_utf8_lossy(&js_probe.stderr)
    );
    let probe_val: serde_json::Value =
        serde_json::from_str(String::from_utf8_lossy(&js_probe.stdout).trim())?;
    assert_eq!(probe_val["v1"], 42);
    assert_eq!(probe_val["v2"], 43);
    assert_eq!(probe_val["rethrownTag"], "Unexpected");
    Ok(())
}

#[test]
fn e2e_extern_recursive_container_coercions() -> Result<(), Box<dyn std::error::Error>> {
    let tmp = TestTempDir::new("extern_container_coercions")?;
    fs::create_dir_all(tmp.join("src"))?;
    let out_dir = tmp.join("dist");

    fs::write(
        tmp.join("yuzu.json"),
        r#"{ "name": "extern_containers", "version": "0.1.0" }"#,
    )?;
    fs::write(
        tmp.join("src/sdk.mjs"),
        r#"
export function makeClient(prefix) {
  return {
    id: 7,
    prefix,
    async query(sql) {
      if (sql === "FAIL") throw new Error("sql failed");
      return this.prefix + sql;
    },
  };
}

export function fetchTaskArray() {
  return [
    Promise.resolve(10),
    Promise.reject(new Error("item boom")),
  ];
}

export async function sumPromises(ps) {
  if (!ps.every((p) => p instanceof Promise)) {
    throw new Error("expected standard JS Promises in array");
  }
  const vals = await Promise.all(ps);
  return vals.reduce((a, b) => a + b, 0);
}

export function fetchTaskTuple() {
  return ["tag", Promise.resolve(33)];
}

export function fetchOptionalTask(mode) {
  if (mode === 0) return { type: "None" };
  if (mode === 1) return { type: "Some", value: Promise.resolve(55) };
  return { type: "Some", value: Promise.reject(new Error("opt boom")) };
}

export function fetchMultiVariant(kind) {
  if (kind === 0) return { type: "First", value: Promise.resolve(100) };
  if (kind === 1) return { type: "Second", value: async (n) => n * 2 };
  return { type: "Plain", value: 9 };
}
"#,
    )?;

    fs::write(
        tmp.join("src/main.yuzu"),
        r#"
from "std:ffi" use Unknown;

type Client = {
  id: Int,
  query: async (String) -> String ! { Throw<[#JsError(Unknown)]> },
};

type Multi = [
  #First(Task<Int, Never>)
  | #Second(async (Int) -> Int)
  | #Plain(Int)
];

from "./sdk.mjs" extern {
  fn makeClient(prefix: String) -> Client;
  fn fetchTaskArray() -> Array<Task<Int, [#JsError(Unknown)]>>;
  fn sumPromises(ps: Array<Task<Int, Never>>) -> Task<Int, Never>;
  fn fetchTaskTuple() -> (String, Task<Int, Never>);
  fn fetchOptionalTask(mode: Int) -> Option<Task<Int, [#JsError(Unknown)]>>;
  fn fetchMultiVariant(kind: Int) -> Multi;
}

async fn makeVal(n: Int) -> Int {
  n
}

pub async fn main() -> {
  clientId: Int,
  queryOk: String,
  queryErrCaught: Bool,
  arrOk: Int,
  arrErrCaught: Bool,
  sumToJs: Int,
  tupLabel: String,
  tupVal: Int,
  optNone: Int,
  optSomeOk: Int,
  optSomeErr: Bool,
  multiFirst: Int,
  multiSecond: Int,
  multiPlain: Int,
} {
  let client = makeClient("db:");
  let queryOk = try {
    await client.query("SELECT 1")
  } catch _ {
    #JsError(_) => "err",
  };
  let queryErrCaught = try {
    let _ = await client.query("FAIL");
    false
  } catch _ {
    #JsError(_) => true,
  };

  let tasks = fetchTaskArray();
  let arrOk = match Array::get(tasks, 0) {
    #Some(t) => try { await t } catch _ { #JsError(_) => -1 },
    #None => -2,
  };
  let arrErrCaught = match Array::get(tasks, 1) {
    #Some(t) => try { let _ = await t; false } catch _ { #JsError(_) => true },
    #None => false,
  };

  let sumToJs = await sumPromises([makeVal(4), makeVal(5), makeVal(6)]);

  let (tupLabel, tupTask) = fetchTaskTuple();
  let tupVal = await tupTask;

  let optNone = match fetchOptionalTask(0) {
    #None => 0,
    #Some(t) => try { await t } catch _ { #JsError(_) => -1 },
  };
  let optSomeOk = match fetchOptionalTask(1) {
    #None => -1,
    #Some(t) => try { await t } catch _ { #JsError(_) => -2 },
  };
  let optSomeErr = match fetchOptionalTask(2) {
    #None => false,
    #Some(t) => try { let _ = await t; false } catch _ { #JsError(_) => true },
  };

  let multiFirst = match fetchMultiVariant(0) {
    #First(t) => await t,
    #Second(f) => await f(1),
    #Plain(n) => n,
  };
  let multiSecond = match fetchMultiVariant(1) {
    #First(t) => await t,
    #Second(f) => await f(21),
    #Plain(n) => n,
  };
  let multiPlain = match fetchMultiVariant(2) {
    #First(t) => await t,
    #Second(f) => await f(1),
    #Plain(n) => n,
  };

  {
    clientId: client.id,
    queryOk,
    queryErrCaught,
    arrOk,
    arrErrCaught,
    sumToJs,
    tupLabel,
    tupVal,
    optNone,
    optSomeOk,
    optSomeErr,
    multiFirst,
    multiSecond,
    multiPlain,
  }
}
"#,
    )?;

    let (result, mjs_path) = build_file(&tmp.join("src/main.yuzu"), &out_dir)?;
    assert!(
        !result.has_errors(),
        "unexpected errors in recursive container extern test: {:?}",
        result.diagnostics
    );
    let mjs_path = mjs_path.ok_or("missing emitted .mjs")?;
    let val = run_mjs_main(&mjs_path)?;
    assert_eq!(val["clientId"], 7);
    assert_eq!(val["queryOk"], "db:SELECT 1");
    assert_eq!(val["queryErrCaught"], true);
    assert_eq!(val["arrOk"], 10);
    assert_eq!(val["arrErrCaught"], true);
    assert_eq!(val["sumToJs"], 15);
    assert_eq!(val["tupLabel"], "tag");
    assert_eq!(val["tupVal"], 33);
    assert_eq!(val["optNone"], 0);
    assert_eq!(val["optSomeOk"], 55);
    assert_eq!(val["optSomeErr"], true);
    assert_eq!(val["multiFirst"], 100);
    assert_eq!(val["multiSecond"], 42);
    assert_eq!(val["multiPlain"], 9);
    Ok(())
}
