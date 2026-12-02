use crate::common::{TestTempDir, run_mjs_main, run_yuzu_e2e};
use std::fs;
use yuzu_driver::build_file;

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

    let res = run_yuzu_e2e("rows_variants_opaque", src)?;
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
fn e2e_pinned_container_abi_and_row_polymorphism_soundness()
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
    let res = run_yuzu_e2e("pinned_abi_and_rows", src)?;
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
fn e2e_analysis_exhaustiveness_neg_zero_and_comptime_opaque()
-> Result<(), Box<dyn std::error::Error>> {
    // Pattern exhaustiveness for recursive types, `-0.0` matching, and comptime opaque transparency:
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

async fn unawaitedTaskFlows() -> Int {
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

  // Branch merge after consuming a captured task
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

  // Short-circuit `&&` with diverging RHS preserves subsequent task await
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
  taskFlowSum: Int,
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
    taskFlowSum: await unawaitedTaskFlows(),
  }
}
"#;
    let res = run_yuzu_e2e("analysis_exhaustiveness_and_opaque", src)?;
    assert_eq!(res["nat3"], 3);
    assert_eq!(res["listSum"], 42);
    assert_eq!(res["negZero1"], 2);
    assert_eq!(res["negZero2"], 2);
    assert_eq!(res["negZero3"], 2);
    assert_eq!(res["opaqueComptimeA"], 15);
    assert_eq!(res["opaqueComptimeB"], 27);
    assert_eq!(res["taskFlowSum"], 60);

    // Cross-file `fn<comptime U: type>` matching its own file's `opaque type`.
    let tmp = TestTempDir::new("crossfile_comptime_opaque")?;
    fs::create_dir_all(tmp.join("src"))?;
    fs::write(
        tmp.join("yuzu.json"),
        r#"{ "name": "crossfile_opaque", "version": "0.1.0" }"#,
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
    let val = run_mjs_main(&mjs_path)?;
    assert_eq!(val, 88);
    Ok(())
}

#[test]
fn e2e_type_system_row_and_effect_soundness() -> Result<(), Box<dyn std::error::Error>> {
    let src = r#"
// Unannotated closure returning WithCtx fn on early return and pure fn on tail.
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

// Polymorphic call returning an unpinned effect-polymorphic function preserves WithCtx ABI.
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

// Empty `perform Ask()` returns an object (not `undefined`).
fn emptyAsk() -> {} ! { Ask<{}> } {
  perform Ask()
}

fn testEmptyAsk() -> Int {
  provide {} {
    let r = { ...emptyAsk(), ok: 42 };
    r.ok
  }
}

// Inline `mod` transparent opaque function ABI + `Ask<OpaqueEnv>`.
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

// Subset inclusion `Ask<{ b: Int }> ⊆ Ask<{ a: Int, ..R }>`.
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

// Pure function pinned to WithCtx in container alongside Ask function.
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

// Diverging `let x: Int = throw ...` binds `x: Int` (not `Never`).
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
    let res = run_yuzu_e2e("type_system_and_effect_soundness", src)?;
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
fn e2e_late_expected_fn_adapt_and_effect_parameterized_type_alias()
-> Result<(), Box<dyn std::error::Error>> {
    let src = r#"
type Handler<..E> = (Int) -> Int ! { ..E };

fn callHandler<..F>(h: Handler<..F>, x: Int) -> Int ! { ..F } {
  h(x)
}

fn askFn(x: Int) -> Int ! { Ask<{ a: Int }> } {
  let { a } = perform Ask();
  x + a
}

fn pureFn(x: Int) -> Int {
  x + 1
}

fn ignoreAndReturnPure<T>(_x: T) -> (Int) -> Int {
  pureFn
}

fn lateAdaptCheck() -> Int ! { Ask<{ a: Int }> } {
  let mut xs = [];
  xs = [ignoreAndReturnPure({ xs = [askFn]; 0 })];
  match Array::get(xs, 0) {
    #Some(f) => f(10),
    #None => -1,
  }
}

pub mod BoxMod {
  pub opaque type BoxVar<..V> = [#A | ..V];
  pub fn make<..V>(v: [#A | ..V]) -> BoxVar<..V> { v }
  pub fn idInner<..R>(b: BoxVar<..R>) -> BoxVar<..R> { b }
  pub fn unwrap<..V>(b: BoxVar<..V>) -> Int {
    match b {
      #A => 1,
      _ => 0,
    }
  }
  pub fn checkInner() -> Int {
    let b = idInner(make(#A));
    match b {
      #A => 1,
      _ => 0,
    }
  }
}

fn idBoxVarOuter<..R>(b: BoxMod::BoxVar<..R>) -> BoxMod::BoxVar<..R> {
  b
}

pub mod BoxEffMod {
  pub opaque type BoxEff<..E> = (Int) -> Int ! { ..E };
  pub fn wrap<..E>(f: (Int) -> Int ! { ..E }) -> BoxEff<..E> { f }
  pub fn call<..E>(b: BoxEff<..E>, x: Int) -> Int ! { ..E } { b(x) }
}

fn idBoxEffOuter<..E>(b: BoxEffMod::BoxEff<..E>) -> BoxEffMod::BoxEff<..E> {
  b
}

type RecHandler<..E> = (Int) -> RecHandler<..E> ! { ..E };
type AskRec = (Int) -> AskRec ! { Ask<{ a: Int }> };

fn askRecStep(x: Int) -> AskRec ! { Ask<{ a: Int }> } {
  let { a } = perform Ask();
  let _ = x + a;
  askRecStep
}

fn runDualRec<..E>(err: [..E], h: RecHandler<..E>) -> Int ! { ..E } {
  let _ = err;
  let g = h(1);
  let _ = g(2);
  7
}

pub fn main() -> {
  lateAdapted: Int,
  handlerPure: Int,
  handlerAsk: Int,
  opaqueVarInner: Int,
  opaqueVarOuter: Int,
  opaqueEffAsk: Int,
  dualRecAsk: Int,
} {
  let lateAdapted = provide { a: 100 } { lateAdaptCheck() };
  let handlerPure = callHandler(pureFn, 41);
  let handlerAsk = provide { a: 5 } { callHandler(askFn, 37) };
  let opaqueVarInner = BoxMod::checkInner();
  let opaqueVarOuter = BoxMod::unwrap(idBoxVarOuter(BoxMod::make(#A)));
  let opaqueEffAsk = provide { a: 10 } { BoxEffMod::call(idBoxEffOuter(BoxEffMod::wrap(askFn)), 32) };
  let dualRecAsk = provide { a: 7 } {
    try {
      runDualRec(#Tag, askRecStep)
    } catch _ {
      #Tag => -1,
    }
  };
  {
    lateAdapted,
    handlerPure,
    handlerAsk,
    opaqueVarInner,
    opaqueVarOuter,
    opaqueEffAsk,
    dualRecAsk,
  }
}
"#;
    let res = run_yuzu_e2e("late_adapt_and_effect_alias", src)?;
    assert_eq!(res["lateAdapted"], 11);
    assert_eq!(res["handlerPure"], 42);
    assert_eq!(res["handlerAsk"], 42);
    assert_eq!(res["opaqueVarInner"], 1);
    assert_eq!(res["opaqueVarOuter"], 1);
    assert_eq!(res["opaqueEffAsk"], 42);
    assert_eq!(res["dualRecAsk"], 7);
    Ok(())
}
