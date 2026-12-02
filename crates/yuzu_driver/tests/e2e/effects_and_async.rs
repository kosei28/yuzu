use crate::common::run_yuzu_e2e;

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
    // Verify 2-tier Effect ABI: pure `double` takes no `$ctx`, while `mapArray` takes `$ctx`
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

    let res = run_yuzu_e2e("effects_and_poly_hof", src)?;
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
fn e2e_async_concurrency_unhandled_rejection_guard_and_all()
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

    // Fire-and-forget background task without awaiting it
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
    let res = run_yuzu_e2e("async_concurrency_and_all", src)?;
    assert_eq!(res["okUser"], "user:alice");
    assert_eq!(res["okCart"], 42);
    assert_eq!(res["okAgain"], "user:alice");
    assert_eq!(res["earlyFailTag"], "NotFound");
    assert_eq!(res["allNums"], serde_json::json!([10, 20, 12]));
    Ok(())
}

#[test]
fn e2e_effect_abi_try_catch_eq_and_extern_callback_behavior()
-> Result<(), Box<dyn std::error::Error>> {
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
    let res = run_yuzu_e2e("effect_abi_and_eq", src)?;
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
fn e2e_effect_abi_async_and_const_evaluation() -> Result<(), Box<dyn std::error::Error>> {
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
    let res = run_yuzu_e2e("effect_abi_async_and_const", src)?;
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
fn e2e_ask_projection_try_capture_guarded_wrapper_and_effect_join()
-> Result<(), Box<dyn std::error::Error>> {
    let src = r#"
from "std:json" use Json;

// Forward-declared opaque and recursive aliases referenced before their declarations
fn readForward(x: ForwardBox, list: ForwardList) -> Int {
  let base = ForwardMod::unwrap(x);
  match list {
    #Nil => base,
    #Cons((h, _)) => base + h,
  }
}

pub mod ForwardMod {
  pub opaque type Inner = Int;
  pub fn make(n: Int) -> Inner { n }
  pub fn unwrap(v: Inner) -> Int { v }
}
type ForwardBox = ForwardMod::Inner;
type ForwardList = [#Nil | #Cons((Int, ForwardList))];

// Constructor-guarded generic alias & opaque wrappers directly guard recursion without Option
type OptBox<T> = [#Empty | #Full({ value: T })];
type Node = OptBox<Node>;

pub mod GuardedOpaque {
  pub opaque type OList<T> = [#Nil | #Cons((Int, T))];
  pub type IntList = OList<IntList>;
  pub fn nil() -> IntList { #Nil }
  pub fn cons(head: Int, tail: IntList) -> IntList { #Cons((head, tail)) }
  pub fn sum(xs: IntList) -> Int {
    match xs {
      #Nil => 0,
      #Cons((h, t)) => h + sum(t),
    }
  }
}

// Transparent opaque row wrappers propagate lacks constraints cleanly
pub mod OpaqueRows {
  pub opaque type WithId<..R> = { id: Int, ..R };
  pub fn make<..R>(r: { ..R }) -> WithId<..R> { { ...r, id: 7 } }
  pub fn getId<..R>(w: WithId<..R>) -> Int { w.id }
}

// Non-greedy effect join across pure and effectful sibling arguments
fn runBoth<..E>(f: () -> Int ! { ..E }, g: () -> Int ! { ..E }) -> Int ! { ..E } {
  f() + g()
}

async fn runBothAsync<..E>(f: () -> Int ! { ..E }, g: () -> Int ! { ..E }) -> Int ! { ..E } {
  f() + g()
}

fn pureTen() -> Int { 10 }
fn askA() -> Int ! { Ask<{ a: Int }> } { (perform Ask()).a }
fn askB() -> Int ! { Ask<{ b: Int }> } { (perform Ask()).b }
fn throwA() -> Int ! { Throw<[#ErrA(Int)]> } { throw #ErrA(5); }
fn throwB() -> Int ! { Throw<[#ErrB(Int)]> } { throw #ErrB(6); }

fn stub<..E>() -> () -> Int ! { ..E } { () => 0 }
fn idVal<T>(x: T) -> T { x }
fn invokeGeneric2<A, B, C, ..E>(f: (A, B) -> C ! { ..E }, x: A, y: B) -> C ! { ..E } {
  f(x, y)
}
fn withRunner<..E>(
  useRunner: ((() -> Int ! { ..E }) -> Int ! { ..E }) -> Int ! { ..E },
  extra: () -> Int ! { ..E },
) -> Int ! { ..E } {
  useRunner((f) => f()) + extra()
}
fn withCb<..E>(useCb: (() -> Int ! { ..E }) -> Int ! { ..E }) -> Int ! { ..E } {
  useCb(() => 0)
}

fn ifProvideNoLeak(cond: Bool) -> Int {
  let g = if cond { stub() } else { askA };
  provide { a: 42 } { g() }
}

fn ifTryNoLeak(cond: Bool) -> Int {
  let g = if cond { stub() } else { throwA };
  try { g() } catch _ { #ErrA(n) => n }
}

// `try` catching inferred throw capture vars without leaking handled tags
fn catchInferredPure(flag: Bool) -> Int {
  let thrower = (e) => { throw e; };
  try {
    if flag {
      thrower(#Boom(19));
    }
    1
  } catch _ {
    #Boom(n) => n,
  }
}

fn catchInferredPartial(flag: Bool) -> Int ! { Throw<[#Escape(Int)]> } {
  let thrower = (e) => { throw e; };
  try {
    if flag {
      thrower(#Handled(3));
    } else {
      thrower(#Escape(88));
    }
    0
  } catch _ {
    #Handled(n) => n,
  }
}

pub async fn main() -> {
  emptyEq: Bool,
  emptyJson: String,
  subEq: Bool,
  subJson: String,
  directAsk: Int,
  forwardVal: Int,
  nodeDepth: Int,
  opaqueSum: Int,
  opaqueRowId: Int,
  pureClosureVal: Int,
  joinPureAsk: Int,
  joinAskPure: Int,
  joinAskAB: Int,
  joinPurePure: Int,
  joinThrowCaught: Int,
  joinAsyncPureAsk: Int,
  ifProvideVal: Int,
  ifTryVal: Int,
  nestedRunnerPureAsk: Int,
  nestedRunnerAB: Int,
  nestedCbVal: Int,
  invokeGeneric2Val: Int,
  inferredCaught: Int,
  partialEscaped: Int,
} {
  let (emptyEq, emptyJson, subEq, subJson, directAsk) = provide { secret: 999, ok: 7 } {
    let empty: {} = perform Ask();
    let sub: { ok: Int } = perform Ask();
    let { ok } = perform Ask();
    (
      empty == {},
      Json::encode<{}>(empty),
      sub == { ok: 7 },
      Json::encode<{ ok: Int }>(sub),
      ok + (perform Ask()).ok,
    )
  };

  let forwardVal = readForward(ForwardMod::make(30), #Cons((12, #Nil)));

  let n1: Node = #Full({ value: #Empty });
  let n2: Node = #Full({ value: n1 });
  let nodeDepth = match n2 {
    #Empty => 0,
    #Full(r) => match r.value {
      #Empty => 1,
      #Full(_) => 2,
    },
  };
  let opaqueSum = GuardedOpaque::sum(
    GuardedOpaque::cons(10, GuardedOpaque::cons(32, GuardedOpaque::nil())),
  );
  let opaqueRowId = OpaqueRows::getId(OpaqueRows::make({ label: "ok" }));

  let explicitPure = () -> Int ! {} => 42;
  let pureClosureVal = explicitPure();

  let joinPureAsk = provide { a: 3 } { runBoth(pureTen, askA) };
  let joinAskPure = provide { a: 4 } { runBoth(askA, pureTen) };
  let joinAskAB = provide { a: 20, b: 22 } { runBoth(askA, askB) };
  let joinPurePure = runBoth(pureTen, pureTen);
  let joinThrowCaught = try {
    runBoth(throwA, throwB)
  } catch _ {
    #ErrA(v) => v,
    #ErrB(v) => v,
  };
  let joinAsyncPureAsk = provide { a: 5 } { await runBothAsync(pureTen, askA) };
  let ifProvideVal = ifProvideNoLeak(false);
  let ifTryVal = ifTryNoLeak(false);
  let nestedRunnerPureAsk = provide { a: 9 } {
    withRunner((run) => run(pureTen), askA)
  };
  let nestedRunnerAB = provide { a: 11, b: 22 } {
    withRunner((run) => run(askA) + run(askB), pureTen)
  };
  let nestedCbVal = provide { a: 15 } {
    withCb((cb) => {
      let g = idVal(if false { cb } else { askA });
      g()
    })
  };
  let invokeGeneric2Val = provide { a: 7 } {
    invokeGeneric2(runBoth, pureTen, askA)
  };

  let inferredCaught = catchInferredPure(true);
  let partialEscaped = try {
    catchInferredPartial(false)
  } catch _ {
    #Escape(v) => v,
  };

  {
    emptyEq,
    emptyJson,
    subEq,
    subJson,
    directAsk,
    forwardVal,
    nodeDepth,
    opaqueSum,
    opaqueRowId,
    pureClosureVal,
    joinPureAsk,
    joinAskPure,
    joinAskAB,
    joinPurePure,
    joinThrowCaught,
    joinAsyncPureAsk,
    ifProvideVal,
    ifTryVal,
    nestedRunnerPureAsk,
    nestedRunnerAB,
    nestedCbVal,
    invokeGeneric2Val,
    inferredCaught,
    partialEscaped,
  }
}
"#;
    let res = run_yuzu_e2e("ask_projection_and_inference", src)?;
    assert_eq!(res["emptyEq"], true);
    assert_eq!(res["emptyJson"], "{}");
    assert_eq!(res["subEq"], true);
    assert_eq!(res["subJson"], r#"{"ok":7}"#);
    assert_eq!(res["directAsk"], 14);
    assert_eq!(res["forwardVal"], 42);
    assert_eq!(res["nodeDepth"], 2);
    assert_eq!(res["opaqueSum"], 42);
    assert_eq!(res["opaqueRowId"], 7);
    assert_eq!(res["pureClosureVal"], 42);
    assert_eq!(res["joinPureAsk"], 13);
    assert_eq!(res["joinAskPure"], 14);
    assert_eq!(res["joinAskAB"], 42);
    assert_eq!(res["joinPurePure"], 20);
    assert_eq!(res["joinThrowCaught"], 5);
    assert_eq!(res["joinAsyncPureAsk"], 15);
    assert_eq!(res["ifProvideVal"], 42);
    assert_eq!(res["ifTryVal"], 5);
    assert_eq!(res["nestedRunnerPureAsk"], 19);
    assert_eq!(res["nestedRunnerAB"], 43);
    assert_eq!(res["nestedCbVal"], 15);
    assert_eq!(res["invokeGeneric2Val"], 17);
    assert_eq!(res["inferredCaught"], 19);
    assert_eq!(res["partialEscaped"], 88);
    Ok(())
}

#[test]
fn e2e_order_independent_effect_join_std_type_args_and_opaque_task()
-> Result<(), Box<dyn std::error::Error>> {
    let src = r#"
from "std:async" use Async;

fn pureInc(n: Int) -> Int {
  n + 1
}

fn askInc(n: Int) -> Int ! { Ask<{ x: Int }> } {
  n + (perform Ask()).x
}

fn askA(n: Int) -> Int ! { Ask<{ a: Int }> } {
  n + (perform Ask()).a
}

fn askB(n: Int) -> Int ! { Ask<{ b: Int }> } {
  n + (perform Ask()).b
}

fn first<T>(a: T, _b: T) -> T { a }
fn second<T>(_a: T, b: T) -> T { b }
fn makePure() -> (Int) -> Int { pureInc }
fn specFirst<comptime _Tag: type, T>(a: T, _b: T) -> T { a }
fn specHof<comptime T: type, ..E>(_x: T, f: (Int) -> Int ! { ..E }) -> Int ! { ..E } {
  f(5)
}

pub mod OpaqueErrMod {
  pub opaque type Err = [#Fail(String)];

  pub async fn fail() -> Int ! { Throw<[#Fail(String)]> } {
    throw #Fail("opaque-boom");
  }

  pub fn makeTask() -> Task<Int, Err> {
    fail()
  }
}

async fn okTask(n: Int) -> Int {
  n * 2
}

pub async fn main() -> {
  arrPureFirst: Int,
  arrAskFirst: Int,
  arrAB: Int,
  arrBA: Int,
  ifPureFirstTrue: Int,
  ifPureFirstFalse: Int,
  ifAskFirstTrue: Int,
  ifAskFirstFalse: Int,
  ifAB: Int,
  matchPureFirst: Int,
  matchAskFirst: Int,
  tryPureFirst: Int,
  tryAskFirst: Int,
  genericFirstPureAsk: Int,
  genericSecondPureAsk: Int,
  genericFirstAskPure: Int,
  genericSecondAskPure: Int,
  genericFirstAB: Int,
  arrWithCallAndField: Int,
  nestedIfJoin: Int,
  arrWithNestedIf: Int,
  genericNestedIf: Int,
  matchNestedIf: Int,
  specNestedIf: Int,
  specHofClosureVal: Int,
  stdTypeArgsSum: Int,
  caughtOpaqueTask: Int,
} {
  provide { x: 10, a: 3, b: 4 } {
    let fns1 = [pureInc, askInc];
    let fns2 = [askInc, pureInc];
    let fnsAB = [askA, askB];
    let fnsBA = [askB, askA];

    let callAll = (xs: Array<(Int) -> Int ! { Ask<{ x: Int }> }>, v: Int) => {
      let mut sum = 0;
      for f in xs {
        sum = sum + f(v);
      }
      sum
    };
    let callAllAB = (xs: Array<(Int) -> Int ! { Ask<{ a: Int, b: Int }> }>, v: Int) => {
      let mut sum = 0;
      for f in xs {
        sum = sum + f(v);
      }
      sum
    };

    let arrPureFirst = callAll(fns1, 5);
    let arrAskFirst = callAll(fns2, 5);
    let arrAB = callAllAB(fnsAB, 5);
    let arrBA = callAllAB(fnsBA, 5);

    let pickIf1 = (c: Bool) => if c { pureInc } else { askInc };
    let pickIf2 = (c: Bool) => if c { askInc } else { pureInc };
    let pickIfAB = (c: Bool) => if c { askA } else { askB };

    let ifPureFirstTrue = pickIf1(true)(5);
    let ifPureFirstFalse = pickIf1(false)(5);
    let ifAskFirstTrue = pickIf2(true)(5);
    let ifAskFirstFalse = pickIf2(false)(5);
    let ifAB = pickIfAB(true)(5) + pickIfAB(false)(5);

    let pickMatch1 = (v: [#A | #B]) => match v {
      #A => pureInc,
      #B => askInc,
    };
    let pickMatch2 = (v: [#A | #B]) => match v {
      #A => askInc,
      #B => pureInc,
    };
    let matchPureFirst = pickMatch1(#A)(5) + pickMatch1(#B)(5);
    let matchAskFirst = pickMatch2(#A)(5) + pickMatch2(#B)(5);

    let pickTry1 = (boom: Bool) => try {
      if boom { throw #Boom; }
      pureInc
    } catch _ {
      #Boom => askInc,
    };
    let pickTry2 = (boom: Bool) => try {
      if boom { throw #Boom; }
      askInc
    } catch _ {
      #Boom => pureInc,
    };
    let tryPureFirst = pickTry1(false)(5) + pickTry1(true)(5);
    let tryAskFirst = pickTry2(false)(5) + pickTry2(true)(5);

    let genericFirstPureAsk = first(pureInc, askInc)(5);
    let genericSecondPureAsk = second(pureInc, askInc)(5);
    let genericFirstAskPure = first(askInc, pureInc)(5);
    let genericSecondAskPure = second(askInc, pureInc)(5);
    let genericFirstAB = first(askA, askB)(5) + second(askA, askB)(5);

    // Compound/indirect siblings (`Call`, `FieldAccess`, nested `If`, `fn<comptime T: type>`) must
    // preserve their snapshotted pre-join runtime ABI and emit `EffectAdapt` on `Pure -> WithCtx`.
    let recHolder = { f: pureInc };
    let arrWithCallAndField = callAll([pureInc, makePure(), recHolder.f, askInc], 5);
    let pickNestedIf = (c1: Bool, c2: Bool) => if c1 {
      if c2 { pureInc } else { makePure() }
    } else {
      askInc
    };
    let nestedIfJoin = pickNestedIf(true, true)(5) + pickNestedIf(true, false)(5) + pickNestedIf(false, true)(5);
    let arrWithNestedIf = callAll([if true { pureInc } else { pureInc }, askInc], 5);
    let genericNestedIf = first(if true { pureInc } else { pureInc }, askInc)(5);
    let pickMatchNested = (v: [#A | #B]) => match v {
      #A => if true { pureInc } else { pureInc },
      #B => askInc,
    };
    let matchNestedIf = pickMatchNested(#A)(5) + pickMatchNested(#B)(5);
    let specNestedIf = specFirst<Int>(if true { pureInc } else { pureInc }, askInc)(5);
    let runSpecHof = (cb) => specHof(1, cb);
    let specHofClosureVal = runSpecHof(askInc) + runSpecHof(pureInc);

    // Explicit type arguments on polymorphic standard library builtins.
    let arrLen = Array::len<Int>([10, 20, 30]);
    let arrElem = match Array::get<Int>([10, 20], 1) {
      #Some(v) => v,
      #None => 0,
    };
    let d0 = Dict::empty<String, Int>();
    let d1 = Dict::set<String, Int>(d0, "k", 7);
    let dVal = match Dict::get<String, Int>(d1, "k") {
      #Some(v) => v,
      #None => 0,
    };
    let allRes = await Async::all<Int, Never>([okTask(3), okTask(4)]);
    let all0 = match Array::get<Int>(allRes, 0) {
      #Some(v) => v,
      #None => 0,
    };
    let all1 = match Array::get<Int>(allRes, 1) {
      #Some(v) => v,
      #None => 0,
    };
    let stdTypeArgsSum = arrLen + arrElem + dVal + all0 + all1;

    // External opaque variant Task error handled with catch-all.
    let caughtOpaqueTask = try {
      await OpaqueErrMod::makeTask()
    } catch _ {
      _ => 99,
    };

    {
      arrPureFirst,
      arrAskFirst,
      arrAB,
      arrBA,
      ifPureFirstTrue,
      ifPureFirstFalse,
      ifAskFirstTrue,
      ifAskFirstFalse,
      ifAB,
      matchPureFirst,
      matchAskFirst,
      tryPureFirst,
      tryAskFirst,
      genericFirstPureAsk,
      genericSecondPureAsk,
      genericFirstAskPure,
      genericSecondAskPure,
      genericFirstAB,
      arrWithCallAndField,
      nestedIfJoin,
      arrWithNestedIf,
      genericNestedIf,
      matchNestedIf,
      specNestedIf,
      specHofClosureVal,
      stdTypeArgsSum,
      caughtOpaqueTask,
    }
  }
}
"#;
    let res = run_yuzu_e2e("coherence_effect_join_std_args_opaque_task", src)?;
    assert_eq!(res["arrPureFirst"], 21);
    assert_eq!(res["arrAskFirst"], 21);
    assert_eq!(res["arrAB"], 17);
    assert_eq!(res["arrBA"], 17);
    assert_eq!(res["ifPureFirstTrue"], 6);
    assert_eq!(res["ifPureFirstFalse"], 15);
    assert_eq!(res["ifAskFirstTrue"], 15);
    assert_eq!(res["ifAskFirstFalse"], 6);
    assert_eq!(res["ifAB"], 17);
    assert_eq!(res["matchPureFirst"], 21);
    assert_eq!(res["matchAskFirst"], 21);
    assert_eq!(res["tryPureFirst"], 21);
    assert_eq!(res["tryAskFirst"], 21);
    assert_eq!(res["genericFirstPureAsk"], 6);
    assert_eq!(res["genericSecondPureAsk"], 15);
    assert_eq!(res["genericFirstAskPure"], 15);
    assert_eq!(res["genericSecondAskPure"], 6);
    assert_eq!(res["genericFirstAB"], 17);
    assert_eq!(res["arrWithCallAndField"], 33);
    assert_eq!(res["nestedIfJoin"], 27);
    assert_eq!(res["arrWithNestedIf"], 21);
    assert_eq!(res["genericNestedIf"], 6);
    assert_eq!(res["matchNestedIf"], 21);
    assert_eq!(res["specNestedIf"], 6);
    assert_eq!(res["specHofClosureVal"], 21);
    assert_eq!(res["stdTypeArgsSum"], 44);
    assert_eq!(res["caughtOpaqueTask"], 99);
    Ok(())
}
