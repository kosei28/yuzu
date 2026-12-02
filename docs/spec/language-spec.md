# Yuzu プログラミング言語仕様書

## 1. 設計目標と基本原則

Yuzu（拡張子 `.yuzu`）は、[ECMAScript Modules](https://developer.mozilla.org/ja/docs/Web/JavaScript/Guide/Modules) へ直接コンパイルされる静的型付けプログラミング言語である。小さな直交する言語コアから高い静的安全性と実用的な表現力を導き出すことを目的とし、以下の基本原則に基づく。

* **実用的な型健全性（Pragmatic Type Soundness）**：暗黙の型変換、未検査のキャスト、暗黙の `null` / `undefined` を持たず、すべての値・コンテキスト（`Ask`）・検査例外（`Throw`）に正確な静的型を付与する。ファイル直下のトップレベル実行における未処理の例外や未待機の `Task` を過剰に禁止するのではなく、関数・式で値や例外をハンドリングしようとした際に常に正しい型で安全に実装できることを保証する。
* **単一化ベースの明示的な型推論**：暗黙の部分型付け（Subtyping）を持たず、パラメトリック多相と行多相（Row Polymorphism）の単一化（Unification）によって型を決定する。モジュール境界となる関数シグネチャは型を明示し、関数本体では局所型推論を行う。
* **単一言語によるコンパイル時計算**：型変換専用のメタ言語やマクロ構文を持たず、制限されたコンパイル時評価（`comptime`）と通常の制御構文によって型走査とコード生成を行う。
* **ゼロコスト消去とJavaScript親和性**：型注釈、行変数、不透明型はコンパイル時に完全消去され、大規模なランタイムを必要としない人間可読なJavaScriptコードを1ファイル1モジュールで出力する。

## 2. 字句構造と基本構文

### 2.1 文字コード・コメント・識別子

ソースファイルは UTF-8 で記述する。空白文字（スペース、タブ、改行）はトークン区切りとして扱う。

* 行コメント：`//` から行末まで
* ブロックコメント：`/*` から `*/` まで（ネスト可能）
* ドキュメントコメント：`///`（直後の宣言に付与される）

識別子は `[A-Za-z_][A-Za-z0-9_]*` に従う。慣習として、変数・関数・フィールド名には `camelCase`（外部データ構造に合わせる場合は `snake_case` も可）、型名・型パラメータ・モジュール名には `PascalCase` を用いる。先頭に `#` を伴う識別子（例：`#Some`、`#InvalidInput`）は多相バリアントのコンストラクタタグを表す。

### 2.2 予約語

以下の31語は予約語であり、通常の識別子として使用できない。

```text
as        async     await     break     catch     comptime
const     continue  else      extern    false     fn
for       from      if        in        let       match
mod       mut       opaque    perform   provide   pub
return    throw     true      try       type      use
while
```

### 2.3 式指向ブロックと文

Yuzuは式指向言語である。波括弧 `{ ... }` で囲まれたブロックは式であり、末尾にセミコロンを持たない最後の式の評価結果がそのブロック全体の値となる。末尾の文が `;` で終わる場合、ブロックの値は `()`（`Unit` 型）となる。

```rust
let label = if count > 0 {
  "active"
} else {
  "empty"
};
```

### 2.4 変数束縛と定数

ローカル束縛は `let` を用い、デフォルトで再代入不可である。ローカルでの再代入を許可する場合は `let mut` を用いる。再代入は式ではなく文（`ident = expr;`）として記述し、`let mut` で束縛されたローカル変数識別子のみ左辺に指定できる（レコードフィールドや配列要素への破壊的代入は行えない）。コンパイル時に値が確定する定数は `const` で宣言する。

```rust
const MAX_RETRIES: Int = 3;

let name = "yuzu";
let mut attempts = 0;
attempts = attempts + 1;
```

## 3. 型システム

### 3.1 プリミティブ型と組み込みコンテナ型

複合データを含まない基本型および標準コンテナ型は以下の通りである。数値型間の暗黙変換およびデフォルト数値型への暗黙フォールバックは行わない（整数リテラルは `Int`、小数・指数リテラルは `Float`、`n` 接尾辞付き整数リテラルは `BigInt` となる）。リテラルおよび `comptime` 評価での `Int` 安全整数範囲超過はコンパイルエラーとなり、実行時の `+`, `-`, `*` は JavaScript の `number` 演算へ直接出力される。

| 型 | リテラル・表記例 | 意味とJavaScript実行時表現 |
| :--- | :--- | :--- |
| `Unit` | `()` | 意味のある値を持たない型。実行時は `undefined` |
| `Never` | （値なし） | 到達不能およびエラーなしを表す空の型 |
| `Bool` | `true`, `false` | 真偽値。実行時は `boolean` |
| `Int` | `42`, `-10`, `1_000`, `0xff` | [IEEE 754 倍精度安全整数範囲](https://developer.mozilla.org/ja/docs/Web/JavaScript/Reference/Global_Objects/Number)（`-(2^53 - 1)` 〜 `2^53 - 1`）の整数。実行時は `number` |
| `Float` | `3.14`, `1.0e-5` | IEEE 754 倍精度浮動小数点数。実行時は `number` |
| `BigInt` | `9007199254740993n` | 任意精度整数。実行時は `bigint` |
| `String` | `"hello\n"` | UTF-16 コード単位列のイミュータブル文字列。実行時は `string` |
| `(T1, T2, ...)` | `(1, "ok")` | 要素数2以上の固定長タプル。実行時は固定長配列 `[1, "ok"]` |
| `Array<T>` | `[1, 2, 3]` | 同種要素のイミュータブル配列。実行時はJavaScript配列 |
| `Dict<K, V>` | `Dict::empty()` | キー型 `K`（`Unit`, `Never`, `Bool`, `Int`, `BigInt`, `String` のいずれか。`Float` は `NaN` 非反射のため不可）・値型 `V` のイミュータブル辞書。実行時は `Map` ベース表現 |
| `Task<T, E>` | `fetchUser(id)` | 結果型 `T`・エラー型 `E` の進行中非同期タスク。実行時は `Promise` |

### 3.2 レコード型とレコード行多相

レコードは名前付きフィールドの集合（直積）を表す。部分型付けによる暗黙のフィールド切り捨ては行わず、行変数（`..R`）によって未知のフィールド集合を型安全に保持・拡張する。

* **閉じたレコード型**：`{ id: String, count: Int }`（指定フィールドのみを持つ）
* **開いたレコード型**：`{ id: String, ..R }`（`id: String` に加え、行変数 `..R` が表す任意の残余フィールド集合を持つ）

レコード行はラベルの一意性を保証する。型表記 `{ k: T, ..R }` は整形式条件として暗黙に「`..R` が `k` を含まない（Lacks 制約 `R \ k`）」を伴い、表面構文に専用の制約記法は持たない。

レコードリテラルでは同名変数のフィールド省略記法 `{ id, count }`、およびスプレッド構文 `{ ...base, updatedAt: now }` を使用できる。式位置における空の波括弧 `{}` は空レコードリテラル（型 `{}`）を表し、`Unit` 値には常に `()` を用いる（関数本体や `if` / `for` 等のブロック構文位置における `{}` は `Unit` を返す空ブロックとして扱う）。単一の `{ x }` は常に変数 `x` を評価するブロック式とし、1 フィールド短縮レコードリテラルは末尾カンマ付きの `{ x, }` または明示形の `{ x: x }` で記述する。スプレッド更新において対象フィールドが既に存在する場合はその型で更新され（開いた行に対する型上書きは入力 `{ k: Old, ..R }` → 出力 `{ k: New, ..R }` で表現する）、存在しない場合はフィールドが追加される。

```rust
fn attachAudit<..R>(rec: { ..R }, now: Int) -> { updatedAt: Int, ..R } {
  { ...rec, updatedAt: now }
}
```

### 3.3 多相バリアント型とバリアント行多相

Yuzuは公称 `enum` 構文やタグなしUnion型を持たず、すべての直和型を角括弧 `[...]` で表記する多相バリアント（Polymorphic Variants）に統一する。タグは `#` 接頭辞で記述し、事前の型宣言なしに値を生成できる。各タグは0個または1個のペイロード値を持つ（複数値を伴う場合はタプルまたはレコードをペイロードとする）。0引数タグ `#None` と `Unit` をペイロードに持つ `#None(())` は型検査・実行時表現ともに厳密に別物として区別される。

* **閉じたバリアント型**：`[#Idle | #Loading | #Loaded(User)]`
* **開いたバリアント型**：`[#Idle | ..V]`（`#Idle` または行変数 `..V` に含まれる任意のタグ）

不在値および結果型は、言語組み込みの特別構文ではなく、プリリュード（自動導入される標準定義）の型エイリアスとして定義される。

```rust
pub type Option<T> = [#Some(T) | #None];
pub type Result<T, E> = [#Ok(T) | #Err(E)];
```

`match` 式において一部のタグを処理し、残余パターンを変数で受け取った場合、その変数の型からは処理済みのタグが自動的に除去（Row Narrowing）される。

```rust
fn unwrapOrSkip<T, ..Rest>(state: [#Idle | #Ready(T) | ..Rest]) -> Option<[..Rest]> {
  match state {
    #Idle     => #None,
    #Ready(_) => #None,
    other     => #Some(other), // `other` の型は `[..Rest]`
  }
}
```

### 3.4 不透明型（Opaque Types）

`opaque type` はモジュール境界を用いたゼロコストの型抽象化機構である。

```rust
pub mod Email {
  pub opaque type T = String;

  pub fn parse(raw: String) -> T ! { Throw<[#InvalidEmail(String)]> } {
    if !String::contains(raw, "@") {
      throw #InvalidEmail(raw);
    }
    raw
  }

  pub fn toStr(email: T) -> String {
    email
  }
}
```

* **モジュール内の透過性**：定義された `mod`（またはファイル直下であればそのファイル）およびその内部にネストされた子孫インライン `mod` の内部スコープにおいてのみ、`T` は右辺の基底型（`String`）と完全に同一の型として扱われる。
* **モジュール外の不透明性**：定義モジュールの外部からは、`T` は基底型と一切の互換性を持たない独立した型として扱われる。暗黙の上位型変換は存在せず、値の生成・検査・変換はすべてそのモジュールが公開する関数を経由する。
* **ゼロコスト消去**：コンパイル後のJavaScriptでは不透明型のラッパは一切生成されず、基底型の値がそのまま使用される。

### 3.5 型エイリアスと再帰型

`type` 宣言による型エイリアスは、バリアント・レコード・タプル・組み込みコンテナ（`Array`, `Dict`, `Task`）・関数型のいずれかでガードされた自己再帰および相互再帰を許容する（例：`Json::Value`）。構成子によるガードを持たない直接循環（例：`type A = A;`）はコンパイルエラーとなる。

## 4. 式・演算子・制御構文

### 4.1 演算子と優先順位

高い優先順位から順に以下の演算子を提供する。

| 優先順位 | 演算子 | 結合性 | 型と意味 |
| :--- | :--- | :--- | :--- |
| 1 | `expr.field`, `fn(args)` | 左 | フィールド参照、関数呼び出し |
| 2 | `!x`, `-x`, `await x` | 右 | 論理否定（`Bool -> Bool`）、符号反転（`Int`, `Float`, `BigInt`）、非同期タスク待機 |
| 3 | `*`, `/` | 左 | 乗算（`Int`, `Float`, `BigInt`）、除算（`Int` は 0 方向切り捨て整数除算・除数 `0` 時は `0`、`Float` は IEEE 754 浮動小数点除算） |
| 4 | `+`, `-`, `++` | 左 | 加減算（同一数値型同士）、文字列・配列連結（`++`） |
| 5 | `<`, `<=`, `>`, `>=` | 非結合 | 順序比較（`Int`, `Float`, `BigInt`, `String`） |
| 6 | `==`, `!=` | 非結合 | 構造的等値比較（関数型・`Task`・モジュール外の不透明型を除く全データ型） |
| 7 | `&&` | 左 | 短絡論理積（`Bool`） |
| 8 | `\|\|` | 左 | 短絡論理和（`Bool`） |
| 9 | `\|>` | 左 | パイプ演算子。右辺は常に呼び出し形とし、`x \|> f(a, b)` は `f(x, a, b)`、`x \|> f()` は `f(x)` に脱糖される |

整数同士の `/` は 0 方向切り捨て整数除算を行い、除数が `0` の場合は `0` を返す（`Int` 型に `NaN` や非整数が混入しない）。ゼロ除算を明示的に分岐したい場合は標準ライブラリの `Int::div(a, b) -> Option<Int>` および `Int::rem(a, b) -> Option<Int>` を使用できる。配列の添字アクセスは境界外参照を防ぐため `Array::get(xs, index) -> Option<T>` を使用する。構造的等値比較（`==`, `!=`）は、不透明型の定義モジュール（および子孫インライン `mod`）内では基底型が比較可能であれば許可され、`Float` の等値比較は IEEE 754（JavaScript の `===`）に従う。

### 4.2 分岐・パターンマッチ・反復

`match` 式は対象型の全ケースに対する網羅性検査（Exhaustiveness Check）を強制する。パターンにはリテラル、変数束縛、ワイルドカード `_`、タプル分解 `(a, b)`、レコード分解 `{ id, .. }`、バリアント分解 `#Tag(pat)`、ORパターン `p1 | p2`、および条件ガード `pat if cond => expr` を記述できる。

```rust
let message = match response {
  #Ok({ name, .. }) if name != "" => "Hello, " ++ name,
  #Ok(_)                          => "Hello, anonymous",
  #Err(#NotFound | #Forbidden)    => "Access denied",
};
```

手続き的な反復には `for item in array { ... }` および `while cond { ... }` を用いる。ループ内では `break` と `continue` を使用できる。

### 4.3 関数とクロージャ

トップレベル関数およびモジュール内関数は、引数型・戻り値型・エフェクト行の明示を必須とする（戻り値が `Unit` の場合は `-> Unit` を省略可能。`comptime T: type` を持つ特殊化対象関数のエフェクト節は §7.2 を参照）。ローカルの無名関数（クロージャ）は引数型・戻り値型・エフェクト行が推論され、明示的に `! {}` を指定した場合は純粋性を強制する（戻り値型 `-> Type` を省略して `() ! {} => ...` のようにエフェクト節のみ記述することも可能）。高階関数はエフェクト行変数 `..E` によってコールバックのエフェクトを透過的に伝播できる。

```rust
fn mapArray<T, U, ..E>(xs: Array<T>, f: (T) -> U ! { ..E }) -> Array<U> ! { ..E } {
  let mut out = [];
  for item in xs {
    out = out ++ [f(item)];
  }
  out
}

let doubled = [1, 2, 3] |> mapArray((x) => x * 2);
```

## 5. エフェクトシステムと非同期実行

Yuzuは呼び出し時にそのまま透過伝播するエフェクト（環境依存と検査例外）をシグネチャ末尾の `! { ... }` で追跡し、実行の中断・並行化を伴う非同期処理を `async fn` / `await` / `Task<T, E>` によって明示的に制御する。

### 5.1 透過エフェクト行（`Ask` と `Throw`）

通常の関数定義および関数型では、エフェクトを持たない純粋関数は `! { }` を省略する（クロージャおよび `comptime T: type` を持つ関数では、`!` 省略時は本体からエフェクトを推論し、明示的な `! {}` で純粋性を強制する）。エフェクト行には以下の2種類およびエフェクト行変数 `..E` を記述できる。

| エフェクト表記 | 発生構文 | 消去・ハンドリング構文 | 意味 |
| :--- | :--- | :--- | :--- |
| `Ask<R>` | `perform Ask()` | `provide env { body }` | コンテキスト `R`（通常はレコード行）の参照 |
| `Throw<E>` | `throw #Tag(val)` | `try { body } catch err { ... }` | 多相バリアント型 `E`（例：`[#ErrA \| #ErrB]`）に属する検査付きエラーの送出 |

* **自動合流**：関数内で複数のエフェクト付き関数を呼び出すと、要求されるエフェクトが自動的に合成される。`Ask<{ db: Db }>` と `Ask<{ clock: Clock }>` を呼ぶ関数は `Ask<{ db: Db, clock: Clock }>` を要求する。
* **エラーの部分捕捉**：`try ... catch` で捕捉されたタグだけが `Throw` のバリアント型から除去され、すべてのタグを捕捉すると `Throw` エフェクト自体が消去される。
* **コンテキストの提供**：`provide { db: realDb } { expr }` により、提供されたフィールドが `Ask` のレコード行から消去され、すべて満たされた時点で `Ask` エフェクト自体が消去される。
* **上限宣言とトップレベル実行**：関数シグネチャの `Ask<R>` および `Throw<E>` は上限宣言（本体から推論されるエフェクト ⊆ 宣言エフェクト）として許容される。到達不能な `catch` 腕および明らかに不要な宣言タグは警告として報告される。すべての関数（`main` を含む）は `Throw<E>` を静的に追跡する。一方、ファイル直下（モジュールルート）に記述されたトップレベル文では、`try ... catch` なしの未処理 `Throw` を許容する（`Ask` には引き続き `provide` が必須）。特別なエントリーポイント関数は設けず、トップレベルで関数を呼び出したときにモジュール読み込み・実行時にそのまま実行される。

### 5.2 非同期関数（`async fn`）・`Task<T, E>`

* **非同期関数の定義と呼び出し**：`async fn name(...) -> T ! { Ask<R>, Throw<E> }`（無名クロージャは `async (x) => ...`）を呼び出すと、その場で `Ask<R>` コンテキストを解決して実行を開始し、完了を待たずに `Task<T, E>` 型のハンドルを返す（`Throw` を持たない場合は `Task<T, Never>` となる）。
* **待機（`await`）**：`await task` は `Task<T, E>` の完了まで処理を中断して結果 `T` を取り出し、`E` が `Never` でない場合は現在のスコープの `Throw` エフェクトへ `E` を合流させる。`await` は `async fn`、`async` クロージャ、およびファイル直下のトップレベル文（ES Modules の top-level `await`）で使用できる。
* **並行実行とバックグラウンド実行**：`Task<T, E>` 値は通常の第一級値として扱え、未消費のまま破棄してもコンパイルエラーにはならない（完了を待たないバックグラウンド処理は `async fn` の直接呼び出しや `(async () => { ... })()` で記述する）。同一 `Task` 変数を複数回 `await` することも合法である。複数のタスクを一括待機する関数として `std:async` が `Async::all<T, E>(tasks: Array<Task<T, E>>) -> Task<Array<T>, E>` 等を提供する。

```rust
pub async fn fetchUser(id: String) -> User
  ! { Ask<{ db: Db }>, Throw<[#NotFound | #DbDown]> }
{
  let { db } = perform Ask();
  match await db.findUser(id) {
    #Some(u) => u,
    #None    => throw #NotFound,
  }
}

pub async fn loadDashboard(id: String) -> Dashboard
  ! { Ask<{ db: Db, audit: Audit }>, Throw<[#NotFound | #DbDown]> }
{
  // ① 即座に待機する直列呼び出し
  let session = await verifySession(id);

  // ② `await` なしで呼ぶと即座に並行開始され Task ハンドルが返る
  let userTask: Task<User, [#NotFound | #DbDown]> = fetchUser(session.userId);
  let cartTask: Task<Cart, [#DbDown]>             = fetchCart(session.userId);

  // 必要な時点で待機
  let user = await userTask;
  let cart = await cartTask;

  // ③ 完了を待たないバックグラウンド処理はそのまま起動できる
  recordAccessLog(user.id);

  { user, cart }
}
```

## 6. モジュールと名前解決

### 6.1 ファイルモジュールとインラインモジュール

* 各 `.yuzu` ファイルはそれ自体が1つの匿名ルートモジュールとなる。ファイル自身のモジュール名をファイル先頭で宣言する構文は持たない。
* ファイル内部では `mod Name { ... }`（非公開）または `pub mod Name { ... }`（公開）によって入れ子の名前空間を定義できる。
* インライン `mod` はファイルシステム上のディレクトリ構造とは一切連動しない同一ファイル内専用の名前空間であり、**通常のレキシカルスコープ**に従う。外側のスコープで定義・`use` された識別子はインライン `mod` の内部から直接参照できる（内側で同名の識別子を定義した場合はシャドーイングとなる）。一方、モジュールの外側から内側へは `pub` が付与された要素のみが参照可能である。
* モジュール階層の解決にはすべて `::` を用い、実行時のレコードフィールド参照 `.` と明確に区別する。

### 6.2 可視性と再公開（`pub` / `pub use`）

すべての宣言（`fn`, `async fn`, `type`, `opaque type`, `const`, `mod`, `use`）はデフォルトで現在のモジュール内に閉じた非公開要素となる。`pub` を付与した宣言のみが外部へ公開される。

`pub use` を用いることで、内部モジュールの要素を親モジュール直下にフラット化して公開したり、内部実装名とは異なる公開名を付与したりできる。`from` を伴わない `use` は常に現在のスコープを起点とする。

```rust
mod internalId {
  pub opaque type RawUserId = String;
  pub fn parseV2(s: String) -> RawUserId ! { Throw<[#InvalidId]> } {
    if String::len(s) != 12 { throw #InvalidId; }
    s
  }
}

// 内部名 `RawUserId`, `parseV2` を隠し、フラットな公開APIとして露出する
pub use internalId::{RawUserId as UserId, parseV2 as parseUserId};
```

### 6.3 ファイル間の取り込み（`from ... use`）

別ファイルのモジュールを取り込む際は、必ず `from "<specifier>"` を先頭に記述する。パス指定子は先頭プレフィックスによって一意に解決先が定まり、拡張子省略やディレクトリ名による暗黙ファイル探索は行わない。

| 指定子形式 | 解決対象 | 例 |
| :--- | :--- | :--- |
| `"./*.yuzu"`, `"../*.yuzu"` | 現在のファイルからの相対パス（`.yuzu` 必須） | `from "./email.yuzu" use Email;` |
| `"#/*.yuzu"` | `yuzu.json` の `srcDir`（既定値 `"src"`）基準パス | `from "#/domain/ids.yuzu" use { UserId };` |
| `"std:*"` | コンパイラ組み込み標準ライブラリ | `from "std:json" use Json;` |
| `"npm:*"` | 外部JavaScriptパッケージ（`extern` またはラッパ経由） | `from "npm:pg" extern { ... }` |

取り込みと再公開の構文は以下の通りである。

```rust
// ファイル全体をローカルなモジュール名 `Auth` として束縛
from "#/auth/jwt.yuzu" use Auth;

// 個別要素・サブモジュール内の要素を選択・別名指定して取り込み
from "#/domain/ids.yuzu" use { UserId, OrderId as Oid };
from "#/auth/jwt.yuzu" use Token::{Claims, verify};

// 別ファイルの要素をそのまま、またはモジュール名付きで再公開
pub from "./ids.yuzu" use { UserId };
pub from "./payment.yuzu" use Payment;
```

ワイルドカードによる全要素一括取り込み・再公開（`*`）は禁止する。ファイル間の循環参照（`A.yuzu` → `B.yuzu` → `A.yuzu`）はコンパイルエラーとなる。これにより、すべての名前衝突はその単一ファイルの記述のみから静的に判定できる。

### 6.4 プリリュード（`std:prelude`）とプロジェクト設定（`yuzu.json`）

すべての `.yuzu` ファイルでは、`std:prelude` として以下の型および値モジュールが明示的な `use` なしで自動導入される。

* **自動導入される型**：`Unit`, `Never`, `Bool`, `Int`, `Float`, `BigInt`, `String`, `Array`, `Dict`, `Task`, `Option`, `Result`
* **自動導入される値モジュール**：`Int`, `String`, `Array`, `Dict`, および `comptime` 文脈限定の `Compile`

上記以外の標準モジュール（`Json`, `Async`, `Type`, `Unknown` 等）は、各 `"std:*"` から明示的に `use` する。

プロジェクトルートに配置する `yuzu.json` はモジュール解決モード等の言語挙動分岐を一切持たず、以下の最小スキーマのみを定義する（`srcDir` の既定値は `"src"`、`outDir` の既定値は `"dist"`）。

```json
{
  "name": "my-app",
  "version": "0.1.0",
  "srcDir": "src",
  "outDir": "dist"
}
```

## 7. コンパイル時評価（`comptime`）

Yuzuは型レベルの専用条件構文を持たず、最小限の `comptime` 機能によって型リフレクションと定数検証を行う。無限ループを防ぎ決定性を保証するため、すべての `comptime` 評価には一定のステップ数上限が課される。

### 7.1 定数検証関数（`comptime fn`）

`comptime fn` はコンパイル時定数のみを受け取ってコンパイル時に実行される純粋な同期関数である。条件違反時は `Compile::error(msg)` によって任意のコンパイルエラーを発生させられる。これにより、不透明型に対する定数リテラルの静的検証を実現する。

```rust
pub mod Port {
  pub opaque type T = Int;

  pub comptime fn lit(n: Int) -> T {
    if n < 1 || n > 65535 {
      Compile::error("Port literal must be between 1 and 65535");
    }
    n
  }
}

const HTTP_PORT: Port::T = Port::lit(8080); // コンパイル時検証済み
```

### 7.2 型パラメータ走査とインライン展開

関数のジェネリック型引数に `comptime T: type` を指定すると、標準モジュール `std:type` のリフレクション関数と `comptime if` / `comptime for` を用いて構造に応じたコードをコンパイル時に特殊化（Monomorphization）できる。通常の型／行パラメータと併用する場合は、すべての `comptime` パラメータをパラメータリストの先頭に配置する。`comptime T: type` を持つ関数でエフェクト節 `! { ... }` を省略した場合は特殊化結果の本体からエフェクトを推論し、明示的に `! {}` または `! { ... }` を記述した場合は宣言されたエフェクト上限（`! {}` は純粋）を強制する。`comptime if`（`else if` 連鎖可）は条件にコンパイル時定数 `Bool` を要求し、構文解析は両枝に対して行う一方、型検査・特殊化・コード生成は選択された枝のみに対して行う。

* `Type::isRecord(T)` / `Type::fields(T)`：レコード型の各フィールド情報（`name`, `ty`）を走査する。
* `Type::isVariant(T)` / `Type::variants(T)`：多相バリアント型の各タグ情報（`tag`, `payloadTy`）を走査する。
* `Type::isOpaque(T)` / `Type::hasDecl(T, name)` / `Type::callDecl(T, name, args...)`：不透明型の定義モジュール内の規約関数（`parseJson` 等）の有無を判定して呼び出す。可視性は**呼び出し元（使用箇所）の通常可視性規則**（定義モジュール内なら非公開関数も可、同一ファイル内の外側からは定義モジュール内 `pub` 関数、別ファイルからは公開到達可能な `pub` 関数のみ可）に従い、外部ライブラリの `fn<comptime T: type>` を経由する場合も呼び出し元の可視性文脈を引き継ぐ。定義モジュール外から不透明型の基底型を取り出すことはできない。

## 8. 外部JavaScript連携（FFI）と標準JSON変換

### 8.1 `extern` 宣言

外部JavaScriptランタイムや `npm:` パッケージの型・関数は `extern` ブロックで宣言する。`extern` ブロック内の関数はデフォルトで非公開であり、`pub` を付与することで外部へ公開できる。外部の未検証値は `std:ffi` の不透明型 `Unknown` として受け取り、例外やPromise拒否を起こしうる外部関数には必ず `Throw<[#JsError(Unknown)]>` を付与する。

```rust
from "std:ffi" use { Unknown };

pub extern type PgPool;

from "npm:pg" extern {
  fn createPool(connStr: String) -> PgPool ! { Throw<[#JsError(Unknown)]> };
  async fn query(pool: PgPool, sql: String, params: Array<Unknown>) -> Unknown
    ! { Throw<[#JsError(Unknown)]> };
}
```

### 8.2 標準JSON変換規約（`std:json`）

[RFC 8259 (JSON)](https://datatracker.ietf.org/doc/html/rfc8259) との相互変換を担う `std:json` は、設定オプションを一切持たない `Json::decode<comptime T: type>(raw: String)` と `Json::encode<comptime T: type>(val: T) -> String` を提供する。

1. **不透明型の委譲規則**：対象型 `T` が不透明型であり、呼び出し元の通常可視性規則のもとでその定義モジュールの `parseJson(v: Json::Value) -> T ! { Throw<[..E]> }`（エンコード時は `toJson(v: T) -> Json::Value`）にアクセスできる場合、`Json::decode` / `Json::encode` はその関数へ処理を委譲する（外部ファイルから利用する場合は定義モジュールを `pub mod` とし `pub fn` として公開する）。外部API固有の命名規則や特殊な判別構造はすべてこのパーサー関数内で吸収する。
2. **構造型の機械展開規則**：上記以外の型は、`comptime` 展開によって標準 JSON 表現と相互変換される。`Json::decode<T>` は入力 JSON が静的型 `T` の構造・値域に完全に適合することを実行時に検証し、不適合時は `#TypeMismatch(String)` を送出する。なお、`Option<Option<T>>`・`Option<Json::Value>` 等の `null` 表現が重なる型や、`Float` の非有限数（`NaN`, `Infinity`, `-Infinity` が JavaScript の `JSON.stringify` 準拠で JSON `null` に変換されるケース）も型安全性を損なわないためコンパイルエラーとはしない（往復の厳密な可逆性が必要な場合は明示的なバリアントまたは不透明型の `parseJson` / `toJson` を用いる）。

```rust
// std:json が公開する生のJSON値型
pub type Value = [
  | #Null
  | #Bool(Bool)
  | #Num(Float)
  | #Str(String)
  | #Arr(Array<Value>)
  | #Obj(Dict<String, Value>)
];
```

## 9. JavaScriptコード生成とランタイム表現

Yuzuコンパイラは型検査と `comptime` 展開の後、すべての型情報を消去して標準的なES Modules（`.mjs`）を出力する。多相バリアントは単一形状のオブジェクト `{ type, value }` に統一されるため、JSONの標準表現と内部メモリ表現が一致し、中身のレコードに `"type"` や `"value"` フィールドが存在してもキー衝突を起こさない。また、並行開始された `Task` が早期リターン等で未待機のまま失敗した場合でも未処理拒否クラッシュを起こさないよう、`async fn` の起動境界では内部的にエラー捕捉ラッパが付与される。

| Yuzu の構成要素 | 出力される JavaScript 表現 | 標準 JSON 表現（`std:json`） |
| :--- | :--- | :--- |
| `()` (`Unit`) | `undefined` | （フィールド値としては対象外） |
| `Bool` / `Int` / `Float` / `String` | `boolean` / `number` / `number` / `string` | 同左 |
| タプル `(a, b)` | `[a, b]` | `[a, b]` |
| レコード `{ a: 1, b: "x" }` | `{ a: 1, b: "x" }` | `{"a": 1, "b": "x"}` |
| 引数なしバリアント `#Idle` | `{ type: "Idle" }` | `{"type": "Idle"}` |
| 引数付きバリアント `#Loaded(u)` | `{ type: "Loaded", value: u }` | `{"type": "Loaded", "value": ...}` |
| `Option<T>` (`#Some(x)` / `#None`) | `{ type: "Some", value: x }` / `{ type: "None" }` | `x` または `null` |
| 不透明型 `Email::T`（基底 `String`） | 基底型の値そのまま（`"a@b.com"`） | `Email::toJson` の結果（未定義時はコンパイルエラー） |
| `fn f(x) -> R ! { Ask<C>, Throw<E> }` | `function f(ctx, x) { ... }` | （対象外） |
| `async fn f(x) -> R ! { Ask<C>, Throw<E> }` | `function f(ctx, x) { return $yuzuTask((async () => { ... return $yuzuBox(v); })()); }`（ファイルルートおよび公開インライン `mod` の `pub async fn`・`Task<T, E>` を返す同期 `pub fn`・`pub extern` 非同期/`Task` 関数、およびそれらの再エクスポートは外部 JS 向け `async function` ラッパも併設） | （対象外） |
| `await task` | `$yuzuUnbox(await $yuzuPromise(task))` | （対象外） |
| `throw #BadReq(msg)` | `throw $yuzuThrow({ type: "BadReq", value: msg })` | （対象外） |
| `from "./a.yuzu" use { foo };` | `import { foo } from "./a.mjs";` | （対象外） |

## 10. 一貫したサンプルプログラム

以下に、モジュール分割・不透明型パーサー・レコード行多相・`std:json`・`async fn` とエフェクト行を組み合わせた完全なプログラム例を示す。

```rust
// --- src/domain/order.yuzu ---
from "std:json" use Json;

pub mod Email {
  pub opaque type T = String;

  pub fn parse(s: String) -> T ! { Throw<[#InvalidEmail(String)]> } {
    if !String::contains(s, "@") {
      throw #InvalidEmail(s);
    }
    s
  }

  pub fn parseJson(v: Json::Value) -> T ! { Throw<[#InvalidEmail(String) | #ExpectedString]> } {
    match v {
      #Str(s) => parse(s),
      _       => throw #ExpectedString,
    }
  }

  pub fn toStr(e: T) -> String { e }
}

pub mod Payment {
  pub opaque type T = [
    | #Card({ brand: String, last4: String })
    | #Bank({ bankCode: String })
  ];

  // 外部JSON固有のキー名や判別方式は不透明型のパーサー関数内で吸収する
  pub fn parseJson(v: Json::Value) -> T ! { Throw<[#InvalidPayment]> } {
    match Json::getStr(v, "payment_method") {
      #Some("credit_card") => match (Json::getStr(v, "type"), Json::getStr(v, "last4")) {
        (#Some(brand), #Some(last4)) => #Card({ brand, last4 }),
        _                            => throw #InvalidPayment,
      },
      #Some("bank_transfer") => match Json::getStr(v, "bank_code") {
        #Some(bankCode) => #Bank({ bankCode, }),
        #None           => throw #InvalidPayment,
      },
      _ => throw #InvalidPayment,
    }
  }

  pub fn detail(p: T) -> [#Card({ brand: String, last4: String }) | #Bank({ bankCode: String })] {
    p
  }
}
```

```rust
// --- src/api/create_order.yuzu ---
from "std:json" use Json;
from "#/domain/order.yuzu" use { Email, Payment };

type CreateOrderInput = {
  email: Email::T,
  payment: Payment::T,
  note: Option<String>,
};

fn withId<..R>(rec: { ..R }) -> { id: String, ..R } ! { Ask<{ idGen: IdGen }> } {
  let { idGen } = perform Ask();
  { ...rec, id: idGen.nextUuid() }
}

pub async fn handlePostOrder(rawBody: String) -> HttpResponse
  ! { Ask<{ db: Db, idGen: IdGen, metrics: Metrics }>, Throw<[#DbUnavailable]> }
{
  try {
    let input = Json::decode<CreateOrderInput>(rawBody);
    let order = input |> withId();
    let { db, metrics } = perform Ask();

    await db.saveOrder(order.id, Email::toStr(order.email), Payment::detail(order.payment), order.note);

    metrics.increment("order.created");

    Http::json(201, { orderId: order.id })
  } catch err {
    #InvalidJson | #TypeMismatch(_) | #ExpectedString => Http::json(400, { error: "malformed_json" }),
    #InvalidEmail(addr)                               => Http::json(422, { error: "invalid_email", addr }),
    #InvalidPayment                                   => Http::json(422, { error: "invalid_payment" }),
  }
}
```

## 11. 形式文法要約（EBNF）

```ebnf
ModuleFile      = { Item | TopLevelStmt } ;

TopLevelStmt    = LetStmt
                | ForStmt
                | WhileStmt
                | ThrowStmt
                | AssignStmt
                | ExprStmt ;

Item            = [ "pub" ] ( ModDecl | TypeDecl | OpaqueDecl | ConstDecl | FnDecl | UseDecl | ExternDecl )
                | ExternBlock ;

ModDecl         = "mod" Ident "{" { Item } "}" ;
TypeDecl        = "type" Ident [ TypeParams ] "=" Type ";" ;
OpaqueDecl      = "opaque" "type" Ident [ TypeParams ] "=" Type ";" ;
ConstDecl       = "const" Ident ":" Type "=" Expr ";" ;

UseDecl         = [ "from" StringLit ] "use" UseTree ";" ;
UseTree         = Ident [ "as" Ident ]
                | "{" UseMember { "," UseMember } [ "," ] "}"
                | Ident "::" UseTree ;
UseMember       = Ident [ "as" Ident ] ;

ExternDecl      = "extern" "type" Ident [ TypeParams ] ";" ;
ExternBlock     = "from" StringLit "extern" "{" { ExternFn } "}" ;
ExternFn        = [ "pub" ] [ "async" ] "fn" Ident [ TypeParams ] "(" [ ParamList ] ")" [ "->" Type ] [ EffectClause ] ";" ;

FnDecl          = [ "comptime" | "async" ] "fn" Ident [ TypeParams ] "(" [ ParamList ] ")" [ "->" Type ] [ EffectClause ] Block ;
TypeParams      = "<" TypeParam { "," TypeParam } ">" ;
TypeParam       = ".." Ident
                | "comptime" Ident ":" "type"
                | Ident ;
ParamList       = Param { "," Param } [ "," ] ;
Param           = [ "comptime" ] Ident ":" Type ;

EffectClause    = "!" "{" [ EffectItem { "," EffectItem } [ "," ] ] "}" ;
EffectItem      = "Ask" "<" Type ">"
                | "Throw" "<" Type ">"
                | ".." Ident ;

Type            = PathType [ "<" TypeArg { "," TypeArg } ">" ]
                | "(" ")"
                | "(" Type "," Type { "," Type } ")"
                | "{" [ RecordTypeBody ] "}"
                | "[" VariantRow "]"
                | [ "async" ] "(" [ Type { "," Type } ] ")" "->" Type [ EffectClause ] ;
TypeArg         = Type | ".." Ident ;
RecordTypeBody  = FieldType { "," FieldType } [ "," ".." Ident ] [ "," ]
                | ".." Ident ;
FieldType       = Ident ":" Type ;
VariantRow      = [ "|" ] VariantCase { "|" VariantCase } [ "|" ".." Ident ]
                | ".." Ident ;
VariantCase     = "#" Ident [ "(" Type ")" ] ;
PathType        = Ident { "::" Ident } ;

Block           = "{" { Stmt } [ Expr ] "}" ;
Stmt            = LetStmt
                | ConstDecl
                | AssignStmt
                | ForStmt
                | WhileStmt
                | ReturnStmt
                | BreakStmt
                | ContinueStmt
                | ExprStmt ;
LetStmt         = "let" [ "mut" ] Pattern [ ":" Type ] "=" Expr ";" ;
AssignStmt      = Ident "=" Expr ";" ;
ForStmt         = [ "comptime" ] "for" Pattern "in" Expr Block ;
WhileStmt       = "while" Expr Block ;
ReturnStmt      = "return" [ Expr ] ";" ;
BreakStmt       = "break" ";" ;
ContinueStmt    = "continue" ";" ;
(* 文位置では BlockLikeExpr の直後で式を区切り、後続の二項・パイプ演算子とは結合しない *)
ExprStmt        = BlockLikeExpr [ ";" ]
                | Expr ";" ;
BlockLikeExpr   = Block | IfExpr | MatchExpr | TryExpr | ProvideExpr ;

Expr            = PipeExpr ;
PipeExpr        = OrExpr { "|>" PipeTarget } ;
PipeTarget      = PathExpr [ TypeArgs ] "(" [ ArgList ] ")"
                | PostfixExpr "(" [ ArgList ] ")" ;

OrExpr          = AndExpr { "||" AndExpr } ;
AndExpr         = EqExpr { "&&" EqExpr } ;
EqExpr          = CmpExpr [ ( "==" | "!=" ) CmpExpr ] ;
CmpExpr         = AddExpr [ ( "<" | "<=" | ">" | ">=" ) AddExpr ] ;
AddExpr         = MulExpr { ( "+" | "-" | "++" ) MulExpr } ;
MulExpr         = UnaryExpr { ( "*" | "/" ) UnaryExpr } ;
UnaryExpr       = ( "!" | "-" | "await" ) UnaryExpr
                | PostfixExpr ;

PostfixExpr     = PrimaryExpr { PostfixOp } ;
PostfixOp       = "." Ident
                | "(" [ ArgList ] ")" ;

PrimaryExpr     = Literal
                | PathExpr [ TypeArgs "(" [ ArgList ] ")" ]
                | "#" Ident [ "(" Expr ")" ]
                | "{" [ RecordExprBody ] "}"
                | "[" [ Expr { "," Expr } [ "," ] ] "]"
                | "(" ")"
                | "(" Expr ")"
                | "(" Expr "," Expr { "," Expr } [ "," ] ")"
                | IfExpr
                | "match" Expr "{" { MatchArm } "}"
                | "try" Block "catch" ( Ident | "_" ) "{" { MatchArm } "}"
                | "throw" Expr
                | "perform" "Ask" "(" ")"
                | "provide" Expr Block
                | Block
                | ClosureExpr ;

IfExpr          = [ "comptime" ] "if" Expr Block [ "else" ( Block | IfExpr ) ] ;
PathExpr        = Ident { "::" Ident } ;
TypeArgs        = "<" TypeArg { "," TypeArg } ">" ;
ArgList         = Expr { "," Expr } [ "," ] ;

RecordExprBody  = "..." Expr { "," RecordFieldInit } [ "," ]
                | RecordFieldInit { "," RecordFieldInit } [ "," ] ;
RecordFieldInit = Ident [ ":" Expr ] ;

ClosureExpr     = [ "async" ] "(" [ ClosureParams ] ")" [ "->" Type ] [ EffectClause ] ( "=>" Expr | Block ) ;
ClosureParams   = ClosureParam { "," ClosureParam } [ "," ] ;
ClosureParam    = Ident [ ":" Type ] ;

MatchArm        = Pattern [ "if" Expr ] "=>" ( Expr "," | Block [ "," ] ) ;
Pattern         = OrPattern ;
OrPattern       = AtomPattern { "|" AtomPattern } ;
AtomPattern     = "_"
                | Literal
                | "-" ( IntLit | FloatLit | BigIntLit )
                | Ident
                | "#" Ident [ "(" Pattern ")" ]
                | "(" ")"
                | "(" Pattern ")"
                | "(" Pattern "," Pattern { "," Pattern } [ "," ] ")"
                | "{" [ RecordPatBody ] "}" ;
RecordPatBody   = ".." [ "," ]
                | FieldPat { "," FieldPat } [ "," [ ".." [ "," ] ] ] ;
FieldPat        = Ident [ ":" Pattern ] ;
```
