# JavaScript コード生成・ランタイム表現設計（`yuzu_js`）

本ドキュメントは、検証済み TIR から人間可読な ES Modules（`.mjs`）および最小ランタイム（`_std/*.mjs`）を生成するバックエンド（`yuzu_js`）の詳細設計を定義します。  
対応仕様：[`language-spec.md` §1, §8, §9](../spec/language-spec.md)

### モジュール構成（`yuzu_js`）

- `ast.rs`: ES Module 向け構造化 JS AST（`JsModule`, `JsImport`, `JsStmt`, `JsExpr`, `JsPat`）
- `hygiene.rs`: JS 予約語・制限識別子・非書き込みグローバルのエスケープとローカル変数シャドーイング衛生化
- `naming.rs`: `$yuzu_async_<id>` / `$yuzu_priv_<id>` / デュアルエクスポート判定 / モジュール識別子割当の単一情報源（`ModuleNames`）
- `imports.rs`: `yuzu_std::StdRuntimeFile::deps()` を用いた `_std/*.mjs` 推移依存閉包計算と ESM インポート管理（`ImportTable`）
- `extern_abi.rs`: 対称的・型駆動の FFI 境界計画（`JsCoercion`, `ExternFnBoundary`, `ExternThrowPassThrough`, `plan_extern_fn`, `fn_returns_task`, `extern_returns_task`）
- `link.rs`: マルチファイル ESM リンク計画（`plan_project_links` — `TirProject` 非破壊での公開エクスポート表・クロスファイル特殊化用 `$yuzu_priv_<id>` 導出・相対 POSIX パス生成）
- `runtime_assets.rs`: `std/runtime/*.mjs` の埋め込みアセット（`runtime_source`）
- `lower/{mod,item,async_abi,extern_abi,expr,stmt,pattern}.rs`: モジュール状態（`ModuleLowerer`）と関数/定数/クロージャ単位状態（`FnLowerer`）を分離した Destination-Driven ローワリング
- `printer.rs`: 防御的括弧付け・`\u{2028}`/`\u{2029}` エスケープ・`["__proto__"]` 計算プロパティ対応の ESM プリティプリンタ

---

## 1. バックエンド設計目標

1. **1 ファイル 1 モジュール（`.yuzu` → `.mjs`）**: ソース構造と出力構造を 1 対 1 に対応させ、バンドラなしで Node.js / Deno / ブラウザで直接実行可能にする。
2. **ゼロコスト消去**: 型注釈・行変数・不透明型ラッパ・`comptime fn` 定義を出力から完全に除去する。
3. **人間可読な出力**: 無意味な一時変数や過剰な IIFE（即時実行関数）を避け、手書き JS に近い素直な制御構文へ落とす。
4. **構造的安全性**: 生の文字列連結を禁止し、専用の軽量 **JS AST（`JsModule`）＋衛生化（Hygiene）＋プリティプリンタ**を通じて、JS 予約語衝突・演算子優先順位ミス・ASI（セミコロン自動挿入）バグを構造上排除する。

---

## 2. 値・型の実行時表現マッピング

仕様 §9 に完全準拠しつつ、コーナーケース（`BigInt`、`Dict`、引数なし/ありバリアント）を明確化します。

| Yuzu 要素 | 出力される JavaScript 表現 | 備考 |
| :--- | :--- | :--- |
| `()` (`Unit`) | `undefined` | 文位置で値が不要な場合は式自体を省略可 |
| `Bool` / `Int` / `Float` / `String` | `boolean` / `number` / `number` / `string` | 1 対 1 対応。`Int` は符号反転（`(-x) + 0`）・乗算（`(a * b) + 0`）・整数除算/剰余・`Json::decode<Int>` で IEEE 754 `-0` を `+0` へ正規化（`Float` は `-0.0` を保持） |
| `BigInt` (`9007n`) | `9007n` | ネイティブ JS `bigint` |
| タプル `(a, b)` | `[a, b]` | 固定長配列 |
| 配列 `[1, 2, 3]` | `[1, 2, 3]` | イミュータブル規約のため `++` は `[...a, ...b]`（破壊的 `push` は行わない） |
| レコード `{ a: 1, b: "x" }` | `{ a: 1, b: "x" }` | スプレッド `{ ...rec, k: v }` はそのまま `{ ...rec, k: v }` |
| `Dict<K, V>` | `new Map(...)` | `Float` を除くプリミティブキー限定（`E0341`）・プロトタイプ汚染回避（`__proto__` キー安全）。値比較の `$yuzuEq` は IEEE 754 に従い `NaN` を不一致（`false`）とする |
| 引数なしバリアント `#Idle` | `{ type: "Idle" }` | `value` プロパティを持たない |
| 引数付きバリアント `#Loaded(u)` | `{ type: "Loaded", value: u }` | 内部レコードに `type`/`value` があっても衝突しない |
| 不透明型 `Email::T` | 基底型の値そのまま（`"a@b.com"`） | ラッパ完全消去 |
| 構造的等値 `a == b` | ・プリミティブ：`a === b`<br>・複合型：`$yuzuEq(a, b)` | 型情報に基づきプリミティブ時はランタイム呼出ゼロ |
| 連結 `a ++ b` | ・`String`：`a + b`<br>・`Array<T>`：`[...a, ...b]` | TIR で解決済みの `ResolvedBinOp` に従い分岐 |

> **`Dict` にプレーンオブジェクトではなく `Map`（または `Object.create(null)`）を使う理由**:  
> `std:json` の `#Obj(Dict<String, Value>)` で外部入力 JSON に `"__proto__"` や `"constructor"` キーが含まれていた場合、プレーン JS オブジェクト `{}` を使うとプロトタイプ汚染や予期せぬメソッド衝突が起きます。`Map` ベース（不変操作 API）にすることでセキュリティと健全性を両立します。

---

## 3. エフェクト呼び出し規約（Effect ABI）と変換規則

各関数の JS 呼び出し規約（`EffectAbi`）は **`Pure`** と **`WithCtx`** の 2 層に分類し、以下のように出力します（なお内部 `async fn` は §4.1 の通り同期 `function` として `$yuzuTask(...)` を返します）。

> **設計根拠（2 層 Effect ABI と極小 `_std/` ランタイム）**: 全関数に `$ctx` を渡す統一 ABI は純粋関数の JS 可読性と相互運用性を損ない、逆に全高階関数をモジュール横断で完全モノモーフィゼーションすると 1 ファイル 1 モジュールの分割コンパイル原則に反します。2 層 ABI（`Pure` / `WithCtx`）＋最小アダプタ（`EffectAdapt`）と、オンデマンド出力の極小 `_std/` ランタイムにより、自然な JS 出力・分割コンパイル・`Task` 非同化安全性を両立します。

| 関数のエフェクト種別 | ABI | 内部 JS シグネチャ | 例 |
| :--- | :--- | :--- | :--- |
| **Pure / `Throw` のみ（`Ask` なし・`..E` なし）** | `Pure` | `function f(a, b)` | `function add(a, b)` |
| **`Ask<R>` を持つ関数** | `WithCtx` | `function f($ctx, a, b)` | `function fetchUser($ctx, id)` |
| **エフェクト多相関数（`..E` を持つ高階関数等）** | `WithCtx` | `function mapArray($ctx, xs, f)` | `$ctx` を透過伝播（純粋呼び出し時は `{}`） |

### 3.1 関数値の ABI 適合（`TirExprKind::EffectAdapt`）
エフェクト多相な高階関数 `mapArray($ctx, xs, f)` は内部でコールバックを `f($ctx, item)` として呼び出します。

- **インラインクロージャ** `(x) => x * 2` が直接渡された場合：パラメータに `$ctx` を足した `($ctx, x) => x * 2` を直接出力（ラッパ追加なし）。
- **既存の純粋関数値** `double`（ABI が `(x) => ...`）が渡された場合：`($ctx, $a0) => double($a0)` という軽量アダプタを自動挿入。
- **既存の `Ask` 付き関数値**（ABI が `($ctx, x) => ...`）が渡された場合：アダプタ不要でそのまま渡す。

### 3.2 `perform Ask()` と `provide` の変換
- `let { db, metrics } = perform Ask();` → `const { db, metrics } = $ctx;`
- `(perform Ask()).db` → `$ctx.db`
- 値位置の `perform Ask()`（閉じた型 `{ a: T, b: U }` / `{}`）→ `{ a: $ctx.a, b: $ctx.b }` / `{}` のように静的型に含まれるフィールドだけを射影し、外側 `provide` の余剰フィールドがレコード値へ漏洩しないようにする。
- `provide { db: realDb } { body }`:
  - 外側にも `$ctx` がある場合：`const $ctx1 = { ...$ctx, db: realDb };` を束縛して `body` 内の `Ask` 呼び出しに `$ctx1` を渡す。
  - 外側に `$ctx` がない場合：`const $ctx1 = { db: realDb };` を束縛。

### 3.3 `throw` / `try ... catch` の変換
- `throw #BadReq(msg);`:
  ```js
  throw $yuzuThrow({ type: "BadReq", value: msg });
  ```
- `throw #NotFound;`:
  ```js
  throw $yuzuThrow({ type: "NotFound" });
  ```
  ※ `$yuzuThrow`（`std/runtime/runtime.mjs`）は `Object.defineProperty` で非列挙プロパティ `$yuzuThrow: true` を付与する。
- `try { body } catch err { arms... }`:
  ```js
  let $res;
  try {
    $res = /* body */;
  } catch ($err) {
    if (!$err || $err.$yuzuThrow !== true) throw $err;
    // パターン決定木による分岐
    if ($err.type === "NotFound") {
      $res = /* arm 1 */;
    } else {
      // 未一致の $yuzuThrow ペイロードは常に再送出する
      throw $err;
    }
  }
  ```
  ※ 静的に全タグを網羅している場合でも、`$err.$yuzuThrow !== true` チェックと未一致時の `throw $err;`（`on_fail_rethrow`）を常に出力し、外部の不測のランタイム例外や想定外の FFI `$yuzuThrow` 値が `undefined` として握り潰されることを防ぐ。

---

## 4. `async` / `Task` / `extern` の変換

### 4.1 非 Thenable タスク表現と未処理拒否（Unhandled Rejection）防止境界
仕様 §9：「並行開始された `Task` が早期リターン等で未待機のまま失敗した場合でも未処理拒否クラッシュを起こさないよう、`async fn` の起動境界では内部的にエラー捕捉ラッパが付与される。」

さらに ECMAScript の Promise / Thenable 自動同化（`PromiseResolve` によるネスト Promise のフラット化や `{ then: fn }` レコードの誤呼び出し）による型安全性破壊を防ぐため、Yuzu 内部の `Task<T, E>` と `async` 戻り値は非公開 `Symbol` でタグ付けされた非 Thenable ラッパ（`$yuzuTask` / `$yuzuBox` / `$yuzuPromise` / `$yuzuUnbox`）で表現します：

```js
// runtime.mjs の極小ヘルパー
const $YUZU_BOX = Symbol("yuzuBox");
const $YUZU_TASK = Symbol("yuzuTask");

export function $yuzuBox(v) {
  return { [$YUZU_BOX]: true, v };
}

export function $yuzuTask(promise) {
  promise.catch(() => {});
  return { [$YUZU_TASK]: true, p: promise };
}

export function $yuzuPromise(x) {
  return x && x[$YUZU_TASK] === true ? x.p : x;
}

export function $yuzuUnbox(res) {
  return res && res[$YUZU_BOX] === true ? res.v : res;
}
```

- **Promise / Thenable 同化の完全防止**:
  - `async fn` / `async` クロージャは同期関数として `$yuzuTask((async () => { ... return $yuzuBox(val); })())` を返します。
  - `await task` は `$yuzuUnbox(await $yuzuPromise(task))` へ展開され、同期的にアンボックスするため、`val` が `Task<T, E>` であっても `{ then: (Int) -> Int }` であっても ECMAScript による自動同化・チェック例外漏洩・デッドロックが一切起きません。
  - `$yuzuTask` が生成時に `.catch(() => {})` を付与するため、未待機タスクが失敗しても Node.js の `unhandledRejection` が発火しません（後から `$yuzuUnbox(await $yuzuPromise(task))` を実行すれば元の `$yuzuThrow` が正確に再スローされます）。
- **外部 JS 境界の相互運用**:
  - ファイルルートおよび公開インライン `mod`（ネストした公開 `mod` やインライン `pub use` を含む）の `pub async fn`・`Task<T, E>` を返す同期 `pub fn`・`pub extern` 非同期/Task 関数、ならびにファイルルートから `pub use` / `pub from ... use` で再エクスポートされた非同期/Task 関数は、Yuzu モジュール間呼び出し用の内部エクスポート `$yuzu_async_<id>`（`$yuzuTask` 返却）に加えて、外部 JS 呼び出し元向けに標準の JS `Promise` ラッパ（ルートでは `export async function <name>(...)`、公開インライン `mod` プロパティでは `async (...) => $yuzuUnbox(await $yuzuPromise(...))`）を出力します。
  - `extern` FFI 境界では型構造に応じた対称的な変換（`JsCoercion`）を適用します。`extern async fn` は `$yuzuTask` + `$yuzuBox` + `#JsError` 拒否ラッパで包んで Yuzu 側へ渡し、`Task<T, E>` の受渡しは `_std/runtime.mjs` の `$yuzuFromPromise(raw, onReject, onResolve)` / `$yuzuToPromise(x, mapOk)` 経由で変換します（ユーザーコード側で `const Promise = ...` とシャドーイングされてもグローバル `Promise` を安全に参照できます）。変換はレコード・配列・タプル・バリアント（`Option` を含む）へ再帰適用され（内部に変換不要なコンテナはゼロコストで `Identity` へ縮約）、高階関数（`WithCtx` / `async` / `Task` 返却コールバック引数、および `extern fn` や返却レコード内の JS 関数・メソッド値）にも自動で `$ctx` 転送・Promise 変換・`#JsError` 捕捉アダプタを挿入します。

### 4.2 `extern` FFI 境界の変換
仕様 §8.1 の `from "npm:pg" extern { ... }` は以下のように ESM インポート＋安全なエラー変換・`$yuzuTask` ラッパへ落とす：

```js
import { createPool as $imp_0_createPool, query as $imp_1_query } from "pg";

function createPool($a0) {
  try {
    return $imp_0_createPool($a0);
  } catch ($e) {
    if ($e && $e.$yuzuThrow === true && $e.type === "JsError") throw $e;
    throw $yuzuThrow({ type: "JsError", value: $e });
  }
}

function query($a0, $a1, $a2) {
  return $yuzuTask((async () => {
    try {
      return $yuzuBox(await $imp_1_query($a0, $a1, $a2));
    } catch ($e) {
      if ($e && $e.$yuzuThrow === true && $e.type === "JsError") throw $e;
      throw $yuzuThrow({ type: "JsError", value: $e });
    }
  })());
}
```
- `npm:pg` プレフィックスは出力 JS で `"pg"` へ正規化する（Node.js / 各種 ESM ランタイム標準解決と完全一致）。

---

## 5. 式指向構文とパターン決定木の人間可読なローワリング

### 5.1 文コンテキスト認識ローワリング（Destination-Driven Lowering）
Yuzu の `if`, `match`, `try`, ブロック `{ ... }` はすべて式ですが、安易にすべてを IIFE `(() => { ... })()` で包むと可読性が落ち、さらに内部の `await` / `return` / `break` / `continue` が壊れます。

そこで **`EmitTarget`** を引き回す Destination-Driven Lowering（文位置）と `lower_expr_to_value`（値位置での一時変数巻き上げ）を組み合わせています：

```rust
pub(super) enum EmitTarget {
    /// 関数末尾位置: 各分岐の末尾を直接 `return <expr>;` にする
    Return,
    /// `let x = if ...`: 外側で `let x;` を宣言し各分岐で `x = <expr>;` にする
    Assign(String),
    /// 値が不要な文位置: そのまま文として出力
    Discard,
}
```

これにより、`if` / `match` / `try` 内部の `await`・`return`・`break`・`continue` がネイティブ JS の制御構文としてそのまま機能し、生成コードも人間が手書きしたように読みやすくなります。

### 5.2 パターン決定木 → JS `switch` / `if`
`yuzu_analysis::decision_tree` が構築した決定木を下ろします：
- バリアントタグの分岐（分岐数 3 以上）→ `switch ($scrutinee.type) { case "Ok": ... }`
- バリアントタグ（2 分岐以下）やガード・リテラル比較 → `if ($scrutinee.type === "Some") { ... } else { ... }`
- ガード付きアーム失敗時は決定木のフォールバック枝へ自然にフォールスルーする。

---

## 6. インライン `mod` とファイル出力・識別子衛生化

### 6.1 インライン `mod` の JS 出力表現
仕様 §6.1 のインラインモジュール `pub mod Email { pub fn parse(...) ... }` は、名前空間オブジェクトとして出力します：

```js
// 内部関数はフラットなマングル名で定義（最適化・スタックトレース視認性向上）
function Email__parse(s) { ... }
function Email__toStr(e) { ... }

// 前方・循環 `pub use` による TDZ ReferenceError を防ぐため、空シェル宣言＋代入の 2 パスで構築
export const Email = {};
Email.parse = Email__parse;
Email.toStr = Email__toStr;
```
- `"__proto__"` プロパティの代入には `$yuzuDefine`（`Object.defineProperty`）を使用してプロトタイプ汚染を防ぐ。
- 非公開 `mod internalId` は `export` せず、さらに `pub use internalId::{parseV2 as parseUserId};` は `export { internalId__parseV2 as parseUserId };` としてクリーンに再公開できる。
- 別ファイルインポート `from "./email.yuzu" use Email;`（ファイル全体のモジュール束縛）は `import * as Email from "./email.mjs";`、個別要素 `from "./ids.yuzu" use { UserId, OrderId as Oid };` は `import { OrderId as Oid } from "./ids.mjs";`（型のみの要素 `UserId` は完全消去）。

### 6.2 識別子衛生化（`yuzu_js::hygiene`）
Yuzu の予約語（31 語）に含まれないが **JavaScript では予約語・厳格モード禁止語**である識別子（例：`class`, `default`, `delete`, `do`, `enum`, `export`, `extends`, `finally`, `function`, `import`, `instanceof`, `new`, `null`, `package`, `private`, `protected`, `public`, `static`, `super`, `switch`, `this`, `typeof`, `var`, `void`, `with`, `yield`, `eval`, `arguments`）が Yuzu コードで使われた場合：
- ローカル変数・非公開関数は自動的に `$class`, `$default` 等へ無衝突リネームする（オブジェクトプロパティ名・`export { $default as default }` は JS 文法上合法なので公開名・フィールド名は不変に保つ）。
- ローカル変数の同一スコープ内シャドーイング（`let x = 1; let x = x + 1;`）も JS の `const x` 再宣言エラーを防ぐため、`const x = 1; const x$1 = x + 1;` へ決定的に連番リネームする。

---

## 7. 最小ランタイム（`_std/`）

- **最小ランタイム出力**: ビルド先ディレクトリ `<outDir>/_std/` に、実際に使用された標準補助モジュール（`runtime.mjs`, `core.mjs`, `async.mjs`, `json_bridge.mjs`）と、`yuzu_std::StdRuntimeFile::deps()` で計算される推移依存モジュールのみを出力する（ゼロ npm 依存）。
- **埋め込みアセット境界**: `std/runtime/*.mjs` は `yuzu_js::runtime_assets` に埋め込まれ、`yuzu_std` は純粋なメタデータクレートとして保つ。
- **出力パス境界保護**: ユーザーソースファイルの `_std/` 衝突、および相対 `extern` 指定子の `outDir` 脱出・`_std/` 衝突・コンパイル済み `.mjs` 衝突（`E0003`）と相対 `.mjs`/`.js` ファイル不在（`E0001`）は、`yuzu check` / `yuzu build` 共通で検出し出力を中止する。
