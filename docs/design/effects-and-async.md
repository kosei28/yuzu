# エフェクトシステム・非同期・静的解析設計（`yuzu_ty` / `yuzu_analysis`）

本ドキュメントは、Yuzu の透過エフェクト（`Ask` / `Throw`）、非同期実行（`async` / `await` / `Task<T, E>` / `detach`）、`match` / `try ... catch` の網羅性検査と Row Narrowing、および `Task` の消費強制（Must-Use）解析の詳細設計を定義します。  
対応仕様：[`language-spec.md` §3.3, §4.2, §5](../spec/language-spec.md)

---

## 1. 透過エフェクト行（`Ask` と `Throw`）の型検査

Yuzu の関数本体を型検査する際、現在のスコープは **Ambient Effect State** を持ちます：

```rust
pub struct AmbientEffects {
    /// 現在のスコープ内で蓄積されている Ask 要求フィールド行
    /// （初期状態は `{ ..?ask_tail }`）
    pub ask_row: RecordRow,
    /// 現在のスコープ内で蓄積されている Throw 送出バリアント行
    /// （初期状態は `[ ..?throw_tail ]`）
    pub throw_row: VariantRow,
    /// エフェクト行変数 `..E` 経由で伝播される抽象エフェクト（高階関数内）
    pub poly_tail: EffectTail,
    /// `await` が許可されるコンテキストか（async fn / async closure / detach 内）
    pub is_async_ctx: bool,
}
```

### 1.1 各構文におけるエフェクト規則

1. **エフェクト付き関数の呼び出し `f(args)`**:
   - `f` のシグネチャが `! { Ask<R_req>, Throw<V_err>, ..E_f }` のとき：
     - `Ask`: `R_req` の各必須フィールド `(k: T)` について、現在の `ambient.ask_row` に対して `{ k: T, ..?fresh }` を単一化する（**自動合流**。同名フィールドが既に要求されていれば型を単一化し、異なるフィールドなら追加される）。
     - `Throw`: `V_err` の各送出タグ `#Tag(T)` について、現在の `ambient.throw_row` に対して `[#Tag(T) | ..?fresh]` を単一化する（**自動合流**）。
     - `..E_f`: 高階関数呼び出し等でエフェクト行変数を持つ場合、呼び出し側の `ambient` と単一化して透過伝播する。
2. **`perform Ask()`**:
   - 式の型は `Ty::Record(ambient.ask_row)`（正確には新鮮な行変数経由で `ambient.ask_row` と共有されるレコード型）。
   - `let { db, metrics } = perform Ask();` のパターン検査が `db: ?T1, metrics: ?T2` を `ambient.ask_row` へ自動的に登録する。
3. **`provide envExpr { body }`**:
   - `envExpr` を現在の外側スコープで型検査し、閉じた（または既知フィールドを持つ）レコード型 `{ k1: T1, k2: T2, ... }` を得る。
   - `body` を新しい内側 `AmbientEffects`（`inner_ask` は新鮮な行変数、`inner_throw` は外側と共有）で型検査する。
   - `body` 検査終了後、`inner_ask` に要求された各フィールド `k: U` を走査：
     - `k` が `envExpr` に含まれる場合：`unify(U, env_ty[k])` を実行し、**`k` を消去**する。
     - `k` が `envExpr` に含まれない場合：外側 `outer_ambient.ask_row` へ `k: U` を伝播する（**部分提供**）。
4. **`throw expr;`**:
   - `expr` を型検査してバリアント型 `[#Tag(T) | ..?r]` を得る（閉じた複数タグのバリアント変数も `throw err;` で再送出可能）。
   - `expr` のタグ群を `ambient.throw_row` に合流させ、文の型は `Ty::Never` とする。
5. **`try { body } catch err { arms... }`**:
   - `body` を新しい内側 `AmbientEffects`（`inner_ask` は外側共有、`inner_throw` は新鮮な `VariantRow`）で型検査する。
   - `body` が送出し得るバリアント行を `V_body` とする。
   - `catch` の各 `arm` パターンを解析し、**ガードなしで確実に捕捉されるタグ集合 `V_caught`** と、**捕捉されず残るタグ集合 `V_rem = V_body \ V_caught`** を計算する（Row Narrowing、後述 §2）。
   - `V_rem` が空でなければ、`V_rem` を外側の `outer_ambient.throw_row` へ伝播する（**エラーの部分捕捉**）。
   - すべて捕捉された場合（`V_rem` が空 / `Never`）、`Throw` エフェクトはこの `try ... catch` 境界で完全に消去される！
   - `body` の結果型と各 `catch` 腕の結果型を単一化する。
6. **関数境界での照合（Signature Check）**:
   - 関数本体検査終了後、蓄積された `ambient.ask_row` のすべての要求フィールドが宣言シグネチャの `Ask<R_decl>` に含まれ型が一致することを検証する（欠落があれば「未宣言の `Ask` コンテキストフィールド `db` が必要です」エラー `E0401`）。
   - 同様に、蓄積された `ambient.throw_row` のすべての送出タグが宣言シグネチャの `Throw<V_decl>` に含まれペイロード型が一致することを検証する（欠落があれば「未宣言のエラー `#DbDown` が送出される可能性があります」エラー `E0402`）。

---

## 2. 網羅性検査・Row Narrowing・決定木（`yuzu_analysis::exhaustiveness`）

`match` 式および `try ... catch` に対して、**Luc Maranget のパターン行列（Usefulness）アルゴリズム**を採用します。

### なぜ Maranget アルゴリズムか
- タプル・レコード・ネストしたバリアント・OR パターン `p1 | p2`・ガード `if cond`・リテラル（`Bool`, `Int`, `String`）を単一の理論枠組みで統一処理できる。
- 不足ケースの**具体的な反例（Witness）**を自動生成できる（例：「`#Err(#Timeout(_))` が処理されていません」）。
- 網羅性検査と同じモデルから、JS コード生成用の最適な**決定木（Decision Tree）**を直接構築でき、二重実装を防げる。

### Yuzu 固有の拡張：多相バリアントと Row Narrowing

1. **閉じたバリアント `[#A | #B(Int)]`**:
   - コンストラクタ集合は有限 `{ #A, #B }`。すべてカバーされていればワイルドカード `_` なしで網羅と判定。
2. **開いたバリアント `[#Idle | #Ready(T) | ..Rest]`**:
   - コンストラクタ集合は `{ #Idle, #Ready } ∪ { UnknownTail(..Rest) }` とみなす。
   - **Row Narrowing の計算**:
     - アームを上から順に走査する。
     - **ガードなし**のトップレベルタグパターン `#Idle` や `#Ready(_)`（内部パターンが反駁不能な場合）にマッチしたタグを `handled_tags` へ記録する。
     - 変数束縛アーム `other => ...` に到達したとき、`other` の型を元の型から `handled_tags` を差し引いた **`[..Rest]`**（残余タグのみを含む行）に絞り込む！
     - ガード付きアーム（`#Ready(x) if x > 0 => ...`）は実行時に失敗し得るため、`handled_tags` には加えない（健全性の維持）。
3. **冗長（到達不能）アームの検出**:
   - あるアーム `p_i` が先行アーム群 `P_{0..i-1}` に対して `useful(P, p_i) == false` の場合、到達不能アーム警告（`W0410`）を発行する。
4. **`try ... catch` への適用**:
   - `match` では未カバーケースはエラー `E0410` だが、`try ... catch` では未カバーのバリアントタグがそのまま `V_rem` として外側スコープの `Throw` へ再送出（伝播）される。
   - ただし、存在しないタグ（`V_body` に含まれないタグ）を `catch` しようとした場合はエラー（または厳格検査として `E0411`）とする。

---

## 3. 非同期関数（`async` / `await` / `detach`）の規則

1. **`async fn` の呼び出し型変換**:
   - 宣言：`async fn fetchUser(id: String) -> User ! { Ask<{ db: Db }>, Throw<[#NotFound | #DbDown]> }`
   - 呼び出し式 `fetchUser(id)` の評価：
     - `Ask<{ db: Db }>` は**呼び出し時点**の `ambient.ask_row` へ即座に要求・解決される（仕様 §5.2：「その場で `Ask<R>` コンテキストを解決して実行を開始」）。
     - `Throw<[#NotFound | #DbDown]>` は呼び出し時点の `ambient.throw_row` には**合流しない**。代わりに、戻り値型が **`Task<User, [#NotFound | #DbDown]>`** となる（`Throw` がない `async fn` の戻り値型は `Task<User, Never>`）。
2. **`await expr`**:
   - `ambient.is_async_ctx == true` でなければコンパイルエラー `E0420`（`await` は `async fn` / `async` クロージャ / `detach` ブロック内のみ）。
   - `expr` の型を `Task<?T, ?E>` と単一化する。
   - `?E` が `Never`（空バリアント）でなければ、`?E` を現在の `ambient.throw_row` へ合流させる。
   - `await expr` 全体の型は `?T` となる。
3. **`detach { body };`**:
   - `body` を `is_async_ctx = true`、**`inner_throw = Closed(Empty)`**（いかなる未捕捉 `Throw` も禁止）、`inner_ask = 外側共有` で型検査する。
   - `body` 内で捕捉されない `throw` や `await` 経由のエラーが残った場合、`E0421`（「`detach` ブロック内のエラーはすべて `try ... catch` で捕捉する必要があります」）を発行する。
   - `detach` 文の実行は `Task` 値を返さず（`Unit` 文）、背景実行の完了を待たない。

---

## 4. `Task<T, E>` の消費強制（Must-Use）静的解析（`yuzu_analysis::must_use`）

仕様 §5.2 の Must-Use 規則は、`await` 忘れによるサイレントなエラー握り潰しを防ぐ Yuzu の重要な安全装置です。これを曖昧なヒューリスティックではなく、**TIR 上の軽量 CFG に対する前方データフロー解析**として厳密に実装します。

### 4.1 Must-Use 型の判定（`contains_task(ty) -> bool`）

型 `ty` が消費強制対象かは以下の再帰関数（メモ化＋循環型防止付き）で判定します：

- `Ty::Task { .. }` → `true`
- `Ty::Tuple(elems)` → いずれかの要素が `contains_task`
- `Ty::Array(elem)` → `contains_task(elem)`
- `Ty::Dict(_, val)` → `contains_task(val)`
- `Ty::Record(row)` → いずれかのフィールド型が `contains_task`
- `Ty::Variant(row)` → いずれかのペイロード型が `contains_task`
- `Ty::Opaque` → 定義モジュール内のみ基底型を検査（モジュール外で `Task` を隠蔽する不透明型を定義したい場合は、将来 `#[must_use]` 属性相当を検討。デフォルトでは基底型に `Task` を含む不透明型も `contains_task = true` とするのが最も安全！）
- `Ty::Fn` → `false`（関数値自体は実行前のクロージャであり進行中タスクではない）
- その他プリミティブ → `false`

### 4.2 解析対象と禁止パターン（すべてコンパイルエラー `E0430`）

各関数の TIR から軽量 CFG を構築し、`contains_task(ty) == true` であるローカル束縛 `LocalId` ごとに状態 `State ∈ { Unconsumed, Consumed }` を追跡します。

1. **式文での直接破棄**: `fetchUser(id);` のように `contains_task(expr.ty)` な式の結果が `;` で捨てられた場合 → 即座にエラー `E0430`。
2. **ワイルドカード `_` への束縛**: `let _ = fetchUser(id);` やパターン分解での `let (_, ok) = pairWithTask;` で `contains_task` な値が `_` に捨てられた場合 → エラー `E0430`。
3. **消費イベント（`Unconsumed → Consumed` 遷移）**:
   以下のいずれかに該当した時点で、その変数は `Consumed` となる：
   - `await task` のオペランドとして使用（同一 `Task` 変数の複数回 `await` は合法）
   - `return task;` または関数末尾式として返却
   - 別の関数呼び出し・クロージャ呼び出しの引数として引き渡し（例：`Async::all([t1, t2])`）
   - 別の構造（タプル・レコード・配列・バリアント）へ組み込み（※その新しい束縛へ Must-Use 義務が引き継がれる）
   - クロージャによるキャプチャ（キャプチャ先クロージャが値として返却・引き渡しされた場合）
4. **分岐合流（`if` / `match` / `try`）**:
   - 制御フローの合流点では**保守的（May-Be-Unconsumed）**にマージする：`merge(s1, s2) = if s1 == Consumed && s2 == Consumed { Consumed } else { Unconsumed }`。
   - これにより「`if cond { await t; }` のように片方の分岐でだけ `await` して `else` で忘れる」ミスを確実に検出する！
5. **再代入（`let mut`）とスコープ終端**:
   - `let mut t = fetchA(); t = fetchB();` のように `Unconsumed` 状態の変数へ上書き代入した場合 → エラー `E0430`。
   - **正常スコープ終端**（ブロック末尾・ループ反復末尾・関数正常リターン）で `Unconsumed` な変数が残っている場合 → エラー `E0430`。
6. **異常終了経路（`throw` / 早期 `return`）の扱い**:
   - 仕様 §5.2 の `loadDashboard` のように、`userTask` と `cartTask` を並行起動したあと `await userTask` が `#NotFound` を `throw` する経路では、`cartTask` は `await` に到達しない。
   - このように**例外送出（`throw` / `await` の潜在的エラー送出）エッジ**では `Unconsumed` をコンパイルエラーとせず、実行時の **Unhandled Rejection 防止ラッパ（`$yuzuSpawn`）** が安全に拒否を吸収する設計とする（[`codegen-js.md`](./codegen-js.md) 参照）。
   - 一方、明示的な正常早期 `return expr;` で他の `Unconsumed` タスクを放置して戻るケースは、`await` 忘れ防止のためエラー `E0430` とする（意図的なバックグラウンド実行には `detach { ... };` を使う設計原則と完全に整合する）。
