# エフェクトシステム・非同期・静的解析設計（`yuzu_ty` / `yuzu_analysis`）

本ドキュメントは、Yuzu の透過エフェクト（`Ask` / `Throw`）、非同期実行（`async` / `await` / `Task<T, E>`）、および `match` / `try ... catch` の網羅性検査と Row Narrowing の詳細設計を定義します。  
対応仕様：[`language-spec.md` §3.3, §4.2, §5](../spec/language-spec.md)

---

## 1. 透過エフェクト行（`Ask` と `Throw`）の型検査

Yuzu の関数・クロージャ・`provide`・`try`・トップレベル文のスコープを型検査する際、現在のスコープは **Ambient Effect State** を持ちます：

```rust
pub(super) struct AmbientEffects {
    /// 現在のスコープ内で蓄積されている Ask 要求フィールドと既知の Ask フィールド型
    ask_fields: FxIndexMap<Symbol, (TyId, Span)>,
    known_ask_fields: FxIndexMap<Symbol, TyId>,
    ask_open_tails: Vec<(RowTail, Span)>,
    ask_capture_vars: Vec<AskCapture>,
    performed_ask_span: Option<Span>,
    /// 現在のスコープ内で蓄積されている Throw 送出バリアントタグ・開行・汎用/外部不透明エラー型
    throw_cases: FxIndexMap<Symbol, (Option<TyId>, Span)>,
    throw_open_tails: Vec<(RowTail, Span)>,
    throw_capture_vars: Vec<(RowVarId, Span)>,
    throw_ty_params: Vec<(TypeParamId, Span)>,
    throw_opaque_tys: Vec<(TyId, Span)>,
    /// エフェクト行変数 `..E` / `..?e` 経由で伝播される抽象エフェクト
    poly_tails: Vec<(EffectTail, Span)>,
    /// `await` が許可されるコンテキストか（async fn / async クロージャ / ファイル直下トップレベル文）
    is_async_ctx: bool,
    /// 実行時に `$ctx` が束縛されているか
    has_runtime_ctx: bool,
}
```

### 1.1 各構文におけるエフェクト規則

1. **エフェクト付き関数の呼び出し `f(args)`**:
   - `f` のシグネチャが `! { Ask<R_req>, Throw<V_err>, ..E_f }` のとき：
     - `Ask`: `R_req` の各必須フィールド `(k: T)` について、現在の `ambient.ask_row` に対して `{ k: T, ..?fresh }` を単一化する（**自動合流**。同名フィールドが既に要求されていれば型を単一化し、異なるフィールドなら追加される）。
     - `Throw`: `V_err` の各送出タグ `#Tag(T)` について、現在の `ambient.throw_row` に対して `[#Tag(T) | ..?fresh]` を単一化する（**自動合流**）。
     - `..E_f`: 高階関数呼び出し等でエフェクト行変数を持つ場合、呼び出し側の `ambient` と単一化して透過伝播する。
2. **`perform Ask()`**:
   - 式の型は `Ty::Record(RecordRow::open({}, RowTail::Infer(rv)))`（新鮮な行変数経由で `ambient.ask_row` へフィールドを登録するレコード型）。
   - `let { db, metrics } = perform Ask();` やフィールド参照・閉じた期待型による射影で要求された既知フィールドを `ambient.ask_row` へ登録し、スコープ終了時に残余行変数を閉じる。
   - 未知フィールドを含む多相開行 `{ ..R }` としての直接実体化（`perform Ask()` を `{ ..R }` に単一化すること）は `E0401` で拒否する（多相 `Ask<{ ..R }>` は関数呼び出し経由で伝播する）。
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
   - すべて捕捉された場合（`V_rem` が空 / `Never`）、`Throw` エフェクトはこの `try ... catch` 境界で完全に消去される。
   - `body` の結果型と各 `catch` 腕の結果型を単一化する。
6. **関数・クロージャ境界での照合（Signature Check）**:
   - 関数本体検査終了後、蓄積された `ambient.ask_fields` / `ask_open_tails` の要求が宣言シグネチャの `Ask<R_decl>` に含まれ型が一致することを検証する（欠落があれば「未宣言の `Ask` コンテキストフィールド `db` が必要です」エラー `E0401`）。
   - 同様に、蓄積された `ambient.throw_cases` / `throw_open_tails` の送出タグが宣言シグネチャの `Throw<V_decl>` に含まれペイロード型が一致することを検証する（欠落があれば「未宣言のエラー `#DbDown` が送出される可能性があります」エラー `E0402`）。
   - クロージャに明示的エフェクト節 `! { ... }` が指定された場合（空の `! {}` による純粋性強制を含む）、通常の関数と同様に本体エフェクトを宣言節と照合する。

---

## 2. 静的解析・網羅性検査・決定木（`yuzu_analysis`）

`yuzu_analysis` は TIR に対する静的解析とコード生成向け中間構造の構築を担当します（`TyInterner` を `&mut` で借用し、クローンなしで解析を実行します）：

- `exhaustiveness.rs`: `TirVisitor` を用いた Maranget パターン行列による網羅性検査（`E0410`）および到達不能アーム検出（`W0410`）
- `inhabited.rs`: 再帰型・空バリアントを考慮した最小不動点による型居住性判定（`is_inhabited`）
- `decision_tree.rs`: JS コード生成用の決定木（`DecisionTree` / `AccessPath`）構築（`exhaustiveness.rs` と共通の正規化リテラルキー `LitKey` を共有）
- `const_order.rs`: モジュール内 eager `const` の依存グラフ構築、循環初期化検出（`E0501`）、およびトポロジカル評価順（`ModuleConstOrder`）算出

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
     - 変数束縛アーム `other => ...` に到達したとき、`other` の型を元の型から `handled_tags` を差し引いた **`[..Rest]`**（残余タグのみを含む行）に絞り込む。
     - ガード付きアーム（`#Ready(x) if x > 0 => ...`）は実行時に失敗し得るため、`handled_tags` には加えない（健全性の維持）。
3. **冗長（到達不能）アームの検出**:
   - あるアーム `p_i` が先行アーム群 `P_{0..i-1}` に対して `useful(P, p_i) == false` の場合、到達不能アーム警告（`W0410`）を発行する。
4. **`try ... catch` への適用**:
   - `match` では未カバーケースはエラー `E0410` だが、`try ... catch` では未カバーのバリアントタグがそのまま `V_rem` として外側スコープの `Throw` へ再送出（伝播）される。
   - 存在しないタグ（`V_body` に含まれないタグ）を `catch` しようとした場合は型検査で `E0411` を発行し、`Throw` しない本体（`Never`）に対するワイルドカード／非バリアント `catch` 腕は解析フェーズで `W0410` 警告を発行する。

---

## 3. 非同期関数（`async` / `await` / `Task<T, E>`）の規則

1. **`async fn` の呼び出し型変換**:
   - 宣言：`async fn fetchUser(id: String) -> User ! { Ask<{ db: Db }>, Throw<[#NotFound | #DbDown]> }`
   - 呼び出し式 `fetchUser(id)` の評価：
     - `Ask<{ db: Db }>` は**呼び出し時点**の `ambient.ask_row` へ即座に要求・解決される（仕様 §5.2：「その場で `Ask<R>` コンテキストを解決して実行を開始」）。
     - `Throw<[#NotFound | #DbDown]>` は呼び出し時点の `ambient.throw_row` には**合流しない**。代わりに、戻り値型が **`Task<User, [#NotFound | #DbDown]>`** となる（`Throw` がない `async fn` の戻り値型は `Task<User, Never>`）。
2. **`await expr`**:
   - `ambient.is_async_ctx == true` でなければコンパイルエラー `E0420`（`await` は `async fn` / `async` クロージャ / ファイル直下のトップレベル文のみ）。
   - `expr` の型を `Task<?T, ?E>` と単一化する。
   - `?E` が `Never`（空バリアント）でなければ、`?E` を現在の `ambient.throw_row` へ合流させる。
   - `await expr` 全体の型は `?T` となる。
3. **非同期タスクの自由な扱いとトップレベル実行**:
   - `Task<T, E>` に消費強制（Must-Use）は課さず、完了を待たないバックグラウンド処理は通常の `async fn` 呼び出しや `(async () => { ... })()` で記述する。
   - すべての関数（`main` を含む）で `E0402` により `Throw<E>` を静的に追跡する。ファイル直下のトップレベル文では未処理の `Throw` とトップレベル `await` を許容し、`Ask` には `provide` を要求する（`return` / `break` / `continue` は禁止）。
