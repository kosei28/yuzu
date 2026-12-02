# 型システム・行多相単一化設計（`yuzu_ty`）

本ドキュメントは、Yuzu の核となる静的型システム、レコード・バリアント・エフェクトの行多相単一化（Row Unification）、不透明型、再帰型エイリアス、および双方向型推論の詳細設計を定義します。  
対応仕様：[`language-spec.md` §1, §3, §4, §5](../spec/language-spec.md)

---

## 1. 型システムの設計目標

1. **暗黙の部分型付けの排除**: すべての型整合性をパラメトリック多相＋行多相の**単一化（Unification）**のみで解決する。
2. **実用的な型健全性**: JS 実行時に「存在しないフィールド参照」「重複キーによる型破壊」「未処理バリアントタグ」「不透明型の境界漏れ」が構造上起こり得ないことを静的に保証する。
3. **局所型推論と明確な境界**: トップレベル／モジュール関数はシグネチャ明示を必須とし、関数本体とクロージャのみ局所推論を行う。これによりエラーが関数境界を越えて波及せず、保守性と診断品質を劇的に高める。

---

## 2. 内部型表現（`yuzu_ty::ty` / `yuzu_ty::tir`）

型は `TyInterner`（アリーナ）で管理し、安価な `Copy` ID（`TyId`）で扱います。`yuzu_ty::ty` は責務別に `fold`（`TyResolver` / `TyVisitor` / `TyFolder` / `TypeSubstituter` / `NormalizeFolder`）、`canon`（`CanonTy` / `canonicalize_ty`）、`expand`（`HeadExpander` / `extract_option_inner`）、`display` へ分割し、`yuzu_ty::tir` は `visit`（`TirVisitor` / `TirMutVisitor`）と `builder`（`TirBuilder`）を提供します。

```rust
pub enum TyKind {
    // プリミティブ・組み込みコンテナ
    Unit,
    Never,
    Bool,
    Int,
    Float,
    BigInt,
    String,
    Unknown,
    Tuple(Vec<TyId>),               // 要素数 >= 2
    Array(TyId),
    Dict(TyId, TyId),
    Task { ok: TyId, err: TyId },   // err は VariantRow 相当の型または Never

    // 行多相データ型
    Record(RecordRow),
    Variant(VariantRow),

    // 関数型
    Fn {
        is_async: bool,
        params: Vec<TyId>,
        ret: TyId,
        effects: EffectRow,
    },

    // 名目的・抽象型
    /// 不透明型: 定義モジュール内部のみ `HeadExpander` で基底型へ透過展開される
    Opaque {
        def_id: DefId,
        args: Vec<GenericArg>,
    },
    /// 外部 FFI 型（完全な名目型）
    Extern {
        def_id: DefId,
        args: Vec<GenericArg>,
    },
    /// 遅延展開される型エイリアス（Json::Value 等の再帰型をサポート）
    Alias {
        def_id: DefId,
        args: Vec<GenericArg>,
    },

    // 多相・推論変数
    Param(TypeParamId),             // 剛体（Rigid）型パラメータ（Skolem）
    Infer(TyVarId),                 // 単一化対象の型推論変数（?T）

    // エラー回復
    Error,
}
```

### 3 種類の行表現（RecordRow / VariantRow / EffectRow）

```rust
/// レコード行: { f1: T1, f2: T2, ..tail }
pub struct RecordRow {
    pub fields: FxIndexMap<Symbol, TyId>,
    pub tail: RowTail,
}

/// バリアント行: [ #Tag1 | #Tag2(T) | ..tail ]
pub struct VariantRow {
    /// None = 引数なし (#Idle), Some(ty) = ペイロード付き (#Loaded(User))
    pub cases: FxIndexMap<Symbol, Option<TyId>>,
    pub tail: RowTail,
}

pub enum RowTail {
    Closed,                         // 閉じた行（これ以上のフィールド/タグなし）
    Param(TypeParamId),             // 剛体行パラメータ `..R` / `..V`
    Infer(RowVarId),                // 行推論変数 `..?r`（Lacks 制約を持つ）
    Error,
}

/// エフェクト行: ! { Ask<R>, Throw<V>, ..tail }
pub struct EffectRow {
    pub ask: Option<RecordRow>,     // None = Ask なし
    pub throw: Option<VariantRow>,  // None = Throw なし（Never 相当）
    pub tail: EffectTail,
    pub pinned_with_ctx: bool,      // 呼び出し規約を WithCtx に固定するフラグ
}

pub enum EffectTail {
    Closed,
    Param(TypeParamId),             // `..E`
    Infer(EffVarId),                // `..?e`
    Error,
}
```

> **設計の要点**:
> - バリアントペイロードを `Option<TyId>` とすることで、`#None`（`{ type: "None" }`）と `#None(())`（`{ type: "None", value: undefined }`）を型レベルで厳格に区別する。
> - `EffectRow` を固定 2 スロット（`ask: Option<RecordRow>`, `throw: Option<VariantRow>`）＋ `tail` にすることで、汎用行計算の複雑さを持ち込まずに `Ask` のフィールド自動合流・`Throw` のタグ自動合流・部分消去を簡潔かつ健全に表現できる。

---

## 3. 行多相単一化アルゴリズム（Rémy 方式 + Lacks 制約）

JavaScript のプレーンオブジェクトは重複キーを保持できず必ず上書きするため、Scoped Labels（同一行内の重複ラベル許容）ではレコード拡張・制限時に実行時型不整合が起きるか、ゼロコストな JS オブジェクト表現を放棄せざるを得ません。そのため、Yuzu のレコード行とバリアント行は**ラベル一意性**を強制する **Rémy 方式 + Lacks 制約** を採用します（表面構文に専用 Lacks 記法は持たず、`{ k: T, ..R }` の整形式条件として暗黙に `R \ k` を導入）。

### 3.1 単一化テーブル（`yuzu_ty::unify`）

`UnifyTable` はサブモジュール（`vars`, `row`, `effect`, `coinductive`）に分割して管理します：

- **`vars::VarStore`**: 推論変数の状態をカプセル化し、クロス種別（Record / Variant）リンク禁止不変条件・スナップショット／ロールバック（`VarSnapshot`）・リンク鎖を辿るフラグ検査・伝播を提供する。
  - `TyVarState`: `Unbound` / `Linked(TyId)`
  - `RowVarState`: `Unbound { kind: RowKind, lacks: FxIndexSet<Symbol> }` / `LinkedRecord(RecordRow)` / `LinkedVariant(VariantRow)`
  - `EffVarState`: `Unbound { pinned_with_ctx, no_throw }` / `Linked { row, pinned_with_ctx, no_throw }`
- **`row::RowSpec`**: レコード行・バリアント行・`Ask`・`Throw` で共通する Rémy 行単一化・Lacks 制約検証・エフェクト部分行照合・行マージを単一のジェネリック実装へ統一する。行パラメータは宣言の出現位置から単調不動点で `Record` / `Variant` / `Effect` 種別へ分離し、`GenericArg` は `Type`, `RecordRow`, `VariantRow`, `EffectRow`, `VariantAndEffect` を保持する。
- **`effect`**: エフェクト行の正規化・検証・`merge_effect_rows`・`unify_effect_rows`・呼び出し引数間の上限エフェクト結合フレーム（`CallEffectJoinFrame`）、および 2 層 Effect ABI（`Pure` / `WithCtx`）判定を担う。
- **`coinductive`**: 余帰納仮定集合 `active_pairs: FxIndexSet<ActivePairKey>`（`ActivePairKey = (CanonTy, CanonTy, bool, u8)`：`in_container` と `fn_depth.min(2)` を含めて厳格 ABI 検査をバイパスしない）および `container_depth` / `fn_depth` / `unfold_depth` をスコープ付きガードで管理する。

### 3.2 レコード行の単一化（`unify_record_rows(r1, r2)`）

1. 両辺の行を正規化（`Link` を辿り、既知フィールドを先頭へ平坦化）。
2. 共通フィールド `k ∈ dom(r1) ∩ dom(r2)` について、それぞれの型 `unify(r1[k], r2[k])` を実行。
3. 差分フィールドを抽出：
   - `only1 = r1 \ dom(r2)`（`r1` にのみ存在するフィールド群）
   - `only2 = r2 \ dom(r1)`（`r2` にのみ存在するフィールド群）
4. `tail1` と `tail2` の組み合わせで分岐：
   - **両方 `Closed`**:
     - `only1` と `only2` が両方空なら成功。
     - そうでなければ「不足フィールド」「余剰フィールド」を明示した診断（`E0310`）を発行。
   - **一方が `Infer(v)`、他方が `Closed`（または `Param(p)`）**:
     - `v` の `lacks` 制約と相手側の余剰フィールドが衝突しないか検査（重複ラベル防止）。
     - 相手側に `only` が残っているのに `Closed` であれば不足フィールドエラー。
     - OK なら `v` を `{ only_other, ..tail_other }` に束縛（Occurs Check と Lacks 制約検証を実施）。
   - **両方 `Infer(v1)`, `Infer(v2)`**:
     - 同一変数 `v1 == v2` の場合：`only1` と `only2` が両方空でなければ無限行エラー（Occurs Check）。
     - 異なる変数の場合：
       - `v1.lacks` と `only2` の交差検査、`v2.lacks` と `only1` の交差検査。
       - 新鮮な行変数 `v3` を作成し、`v3.lacks = v1.lacks ∪ v2.lacks ∪ dom(only1) ∪ dom(only2)` を設定。
       - `v1 := { only2, ..v3 }`、`v2 := { only1, ..v3 }` と束縛。
   - **両方 `Param(p1)`, `Param(p2)`**:
     - `p1 == p2` かつ `only1`, `only2` が空の場合のみ成功。そうでなければ剛体行パラメータ不一致エラー。

### 3.3 レコードスプレッド `{ ...base, k: v }` の型規則

- `base` の型が `{ .. }` に単一化されることを要求し、正規化する。
- 各更新フィールド `k: T_new` について：
  - `k` が `base` の既知フィールドに含まれる場合：既存フィールドの型を `T_new` で**上書き**する（例：`{ x: Int }` に `{ ...base, x: "hi" }` → `{ x: String }`）。
  - `k` が `base` の既知フィールドになく `tail` が `Closed` の場合：フィールド `k: T_new` を追加する。
  - `k` が `base` の既知フィールドになく `tail` が `Infer(v)` または `Param(R)` の場合：行 `tail` に Lacks 制約 `tail \ k` を課したうえで `{ k: T_new, ..tail }` とする（表面構文に専用 Lacks 記法は持たず、型表記 `{ updatedAt: Int, ..R }` の整形式条件として暗黙に `R \ updatedAt` が導入される）。

### 3.4 バリアント行の単一化（`unify_variant_rows(v1, v2)`）

- レコード行と双対かつ構造的に同一のアルゴリズムを使用する。
- 共通タグ `#Tag` について：
  - `(None, None)` → OK
  - `(Some(t1), Some(t2))` → `unify(t1, t2)`
  - `(None, Some(_))` / `(Some(_), None)` → ペイロード有無不一致エラー（`E0312`）
- バリアントリテラル `#Tag(e)` の推論型は、新鮮な行変数 `..?v`（`lacks: { #Tag }`）を持つ開いた型 `[#Tag(T_e) | ..?v]` とする。
- `Never` は空の閉じたバリアント型 `[]` と同値に扱う（`Throw<Never>` = `Throw<[]>` = `Throw` なし）。

---

## 4. 不透明型（`opaque type`）の透過性規則

不透明型はゼロコスト抽象の要であり、型チェッカ内の透過スコープ集合 `FxIndexSet<ScopeOwner>`（`BodyCtx::transparent_scopes` / `UnifyCtx::transparent_scopes` / `HeadExpander::transparent`）で一貫して制御します。

- `unify(Ty::Opaque { def_id, args }, other)` の動作：
  1. `def_id` の定義元 `owner` が `transparent_scopes` に含まれる場合：
     - `Opaque` を基底型 `underlying[args]` へ透過展開して単一化する。
  2. 含まれない場合（モジュール外）：
     - 相手も同一 `def_id` の `Ty::Opaque` である場合のみ、型引数同士を単一化する。
     - 基底型（例：`String`）との単一化は**不透明型不一致エラー `E0320`** とし、エラーメッセージに「`Email::T` は不透明型のため基底型として直接扱えません。定義モジュール `Email` が公開する関数を経由してください」と案内する。
- **`==` / `!=` の検査**:
  - `opaque` が現在スコープで不透明な場合、`Eq` 制約を満たさずエラー（仕様 §4.1）。透過スコープ内では基底型が `Eq` なら許可。

---

## 5. 再帰的型エイリアス（`Json::Value` 等）の安全な扱い

仕様 §8.2 の `Json::Value` は自身を参照する再帰的型エイリアスです。

```rust
pub type Value = [ #Null | #Bool(Bool) | #Num(Float) | #Str(String) | #Arr(Array<Value>) | #Obj(Dict<String, Value>) ];
```

### 5.1 収縮性検査（Guarded Recursion Check）
型宣言の解決後、各 `type` / `opaque type` の型パラメータ別非ガード性（`type_unguarded_params`）を単調不動点で解いたうえで依存グラフを検査します：
- **合法（Guarded）**: 自己または相互再帰の経路上に、1 回以上の**構成子ガード**（`Variant`, `Record`, `Tuple`, `Array`, `Dict`, `Task`, `Fn`）を経由している（構成子で包むジェネリックラッパ `type Box<T> = { value: T };` 経由の `type Node = Box<Node>;` は合法、素通しの `opaque type` や `type Id<T> = T;` 単体は構成子ガードとみなさない）。
- **違法（Unguarded Cycle）**: `type A = A;` や `type A = B; type B = A;`、`opaque type O<T> = T; type Bad<X> = O<Bad<X>>;` のようにガードなしで循環している → コンパイルエラー `E0330`。

### 5.2 単一化時の余帰納的仮定（Coinductive Unification）
`TyKind::Alias` は HIR→TIR 変換時に一括展開せず、単一化時に必要になった時点でのみ 1 段展開します。その際、`active_pairs: FxIndexSet<ActivePairKey>` に現在単一化中の有向ペアとコンテキスト深度を記録し、同一キーに再到達したら即座に成功とみなす（Equi-recursive coinductive unification）ことで、無限ループを防ぎつつ `Value` 同士・ジェネリック再帰エイリアス・展開後バリアント型の単一化を高速かつ完全に終了させます。

---

## 6. 組み込み演算子の多重定義解決

Yuzu はユーザー定義型クラスを持たない一方、標準演算子（`+`, `-`, `*`, `<`, `++`, `==`）が限定された型集合に多重定義されています。保守性と推論の予測可能性のため、**遅延制約リスト（Deferred Constraints）**で解決します。

| 制約種別 | 対象演算子 | 許可される型 |
| :--- | :--- | :--- |
| `Numeric` | `+`, `-`（二項）, `*` | `Int`, `Float`, `BigInt` |
| `Div` | `/` | `Int`（0 方向切り捨て・除数 0 時は `0`）, `Float` |
| `SignedNum` | `-`（単項） | `Int`, `Float`, `BigInt` |
| `Ordered` | `<`, `<=`, `>`, `>=` | `Int`, `Float`, `BigInt`, `String` |
| `Concat` | `++` | `String`, `Array<T>` |
| `Eq` | `==`, `!=` | `Unit`, `Bool`, `Int`, `Float`, `BigInt`, `String`, タプル/配列/レコード/バリアント/Dict（構成要素が再帰的に `Eq`）。`Fn`, `Task`, 外部 `Opaque`, `Extern` は不可 |
| `DictKey` | `Dict<K, V>` キー | `Unit`, `Never`, `Bool`, `Int`, `BigInt`, `String`（定義モジュール内の透過 `Opaque` 含む）。`Float` は不可（`E0341`） |

- 関数本体を双方向型推論（Top-down `check` + Bottom-up `synth`）で走査しながら制約を収集し、関数終端で全推論変数を解決して制約を検証・具体演算子（`ResolvedBinOp::IntAdd`, `ResolvedBinOp::StrConcat`, `ResolvedBinOp::ArrayConcat`, `ResolvedBinOp::StructEq` 等）へ確定させる。
- 未確定の型変数が残って演算子種別を一意決定できない場合は、暗黙デフォルトを当てず「型注釈が必要です」エラー（`E0340`）を返す。

---

## 7. 双方向型推論とモジュール構成（`yuzu_ty::infer` / `abi` / `json_spec`）

型検査器 `Checker` はモジュール横断状態（`ProjectTypeState`）、単一化テーブル（`UnifyTable`）、ヒープ管理の本体コンテキスト（`Box<BodyCtx>`）、特殊化状態（`SpecState`）、宣言テーブル（`DeclTable`）に分離し、スコープ遷移をクロージャガード（`with_body_ctx`, `with_isolated_frame`, `with_transparent_scope`, `with_ambient`, `with_effect_barrier`, `with_loop`）で管理します。実装は責務別に `infer/{mod,decls,lower_ty,expr,pat,effects,pred,builtins,comptime,specialize}`、`abi`（`FnRuntimeAbi` / `EffectAdapt` / `Task` エラー行射影）、`json_spec/{mod,decode,encode}` へ分割しています。

関数シグネチャが明示されているため、双方向型推論が非常に綺麗に機能します。

- **Check モード（期待型 `expected: TyId` を上から流す）**:
  - クロージャ `(x) => x * 2` の引数型推論（`mapArray` の第 2 引数の期待型 `(Int) -> ?U ! { ..?E }` から `x: Int` を即確定）
  - 空配列 `[]` の要素型確定
  - `if` / `match` / `try` の各分岐結果型の一致検査（不一致時に「どの分岐が期待型と異なるか」を正確に指せる）
  - 関数本体の戻り値型・エフェクト行の照合
- **Synth モード（下から型を合成する）**:
  - 変数参照、リテラル、関数呼び出し、フィールドアクセス `expr.field`（`expr` を `{ field: ?T, ..?R }` と単一化）
- **単相 `let` 束縛と多相関数宣言**:
  - ローカルの `let` 束縛は単相型 `TyId` として推論し、ジェネリック多相はモジュール／トップレベルの `fn<...>` 宣言（`FnScheme`）で明示的に提供する。

---

## 8. TIR（Typed & Specialized IR）の保証

`yuzu_ty` が出力する `TirModule` は以下を不変条件として保証します：

1. すべての `TirExpr` に確定した `ty: TyId` が付与されている（未解決の `Ty::Infer` が 0 個）。
2. すべての `comptime fn` 呼び出しが定数リテラルへ置換され、すべての `comptime T: type` 呼び出しが特殊化済み関数 `TirFn` へ解決済みである。
3. すべての演算子が具体的な `ResolvedUnaryOp` / `ResolvedBinOp` に解決済みである。
4. 関数値の受け渡し箇所に、必要なエフェクト ABI アダプタ（Pure → Effect-Polymorphic）が明示ノード `TirExprKind::EffectAdapt` として挿入済みである。
5. `TirExternFn` は正規化済みの意味的シグネチャ（`params`, `ret_ty`, `effects`, `transparent_scopes`）のみを保持し、JS FFI ラッパー計画（対称的 `JsCoercion` / `ExternFnBoundary`）は `yuzu_js::extern_abi` が算出する。
