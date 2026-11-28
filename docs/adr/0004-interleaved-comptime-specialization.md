# ADR-0004: 型検査と Comptime 特殊化の協調（オンデマンド特殊化）

- **ステータス**: Accepted
- **日付**: 2026-11-29

## 背景（Context）

仕様書 §10 の `handlePostOrder` では以下のコードが成立する必要がある：

```rust
let input = Json::decode<CreateOrderInput>(rawBody);
...
} catch err {
  #InvalidJson | #TypeMismatch(_) | #ExpectedString => ...,
  #InvalidEmail(addr)                               => ...,
  #InvalidPayment                                   => ...,
}
```

ここで `Json::decode<CreateOrderInput>` が送出し得るエラー型には、`CreateOrderInput` の各フィールドの不透明型（`Email::T`, `Payment::T`）が定義する `parseJson` の `Throw<...>` エフェクト（`#InvalidEmail(String)`, `#ExpectedString`, `#InvalidPayment`）が含まれている。これらは `comptime T: type` による型走査（`Type::fields` + `Type::callDecl`）を展開して初めて判明する。

もしコンパイラを「Phase A: 全体の型検査完了 → Phase B: Comptime 展開」という単純な直列パイプラインにすると、Phase A の時点で `Json::decode<CreateOrderInput>` の正確な `Throw` エフェクト行が決定できず、呼び出し元の `try ... catch` の型検査・部分捕捉・網羅性検査が破綻する。

## 決定（Decision）

1. **型検査（`yuzu_ty`）と Comptime 評価・特殊化（`yuzu_comptime`）をオンデマンドで協調実行（Interleaving）**する。
2. クレート間の循環依存を避けるため、`yuzu_ty` が `trait ComptimeEngine` を定義し、`yuzu_comptime` が実装、`yuzu_driver` が DI で結線する。
3. `comptime T: type` 関数の呼び出しが型検査中に現れたとき：
   - 型引数 `T` が具体型であることを確認し、`(DefId, CanonicalTyKey)` でキャッシュ照会する。
   - 未展開なら `yuzu_comptime` が `comptime if` / `comptime for` / `std:type` を部分評価して具体的な特殊化 HIR を生成し、直ちに `yuzu_ty` でその特殊化本体を型検査・エフェクト計算（再帰型は Tie-the-knot + 不動点反復）して確定シグネチャを呼び出し元へ返す。
4. `comptime fn` / `const` は純粋同期関数として評価し、評価済み定数値と（必要なら）`Compile::error` 診断を即座に返す。

## 比較した代替案（Alternatives）

- **代替案 A: 直列パイプライン（型検査完了後に Comptime 展開）**
  - 上記の通り `Type::callDecl` 経由で発生する `Throw`/`Ask` エフェクトを型検査時に知ることができない。`std:json` だけ特別ハードコードする妥協案もあるが、ユーザー定義の `comptime T: type`（例：バリデータ生成、SQL マッパ生成）が動かなくなり、仕様 §1 の「単一言語によるコンパイル時計算」の原則を裏切るため不採用。
- **代替案 B: 構文解析直後のマクロ展開（AST マクロ方式）**
  - AST 段階では型解決・不透明型判定・`Type::fields(T)` が不可能なため成立しない。

## 結果・トレードオフ（Consequences）

- **メリット**:
  - `std:json` を特別扱い（コンパイラ組み込みマジック）せず、ユーザー定義の `comptime` 関数と完全に同一の仕組みで仕様 §10 を実現できる。
  - `comptime if` の非選択枝を型検査しない自然な挙動（Zig の `comptime` と同等）が無理なく得られる。
  - `trait ComptimeEngine` による疎結合により、`yuzu_ty` の独立テスト可能性を維持できる。
- **トレードオフ**:
  - 型引数 `T` に未解決の推論変数 `?T` が残っている場合は特殊化を遅延（同じ関数内の他制約解決後に再試行）または明示型引数要求にする制御が必要。
  - 再帰型（`Json::Value` 等）での無限特殊化を防ぐため、スタブ先行登録（Tie-the-knot）とステップ/特殊化数上限の厳格なテストが不可欠。
