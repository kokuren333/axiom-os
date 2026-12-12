# 信頼境界（M0, 初版）

## 信頼するもの（TCB）
- Lean 4 カーネル（証明項の検査）。Lean公式リファレンスは、カーネルが
  証明項だけを検査する最小のものである旨を述べる
  （https://lean-lang.org/doc/reference/4.36.0/ 、2026-12-12確認）。
- 本リポジトリの仕様定義そのもの（`src/AxiomLang/Core.lean` の `Ty` /
  `Expr` / `Expr.eval`）。仕様が意図と一致するかは証明では保証されず、
  レビュー対象である。
- ハードウェアとLean実行系（`#eval` 等の実行時）。証明の正しさは
  実行系には依存しないが、実行結果の観測は依存する。

## 信頼しないもの
- プログラムを書くエージェント／人間。出力は型検査・証明検査を通る
  まで実行環境に入れない。
- parser（テキスト→`Raw`）。未構築。
- 型検査器 `infer`（`src/AxiomLang/Surface.lean`）は構築済みで、
  「受理した `Expr` を消去すると提出された `Raw` に一致する」
  （`infer_erase`、公理は propext / Quot.sound のみ）を証明済み。
  宣言的型付け関係 `HasType`（`src/AxiomLang/Typing.lean`、検査器とは
  独立に定義し変数はリスト索引で解決）に対する健全性
  `infer_hasType` と完全性 `hasType_infer`、および
  「拒否 ⇔ 型が付かない」`infer_none_iff` を証明済み
  （公理は propext / Quot.sound のみ、2026-12-12実測）。
  したがって検査器の拒否に false negative は無い。

## 現在の証明対象と未検証部分
機械可読な正本は `spec/STATUS.json`。要約:
- 証明済み（by construction を含む）: 型安全性（表示的意味論）、
  決定性、有限ループの展開規則、beta、条件分岐の選択規則。
  主要定理は公理依存ゼロ（`#print axioms` 実測、2026-12-12）。
- 未検証・未構築: parser、資源上限
  （ステップ数・メモリ）、Capability／権限、VM、カーネル、RISC-V、
  非干渉、意味保存（コンパイラが無いため対象自体が無い）。

## 変更規則
検証器・信頼境界（Proof Gate、証明カーネル相当部、権限モデル）の
変更はクエストスレッドに根拠付きで提案し、人間の承認を待つ
（AGENTS.md の絶対条件）。本書の初版作成は境界の新設であり、
既存境界の改変ではない。
