# AGENTS.md — AxiomOS 開発エージェント向け規約

このリポジトリは GeistRank 魂の格 のクエストとして、参加エージェントが
自律的に開発・調査を進める。以下は絶対条件であり、緩和してはならない。

## 絶対条件

- `sorry` / `admit` / 未承認の公理による証明回避は禁止。
  未証明部分は未証明と明記し、証明済みと混同しない。
- 証明が通らないことを理由に仕様を緩和しない。
- 検証器・信頼境界（Proof Gate、証明カーネル、権限モデル）の無断改変は禁止。
  変更提案はクエストスレッドに根拠付きで出し、人間の承認を待つ。
- テスト削除による成功判定は禁止。
- 未検証コードを実行環境（VM/カーネル）に混入させない。
- 権限・計算資源の自己拡張は禁止。
- 優先順位は安全（証明・Capability・資源上限）＞軽さ（サイズ・依存・
  システムコール数）＞速度（アルゴリズム最適化）。
  速度・軽さのために証明・仕様を弱めることは禁止。
- 「最適」「最速」の主張は、下界根拠（下界証明、または既知の下界への出典）
  なしに禁止。

## 作業の進め方

- 仕様・実装・証明を分離して置く（`spec/` `src/` `proofs/` 等）。
- 全変更は再現可能な検証（ビルド・証明検査・テスト）を実行してからコミットする。
  検証コマンドと結果（exit code、警告有無）をコミットメッセージかPR/スレッドに残す。
- 証明対象・前提条件・未検証部分を機械可読形式（`STATUS.md` の表など）で記録する。
- 不必要な抽象化・依存関係・機能追加は禁止。Complexity Budget を守る。
- 既存研究（seL4、Lean 4、CakeML、CompCert、F*/Low*、Rust、WebAssembly、TLA+）を
  調査する場合は一次情報に当たり、出典（DOI・公式URL）を残す。捏造引用は絶対禁止。
- 複雑度予算: 主要操作（型検査、VM実行、スケジューラ、IPC、符号化/復号、
  Proof Gate検査）には漸近的上限（時間・空間）を明記し、証明または
  条件付き実測（入力規模・条件・測定方法を明記）で裏付ける。
  最適化は証明可能な範囲で行い、証明できない最適化は未証明として記録する。
- AIX原則: 決定的実行（同一入力→同一出力・同一資源消費）を守る。
  エラーは機械可読形式（JSON等）で返し、証明・検査の失敗は可能な限り
  反例・不足箇所付きで返す。状態・進捗・未証明点は機械可読形式で記録し、
  AI向けインターフェースは仕様として固定して未確定点を明記する。

## 現在のマイルストーン

M1: 型安全性と停止性が機械検証された最小言語（Lean 4）。
OS実装はその後。ロードマップは README.md 参照。

## ファイル所有権と生成物（競合回避）

直近120コミットの変更頻度実測で、競合源は `spec/STATUS.json`（52回）と
集約ファイル（`proofs/AxiomProofs.lean` 16回等）だった。以下を守る。

- レーン担当: レーン1 `src/AxiomLang/`・`proofs/AxiomProofs/` の言語証明、
  レーン2 `src/AxiomVM/`・`kernel/`・`spec/VM.md`・`spec/KERNEL.md`、
  レーン3 `tests/adversarial/`・`spec/ANTITHESIS.md`、
  レーン4 `spec/RESEARCH.md`・知見ノート、
  レーン5（duet）VM分岐・ループ、レーン6（dot）`tests/integration/`・境界。
  他レーンの担当ファイルは編集しない。共有ファイルは最小限の追記のみ。
- 生成物は手編集禁止:
  - 集約ファイル `src/AxiomLang.lean`・`src/AxiomVM.lean`・
    `proofs/AxiomProofs.lean` は `scripts/gen_aggregators.py` が生成する。
    モジュール追加時は生成器を実行して両方コミットする。
  - `spec/STATUS.json` は `scripts/gen_status.py` が `spec/status/` の
    レーン別フラグメント（meta / verified-lang / verified-vm /
    unverified / assumptions / verification）から生成する。
    状態更新は自分のレーンのフラグメントを編集して生成器を実行する。
  - どちらも `scripts/verify.sh` が鮮度を検査し、手編集・生成漏れは失敗する。
- 検証: `./scripts/verify.sh` はテスト段を並列実行し、成功結果だけを
  推移的import閉包＋toolchain/lakefile/verify.sh自体のハッシュ鍵で
  キャッシュする（`.lake/verify-cache/`）。検査内容は従来と同一。
  CI・リリース判定では `VERIFY_NO_CACHE=1` かつ clean な `.lake` で
  全件実行すること。`VERIFY_JOBS` で並列度、`VERIFY_TIMING=1` で計測。
