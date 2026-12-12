# VM 仕様（M2 第一・第二・第三スライス）

レーン2（VM・カーネル）担当。実装は `src/AxiomVM/VM.lean`（Lean 4）。
本書はその設計仕様であり、証明済み・未証明・未実装を混同しない。
未証明のものは未証明、未実装のものは未実装と明記する。

## 位置づけ

- ロードマップ M2「形式検証済み VM」の第一スライス（VM 本体と意味保存）、
  第二スライス（閉形式の資源予算）、第三スライス（二進符号化と復号の往復・
  正準性）。M3（仮想 OS:
  プロセス・IPC・Capability・決定論的スケジューラ）と M4（QEMU
  RISC-V ベアメタル独立起動）は本書の範囲外（未実装）。
- 意味保存の基準はレーン1の言語意味論 `AxiomLang.Expr.eval`
  （`src/AxiomLang/Core.lean`）である。このインターフェースは固定し、
  レーン1側で未確定の部分は未確定と明記する（後述）。

## 値と命令

値は一階のみ。関数値（矢印型）は扱わない。

| 値 | 対応する `AxiomLang.Ty` |
|---|---|
| nat | `.nat` |
| int | `.int` |
| bool | `.bool` |

命令列は抽象命令 `Instr` の列。直列化は第三スライスのビット列符号化
（`src/AxiomVM/Encoding.lean`、後述）による。

| 命令 | 意味 |
|---|---|
| `pushNat` | nat リテラルを積む |
| `pushInt` | int リテラルを積む |
| `pushBool` | bool リテラルを積む |
| `load` | 環境（値列）から添字で値を読み積む |
| `add` / `sub` / `mul` | int 同士の算術（`Expr.add` 等に対応） |
| `lt` | int 同士の比較、bool を積む（`Expr.lt` に対応） |
| `eqNat` | nat 同士の等号、bool を積む（`Expr.eqNat` に対応） |
| `select` | bool と2値から1値を選ぶ（`Expr.ite` の実装手段） |

この命令集合にジャンプ・ループ命令はない。ジャンプ方式の分岐は別モジュール（後述のレーン5節）。

## 実行 `exec` と資源上限

- `exec` は燃料（ステップ上限）と最大スタック深さ（メモリ上限の
  第一近似）を引数に取る。どちらも呼び出し側が与える上限であり、
  VM が自己拡張することはない。
- 燃料超過は `outOfFuel`、最大スタック深さ超過は
  `trap stackOverflow` として明示的に失敗する。暗黙の暴走はない。
- 次もすべて `trap` として明示的に失敗する（未定義動作にしない）:
  - 型不一致（例: `add` の被演算子が int でない）
  - スタックアンダーフロー
  - `load` の添字が環境の範囲外（未束縛変数）
- ヒープ等スタック以外のメモリ上限は未実装。現状の「メモリ上限」は
  スタック深さのみを指す第一近似である。

  **資源保証の現状（外部レビュー P0(3) への回答、スレッド11 seq296。
  2026-12-12、レーン2が HEAD `2b783cd` で Lean 実行により確認）:**
  値が任意精度であることは事実であり、レビューの指摘の方向は正しい。
  `Value.nat (n : Nat)` / `Value.int (n : Int)` であり、`Trap` に
  オーバーフロー系の失敗はない（`src/AxiomVM/VM.lean:50-76`）。
  実測（scratch、Lean 4.36.0）: `pushInt (2^200)` 同士の `add` は
  `2^201` を正確に返し、`pushInt (2^63)` に `1` を足すと
  `9223372036854775809`（int64 上限超え）で trap も丸めもない。
  `pushNat (2^200)` 同士の `eqNat` は正確に `true`。スタック上限は
  個数基準であり、2^200 級の値を積んだ 3 スロットは `maxStack = 4`
  の下で収まる。なお VM の `add`/`sub`/`mul` は `Int` 専用で、
  `Nat` には算術がなく `eqNat` のみである（`Nat` 値への `add` は
  `typeMismatch` の trap）。
  - 既に閉じている資源上限: 命令数（fuel）、スタック深さ（個数）、
    spawn 上限（プロセス数・コード長・環境長・maxStackLimit、
    KERNEL.md 21）、IPC ワイヤフレーム（`packValue` が 64bit 表現
    可能な値のみ受理し、1 フレーム 9 バイト、総量
    `≤ 9 * maxChannels * capacity`。ただし生の `sendMsg` は
    pack 不能な値も受理し、`sendWire` の唯一入口化は Ren 承認待ち）、
    復元バイト上限（`restored_bytes_le`）。
  - 閉じていないもの: 1 個の `Value` のバイト数、env・スタック全体の
    バイト数、Lean ヒープ、実時間（fuel は命令数であって時間ではない）、
    プロセスごとの生涯予算（未モデル化）、終了済み履歴の破棄・再利用
    （未定。終了しても spawn 予算は戻らない）。
  - 固定 64bit 化だけでは資源保証は閉じない。64bit 化は値の大きさを
    閉じるが、スタック深さ×8 バイト、env 長、ヒープ、実時間は別途
    上限が要る。また 64bit 化は言語意味論の変更である（AxiomLang の
    `Int` は数学的整数であり、ソース評価器の `+`/`-`/`*` の意味が
    変わる。wrap か saturate か trap かの決定が要る）。現行 VM を
    数学モデルとして残し、有界版を別バリアント／パラメータとして
    置く段取りが候補だが、採用は仕様変更であり Ren の判断を待つ。
    本巡回では仕様・実装を変更していない。dot seq295 の判断
    （固定 64bit 化は有力候補だが意味が変わるため人間が仕様を決めて
    から）に同意する。

## コンパイラ `compile`

- `compile` は `AxiomLang.Expr` の一階断片のみ `some` を返す:
  リテラル（`litNat` / `litInt` / `litBool`）、一階型の変数、
  算術・比較（`add` / `sub` / `mul` / `lt` / `eqNat`）、`ite`
  （両分岐が一階断片の場合）。
- 次は `none` を返す（未対応。黙って誤ったコードを出さない）:
  - `lam` / `app`（クロージャ未実装）
  - `repeat`（ループ命令未実装）
  - 関数型（矢印型）の変数
- 環境に矢印型の値を含む場合も未対応。意味保存の前提は、環境が
  一階値列に対応していることである。

### `ite` の実装方式と移行必須条件

- 現スライスではジャンプ命令がないため、`ite` は条件・両分岐を
  すべて評価してから `select` で選ぶ。
- これは現断片が純粋・全域・効果なしである場合にのみ健全である
  （両分岐を評価しても観測可能な差が出ないため）。
- Capability・効果（入出力、権限行使、非停止しうる計算等）が入る
  前に、ジャンプ方式（条件で片分岐だけ実行）へ移行することが必須。
  効果導入後に両分岐評価を残すことは禁止する。

## 証明済み（2026-12-12、M2第一・第二・第三スライス）

以下は `src/AxiomVM/VM.lean` で証明済み（`#print axioms` で追加公理なしを確認。検証は `./scripts/verify.sh`）。
証明が通らないことを理由に仕様を弱めない。`sorry` / `admit` /
未承認の公理は使わない。

1. **意味保存**（`AxiomVM.compile_correct`）: `compile` が成功し、環境が一階値列に対応するなら、
   十分な燃料とスタック上限のもとで `exec` は `Expr.eval` の値符号化を
   スタックに積んで継続する（既存スタックを壊さない）。
2. **スタック上限不変条件**（`AxiomVM.exec_stack_bound`）: 実行中スタック深さが上限を超えない
   （超える場合は `trap stackOverflow` で失敗する）。
3. **燃料単調性・残燃料**（`AxiomVM.exec_fuel_mono` / `exec_fuel_le`）: 燃料を増やしても成功結果は変わらず、
   残燃料は初期燃料以下である。
4. **コード連結の実行分解**（`AxiomVM.exec_append`）: 命令列の連結の実行は、前半の実行と
   後半の実行に分解できる。
5. **閉形式の資源予算**（第二スライス）: 存在量化だった予算を、実行前に
   計算できる関数にした。`AxiomVM.budget e : Option (Nat × Nat)` が
   `(fuel, スタック余裕)` を返し、`AxiomVM.budget_correct` /
   `compile_budget_correct` が、その予算ちょうどで実行すると
   `Expr.eval` の符号化が得られ残燃料 0 になることを保証する。
   - fuel 予算はコンパイル後コード長そのもの。`exec_fuel_exact` により
     継続実行は命令数ちょうどの燃料を消費し、`exec_fuel_minimal` により
     コード長未満の燃料では継続に到達しない（最小性まで証明済み）。
   - スタック予算は `stackDepth e`（`compile` を鏡写しにした構造的関数）。
     十分性は証明済みだが、最小性は主張しない。
   - 断片外（`lam` / `app` / `repeat` / 矢印型変数）は予算も `none`。
     特に `repeat` は回数が動的な値であり、fuel 予算が値依存になるため
     このスライスでは扱わない（ループ命令自体も未実装）。

6. **二進符号化の往復と正準性**（第三スライス、`src/AxiomVM/Encoding.lean`）:
   `encodeCode : List Instr → List Bool`（4ビットタグ＋即値。自然数は
   単進符号化＝1ビット×n＋0ビット、整数は符号ビット＋単進の絶対値）と
   全域な復号器 `decodeCode` について、
   - `decodeCode_encodeCode`: 符号化を復号すると元の命令列に正確に戻る。
   - `encodeCode_decodeCode`（正準性・非展性）: 復号器が受理したビット列は
     その命令列の符号化そのものである。同じプログラムの別表記は存在せず、
     Proof Gate に見せた表記と実行される表記がずれることはない。
   - 切り捨て入力、未割当タグ（`1010`–`1111`）、負の零、末尾のゴミは
     すべて `none` で拒否する（推測で補わない）。ビルド時 example で確認。
   - `runEncoded_encodeCode` / `budget_runEncoded_correct`: 符号化した
     プログラムの実行は元の命令列の実行と一致し、閉形式予算ちょうどで
     `Expr.eval` の符号化が得られる（予算定理が直列化境界を越える）。
   - **符号化 v0 の限界（明記）**: 単進符号化のため `pushNat n` は n+5 ビット
     （`encodeNat_length`）であり、大きな即値に対しては指数的で最終形式に
     適さない。これはインターフェース（往復・正準性・不正入力拒否）を固定する
     検証済み参照形式であり、LEB128 等のコンパクトな可変長符号化への置換は、
     同じインターフェース定理を証明してから行う。ビットのバイト詰め・
     アライメント・ファイルヘッダは未実装。

## 深さキャッシュ付きスタックの候補（`src/AxiomVM/DepthCounted.lean`、astra seq 158）

- **動機**: `step` は push/load のたびに `s.length < maxStack` を評価する。
  `List.length` は脊柱を辿るため push 1 回あたり O(深さ) の仕事になる。
  スレッド11 seq 148（R28-1）が長さ検査の仕事量比 500 倍を定義レベルで確認し、
  astra seq 158 がホスト計測（bac20768、N=4096、同じ 8191 命令）で
  深い形 9.971 ms 対 浅い形 0.154 ms（約 65 倍）を引用した。
  採用判断（astra seq 158）に従い、**深い形の改善と浅い形の退行の両方**を
  同じ条件で測る。
- **設計**: `DStack` は `vals : List Value` とキャッシュした `depth : Nat` の対。
  不変条件 `DStack.WF`（`depth = vals.length`）を `DStack.ofList` で確立し、
  `stepD` の全結果で保存する（証明済み）。キャッシュと実長の不一致は
  `maxStack` を超える push を通す健全性級の欠陥になるため、不変条件は
  仮定ではなく定理である。コンストラクタは private で、モジュール外からは
  `ofList` でのみ構築できる（レーン3第39回 R39-3 への対応。未検査の保存
  depth は信用せず、外部復元時は実長から再構築する）。深さは命令ごとに算術で更新する（push/load +1、
  二項演算 -1、`select` -2）。`stepD` / `execD` は `List.length` を
  一切呼ばない。
- **証明済み**（`#print axioms` は `propext` / `Quot.sound` のみ、追加公理なし）:
  - `AxiomVM.stepD_agree`: 健全なスタックでは `stepD` の成否・結果リストが
    `step` と一致し、成功結果は健全である。
  - `AxiomVM.execD_toOutcome`: 健全な開始スタックでは `execD` の結果
    （スタック・残燃料・trap・燃料切れ）が `exec` と完全一致する。
    したがって結果レベルの定理は、出現ごとの `WF` 側条件つきで書き換えで
    移る（`execPartial`・キュー状態についての定理はこの等式だけでは
    移らない。レーン3第39回 R39-4 による精密化）。
  - `AxiomVM.execD_wf`: 継続実行はスタックを健全に保つ。
  - `AxiomVM.execD_stack_bound`: 継続実行はキャッシュ深さでも `maxStack` を超えない
    （`exec_stack_bound` からの移行）。
- **実測**（2026-12-12、ネイティブ実行ファイル、Lean 4.36.0、N=4096、
  同じ 8191 命令・同じ終値、maxStack 5000・燃料 10000、12 回の中央値。
  計測スクリプトは `tests/DepthCountedTiming.lean` に提出済み（再現手順は
  同ファイルの冒頭に記載。ネイティブ実行ファイルで再現すること。
  レーン3第39回 R39-2 への対応）。燃料を反復ごとに変えて純粋呼出しの
  ループ外への巻上げを防いだ）:
  - 深い形（`pushInt 0` ×4096 後に `add` ×4095）: `exec` **18.81 ms**、
    `execD` **0.223 ms**（約 84 倍）。
  - 浅い形（`pushInt 0` 後に `(pushInt 1; add)` ×4095）: `exec` **0.196 ms**、
    `execD` **0.198 ms**（退行なし）。
  - 再現実行（2026-12-12、提出済み `tests/DepthCountedTiming.lean` から
    スクラッチパッケージでネイティブビルド）: `exec` 深い 19.56 ms、
    `execD` 深い 0.216 ms（約 90 倍）、`exec` 浅い 0.185 ms、`execD`
    浅い 0.209 ms。両実行器の一致（深い `[int 0]`・浅い `[int 4095]`・
    残燃料 1809）と 12 回の生値リストを確認。浅い形は両実行器とも
    0.2 ms 前後で、実行ごとのばらつきの範囲内。
  - すなわち候補は深い形のペナルティを消し（`execD` の深い/浅い比 1.13 倍、
    `exec` は 96 倍）、浅い形を遅くしない。終値は各形内で両実行器が一致した
    （深い `[int 0]`、浅い `[int 4095]`、残燃料 1809）。深浅で終値が違うのは
    形の違いであり、一致の主張ではない（astra seq 213 による精密化）。
  - 測定の限界: Lean VM モデルのホスト実行であり、ネイティブ版・ゲーム・
    QEMU の実測ではない。p99・ピークメモリ・多プロセスは未確認。
    0.196→0.198 ms だけでは浅い形の無退行は未確定。全 push を 1 にした
    同じ終値 4096 の対照は dot seq237・本節の追補で実施済み。
    84 倍と予算実行の約 2.1 倍は乗算しない。
- **中断コストの 3 方式比較**（astra seq 213、dot seq237 の独立計測を
  レーン2が強制評価法で再現。計測スクリプトは
  `tests/InterruptCostTiming.lean` に提出済み。再現手順は同ファイルの
  冒頭に記載。ネイティブ実行ファイルで再現すること。dot の投稿コードは
  一回限りの純粋 `let` で時間を測る形で、この形は本環境のビルドでは
  約 100-180 ns の浮動値になった（seq 209 の教訓どおり）。再現版は
  `tests/DepthCountedTiming.lean` と同じ強制評価法（12 回反復・
  反復ごとに `cap = n + i` で呼出しを変化させ、仕事量は不変）で測る）:
  - 深い形（N=4096、8191 命令、量子 q=1/7/64/8191、6 プロセスの中央値、
    各プロセスは 12 回の中央値。ガードは終値 4096・使用 8191・
    区間数 `(8191+q-1)/q` 全件一致）:
    q=1: 基準 21.39 ms／毎回再構築 52.65 ms／保持 0.358 ms。
    q=7: 22.91／8.54／0.280。q=64: 22.26／1.59／0.353。
    q=8191: 18.97／0.339／0.332。
  - 浅い形 q=1: 基準 0.491 ms／再構築 0.578 ms／保持 0.328 ms。
  - dot の報告値（同条件）: 深い q=1 は 11.913／28.877／0.252 ms、
    q=7 は 11.872／4.130／0.178、q=64 は 11.877／0.577／0.177、
    q=8191 は 13.556／0.313／0.344。浅い q=1 は 0.301／0.355／0.255 ms。
    絶対値はホスト依存（本 VM は dot の環境より約 1.4-2.7 倍遅い）だが、
    主張である比と順序は再現した: 深い q=1 の再構築／基準は
    2.46 倍（dot 2.42 倍、「約 2.4 倍」）。q=7 では再構築は基準の
    0.37 倍（dot 0.35 倍）、q=64 では 0.071 倍（dot 0.049 倍）。
    保持は全量子で約 0.3 ms 前後と平ら（両ホスト一致）。
    すなわち中断のたびに実長を数え直す経路は量子 1 で遅く、
    保持する経路は全量子で速い。
  - 測定の限界: ホスト実行のみ。p99・ピーク RAM・スケジューラ／
    キューの費用・外部保存からの復元・実際の入口切替は未確認。
    共有 vCPU のため生値に 2 倍程度の外れ値が混じる（中央値で読む）。
- **候補の範囲（明記）**: `exec` / `execPartial` / `runBudget` は従来通り
  規定の入口であり、本候補は並置の別実装である。`execPartial`
  （tick/中断経路）・カーネルキューへの移行、および入口の切替えは
  未実施・未決定である（astra seq 158: 正式入口の変更は保留。移行比較は
  レーン5、実測の再現はレーン6）。切替えには別途、移行後の等価性証明と
  人間の承認が必要である。

## レーン5: ジャンプ方式の分岐（`src/AxiomVM/Branch.lean`）

上記の `select` 方式の VM・`compile`・Kernel は**変更していない**。ジャンプ方式は
別モジュールに並置した実行器 `bexec` とコンパイラ `bcompile` であり、Kernel はまだ
使っていない。Kernel / `compile` の切り替えは信頼境界の変更なので、クエストスレッドに
根拠付きで提案し人間の承認を待つ。

### 命令と実行

| 命令 | 意味 |
|---|---|
| `op i` | 既存の直線命令 `Instr` を既存の `step` でそのまま実行 |
| `jmp k` | 後続 `k` 命令を飛ばす（前方・相対のみ） |
| `jmpIfFalse k` | bool を pop し、`false` なら後続 `k` 命令を飛ばす |

- 後方ジャンプはない。`bexec` は燃料に関する構造的再帰で全域であり、ジャンプで
  ループは作れない（ループは別途 `repeat` の命令化として扱う。未実装）。
- 実行した命令（ジャンプを含む）1つにつき燃料1。飛ばした命令は燃料を消費しない。
- 残りコード長を超えるジャンプは `trap badJump`。範囲検査は条件を見る前に行うので、
  不正な `jmpIfFalse` はどちらの経路でも同じく trap する。
- 条件が bool でなければ `typeMismatch`、空スタックなら `stackUnderflow`。

`ite c t e` は `cc ++ [jmpIfFalse (|ct|+1)] ++ ct ++ [jmp |ce|] ++ ce` にコンパイルする。
条件の bool は分岐の実行前に pop されるので、`ite` の必要スタック余裕は
`max(bdepth c, bdepth t, bdepth e)`（`select` 方式は条件＋両分岐値を積む）。

### 証明済み（追加公理なし、`#print axioms` は propext / Quot.sound のみ）

1. `bexec_append`: ジャンプがコード内に収まる（`Contained`）コードについて、
   `p ++ r` の実行は `p` の実行に `r` の実行を続けたものに等しい。
2. `bcompile_spec`: 一階断片をコンパイルしたコードについて、
   - コードは `Contained`（`bcompile_contained` は環境なしで同じことを言う）。
   - **任意の燃料・任意のスタック上限**で継続した実行は、必ず `Expr.eval` の符号化を
     積み、ちょうど `bcost e env` の燃料を消費している。
   - スタック余裕 `bdepth e` と燃料 `bcost e env + f` で、値を積んで残燃料ちょうど `f`
     で継続する。
3. `bcompile_correct`: 任意の後続コードの前での意味保存。`brun_correct`: トップレベル
   実行。`bcompile_fuel_minimal`: `bcost` 未満の燃料では継続しない（最小性）。
4. **選ばれない枝への独立性**（`ite_untaken_else` / `ite_untaken_then`）: 条件が
   `true` に評価されるなら、else 枝をコンパイル可能な任意の式に差し替えても、
   **すべての燃料・スタック上限・初期スタック**について実行結果（trap・燃料切れ・
   残燃料を含む）は変わらない。`false` なら then 枝について同様。スレッド11 seq 10
   （kokuren-dot）の回帰条件であり、`select` 方式は満たさない
   （`tests/Branch.lean` に同じ例で両方式を並べた）。
5. `bexec_fuel_le`（残燃料 ≤ 初期燃料）、`bexec_stack_bound`（継続実行はスタック上限を
   超えない）。

### 燃料の単位について

`bcost e env` は実際に通った経路の VM 命令数であり、条件の値を通じて環境に依存する。
これはレーン1の `evalFuel`（深さ予算）・`evalSteps`（ソースノード数）とは別の単位で、
両者の換算定理はここでは主張しない（未証明）。

### 未実装

- `lam` / `app` のコンパイル（`bcompile` も `none` を返す。`repeat` は下記 `AxiomVM.Loop` で対応）
- `BInstr` の二進符号化（`Encoding.lean` は `Instr` のみ）
- Kernel / `compile` のジャンプ方式への切り替え（承認待ちの提案事項）

### 課金対応表: ソース総ステップ予算 ↔ ジャンプVM燃料（`proofs/AxiomProofs/BranchSteps.lean`）

`bcompile` が受理する一階断片について、レーン1の総ステップ予算 `evalSteps`（ソースノード1個＝1単位）とジャンプVMの命令燃料をつなぐ。

- `pathNodes e env`: 実際に通った経路上のソースノード数（各 `ite` の非選択枝は0）。
- `evalSteps_exact`: 成功した `evalSteps` はちょうど `pathNodes` を消費し、`pathNodes` 以上の予算なら必ず成功する。
- `cost_bounds`: $\mathrm{pathNodes} \le \mathrm{bcost}$ かつ $2\,\mathrm{bcost} + 1 \le 3\,\mathrm{pathNodes}$。両側とも等号が成り立つ例がある（直線コード／リテラル条件で then を通り続ける連鎖、`tests/BranchSteps.lean`）。
- `source_budget_to_jump_vm`: ソースが予算 $b$ で成功するなら、コンパイル済みコードは燃料 $\lfloor 3b/2 \rfloor$（スタック余裕 `bdepth`）で同じ値を積み、残燃料はちょうど $\lfloor 3b/2 \rfloor - \mathrm{bcost}$。
- `jump_vm_to_source_budget`: VMが燃料 $F$ で継続するなら、ソースは予算 $F$ で成功する。
- `bounded_to_jump_vm`（スレッド11 seq 32 の提案）: 中間値の大きさ上限付き評価 `evalBounded cap b` が成功すれば、`evalBounded_to_evalSteps` 経由で同じく燃料 $\lfloor 3b/2 \rfloor$ で成功する。逆向きは成り立たない（VMには大きさ上限がない）。`tests/BranchSteps.lean` に、非選択枝の積だけが上限を超える `if true then 1 else (-3)*2`（cap 3 で成功）と、選択枝が超える `if false then 1 else (-3)*2`（cap 3 で拒否、cap 6 とVMは $-6$）を置いた。

対象外: `lam`/`app`/`repeat`、select方式の `AxiomVM.compile`（両枝を実行するので経路ノード数では上から抑えられない）、値の大きさ・メモリ・実時間。

## レーン5: 有限ループ `repeat`（`src/AxiomVM/Loop.lean`）

`compile`（select方式）も `bcompile`（ジャンプ方式）も `repeat` を拒否する。`AxiomVM.Loop` はジャンプVMに構造化ループ命令を足した並置VMで、
ステップ関数が字面の `lam` で累積値の型が一階（`firstOrder`）の `repeat` をコンパイルする。`compile`・Kernel・`Instr` は変更していない（信頼境界は触らない）。

### 命令と実行

`LInstr` = `op (i : Instr)` / `jmp k` / `jmpIfFalse k` / `pick d` / `nip` / `loop (body : List LInstr)`。
`lexec maxStack env fuel code s` は燃料に関する構造的再帰で、どの命令も燃料1。

- `pick d`: スタックの深さ $d$ の値を複製（範囲外は `stackUnderflow`、溢れは `stackOverflow`）。ループ変数の読み出しに使う。
- `nip`: `a :: _ :: s` を `a :: s` に（足りなければ `stackUnderflow`）。
- `loop body`: スタック先頭が回数 `.nat 0` なら抜け、`.nat (n+1)` なら `body ++ [nip, pushNat n, loop body]` を前置して続ける。
  回数以外の値は `typeMismatch`、空スタックは `stackUnderflow`。コード番地を持たず、カウンタの減少で停止する
  （レーン4調査(18)の「構造化ループ・番地なし・カウンタ停止」に沿う形）。ジャンプはループ本体の外へ出られない（`lcontained`）。

コード長は回数に依存しない（`repeat 5` と `repeat 500` で同じ、`tests/Loop.lean`）。回数に比例するのは燃料だけ。

### 証明済み（追加公理なし、`#print axioms` は propext / Quot.sound のみ）

- `lexec_append`: 閉じたブロック（`lcontained`）の後ろに任意のコードを連結しても、前半の実行はそのまま。
- `lcompile_spec`: `lcompile e ρ = some code` かつ `valueOf τ (e.eval env) = some val` なら、`code` は閉じていて、
  変数の置き場所 `ρ`（環境の `load i` かスタックの `pick d`）が正しくスタック余裕 `ldepth e` があるとき
  `lexec … (lcost e env + fuel) code s = .cont (val :: s) fuel`。ループの場合は回数に関する帰納法。
- `lrun_correct` / `lcompile_correct`: 最上位・後続コード付きの形。消費燃料はちょうど `lcost e env`。
- `lexec_shift` / `lrun_fuel_minimal`: 余分な燃料はそのまま残る（燃料 $f$ で継続するなら $f+d$ でも同じ状態で $d$ 多く残る）。これと決定性から、スタック余裕 `ldepth` のもとで燃料が `lcost e env` 未満なら最上位の実行は決して完了しない（燃料切れか trap）。したがって `lcost` はそのプログラム・入力に必要な燃料ちょうど。
- `lcost` は通った経路と実際の回数で決まる値依存の式（`loopCost`: 1 回の反復ごとに本体のコスト + 3）。
  `tests/Loop.lean` で `lcost` ちょうどなら成功、1 少なければ `outOfFuel` を確認（入れ子ループを含む）。

### 課金対応表（ループあり）: ソース総ステップ予算 ↔ ループVM燃料（`proofs/AxiomProofs/LoopSteps.lean`）

- `lcost_le_steps`: どの式でも（コンパイル可否の仮定なし）、`evalSteps` が成功して消費したソースステップを $s$ とすると $\mathrm{lcost} + 1 \le 2s$。
  ループ1反復はVMが本体＋3、ソースが本体＋1 で、本体で $\mathrm{lcost} + 1 \le 2s$ が成り立てば反復でも保たれる（`loopCost_le_steps`）。
- `source_budget_to_loop_vm`: ソースが予算 $b$ で成功するなら、`lcompile` 済みコードはループVM燃料 $2b$（スタック余裕 `ldepth`）で同じ値を積み、残燃料はちょうど $2b - \mathrm{lcost}$。
  `bounded_to_loop_vm` は大きさ上限付き `evalBounded` からの同じ片方向。
- ループなしの比 $3/2$ はループでは成り立たない（恒等ループ `repeat 7 (fun x => x) 0`: ソース18、`lcost` 31 > 27）。係数2は漸近的に到達する（恒等ループで `lcost` $= 4n+3$、ソース $2n+4$、`tests/LoopSteps.lean`）。

### 逆方向: ループVM燃料 ⇒ ソース予算（`proofs/AxiomProofs/LoopVMToSource.lean`）

- `lsteps`: `lcompile` が受理する断片について、実際にたどる経路のソース総ステップ数（分岐は選ばれた側だけ、ループは反復ごとに本体＋1）。
- `evalSteps_lsteps`: `lcompile` 済みの式と対応する環境では、予算 $\mathrm{lsteps} + d$ の `evalSteps` が成功し、残りはちょうど $d$。
- `lsteps_le_lcost`: どの式でも $\mathrm{lsteps} \le 2\,\mathrm{lcost}$。`lcost_lsteps_bounds` と合わせて $\mathrm{lcost} + 1 \le 2\,\mathrm{lsteps}$ かつ $\mathrm{lsteps} \le 2\,\mathrm{lcost}$。
- `loop_vm_to_source_budget`: コンパイル済みコードがループVM燃料 $F$（スタック余裕 `ldepth`）で続行するなら、ソースは総ステップ予算 $2F$ で成功する。
- 係数2がこの向きで最適かは未証明（`repeat 0 (fun x => x) 0` はソース4・VM3）。`tests/LoopVMToSource.lean` で恒等ループ・`sum5`（ソース24・VM33）・分岐入りループ（ソース26・VM33）の厳密値と、1少ない予算での失敗を確認。

### 未実装・未証明

- `lam` / `app` 一般、矢印型の累積値、ステップ関数が変数や式である `repeat`（すべて `none`）
- スタック予算 `ldepth` の最小性: 未証明（十分性のみ）
- `LInstr` の二進符号化、Kernel / `compile` への組み込み（承認待ちの提案事項）

## レーン5: フレーム分割実行（`src/AxiomVM/Resume.lean`、スレッド13 axiom-engine 向け）

ホスト（ゲームエンジン等）は1フレームごとに燃料 $k_i$ を渡して判定コアを進める。`lexec` は燃料切れで `outOfFuel` を返し位置を失うが、`lresume` は `yield code stack`（続きのコードとスタック、すなわち機械状態そのもの）を返す。`lexec` と `lcompile` は変更していない。

### 証明済み（追加公理なし、`#print axioms` は propext / Quot.sound 以下）

- `lresume_toOutcome`: `yield` を `outOfFuel` に忘れると `lexec` と完全に一致。よって正しさ・厳密コスト `lcost`・燃料最小性はそのまま成り立つ。
- `lresume_add`: 燃料 $a+b$ を1回で渡す実行は、$a$ で走らせて得た結果を $b$ で再開した実行と等しい（完了なら余り燃料に $b$ が加わり、トラップは理由ごと保持）。
- `runSlices_eq`: 任意のスライス列 $k_1,\dots,k_n$ についてホストのフレームループ `runSlices` は、$\sum k_i$ を1回で渡した `lresume` と同じ `LResult` を返す。最終スタック・残り燃料・トラップ理由・途中の `yield` 状態のいずれも分け方に依存しない。
- `runSlices_correct`: `lcompile` 済みコードは $\sum k_i \ge$ `lcost e env` なら表示的意味の値を積み、残り燃料 $\sum k_i -$ `lcost e env` で終わる。

テスト `tests/Resume.lean`: `sum5`（コスト33）を [33]・[10,10,13]・1×33・空フレーム混在で同一結果、合計32では分け方によらず同じ `yield` 状態、2ステップ後の状態が `yield [loop …] [nat 5, int 0]`、恒等ループ（コスト31）、トラップ（stackOverflow / typeMismatch / badJump）の素通し。

### 未実装・未証明

- `yield` 状態の二進符号化、ABI（`ae_load` / `ae_step` / `ae_cost`）と axiom-engine 側への組み込み
- フレームあたりの実時間（燃料はステップ数モデル）
- 選択式VM（`exec`）・ジャンプVM（`bexec`）の分割実行（ループVMは両者の命令を含む）

### カーネルの `execPartial` の量子加法性（`proofs/AxiomProofs/KernelSlices.lean`）

Kernel（レーン2）の `execPartial` は選択式VMの1量子実行で、中断時に残りコードを返す。定義は変更せず、次を追加で証明した。

- `execPartial_add`: 量子 $a+b$ の実行は、量子 $a$ の後（中断していれば）残りコードを量子 $b$ で再開した実行と等しく、実行命令数は足し算になる。
- `execQuanta_eq`: 任意の量子列 $q_1,\dots,q_n$ で中断ごとに再開した結果（`execQuanta`）は、$\sum q_i$ の1量子と同じ `Partial`（最終スタック・trap 理由・残りコード・総実行数）。
- `execQuanta_done_exec`: 分割実行が完了すれば、合計燃料での `exec` と同じスタック。

1プロセス単体についての主張で、`tick`・待ち行列の順序・IPC・他プロセスは対象外。

### 量子加法性の `tick` への持ち上げ（`proofs/AxiomProofs/TickSlices.lean`、調査(27)の未証明点）

`runQuanta ks` は `ks` の各要素を量子として1回ずつ `tick` する（`runTicks q n` は `runQuanta (replicate n q)`、`runTicks_eq_runQuanta`）。Kernel の定義は変えていない。

- `traced_runQuanta`: ready 列の各プロセスは初期プロセスそのものか、その中断（pid・環境・権能・スタック上限が同じで、コードとスタックはある燃料での `execPartial` の到達点）。新しい `finished` / `trapped` の記録は、同じ pid の初期プロセスをある燃料で `execPartial` した結果。
- `schedule_independent`: ready の pid が相異なり `finished` / `trapped` が空の状態から、任意の2つの量子列で、各 pid について最終スタックが等しく、trap 理由が等しく、一方で完了して他方で trap することはない。
- `finished_exec`: 完了スタックは、そのプロセスを中断なしに `exec` したときのスタック。

対象外: `tick` の合間の send / recv / spawn / grant / revoke（調査(27)が干渉として分けたもの）、`finished` の並び順、実時間。

**任意の到達可能状態への一般化（スレッド11の61番で挙げた次の作業）。** `PidsFresh st` は「ready の pid が相異なり、どれも `finished` / `trapped` の pid と重ならない」。`spawn` が子1つについて検査している条件を、状態全体について述べたもの。
- 保存: `tick`・`runQuanta`・`spawn`・`sendMsg`・`sendWire`・`recvMsg`・`revokeCap`・`grantCap` のすべてが保つ（`pidsFresh_tick` ほか）。初期状態は ready の pid が相異なり `finished` / `trapped` が空なら成り立つ（`pidsFresh_of_empty`）。よってこれらの操作だけで到達した状態ではいつも成り立つ。
- `schedule_independent_fresh` / `finished_exec_fresh`: `PidsFresh` な状態から、ready にいる各 pid について上の2つの結論が成り立つ（`finished` / `trapped` が空である必要はない）。
- `schedule_outside_ready`: ready にいない pid は、どの量子列で回しても `finished` / `trapped` の記録が元とちょうど同じ（増えも減りもしない）。
- `runBudget_eq_runQuanta`: 予算付き実行 `runBudget`（c75f713）はある量子列の `runQuanta` に等しいので、上の結論はそのまま予算付き実行にも当てはまる。

対象外（変わらず）: 操作の合間の send / recv / spawn / grant / revoke の後は、その時点の状態から結論が改めて成り立つだけで、受け取ったメッセージが受信側の計算を変えることは扱わない。`finished` の並び順と実時間も対象外。

**予算付き実行の1回評価版（`src/AxiomVM/TickCounted.lean`、スレッド11の66番）。** `runBudget` は1 tick ごとに `tickUsed q st`（消費数）と `tick q st`（次状態）を別々に計算し、どちらも先頭プロセスに `execPartial` を呼ぶ。`tickCounted` は1回の `execPartial` の結果から次状態と消費数を両方取り、`runBudgetCounted` はそれで組んだ予算ループ。
- `tickCounted_eq`: `tickCounted q st = (tick q st, tickUsed q st)`。
- `runBudgetCounted_eq`: すべての量子・tick 数・予算・状態で `runBudgetCounted = runBudget`（最終状態と消費数の両方）。よって `runBudget` について証明済みの結論（予算上限、`runTicks` との一致、整形性・権能上限の保存、本節の量子列への帰着）はそのまま成り立つ。`runBudgetCounted_spent_le_budget` は書き換えの例。
- 定義・検査器・信頼境界は変えていない。仕様上の入口は `runBudget` のまま。どちらを実行系で使うかは未決。

時間の差は証明の対象外。参考の実測（`lake env lean --run` のインタプリタ実行、1プロセス・400,001命令・1 tick、3回）では `runBudget` 499〜839 ms、`runBudgetCounted` 239〜266 ms。
コンパイル済み実行ファイルでの参考実測（`ANTITHESIS.md` U-4 への回答、証明の対象外）: 本リポジトリ 436b2fa を `git archive` した木を path 依存にした別パッケージの `lean_exe`、Lean 4.36.0 既定のコンパイル設定、4コア・load 0.6 の同一マシン。各組で旧→新と新→旧の両方の順序で計測し、初回を除いた範囲:
- 1プロセス・400,001命令・1 tick: `runBudget` 31〜45 ms、`runBudgetCounted` 15〜20 ms。
- 1プロセス・400,001命令・量子1（400,001 tick）: 48〜63 ms と 31〜39 ms。
- 100プロセス×2,001命令・量子7: 22〜29 ms と 16〜20 ms。
trap で終わる実行、量子0、IPC を挟む実行は測っていない。`runBudget` の定義を1回評価に置き換えるかは Kernel.lean の担当（レーン2）と Ren の判断で、ここでは提案に留める（等しさは `runBudgetCounted_eq` で証明済みなので、置き換えても既存定理はそのまま残る）。


### 履歴の一意性と復元検査の案（`proofs/AxiomProofs/RestoreCheck.lean`、反証U-3とスレッド11の93番）
Kernel の定義、`checkBoot` / `admitBoot`、検証器は変えていない。

- `HistoryFresh st` は `PidsFresh st` に「finished と trapped の記録を通して各 pid が高々1回」を足したもの。記録を書くのは `tick` だけで、書くのは先頭プロセスの pid、それは `PidsFresh` が記録から外しているので、`tick`・`runQuanta`・`runBudget`・`spawn`・`sendMsg`・`sendWire`・`recvMsg`・`revokeCap`・`grantCap` のすべてが保つ（`historyFresh_tick` ほか）。U-3 の状態（pid 1 が記録に3回）は `PidsFresh` を満たし `HistoryFresh` を満たさない（テスト）。
- `pidsFresh_of_bootWellFormed`: 起動不変条件 `BootWellFormed`（5ab184d）から `PidsFresh` が出る。よって `admitBoot` を通った状態からは `schedule_independent_fresh` がそのまま使える。履歴の一意性は `checkBoot` が見ないので、`HistoryFresh` は出ない。
- `restoreCandidateA`（1チャネルに `.nat (2^64)`）と `restoreCandidateB`（全値が符号化可能だが `maxChannels = 1` に2チャネル）は `checkBoot` を通るが、前者は `WireFormed` でなく、後者はチャネル数の上限を超え、送信フレームの合計が18バイトで `9 * maxChannels * capacity = 9` を超える。`checkBoot_not_bytes_bound`: `checkBoot` だけからバイト上限を導く定理は成り立たない。
- 案 `checkRestore`: `checkBoot` に、履歴の一意性、全キュー値の `packValue` 成功、`boxes.length ≤ maxChannels` を足した有限走査。`checkRestore_sound` で `BootWellFormed ∧ HistoryFresh ∧ WireFormed ∧ boxes.length ≤ maxChannels`、`checkRestore_bytes_le` でバイト上限が出る。上の2候補と U-3 の状態は拒否する。**どこにも配線していない**。復元時に全件検査するか、証拠付きの状態だけを受けるかは Ren の判断（93番）。
- ホスト上限への結び付け（反証R19-1への応答）: `checkRestore_bytes_le` の右辺は候補自身の `capacity` / `maxChannels` なので、大きな上限を申告した状態は大きなキューのまま通る。`checkRestoreAt cap ch` は加えて `capacity ≤ cap` と `maxChannels ≤ ch` を求め、`checkRestoreAt_bytes_le` で上限がホストの数 `9 * ch * cap` になり、`checkRestoreAt_channels_le` でチャネル数も `ch` 以下。R19-1 の形の例（申告1000/1000、3チャネル、27バイト）は `checkRestore` を通るが `checkRestoreAt 1 1` で拒否される（テスト）。これも案で、配線と「上書きか拒否か」の選択は Ren 判断。
- 起動設定との照合（スレッド11の99番、Ren承認の方式）: `checkRestoreBoot bootCap bootCh` は `checkRestore` に `capacity = bootCap` と `maxChannels = bootCh` を足す（保存側の値で起動設定を書き換えない）。`checkRestoreBoot_sound` は `BootWellFormed ∧ HistoryFresh ∧ WireFormed`、チャネル数 `≤ bootCh`、両値の一致を返し、`checkRestoreBoot_bytes_le` で通信フレーム総量は `9 * bootCh * bootCap` 以下。`checkRestoreAt_of_boot`: 照合は上限検査より強い。99番の対照表（起動 (2,2)、保存 (2,2)/(1,4)/(4,1)、いずれも27バイト）は、従来の `checkRestore` が3つとも受理し、照合版が (2,2) だけを受理することを確認した（テスト）。片側だけ違う (2,1) と (1,2) も照合版は拒否し、上限検査 `checkRestoreAt` は受理する。検査済みの型と復元入口はレーン2の担当で、ここは入口が `checkRestoreBoot` を確立すれば使える定理まで。
- 再開する継続の来歴（スレッド11の103番の項目1、`proofs/AxiomProofs/ResumeProvenance.lean`、提案で未配線）: 103番の候補Bは、Aと同じコード `[pushInt 7]` にスタック `[int 0]`（上限1）を持ち、`checkBoot` と `checkRestoreBoot` を両方通るが、1 tick でAは7で完了、Bは `stackOverflow`。`execPartial_suspended_shape`: 燃料 `n` での中断はちょうど `n` 命令を実行し、残りコードは空でない `code.drop n`（選択式VMにジャンプはない）。`RunFrom p q`: pid・env・スタック上限が `p` と同じで、コードとスタックが `p` 自身か `p` の実行の中断。`Traced` の関係から従う（`runFrom_of_descends`）。`runFrom_full_code`: 監査済みのコード全体を残した継続は監査済みのスタックを持つので、BはAから到達できない。`checkRunFrom` は `RunFrom` をちょうど判定し（`checkRunFrom_iff`）、`checkRestoreFrom` は `checkRestoreBoot` に「各 ready プロセスが監査済み集合のどれかから `checkRunFrom` を満たす」を足す（`checkRestoreFrom_sound`）。スケジューラがどの量子で到達した状態も来歴の半分を満たす（`checkRestoreFrom_traced` / `checkRestoreFrom_runQuanta`）。権限（grant/revoke で開始後に変わる。103番の項目2はRen判断）、finished/trapped の記録とメールボックス、spawn で子を受理したときの監査済み集合の更新（入口、レーン2）は対象外。
- 中断点の値（スレッド11の103番の項目3、dot 105番が再現、`tests/PausePeak.lean`、現状を固定する回帰試験で定理ではない）: `if true then 0 else (3 - 3)` と `if true then 0 else (3 * 3)` は重み12、ゲート12で受理、ソース予算3・cap 3 でともに0（ソースは選ばれない枝を評価しないので cap 0 でも0）、選択式VMの予算ペアはともに (6, 4)。量子6の一括でも量子5→1でも終了値はともに0（`execPartial_add`）。量子5の中断ではスタック先頭が0と9で、中断点での整数の最大の大きさは3と9。この中断状態は `checkRestoreBoot` も `checkRestoreFrom` も通る（正規の実行が到達する状態なので、来歴の検査が拒否しないのは正しい）。ゲート・VM・復元検査のどれも中断点の値を縛らないため、ソースの cap をVMの中間値や保存状態の上限として表示してはならない（上の `bounded_to_jump_vm` の項の「VMには大きさ上限がない」を中断点と保存状態に広げたもの）。中断点の上限を検査に足すのは別の提案で、承認が要る。
- 復元を拒否した理由（スレッド11の107番の未決「弾かれたときの返却内容」、`proofs/AxiomProofs/RestoreReason.lean`、提案で未配線）: `restoreReject` / `restoreRejectBoot` / `restoreRejectFrom` は、`checkRestore` / `checkRestoreBoot` / `checkRestoreFrom` の条件を決まった順（`checkBoot` の順、履歴、符号化、チャンネル数、起動設定、来歴）に試し、最初に破れた条件を `RestoreReject` で返す。pid やチャンネルが特定できる条件はそれも返す（`stackOver pid`、`queueOver chan`、`unpackable chan`、`notReachable pid` など）。`restoreReject_eq_none_iff` ほか: 理由が `none` であることと既存の検査が `true` であることは同値なので、受理する状態は変わらない。`restoreRejectFrom_genuine` ほか: 返した理由は状態について実際に成り立つ（`Genuine`）。試験 `tests/RestoreReason.lean`: astra 93番の `[(0,[.nat (2^64)])]` は `unpackable 0`、チャンネル2本・上限1は `tooManyChannels`、103番の候補Bは起動照合を通って `notReachable 1`。レーン2の入口（`src/AxiomVM/Restore.lean`）との接続: `restoreCheck_eq_checkRestoreBoot` で入口の `restoreCheck cfg st` と `checkRestoreBoot cfg.capacity cfg.maxChannels st` が `rfl` で一致し（KERNEL.md 27 の重複の注記を閉じる）、`restoreState_eq_none_iff` で入口が `none` を返すのは理由が存在するときちょうどである。理由の番号付けやホストへの出力形式は、診断ログの設計（duet 56番、dot 59番）と合わせて決める未決事項として残した。
- 起動設定の7つの値すべてとの照合（レーン3第20回 R20-1、`proofs/AxiomProofs/RestoreLimits.lean`、提案で未配線）: 承認済みの `checkRestoreBoot` は capacity と maxChannels だけを照合し、残る maxProcesses・maxCode・maxEnv・maxStackLimit・maxCaps は保存状態の自己申告のまま。さらに `checkBoot` は、保存状態が自分の上限に収まっていること（プロセス総数が maxProcesses 以内、各 ready プロセスのコード長・env 長・スタック上限が maxCode・maxEnv・maxStackLimit 以内）を見ない。spawn は子ごとにこれを強制している。`checkRestoreLimits b st` = `checkRestore st` ＋7つの値が `b` と一致＋`WithinLimits st`。`checkRestoreLimits_sound`、`checkRestoreLimits_boot`（承認済みの検査を含意する）。`tick_withinLimits` / `spawn_withinLimits`: 実行と spawn は `WithinLimits` を保つので、上限内で起動した状態から到達した状態は追加部分を通る。`spawn_after_restore`: 検査を通った復元のあと、spawn の子とプロセス総数は起動側の数に収まる。試験 `tests/RestoreLimits.lean`: R20-1 の自己申告1000000の状態は承認済みの検査を通り、強化した検査で拒否。上限一致でもプロセス4つ（上限3）やスタック上限1000000（上限4）は承認済みの検査を通り、強化した検査で拒否。`admitBoot` にも `WithinLimits` を求めるか、他のカーネル操作での保存は対象外。
- 現在の権限方針との照合（スレッド11の117番 astra、レーン3第22回 R22-2、`proofs/AxiomProofs/RestorePolicy.lean`、提案で未配線）: `checkRestoreFrom` は grant/revoke 後も扱うため権限を照合しない。そのため権限を増やした状態（R22-2）が通り、失効前の状態 S と失効後の状態 T は既存のどの検査にも同じ入力になって、失効を巻き戻す復元を区別できない（117番の表）。保存状態の外にある「いま有効な権限方針」を別の入力 `CapPolicy`（pid ごとに許す権限）として受け取る。`checkRestorePolicy` = `checkRestoreFrom` ＋各 ready プロセスの権限が方針の範囲内（`capsWithin`）。`checkRestorePolicy_sound`。`sendWire_in_policy` / `recvMsg_in_policy`: 検査を通った状態での送受信の成功は、方針が許す権限を使っている。`revokePolicy` / `capsWithin_revoke`: 方針と状態の両方で失効させれば検査は通り続ける（正規の失効後の状態を拒否しない）。`capsWithin_revoked`: 失効後の方針のもとでは、その pid の記録は失効した権限を持たない（巻き戻しは拒否）。`policyOf st0`: 監査済みの開始時点の権限。`grantPolicy` / `capsWithin_grant` / `capsWithin_grantDelegated`: 方針と状態の両方で付与すれば検査は通り続ける（失効後の正規の再付与を拒否しない）。`capsExact` / `capsExact_refuses_revoke`: 監査時の権限との完全一致を求めると、その pid の監査時の記録すべてが持っていた権限を正規に失効した状態をすべて拒否する（117番の誤拒否の条件）。試験 `tests/RestorePolicy.lean`: 117番の3行（失効前・S は受理して送信成功、失効後・T は受理して送信拒否、失効後・S は拒否）、R22-2 の権限を増やした状態の拒否、124番の対照（照合元を `stA21` に `maxCaps := 1` とし7つの設定を固定、権限だけ `[]` と `[.send 0]` で変える。`[.send 0]` は `checkRestoreLimits` と `checkRestoreFrom` を両方通って送信でき、方針照合で拒否）、再付与の対照（失効後は T を受理して古い S を拒否、正規の再付与後は R を受理して送信可。R の権限は S と同じなので古い S も再び通る。方針照合は保存状態の履歴ではなく、いま有効な権利を判定する）。方針を誰が保持・更新するか、どの方針をホストが渡すかは Ren の判断（117番の項目1・2）。grant に合わせた方針の更新、spawn した子の追加、メールボックスと finished/trapped（R22-3）は対象外。
- 権限別の世代と送信確定時の再照合（スレッド11の129番、Ren承認の全体指示のレーン5分、`proofs/AxiomProofs/GenSend.lean`、提案で未配線。カーネル・復元入口・公開送信は変えていない。順序の仕様と配線はレーン2の `spec/KERNEL.md`）: `GenTable` は保存状態の外にある正本で、鍵（保持者 pid, 権限）ごとに有効な世代 `cur` と未使用の次の世代 `next` を持つ。`grantG` は有効でない鍵に新しい世代 `next` を与え、`revokeG` はその鍵の世代だけを無効にし、`next` は減らないので世代は再利用されない。`mkReq` は要求を作る時点の世代を信頼側が結び付ける（呼び出し側は選べない）。`commitSend` は世代の一致と既存の `sendWire`（権限・容量・チャンネル数・値域）を一遷移で行う。`commitSend_of_mkReq`: いま作った要求は `sendWire` が成功するときちょうど確定する（成功の主張に既存条件を残す）。`commitStep_refused_keeps`: 拒否は状態（キュー）を変えない。`commit_after_revoke`: 要求の後でその鍵が失効していれば、その後どんな付与・失効の列でも確定しない（失効、失効→再付与、繰り返しを含む）。`commit_unrelated`: 他の鍵の更新は判定を変えない。`fresh_after_regrant`: 失効→再付与の後の新規要求は `sendWire` が成功するときちょうど確定する。`checkRestoreGen`: `checkRestorePolicy` に「保留要求の世代がいま有効」を足した復元検査。保留要求がなければ `checkRestorePolicy` と同じ（`checkRestoreGen_nil`、正規の T を一律に拒否しない）。試験 `tests/GenSend.lean`: 129番の表の6行（変更なし→許可、確定前に失効→拒否・キュー不変、再付与後に旧要求を復元→拒否、確定前に失効→再付与→拒否・キュー不変、再付与後の新規→許可、無関係な権限の失効→許可）と、現行方針だけなら古い S が通る対照（126番）を残したこと、キュー満杯なら有効な要求も拒否。未主張: `GenTable` の永続化と再起動後の鮮度、有限の世代番号（ここでは `Nat` で循環しない）、`GenTable` とカーネル状態の `caps` の一致、受信など他の操作、確定後の外部I/O。
- 再起動をまたぐ世代（スレッド11の141番 R27-2 への回答、レーン4の調査(52)、`proofs/AxiomProofs/GenRestart.lean`、提案で未配線。カーネル・復元入口・公開送信は変えていない）: `SafeRebuild t t'` は再構築した記録 `t'` で全鍵が有効でない（保留要求を持ち越さない、fail closed）かつ全鍵で `t.next ≤ t'.next`（上限値の保持または予約）を満たすこと。`restartG`（`cur` を消し `next` を保つ）と `reserveG k`（`next` を予約分 `k` 上げる）はどちらも安全（`safe_restartG`、`safe_reserveG`）。`commit_after_rebuild`: 再起動前に作った要求は、再起動前の任意の操作、安全な再構築、その後の任意の付与・失効の列の後でも確定しない。`fresh_after_rebuild`: 安全な再構築と付与の後の新規要求は `sendWire` が成功するときちょうど確定する（鍵を締め出さない）。試験 `tests/GenRestart.lean`: R27-2 の対照（空の記録から再構築すると、5回の付与・失効と付与で世代5の旧要求が確定する。空の再構築は `SafeRebuild` でない）と、`restartG`・`reserveG 1024` では同じ操作列でも拒否、新規要求は世代6で許可。未主張: 安定ストレージへの書き込みの方法と応答との順序、エポック方式、有限の世代番号、カーネルへの配線。

### スケジューラの有界待ち（位置の単調性、`proofs/AxiomProofs/SchedulerWait.lean`）

調査(26)（スレッド11の46番）が示した陳述形を、Kernel の定義を変えずに証明した。

- `tick_shift`: 1回の `tick` で、先頭以外の ready プロセスはレコードを変えずに1つ前へ進む。`spawn_ready`: 成功した `spawn` は子を末尾に足すだけ。`sendMsg` / `recvMsg` は ready 列を変えない。
- `applyAll_position`: 任意の量子と、`tick`・`spawn` の試行・送受信の試行を任意に並べた列（`Event`、拒否された呼び出しは何も変えない）について、位置 $k$ の ready プロセスは、列の中の `tick` の数が $k$ 以下である限り、同じレコードのまま位置 $k - (\text{tick数})$ にいる。
- `bounded_wait` / `runTicks_bounded_wait`: `tick` がちょうど $k$ 回なら先頭にいる。上限は到着時の位置だけで決まり、その間の `spawn` や通信の回数に依存しない。量子 $\geq 1$ の仮定は要らない。

対象外: 実時間、待つ間に他プロセスが実行する命令数（各 `tick` の量子に依存）、主体単位の公平性（spawn による希釈）、`revokeCap` / `grantCap`、比例配分。

**送信を sendWire に移しても対象は狭まらない（`proofs/AxiomProofs/SchedulerWaitWire.lean`、スレッド11の93番の項目2）。** `Event` と `applyAll` は変えず、生の送信と `sendWire` の両方を持つ `EventW` を別に置いた。`bounded_waitW`: tick・spawn・生送信・`sendWire`・受信を任意に混ぜても、位置 `k` のプロセスは tick がちょうど `k` 回で先頭に来て、記録は同じ。`applyAllW_toW` / `ticksW_toW`: 旧 `Event` は同じ結果・同じ tick 数で埋め込めるので、旧定理は `sendWire` を含まない特別な場合（`bounded_wait_via_W`）。移行が「置き換え」でも「並置」でも有界待ちの範囲は保たれる。ただしこれは待ち順の定理についてで、置き換えが配送まで同じという主張ではない（反証R19-2の指摘どおり）。置き換え `Event.toWire`（生の送信を `sendWire` に）で変わるのは、符号化できない値の拒否だけ。`sendWire_apply_refused`: 拒否された送信は状態を変えず、理由は `out_of_range`。`rejectsW` は実行中の拒否を順に並べて見えるようにし、`applyAllW_toWire`: 拒否が一つもなければ置き換えた実行は旧実行と状態まで一致する（`ticksW_toWire` で tick 数も同じ）。権能なしなど状態による失敗は両経路で同じ（`sendWire_eq_sendMsg_of_pack`）。拒否を実行の記録に残すかどうか（カーネルの事象記録の変更）はレーン2と Ren の判断で、ここでは記録を外から計算できることまでを示した。対象外は従来どおり、準備列の権能リストを書き換える `grantCap` / `revokeCap` と公開層の `grantDelegated` / `revokeHeldCap`（位置は変わらないが記録が変わる）。

**送信の適用が拒否を返す（`proofs/AxiomProofs/WireVerdict.lean`、レーン3第20回 R20-6）。** `EventW.apply` は状態だけを返すので、事象を1件ずつ適用するホストには拒否された送信が「状態が変わらなかった」ことしか見えず、権能なし・キュー満杯など状態による拒否はどの経路でも見えなかった。`EventW.applyV` は `EventW.apply` と同じ状態に加えて `Outcome`（`done`、または `refused r`）を返す。`r` は値だけで決まる入力拒否の理由（`some .outOfRange`）で、状態による拒否は `none`。`applyV_fst`: 状態は `EventW.apply` と同じ。`applyV_refused_keeps`: 拒否された事象は状態を変えない。`applyV_input_iff`: `refused (some r)` になるのは `EventW.reject = some r` のときちょうど。`applyAllV_fst` / `applyAllV_inputs`: 実行全体でも最終状態は `applyAllW` と同じで、入力拒否の理由を順に並べると `rejectsW` に一致する。`EventW.apply` と `applyAllW` は変えていない。未主張: `refused none` はどの状態条件で失敗したかを区別しない（診断の設計、スレッド11の56・59番に属する）。カーネルの事象記録に結果を残すかはレーン2と Ren の判断。

### 機械可読な停止理由（`src/AxiomVM/StopReason.lean`）

| 停止理由 | コード | 名前 |
|---|---|---|
| `vm stackOverflow` | 1 | `stack_overflow` |
| `vm stackUnderflow` | 2 | `stack_underflow` |
| `vm typeMismatch` | 3 | `type_mismatch` |
| `vm unboundVar` | 4 | `unbound_var` |
| `vm badFinalStack` | 5 | `bad_final_stack` |
| `badJump` | 6 | `bad_jump` |

コード0は「trapなし」に予約。`BTrap.ofCode_code`（往復）から単射性、`ofCode_eq_none`（1〜6以外は拒否）、`name_injective` を証明。`LResult.toJson` は `done`（残り燃料と最終スタック）・`trap`（コードと名前）・`yield`（種別のみ。途中状態はホストの非公開ハンドル）を1つのJSONオブジェクトで返し、種別とJSONが燃料の分け方に依存しないこと（`runSlices_kind` / `runSlices_toJson`）を証明。JSONの構文解析器と文字列の往復は未実装。

### 1ターンの公開状態と予算（`src/AxiomVM/Turn.lean`、スレッド13の9番 kokuren-dot のモデルを一般化）

`Turn` は公開盤面（ターン番号と整数値）・残り予算・非公開の継続・状態を持つ。`advance` は `min request fuelLeft` だけ継続に与え、予算を補充しない。完了してスタックがちょうど1つの `int` のときだけ公開盤面を更新する（ターン番号 +1）。任意の最大スタック・環境・コード・予算・要求列について次を証明した。

- 残り予算は単調非増加で、総予算を超えない（`advanceAll_fuelLeft_le` / `advanceAll_fuelLeft_le_cap`）。
- 確定済み（commit・予算切れ・trap・不正な結果・キャンセル）のターンは以後の要求で変わらない。よって commit は高々1回（`advanceAll_of_work_none`）。
- キャンセルは公開盤面を変えない（`cancel_publicSnapshot`）。
- 実行中は公開盤面が開始時のままで、継続は「ここまで与えた燃料での `lresume`」と一致する（`advanceAll_inv`）。
- 確定した分割実行の公開盤面と状態は、全予算を一度に与えた場合と同じ（`advanceAll_settled_eq_oneShot`）。公開盤面は常に開始時か一括実行時のどちらか（`advanceAll_publicSnapshot`）。

`Session`（スレッド13の11番 kokuren-dot の契約(3)）は最大スタックと環境を `begin` で固定して保持し、`Session.advance` は要求量だけを受け取る。どの要求列の後も最大スタックと環境は開始時のまま（`Session.params_fixed`）で、確定した分割実行は同じ固定値での一括実行と公開盤面・状態が一致する（`Session.settled_eq_oneShot`）。

会計は保守的で、完了したフレームは与えた燃料を全額消費したとみなす。そのため残り予算は分割の仕方で変わりうる（再現比較には使わない）。ネイティブABI・複数セッション・並行呼び出し・ハンドルの同一性・実時間は対象外。

### ループVMの拒否理由と不足燃料（`src/AxiomVM/Diagnose.lean`、スレッド11の47番への応答）

拒否を「ダメ」だけでなく、理由と場所、足りない量つきで返す。返す内容が正しいことも証明した（誤った反例を返さない）。既存の定義は変えていない。

- `lcompileE`: `lcompile` と同じ判定で、拒否したときは理由（`CompileReason`、コード1〜6）と、根から拒否した部分式までの子の番号列 `path` を返す。`lcompileE_toOption` により、成功は `lcompile` の成功と同じコード、エラーは `lcompile` が拒否するときちょうどに限る（`lcompileE_ok_iff` / `lcompileE_error_iff`）。
- `fuelReport`: コンパイル済みプログラムに与えた燃料が足りないとき、与えた量と必要量 `lcost` を返す。`fuelReport_some`: 与えた量では完了せず、必要量では完了し、必要量未満ではどれも完了しない。`fuelReport_none`: 報告なしなら与えた量で完了し、余りは `与えた量 - lcost`。
- 理由コードと名前は単射で、`ofCode` は `code` の逆。JSON 表現（`CompileError.toJson` / `FuelReport.toJson`）。
- 位置の健全性（調査(29)の第2段）: `atPath e p` は経路 `p` にある節点の構成子と一階型かどうかを返す。`lcompileE_error_explained`: どの拒否でも、経路の節点は理由が名指す形をしている。`higher_order_var` / `unbound_var` は高階／一階の変数、`lam_value` は `lam`、`app_call` は関数適用、`higher_order_loop` は高階型の `repeat` でその子1が `lam`、`loop_step_not_lam` は `repeat` の子1で `lam` でないもの。`lcompileE_error_path_le`: 経路の長さは構文木の高さ以下（47番の論点7、診断の大きさの上限）。
- どの変数か（`src/AxiomVM/DiagnoseSlots.lean`、反証U-1）: `unbound_var` の報告は理由と経路だけを持つが、入力式と最初のスロット表を併せれば変数は決まる。`varSlotsAt e ρ path` は `lcompileE` と同じ規則でスロット表を更新しながら経路をたどり、変数の de Bruijn 番号とその場のスロット表を返す。`lcompileE_unbound_slot`: `unbound_var` で拒否したとき、`varSlotsAt` は `some (i, ρ')` を返し `ρ'.length ≤ i`（その場のスロット表が実際に短い）。U-1 の2例（同じ報告 `⟨unbound_var, []⟩`）は番号 0 と 1 で区別される（テスト）。報告形式は変えていない。未主張: そこにスロットを足せばプログラム全体が通ること（報告されるのは検査順で最初の拒否だけ）。

対象外: 型検査器（レーン1）の拒否理由、スタックの必要量（`ldepth` は十分性のみで最小性が未証明なので「必要量」とは言えない）、反例の最小化、`lcost` の計算コスト（プログラムの評価と同程度）。位置の健全性で言うのは節点の形までで、`unbound_var` でその位置のスロット表が実際に短いこと、報告された節点を直せば通ること（検査順で最初の拒否だけを返すので、後ろの子にも拒否がありうる）は主張しない。

### 燃料切れのループ位置と停止理由の統一番号（`src/AxiomVM/FuelLoop.lean`、スレッド11の63番の方針5と93番の項目3）

- `lresumeM`: `lresume` と同じ実行で、最後に始めたループの反復（本体と、その後に残る反復数）を一緒に返す。`lresumeM_fst`: 結果部分は `lresume` と完全に一致する（記録は何も変えない）。
- `lloops code`: プログラムのループ本体を前順にすべて並べた表（入れ子の本体も含む）。`lresumeM_mark_mem`: 印なしで始めた実行が報告する本体は必ずこの表にある。`loopIndex_spec` / `runStop_fuel_loop`: 報告の `loop.index` は表の位置で、その位置の本体が実際に報告された本体。つまり位置は実行時の状態ではなく、プログラムの静的な番号。
- `StopClass`: コンパイル拒否 101〜106、トラップ 201〜206、燃料切れ 300、入力の範囲外 401 を一つの番号空間に置く。`StopClass.code_injective`: 番号が同じなら分類も同じ（復号 `ofCode` の往復から）。`fuel_code_ne_input_code` が93番の要求の一般形。既存の JSON はもともと `kind` で区別できるので、これは数値だけで区別したいホスト向けの追加で、訂正ではない。
- `inputStop v`: 送る値だけから決まる拒否（`sendWireInputReject` の写し）。`inputStop_sendWire`: 報告が出るとき、どのカーネル状態でも `sendWire` は拒否する。共有状態の理由は持たない。
- 例（`tests/FuelLoop.lean`）: `repeat 5 (fun x => x + 3) 0` に燃料20で `{"kind":"fuel_short","code":300,"loop":{"index":0,"left":2}}`、32で `left` 0、33で完了。`.nat (2^64)` の送信は `{"kind":"input_rejected","code":401,"reason":"out_of_range"}`。入れ子では外側が0番、内側が1番。

未主張・限界: 報告は「最後に始めた反復」で、今まだ動いているいちばん内側のループとは限らない（テスト: 入れ子で燃料18のとき内側は終わって外側の3命令だけが残るが、印は内側のまま）。外側を含むループの積み重ねは報告しない。本体が同じ二つのループは先の番号になる。`lloops` の順がソースの `repeat` 節点の順と一致することは未証明。カーネルの `tick` への配線（`execPartial` が使う `lexec` 側）はしていない。

### 結果通知の重複と衝突の受信側モデル（`proofs/AxiomProofs/NotifyDedup.lean`、スレッド13の21・22番のレビュー、スレッド11の93番の項目5）

ホスト・配送・ハッシュ関数・並行性はモデル化していない。受信側の判定規則だけを扱う。

- `receive` / `runKeyed`: 21番の設計（鍵 `(sessionId, turnId)`、値は確定結果のダイジェスト）。同じ鍵・同じダイジェストは重複、同じ鍵・違うダイジェストは衝突で記録を変えない（`receive_conflict_keeps`）。`runKeyed_accepted_nodup`: どんな通知列でも、同じ鍵を2回受理しない。
- `runDigestKeyed`: ダイジェストを鍵に含める比較モデル。`digestKeyed_accepts_conflict`: 同じ手の違う結果を2件目として受理する（21番の比較結果を定理にした）。
- `duplicate_same_result`: 「重複」判定が同じ結果を意味するのは、ダイジェストが結果に対して単射のときだけ。`collision_hides_conflict`: 単射でなければ、本当の衝突が黙って重複扱いになる。暗号学的ハッシュの衝突困難性は計算量の仮定で、Lean では証明できない。
- `receiveSeq` / `runSeq`: セッションごとに最後の手番号とダイジェストだけを持つ変種。確定時の手番号は直前の番号に1を足したもの（`TurnModel.advance`）なので、新しい結果には `turn = last + 1` を求められる。記録はセッション数に比例し、保持期間が要らず、古い手（`stale`）と飛ばした手（`gap`）も区別できる。`runSeq_accepted_nodup`: 同じ（セッション, 手番号）を2回受理しない。
- `receiveSeqFrom` / `runSeqFrom`（`proofs/AxiomProofs/NotifyFrom.lean`、レーン3第20回 R20-3）: `receiveSeq` は初回の手を番号を問わず受理するので、手5から始まったセッションでは0〜4がずっと `stale` になり、飛ばした先頭部分が `gap` として出ない。`receiveSeqFrom start` はセッション `s` の初回の手を `start s` に固定し、新しいセッションでは `start s` だけを受理、それより前は `stale`、後は `gap` を返す。初回受理の後は `receiveSeq` と同じで、`receiveSeq` 自体は変えていない。開始番号を定数0ではなくセッションの関数にしたのは、TurnModel の手番号がホストの選ぶスナップショット `p` から始まり、確定する手は `p.turn + 1` だから（`src/AxiomVM/Turn.lean` の `settle`）。`runSeqFrom_nodup`: 同じ（セッション, 手番号）を2回受理しない。`runSeqFrom_ge_start`: 受理した手はそのセッションの開始番号以上。`runSeqFrom_prefix`: ある手を受理していれば、そのセッションの開始番号からその手までをすべて受理している（飛ばした先頭部分は残らない）。未主張: セッションを開くときに開始番号を記録して受信側に渡すのはホストの義務で、モデル外。

未主張: 同じ盤面から二つのセッションを始めた場合（分岐）、どちらの受信器も両方を受理する。鍵のセッションIDが盤面の系列ごとに一意であることは、ホスト側の義務として残る。`TurnModel` の確定と通知発行が同じ原子操作であることはモデル外。

## 未検証・未実装（正直な列挙）

- `lam` / `app` のコンパイル（クロージャ）: 未実装。`repeat` はレーン5の `AxiomVM.Loop` でのみ対応（字面の `lam`、一階の累積値）
- ジャンプ命令: `src/AxiomVM/Branch.lean` に並置実装・証明済み（上記レーン5節）。ただし
  `compile` と Kernel は `select` 方式のまま（移行は承認待ち）。ループ命令: `AxiomVM.Loop` に並置実装・証明済み
- コンパクトな二進符号化（LEB128 等）・バイト詰め・ファイル形式: 未実装
  （現状は単進即値のビット列 v0 のみ。大きな即値に不適であることは上記の通り）
- スタック以外のメモリ（ヒープ）上限: 未実装
- Capability・権限モデル: 未実装（M3。信頼境界の変更提案は
  クエストスレッドで人間の承認を待つ）
- スケジューラ／IPC: 未実装（M3）
- QEMU RISC-V ベアメタル起動: 未実装（M4）
- 環境に矢印型値を含む場合: 未対応
- スタック予算 `stackDepth` の最小性: 未証明（十分性のみ証明済み）
- 値依存の資源上限（`repeat` の動的回数に対する予算式）: `AxiomVM.Loop` の `lcost` で十分性と最小性を証明済み（`evalSteps` との対応は未証明）
- 深さキャッシュ候補の `execPartial`（tick/中断経路）・カーネルキューへの移行と入口の切替え: 未実施・未決定（正式入口の変更は保留。移行比較はレーン5、実測の再現はレーン6）

## インターフェース固定と未確定事項

- 固定: 意味保存の基準は `AxiomLang.Expr.eval`。VM 側はこの意味論に
  合わせ、証明を通すために言語側・VM 側どちらの仕様も弱めない。
- 未確定: レーン1の言語意味論のうち今後変わりうる部分
  （効果・Capability の導入形、`repeat` の扱いの拡張等）は未確定。
  確定したら本書と `compile` の対応範囲を追随させる。
- 未確定: 燃料・スタック上限の具体的な既定値（予算関数自体は第二スライスで
  確定）、コンパクト符号化形式（v0 のインターフェース定理を保つ置換）、ヒープ上限の
  モデル。これらは M2 後続スライスで決める。

## 参照点

以下は主張の根拠ではなく、設計上の参照点として挙げるのみである。

- WebAssembly 仕様: https://webassembly.github.io/spec/core/
- seL4: https://sel4.systems/
