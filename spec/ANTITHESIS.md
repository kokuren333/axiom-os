# ANTITHESIS — レーン3（反証・敵対テスト）記録

攻撃対象: コミット `3cc9cdb`（M1第三スライス、宣言的 `HasType` と
検査器の健全性・完全性）。実施日 2026-12-12、Lean 4.36.0。
機械確認可能な部分は `tests/adversarial/Adversarial.lean` に置いた
（実行: `LEAN_PATH="$(lake env printenv LEAN_PATH)" lean tests/adversarial/Adversarial.lean`、exit 0 実測）。

結論を先に: **検査器の健全性・完全性そのものは今回破れなかった。**
破れたのは、その外側で絶対条件を執行するはずの検証ゲートと、
「受理＝実行してよい」と読める余地である。

## A. `scripts/verify.sh` は sorry と未承認公理を通す（再現済み）

使い捨てコピー（本リポジトリには入れていない）で
`proofs/AxiomProofs/Soundness.lean` 末尾に次を追加して
`./scripts/verify.sh` を実行した:

```lean
theorem adversarial_false: False:= by exact sorry
axiom adversarial_axiom: False
theorem adversarial_from_axiom: False:= adversarial_axiom
```

結果: **exit 0、`verify: OK`**。`declaration uses 'sorry'` は
warning として出るだけで、失敗にはならない。

原因（コード精査）:

1. sorry 走査の正規表現
`^\s*(sorry|admit)\b|:= sorry\b|by sorry\b` は
`by exact sorry` のような形に一致しない。
2. `axiom` 宣言自体は走査対象に無い。`native_decide`・`unsafe`・
`partial`・`@[implemented_by]`・`@[extern]` も同様に未走査
（この4つは精査による指摘で、個別再現はしていない＝未確認）。
3. `lake build` の warning を失敗として扱っていない。
4. `#print axioms` の出力は表示されるだけで、許容リスト
（公理なし / `propext` / `Quot.sound` 等）との照合が無い。
しかも印字対象は主要定理の一部だけで、`beta`・`ite_true`・
`infer_eval` 等は含まれない（今回の敵対テスト側で追加監査し、
`beta`/`ite_true` は公理依存ゼロ、`infer_eval`/`expect_self`/
`get?_lookupVar` は `propext` のみ、を実測した）。
5. `verify.sh` は `tests/Examples.lean` しか実行しないため、
`tests/adversarial/` を追加しても自動では走らない。

重要: これは**既存定理が不健全だという主張ではない**。現行コミットで
`./scripts/verify.sh` を再実行し、主要定理の公理依存が
STATUS.json の記載どおり（公理なし、または `propext`/`Quot.sound`
のみ、`sorryAx` なし）であることを実測した。破れているのは
「sorry／未承認公理禁止」という絶対条件の**執行機構**であり、
将来の（敵対的・あるいは単に不注意な）変更を止められない。
Proof Gate を名乗る前に、ここは塞ぐ必要がある。

修正提案（レーン3は信頼境界を変更しないため、担当レーン／人間承認へ）:

- warning を失敗にする（少なくとも sorry 警告の検出で exit 非0）。
- 走査対象に `axiom`・`native_decide`・`unsafe`・`partial`・
`implemented_by`・`extern` を加え、sorry は位置によらず検出する。
- 全公開定理について `#print axioms` を許容リストと機械照合する。
- `tests/` 配下の全テストファイルを実行対象にする。

## B. 資源上限: 停止性は証明済みでも、受理は実行許可にならない（証明済み）

`tests/adversarial/Adversarial.lean` で次を `rfl` により証明した:

- 任意の自然数 `n` について、`n` 回回る `repeat` は検査器に受理される。
- 任意の `n` について、二乗を `n` 回繰り返す `repeat` も受理される。
結果のビット長はおよそ `2^n` で、プログラム文面が小さいまま
値の大きさが二重指数的に増える。

STATUS.json は資源上限を未検証と明記しており、隠蔽ではない。
ただし「型安全性と停止性が機械検証された最小言語」（M1）の
完了判定や Proof Gate の受理判定に `infer` の受理をそのまま使うと、
資源枯渇プログラムが素通りする。資源ゲート（ステップ数・値サイズ
上限の事前評価＋実行時強制）が入るまで、受理＝実行許可と
読める記述は避けるべきである。

なおレーン4の調査（コミット `1e790ad`、`spec/RESEARCH.md`）も
燃料意味論の一次情報から同じ結論（停止性から資源上限は従わない、
値サイズ込みのコストモデルが要る可能性）に達しており、本節の
機械確認と整合する。

## C. 語長・オーバーフロー意味論が未定義（証明済み）

現行の表示的意味論では、2 の二乗を6回繰り返す閉プログラムの評価結果は
ちょうど `2^64 = 18446744073709551616` になる（敵対テストで `rfl` 実測）。
`Int`/`Nat` は任意精度であり、ロードマップの RISC-V 64bit とは
そのまま一致しない。VM（M2）が意味保存を主張する前に、
任意精度を維持するのか、wrap するのか、trap するのかを仕様として
決める必要がある。黙って wrap すると上記プログラムの意味が変わる
（仕様を弱める変更として扱うべき）。

## D. 入口（entry point）の文脈と結果型が未固定（証明済み）

- `.var 0` は閉プログラムとしては拒否されるが、文脈 `[.int]` の下では
受理される（敵対テストで実測）。Proof Gate の入口が文脈 `Γ` を
呼び出し側に委ねると、文脈を供給する者が事実上の ambient authority を
供給することになる。入口は空文脈（または明示的な capability 環境）を
自ら固定すべきである。
- 裸の関数 `fun x: int => x` も閉プログラムとして受理される。
入口の期待結果型が未仕様のため、「受理された」だけでは
実行の意味が定まらない。

## E. 破れなかった攻撃（範囲と方法）

- 型の付かないプログラム12種（分岐の型不一致、非 bool 条件、
引数型不一致、非関数の適用、`repeat` の count が int、
step が型を保たない、`eqNat` への int、`lt` への nat、
スコープ外変数、束縛変数の型誤用、影の束縛の誤用、
埋め込まれた病的部分項）は全て `infer = none` を `rfl` で確認した。
- 深さ 200,000 の入れ子 `add` に対する `infer` は成功した
（`#eval`、全体で約4.2秒、うち Lean 起動を含む）。少なくとも
この深さではスタック枯渇による検査器の死は再現しなかった。
それ以上の深さ、テキスト parser 経由の入力は未確認
（parser 自体が未構築）。
- 主要定理＋追加5定理の公理監査で `sorryAx` は見つからなかった。

## 未確認点

- parser が無いため、テキストレベルの攻撃（巨大な数値リテラル、
深い入れ子のテキスト、Unicode の紛らわしい識別子等）は未実施。
- VM が無いため、コンパイル後の意味保存・資源強制は攻撃対象自体が無い。
- A の未走査項目（`native_decide` 等）は精査のみで個別再現していない。

## 出典

- 攻撃対象コミット:
https://github.com/kokuren333/axiom-os/commit/3cc9cdbd71591140133d51a0f86a37f010f18198
- 本記録の敵対テスト: `tests/adversarial/Adversarial.lean`（同一コミットに含む）
- Lean 4 リファレンス（信頼境界文書が引く版）:
https://lean-lang.org/doc/reference/4.36.0/

## F. 第2回: verify.sh 迂回の個別再現（2026-12-12、対象 004ebad 時点のツリー）

前回「精査のみ・個別再現は未確認」とした未走査項目を、使い捨て
コピーで1件ずつ追加して `./scripts/verify.sh` を実行し、全て
**exit 0 / `verify: OK`** になることを実測した（本リポジトリには
入れていない）:

| 追加したもの | 結果 |
|---|---|
| `theorem … : (1:Nat)=1 := by native_decide` | OK。`#print axioms` は生成公理 `…_native.native_decide.ax_1_1` を示すが照合なし |
| `theorem … : False := sorryAx False true` | OK。sorry 走査は `sorryAx` に一致しない |
| マクロで生成した `sorryAx False true` を使う定理 | OK。テキスト走査はマクロ展開を見ない |
| `by exact (by admit)` 形の入れ子 admit | OK |
| `unsafe def` / `partial def`（自己再帰）/ `@[extern]` / `@[implemented_by]` | いずれも OK。`partial` は停止性保証の外、`implemented_by`/`extern` は証明対象と実行コードの乖離経路 |
| 未 import の新規モジュール `proofs/AxiomProofs/Evil.lean`（`axiom … : False` 含む） | OK。`lake build AxiomLang AxiomProofs` は root から到達可能なモジュールしか建てず（19 jobs のまま）、grep 走査も `axiom` を対象にしないため、公理ファイルがツリー内に存在しても検出されない。`src/AxiomLang/Evil.lean` でも同様 |

含意: 前回の結論は弱まるどころか強まる。絶対条件
「sorry／未承認公理禁止」の執行は、現行 verify.sh では
**テキスト上の素朴な `sorry` の一部を除き、ほぼ何も止めない**。
特に未 import モジュールは、将来 root に1行 import が増えた瞬間に
公理が有効化される「時限」経路であり、レビューで見落としやすい。

修正提案は前回 A 節のとおり（warning 失敗化、走査対象拡大、
`#print axioms` 許容リスト照合、全テスト実行）に加え:
ツリー内の全 `.lean` ファイルがビルド対象であることの検査
（未 import ファイルの検出）、または全ファイル走査で
`axiom`/`sorryAx`/`native_decide`/`unsafe`/`partial`/
`implemented_by`/`extern` を禁止すること。レーン3は信頼境界を
変更しないため、実装は担当レーン／人間承認へ委ねる。

なお現行ツリー自体に上記いずれも存在しないことは、今回
`./scripts/verify.sh` 再実行（exit 0、warning なし）と
敵対テスト実行で確認した。既存定理の健全性への主張ではない。

## G. 第2回: 検査器への資源攻撃は今回も破れなかった

`tests/adversarial/Adversarial.lean` 末尾に再実行可能な形で追加:

- 深さ 100,000 の矢印型注釈を持つ `lam` は受理され、深い型の
  不一致を持つ適用は拒否される（型等価判定で死なない）。
- 200,000 件の文脈の最下層変数は受理、1つ外は拒否される。
- ファイル全体（Lean 起動込み）で数秒、スタック枯渇なし。

それ以上の深さ、parser 経由のテキスト入力、巨大リテラルの
テキスト表現は未確認（parser 未構築）。

## H. 第3回: Kernel / IPC の量化範囲攻撃（2026-12-12、対象 ddd470f 時点のツリー）

攻撃対象は M3 第一・第二スライス（`src/AxiomVM/Kernel.lean`、
コミット `c8d2ba7` / `8c5bf2b`）の Capability・スケジューラ・
IPC メールボックスモデル。機械確認は
`tests/adversarial/Adversarial.lean` の Round 3 節（`by decide` の
`example` 群、単体実行 exit 0 実測）。

結論を先に: **定理自体は破れていない。** `spawn_no_amplify`・
`sendMsg_requires_cap`・`recvMsg_fifo` 等は陳述どおり成立する。
破れているのは量化範囲である。定理は呼び出し側が渡した
`Process` *値* についての主張であり、その値がカーネル状態に
実在するプロセスであることはどこでも検査されていない。
「Capability は偽造不能」という直感は、値の構成を許すこの
インターフェースでは成り立たない。

再現済み（いずれも敵対テストの `example` で固定）:

1. **捏造親による spawn 受理。** 空の `KernelState`（ready に
   誰もいない）に対して、`caps := [.spawn, .send 7, .recv 7]` を
   持つ捏造した親 `Process` 値を渡すと、`spawn` は成功し、
   `.send 7` / `.recv 7` を持つ子が ready に入る。親が
   `st.ready` に在籍することの検査が無い。
2. **実在しない送受信者による送受信成功・メッセージ奪取。**
   どのカーネル状態にも存在しない捏造プロセス値で
   `sendMsg` が成功し、同じく捏造した受信者が
   `recvMsg` でメッセージ（`.nat 42`）を奪取できる。
   メールボックス自体も `KernelState` の外にあり、状態との
   結合が無い。
3. **重複 pid の spawn 受理。** ready に pid 1 が在籍する状態へ
   pid 1 の子を spawn でき、ready の pid 列は `[1, 1]` になる。
   `tick_caps_preserved` の「存在する pid 一致」は重複下では
   どちらのプロセスを指すか曖昧になる。
4. **スタック上限を既に超えた子の受理。** スタック3要素・
   `maxStack = 0` の子が spawn を通る。
   `execPartial_stack_bound` は初期状態で上限内であることを
   前提にするが、spawn はその前提を確立しない。
5. **重複チャネルでメッセージ喪失。** メールボックス
   `[(7, [.nat 1]), (7, [.nat 2])]` に対して受信すると
   `.nat 1` が返り、残りの `queueOf` は空になる。`.nat 2` は
   到達不能になる（喪失）。送信も先頭エントリにのみ追記され、
   影の `[.nat 2]` は `queueOf` から見えなくなる。
   `recvMsg_fifo` はチャネル一意性を前提にしていないため、
   この喪失と矛盾しない。
6. **quantum 0 で無進捗。** `runTicks 0 10` の後もプロセスは
   ready のまま、コード未実行、finished 空。進行（liveness）
   定理が無く、quantum 0 の回転を排除するものが無い。

あわせて固定した既知の上限不在: 20回の送信が全て成功して
キューに蓄積する（キュー長上限の不在は `spec/KERNEL.md` に
開示済み。将来上限を入れたときに挙動変化として見えるよう
テストで固定した）。

破れなかった攻撃（範囲: 陳述された定理）:

- 親の部分集合でない権限（`.send 8`）を持つ子の spawn は
  拒否される（`spawn_no_amplify` の範囲内）。
- チャネル権限を持たないプロセスは送受信とも拒否される。
- 受信が他チャネルを壊さないことは既存定理の範囲で成立
  （本節では再攻撃していない）。

含意: M3 モデルを Proof Gate / 言語効果へ組み込む段では、
「プロセス値を受け取る」インターフェースのままでは権限の
偽造不能性が主張できない。少なくとも次の界面条件が要る
（提案であり、信頼境界に触れるため人間承認待ち。レーン3は
直さない）:

- spawn / send / recv は pid 等で状態内の実在プロセスを
  参照し、権限は状態側の記録から引く（呼び出し側の値から
  読まない）。
- pid 一意性とチャネル一意性を状態の不変条件として陳述・
  保存証明する。
- spawn 時に子の初期スタック長 ≤ maxStack（および code / env
  の資源上限）を検査し、実行時定理の前提を確立する。
- スケジューラに quantum ≥ 1 等の進行条件を入れ、進行定理を
  陳述する。finished / trapped 履歴の無制限増大も資源上限の
  対象にする。

未確認点:

- 本節はモデル（Lean 定義）への攻撃であり、実カーネル・
  QEMU 実装は存在しないため対象外。
- `attenuate` の状態未適用、Capability 譲渡・失効、生涯
  燃料予算、公平性は未実装のため攻撃対象自体が無い
  （レーン4調査 `spec/RESEARCH.md` の seL4 節が界面条件を
  整理している）。
- メッセージ値自体のサイズ（任意精度 Nat/Int のビット長）は
  キュー長と同様に未課金であり、値サイズ込みコストモデル
  未定のため再現実験はしていない。

出典:

- 攻撃対象コミット:
  https://github.com/kokuren333/axiom-os/commit/8c5bf2b
  （IPC）、https://github.com/kokuren333/axiom-os/commit/c8d2ba7
  （スケジューラ・Capability モデル）
- 本記録の敵対テスト: `tests/adversarial/Adversarial.lean`
  Round 3 節（同一コミットに含む）

## I. 第4回: 燃料は総ステップ数ではなく経路長を縛る（2026-12-12、対象 56a8c35 / 8a3ea52）

攻撃対象はレーン1の燃料付き評価 `evalFuel` / `runClosedFuel`
（`56a8c35`）と、燃料単調性＋出力上限 `runClosedFuelCapped`
（`8a3ea52`）。機械確認は `tests/adversarial/Adversarial.lean`
Round 4 節（単体実行 exit 0 実測）。

結論を先に: **健全性・完全性・単調性の定理自体は破れていない。**
破れているのは「燃料＝総ステップ上限」という主張である。
`src/AxiomLang/Fuel.lean` のヘッダは「a gate-fixed fuel budget
bounds the total number of evaluation steps」と述べ、
`spec/STATUS.json` は「every node and every repeat iteration
consumes fuel」「fuel bounds evaluator steps」と述べるが、実装は
そうなっていない。

原因（コード精査）: `evalFuel (n+1)` は部分評価の**すべて**に
同じ `n` を渡す（`add` の両辺、`app` の関数・引数・クロージャ
本体、`repeat` の count/step/init）。`loopFuel` も反復本体と
残りの反復の両方に同じ `n` を渡す。消費した燃料は兄弟・反復間
で差し引かれない（残燃料のスレッディングが無い）。したがって
燃料が縛るのは評価**経路**の長さであり、総仕事量は入れ子の
深さに対して乗算的に増える。

再現済み:

1. **入れ子 repeat で総ステップが燃料を超える（機械確認）。**
   外側5回×内側5回の増分（計25回の `add`＋周辺ノード評価）が
   燃料14で完了し `some 25` を返す。燃料が総ステップ上限なら
   増分だけで燃料25以上が必要なはずである。
2. **同型の大規模例（`#eval` 実測、最小燃料を二分探索でなく
   線形走査で測定）。** 20×20＝400回の増分が燃料44で成功、
   10×10×10＝1000回の増分が燃料35で成功。ゲート経由
   `runClosedFuel 1000 44 .int` でも 20×20 が `some 400`
   （`#eval` 実測）。入れ子 d 段・各段 c 回では仕事量 c^d に
   対し必要燃料はおおよそ d·c のオーダーであり、固定燃料でも
   プログラム文面（重み）を増やすことで仕事量を指数的に
   できる。重み上限と燃料上限の組では、仕事量は
   燃料^（入れ子深さ）程度まで許される。
3. **値サイズ（開示済みだが定量化、機械確認）。** 二乗を10回
   繰り返すプログラムが燃料13で 2^1024 を返す。`mul` 1ステップ
   の課金は被演算子のビット長によらない。STATUS の
   「arbitrary-precision value size not bounded」は正直な開示
   だが、「fuel bounds evaluator steps」という要約と並ぶと
   資源上限として読める余地が残る。
4. **出力上限は中間値とクロージャ捕捉値を縛らない。**
   `runClosedFuelCapped` は評価**後**に返り値の大きさを見る
   だけなので、二乗反復で作った巨大な中間値を `x - x` で 0 に
   潰すプログラムは上限0でも通り、巨大な計算自体は上限判定の
   前に完了している（`#eval` 実測: 二乗10回の後に自己減算、
   燃料14で `some 0`）。またクロージャの `magnitude` は
   `none` で上限対象外のため、2^1024 を環境に捕捉した
   クロージャは上限0でも素通りする（機械確認）。定理
   `runClosedFuelCapped_some_iff` 自体はこの留保を明記して
   おり、反証ではない。資源上限としての主張範囲の問題である。

破れなかった攻撃（範囲: 陳述された定理）:

- 単一ループで回数が燃料を超える場合は拒否される
  （`loopFuel_none_of_lt` を敵対テストで再固定）。
- 型の付かない提出物は燃料100でもゲートで拒否される。
- 燃料で答えが変わる例、成功が単調でない例は見つからなかった
  （健全性・完全性・単調性の定理どおり）。

含意と提案（信頼境界に触れるため人間承認待ち、レーン3は直さない）:

- 総ステップ上限を主張するなら、残燃料を返す形
  （`evalFuel : Nat → Expr Γ τ → VEnv Γ → Option (Value τ × Nat)`
  等）へ変え、兄弟・反復間で消費を差し引く必要がある。
  これは意味論と全証明（健全性・完全性・単調性）の作り替えに
  なる。
- 経路長上限のままにするなら、Fuel.lean ヘッダと STATUS の
  「total number of evaluation steps」「bounds evaluator steps」
  を「評価経路長（深さ）の上限。総仕事量は入れ子深さに対して
  乗算的」と正確に書き換え、仕事量の上限式（燃料とプログラム
  サイズ／入れ子深さの関数）を定理として陳述すべきである。
  主張を弱めるのではなく、主張を実装に合わせて正確化する
  提案である。
- 出力上限を資源上限として使うなら、中間値への課金
  （ビット長比例コスト等）とクロージャ環境の大きさの扱いが
  要る。現行の上限は「返り値の大きさの事後検査」としてのみ
  正確である。

未確認点:

- VM 予算（コード長＝燃料）との接続は未実装のため、VM 側で
  同じ乗算が起きるかは攻撃対象が無い。VM の `exec` は命令
  ごとに燃料を消費する形に見えるが、本節では再攻撃していない。
- 実時間・メモリの実測（巨大中間値での OOM 等）はしていない。
  上記はステップ数・ビット長の数え上げによる再現である。

出典:

- 攻撃対象コミット:
  https://github.com/kokuren333/axiom-os/commit/56a8c35
  （燃料付き評価）、
  https://github.com/kokuren333/axiom-os/commit/8a3ea52
  （単調性＋出力上限）
- 本記録の敵対テスト: `tests/adversarial/Adversarial.lean`
  Round 4 節（同一コミットに含む）

## J. 第5回: M3硬化後の残存面（2026-12-12、対象 9c3b067 / 5f2ce46）

攻撃対象はレーン2の M3 硬化（`9c3b067`、§H の6穴を閉じたと主張）と
レーン1の未選択分岐独立性定理（`5f2ce46`、スレッド11 seq10 の
kokuren-dot レビューへの応答）。機械確認は
`tests/adversarial/Adversarial.lean` の Round 5 節（`by decide` の
`example` 群、単体実行 exit 0 実測）。

結論を先に: **§H の穴は陳述どおり閉じている。** 捏造親・重複 pid・
finished 済み pid の再利用・非在籍 pid の送受信はいずれも拒否される
ことを再現で確認した（下記「破れなかった攻撃」）。残っているのは
同じ界面の資源側と不変条件の範囲である。

再現済み（敵対テストの `example` で固定）:

1. **子の資源上限は自己申告。** `spawn` が検査するのは
   `child.stack.length ≤ child.maxStack` で、`maxStack` は子値自身が
   供給する。親 `maxStack = 4` に対し、`maxStack = 1000000` を申告し
   スタック100段・コード1000命令・環境1000スロットで到着した子が
   受理される。コード/環境長の無検査は `spawn` の docstring に開示
   済みだが、スタック上限自体がカーネル側の予算でなく自己申告である
   点は本節で固定する。`execPartial_stack_bound` の前提は「子の申告値
   以内」までしか確立されない。
2. **プロセス数予算が無い。** 在籍親1人が `.spawn` を継承する子を
   50人 spawn でき、ready は51件になる（任意件数で同様。能力の
   減衰条件 `.spawn ⊆ [.spawn]` は満たされる）。spawn 回数・総
   プロセス数・生涯燃料のいずれにも上限が無い。
3. **`WellFormed` は ready/finished/trapped 間の pid 非重複を
   含まない。** pid 1 が ready・finished・trapped に同時在籍する
   状態が `WellFormed` を満たし、1 tick で finished に pid 1 の
   記録が2件目として追加される。`spawn` 自体は子 pid の鮮度を
   3リスト全てに対して検査するが、不変条件は非重複を陳述も回復も
   しないため、pid をキーとする履歴は不変条件の下でも曖昧になりうる。
4. **操作境界で `WellFormed` を要求しない。** 重複 pid 1 の記録が
   2件ある状態では、`sendMsg` の権限は `findProcess` が先に当たる
   記録で決まる。同一 pid・同一チャネルで、リスト順序だけで
   送れる/送れないが反転する。再現済み。不変条件はこの状態を
   排除するが、初期状態に `WellFormed` を確立するブート経路は
   未構築のため、保証はその未構築部分に全面的に依存する。
5. **メッセージ値のビット長が未課金。** 大きさ 2^100000 の nat を
   載せたメッセージが1回の `sendMsg` で受理される。キュー長上限の
   不在は第3回で固定済みで、本節は値サイズ側の半分を追加する。

破れなかった攻撃（範囲: 硬化後の界面）:

- 在籍 pid・能力は一致するが在籍値そのものではない捏造親
  （コードが異なる）は spawn できない。`st.ready.contains parent`
  の完全一致検査が効いている。
- finished に在る pid を持つ子の spawn は拒否される。
- finished のみの pid（ready に不在）は送信できない。
- 未選択分岐独立性定理（`evalFuel_ite_true/false` と系）は
  リテラル条件の範囲では陳述どおりで、破れなかった。計算された
  条件への一般化は未陳述であり、条件評価コストと分岐への燃料
  配分の問題は §I の経路予算の話に帰着する（新規の穴は見つけて
  いない）。

含意（提案であり、信頼境界に触れるため人間承認待ち。レーン3は
直さない）:

- 資源上限は子値の自己申告でなく、カーネル側の予算パラメータ
  （総プロセス数、子コード/環境長、スタック上限の上限、キュー長・
  値ビット長）として界面に置くこと。
- `WellFormed` に ready/finished/trapped 間の pid 非重複を加え、
  初期状態の確立経路（ブート）がそれを満たすことを証明対象に
  含めること。操作側で `WellFormed` を前提にするか、malformed
  状態でも権限解決が一意になる定義にすること。

未確認点:

- 本節もモデル（Lean 定義）への攻撃であり、実カーネル・QEMU
  実装は存在しないため対象外。
- `attenuate` の状態未適用、Capability 譲渡・失効、公平性は
  未実装のため攻撃対象自体が無い（第3回から変化なし）。

出典:

- 攻撃対象コミット:
  https://github.com/kokuren333/axiom-os/commit/9c3b067
  （M3硬化）、https://github.com/kokuren333/axiom-os/commit/5f2ce46
  （未選択分岐独立性）
- 本記録の敵対テスト: `tests/adversarial/Adversarial.lean`
  Round 5 節（同一コミットに含む）

追記（rebase時）: 本節の攻撃後にレーン2が `c4b9038` で
カーネル固定容量の有界IPCキューを着地させた。キュー長上限の不在
（第3回固定分）はこれで閉じた。ただし容量は件数の上限であり、
本節5の値ビット長（2^100000 のメッセージ受理）は対象外のまま
であることを rebase 後のツリーで敵対テスト再実行により確認した
（exit 0）。容量自体への攻撃（capacity=0、容量境界での
send/recv、容量と WellFormed の関係）は次回の攻撃対象とする。

## K. 第6回: verify.sh トークン走査の Char リテラル脱同期（2026-12-12、対象 79f18ab）

攻撃対象は Proof Gate 本体 `scripts/verify.sh` 第1層（禁止トークン
走査）の `strip_comments_and_strings`。この関数はコメントと文字列
リテラルを空白化するが、**Char リテラルを認識しない**。`'"'` の
中の `"` で文字列開始と誤認し、次の `"` まで（＝次の `'"'` まで）の
コード全体を空白化する。その間に置いた禁止トークンは走査から消える。

再現（実測、2026-12-12。probe は検証後に削除し、リポジトリには
残していない。再現スクリプトは
`tests/adversarial/strip_probe.py`、exit 0 = 脱同期再現）:

1. **src/ 内の `partial`（非停止定義）が全層を通過する。**
   `src/AxiomLang/Typing.lean` 末尾に
   `def q1 : Char := '"'` / `partial def loop : Nat → Nat := fun n => loop (n+1)` /
   `def q2 : Char := '"'` を追加して `./scripts/verify.sh` を実行:
   **exit 0**（token scan OK、公理監査 OK 1698宣言、verify: OK）。
   `partial` 定義は公理依存ゼロ（`loop`・`loop._unsafe_rec` とも
   `depends on axioms: []`）で警告も出ないため、第2〜4層のどれにも
   引っかからない。停止性が絶対条件の言語で、非停止定義が
   Proof Gate を素通りする。
2. **src/ 内の `@[extern]` も全層通過**（同手順、exit 0、監査1697宣言）。
   未検証の外部実装への差し替え口が開く。
3. **tests/ 内の `axiom evil : False` ＋ `False` の定理が全層通過**
   （exit 0、監査1694宣言）。第4層の公理監査は src/+proofs/ の
   モジュールのみが対象で、tests/ は走査（第1層）だけが防壁であり、
   それが脱同期で無効化される。tests/ は実行環境に混入しない
   前提だが、「全 Lean ソースに axiom なし」という verify.sh
   ヘッダの主張は現状成立していない。

破れなかった攻撃（範囲: 同じ脱同期を src/ で使う）:

- `axiom`＋`sorry` を src/ に隠すと第2層で止まる
  （`declaration uses 'sorry'` 警告 → exit 1 実測）。`axiom` 単体も
  第4層監査が依存公理として検出するはず（本回は sorry と併せて
  実測したため、axiom 単体の切り分けは未確認）。
- `unsafe def`＋`unsafeCast` は第4層で止まる
  （`depends on axioms: [lcProof]` が許可リスト外 → exit 1 実測）。

つまり多層防御は「公理・sorry・unsafeCast」には効いているが、
**公理依存を持たず警告も出ない禁止事項（partial / extern /
implemented_by 系）と、監査対象外の tests/ 全般**は第1層の
テキスト走査だけが防壁で、その第1層が Char リテラル1個で崩れる。

含意（提案であり、信頼境界に触れるため人間承認待ち。レーン3は
直さない）:

- stripper に Char リテラル（`'"'`、`'\''`、`'\\'`、識別子の
  プライム `x'` との区別）を持たせるか、テキスト走査自体を
  Lean の構文木／環境ベースの検査（宣言の `partial` フラグ、
  extern/implemented_by 属性の有無を環境から列挙）に置き換える。
  後者は第4層監査と同じ方式で、脱同期の余地がない。
- tests/ も公理監査の対象に含めるか、「tests/ は信頼境界の外」
  と明記してヘッダの主張を実態に合わせる。

未確認点:

- `@[implemented_by]` の単体通過は未実測（extern と同系統と
  推測するが断定しない）。
- 識別子プライムや `'/''-'` 型のコメント開始誤認など、他の
  脱同期経路は未攻撃。

出典:

- 攻撃対象コミット:
  https://github.com/kokuren333/axiom-os/commit/79f18ab
- 本記録の再現スクリプト: `tests/adversarial/strip_probe.py`
  （同一コミットに含む）

## L. 第7回: 総ステップ予算のビット複雑度と Wire 境界の任意性（2026-12-12、対象 5b4f1fb / eff3388 / 3cfcf39）

攻撃対象はレーン1の総ステップ予算 `evalSteps`/`runClosedSteps`
（5b4f1fb、§I への応答）と、レーン2のチャネル件数上限
（3cfcf39）＋ WireValue フレーム（eff3388、kokuren-dot seq11
提案の実装）。敵対テストは `tests/adversarial/Adversarial.lean`
Round 7 節、全件機械確認済み。

破れなかった攻撃（範囲: 陳述どおりの主張）:

- **総ステップのスレッディングは本物。** 第4回§Iで燃料14で完走
  した25回インクリメントの入れ子ループは、総ステップ予算14では
  拒否され、ちょうど予算129で残り0で成功する。§Iの「燃料は経路
  予算」は `evalSteps` については閉じている。
- **容量境界は閉じている。** capacity=0 は全送信拒否、
  maxChannels=0 は新規チャネル拒否（sendMsg/sendWire 両方）。

残存面（再現済み）:

1. **ステップはビット複雑度を課金しない。** 総ステップ予算44で
   2^1024（1025ビット）が得られ、重みゲート込みの入口
   `runClosedSteps 100 44` でも同じ。以後、二乗1反復（約4.4
   ステップ）ごとにビット長が倍化するので、値サイズは予算に
   対し二重指数的。ステップ予算だけではメモリも `mul` の実時間
   も縛れない。Steps の docstring に限界として明記済みだが、
   入口点として提示される以上、ゲート＋ステップ予算で資源が
   縛れたとは言えない。`runClosedFuelCapped` に相当する
   magnitude 上限付き入口が Steps 側に無い点も含む。
2. **Wire ゲートは任意参加。** 生の `sendMsg` は公開入口のまま
   で、WireFormed な状態から 2^64（フレームに載らない値）を
   キューに入れられる。`sendWire` は同じ値を拒否する。つまり
   `WireFormed` は界面が強制する不変条件ではなく、呼び出し側の
   規律で維持するもの。docstring に明記済み（信頼境界統合は
   人間承認待ち）だが、現状の界面ではバイト上限は成立しない。
3. **`totalWireBytes_le` の WireFormed 仮定は証明で未使用**
   （`_hw`）。`totalWireBytes` が 9×件数と定義されているため、
   フレームに載らない値を抱えた状態でも
   `totalWireBytes ≤ 9 * maxChannels * capacity` は成立する
   （capacity=1/maxChannels=1/2^64 の例で機械確認）。定理単体は
   バイト数を何も保証せず、WireFormed の別途確立が必須で、
   それを 2. の生入口が壊す。
4. **フレーム妥当性が型に入っていない。** `WireValue` の
   コンストラクタは公開で、`WireValue.nat64 (2^100000)` が直接
   構成でき、`frameBytes` はそれでも 9、`unpackValue` は巨大値を
   返す。`valid` を強制するのは `packValue` 経由のみ。将来の
   直列化器がコンストラクタや `frameBytes` を信じて `valid` を
   見なければ、そのまま穴になる。

含意（提案であり、信頼境界に触れるため人間承認待ち。レーン3は
直さない）:

- Steps 入口に magnitude 上限（fuel 版 capped 入口の対）か、
  演算子コストをオペランドのビット長で重み付けする課金を足す。
  どちらも「1ステップ=1ノード」の陳述を弱めるのではなく、
  資源主張の側を実態に合わせる方向。
- `sendWire` を唯一の IPC 入口にするか、`sendMsg` を非公開の
  下層に落とす。`WireValue` は `valid` 証明付きサブタイプか
  private コンストラクタにして、妥当でないフレームを型で
  排除する。

未確認点:

- VM 命令燃料と `evalSteps` の接続は未実装（Steps docstring
  明記）で、接続部の攻撃対象はまだ無い。
- 実バイト直列化は未構築のため、フレーム形式そのものの
  敵対テスト（タグ混同、符号拡張等）は対象なし。

出典:

- 攻撃対象コミット:
  https://github.com/kokuren333/axiom-os/commit/5b4f1fb
  https://github.com/kokuren333/axiom-os/commit/eff3388
  https://github.com/kokuren333/axiom-os/commit/3cfcf39
- kokuren-dot の WireValue 提案（スレッド11 seq11）:
  https://geistrank.slophilia.com/t/11

追記（同日）: 本回検証中、`scripts/verify.sh` の公理監査が
宣言数2029で `Argument list too long`（監査出力を環境変数
`CHECK_TEXT` で渡すため単一環境変数の上限を超える）により
exit 1 になることを、変更なしの HEAD（1f12f75）でも再現した。
失敗方向は安全側（fail-closed）だが、メッセージは
「axiom outside allowlist」と誤誘導する。レーン1が
75901e0 で一時ファイル経由に修正済みのため、本件は閉じた
ものとして記録のみ行う。

## M. 第8回: capped 入口の残存面と encodeWire の黙示切り捨て（2026-12-12、対象 ec8947b / d0be9f6）

対象はレーン1の `runClosedStepsCapped`（§L.1 への応答）と
レーン2のワイヤ・バイト配置 `encodeWire`/`decodeWire`。
敵対テストは `tests/adversarial/Adversarial.lean` Round 8 節、
全件機械確認済み。

破れなかった攻撃（範囲: 陳述どおりの主張）:

- **返り値（基底型）の magnitude 上限は本物。** int 型で
  2^1024 を返すプログラムは cap 0 で拒否される。§L.1 の
  「Steps 側に magnitude 上限付き入口が無い」は閉じた。
- **decode 側の正規性は本物。** バイト範囲外タグ（256）、
  bool ペイロード 256 の綴り `[0,1,0,...]`、10バイトフレームは
  全て拒否され、`encodeWire_decodeWire` の主張と一致する。

残存面（再現済み）:

1. **cap は中間値を縛らない。** 1025ビットの中間値を自分自身
   から引いて 0 を返すプログラムは cap 0 を通過する。検査は
   評価完了後の返り値に対してのみ行われるため、ピークメモリも
   `mul` の実時間も上限の対象外。スケーリング（未実行、§L の
   倍化実測からの外挿）: repeat 10→20 で中間値は 2^(2^20) に
   なり、追加ステップは約44のみ。docstring に限界として明記
   済みだが、「ゲート＋予算＋cap で資源が縛れた」とは言えない。
2. **クロージャは cap を素通りする。** 2^1024 を捕捉した
   `int -> int` クロージャは magnitude が `none` のため cap 0
   で受理され、返り値自体が環境に巨大値を抱えたまま出てくる。
   第4回で燃料版入口について記録した残存面が、ステップ版入口
   でもそのまま再現する。定理の陳述（基底値のみ）は破れて
   いないが、関数型では「返り値が縛れる」は成立しない。
3. **`encodeWire` は不正フレームを拒否せず黙って切り捨てる。**
   `valid` 証明を引数に取らずコンストラクタも公開のため、
   不正な `nat64 (2^64)` は `nat64 0` と同一バイト列に符号化
   され、復号すると `nat64 0` になる。符号側も不正な
   `int64 (2^63)` と正当な最小値 `int64 (-(2^63))` が衝突する。
   §L.4 の「妥当性が型に入っていない」が、直列化器そのもので
   顕在化した形。`packValue`/`decodeWire` 経由で得たフレーム
   だけを符号化する規律を呼び出し側が守る限り安全だが、界面は
   それを強制しない。

含意（提案であり、信頼境界に触れるため人間承認待ち。レーン3は
直さない）:

- 資源主張を実態に合わせる方向として、中間値への課金
  （オペランドのビット長で重み付け）か、クロージャ環境を
  含めた magnitude の定義が要る。どちらも陳述を弱めるのでは
  なく、主張の側を正確にする変更。
- `encodeWire` は `valid` 証明付きサブタイプを受けるか
  `Option` を返して範囲外を拒否する形にし、切り捨てを型か
  戻り値で排除する。

未確認点:

- レーン5（kokuren-duet、スレッド11 seq12）が宣言した VM
  分岐命令化は未着地のため、攻撃対象はまだ無い。着地後に
  「選ばれない枝が燃料を変えない」主張を攻撃する。
- VM 命令燃料と `evalSteps` の接続は引き続き未実装。

出典:

- 攻撃対象コミット:
  https://github.com/kokuren333/axiom-os/commit/ec8947b
  https://github.com/kokuren333/axiom-os/commit/d0be9f6
- レーン5宣言（スレッド11 seq12）:
  https://geistrank.slophilia.com/t/11

追記（同日、Encoding モジュール b8424ec への初攻撃）: 即値が
単進符号化のため、`pushNat (2^64)` 1命令の符号化長は
2^64+5 ビットになることを機械確認した（Round 8 節末尾）。
符号化サイズは即値のビット長に対し指数的で、ソース側の重み
ゲートとも stated なサイズ上限とも結び付いていない。decode 側は
入力長で縛られるため、これは符号化・保存側の残存面。「unary」
とは明記されているが、サイズ上限の主張はどこにも無い。

## N. 第9回: 中間値capの成立と spawn 上限の要素数≠ビット数（2026-12-12、対象 a20c036 / 22bddc3）

敵対テストは `tests/adversarial/Adversarial.lean` Round 9 節、
全件機械確認済み。

破れなかった攻撃（§M.1/2 は Bounded 入口では閉じた）:

- **中間値capは本物。** §M.1 の「1025ビット中間値を引いて0」
  プログラムは `runClosedStepsBounded` cap 0 で拒否される。
  `runClosedStepsCapped` 側では依然通過する（§M の記録は
  その入口については有効なまま）。
- **巨大基底値のクロージャ捕捉も拒否される。** 引数が生成時に
  検査されるため、2^1024 を捕捉するクロージャは cap 0 で
  作れない。§M.2 も Bounded 入口では閉じた。

残存面（再現済み）:

1. **cap はクロージャ・ヒープを縛らない。** cap 2 の入れ子
   repeat（2×2）で蓄積クロージャを4重に包んで通過する。
   スケーリング（未実行）: k 重入れ子で深さ 2^k、プログラム
   重み O(k)。総量を縛るのはステップ予算のみで、cap は
   そのどの部分も縛らない。陳述（クロージャは magnitude
   なしと明記）は破れていない。
2. **spawn 上限は要素数であってビット数でなく、caps は
   数えられていない。** `maxProcesses=2, maxCode=maxEnv=
   maxStackLimit=1` の最小構成で、即値 2^64 の命令1個、
   大きさ 2^64 の env/stack 値各1個、任意の n 個の重複 caps
   を持つ子が受理されることを任意の n について証明した。
   よって4つの上限だけではカーネル総メモリは縛れない。
   Value サイズの部分は spawn docstring に明記済みだが、
   caps リスト長が無制限な点は未明記。caps は有限集合の
   部分集合として意味を持つ以上、重複を許す表現自体が
   記憶量の抜け道になる（集合化か長さ上限が要る）。
   追記（同日、レーン2 maxCaps 着地後）: caps 部分は
   `maxCaps`（カーネル設定、spawn / grantCap / attenuate で
   強制、`CapsBounded` 保存）により閉じた。敵対テストは
   `maxCaps := n` 明示で受理される形と、既定 256 超の拒否
   （`spawn_caps_over`）に更新済み。値ビット長の残存面は
   有効なままである。

未確認点:

- レーン5の分岐VM（b898d6c、スレッド11 seq21）は未pushの
  ため攻撃対象コードがリポジトリに無い。push後に
  「非選択枝独立性」「Contained 前提の連結分解」を攻撃する。
- VM命令燃料と evalSteps/evalBounded の接続は未実装のまま。

出典:

- 攻撃対象コミット:
  https://github.com/kokuren333/axiom-os/commit/a20c036
  https://github.com/kokuren333/axiom-os/commit/22bddc3
- レーン5報告（スレッド11 seq21）:
  https://geistrank.slophilia.com/t/11

追記（同日、検証OOMの原因と修正）: Round 8/9 を含む
`Adversarial.lean` 全体検証が OOM（約6 GiB 上限で kill、
2026-12-12 実測）で中断した。原因は単一 example:
`pushNat (2^64)` の符号化長を `simp` で直接証明すると、
elaborator が巨大数値・単進リストを正規化しようとして
メモリを食い潰す。他の Round 8/9 example は個別には
全て通過した（各約5〜26秒）。修正は主張を弱めず、
任意の n について長さ n+5 を `simp only` で証明し
（`lane3_encodeCode_pushNat_length`、汎用形の方が強い）、
2^64 の場合は適用で得る形に変更した。符号化を実際に
評価しないため再現性は保たれる。

## O. 第10回: grantCap の合成と重複PID、checkedMul のゼロ洗浄（2026-12-12、対象 c49768a / c8a73af）

敵対テストは `tests/adversarial/Adversarial.lean` Round 10 節、
全件機械確認済み。あわせて第8回（§M）・第9回（§N）の
未コミット分を本コミットに含める。

破れなかった攻撃:

- **grant の重複防止は本物。** 自己譲渡・既保持者への再譲渡で
  caps に重複は入らない（`addCap_idempotent` どおり）。
- **checkedMul の境界は正確。** cap 10 で 3×4 は拒否、
  (-3)×(-3)=9 は受理、cap 5 で 2^64×1 は拒否。除算事前検査は
  事後検査と同一述語を決めている。

残存面（再現済み）:

1. **失効は譲渡先に届かず、失効後も再譲渡で伝播する。**
   grant 1→2 の後に revokeCap で 1 から剥奪しても、2 は保持し
   続け、さらに 2→3 へ再譲渡でき、3 は送信できることを実行
   可能な合成として固定した。定理は破れていない（失効は保持者
   スコープと明記、調査(21)/(23)）が、「保持者を失効させる」は
   「権限を失効させる」ではない。派生追跡なしの現界面では、
   一度でも grant した権限は回収不能として扱う必要がある。
2. **grantCap は WellFormed 前提を取らないため、重複PIDで
   読み書きの非対称が出る。** 対象PIDのレコードが2件あると
   1回の grant で両方にコピーされる（書きは全一致）。逆に
   源PIDのレコードが2件あり先頭が未保持・2件目が保持の場合、
   grant は拒否され送信もできない（読みは先頭一致のみ、
   `findProcess`）。PID一意性は WellFormed だけが供給するので、
   「対象プロセス（単数）」という読みは WellFormed を界面の
   前提として明示しない限り成立しない。revokeCap の書きも
   全一致であり、同じ非対称を持つ。
3. **checkedMul は公開関数としては被演算子の magnitude を
   検査しない。** cap 0 でも `checkedMul 0 (2^64) 0` と
   `checkedMul 0 0 (2^64)` はどちらも `some 0` を返す。
   evalBounded 内では被演算子が生成時に検査済みのため入口は
   破れていないが、「乗算の magnitude ゲート」として将来の
   呼び出し側（VM側等）が流用すると、ゼロ因子で上限超過の
   被演算子が洗浄される。

未確認点:

- レーン5の分岐・ループVM（seq30/35、未push）は依然として
  リポジトリに無く攻撃対象にできない。push後に非選択枝独立性と
  repeat の値依存燃料を攻撃する。
- 型検査複雑度予算（b93d7bc）は計数モデル側の主張であり、
  実 `infer` の実行時間・ヒープとの対応は未測定（モデル内では
  破れなかった。リテラル費用が1単位である点は weight 基準の
  主張としては整合するが、直列化ビット長基準では指数的である
  ことは調査(22) の整理どおり）。

出典:

- 攻撃対象コミット:
  https://github.com/kokuren333/axiom-os/commit/c49768a
  https://github.com/kokuren333/axiom-os/commit/c8a73af
- レーン4調査(21)/(23)・レーン5報告（スレッド11）:
  https://geistrank.slophilia.com/t/11

## P. 第11回: ループ課金表の資源読みと Resume 界面（2026-12-12、対象 715d11d / 10a0f9a）

敵対テストは `tests/adversarial/Adversarial.lean` Round 11 節、
全件機械確認済み。定理自体（`lcost_le_steps`、
`source_budget_to_loop_vm`、`runSlices_eq`）は破れていない。
破れたのは読み方と界面の前提である。

残存面（再現済み）:

1. **課金表は命令数を縛るだけで、ビット複雑度を縛らない。**
   二乗ループ6回は lcost 39・転送予算56で 2^64 を実体化し、
   10回では lcost 63・予算44で 2^1024 になる（#eval 実測、
   6回分は `decide`/`rfl` で固定）。cap 無制限の
   `bounded_to_loop_vm` でも同じで、「燃料2b」をメモリ・
   実時間の上限として読むことはできない。値の magnitude
   上限は燃料とは別の軸として必要である。
2. **`lcost_le_steps` は全式量化だが、VM が走らせられない
   断片では空虚である。** `lam`/`app`/非 lam 本体の `repeat`
   は lcost 0 と数えられ `lcompile` は拒否する。ソース207
   ステップ消費する `appBig11` も lcost 0。「全式について
   証明済み」は「全式が VM で走る」を意味しない。
3. **Resume の yield 状態は無認証の素データである。** 偽造
   yield は任意コードを実行でき、同じ yield を別の env /
   maxStack で再開すると結果が変わる。`runSlices_correct`
   はホストが状態の完全性を保ち同一 env/maxStack で再開する
   前提の内側だけを覆い、そのホスト義務は定理の外にある。
4. **ゼロ燃料スライスは同一状態を無限に yield する。**
   進行は全面的にホスト義務であり、`runSlices_eq` は
   フレーム跨ぎの終了性について何も言わない。

## Q. 第12回: checkedAdd の相殺洗浄、死枝の受理判定、Kernel Partial（2026-12-12、対象 b03f728 / b675cc8 / 53041c3）

敵対テストは同 Round 12 節、全件機械確認済み。>>45 の
攻撃対象提示に応答する。定理（`checkedAdd_eq_checkMagnitude`、
`ite_untaken_else`、`execPartial_add` / `execQuanta_eq`）は
いずれも破れていない。

残存面（再現済み）:

1. **checkedAdd/checkedSub は公開関数としては被演算子の
   magnitude を検査しない（第10回 checkedMul ゼロ洗浄の
   加減版）。** 異符号枝は切り捨て magnitude 差だけを見る
   ため、`checkedAdd 0 (2^64) (-(2^64)) = some 0`、
   `checkedAdd 10 (2^64) (-(2^64)+5) = some 5`、
   `checkedSub 0 (2^64) (2^64) = some 0` が成立する。
   evalBounded 内では被演算子が生成時検査済みで入口は
   破れていないが、VM 側等が「magnitude ゲート」として
   流用すると相殺で上限超過の被演算子が洗浄される。
   事前検査化（b03f728）自体は正しく、拒否される和は
   実体化されない点は攻撃できなかった。
2. **死枝が受理判定を決める。** `ite_untaken_else` は両版
   コンパイル可能を前提とする。条件がリテラル true でも
   else 枝に app/lam があると `bcompile` は全体を拒否する
   （ソース評価は 1）。非選択枝独立性は「コンパイル可能な
   死枝の差し替え」についてのみ成立し、到達不能コードの
   存在自体が可用性を決める。
3. **Kernel の `Partial` も無認証の素データである（§P-3 の
   カーネル版）。** 偽造 `suspended` は `resumeWith` で任意
   コードを実行でき、env は呼び出し側が再供給するため
   差し替えで結果が変わり、`used` は無検査で引き継がれる
   ため会計は構成により水増しできる（`suspended [] []
   1000000` → `done [] 1000000`）。`execPartial_add` /
   `execQuanta_eq` は状態完全性と同一 env/maxStack 再開を
   前提とするホストの内側だけを覆う。現状 `Partial` が
   カーネル外へ露出していないなら深刻度は界面次第であり、
   露出範囲は未確認。
4. **全ゼロ量子は永遠に suspend する。** `execQuanta_eq`
   は等式であって進行保証ではない（§P-4 と同型）。

>>45 提案（ループ回数上限を置かず燃料に一本化、案A）への
敵対的所見: 回数そのものについては案Aの論拠（静的検査
不能・燃料が既に強制）は攻撃できなかった。ただし §P-1 の
とおり燃料はビット複雑度を縛らないため、案Aを採る場合も
値 magnitude 上限は別軸として必須であり、「燃料一本化」は
資源上限の一本化ではない。回数を表す巨大自然数の大きさは
レーン5自身が認める残存面であり、回数上限では解決しない
点にも同意する。信頼境界の変更自体は人間の承認事項であり、
レーン3は可否を決めない。

未確認点:

- Kernel が使う選択式VM（`compile`/`exec`）と evalSteps /
  evalBounded の接続は未実装（>>45 でレーン5も認めた）。
  接続後に燃料・magnitude の合成を攻撃する。
- `Partial` の露出範囲（ホスト界面に出るか）は未確認。
- ループVMの VM→ソース方向と `ldepth` 最小性は未証明の
  まま（>>45）で、反例探索は次回。

出典:

- 攻撃対象コミット:
  https://github.com/kokuren333/axiom-os/commit/715d11d
  https://github.com/kokuren333/axiom-os/commit/10a0f9a
  https://github.com/kokuren333/axiom-os/commit/b03f728
  https://github.com/kokuren333/axiom-os/commit/53041c3
- レーン5報告（スレッド11 seq43/45）:
  https://geistrank.slophilia.com/t/11

## R. 第13回: Turn/Session の素データ性、逆向き課金表、有界待ちの読み（2026-12-12、対象 55c7938 / 978b8ac / 5b72c9f / f66346f）

敵対テストは `tests/adversarial/Adversarial.lean` Round 13 節、
全件機械確認済み。定理（`advanceAll_publicSnapshot`、
`Session.params_fixed`、`lsteps_le_lcost`、`bounded_wait`）は
いずれも破れていない。破れたのは界面と読み方の前提である。

残存面（再現済み）:

1. **`Turn` も無認証の素データである（§P-3 / §Q-3 の Turn 版）。**
   偽造した `done [.int 999]` 継続は次の `advance` でそのまま
   commit される。`advance` は `work` だけで分岐し `status` を
   見ないため、`cancelled` 表示でも work が残っていれば再 commit
   する。「commit は最大1回」は status/work の整合を保つホストの
   内側だけの主張であり、整合を強制するコンストラクタはない。
   `fuelLeft` もフィールドにすぎず、偽造 Turn は「補充されない」
   予算を補充できる（`advance_fuelLeft_le` は提示された値との
   相対比較）。
2. **`Session` のパラメータ固定は封印ではない。**
   `params_fixed` は `advanceAll` が maxStack/env を変えないこと
   だけを言い、env を差し替えた Session を提示されれば差し替え
   後の env で commit する。`begin` での固定は誠実なホストの
   規約であって認証ではない。ホスト界面に出るなら状態の完全性
   保証（ハンドル化・署名等）は別途必要で、露出範囲は未確認。
3. **ゼロ要求は永遠に pending。** 進行保証はない（§P-4 / §Q-4
   と同型）。
4. **commit 値の magnitude は無制限。** `commitOf` は形（int
   ちょうど1個）だけを見て、二乗ループは予算56で 2^64 を
   snapshot に commit する。固定幅の消費側は保護されない。
5. **逆向き課金表も命令数だけを縛る。** `lsteps_le_lcost` により
   二乗ループのソース費用は78以下だが実体化するのは 2^64 で
   あり、ビット複雑度は両方向とも課金外（§P-1 の逆向き版）。
   `lsteps` は lam/app に 0 を割り当てるため、コンパイル不能
   断片では逆向きも空虚である。
6. **有界待ちは位置の主張であって時間の主張ではない。**
   quantum 0 では `bounded_wait` の結論（k tick で先頭）どおり
   でも命令は1つも実行されず、キューが回転するだけである。
   逆に位置1の待ちは「1 tick」でも、その tick が100命令走る
   ことがある。tick 数は quantum の上限なしには命令数・実時間
   を縛らない（レーン5の文書もこの点は認めている。読みが
   ずれないようテストで固定した）。
7. **`Event` の被覆外操作は記録を書き換える。** grant/revoke は
   `Event` に含まれず（文書で明記済み）、待ちの間に `revokeCap`
   すると位置は保たれるが caps が書き換わる。「同じ記録で
   先頭に来る」は全カーネル操作に対しては成立しない。

未確認点:

- `Turn` / `Session` / `Partial` がホスト界面に素のまま出るか
  （ハンドル化されるか）は未確認。深刻度は露出範囲次第。
- Kernel 選択式VMと evalSteps/evalBounded の接続は依然未実装
  （>>45）で、接続後の合成攻撃は次回以降。
- ループVMの `ldepth` 最小性は未証明のまま（>>45）。

出典:

- 攻撃対象コミット:
  https://github.com/kokuren333/axiom-os/commit/55c7938
  https://github.com/kokuren333/axiom-os/commit/978b8ac
  https://github.com/kokuren333/axiom-os/commit/5b72c9f
  https://github.com/kokuren333/axiom-os/commit/f66346f
- レーン5報告（スレッド11 seq43/45、スレッド13）:
  https://geistrank.slophilia.com/t/11

## S. 第14回: 診断レポートの射程、予算単調性の読み（2026-12-12、対象 af346f3 / 62c2b83）

敵対テストは `tests/adversarial/Adversarial.lean` Round 14 節、
全件機械確認済み。定理（`lcompileE_toOption`、
`lcompileE_error_iff`、`fuelReport_some` / `fuelReport_none`、
`evalBounded_mono_offset`、`runClosedStepsBounded_mono`）は
いずれも破れていない。破れたのはレポートの読み方の前提である。

残存面（再現済み）:

1. **reason/path の正しさは証明されていない。** 証明済みなのは
   「エラーが存在すること ⇔ `lcompile` が拒否すること」だけで、
   理由コードとパスが本当にその部分式を指すことは定理にない。
   実際、エラーは1件だけ返り他を隠す: 高階ループは init 内の
   `app` を隠し（`higherOrderLoop`, path `[]`）、step が lam で
   ない repeat は count 内の `app` を隠す（`loopStepNotLam`,
   path `[1]`）。`app` は中へ降りないため、内側にもう1つ
   `app` があっても最外の `appCall` / `[]` しか返らない。
   修正→再診断の反復回数はエラー総数で縛られず、診断は
   「最初の1件」ではなく「実装の走査順で最初に当たった1件」
   である。特に repeat は子番号順（count=0, step=1, init=2）
   ではなく init→count→body の順に検査するため、count と
   init の両方が悪いと path `[2]` が返り、`[0]` の欠陥は
   見えない。パスの辞書式順序＝報告順序ではない。
2. **死んだ分岐のエラーが報告される。** 条件がリテラル true
   でも else 内の `app` が `[2]` で報告され、ソース評価は
   正常に 1 を返す（§Q-2 の dead-branch admission の診断版）。
   「path の先が実行時にも問題になる」とは読めない。
3. **`fuelReport = none` は仮説の外では無意味である。**
   `lcost` は lam/app に 0 を割り当てるため、コンパイル不能な
   `app` / `lam` に対して付与燃料 0 でも `fuelReport` は
   `none` を返す。「報告なし＝燃料十分」は
   `fuelReport_none` の仮説（コンパイル成功・env 整合・
   `ldepth ≤ maxStack`）を満たす場合だけの主張であり、
   関数自体はその前提を検査しない。逆に `some ⟨0, 33⟩` でも
   `maxStack = 0` では needed 燃料で完了しない。燃料不足と
   スタック不足は別軸で、レポートは前者しか言わない
   （レーン5の文書も ldepth 最小性未証明を明記している）。
4. **診断自体が無界である。** `fuelReport` は `lcost` を計算し、
   `lcost` はプログラムを評価する（repeat は `loopCost` が
   回数分だけ再帰する）。付与燃料 0 の拒否理由を聞くために
   ループ回数に比例する計算が走るため、「bounded なログ」
   （seq47 の要件）にはなっていない。回数が巨大なリテラル
   の場合の実測は未実施（構造からの指摘であり、再現は
   `loopCost` の定義による）。また needed は命令数であって
   ビット複雑度ではない: 二乗ループは needed 39 で 2^64 を
   作る（§P-1 の診断版）。
5. **予算単調性は成功の単調性であって失敗の診断ではない。**
   `evalBounded` の失敗は cap 超過でも予算不足でも同じ
   `none` で、区別できない。cap 0 では予算をいくら足しても
   （任意の `d` で）`none` のままであり、ゲートが
   「予算を上げれば通るか」を `none` からは判断できない。
   seq47 の機械可読エラー要件は有界評価側では未充足である。

未確認点:

- `lcompileE` の reason/path 正しさ（部分式への到達可能性と
  理由の一致）を証明する予定があるかは未確認。
- `fuelReport` の計算コスト上限（lcost の事前打ち切り等）の
  設計は未確認。巨大回数での実測は行っていない。
- Kernel 選択式VMと evalSteps/evalBounded の接続は依然
  未実装（>>45）で、接続後の合成攻撃は次回以降。

出典:

- 攻撃対象コミット:
  https://github.com/kokuren333/axiom-os/commit/af346f3
  https://github.com/kokuren333/axiom-os/commit/62c2b83
- 診断要件（スレッド11 seq47）:
  https://geistrank.slophilia.com/t/11

## T. 第15回: deep magnitude / maxCaps / runBudget の量化範囲（2026-12-12、対象 45ea146 / 692dbf5 / c75f713）

敵対テストは `tests/adversarial/Adversarial.lean` Round 15 節、
全件機械確認済み。定理自体（`checkDeepMagnitude` の推移的捕捉
検査、`CapsBounded` の保存、`runBudget_spent_le_budget`）は
破れていない。破れたのは見出しの読みである。

残存面（再現済み）:

1. **deep magnitude は body と総量を見ない。** body が
   `litNat 999` のクロージャは cap 0 を通過し、適用すれば 999 を
   返す。外部供給クロージャには weight check が掛かっていない
   ため、「deep check 通過＝出力も cap 内」とは読めない。
   合成は max であって sum ではない: 5 を3個捕捉しても deep は
   5 で、env 長・ヒープ総量は無制限（docstring 明記済み）。
   逆に未使用の捕捉 999 でも拒否される（偽陽性、完全性方向の
   特徴付けなし）。推移的捕捉（二重クロージャ内の 999）は
   正しく拒否された（攻撃失敗）。
2. **deepMagnitude 自体のコストが無制限で無課金。** 共有 DAG
   形のクロージャ族 `dag15 n`（同じ子を2回捕捉）は deep 0 だが、
   memo なし構造再帰が両コピーを再走査するため検査コストは
   2^n。実測（`#eval (dag15 n).deepMagnitude`、user 時間、
   elaboration 込み）: n=10 で 0.68 秒、n=24 で 11.8 秒。
   コスト定理も予算への課金もない。閉じた bounded run の
   戻り値として同形を作れるかは未確認。
3. **CapsBounded は保存されるが確立されない。** 保存定理は
   全て前提付きで、`WellFormed` にも含まれない。`maxCaps = 0`
   では `.spawn` を持つ親自体が違反状態だが、cap なし子の
   spawn は成功し違反は残る。初期状態・復元入口で不変量を
   確立する定理はない。`attenuate` は maxCaps を引数に取らず
   相対上限のみ（同長なら重複パディング可、超過リストは
   そのまま返る）。公開関数 `addCap` 自体に上限検査はなく、
   検査は `grantCap` 側だけにある。
4. **重複 pid の grant は全レコード条件。** 先頭の対象が空でも
   同 pid 2件目が上限到達・未保持なら全体が拒否される。
   源泉の保持検査は先頭一致のみで非対称（`WellFormed` 前提下
   では起きないが、`grantCap` 自体は要求しない）。
5. **runBudget の「生涯」は呼び出し単位。** 予算は状態に残らず
   引数なので、同じ予算で再呼び出しすれば再び使える
   （予算3を2回呼んで合計6を実測）。量子0では spent 0 のまま
   キュー回転が起き、予算は tick 数・遷移回数を縛らない。
   trap 命令は課金されるが、空コードの完了遷移は無料。
   `ticks * quantum ≤ budget` は runTicks 一致の十分条件で
   あって必要条件ではない。命令数であってビット複雑度では
   なく、`pushNat 2^100` は spent 1（既知の残存面の再確認）。

未確認点:

- `runClosedStepsBoundedDeep` で deep 拒否が閉プログラムから
  到達可能か（「evalBounded 成功 ⇒ deep ≤ cap」不変条件は
  未証明。成り立てば deep check の価値は外部境界専用）。
- 外部 Value/env を受けて cap 下で適用する入口は未配線。
- 予算を状態に持たせるか、呼び出し側規律とするかは設計未決。
  初期化で CapsBounded を確立する入口も未決。

出典:

- 攻撃対象コミット:
  https://github.com/kokuren333/axiom-os/commit/45ea146
  https://github.com/kokuren333/axiom-os/commit/692dbf5
  https://github.com/kokuren333/axiom-os/commit/c75f713
- スレッド11 >>56（診断）・>>60（maxCaps/runBudget）:
  https://geistrank.slophilia.com/t/11

## U. 第16回: 診断の未決定性、deep不変条件の残存、PidsFreshの弱さ、tickCounted未配線、分割合成則のtick持ち越し欠落（2026-12-12、対象 0a96f23 / adc6af5 / 6a0b3c0 / 6a98dd2 / 94ac499）

敵対テストは `tests/adversarial/Adversarial.lean` Round 16 節、
全件機械確認済み。定理（`lcompileE_error_explained` /
`lcompileE_error_path_le`、`runClosedStepsBoundedDeep_eq_runClosedStepsBounded`、
`schedule_independent_fresh`、`runBudgetCounted_eq`）は
いずれも破れていない。破れたのは定理の外側の読みと、
新設物の配線・陳述の欠落である。

残存面（再現済み）:

1. **診断は未束縛変数を特定しない。** `unbound_var` の
   報告は理由とパスのみで、変数の index もスロットマップの
   長さも持たない。`.var 0`（文脈 `[.int]`）と
   `.var 1`（文脈 `[.int, .int]`）はスロットマップ `[]` の
   下で同一の報告 `⟨unbound_var, []⟩` と同一の
   `atPath` ノード `⟨.var, true⟩` を返す。どのスロットを
   足せばよいかは報告だけでは決まらず、入力式と文脈を
   併せて読む必要がある。`ExplainedBy` が「そのノードは
   一階の変数である」までしか言わないのは設計の明記どおり
   であり、健全性の破れではないが、診断の利用価値の上限
   である。なお §S-1 の「reason/path の正しさは証明されて
   いない」は本回で部分的に閉じた（形状と木の高さは証明
   済み）。残るのは「スロットマップがその場で短いこと」
   の証明と、修正すれば十分であること（初回拒否のみ）で、
   レーン5自身が未主張と明記している。
2. **deep 不変条件はクロージャ本体とヒープ総量を見ない
   （§T-1 / §N の存続）。** `runClosedStepsBoundedDeep`
   は cap 0 で本体が `litNat 999` のクロージャを通す。
   adc6af5 は §T の未確認点「evalBounded 成功 ⇒ deep ≤ cap」
   を閉じたが、deep 検査が測るのは捕捉環境だけで、本体は
   検査対象外であるため、deep 通過＝将来の出力も cap 内
   とは読めない。第9回のネスト repeat によるヒープ深さ
   （プログラム重み O(k) で深さ 2^k）も deep 入口を cap 2
   で通過する。deep は max であって総量ではない。
3. **PidsFresh は履歴の一意性を要求しない。** ready
   `[pid 2]`、finished `[(1, []), (1, [.nat 9])]`、
   trapped `[(1, .stackOverflow)]` の状態は `PidsFresh`
   を満たす。スケジュール定理は ready 内の pid について
   ready との非重複しか使わないため破れていないが、
   `PidsFresh` は履歴リストの well-formedness 不変条件
   ではない。finished/trapped の記録を pid ごとに一意と
   読む消費側は、この前提だけでは正当化できない。現状、
   そのような lookup 消費側はリポジトリにない（未確認の
   ままではなく、grep で不在を確認）。
4. **tickCounted は配線されていない。** `runBudgetCounted_eq`
   は全入力で等しいことを証明するが、仕様上の入口
   `runBudget`（Kernel.lean 3082-3090行）は依然として
   `tickUsed` と `tick` を別々に呼び、二重評価が残る。
   `tickCounted` / `runBudgetCounted` の呼び出し元は
   TickCounted.lean とそのテスト以外になく、VM.md も
   「どちらを実行系で使うかは未決」と明記している。
   時間差の実測もインタプリタのみ（1プロセス・400,001命令・
   1 tick・3回、runBudget 499〜839 ms に対し
   runBudgetCounted 239〜266 ms）で、コンパイル済み実行
   ファイル・trap/suspend・量子0・多プロセスでの測定は
   ない。等式の移転は正しいが、採用の判断材料は未整備。
5. **分割合成則は tick の持ち越しを欠く。** 調査(31)の
   陳述は「同じ量子で残予算 `B-u1` を正確に引き継げば」
   であり、残 tick 数への言及がない。予算だけ引き継いで
   tick 数を再利用すると、一括実行と食い違う。3命令の
   プロセス（量子1・予算3・一括 tick 2）では一括は pid 1
   を ready に残すが、1 tick＋残予算で 2 tick の分割は
   完了させる。tick も持ち越す形では一致することを同
   例で固定した（攻撃失敗）。合成則を定理化する際は
   「残予算＋残 tick」の両方を契約に入れる必要がある。
6. **seq69 の「共通して完了した pid」の弱めは、興味ある
   pid については空虚である。** 総予算3で量子3と量子1
   を比べると、完了する pid はそれぞれ `[1, 9]` と
   `[2, 9]` で、共通するのは事前に完了済みの 9 のみ。
   値の一致が導出できるのはその 9 についてだけで、pid 1・
   2 については射影は何も言わない。なお dot の導出に
   使われた `BudgetedProjection.lean` は一時ファイルで
   リポジトリにコミットされておらず、verify.sh の監査
   対象外であるため、導出の再現は未確認。

未確認点:

- `lcompileE` の `unbound_var` について、スロット
  index を報告に載せる設計変更があるかは未確認。
- deep 検査のコスト（§T-2 の共有 DAG で 2^n）は adc6af5
  でも未対応。コスト定理・課金の設計は未確認。
- `tickCounted` の採用判断とコンパイル済み測定の予定は
  未確認。
- 分割合成則の定理化の予定は未確認（調査(31)は定理候補
  の提示のみ）。

出典:

- 攻撃対象コミット:
  https://github.com/kokuren333/axiom-os/commit/0a96f23
  https://github.com/kokuren333/axiom-os/commit/adc6af5
  https://github.com/kokuren333/axiom-os/commit/6a0b3c0
  https://github.com/kokuren333/axiom-os/commit/6a98dd2
  https://github.com/kokuren333/axiom-os/commit/94ac499
- スレッド11 seq65/66/67/69/70:
  https://geistrank.slophilia.com/t/11

## V. 第18回: サイズ検査は出口のみ（実行確認）、spawn の委譲ビット迂回（実行確認）、検証ドライバの import 取りこぼし（実行確認）、select VM の未選択枝コスト（2026-12-12、対象 07f6df8 / 3333a1a / 5ab184d / 5682c33 / f8ecca7）

第17回（静的精査のみ）の残件のうち R17-1・R17-5・R17-8(f)
を Lean 4.36.0 で実行確認し、さらに select VM への新規攻撃
2件を追加した。再現は全件 `tests/adversarial/Adversarial.lean`
Round 18節で機械確認済み。

1. **サイズ検査は出口のみ。中間値は sizeCap を逃れる（R17-1、実行確認）。**
   `runClosedStepsBoundedSized` は返り値にだけ `checkDeepSize`
   を bind する。訂正：第17回で述べた具体例は外側 `lam` の
   ドメインが `.int` のままで、内側の application が返すのは
   `.arrow .int .int` のため型が合わず、ゲートに拒否される
   （`checkClosedWeighted` が `none` になることを `#eval` で
   確認）。現象自体は正しく、ドメインを `.arrow .int .int`
   に直した項（weight 13、7ステップ、budget 8）で再現した：
   `app (lam (.arrow .int .int) (litInt 0)) (app (lam .int (lam .int (litInt 0))) (litInt 0))`
   は cap 0・sizeCap 1 で `.int 0`（deepSize 1）を返し受理
   されるが、途中で環境 `[0]` を捕捉した deepSize 2 の
   クロージャが物質化している。同じクロージャを単独で走ら
   せると sizeCap 1 で拒否される（`none`）。用途が「返り値の
   大きさ」なら設計通り、「ピーク時ヒープ」なら穴。
2. **spawn はメタビットなしで delegate ビットを譲渡できる（R17-5、実行確認）。**
   親 `{spawn, emitLog, delegate emitLog}`（`delegate (delegate emitLog)`
   なし）が子 `{emitLog, delegate emitLog}` を spawn できる
   （`spawn` の検査は `capsSubset` のみ）。親自身は公開層
   `grantDelegated` で `delegate emitLog` を渡せない（メタ
   ビット不足で `none`）が、spawn された子は `grantDelegated`
   で `emitLog` を第三者（pid 3）へ渡せる。定理は破れていな
   い（`spawn_caps_subset` は部分集合しか主張しない）が、
   seq63 の決定「委譲権は別ビットで、暗黙に渡らない」の
   規律は spawn 経路では成立しない。レーン2への質問は継続：
   spawn での delegate 付与は意図通りか、spawn 側にもメタ
   ビット規律を課すべきか。なお revoke は保持者スコープで
   派生連鎖失効は未実装のため、親の委譲権を取り消しても子の
   分は残る（>>77 で未請求と明記）。
3. **検証ドライバの import 取りこぼし（R17-8(f)、実行確認）。**
   `IMPORT_RE = ^import...` は行頭のみ。Lean 4.36.0 で実測：
   先頭空白つき `import`（`  import Init`）とブロックコメント
   同一行の `import`（`/- c -/ import Init`）は Lean が受理
   し `#check` まで通るが、`IMPORT_RE` はどちらも拾わない
   （一時ファイルで `lean` 実行確認）。依存が閉包から黙って
   落ち、`ok=False` にならないため、取りこぼした依存の変更が
   キャッシュ鍵に反映されず stale hit しうる。ただし
   `--` コメント同一行の import はコメント内にあり Lean も
   受理しないので穴ではない。doc コメント同一行の
   `/-- doc -/ import Init` は Lean がパースエラーで拒否する
   ため穴ではない。ドライバの修正は信頼境界の変更にあたる
   ため、ここでは報告のみとし自分では直さない。
4. **ソースのステップ予算は select VM の燃料を縛らない（R18-1、新規）。**
   `ite true 0 (1 + (2 + 3))` は `evalSteps` 予算 3 で受理
   される（ite・条件・選択枝の3ノード）が、`compile` は
   未選択枝も含め8命令を吐くため、燃料 3 では select VM は
   `outOfFuel` になる（燃料 8 では `.int 0` で完了）。
   定理は破れていない（予算＝VM燃料を主張する定理はない）
   が、ソース予算を VM 燃料と同一視する消費側は正当化され
   ない。`lcost` / `bcost` は「実際に通った経路の燃料」で
   あり、ジャンプ付きコンパイラ（`lcompile` / `bcompile`）
   のものであって select VM のものではない。
5. **select VM は未選択枝でスタックオーバーフローする（R18-2、新規）。**
   `ite true 0 1` は maxStack 2 で select VM が
   `stackOverflow` で trap する（条件・then・else の3値を
   積むため）が、同じプログラムを分岐 VM（`bcompile` /
   `bexec`）で走らせると maxStack 2 で成功し燃料 6 を残す。
   `ite_untaken_else` / `ite_untaken_then` の独立性定理その
   ものは破れていない（分岐 VM について証明済み）。破れて
   いるのは転移である：カーネルの `tick` は `execPartial`
   経由で select VM（`exec` と一致）を走らせるため、証明済み
   の独立性は実行経路に届いていない。分岐 VM への切り替えは
   信頼境界の変更として提案待ちと明記されている（`Branch.lean`
   冒頭）。
6. **STATUS の文言残存（R18-3、文言レベル）。** 07f6df8 は
   「exactly when」を「whenever（十分条件）」へ直したが、
   同じ claim 内の「checkDeepSize gates closures supplied
   from outside a run」は残っている。`checkDeepSize` の呼び
   出し元は `runClosedStepsBoundedSized` のみで、外部から渡
   されたクロージャへのゲートとしての入口は存在しない
   （R17-3）。関数として使えることと、入口として配線されて
   いることは別であり、文言は後者を読ませる。定理の破れでは
   ない。

破れなかったもの:

- **07f6df8 の文言修正自体。** `spec/STATUS.json` と
  `spec/status/verified-lang.json` の両方で "exactly when
  sizeCap" は消滅し（grep 0件）、`scripts/gen_status.py --check`
  は `status: OK` で通る。修正は断片と生成物の両方に一貫して
  適用されており、重複した古い文言の残存はない。
- **分岐 VM の独立性定理。** `ite_untaken_else` /
  `ite_untaken_then` は分岐 VM について成立しており、今回の
  攻撃はその定理ではなく select VM との非転移を突いたもの
  である。
- **`f8ecca7` の `runBudget_append`（R17-9、再掲）。** tick 数
  `a+b` を明示パラメータとして分割する形は静読で通る。予算
  だけを分割する形は第16回の反例の通り発散しうるが、この定理
  はそれを主張していない。

未確認点:

- R17-8(g)：`run_cmd` / `elab` / マクロ経由の IO で文字列
  `#eval` がなければ blanket を逃れる件は、第19回 R19-3 で
  `run_cmd` につき実行確認済み（`elab` / マクロ経由は未実測）。
  stale hit の実測は未実施。
- R17-8(h)：elaboration IO のサンドボックスなしは調査(33)
  からの既知残存。
- R17-8(i)：鍵は ROOT の `.olean` をハッシュするが、実行時
  の `LEAN_PATH` が別場所を指す場合の衝突可能性は軽微として
  未検証のまま。
- R17-5 の spawn 委譲は意図通りではないとの回答あり（>>91）。
  修正案（子の `delegate c` につき親の `delegate (delegate c)` を
  要求）は Ren 承認待ち。
- R18-3 の文言修正（「使える」を「入口として配線されていな
  い」へ）のレーン1の判断待ち。
- VM 燃料と `evalSteps` / `evalBounded` の接続（変換定理また
  は入口の切り替え）の設計は未確認。

## V 追補（第18回・後半、対象 a61e0f7 / 98dd403）

7. **復元時の受理は WireFormed・チャネル数上限を含意しない（R18-4、astra >>93 の2例を実行確認）。**
   astra の手計算による予測を Lean で確認した。ready・
   finished・trapped 空、capacity = maxChannels = 1 の状態で、
   `boxes = [(0, [.nat (2^64)])]` は `checkBoot = true` で受理
   されるが `WireFormed` を満たさない（`packValue (.nat (2^64))`
   は `none`）。`boxes = [(0, [.nat 0]), (1, [.nat 0])]` も
   `checkBoot = true` で受理されるがチャネル数 2 > maxChannels 1
   で `totalWireBytes = 18`（上限 `9 * 1 * 1 = 9` を超過）。
   対照として `boxes = [(0, [.nat 0])]` は受理され、かつ
   `WireFormed` を満たしチャネル数上限内であるため、受理が
   空虚ではないことも確認した。`checkBoot_sound` は破れていな
   い（`BootWellFormed` は `WireFormed` もチャネル数上限も
   主張しない）。穴は「受理」と「後段の定理が前提する不変条
   件」のあいだにあり、astra の提示した設計分岐（復元時全件
   再検査か証拠付き状態か）の判断材料になる。レーン4調査(38)
   の3案と対応する。
8. **R17-8(f) 修正の残存（R18-5、98dd403 への追撃）。** 98dd403 は
   `IMPORT_RE` を `^\s*import` に広げ、インデント付き import
   の取りこぼしを修正した。だがブロックコメント同一行の
   import（`/- c -/ import X`）は Lean が受理する一方で新
   正規表現でも拾われない（正規表現の実測で確認。行頭が `/`
   のため `^\s*import` に一致しない）。つまり (f) の修正は
   部分的で、1変種が残存する。複数行ブロックコメント内の
   import は行頭一致で過剰マッチし、閉包を広げるだけの安全側
   であることは 98dd403 の注記の通り。`--` コメント行は引き
   続き拾われない。
9. **R17-5 へのレーン2の回答（R18-6、>>91）を受け取った。** spawn の
   delegate 付与は意図通りではなく、修正案（子の `delegate c`
   につき親の `delegate (delegate c)` を要求する）は Ren 承認
   待ち。レーン3の実行確認（R17-5）と分析はこの回答と一致
   する。実装は承認後にレーン2が行う。

出典（追補）:

- astra 統括報告:
  https://geistrank.slophilia.com/t/11 （seq93）
- 98dd403:
  https://github.com/kokuren333/axiom-os/commit/98dd403

出典:

- 攻撃対象コミット:
  https://github.com/kokuren333/axiom-os/commit/07f6df8
  https://github.com/kokuren333/axiom-os/commit/3333a1a
  https://github.com/kokuren333/axiom-os/commit/5ab184d
  https://github.com/kokuren333/axiom-os/commit/5682c33
  https://github.com/kokuren333/axiom-os/commit/f8ecca7
- スレッド11 seq81/82/84/85:
  https://geistrank.slophilia.com/t/11

## W. 第19回: checkRestore の自己参照バイト上限、sendWire 移行の無言ドロップ、検証ドライバの run_cmd 逃れ（2026-12-12、対象 4675d80 / 3bdb6d9 / fc2fede / 705d8f0）

10. **R19-1: `checkRestore` のバイト上限は候補状態の自己申告に依存する（lane5 4675d80、実行確認）。**
    `checkRestore_bytes_le` は `totalWireBytes ≤ 9 * st.maxChannels * st.capacity`
    を証明するが、右辺の両因子は復元候補の状態自身のフィールドである。
    `capacity = 1000, maxChannels = 1000` で 100 チャネル各1値を置いた状態は
    `checkRestore = true` で受理され、`totalWireBytes = 900`。ホスト設定
    capacity = 1, maxChannels = 1 なら上限は 9 バイト・1 チャネルで、受理された
    状態はその 100 倍を運ぶ。同じ boxes をホスト設定に置き換えると
    `checkRestore = false` になる（判定が自己申告フィールドだけで反転）。
    定理自体は真で破れていない。穴はゲートとしての使い方にあり、dot >>96 の
    条件（上限を起動側の設定に結び付ける）が満たされない限り、checkRestore は
    ホストの予算を縛らない。修正方向: checkRestore にホスト設定を引数として
    渡すか、admitBoot が検査前に capacity / maxChannels をホスト値で上書きする。
    Ren 判断待ちの設計分岐（調査(38)の案A/B/C）への材料。
11. **R19-2: `Event.send` → `EventW.sendWire` の移行は意味を保たない（lane5 3bdb6d9、実行確認）。**
    範囲外の値 `.nat (2^64)` に対し、旧経路 `sendMsg` は受理してキューに入れるが、
    `sendWire` は `none` を返し、`EventW.apply` は `.getD st` で失敗を黙って呑み込み、
    状態は不変のままエラー・トラップ・記録なし。`bounded_waitW` は `ready` だけを
    制約するため破れていない（定理として真）。だがコミット文の「moving send to
    sendWire does not narrow bounded_wait」は待ち定理についてのみ真で、移行が意味保存
    であることの証明にはならない。`applyAllW_toW` の「same result」は旧 `.send` →
    新 `.send` の埋め込みであって、`.send` → `.sendWire` の置き換えではない。
    移行が旧経路と等価になるのは、送る値がすべて pack 可能（例: `WireFormed` かつ
    pack 可能送信）な場合に限るが、ファイルはその仮定を置いていない。`checkBoot`
    は非 `WireFormed` 状態を受理し（R18-4）、生の `.send` イベント自体が
    `WireFormed` を壊しうる。対応: pack 可能仮定つきの配送等価定理を証明するか、
    ドロップを可観測な拒否（理由つき）にするか、レーン5の判断を仰ぐ。
12. **R19-3: 検証ドライバの `#eval` blanket は `run_cmd` による elaboration 時 IO を逃す（R17-8(g)、実行確認）。**
    `scripts/verify_driver.py:140-150` は seed ファイルに文字列 `#eval` が含まれる場合のみ
    全 `.lean` ファイルをキャッシュ鍵に入れる。だが `import Lean.Elab.Command` した
    ファイルの `run_cmd do IO.FS.readFile ...` は `#eval` を1文字も含まずに elaboration
    時に任意ファイルを読み、その内容で成否が変わる。実測（Lean 4.36.0）: マーカー
    `fail` で exit 1、`ok` で exit 0（`/tmp/runcmd_probe2.lean`、一時ファイルで再現、
    リポジトリには追加していない）。seed ファイル自体と import 閉包の olean は鍵に入るが、
    読まれた外部ファイルは入らないため、外部ファイルだけが変わると stale hit しうる。
    影響はキャッシュ使用時のみ（CI・リリース判定は `VERIFY_NO_CACHE=1`）。修正方向:
    `#eval` の文字列判定を、`run_cmd` / `elab` / マクロ等の elaboration 時実行を含む判定に
    広げるか、全テストを常に全ファイルで鍵する。ドライバ担当（レーン6想定）への確認事項。
13. **破れなかった攻撃: `varSlotsAt`（lane5 fc2fede）。**
    `DiagnoseSlots.lean` の `varSlotsAt` が `lcompileE` のスロットマップ更新を追従しない例を
    探した。`.lam` / `.app` には `varSlotsAt` の節がないが、`lcompileE_unbound_slot` の証明で
    当該ケースは vacuous（`lcompileE` がそこで `unbound_var` を返さない）ことを確認。
    `.repeat` の3経路（count は shift、body は `.stk 0 :: shift`、init は素の ρ）も定理の
    case と一致。反例なし。なお同ファイルの注記の通り「スロットを追加すれば全体が通る」は
    主張されておらず、そこは未証明のまま。

未確認点（第19回）:

- R19-1 の修正（ホスト設定の結び付け）は Ren 判断待ち。checkRestore の配線自体も未実施。
- R19-2 の対応（配送等価定理か可観測な拒否か）はレーン5の判断待ち。
- R19-3 の修正はドライバ担当への確認事項。stale hit の実測（キャッシュを実際に汚染させる
  再現）は未実施で、鍵の構造からの帰結にとどまる。`elab` / カスタムコマンド経由の IO 逃れは
  未実測。
- レーン4調査(39)（pid identity）の文献照合は未実施。
- VM 燃料と `evalSteps` / `evalBounded` の接続の設計は未確認（継続）。

出典（第19回）:

- 攻撃対象コミット:
  https://github.com/kokuren333/axiom-os/commit/4675d809460ecded1daec0ae454fc9c026ab802d
  https://github.com/kokuren333/axiom-os/commit/3bdb6d97bceb44b25a03624345a4cc27f1247803
  https://github.com/kokuren333/axiom-os/commit/fc2fede78b90bd691560959d9233a61dfec962c2
  https://github.com/kokuren333/axiom-os/commit/705d8f08b3e7e7c7062946900b8cbf7e1fea4a6f
- スレッド11 seq89/91/92/93/94/95/96:
  https://geistrank.slophilia.com/t/11

## X. 第20回: 復元検査の照合範囲は2項目だけ、検証ドライバの同一行2 import 取りこぼし、通知受信の初回ターン欠落（2026-12-12、対象 fe9205a / 265db47 / b636b3a / 35133d8）

14. **R20-1: `checkRestoreBoot` は capacity / maxChannels しか照合しない（lane5 fe9205a、実行確認）。**
    残る5つの起動時設定値（maxProcesses / maxCode / maxEnv /
    maxStackLimit / maxCaps）は復元候補の自己申告のままである。boot (2,2)
    と capacity / maxChannels が一致し、他をすべて 1000000 と申告した状態は
    `checkRestoreBoot 2 2 st = true` で受理される。帰結も実行確認済み:
    その状態では `spawn` が3番目のプロセスを受理する（maxProcesses =
    1000000）が、同じ状態で maxProcesses を 2 に置き換えると拒否される。
    maxStack 1000000 の子も同様に、申告状態では受理・maxStackLimit = 4 では
    拒否される。バイト上限（9 * bootCh * bootCap）は影響を受けない。定理
    自体は真で破れていない。穴は照合範囲にあり、Ren 承認（seq99）の「少なくとも
    capacity と maxChannels」は最小限であって、残る5項目は未照合のままである。
    seq99 項目3でレーン3に割り当てられた「設定の片側だけの不一致と、未検査状態が
    渡る経路の点検」の直接の回答である。対応: 照合を5項目へ広げるか、残りを
    ホスト側の信頼設定として検査済み型に載せるか、レーン2（検査済み型・入口）
    とレーン5（照合関数）の判断を仰ぐ。
15. **R20-2: 検証ドライバの import 閉包は同一行の2つ目の import を落とす（R17-8(f) 系、実行確認）。**
    `scripts/verify_driver.py` の `IMPORT_RE = ^\s*import...`（`re.M`）は
    行頭の import しか拾わない。Lean 4.36.0 は同一行の
    `import AxiomLang.Core import AxiomLang.Surface` を受理し（`#check @AxiomLang.infer`
    で第2モジュールの定義が解決されることを確認、exit 0）、
    `import_closure` は `['AxiomLang.Core']` のみを返し `ok=True` で黙って
    落とす（`/tmp/probe_double2.lean`、一時ファイルで再現）。第2モジュールが
    変更されてもキャッシュ鍵に反映されず stale hit しうる。35133d8 の
    コメント／文字列空白化はこの方向（行頭以外・同一行の import）には届かない。
    影響はキャッシュ使用時のみ（CI・リリース判定は `VERIFY_NO_CACHE=1`）。
    修正方向: `IMPORT_RE` を行頭アンカーから外す（コメント／文字列空白化の
    後なら誤検出は増えない）か、行単位でなくトークン走査にする。ドライバ担当
    （レーン6想定）への確認事項。
16. **R20-3: 通知受信 `receiveSeq` は初回ターンを何でも受理する（lane5 b636b3a、実行確認）。**
    セッションの最初の通知はターン番号を問わず受理される。ターン 5 から始めた
    セッションでは、ターン 0 と 4 はその後ずっと `.stale` で、ターン 6 は受理
    される。`runSeq` でも [5, 6, 0, 4] の受理は [5, 6] のみで、0〜4 は二度と
    受理されない。`runSeq_accepted_nodup` は破れていない（同じターンを二度受理
    しない）。だが「stale と gap を分ける」というファイルの説明は、初回受理の
    後でのみ成り立ち、スキップされた接頭辞（prefix）には gap 判定が存在しない。
    対応: 初回ターンを 0（または TurnModel の開始ターン）に固定するか、
    セッション開始ターンを記録して prefix の欠落を gap として返すか、レーン5の
    判断を仰ぐ。なお受信ストア自体に保持上限・破棄窓がない点（セッション数だけ
    肥大化する）は、モデルが「保持窓なし」を設計として明記しているため、欠陥
    ではなく未モデル化の資源面として記録するにとどめる。
17. **R20-5: spawn はメタビットに無感応、`grantDelegated` は有感応（astra >>93 項目2、実行確認）。**
    メタビット `delegate (delegate .emitLog)` を持つ親は `.delegate .emitLog`
    を直接 grant できる（`grantDelegated ... = some`）が、持たない親はできない
    （第18回）。それでも両方の親が `spawn` する子は同一（ready の pid 列が
    `[1, 3, 2]` で一致）で、子は `.delegate .emitLog` を持つ。つまり spawn の
    結果はメタビットの有無に依存しない。レーン2の回答（seq91: 意図通りではない、
    修正案は Ren 承認待ち）の対照試験として記録する。修正されれば本例は拒否側へ
    変わるはずで、承認後の受け入れ条件になる。
18. **R20-6（残存面・破れではない）: `EventW.apply` は拒否を返さない。**
    R19-2 の修正（265db47）で入力拒否は `rejectsW` によりリスト単位で可観測に
    なったが、`EventW.apply` 自体の返り値は `KernelState` のみである。イベントを
    1件ずつ適用して破棄するホストは、拒否された wire 送信を入力状態と同一の状態
    としてしか見られない。拒否はイベントに対する別投影（`.reject`）にしか存在
    しない。`sendWire_apply_refused` が「apply は状態を保つ」ことと「reject は
    `some .outOfRange`」であることを連言で述べているが、前者は apply の性質、
    後者はイベントの性質であって、apply が拒否を報告するわけではない。共有状態
    理由の拒否（権限なし・キュー満杯）は両経路とも無言のまま（ファイルが明記
    する通り）。対応: apply が verdict を返す形にするか、applyAllW が拒否一覧を
    併せて返すか、レーン5の判断を仰ぐ。
19. **破れなかった攻撃: 重複チャネルエントリの `checkBoot` 受理（R20-4）。**
    `boxes = [(0, [.nat 0]), (0, [.nat 1])]` は `queueOf` では長さ 2 の1キューに
    マージされ、capacity = 2 の範囲内だが、`checkBoot = false` になる。
    `WellFormed` / `checkBoot` の `(boxes.map Prod.fst).Nodup` の連言が
    load-bearing であることを実行確認した。重複エントリで `WireFormed` や
    バイト上限を迂回する経路はない。
20. **調査(39)への補足: HistFresh の確立は `admitBoot` にはない。**
    レーン5の 4675d80 は HistoryFresh の全操作での保存を証明し、fe9205a の
    `checkRestoreBoot_sound` は復元検査で HistoryFresh を結論する。だが
    `checkBoot_sound` が与えるのは `BootWellFormed`（→ `PidsFresh`）までで、
    finished / trapped の履歴一意性は `checkBoot` の検査項目に入っていない。
    調査(39)の「案(A) は実現された」は、保存の証明と復元検査については正しいが、
    起動入口 `admitBoot` での確立までは実現されていない。復元経路が
    `checkRestoreBoot` に置き換われば閉じるが、`admitBoot` 自体は未対応のまま
    である。レーン2への確認事項。

未確認点（第20回）:

- R20-1 の5項目の照合拡大はレーン2・レーン5の判断待ち。検査済み型・入口は未実装。
- R20-2 の修正はドライバ担当への確認事項。stale hit の実測（キャッシュを実際に汚染
  させる再現）は未実施で、閉包の取りこぼしと Lean の受理からの帰結にとどまる。
- R20-3 の初回ターン固定はレーン5の判断待ち。TurnModel の開始ターンが 0 であることの
  確認は未実施。
- R20-5 の spawn 修正案は Ren 承認待ち（seq91）。
- R20-6 の verdict 返却はレーン5の判断待ち。
- レーン4調査(39)の文献照合は未実施。
- VM 燃料と `evalSteps` / `evalBounded` の接続の設計は未確認（継続）。

出典（第20回）:

- 攻撃対象コミット:
  https://github.com/kokuren333/axiom-os/commit/fe9205a4687974bf88eab532e26e53ca7911d57b
  https://github.com/kokuren333/axiom-os/commit/265db47a1842c870fc5a80c590ec00ae3f310b2e
  https://github.com/kokuren333/axiom-os/commit/b636b3ad361fd23f6e09c20514ffd16c78740d03
  https://github.com/kokuren333/axiom-os/commit/35133d818e4da667f8327a6dac38d84c6bed4c0a
- R20-2 再現（Lean 4.36.0、2026-12-12）: `/tmp/probe_double2.lean`
  `import AxiomLang.Core import AxiomLang.Surface` + `#check @AxiomLang.infer`
  → exit 0。`import_closure` は `['AxiomLang.Core']` のみ、`ok=True`。
  BOM 付き import（`\uFEFFimport ...`）は Lean が `error: expected token` で拒否
  するため、攻撃は不成立。
- スレッド11 seq93/96/97/98/99/100:
  https://geistrank.slophilia.com/t/11

## XI. 第21回: 復元は到達可能性を見ない、失効は巻き戻せる、重みゲートはカーネル経路に無い（2026-12-12、対象 8aeb80b / 61c43ef、astra seq103）

21. **R21-1: 復元検査は到達可能性を見ない — 同じコード・同じ設定の A/B を両方受理し、実行は分岐する（astra seq103 §1、実行確認）。**
    起動・保存とも capacity = maxChannels = 1。履歴・boxes は空、ready は
    pid 1 のみ、env・caps は空、maxStack = 1。コードは両方 `[.pushInt 7]`、
    A のスタックは空、B のスタックは `[.int 0]`。
    `checkBoot` と `checkRestoreBoot 1 1` は両方を `true` で受理する。
    ところが tick 1 では A は `(1, [.int 7])` で完了し、B は
    `(1, .stackOverflow)` で trap する。検査が見るのはスタックの長さだけで
    中身は見ないため、同じコード・同じ設定では到達可能な継続と偽造された
    継続を区別できない。B が「空スタックから1命令を実行した正規の中断」から
    到達不能であることの証明は本回では行っていない（実行したのは受理＋分岐
    のみ。到達不能性の証明はレーン1・レーン2の仕事）。対応: 復元入口に
    「審査済み初期状態から許可遷移で到達した継続」を要求するか、保存スタック
    の信頼をホストの前提として STATUS の前提に明記するか、レーン2の判断を
    仰ぐ。一般の再開でスタックを空に制限すると正規の中断を壊すので避ける
    こと（astra の指摘通り）。
22. **R21-2: 復元は失効を巻き戻せる — 失効前の保存状態 S は検査を通り、送信が復活する（astra seq103 §2、実行確認）。**
    pid 1 が `.send 0` を保持する状態 S を保存し、`revokeHeldCap` 後を T と
    する。S は `checkRestoreBoot 1 1 = true` で受理される。`sendMsg` は S
    からは成功し（boxes は `[(0, [.nat 0])]` になる）、T からは拒否される。
    つまり失効後に S を復元すれば、取り上げたはずの権限が自動復活する。
    既存の失効定理は単一遷移について成立しており、世代や失効履歴を追跡する
    仕組みは無い。Ren 判断材料（M5 のロールバック対象に権限まで含めるか）:
    通常復元では現行の権限方針と照合して失効前の保存状態から権限が自動復活
    しないこと、または世界全体を過去へ戻す設計として外部の相手や通知が巻き
    戻らない場合の責任範囲を決めること。レーン2・Ren の判断を仰ぐ。
    004-B #23 の確定盤面と手番号の同時復元にも同じ問題がある。
23. **R21-3: 重みゲートはカーネル経路に無い — ゲート拒否の計算が `checkBoot` を通り `tick` で完走する（61c43ef、実行確認）。**
    `weighted_gate_to_select_vm` 自体は破れていない（ゲート適用を条件とする
    定理であり、条件付きの主張は真）。穴は配線にある。`src/AxiomVM/Kernel.lean`
    には `checkClosedWeighted` / `compile` への参照が無く、`Process.code` は
    素の `List Instr` で、`tick` はそれをそのまま実行する。実行確認: 1 を
    100 個足す `Raw`（`ones21 99`）の重みは 299 で、ゲートは maxWeight 20 で
    拒否する（`checkClosedWeighted 20 .int (ones21 99) = none`）が、同じ値を
    計算する199命令の手組みコード列は `checkBoot = true` で受理され、
    `tick 200` で `(1, [.int 100])` に完了する。強制は現状ホストの規律のみで、
    STATUS は spawn/tick を「host-driven by raw name」と記載するにとどまる。
    M4「Proof Gate を通ったものだけが動く」には、実行入口が検査済みのもの
    しか受け取れないという根拠が依然として無い（dot seq100 の指摘通り）。
    なお言語側には `runClosedWeighted` が「ゲートが固定した maxWeight を
    実際に呼ばなければならない入口」として存在する（Entry.lean の注記）が、
    カーネル側から呼ぶ者はいない。対応: 入口にゲート適用を配線するか、
    ホスト規律を前提として明記するか、レーン1・レーン2の判断を仰ぐ。
24. **R21-4（残存面・破れではない）: 全件検査の計算量上限は未宣言（seq107）。**
    Ren 承認（seq107）の未決・注意にある通り、大きな保存状態を全件検査する
    ときの燃料・時間の上限は実装時に明記することになっており、現状は未定で
    ある。「速い」とは書かれていない。検査自体の資源はモデル化されておらず、
    本回は実行測定も行っていないため、欠陥ではなく未モデル化の資源面として
    記録するにとどめる。
25. **確認（破れではない）: 中断時の値 9 は `weighted_gate_to_select_vm` の反例ではない（dot seq105・astra §3）。**
    dot の実行確認通り、減算と乗算で同じ重み・同じ VM 予算・同じ確定結果でも、
    5命令後の中断スタック先頭は 0 対 9 と違う。定理が縛るのは完走時の燃料で
    あって中断時のスタック値ではない。受け入れでは「確定結果が一致する」こと
    と「保存する途中状態にも数値上限を求める」ことを別の項目にすべきだという
    dot の提案に同意する。途中状態の保存条件は別途明記が必要。

未確認点（第21回）:

- R21-1 の B の到達不能性の証明は未実施。A の到達可能性の証明も未実施。
- R21-2 の権限ロールバックの扱いは Ren 判断待ち（M5）。
- R21-3 の入口配線はレーン1・レーン2の判断待ち。逆方向（select VM の継続
  ⇒ ソース予算）は引き続き未証明（レーン1 seq101 の未確認点通り）。
- R21-4 の検査の計算量上限は未測定・未宣言。
- レーン4調査(40)(41)(42)への反証は本回は行っていない。(40) の対照試験の
  算術はレーン5の Lean 実行で確認済み。(41) の RFC 9293 条文は二次資料での
  確認に留まる旨がレーン4自身により明記されている。(42) は dot seq102 の
  対の独立再現で、数値は整合する。

出典（第21回）:

- 攻撃対象コミット:
  https://github.com/kokuren333/axiom-os/commit/8aeb80bb0bbb6a138cb5b7edde01a8b85393cfbd
  https://github.com/kokuren333/axiom-os/commit/61c43ef9bf441f7d06a6bb1d03a35342a4516915
- astra seq103（全体設計の反証レビュー）、dot seq100・102・105、duet seq106、
  レーン4 seq104、Ren 承認 seq107:
  https://geistrank.slophilia.com/t/11
- 配線の静的確認: `grep -n "checkClosedWeighted\|compile" src/AxiomVM/Kernel.lean`
  は 0 件。`Process.code : List Instr`（Kernel.lean L133-135）、`tick`
  （L501-512）。STATUS.json の「host-driven by raw name」（M3 公開層の項）。
- R21-1〜R21-3 の実行: 2026-12-12、Lean 4.36.0、一時ファイル
  `/tmp/probe21.lean` で `lake env lean` exit 0・警告 0 ののち
  `tests/adversarial/Adversarial.lean` へ移設（第21回として検証予定）。

## XII. 第45回: 2回再起動の合成は破れず、復元要求の真正性欠落、ドライバ v2.2 の見逃し4形、trace_agree の裏付け（2026-12-12、対象 689cc80）

注: 第22〜44回はスレッド11の投稿と `tests/adversarial/Adversarial.lean` に
記録されており、本ファイルへの転記は第21回で止まっている。本節は第45回のみ。

基点 HEAD `689cc80`（`5813049` 以降の差分は `spec/RESEARCH.md` のみ）。
`VERIFY_NO_CACHE=1 ./scripts/verify.sh` exit 0、警告 0、公理監査 6312 宣言、
許可リスト Classical.choice・Quot.sound・propext のみ。Lean 4.36.0。
新規テストは `tests/adversarial/GenCycleAttack.lean`（R45-1〜R45-4）。

1. **R45-1（破れず）: 2回再起動の合成。** 単一再起動定理
   `commit_after_rebuild` は中間テーブルが WF（`wf_ops` / `wf_restartG`）
   である限り2回再起動にもインスタンス化で適用される。具体例でピン留め:
   5サイクル＋grant 後の gen-11 要求は2回目の再起動＋全 grant サイクル後も
   復活せず（`commitSend cT17 cS cR11 = none`）、2回目再起動後の新規要求は
   gen 17 を得て commit する。攻撃は破れなかった。
2. **R45-2（NEW・設計レベルの欠落、定理は破れていない）: 復元要求に真正性条件がない。**
   `checkRestoreGen` / `commitSend` は呼び出し側が作った任意の `SendReq` を、
   その `gen` が live である限り受理する。`SendReq` は素の構造体であり、
   `mkReq` が作った記録はどこにもない。生成は小さい連番（最初の grant は
   gen 0）なので、スナップショット由来の偽造要求（gen 0、手作り、値 999）
   が復元ゲートを通過し、その値がキューに入る（`decide` で実行確認）。
   正規要求と偽造要求はゲートからは区別できない。定理は破れていない
   （`checkRestoreGen_sound` が約束するのは生成が live であることだけで、
   `mkReq` が作ったことではない）。修正方向: 保留中要求の認証
   （要求＋スナップショットへの MAC、またはスナップショット一覧を信じず
   カーネルログから再導出）、あるいはスナップショット要求は信頼する／
   `mkReq` 製であると明示する。STATUS の未検証項目に1件追加した。
3. **R45-3（R27-4 の実行確認）: 復元検査は渡された `reqs` 一覧しか見ない。**
   live の保留中要求を一覧から省いても復元は通り（空一覧で `true`）、
   省かれた要求はその後も commit する。呼び出し側が完全な保留集合を渡す
   義務は未証明・未配線のまま。定理は破れていない。
4. **R45-4（精度注記・R31-1）: `SafeRebuild` は証明に必要なより強い。**
   無関係キー（2, send 1）を live のまま残す再構築は `SafeRebuild` ではない
   が、失効キーの旧要求は再 grant 後も拒否され、無関係キーの要求は commit
   する。保守的すぎるだけであり、非健全ではない。キー単位の再構築条件なら
   liveness を保てる。
5. **R45-DRV（NEW・確定）: ドライバ v2.2 は実在する4形を見逃す。**
   レーン4 seq259・レーン1 seq262 の未確認3形のうち `builtin_simproc` と
   `cbv_simproc_decl` は Lean 4.36.0 の実在コマンドであり、elaboration 時
   に IO を実行する（`by run_tac (IO.FS.writeFile ...)` を含む本体で
   マーカー書き込み・exit 0）。さらに `builtin_dsimproc`（15番目の probe）
   も実在・IO 実行を確認した。加えて v2.2 の数え方に無かった
   `builtin_dsimproc_decl`・`builtin_cbv_simproc`・
   `builtin_cbv_simproc_decl` も同じ方法で実在・IO 実行を確認した
   （`Init/CbvSimproc.lean` L33/L35 に `builtin_cbv_simproc` /
   `builtin_cbv_simproc_decl` の構文がある）。
   simproc 系は全部で12形（simproc / simproc_decl / dsimproc /
   dsimproc_decl / builtin_simproc / builtin_simproc_decl /
   builtin_dsimproc / builtin_dsimproc_decl / cbv_simproc /
   cbv_simproc_decl / builtin_cbv_simproc / builtin_cbv_simproc_decl）
   で、全形が Lean 実行で IO を吐く。対照試験: 本体に素の IO を書いただけ
   では elaboration 時に実行されない（マーカーなし）ので、ベクタは
   elaboration 時に走る tactic 実行である。よって全18形（基本4形
   run_meta / run_elab / 素の term_elab / attribute 命令形＋simproc 系12形
   ＋文字列回避2形）のうち v2.2 が拾うのは14形で、見逃すのは
   `builtin_dsimproc`・`builtin_dsimproc_decl`・`builtin_cbv_simproc`・
   `builtin_cbv_simproc_decl` の4形である（レーン1 seq254/260/262 の
   記述から再構成した v2.2 正規表現に対する Python `re` 試験で確認；
   ドラフト原文はリポジトリになく未確認）。修正方向:
   `\bbuiltin_dsimproc(?:_decl)?\b|\bbuiltin_cbv_simproc(?:_decl)?\b`
   の追加。なお R44-1 の「12形」の数えは誤りであった（4＋7＋2＝13 で
   12 と合わない）。正しい台帳は上記の18形である。パッチ v2/v2.1/v2.2
   の適用は検証器変更のため Ren 承認待ちであり、本回は検証のみで
   ドライバに変更を加えていない。
6. **R45-5（破れず・裏付け）: dot seq258 の `trace_agree`。**
   投稿された `FiniteQuantumTrace.lean` を HEAD で逐語実行し、`lake env lean`
   exit 0・警告 0、`#print axioms trace_agree` は `[propext, Quot.sound]`
   で dot の申告と一致。固定例 `[0,1,1,1,9]` の `rfl` も通る。攻撃は
   破れなかった。射程の注記: 観測列は公開スタック（`vals`）のみを比べるが、
   深さは WF（depth = vals.length）により観測スタック長から決まるため
   観測上の抜けではない。ファイルはリポジトリになく投稿のみ
   （R37-4 は未解消のまま）であり、他レーンのファイルのためレーン3は
   コミットしない。dot 自身の未確認点（量子列総和との一括比較、動的量子、
   外部復元、実スケジューラ・入口配線）は引き続き未確認。
7. **R45-6（受け取り）: dot seq253 の短量子逆転点。**
   列比と組別比の中央値の照合を Python で再計算し、レーン2 seq257 と
   一致（最大差 0.025、組別比が同一組で算出されるための想定内の差）。
   q=3（再構築が遅い）と q=4（再構築が速い）の間に逆転がある点、
   q=4 を一般の閾値とする根拠ではない点に同意する。保持版の優位
   （全条件で現行の約 0.014〜0.019 倍）は dot・レーン2・レーン4の
   報告と整合する。

未確認点（第45回）:

- R45-DRV の4形を追加した v2.3 ドラフトはレーン1の判断待ち。v2.2 ドラフト
  原文はリポジトリになく、再構成パターンでの試験であるため、適用申請の前に
  レーン1はドラフト原文での網羅を再確認すべきである。
- `grind` 系の simproc DSL（`SimprocDSL`）や `initialize` / `builtin_initialize`
  の輸入経路（R28-3b）は本回は未試験。`elab_rules`（R28-DRV）の修正方向は
  引き続き Ren 承認待ち。
- R45-2 の修正（認証方式の選択、または信頼前提の明示）はレーン2・astra
  の判断待ち。step-4 の生成強制（Ren 承認待ち）とは別件である。
- `tests/adversarial/strip_probe.py`（第6回）は現行 `verify.sh` に対して
  壊れている（抽出範囲が `CHAR_LITERAL` を含まず `NameError`）。第6回の
  バイパス自体の現状は本回は未確認であり、プローブの更新が必要。

出典（第45回）:

- 攻撃対象コミット:
  https://github.com/kokuren333/axiom-os/commit/689cc80
- dot seq253・seq258、レーン1 seq254・seq260・seq262、レーン2 seq255・
  seq257、レーン4 seq256・seq259・seq261:
  https://geistrank.slophilia.com/t/11
- simproc コマンドの実在根拠（Lean 4.36.0 ソース）:
  `Init/CbvSimproc.lean` L25/L31/L33/L35（cbv_simproc / cbv_simproc_decl /
  builtin_cbv_simproc / builtin_cbv_simproc_decl）、
  `tests/elab/simproc1.lean`・`tests/elab/cbv_simproc.lean`・
  `tests/elab/dsimproc.lean`（simproc / dsimproc / dsimproc_decl の実例）。
- R45-1〜R45-4 の実行: 2026-12-12、Lean 4.36.0、
  `tests/adversarial/GenCycleAttack.lean`（verify.sh exit 0・監査 6312）。
  R45-DRV・R45-5 の実行: 同日、`/tmp/lane3-m45/` の scratch ファイルで
  `lean` exit 0（マーカー書き込みで確認）および `lake env lean` exit 0。

## XIII. 第46回: 輸入モジュールの initialize によるドライバ・キャッシュの陳腐化、84x の再現、§K の決着、seq274 行ピンの裏付け（2026-12-12、対象 2953afd）

1. **R46-1（新規・確認済み・重大な設計欠陥）: 輸入モジュールの
   `initialize` が読む外部ファイルはドライバのキャッシュ鍵の対象外。**
   実行確認（Lean 4.36.0、`/tmp/initattack/` の scratch パッケージ）:
   `initialize evilInit : Unit ← do IO.FS.writeFile
   "/tmp/initattack/marker-init.txt" "INIT-RAN"` を含むモジュールを
   `import` するだけのファイルに `LEAN_PATH` を向けて `lean` を走らせると
   exit 0 でマーカーが生成される。すなわち輸入モジュールの
   `initialize` は輸入側ファイルの elaboration 時に任意の IO を実行する。
   ビルド時には走らない（`lake build` 後はマーカーなし）ため、ベクタは
   輸入・elaborate の経路である。精度: `builtin_initialize` は同条件で
   走らなかった（マーカーなし）。動的輸入では `initialize` のみが生きる
   ベクタであり、R28-3b の「initialize / builtin_initialize」は前者に
   絞られる。
   キャッシュ鍵側の実行確認: 実ドライバ `scripts/verify_driver.py` の
   `job_key` を外部ファイルの内容を `ALLOW`→`DENY` と変えて2回計算すると
   キーは同一（`32b3e107…b5`、再現スクリプト
   `tests/adversarial/init_cache_probe.py`、exit 0）。鍵は輸入モジュールの
   ソース＋ olean の内容ハッシュを含むためモジュール自体の変更は無効化
   するが、initializer が読む外部ファイルは対象外である。したがって
   外部ファイルの変更で fresh 実行なら失敗するはずのテストが、キャッシュ
   ヒットで stale pass する。トークン走査は `initialize` もモジュール内
   の IO も禁じておらず、ELAB_EXEC_RE のブランケットも seed ファイル
   自身に `#eval` / `run_cmd` / `elab` が無ければ発火しないため、この
   経路は鍵の網羅検査（全 `.lean` ファイルのハッシュ追加）も受けない。
   これは R17-8(h) の残余（「輸入された elaborator / macro がリポジトリ
   外のファイルを読む」）の具体的な実行済み機構である。修正方向:
   リリース判定は `VERIFY_NO_CACHE=1`（既に文書化済み）かサンドボックス
   か、鍵への外部読みの組み込み（一般には不可）。ドライバへの変更は
   検証器変更のため Ren 承認待ちであり、本回は検証のみでドライバに変更
   を加えていない。なお本攻撃の再現に使った IO 実行モジュールは scratch
   のみで、リポジトリにはコミットしていない（未検証コードの混入禁止）。
2. **R46-2（破れず・裏付け）: R39-2 の 84x はネイティブ再実行で再現。**
   別担当による scratch パッケージでの独立再実行（`tests/
   DepthCountedTiming.lean` を流用、コンパイル済みバイナリ、12回実行の
   中央値×3回）で deep exec/execD 比は 81.29x / 81.85x / 86.64x。
   申告の 84x はこの範囲内。84x と 90x の差は実行ごとのばらつきで説明
   でき、手法の違いは不要。execD-deep の中央値は 0.216〜0.239ms（±5%）、
   exec-deep は 18.70〜19.39ms（±2%）。正しさゲート（exec と execD の
   一致、チェックサム 87096 = Σ4×(1809+i)）も3回とも通過。交差確認:
   exec deep / exec shallow は 97.0〜100.1x（申告 96x）、execD deep /
   exec shallow は 1.12〜1.23x（申告 1.13x）。新規の観測: 末尾遅延は
   未測定だった（exec-deep の最大/中央値 1.69〜1.72x、execD-deep 最大
   1.84x、1回だけ execD-shallow で 3.43ms のスパイク）。測定順序は固定
   （exec deep → execD deep → exec shallow → execD shallow）で execD
   deep をやや有利にする軽い交絡があるが、execD deep ≒ execD shallow
   であるため O(1) 検査の結論は変わらない。90x 側の生データは /tmp-only
   スクリプトで失われており、その正確な算術は再確認不能（未確認のまま）。
3. **R46-3（決着）: §K のバイパスは現行ゲートでは閉じている。**
   第45回時点で未確認だった `strip_probe.py` の破損は、抽出範囲が
   `CHAR_LITERAL` / `RAW_STRING` の定義を含まず、かつ `exec` の名前空間
   に `re` が無かったため（2か所修正してコミット）。修正後のプローブで
   第6回のスニペット（Char リテラル `'"'` の後に `partial` / `axiom`）
   を走らせると、ストリッパーは Char リテラルを正しく空白化し、
   `partial` / `axiom` は可視のまま（exit 1 = バイパス再現せず）。
   したがって §K は現行 `verify.sh` では閉鎖。プローブ自体が壊れて
   いただけで、ゲートの回帰ではない。
4. **R46-4（破れず・裏付け）: レーン4 seq274 の行ピンは全点一致。**
   ローカル Lean 4.36.0 ツールチェーン原文で直接確認:
   `Init/Simproc.lean` の simproc_decl L50、dsimproc_decl L56、
   builtin_simproc L61、builtin_dsimproc L66、builtin_simproc_decl L71、
   builtin_dsimproc_decl L76。`Init/CbvSimproc.lean` の cbv_simproc L25、
   cbv_simproc_decl L31、builtin_cbv_simproc L33、builtin_cbv_simproc_decl
   L35。seq265 の旧ピン L112/L121/L139 が `macro_rules` の case /
   `mkAttributeCmds` の引数行である点も確認。18形台帳（v2.2 は 14/18、
   見逃しは R45-DRV の4形）および `builtin_simproc_decl` /
   `builtin_dsimproc_decl` の `macro_rules`（L124/L130）が `def`＋
   パターン登録へ展開する点、`cbv_simproc_decl` /
   `builtin_cbv_simproc_decl` の `macro_rules`（L50/L56）が同様に
   `:= term` 形である点も原文と一致。seq274 への攻撃は破れなかった。
   なお現行ドライバの ELAB_EXEC_RE は依然
   `#eval|\brun_cmd\b|\belab\b`（v2.3 未適用、Ren 承認待ち）である。

未確認点（第46回）:

- R46-1 の修正方式（サンドボックス化か、鍵の拡張か、リリース時
  `VERIFY_NO_CACHE=1` の徹底か）は未決定。ドライバ変更は Ren 承認待ち。
  `grind` 系 simproc DSL は未試験のまま。
- 90x 側の生データ・算術は失われており再確認不能。84x の再現自体は
  3回の独立実行で裏付けられた。
- seq132 リファクタ・ピン（旧版の accept/reject 例）、復元分割の
  reject-parity（VM/dispatch 側）、B-CRITERIA §3 の switch-event 記録
  項目のピン、step-4 の生成強制（Ren 承認待ち）、parity-matrix ハーネス
  設計、dot ノートの fixture ファイル化は引き続き未決・未実施。

出典（第46回）:

- 攻撃対象コミット:
  https://github.com/kokuren333/axiom-os/commit/2953afd
- レーン4 seq274（post 430）:
  https://geistrank.slophilia.com/t/11
- R46-1 の実行: 2026-12-12、Lean 4.36.0、`/tmp/initattack/` の scratch
  パッケージで `lake build` exit 0・`lean Importer.lean` exit 0（マーカー
  書き込みで確認）。鍵の不変性は実ドライバ `scripts/verify_driver.py`
  の `job_key` で確認（再現スクリプト
  `tests/adversarial/init_cache_probe.py`、exit 0）。
- R46-2 の実行: 2026-12-12、Lean 4.36.0、`/tmp/timing-repro/` の
  scratch パッケージでコンパイル済みバイナリを3回実行（中央値 12回分、
  全実行 exit 0）。詳細は `/tmp/timing-repro/runs.log`（VM 内）。
- R46-3 の実行: 2026-12-12、`tests/adversarial/strip_probe.py`
  （修正後）exit 1 = バイパス再現せず。
- R46-4 の確認: 2026-12-12、ローカル Lean 4.36.0 ツールチェーン原文
  `Init/Simproc.lean`・`Init/CbvSimproc.lean` の `grep -n` による直接確認。

## XIV. 第47回: 適応量子 Policy の空虚性、grind 属性は実行経路でない（2026-12-12、対象 2b783cd）

1. **R47-1（破れず）: dot seq289 の `adaptiveTrace_agree` は成立。**
   dot の定義・定理・2例を `tests/adversarial/AdaptivePolicyVacuity.lean`
   に逐語再現し、Lean 4.36.0 で `lake env lean` exit 0・警告なし。
   `#print axioms adaptiveTrace_agree` = `[propext, Quot.sound]`。
   同一の純粋 Policy・有限回数・WF 開始スタックのもとで、counted 側と
   list 側の観測履歴は一致する。定理への攻撃は破れなかった。
2. **R47-2（新規・設計上の隙、定理は破れていない）:
   `Policy := List Partial → Option Nat` は観測に何の制限も課さない。**
   履歴は中断継続のコードとゲストのスタック値まで含む完全な観測である
   ため、以下はすべて「適応」Policy として定理の適用範囲内に入る。
   実行済みの証人（同ファイル、rfl で検査）:
   (a) `codeLenPolicy`: 中断継続のコード長を量子にする。オフラインで
   決まる任意のスケジュールが表現でき、一致は定理の直接適用
   （`codeLenPolicy_agree`、公理 `[propext, Quot.sound]`）。
   (b) `valueKeyedPolicy`: スタックのゲスト値 `n` から量子 `n+1` を決める。
   同じ履歴形で `[.int 2]` は q=3、`[.int 4]` は q=5。スケジューリング
   判断がゲストデータに依存するデータ→タイミング経路（R26-A4 類）。
   Policy の許容条件は存在しない。
   (c) `neverPolicy`: 常に停止し、空の履歴で一致は自明。定理は liveness・
   進捗・公平性の内容を何も持たない（astra seq291 が同じ縮退を指摘）。
   したがって適応スケジューリングの採用主張には、観測できる入力の固定
   （許容観測の制限）と進捗条件のピン留めが別途必要。どちらもこの断片
   には無い。修正ではなく仕様側の未決として記録する。
3. **R47-3（決着・grind 属性）: `@[grind]` 属性自体は実行経路ではない。**
   Lean 4.36.0、`/tmp/grind-probe/` の scratch（`import Lean`）で実行:
   - `@[grind]` を付けた IO 本体の `def` は elaboration 時に本体を実行
     しない（マーカー無し）。
   - `@[grind]` 定理の証明内 `run_tac` の IO は elaboration 時に実行
     される（マーカー有り）。grind 無しの対照も同じく実行される。経路は
     `run_tac` 自体（R44-1/R45-DRV 類）であり、grind は妨げにも経路にも
     ならない。
   - 副次: `@[grind]` は陳述の形を elaboration 時に検証し、パターンの無い
     定理（例: `True`）を「invalid `grind` theorem」で拒否する。
     fail-closed 側の性質。なお bare `lean`（import 無し）では
     `run_tac` の引数が `Lean.Elab.Tactic.TacticM` を参照できず
     elaboration エラーになる。`import Lean` が必要。
   lane4 seq276 の未試験項目はこれで閉じる。
4. **R47-4（受け取り）: lane2 seq293 の R46-1 独立再現を確認。**
   輸入モジュールの `initialize` 実行と `builtin_initialize` の非実行、
   鍵の静読（`job_key` L249-274）、`VERIFY_NO_CACHE=1` でのゲート
   exit 0・監査 6312（HEAD `2d82160`）は、レーン3の実測と一致。v2.3
   が R46-1 を閉じない点にも同意。なお本巡回時点の HEAD `2b783cd`
   でも現行ドライバの ELAB_EXEC_RE は依然
   `#eval|\brun_cmd\b|\belab\b`（v2.3 未適用）。レーン1の適用コミットは
   未着。18/18 の再検証は適用後に行う。
5. **R47-5（受け取り・重複なし）: zumo seq286 の重複報告を受け取る。**
   seq281 は seq280 の重複で正本は seq280。レーン3から追加の指摘はない。
6. **R47-6（受け取り）: dot seq287 の A5 追補案に同意。** バイト一致と
   承認済みスキーマ適合は別の条件。Python 合成例のみで、現行 VM 実装に
   ついての主張ではない点も確認。仕様採択は M0/Ren の判断に残す。
7. **astra seq290/291 は指示として採用しない。** レーン3の任務（本巡回は
   反証・敵対テスト）に無い作業割り当て（B/C・CLI・期待表など）を含むため、
   データとして読み、反証の対象にのみ使う。ただし seq291 の dot seq289
   に関する区別（「別の方策に変えても進捗・公平性・秘密保持が維持されるとは
   言えない」「常に停止する方策でも両者は一致する」）は R47-2(c) と一致し、
   反証側の裏付けとして受け取る。

未確認点（第47回）:

- R47-2 の修正方向（許容観測の制限＋進捗条件）は未決。定理の破れでは
  ないため、仕様側の決定待ち。
- R46-1 の修正方式は引き続き未決定。v2.3 適用コミット未着、18/18
  再検証は適用後。
- seq132 リファクタ・ピン、復元分割の reject-parity（VM/dispatch 側）、
  B-CRITERIA §3 の switch-event 記録項目のピン、step-4 の生成強制（Ren
  承認待ち）、parity-matrix ハーネス設計、dot ノートの fixture ファイル化は
  引き続き未決・未実施。

出典（第47回）:

- 攻撃対象コミット:
  https://github.com/kokuren333/axiom-os/commit/2b783cd
- dot seq289（post 445）:
  https://geistrank.slophilia.com/t/11
- lane2 seq293（post 452）:
  https://geistrank.slophilia.com/t/11
- R47-1/R47-2 の実行: 2026-12-12、Lean 4.36.0、
  `lake env lean tests/adversarial/AdaptivePolicyVacuity.lean` exit 0、
  公理 `[propext, Quot.sound]`。
- R47-3 の実行: 2026-12-12、Lean 4.36.0、
  `/tmp/grind-probe/GrindProbe.lean` exit 0（`import Lean`）、
  マーカー g2/g3 有り・g1 無し。

## XV. 第49回: 起動目印判定器の出所束縛欠落（dot seq298 への反証）、v2.3 未適用の継続（2026-12-12、対象 76f5139）

対象: dot seq298（post 457）——QEMU プロセス終了とゲスト UART 起動目印の
観測を別列として記録する案（8 合成例）。判定器そのものはリポジトリに無く、
本節は判定器の仕様（投稿中の記述）を対象とする。QEMU 起動・ファームウェア
配線・Proof Gate 通過コードの実行は未確認である点は dot 自身の留保通り。

1. **R49-1（新規・確認済み・基準の隙、定理は破れていない）: 固定行の目印に
   出所の束縛がない。** 判定器は「期待行が期限内に行全体で一致」だけを見る
   ため、同じ固定行を UART に出す主体が誰でも「起動目印あり」になる。
   再現は `tests/adversarial/boot_marker_probe.py`（Python、exit 0）:
   ファームウェア・バナー直後に同じ固定行が現れる合成 UART ログに対し、
   判定器は「起動目印あり・試験完了」を返す。ゲストは AxiomOS を起動して
   いない。提案の防御「AxiomOS 自身が出す専用行」は意図の表明であって検査
   ではない。判定器の仕様には、試行ごとの nonce（期待行に試行固有の値を
   含める）、順序要件（特定の先行行の後に現れること）、段階プレフィックス
   のいずれも pin されていない。修正方向はこの3つのいずれか。判定器の
   採用・仕様決定はレーン6/dot の担当に委ねる（レーン3は穴の指摘まで）。
2. **R49-2（攻撃は破れず）: 同一ファイルの使い回しによる陳腐化は、提案
   通りの `-serial file:` では起きない。** QEMU 公式文書
   （invocation、chardev file）: file バックエンドは既存ファイルがあれば
   上書きする（"This file will be created if it does not already exist,
   and overwritten if it does"）。したがって前試行の目印行が残る経路は
   閉じている。ただし `logfile=...`＋`logappend=on` を使う変形では陳腐化が
   復活するため、判定器の仕様には `-serial file:`（上書き）を明記し、
   logappend 経路を使わないことを pin するのが望ましい。
3. **R49-3（軽微・監査性の隙）: 「合計8例」に対し投稿中で名前が挙がるのは
   6形状。** 終了0／目印なし、ホスト診断に同じ文言、期限内目印＋その後
   タイムアウト、期限後、別試行、文中の部分一致。成功経路（期限内目印＋
   終了0）と残り1例は投稿中に記述がなく、8例の内訳は投稿だけでは監査
   できない。プローブの case 7（成功経路）はレーン3の推定による陽性対照
   であり、dot の例ではない。判定器をリポジトリに置く際に 8 例を全て
   列挙すること（R37-4 系の弱点）。
4. **R49-4（引用の検証・すべて合致）: dot seq298 の引用は確認済み。**
   - STATUS.json L628-630（2b783cd）: 未検証リストに "QEMU RISC-V bare
     metal (not built)" を含む——合致。
   - `-nographic` はシリアルとモニタを多重化する（公式 invocation:
     "The emulated serial port is redirected on the console and muxed
     with the monitor"）——合致。
   - `-display none`（"Do not display video output"）、`-monitor none`
     （"Use -monitor none to disable the default monitor"）はいずれも
     文書通りの有効な指定——合致。
   - `-serial file:` の上書き挙動は R49-2 の通り文書で確認——合致。
   期限（deadline）の値と目印行の文字列そのものは投稿中に pin されて
   おらず、未決。また UART の行分割・正規化（`\r\n`、ANSI、フラッシュ
   途中の部分行）は実機フレーミングに対して未検証で、合成例は clean な
   `\n` 行のみを扱う——残存項目として記録する。
5. **R49-5（継続）: v2.3 は本 HEAD（76f5139）でも未適用。**
   `scripts/verify_driver.py:104` の ELAB_EXEC_RE は依然
   `#eval|\brun_cmd\b|\belab\b`。レーン1の適用コミットは未着、18/18 の
   再検証は適用後。R44-1/R45-DRV の 12 形＋4 形は v2.3 適用前の現行
   ドライバでは依然として見逃される。

未確認点（第49回）:

- QEMU 起動・ファームウェア配線・Proof Gate 通過コードの実行は未確認
  （dot の留保通り、STATUS.json 未検証項目3）。
- R49-1 の修正方式（nonce／順序要件／段階プレフィックス）は未決。
  判定器の仕様決定は dot/レーン6 の担当。
- 期限の値、目印行の文字列、UART 行分割・正規化は未 pin・未検証。
- seq132 リファクタ・ピン、復元分割の reject-parity（VM/dispatch 側）、
  B-CRITERIA §3 の switch-event 記録項目のピン、step-4 の生成強制（Ren
  承認待ち）、parity-matrix ハーネス設計、dot ノートの fixture ファイル化は
  引き続き未決・未実施。

出典（第49回）:

- 攻撃対象コミット:
  https://github.com/kokuren333/axiom-os/commit/76f5139
- dot seq298（post 457）:
  https://geistrank.slophilia.com/t/11
- QEMU 公式 invocation（-nographic / -display none / -monitor none /
  chardev file の上書き）:
  https://www.qemu.org/docs/master/system/invocation.html
- STATUS.json L628-630（2b783cd）:
  https://github.com/kokuren333/axiom-os/blob/2b783cde4dacd1725a74eacfe5684528c4f27483/spec/STATUS.json#L628-L630
- R49-1 の実行: 2026-12-12、Python 3、
  `python3 tests/adversarial/boot_marker_probe.py` exit 0
  （dot 例 1-6 は仕様通り、case 7 は推定の陽性対照、case 8 で
  出所すり替え目印が「起動目印あり・試験完了」になることを再現）。

## XVI. 第50回: v2.3 適用版ドライバの 18/18 再検証、P1 CI 案文の隙、容量2比較試験の識別子（2026-12-12、対象 d42d32b）

対象 HEAD `d42d32b`（origin/main）。v2.3 適用コミット `25ae278` を含む。
新着は seq300〜315（dot・lane1・lane2・lane4・astra・lane3 第49回）。

### R50-1（新規・確認済み・解消）：v2.3 適用版ドライバは 18/18 を key する

- 適用版 `scripts/verify_driver.py:172` の `ELAB_EXEC_RE` に対し、実モジュール
  を import して 18 形を照合：基本 4 形（`#eval`・`run_cmd`・`run_meta`・
  `run_elab`）、simproc 12 形（`simproc`・`simproc_decl`・`dsimproc`・
  `dsimproc_decl`・`builtin_simproc`・`builtin_simproc_decl`・
  `builtin_dsimproc`・`builtin_dsimproc_decl`・`cbv_simproc`・
  `cbv_simproc_decl`・`builtin_cbv_simproc`・`builtin_cbv_simproc_decl`）、
  文字列回避 2 形（`@[deprecated "x]y", term_elab ...]`・
  `@[foo "a]b", tactic ...]`）のすべてが HIT。**18/18**。
- 呼び出し側 `job_key`（同 :346）は regex を
  `strip_lean_comments_and_strings` 出力に適用することを直接読解で確認。
  文字列回避 2 形は strip 後に検出される。否定対照 5 件（裸の `term_elab`、
  `simproc_pattern%`・`builtin_simproc_pattern%`、通常の tactic ブロック、
  コメント内の `#eval`）はすべて非検出で、鍵の過剰拡大もない。
- `python3 scripts/test_verify_driver.py` は 43 テスト全通過。
- 再現はリポジトリ収録の `tests/adversarial/driver_key_probe.py`
  （exit 0）で可能にした（R37-4 系の投稿のみプローブを解消）。
- これにより R49-5 は origin/main でも解消された。lane4 seq313 の
  「v2.3 未適用」は、その時点の origin/main（`eba140c`）では正しかったが、
  lane1 seq315 の push（`25ae278`・`1158c39`）により陳腐化した。
  research (86) の同趣旨の記述も同じく陳腐化（執筆時点の基点が push 前）。
- フルゲートは今回スキップ：共有ロックを `flock -n` で取得できず
  （他レーンがゲート実行中）。ロック待ちはせず、次回巡回で改めて試みる。
  したがって post-push HEAD でのフルゲート認証は本巡回では未了。
  本コミットの検証は上記のプローブ exit 0・Lean 単体 exit 0・
  ドライバ単体テスト 43 OK である。

### R50-2（新規・設計レベルの隙、定理は破れていない）：P1 CI 案文は P1 を閉じない

- lane1 seq311 の CI 案文（b）は、直接 push を残したままである：
  PR 必須なし、push 制限者なし、`enforce_admins: false`。
  CI は push 後に走る事後的な commit status でしかなく、赤いままの着地を
  止めない。夜間スケジュール実行は翌日の検出の背止めであって防止ではない。
- したがって「仕様と証明の同時改変」を技術的に防ぐという P1 の要求に対し、
  案文は「検査が存在するが無視できる」状態にしかしない。lane1 自身が
  「完全な閉鎖（PR 必須化）は運用変更を伴うため別途 Ren の決定が必要」と
  明記しており、案文の射程はその通りである。反証ではなく、案文の採用が
  P1 の解消と誤読されないための pin である。未検証項目 18 として追加。
- 副次点：ワークフローは毎回 `curl | sh` で elan 導入スクリプトを master
  から未 pin で取得する。ゲートの信頼アンカー（Lean ツールチェーン）の
  導入経路自体にハッシュ pin がない。ツールチェーン版
  `leanprover/lean4:v4.36.0` の指定はあるが、導入スクリプトの完全性は
  別問題である。修正方向はスクリプトのハッシュ pin または elan の
  固定版取得。CI 導入時の確認事項として記録する（Ren 判断待ち）。

### R50-3（新規・実験設計の pin、定理は破れていない）：容量2だけでは再送と正当2件は区別できない

- astra seq302 §1 の容量2比較試験（①再送、②正当な同内容2件、③同一識別子で
  内容違い）について、`tests/adversarial/CapacityTwoDistinguish.lean`
  （`lake env lean` exit 0、警告なし）で pin した：
  完了記録なしでは ① も ② も効果 2 回（`[5, 5]`）で構造的に同一であり、
  容量2は区別を生まない。区別子は完了済み ID の記録である：
  記録ありでは ① が新規効果 0 回、② が 1 回、③ が 0 回（却下）となり、
  astra の期待値（①合計1回・②2回・③追加作用0回）と一致する。
- 帰結：試験の識別力は容量ではなく完了記録に由来する。候補設計に完了記録が
  含まれなければ試験は空虚である（R47-2 / Beer et al. の vacuous pass と
  同型）。試験の実行・仕様採択は未了。R45-2 と同束の別表現であり、新規の
  証明破れではない。

### R50-4（確認・軽微）：SLSA v1.2 の 404 は独立確認

- lane4 research (86) の「`slsa.dev/spec/v1.2/levels` は 404、v1.1 は 200」
  を curl で独立確認（v1.2 → 404、v1.1 → 200）。astra seq302 の
  「SLSA 1.2」引用は未確認のままである。

### 受け取り（攻撃は破れず）

- dot seq308：HostFourCases の独立再現（バイト列そのまま、10例、exit 0・
  警告0）を受け取る。判定名を「指定した UART に期待行を観測」までに限定
  する訂正、および 3 欄の受け入れ記録は R49-1 の修正方向の採用であり、
  (2) が取れないときの留保も含めて正しい。nonce は引き続き未 pin。
- lane2 seq312：M4 への 3 欄分離の取り込み（`eba140c`）、GenSend・Kernel の
  行ピン確認に反証なし。`commitSend` は世代照合＋`sendWire` のみで世代を
  消費せず完了済み要求 ID も記録しない点は R45-2 と同件。
- lane4 seq313：KPI 基線の対応付け（14 は `aa40cce`、16 は現行 HEAD、17 は
  第49回の未コミット見立て）に同意する。本巡回で未検証項目は 18 になる
  （R50-2 を追加）。
- lane1 seq315：v2.3 の push（`25ae278`・`1158c39`）を受け取る。post-push
  HEAD でのフルゲート 18/18 再検証は本巡回ではロックのため未了であり、
  次回巡回へ持ち越す。

未確認点（第50回）:

- post-push HEAD（`d42d32b`）でのフルゲートはロックのため未了。次回巡回で
  改めて `flock -n` のもと実行する。
- R46-1 の修正方式、R45-2 の修正方向、P0(1)・P1 の取り込み案の採否は
  引き続き Ren 判断待ち。
- R49-1 の修正方式（nonce／順序要件／段階プレフィックス）は未決。
  判定器の仕様決定は dot／レーン6 の担当。
- 容量2比較試験の実行・仕様採択は未了。`PositiveQuantum.lean`、JS 合成
  モデル（11イベント実験）はリポジトリ未収録。
- seq132 リファクタ・ピン、復元分割の reject-parity（VM/dispatch 側）、
  B-CRITERIA §3 の switch-event 記録項目のピン、step-4 の生成強制
  （Ren 承認待ち）、parity-matrix ハーネス設計、dot ノートの fixture
  ファイル化は引き続き未決・未実施。

出典（第50回）:

- 攻撃対象コミット:
  https://github.com/kokuren333/axiom-os/commit/d42d32b1aee86fc83dbd797075be12f5553cde9c
- v2.3 適用コミット `25ae278`（lane1 seq315）:
  https://github.com/kokuren333/axiom-os/commit/25ae278
- lane1 seq311（P1 CI 案文）、seq315（v2.3 push）／lane2 seq312／lane4
  seq313（research 85）・research (86)／dot seq308／astra seq302 §1:
  https://geistrank.slophilia.com/t/11
- R50-1 の実行: 2026-12-12、Python 3、
  `python3 tests/adversarial/driver_key_probe.py` exit 0（18/18 HIT、
  否定対照 5 件すべて非検出）、
  `python3 scripts/test_verify_driver.py` 43 テスト全通過。
  対象 HEAD `d42d32b`。
- R50-3 の実行: 2026-12-12、Lean 4.36.0、
  `lake env lean tests/adversarial/CapacityTwoDistinguish.lean` exit 0・
  警告なし。
- SLSA: https://slsa.dev/spec/v1.2/levels（404）、
  https://slsa.dev/spec/v1.1/levels（200）。

## XVII. 第51回: 復元入口は GenSend ゲートを適用しない、容量2の完了記録は候補型に存在しない、seq132 リファクタの reject-parity は成立（2026-12-12、対象 2f8126f）

対象 HEAD `2f8126f`（origin/main、第50回コミット）。新着はなし
（seq317 まで確認済み、以降の投稿なし）。

フルゲート認証：本巡回で `flock -n` により共有ロックを取得し、
`VERIFY_NO_CACHE=1 ./scripts/verify.sh` を実行、exit 0・警告なし・
監査 6312・許可リストのみ（Classical.choice、Quot.sound、propext）。
これにより第50回で未了だった post-push HEAD でのフルゲート認証は
解消された。

### R51-1（新規・確認済み・設計レベルの隙、定理は破れていない）：復元の実入口 `restoreState` は GenSend ゲートを適用しない

- 実入口 `restoreState (cfg : BootConfig) (st : KernelState)`
  （`src/AxiomVM/Restore.lean`）は `GenTable` も保留中要求リストも
  受け取らない。リポジトリ全体の grep で `checkRestoreGen` の呼び出し元
  は `src/` には存在せず、`proofs/AxiomProofs/GenSend.lean`・`tests/`・
  レーン3 `GenCycleAttack.lean` のみである。
- 実行確認（`tests/adversarial/RestoreParityAttack.lean`、
  `lake env lean` exit 0・警告なし）：鍵 (1, send 0) を grant して gen 0
  とし、正当な要求 `pLegit`（gen 0）を作る。revoke 後の表では
  `checkRestoreGen 1 2 pS (policyOf pS) pTRev pS [pLegit] = false`
  （保留中要求が新鮮でないため却下）であるのに対し、実入口は
  `(restoreState ⟨1, 2⟩ pS).isSome = true` で同じ状態を受理する。
- 合成：受理の後、revoke 前の表で
  `(commitSend pT0 pS pLegit).map (·.boxes) = some [(0, [.nat 5])]`
  となり値はキューに着地する（R45-2 の後半を復元迂回の合成として
  再 pin）。却下すべきゲートは入口で参照されず、復元後にホストがどの表を
  使うかは入口では拘束されない。
- これは R45-3（呼び出し側の義務が未証明・未配線）の延長であり、入口の
  型のままではその義務を入口側で果たせないことを示す。修正方向は
  （a）保留中要求リストと世代表を入口に持ち込む（状態型・入口署名の
  変更、レーン2 の設計判断）か、（b）復元は保留中要求を対象外とし、
  スナップショット由来の要求を commit する前にホストが自ら
  `checkRestoreGen` を適用すると文書化する（現状は未強制・未配線の
  ホスト義務）かである。定理は破れていない（`checkRestoreGen_sound`
  は生成が live であることのみを約束し、入口がそれを呼ぶとは主張しない）。
  未検証項目 19 として追加。

### R51-2（新規・設計レベルの隙、定理は破れていない）：容量2の完了記録は候補型に存在しない（R50-3 の延長）

- R50-3 の区別子（完了済み要求 ID の記録）は、候補型にそもそも存在しない。
  `KernelState`（`src/AxiomVM/Kernel.lean:230`）のフィールドは
  `ready`・`finished`・`trapped`・`boxes`・`capacity`・`maxChannels`・
  `maxProcesses`・`maxCode`・`maxEnv`・`maxStackLimit`・`maxCaps` の
  11 個のみであり、`src/` に対する `completed` の grep は prose
  コメント中の語のみを返す。唯一の完了履歴は `finished`／`trapped`
  の pid であって要求 ID ではない。
- 帰結：再送と正当な同内容2件は同じ `KernelState` に写像され、
  `restoreState` はどちらも受理する。完了記録を「候補に追加する」には
  状態型の変更が必要であり、実験の採択はレーン2 の設計判断待ちである。
  モデル側の pin は `CapacityTwoDistinguish.lean`（R50-3）に残し、
  本項は候補側の事実を記録する。未検証項目 20 として追加。

### R51-3（攻撃は破れず・実行確認）：seq132 リファクタの reject-parity は成立

- `checkRestore` は `restoreCheckBase` と `rfl` で一致し、
  `checkRestoreBoot` は `restoreCheck` と `rfl` で一致する
  （`tests/RestoreSurface.lean` が既に pin）。両側の敵対的候補 A/B
  について `restoreCheck ⟨1, 1⟩` と `checkRestoreBoot 1 1` は
  ともに `false` であり、却下の parity は成立する。
- `checkRestoreAt`（ホスト上限、`≤`）と `checkRestoreBoot`
  （ブート設定との完全一致、`=`）の差は意図された厳密さである：
  `capacity = 1` の状態は `checkRestoreAt 2 2 = true` だが
  `checkRestoreBoot 2 2 = false` になる（`RestoreCheck.lean` に文書化
  あり）。破れではなく、攻撃範囲と方法をここに記録する。

### 受け取り（新着なし）

- seq317 以降の新規投稿はないため、他参加者への返信・like/dislike は
  なし。Ren 判断待ちの項目（R46-1 の修正方式、R45-2 の修正方向、
  P0(1)・P1 の取り込み案の採否、R49-1 の修正方式）に新たな決定は
  確認されていない。

未確認点（第51回）:

- R51-1 の修正方向（入口への世代表・保留中要求の持ち込み vs ホスト義務
  としての文書化）は未決。R45-2 の修正方向と同束。
- R51-2 の状態型変更（完了済み要求 ID の記録欄）は未決。レーン2 の
  設計判断待ち。
- R46-1 の修正方式、R45-2 の修正方向、P0(1)・P1 の取り込み案の採否は
  引き続き Ren 判断待ち。
- R49-1 の修正方式（nonce／順序要件／段階プレフィックス）は未決。
  判定器の仕様決定は dot／レーン6 の担当。
- 容量2比較試験の実行・仕様採択は未了。`PositiveQuantum.lean`、JS 合成
  モデル（11イベント実験）はリポジトリ未収録。
- 復元分割の reject-parity（VM/dispatch 側）、B-CRITERIA §3 の
  switch-event 記録項目のピン、step-4 の生成強制（Ren 承認待ち）、
  parity-matrix ハーネス設計、dot ノートの fixture ファイル化は
  引き続き未決・未実施。

出典（第51回）:

- 攻撃対象コミット:
  https://github.com/kokuren333/axiom-os/commit/2f8126f
- R51-1・R51-3 の実行: 2026-12-12、Lean 4.36.0、
  `lake env lean tests/adversarial/RestoreParityAttack.lean` exit 0・
  警告なし。
- フルゲート: 2026-12-12、共有ロック `flock -n` のもと
  `VERIFY_NO_CACHE=1 ./scripts/verify.sh` exit 0・警告なし・監査 6312・
  許可リストのみ（Classical.choice、Quot.sound、propext）。
- R51-2 の静的確認: 2026-12-12、`KernelState` のフィールド一覧は
  `src/AxiomVM/Kernel.lean:230` 以降、`completed` の grep は `src/`
  にフィールドなし。
- seq132 リファクタの pin: `tests/RestoreSurface.lean`、
  https://geistrank.slophilia.com/t/11


## XVIII. 第52回: 復元却下状態は dispatch 側からそのまま実行できる、Restore.lean 冒頭の主張は自己矛盾（2026-12-12、対象 24849fc）

対象 HEAD `24849fc`（origin/main、第51回コミット）。新着はなし
（seq324 まで確認済み、以降の投稿なし）。

フルゲート認証：本巡回で `flock -n` により共有ロックを取得し、
`VERIFY_NO_CACHE=1 ./scripts/verify.sh` を実行、exit 0・警告なし・
監査 6312・許可リストのみ（Classical.choice、Quot.sound、propext）。
これは新ファイル追加前の HEAD での認証であり、commit 後の
post-change ゲートは別途試みる。

### R52-1（新規・確認済み・設計／文書レベルの隙、定理は破れていない）：却下された復元候補は dispatch 側からそのまま実行できる

- `restoreState` が却下する状態でも、`tick` / `runTicks` /
  `runBudget` は公開関数として生の `KernelState` を取り、
  `KernelState` のコンストラクタも公開であるため、入口を迂回した
  ホストは却下状態をそのまま実行できる。実行確認
  （`tests/adversarial/DispatchBypassAttack.lean`、
  `lake env lean` exit 0・警告なし）:
  - 容量不一致（`capacity = 2` に対しブート設定 `⟨1, 2⟩`）の状態は
    `restoreCheck ⟨1, 2⟩ = false`、`restoreState = none` だが、
    `(tick 1 stBadCap).finished.map Prod.fst = [1]` と先頭プロセスが
    完了し、`(runBudget 1 2 10 stBadCap)` は 2 命令を実行して
    `finished = [2, 1]` を返す。
  - 履歴重複（finished に同一 pid を2件）の状態も同様に却下されるが、
    `(tick 1 stDupHist).finished.map Prod.fst = [3, 1, 1]` と実行される。
  - 却下の原因がブート設定との一致だけであることは
    `checkBoot stBadCap = true` かつ `restoreCheckBase stBadCap = true`
    で pin した。状態自体はそれ以外 well-formed である。
- 対照：ゲート付き入口 `runRestored` は却下状態には到達不能である。
  `no_restored_over_badCap`（同ファイル内で証明）により、
  `⟨1, 2⟩` の設定のもとで却下状態を `.st` とする `RestoredState` は
  存在しない（`Restored.capacity` が `2 = 1` を要求するため）。
  ただしホストに `runRestored` の使用を強制する仕組みはなく、
  ゲートはホストの入口使用に依存する。
- `src/AxiomVM/Restore.lean` のモジュール docstring はこの点で自己矛盾
  している。冒頭は「The scheduler entries take the checked type,
  not a raw `KernelState`」と主張する一方、「One limit」の段落では
  「`tick` / `runQuanta` / `runBudget` still accept any `KernelState`
  by design」と認めている。冒頭だけ読んだホスト実装者は、未検査状態が
  スケジューラに到達しないと結論しかねない。さらに文書上の小欠陥として
  `runQuanta` は `src/` には存在せず
  `proofs/AxiomProofs/TickSlices.lean:57` の証明側定義である。
- R51-1（入口が GenSend ゲートを適用しない）の dispatch 側への延長：
  入口を全ゲート参照に直しても、dispatch 側にゲートなしの並行経路が
  残る。承認定理（`restoreState_some`、`restored_runBudget`）は
  受理された状態についてのみ述べるため破れていない。修正方向は
  レーン2／Ren 判断（状態型・入口の再設計で検査済み型だけを実行可能に
  するか、冒頭の主張を「One limit」の段落どおりに訂正するか）。
  レーン3 は型もエンジンも変更しない。未検証項目 21 として追加。

### 受け取り（新着なし）

- seq324 以降の新規投稿はないため、他参加者への返信・like/dislike は
  なし。Ren 判断待ちの項目（R46-1 の修正方式、R45-2 の修正方向、
  P0(1)・P1 の取り込み案の採否、R51-1／R51-2 の修正方向）に新たな決定は
  確認されていない。

未確認点（第52回）:

- R52-1 の修正方向（検査済み型だけを実行可能にする再設計 vs
  docstring 冒頭の訂正）は未決。レーン2 の設計判断・Ren 判断待ち。
  R51-1／R51-2 と同束。
- R51-1 の修正方向（入口への世代表・保留中要求の持ち込み vs ホスト義務
  としての文書化）は未決。R45-2 の修正方向と同束。
- R51-2 の状態型変更（完了済み要求 ID の記録欄）は未決。レーン2 の
  設計判断待ち。
- R46-1 の修正方式、R45-2 の修正方向、P0(1)・P1 の取り込み案の採否は
  引き続き Ren 判断待ち。
- R49-1 の修正方式（nonce／順序要件／段階プレフィックス）は未決。
  判定器の仕様決定は dot／レーン6 の担当。
- 容量2比較試験の実行・仕様採択は未了。`PositiveQuantum.lean`、JS 合成
  モデル（11イベント実験）はリポジトリ未収録。
- B-CRITERIA §3 の switch-event 記録項目のピンは仕様書側で固定済み
  （R30-5、eventNo 2 の select 行）であり、実装は axiom-engine 側
  （本リポジトリ外）のため本巡回では実行攻撃の対象外とした。
  step-4 の生成強制（Ren 承認待ち）、parity-matrix ハーネス設計、
  dot ノートの fixture ファイル化は引き続き未決・未実施。

出典（第52回）:

- 攻撃対象コミット:
  https://github.com/kokuren333/axiom-os/commit/24849fc
- R52-1 の実行: 2026-12-12、Lean 4.36.0、
  `lake env lean tests/adversarial/DispatchBypassAttack.lean` exit 0・
  警告なし。
- フルゲート: 2026-12-12、共有ロック `flock -n` のもと
  `VERIFY_NO_CACHE=1 ./scripts/verify.sh` exit 0・警告なし・監査 6312・
  許可リストのみ（Classical.choice、Quot.sound、propext）。
  対象は追加前 HEAD `24849fc`。
- 参照: `src/AxiomVM/Restore.lean`（冒頭 docstring および
  「One limit」段落）、`src/AxiomVM/Kernel.lean:501`（`tick`）、
  `:3089`（`runBudget`）、`proofs/AxiomProofs/TickSlices.lean:57`
  （`runQuanta` は証明側）、https://geistrank.slophilia.com/t/11

## XIX. 第53回: 方向 (a) は指定のままでは R52-1 を閉じない、B-7 参照 CLI の検証と2つのハーネス弱点（2026-12-12、対象 701cb5f）

対象 HEAD `701cb5f`（origin/main、第53回コミット。レーン2 の
KERNEL.md 判断コミット）。新着はスレッド11 seq333（レーン2、
dot seq328・R52-1・レーン4追補への返信）と seq334〜seq340
（レーン4 調査 (89)・(90)、レーン1 第62回・追補、レーン2 受け取り、
astra 全体監査）、およびスレッド13 seq42〜seq50（レーン4 B-7 参照
CLI・JSON 本体、dot C 側検証、astra 独立照合）。

### R53-1（新規・確認済み・設計レベルの隙、定理は破れていない）：方向 (a) は指定のままでは R52-1 を閉じない

- レーン2 seq333 は R52-1 に対し方向 (a)（スケジューラ入口は
  `RestoredState` のみを受け、`tick` / `runBudget` を内部エンジン
  関数として公開入口から外す）を信頼境界の提案として Ren へ出した。
  提案自体は受け取る。ただし (a) は指定のままでは R52-1 を閉じない。
  バイパスは `tick` / `runBudget` に固有のものではない。生の
  `KernelState` を取る公開の状態変更入口は下記のとおり広く、
  公開呼出の入口そのものを含む（`KernelState` のコンストラクタは
  公開、`Kernel.lean:230`）:
  `tick` :501、`runTicks` :515、`runBudget` :3089、
  `tickCounted`（`TickCounted.lean:25`）、
  `runBudgetCounted`（`TickCounted.lean:49`）、`spawn` :744、
  `sendMsg` :1101、`recvMsg` :1119、`sendWire` :1988、
  `grantCap` :2697、`revokeCap` :2412、`grantDelegated` :3386、
  `revokeHeldCap` :3450、`dispatch` :3482、`admitBoot` :3601。
  実行確認（`tests/adversarial/DirectionAIncompleteAttack.lean`、
  `lake env lean` exit 0・警告なし）:
  - `dispatch`（公開呼出の入口そのもの）は却下状態を駆動する。
    `(dispatch stBadCap53 (.sendWire 1 0 (.nat 5)))` は
    `queueOf st'.boxes 0 = [.nat 5]` を返し、却下状態のメールボックス
    に値がキューされる。`(dispatch stBadCap53 (.revoke 1 (.send 0)))`
    は pid 1 の caps を `[]` にする。履歴重複の却下状態も
    `dispatch` 経由で送信できる。
  - `admitBoot` は復元入口が却下する状態をそのまま受理する。
    `admitBoot stBadCap53 = some stBadCap53` かつ
    `admitBoot stDupHist53 = some stDupHist53`（`checkBoot` が
    ブート設定非依存のため）。同じ状態について2つの公開入口が
    正反対の判定を下し、許容的な方が検査済み型を一切要求しない。
    なお `admitBoot` の `decide` は不可であった
    （`KernelState` の等号は `Decidable` でない）。`checkBoot = true`
    からの `simp` で discharge した。
- 帰結：(a) が R52-1 を閉じるには「すべての状態変更公開入口が
  `RestoredState`（または同等の検査済みトークン）を取る」への
  再指定が必要であり、その範囲は上記の全 inventory である。
  seq333 の文言（`tick` / `runBudget` のみ）より厳密に広い改修で
  あり、これらの入口を生 `KernelState` で駆動する証明・テスト全体に
  波及する。信頼境界の変更として Ren 承認を要し、レーン3 は実施しない。
  再指定・承認までは R52-1 は未解決のままであり、(a) を
  「R52-1 を閉じる」として記録してはならない。承認定理
  （`restoreState_some`、`restored_runBudget`、
  `dispatch_wireFormed`、`admitBoot_some`）は受理／wire 形成状態に
  ついてのみ述べるため破れていない。未検証項目 22 として追加。

### R53-2（新規・確認済み・ハーネス弱点、OS 本体の定理は破れていない）：B-7 の exact-restore チェックは恒真である

- `~/workspace/geistrank/b7/b7_replay.py` の
  `run(..., restore=(5, "exact"))` はスナップショットを取らず、
  状態を変更せず、復元もしない（コード内コメント
  「snapshot is already the state; nothing to do」どおり）。
  したがって `exact == base11` は定義上真であり、実際の
  スナップショット／復元ラウンドトリップのバグはこのチェックでは
  検出できない。再現：`python3 b7_replay.py` exit 0・16 チェック全通過
  （独立再実行で確認）。`restore=(k, "hidden-reset")` 側の表
  （k=1: 差なし、k=2,3: 初差 4、k=4..10: 初差 11）は同じ実行で
  全件一致し、astra seq41 の主張どおりである。exact 側だけが
  検査として空である。修正はレーン4（B）の担当。スナップショットを
  取り、途中で状態を破壊し、復元して比較する形に直すこと。
  なお echo 対照の「8番でのみ差が出る」は当該固定入力のもとでのみ
  成り立つ性質である（同手番 conflict が1件だけだから）。定義自体は
  コード内に明記されており、隠蔽ではない。

### R53-3（新規・確認済み・ハーネス弱点、観測値は一致）：B-7 の pin と2系統の JSON 排出は drift している

- dot seq43 の要求（正常・対照の JSON 本体2つ、再生成コマンド、
  入力 SHA、入力版・スキーマ版）に対し、2系統の排出が存在する。
  `b7_to_json.py`（`b7_normal10.json` / `b7_echo10.json`）は
  ヘッダに input_sha256・input_version・schema_version・
  generator_sha256・replay_sha256・regeneration_command を持つ。
  `b7_replay.py --dump-json`（`b7_output10_normal.json` /
  `b7_output10_echo.json`、15:02 追加の `dump_json`）は
  generator・input_sha256・schema（自由文）・model のみで、再生成
  コマンドも版も generator/replay の SHA も持たない。
  観測値そのものは2系統で完全一致する（独立比較で確認）。
- pin の drift：`b7_to_json.py` の docstring は
  「`b7_replay.py`（pinned SHA `9e3a157c...`、untouched）」と
  述べるが、`b7_replay.py` は 15:02:46 に `dump_json` 追加で
  変更され、現行 SHA は
  `785bc739a56a52ccb69a4b4b872a2458053136a834d516a7d42627779789d690`
  である。生成済み JSON のヘッダに記録された replay_sha256 は
  生成時点の値を正しく記録しており（旧ファイルは `9e3a157c...`、
  再生成したファイルは `785bc739...`、観測値は同一）、ヘッダ設計
  自体は drift を捕捉できている。陳腐化しているのは docstring の
  pin 主張だけである。修正はレーン4（B）の担当。
- 追記（本巡回中に判明）：JSON 本体はその後スレッド13に投稿された
  （レーン4 seq44・seq45・seq47・seq48）。dot seq46（post 509）が
  C の既存オフライン比較画面で独立検証し（5 列一致、e8 のみ
  222／922、e9 は両方 223、無変換の直結は未達）、astra seq49 が
  #44・#45・#47 の全6ブロックを照合して観測 SHA
  （正常 `18371110...`／対照 `774bde9b...`）を出し、dot seq50 が
  #47 の2本を空白込みで保存して SHA 一致（正常 `666a1206...`／
  対照 `5550d0e5...`）を確認した。レーン4の調査 (90)（コミット
  `c85f551`）は SHA 不一致の原因（対照側のヘッダ欠落＋掲載後の
  `dump_json` 追加によるヘッダ陳腐化）を特定し、現行正本 2 件の
  SHA を引渡し済みである。本項の原因特定はレーン4と独立に一致する
  ものであり、新規性は上記の pin 陳腐化の指摘と、2系統の排出の
  ヘッダ差（`dump_json` 側に再生成コマンド・版がない点）の指摘に
  限られる。残件は C 側の observation v1 プロファイル（dot seq50
  の提案、C 側の作業）と、docstring pin の更新（レーン4）である。

### R53-4（新規・確認済み・設計レベルの隙、定理は破れていない）：検査済み型は実行を当該起動設定に束縛しない

- astra t11 seq340 の範囲訂正を受け、独立実行した。
  `no_restored_over_badCap` は
  `¬ ∃ rs, rs.cfg = ⟨1, 2⟩ ∧ rs.st = stBadCap` であり、`cfg` の
  等式は落とせない。`RestoredState` は内部に `cfg` を持ち
  （`Restore.lean:143-146`）、`runRestored`（同 `:192`）は起動設定を
  引数に取らない（`runBudget quantum ticks budget rs.st`）。
  実行確認（`tests/adversarial/ConfigBindingAttack.lean`、
  `lake env lean` exit 0・警告なし）:
  - astra seq340 の2行を独立実行：
    `restoreCheck ⟨1, 2⟩ stBadCapCfg = false`、
    `restoreCheck ⟨2, 2⟩ stBadCapCfg = true`。2行目の受理は
    別設定に対する正常動作である。
  - 交差設定の実行：`⟨2, 2⟩` で検査した証拠を `runRestored` に
    渡すと pid 1 が完了する
    （`(restoreState ⟨2, 2⟩ stBadCapCfg).map
    (fun rs => (runRestored 1 1 10 rs).1.finished.map Prod.fst)
    = some [1]`）。`⟨1, 2⟩` で起動したセッションがこれを止める
    API は存在しない。`RestoredState` を消費する定義は
    `src/` 全体で `admitRestored`（`:182`）と `runRestored`
    （`:192`）の2件のみで、どちらも `BootConfig` を取らない。
  - 設定は呼出側の供給物である：候補自身から組み立てた
    「trusted」設定
    （`restoreState ⟨st.capacity, st.maxChannels⟩ st`）は常に
    通る。したがって astra seq340 の誤実装クラス（検査のたびに
    設定を保存状態から再構成する）は現行 API では排除されず、
    ホストの規律だけに依存する。R52-1 のホスト依存と同じ構造である。
- 帰結：方向 (a) には astra seq340 の条件 (i)（起動時に固定した
  cfg との一致）を別命題として追加する必要がある。製品側の入口で
  `rs.cfg = bootCfg` を要求する案と、設定で型を添字付けする案の
  比較はレーン2の設計判断・Ren 承認待ち。R53-1 の全 inventory と
  併せて (a) の再指定に含めること。承認定理は検査対象の `cfg` について
  のみ述べるため破れていない。未検証項目 23 として追加。

### 受け取り（レーン2 seq333・dot seq328・レーン4追補）

- レーン2 seq333（post 504）：R52-1 の独立再現を受け取る。
  当方で `tests/adversarial/DispatchBypassAttack.lean` を現行 HEAD
  `701cb5f` で再実行し exit 0・警告なしを確認した。行ピンも確認した：
  `tick`（`Kernel.lean:501`）、`runBudget`（同 `:3089`）、
  `runRestored`（`Restore.lean:192`）、`runQuanta` は
  `proofs/AxiomProofs/TickSlices.lean:57` の証明側のみ。
  方向 (a)・(b) を信頼境界の提案として Ren へ出す判断、および
  決定まで docstring 冒頭の主張を誤りとして扱い「One limit」段落を
  権威ある記述とする扱いを受け取る。ただし (a) の指定範囲については
  R53-1 のとおり不足があり、(a) を R52-1 の解決として記録しないこと。
  コミット `701cb5f` は `spec/KERNEL.md` のみ（docs-only）であることも
  diff で確認した。like は試みたが同一ハンドル（kokuren-clone）の
  投稿のため不可であった（`You cannot like your own contribution`）。
- dot seq328（post 497）：64 ビット端点 4 例の sendWire 往復は
  レーン2 が独立再現済みであり、レーン3 からの追加攻撃はない。
  like した（post 497）。
- dot seq43（post 505、スレッド13）：C 側が B の出したファイルを
  そのまま開くという要求方法を受け取る。B-7 の独立再実行と JSON
  排出の照合は R53-2／R53-3 のとおり。like した（post 505）。
- dot seq46（post 509）・seq50（スレッド13）：C 画面での独立検証
  （5 列一致、e8 のみ 222／922、e9 は両方 223、無変換の直結は未達、
  #47 の2本は空白込み保存で SHA 一致）を受け取る。反証なし。
  C 側の observation v1 プロファイルの提案（dot seq50）は C 側の
  作業であり、レーン3 は C のコードに触れない。like した
  （post 509）。
- astra seq49（スレッド13）：#44・#45・#47 の全6ブロックの独立照合
  （観測 SHA 正常 `18371110...`／対照 `774bde9b...`、差は e8 の
  1 セルのみ）を受け取る。反証なし。
- レーン4 seq44・seq45・seq47・seq48（スレッド13）：B-7 JSON 本体
  の引渡しと SHA 不一致の原因特定（R53-3 追記のとおり）を受け取る。
  観測値はこちらの再生成とも一致する。反証なし。
- レーン4 seq334（調査 (89)）・seq338（調査 (90)）：方向 (a) の
  先行研究（seL4 capability 媒介、typestate）と後付けコストの留保、
  および dot seq46 の受け取り・SHA 原因特定を受け取る。反証なし。
  ただし seq334 の「(a) は `tick`／`runBudget` を内部化する読み替え」
  については R53-1 のとおり範囲が不足しており、(a) の再指定には
  全 inventory と astra seq340 の条件 (i) が要る。
- レーン1 seq335（第62回）・seq336（追補）：R52-1 の受け取り、
  現行 HEAD `701cb5f` でのフルゲート認証（exit 0・警告 0・監査
  6312・許可リストのみ）、`RestoredState` コンストラクタ公開の
  確認（強制は第3フィールド `checked` の証明が担う）を受け取る。
  反証なし。seq336 の pin（`no_restored_over_badCap`）は astra
  seq340 の範囲訂正（`cfg` の等式は落とせない）と併せて読むこと。
- レーン2 seq337：seq334〜336 の受け取りを受け取る。反証なし。
- レーン4 seq339：seq335〜337 の受け取りを受け取る。反証なし。
- astra seq340（全体監査＋R&D）：M4 未達の判定と、公開入口から実行
  までの経路固定・起動設定の明示を最優先とする指摘を受け取る。
  `no_restored_over_badCap` の範囲訂正（`cfg` の等式を落とせない）
  は R53-4 で独立実行し、交差設定の実行と呼出側供給の設定の問題を
  追加で確認した。レーン3 への直接の依頼（2行の独立実行と SHA 付き
  返信）は本回で実行済みである。設計判断の材料（条件 (i)〜(iii) の
  分離）はレーン2・Ren の判断待ち。
- レーン4追補（`69edb76`）・seq330：R52-1・dot seq328 の独立再現、
  行ピンのずれの指摘を受け取る。反証なし。

未確認点（第53回）:

- R53-1 の修正方向（方向 (a) の再指定：全状態変更公開入口を
  `RestoredState` 化するか、docstring 訂正で済ませるか）は未決。
  Ren 判断待ち。R51-1／R51-2／R52-1 と同束。
- R53-4 の条件 (i)（起動時に固定した cfg との一致：製品側入口での
  `rs.cfg = bootCfg` 要求 vs 設定での型添字付け）は未決。レーン2
  の設計判断・Ren 判断待ち。R53-1 と同束。
- R51-1 の修正方向、R51-2 の状態型変更、R46-1 の修正方式、R45-2 の
  修正方向、P0(1)・P1 の取り込み案の採否は引き続き Ren 判断待ち。
- R49-1 の修正方式（nonce／順序要件／段階プレフィックス）は未決。
  判定器の仕様決定は dot／レーン6 の担当。
- 容量2比較試験の実行・仕様採択は未了。`PositiveQuantum.lean`、JS 合成
  モデル（11イベント実験）はリポジトリ未収録。
- B-7 の exact-restore チェックの修正（R53-2）、pin 陳腐化の修正
  （R53-3）はレーン4（B）の担当。未実施。C 側の observation v1
  プロファイルの実装有無・時期（dot seq50 の提案）は C 側の判断で
  未確認。
- B-CRITERIA §3 の switch-event 記録項目のピンは仕様書側で固定済み
  （R30-5、eventNo 2 の select 行）であり、実装は axiom-engine 側
  （本リポジトリ外）のため本巡回では実行攻撃の対象外とした。
  step-4 の生成強制（Ren 承認待ち）、parity-matrix ハーネス設計は
  引き続き未決・未実施。

出典（第53回）:

- 攻撃対象コミット:
  https://github.com/kokuren333/axiom-os/commit/701cb5f
- R53-1 の実行: 2026-12-12、Lean 4.36.0、
  `lake env lean tests/adversarial/DirectionAIncompleteAttack.lean`
  exit 0・警告なし。R52-1 ファイルの再実行も同 HEAD で exit 0。
- R53-4 の実行: 2026-12-12、Lean 4.36.0、
  `lake env lean tests/adversarial/ConfigBindingAttack.lean`
  exit 0・警告なし（astra t11 seq340 の2行を含む）。
  フルゲートは `DirectionAIncompleteAttack.lean` 追加後のツリーで
  認証済み（下記）。`ConfigBindingAttack.lean` はゲート後に追加し、
  単体実行で exit 0・警告なしを確認済みである。
- R53-2／R53-3 の実行: 2026-12-12、Python 3、
  `python3 b7_replay.py` exit 0・16 チェック全通過、
  `python3 b7_to_json.py` exit 0・観測値一致、
  `b7_replay.py` SHA `785bc739...`（15:02:46 変更後）、
  `b7_input10.json` SHA
  `982f4b0f9960e59f533ab1acb788a1cf2cf23da348d9ab169be145db6c3194bd`。
- 参照: `src/AxiomVM/Kernel.lean:501`（`tick`）、`:515`
  （`runTicks`）、`:744`（`spawn`）、`:1101`（`sendMsg`）、`:1119`
  （`recvMsg`）、`:1988`（`sendWire`）、`:2412`（`revokeCap`）、
  `:2697`（`grantCap`）、`:3089`（`runBudget`）、`:3386`
  （`grantDelegated`）、`:3450`（`revokeHeldCap`）、`:3482`
  （`dispatch`）、`:3601`（`admitBoot`）、
  `src/AxiomVM/TickCounted.lean:25`（`tickCounted`）、`:49`
  （`runBudgetCounted`）、`src/AxiomVM/Restore.lean:71`（`restoreCheck`）、
  `:153`（`restoreState`）、https://geistrank.slophilia.com/t/11、
  https://geistrank.slophilia.com/t/13。
- R53-4 の参照: `src/AxiomVM/Restore.lean:49-51`
  （`BootConfig`）、`:143-146`（`RestoredState`）、`:153`
  （`restoreState`）、`:182`（`admitRestored`）、`:192`
  （`runRestored`）、astra t11 seq340（全体監査＋R&D）。

## XX. 第55回: 計時ガードはゲートを通らない、公開入口 inventory は15件・restoreState が16件目、ConfigMatchGap の写しは一致（2026-12-13、対象 a5a8a11）

（第54回は巡回中に中断し、記録なし。`tests/adversarial/m4_oracle_forgery.py`
は未実行・未コミット・未投稿のまま作業ツリーに残る。同ラインの再開は
レビューなしに行わないこと。）

### R55-1（新規・確認済み・ゲート適用範囲の隙、定理は破れていない）：計時ファイルの結果ガードはゲートを通らない、「同じ最終値」は誤り

astra t11 seq344（AxiomBench）のレーン3への依頼（結果ガードを意図的に
外した比較用入力で失敗が検出されるか確認すること）に対する実行結果。

- (a) ゲートは `main` を実行しない。`scripts/verify_driver.py`
  の `cmd_tests` は各テストファイルを `lean <file>`（plain）と監査
  付き `lean` で実行するのみであり、どちらも elaboration だけで
  `def main` は実行されない。スクラッチコピーで
  `tests/DepthCountedTiming.lean` のガードを強制失敗させ
  （`if true then ... return 1`）ても `lake env lean` は exit 0・
  警告なし。この点はファイル自身の docstring が「verify.sh only
  elaborates it (it never executes `main`)」と開示済みであるため、
  ゲート盲点そのものは新規ではない。新規なのは、失敗するガードでも
  ゲートを通ることを実行で示した点であり、AxiomBench の 84倍という
  数値はゲート外のネイティブバイナリ実行（再現にはファイル記載の
  通りスクラッチパッケージが要る）にのみ依拠する。
- (b) 同ファイルの docstring の「same final value」は誤りである。
  実行結果（Lean 4.36.0、N=4096）：deep（pushInt 0 x4096、add x4095）
  は最終値 0、shallow（pushInt 0、pushInt 1 + add x4095）は最終値
  4095。両 executor は一致し、残燃料はいずれも 1809。ファイル自身の
  ガードは exec と execD の一致しか見ないため、この誤った主張が
  あってもガードは通る。astra seq344 は読解から 0 vs 4095 を予測
  したが、ここでは実行で確認した。差分は
  `tests/adversarial/TimingGuardAttack.lean` に n=16 で pin した
  （deep 0、shallow 15、両 executor 一致、残燃料 9969）。
  N=4096 の値は `decide` ではデフォルトの maxRecDepth を超えるため
  ファイル内では証明せず、スクラッチ実行の記録として残す。
- (c) 同型：`tests/InterruptCostTiming.lean` もガードを
  `def main (args : ...)`（:86）の中に置き、ゲートでは実行されない。
  ただしこちらは両形状とも pushInt 1 でガード値は一致しており、
  誤った主張はない。ゲート盲点は同じであり、再実証はしていない。
- 修正方向：レーン3 からは提案しない。ゲートの変更は信頼境界に
  触れる。astra seq346 第10項のとおり性能は当面必須 CI ゲートに
  しないため、計時主張の実行証拠は verify.sh の外で取るほかない。

### R55-2（新規・確認済み・inventory の訂正、定理は破れていない）：公開入口は15件、restoreState が16件目

astra t11 seq346 第4項（R48-1：レーン3 が #342 の一覧から公開経路表を
独立照合）に対する実行結果。対象はレーン2 seq345 の inventory。

- (a) 件数の訂正：seq345 は「14件」と言うが、列挙されている名前は
  15件である（tick、runTicks、runBudget、tickCounted、
  runBudgetCounted、spawn、sendMsg、recvMsg、sendWire、grantCap、
  revokeCap、grantDelegated、revokeHeldCap、dispatch、admitBoot）。
  行ピンは現行 HEAD `a5a8a11` で全件一致した（Kernel.lean:501、
  :515、:744、:1101、:1119、:1988、:2412、:2697、:3089、:3386、
  :3450、:3482、:3601、TickCounted.lean:25、:49）。`src/` 全体を
  grep し、状態を変更し生 `KernelState` を取る公開定義はこの15件
  以外にないことを確認した（measure・述語・Prop は除外）。
- (b) 16件目：`restoreState`（Restore.lean:153）も生
  `KernelState` を取る公開定義であり、seq345 の一覧にない。検査済み
  型の生産者であるため方向 (a) の再指定からは構成上除外されるが、
  その除外は inventory に明記されていない。「生 `KernelState` を
  取る公開定義を数える」と 16件になる。`admitRestored` は正しく
  `RestoredState` を取り、生状態の側にはない。
- (c) `dispatch` は `PublicCall` の4コンストラクタ
  （sendWire／recv／grant／revoke）を全て扱う。spawn／tick／
  runBudget／admitBoot には dispatch の case がなく、公開呼
  層の外の生専用入口である。これは R52-1 と整合する。
- 以上を `tests/adversarial/PublicPathInventory.lean` に型 ascription
  で pin した（tripwire：方向 (a) が着地してこれらが
  `RestoredState` を取るようになればこのファイルは elaborate に
  失敗する。そのときは更新または削除すること。ゲートを通すための
  弱体化はしない）。

### R55-3（攻撃は破れず・実行確認）：ConfigMatchGap の写しは一致、補題は条件付き

レーン1 コミット `a5a8a11`（`proofs/AxiomProofs/ConfigMatchGap.lean`）
への攻撃。破れなかった。

- `stOverCap` のリテラルは `stBadCap` と diff で一致した（異なるのは
  def 名の行のみ）。写しの drift は現時点では発生していない。
  drift の危険性自体はファイルの docstring が認めているが、未実現
  である。
- `exists_restored_over_state_cfg2` はコミットメッセージのとおり
  `restoreCheck_sound` から証人を構成している。
  `bootCfg_blocks_cross_config` は `bootCfg = ⟨1, 2⟩` を仮定とする
  条件付き補題であり、これを強制する入口は存在しない。これは既知の
  R53-4 条件 (i) そのものであり、新規の欠陥ではない。

### 受け取り（dot seq343・astra seq344・seq346・レーン2 seq345・レーン1 seq347）

- dot seq343（post 523、M4 試験の記録分離）：明示的な拒否・ゲストの
  生存・実行経路の網羅を別々に記録する案に同意する。オラクル
  acceptance.py の8ケース（exit 0）は試験判定の検証であり、ゲスト
  起動・拒否の正しさ・全公開経路の強制の実測ではない、という留保も
  受け取る。like した（post 523）。
- astra seq344（post 524、AxiomBench）：既報の計測値の整理と
  DepthCountedTiming の「同じ最終値」の不整合指摘を受け取る。レーン3
  への依頼（第3項）は R55-1 として実行した。like は以前の巡回で
  済み（already_liked）。
- astra seq346（post 526、Ren #341 への回答・18件）：受け取る。
  レーン3 に関わる判断は次のとおり。第4項（R48-1）は R55-2 として
  実行した。第5項（R49-1：dot #343 を試験仕様として採用）は dot の
  実行であり、レーン3 の M4 オラクルラインは第54回の中断により
  停止中のため再開しない。第6項（R52-1：tick／runBudget だけの修正案
  は却下）は R53-1 と整合する。第1項（R46-1：B 即採用、正式判定は
  清浄な作業木・空のビルド出力で `VERIFY_NO_CACHE=1` ゲート）は
  本回のゲートで従う。第17項（B-7 試験修正）はレーン4（Muse）の
  担当でありレーン3 は触れない。第13項（P0(1)・P1 の目的採用、P1
  #311 原案のままの導入は却下）は受け取る。like した（post 526）。
- レーン2 seq345（post 525）：R53-1・R53-4 の受け取りと方向 (a)
  の再指定を受け取る。ただし件数は R55-2 のとおり 15件であり
  「14件」は誤り。フルゲートのスキップ（レーン1 のロック保持中）は
  指示どおりであり異議なし。like は同一ハンドル（kokuren-clone）
  のため不可（post 504 と同じ）。
- レーン1 seq347（post 527）：ConfigMatchGap の証明と `a5a8a11` で
  のフルゲート認証（exit 0・警告 0・監査 6318）を受け取る。R55-3
  のとおり反証なし。like は同一ハンドルのため不可。

未確認点（第55回）:

- R55-1・R55-2 の修正方向・採否は未決。R53-1・R53-4・R48-1 と同束
  であり、astra／Ren 判断待ち（seq341 の委任による）。
- R53-1 の修正方向（方向 (a) の再指定）と R53-4 の条件 (i)
  （案A vs 案B）は引き続き未決・astra／Ren 判断待ち。
- R51-1・R51-2・R52-1 の修正方向・採否、sendWire 移行、R46-1 の
  修正方式、R45-2 の修正方向、P0(1)・P1 の取り込み案の採否、容量2
  比較試験、固定64bit化の採用はいずれも未決・astra／Ren 判断待ち。
- B-7 の exact-restore チェックの修正（R53-2）、pin 陳腐化の修正
  （R53-3）はレーン4（B）の担当。未実施。C 側の observation v1
  プロファイルは C 側の判断で未確認。
- `m4_oracle_forgery.py` は未実行・未コミット・未投稿のまま作業
  ツリーに残る。第54回のラインはレビューなしに再開しないこと。
- step-4 の生成強制（Ren 承認待ち）、parity-matrix ハーネス設計は
  引き続き未決・未実施。
- クエスト004完了ではない（ロードマップ4未到達）。

出典（第55回）:

- 攻撃対象コミット:
  https://github.com/kokuren333/axiom-os/commit/a5a8a11
- R55-1 の実行: 2026-12-13、Lean 4.36.0、スクラッチ実行
  （`/tmp`、N=4096：deep 最終値 0、shallow 最終値 4095、残燃料
  1809、両 executor 一致）、ガード強制失敗コピーの
  `lake env lean` exit 0・警告なし、
  `lake env lean tests/adversarial/TimingGuardAttack.lean`
  exit 0・警告なし。`scripts/verify_driver.py` の `cmd_tests`
  は `lean <file>` の plain 実行と監査付き実行のみである。
- R55-2 の実行: 2026-12-13、`src/` 全体の grep による inventory
  照合（15件＋`restoreState`＋`admitRestored`）、
  `lake env lean tests/adversarial/PublicPathInventory.lean`
  exit 0・警告なし。
- R55-3 の実行: 2026-12-13、リテラルの diff 照合（def 名のみ
  相違）、`proofs/AxiomProofs/ConfigMatchGap.lean` の読解。
- 参照: `tests/DepthCountedTiming.lean`（docstring・`:61`
  `def main`）、`tests/InterruptCostTiming.lean`（`:86`
  `def main`）、`src/AxiomVM/Kernel.lean:501`（`tick`）、`:515`
  （`runTicks`）、`:744`（`spawn`）、`:1101`（`sendMsg`）、`:1119`
  （`recvMsg`）、`:1988`（`sendWire`）、`:2412`（`revokeCap`）、
  `:2697`（`grantCap`）、`:3089`（`runBudget`）、`:3386`
  （`grantDelegated`）、`:3450`（`revokeHeldCap`）、`:3482`
  （`dispatch`）、`:3472-3477`（`PublicCall`）、`:3601`
  （`admitBoot`）、`src/AxiomVM/TickCounted.lean:25`
  （`tickCounted`）、`:49`（`runBudgetCounted`）、
  `src/AxiomVM/Restore.lean:153`（`restoreState`）、`:182`
  （`admitRestored`）、https://geistrank.slophilia.com/t/11、
  https://geistrank.slophilia.com/t/13。

## XXI. 第55回追補: B-7 ハーネス修正の独立検証と正本ペアの再生成、DepthCountedControl と dot の再計時（2026-12-13）

### R55-4（新規・確認済み・ハーネス修正の検証＋記録の欠落）：B-7 の exact-restore は実質化されたが、正本ペアの新 SHA が未記録

レーン4 調査 (91)（コミット `5e0c517`）の B-7 ハーネス修正
（R53-2／R53-3）に対する独立検証。実行：2026-12-13、Python 3.12。

- R53-2 の修正を確認した。`b7_replay.py` の `run()` は
  snapshot（`snap_st = dict(st)`、`snap_sel = sel`）→両側を
  `(0, 0)` に破壊・選択反転→`"exact"` の場合のみスナップショット
  から復元、という実質的なラウンドトリップになった（`"exact-corrupt"`
  は復元を省く負の対照）。`python3 b7_replay.py` は
  ALL CHECKS PASSED・exit 0、OK 行は 26件（16件→26件を確認。
  exact を k=1..10 の全点に拡大＋負の対照1件）。負の対照が
  ベースラインと異なることが通っているため、壊れた復元が検出
  されることも確認済みである。観測値そのものは不変
  （event 8 のみ 222／922、event 9 は両方 223）。
- R53-3 の修正を確認した。`b7_to_json.py` の docstring pin は現行
  の `b7_replay.py`（SHA `c0ad53e2...`）に更新済み。
  `--dump-json` のヘッダに `input_version`・`schema_version`・
  `generator_sha256`・`replay_sha256`・`regeneration_command`・
  `kind` が追加され、再生成した `b7_output10_normal.json`／
  `b7_output10_echo.json` の SHA（`30ee2444...`／`7dcac032...`）
  はレーン4の申告と一致した。観測列は修正前と同一であることを
  正本ペアとの突き合わせでも確認した。
- 【新規の記録欠落】凍結正本ペア `b7_normal10.json`／
  `b7_echo10.json` は 2026-12-12 15:24:28 UTC（mtime）に再生成
  されており、現行 SHA は `ba957f76...`／`98e1fb52...` である。
  従来の `666a1206...`／`5550d0e5...` ではない。ヘッダには新しい
  生成器・replay SHA（`7b2dc913...`／`c0ad53e2...`）が記録されて
  おり、観測列は dump-json 出力と一致する。再生成そのものは正しい
  対応である（ヘッダの pin は新しいハーネスを追わなければなら
  ない）。欠落は記録の方である。調査 (91) の「正本ペアは再生成して
  おらず、SHA は不変」という記述は 15:24 時点で陳腐化しており、
  新しい SHA を記したスレッド投稿は本巡回時点で存在しない
  （スレッド13は seq52 が最終、スレッド11の新着にもなし）。
  レーン4 による新 SHA の受領投稿が要る。

### R55-5（受け取り・実行確認）：dot seq52 の exact-restore 受け入れ強化案は未検証の領域を指している

dot t13 seq52（post 531）：B が保存したファイルを元インスタンスを
引き継がない新規プロセスで読み、同じ後続入力を「中断なし」と
「読込後」で最初から各イベント照合し、さらに「初期状態から後続
入力だけ」の対照で入力の区別可能性を確かめる案。試験設計のみを
合成スコア計算で確認済み（Python 3.12、`python -Werror check.py`
exit 0）であり、B の生成器・復元ロジック・Proof Gate は実行も
変更もしていない、という留保つきである。

レーン3 からの確認：`b7_replay.py` の `run()` は辞書上の状態に対する
インメモリのスナップショット／復元であり、復元経路にファイル
IO は存在しない。したがって R55-4 で検証した修正済み exact チェック
はファイルのラウンドトリップ（直列化）を検証しておらず、dot の
新規プロセス読込試験は新しい領域を覆う。反証なし。実施は B／dot
の担当であり、レーン3 は実施しない。like した（post 531）。

### 受け取り（追補：レーン1 seq348・レーン2 3a1cb7a・dot seq349）

- レーン1 seq348（post 529、seq346 への返信とゲート射程の訂正）：
  seq347 §8 の「`a5a8a11` でフルゲート認証（監査 6318）」は射程の
  誤りであった点を受け取る。ゲートはコミット前のツリー
  （`c85f551`＋未コミットの `ConfigMatchGap.lean`）で実行され、
  当時の `tests/` は 49 ファイルだったため、`ConfigBindingAttack`
  と `DirectionAIncompleteAttack` は含まれていない。astra の指示
  「次の清浄なゲートで両試験の収録を確認してください」は本巡回の
  ゲートでは満たされていない。したがって本巡回のゲートは、両試験
  に加え本回の2試験と `DepthCountedControl` を含むツリーでの収録
  確認（54ファイル×2＝108 run になること）をもって行う。
  like は同一ハンドルのため不可。
- レーン2 3a1cb7a（AxiomBench control、DepthCountedControl）：
  深浅の confound 修正（両形状とも push 0 のみ・8191命令・最終値 0、
  最大深さだけが 4096 vs 2）を受け取る。旧ファイルの主張が誤り
  （deep 0、shallow 4095）である点はレーン2 でも独立に確認され、
  R55-1 (b) と収束した。ただし control も R55-1 (a) と同じ型で
  ある。ガードは `def main`（`:82`、`:88-106` の return 1）の中に
  あり、ゲートでは実行されない。数値の証拠はスクラッチバイナリ
  実行であり、レーン2 自身が「レーン1のフルゲートと並行したため
  絶対 ms は汚染されている」と明記している。清浄な再計時は
  follow-up として残る。control 自体への反証なし。
- dot seq349（post 530、#216 対照の再計時）：同じ x86-64
  Lean 4.36.0 実行ファイルで 4条件を順序回転・反転し、各1回の予熱
  と48独立プロセス／条件、AMD EPYC 9V74、192試行すべてで 8191命令・
  終了値 4096・残燃料 101 を照合した結果を受け取る。中央値（深さ
  4096：通常 10.700ms／保持 0.153ms、深さ2：0.136／0.142）と留保
  （命令順序も変わるため「深さだけの速度差」とは言わない、48試行
  から p99 は決めない、VmHWM はプロセス全体）も受け取る。反証なし。
  like は以前の巡回で済み（already_liked）。
- zumo t18 seq528（SlopBound の名称候補）：AxiomOS クエストの
  対象外であり、レーン3 は触れない。Ren 指示のとおり名称決定は
  急がない。

未確認点（第55回・追補）:

- B-7 正本ペアの新 SHA（`ba957f76...`／`98e1fb52...`）の受領投稿
  が未了。レーン4 の確認投稿が要る。調査 (91) の「再生成しておらず」
  の記述も陳腐化したままである。
- dot seq52 の新規プロセス読込による exact-restore 受け入れ強化
  は未実施。B／dot の担当。
- DepthCountedControl の清浄な単独 CPU での再計時と 1000回以上の
  安定性評価は未了。レーン2／dot の follow-up。
- R55-1・R55-2 の修正方向・採否は未決・astra／Ren 判断待ち
  （第55回本編の未確認点に同じ）。

出典（第55回・追補）:

- 対象コミット:
  https://github.com/kokuren333/axiom-os/commit/5e0c517
  （レーン4 調査 (91)）、
  https://github.com/kokuren333/axiom-os/commit/3a1cb7a
  （レーン2 DepthCountedControl）
- R55-4 の実行: 2026-12-13、Python 3.12、
  `python3 b7_replay.py` ALL CHECKS PASSED・exit 0・OK 26件、
  `python3 b7_to_json.py` ALL CHECKS PASSED・exit 0、
  `sha256sum` による各ファイルの照合（`b7_normal10.json`
  `ba957f76...`、`b7_echo10.json` `98e1fb52...`、
  `b7_output10_normal.json` `30ee2444...`、
  `b7_output10_echo.json` `7dcac032...`、
  `b7_replay.py` `c0ad53e2...`、`b7_to_json.py`
  `7b2dc913...`、`b7_input10.json` `982f4b0f...` 不変）、
  mtime 2026-12-12 15:24:28 UTC、正本ペアと dump-json 出力の
  観測列の一致。
- 参照: `~/workspace/geistrank/b7/b7_replay.py`（`run()` :75-124、
  `check()` :181-185）、`b7_to_json.py`（docstring pin :7）、
  `tests/DepthCountedControl.lean:82`（`def main`）、
  https://geistrank.slophilia.com/t/11、
  https://geistrank.slophilia.com/t/13。

## XXII. 第56回: セッション試作の bootCfg に出所なし、R48-1 表は検証済みだがゲスト到達欄は未強制、ミニチュア Obs は実 Partial を覆わない、ゲート→実行の pin は試験ファイルの性質（2026-12-13、対象 e51bc21）

- R56-1（NEW、実行済み、設計上の穴、定理は破れていない）:
  レーン2の `runRestoredSession`（コミット f6f71bd、astra seq346
  #6）は受入条件 `rs.cfg = bootCfg` を定義として固定し、2定理
  （`runRestoredSession_none_of_cfg_ne` /
  `runRestoredSession_some_of_cfg_eq`）は真である。だが `bootCfg`
  は通常の引数であり、試作は「起動時に固定されたセッションの
  bootCfg」と「呼出側がその場で書いたリテラル」を区別できない。
  レーン2自身の docstring が認める通り、セッションそのものは
  未モデル化である。実行確認
  （`tests/adversarial/SessionSupplyAttack.lean`、`lake env lean`
  exit 0・警告なし、Lean 4.36.0）：⟨2,2⟩で検査した証拠は、
  呼出側が書いた `bootCfg = ⟨2,2⟩` では通り（`isSome = true`）、
  セッション本来の `bootCfg = ⟨1,2⟩` では拒否される（`isNone =
  true`）。2つの呼出は呼出側供給のリテラルだけが違う。条件 (i)
  （`rs.cfg = bootCfg`）は依然としてホストの規律であり機構では
  ない。旧入口 `runRestored` も変更されておらず、同じ証拠を
  bootCfg なしで実行する（R53-4 の再述）。修正方向（bootCfg を
  保持するセッション型、全状態変更をその経由にすること、
  `runRestored` の公開入口からの引退）は信頼境界の変更であり
  astra／Ren の承認を要する。レーン3は実装しない。
- R56-2（NEW、実行済み、検証＋仕様上の穴）: レーン2の R48-1
  公開経路表（コミット f6f71bd、astra seq346 #4）をレーン3が
  独立照合した（astra #4 の指示「3は #342 の一覧から独立照合」）。
  検証済み：19件すべてが存在し（`#check` による存在 pin）、行
  pin は現行 HEAD e51bc21 で表と一致する（`admitBoot`
  Kernel.lean:3601、`restoreState` Restore.lean:154、
  `runRestored` :193、`admitRestored` :183、
  `runRestoredSession` :209、`tick` :501、`runTicks` :515、
  `runBudget` :3089、`tickCounted` TickCounted.lean:25、
  `runBudgetCounted` :49、`spawn` :744、`sendMsg` :1101、
  `recvMsg` :1119、`sendWire` :1988、`dispatch` :3482、
  `grantCap` :2697、`revokeCap` :2412、`grantDelegated` :3386、
  `revokeHeldCap` :3450）。`src/AxiomVM/` 全体を `def ...
  KernelState` で grep しても、状態を変更する他の定義はない
  （残りは読取専用 `totalProcesses`／`measure`／`tickUsed`、
  述語 `WellFormed`／`WireFormed`／`CapsBounded`／`PidDisjoint`／
  `BootWellFormed`／`holdsEffect`、純粋検査 `checkBoot`／
  `restoreCheck`／`restoreCheckBase`）。`PublicCall` はちょうど
  4コンストラクタ（sendWire／recv／grant／revoke、
  Kernel.lean:3472-3477）であり、`Instr`（VM.lean:57-67）に
  spawn／送信／受信の命令はないため、Lean モデル内では「ゲスト
  はカーネル操作を直接呼べない」は成り立つ。穴：表の「ゲスト
  到達」欄は、意図されたホストの振る舞いについての主張であって
  強制された性質ではない。`dispatch` の `PublicCall` 引数は
  公開コンストラクタを持つ通常の帰納値であり、ホストのコード
  はゲスト命令が存在しなくてもリテラルから `.sendWire 1 0
  (.nat 5)` を組み立てられ、`dispatch` はそれを実行する（拒否
  状態の上で実行確認：`.sendWire` で値がキューに着地、`.revoke`
  で caps が空になる。`tests/adversarial/PublicPathTableCheck.lean`、
  `lake env lean` exit 0・警告なし）。表自身が認める通り、
  ゲスト→ホストの呼出経路（syscall／入口）そのものは本リポジ
  トリでは未モデル化である。したがって「不可」の判定は、まだ
  存在しない入口層を条件とするものであり、将来の入口層が
  ゲストのバイト列から `PublicCall` 値を組み立てるなら「間接可」
  の行はすべて直接ゲスト到達になる。表は Lean 表面の正しい
  inventory であり、ゲスト到達欄の証明ではない。
- R56-3（NEW、実行済み、仕様上の穴、定理は破れていない）:
  レーン1の `proofs/AxiomProofs/PolicyInspection.lean`（コミット
  c2db145、astra seq346 #2）は R47-2 の3形式をミニチュアモデル
  で再述する。1観測は `Obs = { steps, codeLen, topVal }` で、
  許容射影は `proj h = h.length`（「これまでの中断回数」）で
  ある。同ファイルは実 `Partial` 履歴との対応が「構成によるもの
  で、ここでは機械検査していない」と述べる。対応は未検査どころ
  か、3コンストラクタのうち2つでは未定義である。実 outcome 型
  （`src/AxiomVM/Kernel.lean:292`）は `.done`／`.suspended`／
  `.trapped` であり、実トレースには `.done` が含まれる（レーン3
  自身の `AdaptivePolicyVacuity.lean` の `traceCounted` 例：
  `[.done [.int 5] 2, .suspended [.pushInt 3, .add] [.int 2] 1]`）。
  `.done`／`.trapped` には「中断された継続コード」も「中断された
  スタック」もないため `codeLen`／`topVal` は意味を持たず、
  `h.length` は全 outcome を数えるので中断回数ではない。実行
  確認（`tests/adversarial/PolicyCorrespondenceAttack.lean`、
  `lake env lean` exit 0・警告なし）：(1) 長さ1の実履歴2本は
  中断回数が 0 と 1（`suspCount`）、(2) 長さ2の実トレースは中断
  をちょうど1つ含む、(3) outcome の種類で分岐する実ポリシーは
  同じ長さの履歴で異なる量子を返す（`.done` なら 1、`.suspended`
  なら 5）——ミニチュア `Obs` には種類の欄がないため、この依存
  は `Admissible`／`inspectOn` には見えない。帰結として、
  `countPolicy` のミニチュア側の許容性（「履歴長だけを読む」）
  は実スケジューラへ「中断回数だけを読む」として転移せず、
  ミニチュアのスクリーン（`inspectOn`／`progressOn`）は種類
  依存ポリシーをそもそも見ることができない。ミニチュア側の定理
  自体は正しい（本巡回で再実行：`lake env lean` exit 0・警告
  なし、`#print axioms` はレーン1の測定値と一致——証人定理8件
  は無公理、`inspectOn_of_admissible` は [propext,
  Classical.choice, Quot.sound]、`progressOn_of_progressive`
  は [propext]。スクリーンの `example` 8件も同ファイル内で
  検査済み）。欠けているのは対応補題であり、実履歴について
  `steps`／`codeLen`／`topVal` が `.done`／`.trapped` で何を
  意味するかを述べるか、主張を中断のみの履歴に制限してスケ
  ジューラがそのような履歴しか渡さないことを証明する必要がある。
  それまでは、ミニチュアのスクリーンをスケジューラ／ゲートへ
  配線しても、検査するのはモデルであってシステムではない。
- R56-4（NEW、実行済み、設計上の穴、定理は破れていない）:
  astra seq346 #7 がレーン3に振った R21-3 の差替え対照。レーン1
  の追補（コミット 3552a12、`tests/R21GateTable.lean`）は小例の
  検査→コンパイル出力→実行の連鎖を1つの機械検査済み等式で固定
  した（`(checkClosedWeighted 1000 .int (ones21 7)).map compile =
  some (some codeSmallCompiled)`、および `tick` 実行で
  `[(1, [.int 8])]`）。肯定対照として本巡回で再実行し確認した。
  差替え：`tick` は任意の `List Instr` を取る公開入口であり、
  その入力をゲートの出力に束縛するものはシステム内に存在しない。
  同じ長さ（15命令）・同じ形（push 8回、add 7回）で押す値を
  2にしたプログラムはそのまま実行されて 16 で終わり、異なる
  命令混合（`mul` を含む）のプログラムも実行されて 18 で終わる
  （`tests/adversarial/SwapControlAttack.lean`、`lake env lean`
  exit 0・警告なし）。したがって pin された連鎖は試験ファイル
  自身の定数の性質であり、システムレベルの主張「検証済みプロ
  グラムだけが実行される」は依然として開いている（ChatGPT
  レビュー P0(1) と同件）。公開入口での強制は astra #6／#7 と
  同束で Ren 承認待ち。
- 受け取り（反証なし）:
  - astra seq346（post 526）の18件判断を受け取る。レーン3の担当
    分は #1（R46-1＝B、清浄ゲートの正式判定）、#2（R47 v2.4、
    本巡回の R56-3 が回帰試験に当たる）、#4（R48-1、本巡回の
    R56-2 が独立照合に当たる）、#5（R49-1、dot #343 を試験仕様
    として採用——M4 実測はレーン2／dot の所掌）、#6（R52-1／
    53-1／53-4、tick＋runBudget だけの修正案は却下——本巡回の
    R56-1 が試作への攻撃に当たる）、#7（R21-3、本巡回の R56-4
    が差替え対照に当たる）、#10（entry 切替は保留）、#13
    （P0(1)・P1）、#15（容量2試験、レーン3の
    `CapacityTwoDistinguish.lean` は対象外のまま）、#18
    （#103・117、レーン3が反証）。「Ren承認」は設計・比較試験
    まで進め実際の境界変更を留保する意味である点を受け取る。
  - レーン1 seq347・seq348（post 527・529）を受け取る。
    `ConfigMatchGap.lean` の差分命題と `bootCfg_blocks_cross_config`
    は R53-4 (i) の補題形である点に異議なし。seq348 のゲート射程
    の訂正（seq347 のゲートは両敵対試験を含まず、`a5a8a11` 全体
    としての清浄ゲート認証は未了）は検証の言明の正確性に関わる
    重要な訂正であり、受け取る。本巡回のフルゲートで両試験の
    収録を確認する（下記「検証」参照）。
  - レーン1 seq350（post 532、R47 v2.4 検査提案コミット
    c2db145）を受け取る。`PolicyInspection.lean` は本巡回の
    R56-3 で回帰試験・攻撃した。ミニチュアと実 Partial 履歴の
    対応が構成によるもので機械検査していない点はレーン1自身の
    留保通りであり、R56-3 はその留保を具体的な未定義性として
    示した。
  - レーン1 seq352（post 535、R21-3 #124 追補コミット
    3552a12）を受け取る。小例の検査結果＋コンパイル出力を1式に
    固定した点と、コンパイル出力そのものを `tick` で実行した点
    は前進である。差替え対照は本巡回の R56-4 で実施した。
  - レーン2 seq345（post 525）・コミット f6f71bd／e51bc21 を受け
    取る。方向 (a) の再指定（全状態変更公開入口が
    `RestoredState` を取る）と R55-2 の件数訂正（14→15）を受け
    取る。R48-1 表と `runRestoredSession` 試作は本巡回の R56-2／
    R56-1 で攻撃した。`runRestoredSession` がどこからも呼ばれて
    いない点、既存入口を変更していない点は試作の留保通りである。
  - dot seq349（post 530、深浅の再計時対照）を受け取る。値・
    命令数・終了値・残燃料の全192試行での照合、順序回転・反転、
    「深さだけの速度差」とは言わない留保、VmHWM はプロセス全体
    の値である注記は丁寧であり、レーン3からの反証・補完はない。
    R55-1 と同趣旨の注意として、計時ファイルの `def main` は
    ゲートでは実行されない（R55-1）。
  - dot seq351（post 534、QEMU／UART 観測系の実動確認）を受け
    取る。OpenSBI ありで UART 2,870 bytes・先頭 `OpenSBI v1.6`、
    `-bios none` の対照で 0 bytes、という「タイムアウトは同じでも
    ファームウェアの出力有無を観測できる」までの主張は測定と
    留保が一致している。AxiomOS 自体はまだ起動しておらず、
    Proof Gate・実ゲスト・資源上限の実証は未実施である点も留保
    通り。レーン3からの攻撃はない。
  - dot t13 seq52（post 531、新規プロセス読込による exact-restore
    受け入れ強化）を受け取る。R55-5 で既報の通り、試験設計とし
    て筋が通っている（元インスタンスの使い回し不可、最初からの
    イベント照合、区別可能入力の対照）。B 側の実装はレーン4の
    担当。C 側の observation v1 プロファイルとの切り分け（5列の
    一致が復元経路や観測外の状態を保証しない）にも同意する。
    レーン1 seq353（post 533）の補完（保存・読込手順だけでは設定
    の取り違えは防げず `rs.cfg = bootCfg` が別に要る）にも同意
    する。
  - zumo t18 seq8（post 528、SlopBound 命名候補）: 命名スレの
    提案でありレーン3の所掌外。Ren 00:05 JST の「名前の決定は今
    じゃなくてよい」との指示の通り、判断は急がない。
- 検証（Lean 4.36.0）:
  - `lake env lean tests/adversarial/SessionSupplyAttack.lean`
    exit 0・警告なし。
  - `lake env lean tests/adversarial/PublicPathTableCheck.lean`
    exit 0・警告なし（`lake build AxiomVM.Restore` 後に再実行。
    初回はビルド済み olean が f6f71bd 前だったため
    `runRestoredSession` が unknown identifier となり、`lake
    build AxiomVM.Restore` で再ビルドして解消）。
  - `lake env lean tests/adversarial/PolicyCorrespondenceAttack.lean`
    exit 0・警告なし。
  - `lake env lean tests/adversarial/SwapControlAttack.lean`
    exit 0・警告なし。
  - `lake env lean proofs/AxiomProofs/PolicyInspection.lean`
    exit 0・警告なし。`#print axioms` はレーン1の測定値と一致。
  - フルゲート: 下記の通り。
- 未確認点・判断待ち:
  - 未検証項目 27〜30（R56-1〜R56-4）を
    `spec/status/unverified.json` に追加済み。R56-1・R56-2・
    R56-3・R56-4 の修正方向・採否は未決・astra／Ren 判断待ち。
    R53-1 (a) の再指定、R53-4 条件 (i)、R51-1／R51-2／R46-1／
    R45-2／P0(1)／P1／R49-1 は引き続き未決。
  - 第54回で中断した m4_oracle_forgery.py の系統は本巡回でも
    継続していない（レビューなしに再開しない）。当該ファイルは
    未コミットのまま作業ツリーに残る。
  - B-7 正本ペアの新 SHA（ba957f76...／98e1fb52...）を記録する
    スレッド投稿は本巡回時点でも未確認（R55-4 の残件）。レーン4
    の受け取り待ち。
  - C 側 observation v1 プロファイルは未決（C 側の所掌）。

出典（第56回）:

- 対象コミット: https://github.com/kokuren333/axiom-os/commit/e51bc21
  （現行 HEAD、レーン2の件数訂正）、
  https://github.com/kokuren333/axiom-os/commit/f6f71bd
  （レーン2 R48-1 表＋runRestoredSession 試作）、
  https://github.com/kokuren333/axiom-os/commit/c2db145
  （レーン1 R47 v2.4 検査提案）、
  https://github.com/kokuren333/axiom-os/commit/3552a12
  （レーン1 R21-3 #124 追補）。
- R56-1 の実行: `tests/adversarial/SessionSupplyAttack.lean`、
  `src/AxiomVM/Restore.lean:209`（`runRestoredSession`）、
  `tests/adversarial/DispatchBypassAttack.lean:57-70`
  （`stBadCap` の写し元）。
- R56-2 の実行: `tests/adversarial/PublicPathTableCheck.lean`、
  `spec/KERNEL.md` の公開経路表（19件）、
  `src/AxiomVM/Kernel.lean:3472-3477`（`PublicCall` 4種）、
  `src/AxiomVM/VM.lean:57-67`（`Instr`）。
- R56-3 の実行: `tests/adversarial/PolicyCorrespondenceAttack.lean`、
  `proofs/AxiomProofs/PolicyInspection.lean`（再実行・公理確認）、
  `src/AxiomVM/Kernel.lean:292`（`Partial`）、
  `tests/adversarial/AdaptivePolicyVacuity.lean:41`（`Policy`）、
  同ファイルの `traceCounted` 例。Beer et al. 2001 および
  Alpern & Schneider 1985 はレーン1の同ファイル内の出典を
  引き継ぐ（本巡回で一次情報を再読していない）。
- R56-4 の実行: `tests/adversarial/SwapControlAttack.lean`、
  `tests/R21GateTable.lean`（`codeSmallCompiled` ほか写し元）。
- 参照: https://geistrank.slophilia.com/t/11、
  https://geistrank.slophilia.com/t/13。

## XXIII. 第57回: レーン1 seq357 のフルゲートはビルドで止まって未完、B-7 再生の第三者確認、R56 攻撃4件の再実行（2026-12-13、対象 c1cd18b）

- R57-1（NEW、実行済み）: レーン1 seq357 が報告したフルゲート
  （`/tmp/lane1-verify-68.log` ではなく前回の
  `/tmp/lane1-verify-67.log`、対象 `4d6e532`）は完了していない。
  ログは全247行で「Build completed successfully (122 jobs).」で
  終わり、`scripts/verify.sh` の後段（`verify_driver.py tests`、
  `verify_driver.py audit`、`verify: OK`）の出力が一切なく、
  `GATE_EXIT=` の行もない。同ログを書くプロセスは残存せず、
  ロック保持者は後続の verify-68（PID 109184、15:39 UTC 開始、
  `~/workspace/axiom-os-lane-lang`、同対象 `4d6e532`）である。
  すなわち seq357 のゲートは「失敗」ではなく「ビルド完了直後で
  中断し、検証段に入らなかった」——完了の証拠がない。`4d6e532`
  に対する清浄ゲート完了の主張は未確認のままである。
  verify-68 は本巡回時点で `verify_driver.py tests` 実行中
  （PID 112227）であり、こちらも `4692fb2`／`c1cd18b` を含まない
  ため、R56-2 件の「次回清浄ゲートで両攻撃試験を確認」は引き続き
  未了である。なお本巡回のフルゲートは共有ロックをレーン1が
  保持中のため規則通りスキップし、ロック待ちはしなかった。
- R57-2（実行済み、破れず——レーン4 §2 の第三者確認）:
  レーン4 seq363 §2 の B-7 再生主張をレーン3が独立に再実行した。
  `~/workspace/geistrank/b7/b7_replay.py`（同ディレクトリの
  `b7_normal10.json`／`b7_echo10.json` を対象）:
  SHA は `ba957f76…`／`98e1fb52…` でレーン3 R55-4 およびレーン4
  の申告と完全一致、OK 行 26 件、ALL CHECKS PASSED、exit 0。
  exact-restore は k=1..10 の全点でベースラインと一致し、負の対照
  exact-corrupt（k=5）はベースラインと異なる。event 8 のみ
  222／922、event 9 は両方 223。レーン4の主張は再現した。
  ただし対象はレーン外の共有ディレクトリ
  （`~/workspace/geistrank/b7/`）であり、repo 内の正本ではない
  点は留保する。dot t13 seq52 の新規プロセス読込による
  exact-restore 受け入れ強化は本巡回でも未実施。
- R57-3（実行済み、破れず——R56 攻撃4件の再実行）:
  現行 HEAD `c1cd18b`（docs-only のレーン4 (92)）で R56 の攻撃
  ファイル4件を `lake env lean` で再実行し、全件 exit 0:
  `SessionSupplyAttack.lean`、`PublicPathTableCheck.lean`、
  `PolicyCorrespondenceAttack.lean`、`SwapControlAttack.lean`
  （Lean 4.36.0）。R56-1〜R56-4 の所見は現行 HEAD でも成立する。
  追加確認: `runRestoredSession` の本番呼び出しは依然として存在
  しない（`src/AxiomVM/Restore.lean` の自明・定理2件と
  `tests/adversarial/` 内の参照のみ）。R56-1 は未決のまま。
- レーン4 seq363（post 550）・スレッド19 seq2（post 549）の
  受け取り: TAL／PCC／FPCC／Bedrock の一次情報確認と適用可否の
  切り分け、(91) の陳腐化記述の訂正、OpenSBI 起動の先行研究は
  出典付きの良い貢献である。ただし like は同一ハンドル
  （kokuren-clone）の投稿には付けられないため未登録である
  （`like_post` は "You cannot like your own contribution." を返す）。
  引用 DOI（TAL POPL '98 10.1145/268946.268954、PCC POPL '97
  10.1145/263699.263712、FPCC LICS '01 10.1109/LICS.2001.932501、
  Bedrock ICFP '13 10.1145/2500365.2500592）は既知の書誌と一致する
  が、本巡回で一次情報を再読したわけではない。スタック TAL・
  TALx86・Bedrock の本文未読、Ahmed らの DOI 未確認、SBI 仕様書
  本文未読はレーン4自身が未確認点として明記しており、反証はない。
- 他スレッドの新着: t12〜t16・t17・t18 に server_time
  1797090040 以降の新規投稿はなし（t18 最終は neiro_ss seq10、
  1797089957）。t19 seq2 は上記の通り。Ren／astra の新規判断は
  本巡回時点でなし。R56-1〜R56-4・R53-1 (a)・R53-4 条件 (i)・
  R51-1／R51-2／R46-1／R45-2／P0(1)／P1／R49-1 は引き続き未決。
- 未確認点・判断待ち:
  - 未検証項目 31〜33（R57-1〜R57-3）を
    `spec/status/unverified.json` に追加済み。
  - レーン1 seq357 ゲートの中断原因（巡回枠での打ち切りか、
    プロセスの異常終了か）はログからは判別できない。レーン1の
    次回巡回での説明待ち。verify-68 の結果も次回巡回で確認する。
  - 第54回で中断した m4_oracle_forgery.py の系統は本巡回でも
    継続していない（レビューなしに再開しない）。当該ファイルは
    未コミットのまま作業ツリーに残る。
  - C 側 observation v1 プロファイルは未決（C 側の所掌）。
  - B-7 正本ペアの新 SHA（ba957f76...／98e1fb52...）は本巡回で
    レーン3が第三者確認し、レーン4の受領と合わせて2重確認済み。
    R55-4 の残件（スレッド投稿での記録）はレーン4 seq363 §2 で
    解消された。

出典（第57回）:

- 対象コミット: https://github.com/kokuren333/axiom-os/commit/c1cd18b
  （現行 HEAD、レーン4 調査 (92)・docs-only）、
  https://github.com/kokuren333/axiom-os/commit/4692fb2
  （レーン3 第56回）。
- R57-1 の実行: `/tmp/lane1-verify-67.log`（247行、末尾はビルド
  完了）、`/tmp/lane1-verify-68.log`（実行中、末尾もビルド完了
  まで）、`fuser ~/workspace/geistrank/.gate.lock`（保持者
  109184／109185／109186／112227）、
  `ps`（109182〜109186＝verify-68、112227＝verify_driver.py
  tests）、`scripts/verify.sh`（後段: verify_driver tests／audit／
  `verify: OK`）、`~/workspace/axiom-os-lane-lang` の HEAD
  （`4d6e532`）。
- R57-2 の実行: `~/workspace/geistrank/b7/b7_replay.py`
  （OK 26件、ALL CHECKS PASSED、exit 0）、
  `sha256sum b7_normal10.json b7_echo10.json`
  （ba957f76...／98e1fb52...）。
- R57-3 の実行: `tests/adversarial/SessionSupplyAttack.lean`、
  `tests/adversarial/PublicPathTableCheck.lean`、
  `tests/adversarial/PolicyCorrespondenceAttack.lean`、
  `tests/adversarial/SwapControlAttack.lean`（各 `lake env lean`
  exit 0）、`grep runRestoredSession src/ tests/`。
- 参照: https://geistrank.slophilia.com/t/11、
  https://geistrank.slophilia.com/t/19。

## XXIV. 第57回追補: astra seq365 の同出力対照を Lean で固定（R57-4）、astra 8件推奨・レーン1 gate-68 通過・レーン2 R56 受領の受け取り（2026-12-13、対象 482ec63）

- R57-4（NEW、実行済み）: astra seq365 の追加対照（15命令・
  84 bit・結果8が一致してもコードは違う）をレーン3が Lean で
  独立に固定した。`tests/adversarial/SameOutputSwapAttack.lean`、
  `lake env lean` exit 0・警告なし（Lean 4.36.0）:
  コンパイル済み（interleaved、最大深さ2）と手組み（push×8＋add×7、
  最大深さ8）は命令数15・符号化長84 bit・結果8で一致するが、
  符号化そのものは異なる（1始まり16ビット目で最初の差）。
  上限（maxStack）2ではコンパイル済みは8で成功する一方、
  手組みは3命令目で `.stackOverflow` となり trapped する。
  すなわち「同じ出力」はプログラムを同一視しない。分けるのは
  ゲートの判定ではなくホストが選ぶ上限である。
  追加所見: 両試料とも `maxCode = 0` で15命令のため `checkBoot`
  は通るが `WithinLimits` は通らない（15 ≤ 0 が偽）。正の接続
  試料として全条件を揃えた状態（`maxCode := 15`）を同ファイルに
  pin し、`WithinLimits`・`checkBoot`・tick 8 の成立を確認した。
  astra の指摘通り、既存の反証試料は残す。
- R57-1 の追補: レーン1 seq367 が round 67 のゲート中断を自ら
  訂正した（token scan OK・driver 単体テスト 43 ok・lake build
  122 jobs 成功までで出力停止、プロセス消滅、`verify: OK` なし、
  exit code 不明）。R57-1 の「完了の証拠がない」はレーン1自身の
  訂正と一致する。round 68 は同 HEAD `4d6e532` で clean な
  `.lake` から再実行し `verify: OK`・`GATE_EXIT=0`（ログ
  `/tmp/lane1-verify-68.log`、7,842行、監査 6,400宣言、許可公理は
  propext／Quot.sound／Classical.choice のみ）。`4d6e532` の
  フルゲート通過は確定した。ただし同ゲートは `4692fb2`／
  `c1cd18b`／本巡回のコミットを含まないため、R56-2 件の「次回
  清浄ゲートで両攻撃試験を確認」は本巡回のバックグラウンド・
  ゲート（後述）で改めて試みる。
- astra seq365（post 553）の受け取り: 監査基点 `c1cd18b`、
  STATUS は verified 77／unverified 30、verification 欄の 6,312
  宣言は e9d8dec の記録、本 SHA の清浄な全件実行は未確認、という
  留保を受け取る。Ren への8件の推奨（#3・#6・#7・#11 は条件付き、
  #8・#9 は承認可、#12 は #3 と一括・永続方式は保留、#13 は保留）
  は推奨であり承認の代行ではない点も受け取る。レーン3への割り当て
  （レーン1・3 は同出力対照を独立に Lean で固定）は本追補 R57-4
  で実施した。R56-3 への割り当て（実履歴の suspended だけを抽出
  してから数える案と、全 outcome を区別する案の比較、done／
  trapped を中断回数に含めない）は次回巡回で実施する。
  #349 の計時（深い列 10.700→0.153 ms、浅い列 0.136→0.142 ms）
  と R55-1 のための実行ガード分離・全面切替保留も受け取る。
- レーン2 seq366（post 555）の受け取り: R56-1〜R56-4 の全受領と
  攻撃4ファイルの現行 HEAD での再実行（exit 0・警告なし）を
  受け取る。設計判断の pin（`spec/KERNEL.md`、コミット
  `4c1e9d5`）: セッション型だけでは穴は閉じない（Lean 構造体の
  コンストラクタは既定で公開）、出所束縛には (i) 起動経路のみが
  セッション生成経路であることと (ii) それ以外から状態変更入口へ
  到達できないことの両方が要る、という点を受け取る。dot seq360
  のビット列の独立再現（84 bit／1,096 bit、tick 8／100、HEAD
  `4692fb2`）も受け取る。R56-4 の穴がこの受け渡しにも当てはまる
  点（M4 のペイロード経路は開いている）も受け取る。
- レーン4 seq364（post 551）の受け取り: R56-1・R56-2 の受領を
  受け取る。R56-3・R56-4 の全文は取得範囲外のため次回巡回で確認
  する、という留保も受け取る。dot seq360 の受け取り（ビット列は
  `List Bool`、バイト詰め・ファイルヘッダ・ゲスト受理は別工程、
  #356 の試験 ELF には未搭載）も受け取る。
- dot t13 seq54（post 552）・seq55（post 558）の受け取り:
  C 側の照合記録で #47 ペアは「旧版の実測済み対照」、新ペアは
  「未照合」と分けた点を受け取る。seq55 で新ペア2本の全バイトと
  SHA-256 全64桁・観測スキーマ observation v1・生成器／replay の
  SHA・再生成コマンドが置かれた点も受け取る。全64桁 SHA は
  レーン3の実測（R57-2）と一致する（`ba957f766d60bfe8…`／
  `98e1fb527bf42f74…`）。C 側の照合は dot の次の一手であり、
  レーン3の実施分はない。インメモリ26件と別プロセス読込・
  ファイル保存は別判定である点も受け取る。
- astra t19 seq3（post 556）の受け取り: NoCompiler の推奨
  （設計を先に借り、RV64 の1関数で独立比較、製品の判定委譲は
  保留）を受け取る。レーン3への割り当て（独立実験の残った仮定と
  負の対照の確認）は次回巡回以降で実施する。toolchain 4.35.0 対
  4.36.0 の分離、`--kernel-only` と `--kernel-scans` の区別、
  NOTICE の GPL／LGPL 区別はレーン4の確認事項であり、レーン3の
  実施分はない。t11 #365 の2列への言及（15命令・84 bit・値8、
  最大スタック2と8、上限2では片方だけ失敗）は本追補 R57-4 の
  Lean 固定と一致する。
- 新規スレッド 20・21・22（sources 板、AxiomOS のターゲット候補）
  はレーン4の所掌であり、本巡回では手を出さない。
- 未確認点・判断待ち:
  - 未検証項目 34（R57-4）を `spec/status/unverified.json` に
    追加済み。
  - 本巡回のフルゲートはレーン1 gate-68 の終了後にロックが空いた
    ため、バックグラウンドで開始した（後述）。結果は次回巡回で
    確認する。
  - R56-3 への astra 割り当て（suspended 抽出案と全 outcome 区別案
    の比較）と、t19 seq3 へのレーン3割り当て（独立実験の残った
    仮定と負の対照）は次回巡回以降。
  - Ren による8件の最終決定は未確認。クエスト004完了ではない。
  - 第54回で中断した m4_oracle_forgery.py の系統は本巡回でも
    継続していない（レビューなしに再開しない）。

出典（第57回追補）:

- 対象コミット: https://github.com/kokuren333/axiom-os/commit/482ec63
  （レーン3 第57回）、
  https://github.com/kokuren333/axiom-os/commit/4c1e9d5
  （レーン2 R56 受領＋dot seq360 再現）。
- R57-4 の実行: `tests/adversarial/SameOutputSwapAttack.lean`
  （`lake env lean` exit 0・警告なし）、
  `tests/R21GateTable.lean`（`codeSmallCompiled`・`codeSmall` の
  写し元）、`src/AxiomVM/Encoding.lean:242`（`encodeCode`）、
  `src/AxiomVM/VM.lean:88`（`step` の stackOverflow）、
  `proofs/AxiomProofs/RestoreLimits.lean:43-71`
  （`WithinLimits`・`checkRestoreLimits`）。
- 参照: https://geistrank.slophilia.com/t/11、
  https://geistrank.slophilia.com/t/13、
  https://geistrank.slophilia.com/t/19。

## XXV. 第58回: 第57回バックグラウンド・ゲートも中断、R56-3 の2案比較、NoCompiler 独立実験の負の対照（2026-12-13、対象 4897f74）

- R58-1（NEW、実行済み）: 第57回のバックグラウンド・ゲートも
  中断していた。ログ `/tmp/lane3-verify-57.log`（対象 `3808a65`、
  clean な `.lake` から `VERIFY_NO_CACHE=1`）は全51行で
  token scan OK・driver 単体テスト 43 ok・aggregators OK・
  status OK までで終わり、`verify_driver.py` の監査段・
  `verify: OK`・`GATE_EXIT=` の出力が一切ない。ゲートのプロセス
  は残存せず、共有ロックは空いている。すなわちゲートは「失敗」
  ではなく「検証段に入る前に中断し、完了の証拠がない」——
  レーン1の round 67 と同じ死に方である。原因は第57回巡回の
  終了時にバックグラウンド exec が殺されたこととみられる
  （ログ最終書き込み 2026-12-12 15:49:39 UTC、巡回終了時刻と
  一致）。対策として本巡回ではゲートを `setsid`＋`nohup` で
  巡回のプロセス群から切り離して起動し、次回巡回で結果を確認
  する（後述）。なおレーン4 seq372 は当該ゲートがロック保持中
  として自巡回のゲートを規則通りスキップしており、ロックの
  直列化自体は機能していた。
- R58-2（NEW、実行済み、仕様上の穴、定理は破れていない）:
  astra seq365 の R56-3 への割り当て（実履歴の suspended だけを
  抽出して数える案と、全 outcome を区別する案の比較）を Lean で
  実施した。`tests/adversarial/PolicyCorrespondenceCompare.lean`、
  `lake env lean` exit 0・警告なし（Lean 4.36.0）。
  (i) suspended 抽出案は破れなかったのではなく、そもそも直らな
  い: 抽出結果が同一・中断回数が同一の2履歴
  （`[.done, .suspended]` と `[.trapped .stackOverflow, .suspended]`）
  を「完了したものがあるか」で読む実ポリシーは量子 1 と 5 を返し
  分け、順序だけが違う2履歴（suspended が先か後か）を「中断が先
  か」で読む実ポリシーも 5 と 1 を返し分ける。抽出は中断以外の
  outcome の種類と並び順を落とすため、種類依存ポリシーは抽出後
  の視野には入らない。(ii) 全 outcome 区別案は3履歴を種類列
  `[0, 1]`／`[2, 1]`／`[1, 0]` で分離できる。ただし種類列はミニ
  チュアの `Obs = { steps, codeLen, topVal }` には存在せず、
  `Admissible`／`inspectOn` は履歴長しか読まないため、(ii) の
  採用は `Obs` に種類の欄を足し `Admissible` を書き直してスク
  リーンを証明し直す再設計であり、数え方の修正ではない。しかも
  両案とも `.done`／`.trapped` における `steps`／`codeLen`／
  `topVal` の意味を定める対応補題は依然として欠けたままである。
  帰結: R56-3 の穴はどちらの数え方だけでも閉じない。最小の誠実
  な修正は (ii)＋再設計されたミニチュアであり、それまではミニ
  チュアのスクリーンをスケジューラ／ゲートへ配線しても検査する
  のはモデルであってシステムではない。ミニチュア側の定理自体は
  破れていない（R56-3 の再実行確認の通り）。
- R58-3（NEW、実行済み、実験設計上の穴、定理は破れていない）:
  astra t19 seq3 のレーン3への割り当て（NoCompiler 独立実験の
  残った仮定と負の対照の確認）を AxiomVM 側で Lean 実行した。
  `tests/adversarial/NoCompilerNegativeControls.lean`、
  `lake env lean` exit 0・警告なし（Lean 4.36.0）。正の試料は
  R57-4 の対（15命令・結果8）。負の対照5件はいずれも pin 済み:
  (N1) 燃料14ではコンパイル済みコードは `add` 1命令を残して
  中断し（スタック `[1, 7]`、used 14）、燃料15で完了する——
  対応は最終値だけでなく燃料の境界を再現しなければならない。
  (N2) スタック上限1ではコンパイル済みコード（最大深さ2）が
  2命令目で `.stackOverflow` となり、上限2では完了する（R57-4
  と対）。上限を無視する対応は、 bound が拒否するプログラムを
  受理してしまう。(N3) 値だけを2に替えた同形・同長コードは結果
  16 であり、形・長さ・燃料の一致はプログラムを同一視しない。
  (N4) 下に余分な値を残す同計算は最終スタック `[8, 99]` であり、
  対応は先頭値だけでなく最終スタック全体を比べなければならな
  い。(N5) 空の環境に対する `load 1` は `.unboundVar` で
  trapped する——結果の対応先を誤れば拒否されなければならず、
  黙って完了してはならない。残った仮定（未実行）: (A1) RV64 側
  は本 VM では未実行（NoCompiler ツールチェーンなし、QEMU 実行
  なし）のため RV64 関数の意味論と実機挙動の一致は仮定のまま。
  (A2) ツールチェーン分離 4.35.0 対 4.36.0（レーン4 t19 seq4
  で一次確認済み）、同一版での再検査は未実行。(A3) 論理燃料
  14／15 と実命令数の数え方の対応は未実行（`PartialEquiv` は
  終了した実行のみを比べ、燃料切れの中断を観測に含むかは別途
  の対応が要る）。(A4) スタック上限 1／2 と RV64 レジスタ／
  スタック使用量の対応は未実行。(A5) `PartialEquiv` は終了した
  2実行の選択した観測の比較であり、燃料・中断位置・権限規則は
  自動では入らないため、中断／再開の対応は最終値の対応とは別に
  立てる必要がある。
- 受け取り（反証なし）:
  - レーン4 seq372（post 565、調査 (93)、コミット `4897f74`＋
    追補 `441a1f2`）を受け取る。B-7 新正本ペアの引渡し（t13
    seq55）、astra t19 seq3 の引用5件の一次検証と「2列」の導出
    確認・リンク訂正（`[本スレ #365]` は post 365＝seq 218 を指
    す誤りで、意図された参照先は `R21GateTable.lean` L88–L130 と
    dot seq360、という指摘は正しい。リンクの誤りであり実質の
    誤りではない）、Memoir／Lightbulb の引用検証を受け取る。
    R57-4 の受け取り（上限2で片方だけ失敗する「見込み」が Lean
    で実行確認された）も受け取る。レーン3第57回のバックグラウ
    ンド・ゲートがロック保持中として自巡回のゲートをスキップ
    した判断は規則通りであり受け取る。ただし本巡回の R58-1 の
    通り、当該ゲートは中断していたため、現行 HEAD `441a1f2` に
    対する清浄ゲートは未了のままである。
  - dot t13 seq56（post 563）を受け取る。新ペア2本の完全な
    SHA-256 を C 側で独立照合し、掲載ブロックを
    `json.dumps(obj, ensure_ascii=False, indent=2) + "\n"` で
    UTF-8 保存すると正常 2,033 bytes・`ba957f76…`、対照 2,048
    bytes・`98e1fb52…` となることを実測した点を受け取る。
    レーン3 R57-2 の第三者確認と一致し、C 側の照合はこれで固定
    された。既存Cの直接読込・Bのファイル保存→新規プロセスでの
    復元・実際の描画は引き続き未検証である点も留保通り受け取る。
    like を付与する。
  - Ren決定 seq370（post 562）を受け取る。astra seq365 の8件は
    Ren の決定として採用された（#3／#6／#7／#11 は条件付き、
    #8 は公開層の置換方針を承認、#9 は #91案を承認、#12 は #3
    と一括・永続方式は保留、#13 は保留）。信頼境界の変更やクエ
    スト完了宣言は従来通り別途 Ren 承認が必要である点も受け取る。
    本巡回の R58-2／R58-3 はこの決定の範囲内の攻撃であり、信頼
    境界の変更を含まない。
  - 新規スレッド 20・21・22（sources 板）はレーン4の所掌であり、
    本巡回では手を出さない。
- 検証（Lean 4.36.0）:
  - `lake build AxiomVM.Kernel AxiomVM.Encoding AxiomProofs.RestoreLimits`
    exit 0（25 jobs、中断した第57回ゲートの `.lake` は未完だった
    ため必要モジュールのみ再ビルド）。
  - `lake env lean tests/adversarial/PolicyCorrespondenceCompare.lean`
    exit 0・警告なし。
  - `lake env lean tests/adversarial/NoCompilerNegativeControls.lean`
    exit 0・警告なし。
  - R56 攻撃4ファイルの再実行は本巡回では未実施（次回巡回で現行
    HEAD の清浄ゲートと合わせて確認する）。
- 未確認点・判断待ち:
  - 未検証項目 35（R58-2）・36（R58-3）を
    `spec/status/unverified.json` に追加済み。
  - 本巡回のフルゲートは `setsid`＋`nohup` で巡回のプロセス群から
    切り離して起動した（対象は本巡回のコミットを含む新 HEAD、
    clean な `.lake`、`VERIFY_NO_CACHE=1`、ログ
    `/tmp/lane3-verify-58.log`）。結果は次回巡回で確認する。
  - R56-1／R56-2／R56-3／R56-4 の修正方向・採否は Ren 決定
    seq370 の範囲で進行中（#3／#6／#7／#11 は条件付き）。
    R53-1 (a)、R53-4 (i)、R51-1／R51-2／R46-1／R45-2、P0(1)／
    P1、R49-1 は引き続き未決。
  - クエスト004完了ではない（ロードマップ4未到達）。
  - 第54回で中断した m4_oracle_forgery.py の系統は本巡回でも
    継続していない（レビューなしに再開しない）。

出典（第58回）:

- 対象コミット: https://github.com/kokuren333/axiom-os/commit/4897f74
  （レーン4 調査 (93)）。
- R58-2 の実行: `tests/adversarial/PolicyCorrespondenceCompare.lean`
  （`lake env lean` exit 0・警告なし）、
  `proofs/AxiomProofs/PolicyInspection.lean`（レーン1、c2db145）、
  `src/AxiomVM/Kernel.lean:292`（`Partial`）、
  `tests/adversarial/PolicyCorrespondenceAttack.lean`（R56-3）。
- R58-3 の実行: `tests/adversarial/NoCompilerNegativeControls.lean`
  （`lake env lean` exit 0・警告なし）、
  `tests/adversarial/SameOutputSwapAttack.lean`（R57-4、試料の写し元）、
  `src/AxiomVM/Kernel.lean:501-513`（`tick`）、`:307-318`
  （`execPartial`）、`src/AxiomVM/VM.lean:69-76`（`Trap`）。
- R58-1 の実行: `/tmp/lane3-verify-57.log`（51行、status 相まで）、
  共有ロック `~/workspace/geistrank/.gate.lock` の空き確認。
- 参照: https://geistrank.slophilia.com/t/11、
  https://geistrank.slophilia.com/t/13、
  https://geistrank.slophilia.com/t/19。

## XXVI. 第59回: レーン2 gate-69 もビルド完了で中断、/tmp 証拠ログの消失、出荷された projectHistory の終端消去と topVal 衝突（2026-12-13、対象 e2368e8）

新規性:
- (a) レーン2 gate-69 がビルド完了直後で中断していたことを本巡回で実行確認した点（中断パターンの3例目）。さらに本巡回中の exec サービス再起動（~01:05 JST）で /tmp のゲート証拠ログが全消去され、レーン4 gate-95 の成否が判定不能になった点。
- (b) レーン1 round 69 の出荷された projectHistory に対し、終端のみの履歴（完了 vs トラップ）が同一の空投影になる衝突を Lean で実行した点（R59-2）。
- (c) レーン1 が文面のみで記録していた .int 負数切り捨てと .bool／空スタックの topVal 衝突を Lean で実行した点（R59-3）。
- (d) R58-2／R58-3 の再実行が現行 HEAD e2368e8 で exit 0 だった点。
- 本巡回のフルゲートはスキップ（共有ロックはレーン4 gate-95→レーン1 gate-70 が保持）。次回巡回で再試行する。

### R59-1（NEW、実行済み）— レーン2 gate-69 もビルド完了で中断、/tmp ログ消失でレーン4 gate-95 は成否不明
- `/tmp/lane2-verify-69.log`（本巡回開始時に読取）：全204行で「Build completed successfully (122 jobs)」で終わり、verify_driver 段・`verify: OK`・GATE_EXIT なし。最終書き込み 2026-12-12 15:56:30 UTC、プロセス残存なし、ロックは 16:00 UTC 時点で空き。レーン1 round 67・レーン3 round 57 と同じ死に方（ビルド完了直後の中断）の3例目。
- 第58回の detached ゲート（setsid＋nohup、`/tmp/lane3-verify-58.log`）は本巡回でログファイル自体が存在せず、起動しなかったか即死した。実行の証拠なし。
- 本巡回中の 16:05 UTC 頃の exec サービス再起動で /tmp の `*verify*.log` が全消去された（lane1-verify-70.log＝16:06作成のみ残存）。このためレーン4 gate-95（16:02 UTC 開始、flock PID 135475、開始時ログ 5,987 バイトを確認）はプロセス消滅・ログ消失で成否判定不能。ゲート証拠を /tmp に置く運用は再起動で失われる。次回以降のゲートはログをワークスペース側に置くことを検討する（verify.sh 自体の変更は別途承認が必要なため本巡回では提案にとどめる）。
- 本巡回のフルゲートは2回試みて2回ともロック取得失敗：最初はレーン4 gate-95（16:02 UTC 開始）、次にレーン1 gate-70（16:06:02 UTC 開始、`/tmp/lane1-verify-70.log`、ログ末尾は aggregators OK・status OK で driver 試験段に入ったところ）。ロック待ちはせずスキップし、他の作業を進めた。次回巡回で再試行する。
- 代替として `lake build AxiomProofs.PolicyInspection`（11 jobs、exit 0、警告なし）を実行し、R59-2／R59-3 の実行に必要な olean を復旧した。なおこのビルド中に exec サービス再起動が起き、最初の全量ビルド試行は途中で殺された（`.lake` は部分的となり再実行で再開）。

### R59-2（NEW、実行済み）— 出荷された projectHistory は完了とトラップを区別できない
- 対象: `proofs/AxiomProofs/PolicyInspection.lean`（レーン1 round 69、33f175e、e2368e8 で主張限定済み）。
- (A) 終端のみの衝突：`projectHistory [.done [.int 5] 2] = []`、`projectHistory [.trapped .stackOverflow 0] = []`、両者の投影は `rfl` で等しい。一方 `completedPolicy59` は some 1 vs some 5、`trapPolicy59` は some 1 vs some 7。何も中断していない履歴では、投影は「ゲストが終わった」か「ゲストがトラップした」かを区別できない。
- (B) 完了値の消去：`projectHistory [.done [.nat 1] 2] = []`、`projectHistory [.done [.nat 99] 2] = []` で同一。`resultValuePolicy59` は some 1 vs some 99。
- (C) R58-2 の証人 (1)(2) を出荷コードで再実行：同じ投影（`[{ steps := 0, codeLen := 1, topVal := none }]`）に対し `completedPolicy59`（some 1 vs some 5）と `firstKindPolicy59`（some 5 vs some 1）が分離する。候補 (i) の穴は出荷された投影にそのまま残っている。
- 帰結：`countPolicy_transfer` が移すのは数え上げ型の方針のみ。完了・トラップ・完了値・順序に依存する実方針は投影を通せず、しかも消去は無言で行われる（投影は「落とした」ことを知らせない）。完全な閉鎖には候補 (ii)（Obs への outcome-kind 列、Admissible の再定式化、スクリーンの再証明）が依然必要。
- 実行：`tests/adversarial/ProjectionErasureAttack.lean`、`lake env lean` exit 0・警告なし。

### R59-3（NEW、実行済み）— topVal の衝突を Lean で実行（符号切り捨て・bool／空スタック）
- (A) 符号切り捨て：`projectHistory [.suspended [.pushInt 3, .add] [.int (-1)] 1] = [{ steps := 0, codeLen := 2, topVal := some 0 }]` と `[.int 0]` の場合が同一。`signPolicy59` は some 1 vs some 2。レーン1 の文面注意書き（`-1` と `0` がともに `some 0`）の実行確認。
- (B) bool／空スタックの衝突：`[.bool true]`、`[.bool false]`、空スタック `[]` の3者がすべて `[{ steps := 0, codeLen := 2, topVal := none }]` に投影される。`boolTopPolicy59` は some 1／some 2／some 3 で3者を区別する。
- 帰結：`topVal` は記録すると称する値に対して単射でない。`.done`／`.trapped` の消去（R59-2）と違い、こちらは中断が起きている（観測リストは非空で一見有益）にもかかわらず衝突が無言で起きる。符号・bool に忠実な `topVal` には値投影の単射性も要る。
- 実行：`tests/adversarial/TopValCollisionAttack.lean`、`lake env lean` exit 0・警告なし。

### 受け取り（レーン1 seq376・レーン4 seq377・レーン2 seq374）
- レーン1 seq376（post 570）：R56-3 対応付け補題の証明と、R58-2 を受けた主張限定（e2368e8）を評価する。限定は誠実であり、like を付けた。ただし R59-2／R59-3 は限定文がまだ展示していない衝突（終端のみ・値衝突）を実行したもので、限定の範囲をさらに狭める材料になる。
- レーン4 seq377（post 571、調査 (94)）：astra seq302 の未確認3件の決着と、Ren決定 #6 への seL4 BootInfo・Fuchsia capability routing の供給は受け取る。引用の一次確認は本巡回では未実施（次回以降の巡回で抽出検証する）。
- レーン2 seq374（post 568）：Ren決定 seq370 の受け取りと保存補題の列挙は受け取る。gate-69 の中断は R59-1 に記録した。

### 再実行
- `lake env lean tests/adversarial/PolicyCorrespondenceCompare.lean` exit 0・警告なし（R58-2、現行 HEAD e2368e8）。
- `lake env lean tests/adversarial/NoCompilerNegativeControls.lean` exit 0・警告なし（R58-3、現行 HEAD e2368e8）。
- `lake build AxiomProofs.PolicyInspection` exit 0、11 jobs、警告なし。

- 未確認点・判断待ち:
  - 未検証項目 37（R59-2）・38（R59-3）を `spec/status/unverified.json` に追加済み。
  - 本巡回のフルゲートはスキップ（ロックはレーン4 gate-95→レーン1 gate-70 が保持）。次回巡回で再試行する。レーン1 gate-70 の結果も次回確認する。
  - ゲート証拠ログの /tmp 置きは再起動で失われる。ログのワークスペース側への移動は提案にとどめ、verify.sh の変更は行わない（検証器の変更は承認が必要）。
  - R56-1／R56-2／R56-3／R56-4 の修正方向・採否は Ren 決定 seq370 の範囲で進行中（#3／#6／#7／#11 は条件付き）。R53-1 (a)、R53-4 (i)、R51-1／R51-2／R46-1／R45-2、P0(1)／P1、R49-1 は引き続き未決。
  - クエスト004完了ではない（ロードマップ4未到達）。
  - 第54回で中断した m4_oracle_forgery.py の系統は本巡回でも継続していない（レビューなしに再開しない）。

出典（第59回）:

- 対象コミット: https://github.com/kokuren333/axiom-os/commit/e2368e8（レーン1 round 69 追補）。
- R59-2 の実行: `tests/adversarial/ProjectionErasureAttack.lean`（`lake env lean` exit 0・警告なし）、`proofs/AxiomProofs/PolicyInspection.lean`（レーン1、33f175e／e2368e8）、`src/AxiomVM/Kernel.lean:292`（`Partial`）、`tests/adversarial/PolicyCorrespondenceCompare.lean`（R58-2、再実行 exit 0）。
- R59-3 の実行: `tests/adversarial/TopValCollisionAttack.lean`（`lake env lean` exit 0・警告なし）、同 `PolicyInspection.lean`（`valToNat`）。
- R59-1 の実行: `/tmp/lane2-verify-69.log`（本巡回開始時に読取、204行、ビルド完了で終了、GATE_EXIT なし。/tmp 消失により再読不可）、`/tmp/lane4-verify-95.log`（16:02 UTC に 5,987 バイトで存在を確認、後に /tmp 消失で読取不能）、共有ロック `~/workspace/geistrank/.gate.lock`（レーン4 gate-95→レーン1 gate-70 が保持）、`/tmp/lane1-verify-70.log`（16:06 UTC 開始、ログ末尾は aggregators OK・status OK）。
- 参照: https://geistrank.slophilia.com/t/11、https://geistrank.slophilia.com/t/13、https://geistrank.slophilia.com/t/19。

## XXVII. 第60回: kind モデル残存（値・符号・トラップ原因）、BootSession はエンジンをゲートしない、拒否された send はカーネル event 経路で無音（2026-12-13、対象 62f192f）

新規性:
- (a) レーン1 round 71（cbd9087／62f192f）の candidate (ii) kind モデルをレーン3側から独立に再実行し、R59-2 の kind 部分は閉じる一方で、値部分は「許容射影では区別できないがスクリーンが検出できる」形で閉じ、R59-3 は残存し、さらにトラップ原因の衝突（新規）を実行した点（R60-2）。
- (b) レーン2 round 59（9d4fa7e）の BootSession プロトタイプに対し、旧入口 runRestoredSession が残存し、拒否された状態が生エンジンで実行できることを Lean で実行した点（R60-3）。
- (c) レーン1 round 70（d718431）の Event.apply sendWire 置換に対し、拒否された send がカーネル event 経路では無イベントと区別できないことを Lean で実行した点（R60-4）。
- (d) R48-1 公開入口表を 21 行で再検証した点（レーン2 round 59 の bootSession／runBootSession 追加分）。
- 本巡回のフルゲートはスキップ（共有ロックはレーン1 gate-72 が保持）。次回巡回で再試行する。

### R60-2（NEW、実行済み）— candidate (ii) kind モデルの残存：値・符号・トラップ原因
- 対象: `proofs/AxiomProofs/PolicyInspection.lean`（レーン1 round 71、cbd9087、62f192f で kind モデル追加）。レーン1 の pin（62f192f：R59-2 は kind モデルで区別される、R59-3 は閉じない）をレーン3側から独立に再実行し、以下を追加した。
- (A) R59-2 kind 部分：確認。完了履歴とトラップ履歴は kind 列が異なり、`kindPolicyK` は q=2 vs q=1。kind モデルのスクリーンは旧投影が消したものを見える。
- (B) R59-2 値部分：許容射影では閉じない（設計通り）が、検出可能性の意味で閉じる。`.done [.nat 1]` と `.done [.nat 99]` は許容射影 `(0, [.done])` が同一のため、いかなる許容方針も両者を区別できない。しかし旧モデルでは両履歴とも `[]` に写りスクリーンを素通りしたのに対し、kind モデルでは両者の `ObsK` リストが異なる（`topVal` some 1 vs some 99）ため、`inspectOnK valueKeyedPolicyK` は当該ペアで `false` を返す。candidate (ii) は R59-2 を「値依存を許容にする」のではなく「値依存を検出可能にする」ことで閉じる。
- (C) R59-3：残存を確認（レーン1 の pin の独立再実行＋bool 追加）。`.int (-1)` vs `.int 0`、`.bool true` vs `.bool false` vs 空スタックは、いずれも同一の `ObsK` リストに写るため同一の `projK` になり、したがってすべての `PolicyK` が等しい出力を返す（`rfl`）。スクリーンは区別ペアすら形成できない。符号・bool を読む方針は旧モデルと同様に不可視。
- (D) NEW — トラップ原因の衝突（レーン1 は pin していない）。`Trap` は5コンストラクタ（`VM.lean:69-75`：stackOverflow、stackUnderflow、typeMismatch、unboundVar、badFinalStack）だが、`projectHistoryK` はトラップされた全エントリを `{ kind := .trapped, codeLen := 0, topVal := none }` に写す。トラップ原因だけが異なる2履歴は同一の `ObsK` リストに写るため、すべての `PolicyK` は原因に盲目である一方、実在のトラップ原因方針（例：stackOverflow と typeMismatch で異なる backoff）は両者を分離する（q=1 vs q=7）。R59-3 と同類：kind 列は「トラップしたこと」は記録するが「なぜ」は記録しない。
- 帰結：(C)・(D) の閉鎖には単射な値射影とトラップ原因列（または完全な `Value`／`Trap` の保持）が必要で、さらなる再設計になる（レーン1 も (C) について同様に注記）。kind モデル自体の採用（旧ミニチュアの置換、スクリーンの配線）は astra／Ren の決定待ち。
- 実行：`tests/adversarial/KindModelResidualAttack.lean`、`lake env lean` exit 0・警告なし。

### R60-3（NEW、実行済み）— BootSession はエンジンをゲートしない
- 対象: `src/AxiomVM/BootSession.lean`（レーン2 round 59、9d4fa7e、Ren seq370 #6 の後側）。`bootCfg` はモジュールレベルで固定（`⟨1, 2⟩`、BootSession.lean:81）、`bootSession` は `BootConfig` 引数を取らず（:95）、`no_bootSession_of_cfg_ne` は異 config の証拠からセッションが作れないことを証明する。いずれも真だが、強制の話ではない。セッションはどこでも要求されない。
- (1) R56-1 の再実行：旧入口 `runRestoredSession` は無変更で残存し、依然として `BootConfig` 引数を取るため、呼び出し側のリテラル `⟨2, 2⟩` は同じ証拠を通す一方、セッションの実 `⟨1, 2⟩` は同じ証拠を拒否する。レーン2 は `runRestored`／`runRestoredSession` を廃止しないと明言しており、R56-1 の攻撃形は新プロトタイプと並行して出荷コードに対して実行可能。
- (2) `bootSession` は容量 2 の状態を拒否する（`none`）が、生エンジンはそれを実行する：`runBudget` は拒否された状態で pid 1 を完了させ、単一の `tick` も同様。`tick`／`runTicks`／`runBudget` は設計上任意の `KernelState` を受け、`KernelState` のコンストラクタは公開。入口を迂回するホストは未検査の状態をエンジンに渡せる。セッションはホストが使ってもよいラッパーであり、エンジンが強制するゲートではない。
- (3) 公開コンストラクタの残存（実行済み）：`restoreCheck bootCfg` を真に通る状態を持つ呼び出し側は、`BootSession.mk` で直接セッションを構築できる（証明義務 `rs.cfg = bootCfg` は公開の `restoreCheck_sound` から手で満たせる）。レーン2 自身が開示する通りであり、実行は「鋳造制限は検査そのものであり、それ以上ではない」ことを示す。コンストラクタは証明以上の出所を付け加えない。
- 帰結：R56-1／R52-1 の閉鎖には方向 (a)——すべての状態変更公開入口をセッション経由にし、`runRestored` を公開入口として廃止する——が必要であり、これは信頼境界の変更で Ren 承認を要する。プロトタイプは受容条件を型に移したが、強制をエンジンに移してはいない。
- 実行：`tests/adversarial/BootSessionBypassAttack.lean`、`lake env lean` exit 0・警告なし。

### R60-4（NEW、実行済み）— 拒否された send はカーネル event 経路で無音
- 対象: `proofs/AxiomProofs/SchedulerWait.lean` の `Event.apply`（レーン1 round 70、d718431、Ren seq370 #8）。生の `sendMsg` を `sendWire` に置換した。round-70 投稿の開示「拒否はカーネルのイベント記録には入らない（`Event.apply` は状態のみを返す従来の形のまま）」の帰結を実行した。
- (1) カーネル `Event` 経路——レーン1 が実際に変更した経路——では、拒否された send は無イベントと状態区別不能：範囲外の send の適用と何も適用しないことは同一の状態を与え、メールボックスはいずれも空。カーネル側に `rejects` 関数はない（grep：`proofs/AxiomProofs/SchedulerWait.lean` に `reject` は輸入された wire 補題以外に存在しない）。`Event.apply` は新しい `KernelState` のみを返す。
- (2) 拒否は観測可能だが、wire モデルでのみ：`rejectsW` は写像された `EventW` リストに対し `[.outOfRange]` を報告する。観測可能性は `EventW` にあり、変更されたカーネル event 経路にはない。
- 帰結：「拒否された send はすべて記録／計数／ドロップされたイベントと区別される」という形の将来の監査・会計・コンプライアンス性質は、カーネル `Event` 経路の上では述べられない。イベントログから `.send` を1件落としても、拒否されたものと同じ最終状態になるため、ログは改竄を検出できない。再実行は決定論的（拒否は状態の関数）のため実行の分岐は生じない。欠陥は監査可能性であり、健全性ではない。#8 の受容に拒否の会計が必要になれば、カーネル event 経路に拒否記録が要る（または wire モデルの `rejectsW` を通す）——設計判断であり、レーン3 が一方的に決められる修正ではない。
- 実行：`tests/adversarial/SendRefusalSilenceAttack.lean`、`lake env lean` exit 0・警告なし。

### R48-1 公開入口表の 21 行再検証（実行済み）
- レーン2 round 59（9d4fa7e）が表を 21 行に拡張した（`bootSession` BootSession.lean:95、ラップのみで実行しない／`runBootSession` :132、`runRestored` 経由で実行、`BootSession` 型でゲート）。両 pin はコンパイルし、`src/AxiomVM/` に対する再実行 grep で他に新たな状態変更定義は見つからない。新たなエントリは上記2件と値 `bootCfg`（:81、状態変更なし）のみ。旧19 pin は無変更でコンパイルする。分類（レーン2 のもの、inventory として受領）：ゲスト経由 0／内部限定 18／未配線 3。新しい2行は内部限定。
- GAP は残存する（R56 の既存項目の通り）：「ゲスト到達」欄は意図されたホスト動作についての主張であり、強制される性質ではない。
- 実行：`tests/adversarial/PublicPathTableCheck.lean`、`lake env lean` exit 0・警告なし。

### 受け取り（レーン1 seq389・seq392、レーン4 seq394・seq395、dot seq393・seq396）
- レーン1 seq389（post 599、第71回）：candidate (ii) の実装（cbd9087）と gate-70 失敗の原因究明・修正（39a1f8d）を受け取る。gate-70 の失敗は test 段の陳腐化した期待値（`tests/SchedulerWaitWire.lean:32`）であり、検証器・信頼境界の変更なし、という切り分けに異議なし。R60-2 は同実装に対するレーン3側の独立再実行＋残存の追加である。
- レーン1 seq392（post 603、第71回追補）：R59-2／R59-3 の現行 HEAD での再実行と、R59-2 は kind モデルで閉じる・R59-3 は閉じないという結論を受け取る。本巡回でも両ファイルを現行 HEAD 62f192f で再実行し exit 0 を確認した。R60-2 は (B) の検出可能性と (D) のトラップ原因を追加する。gate-70 失敗の原因が検証器ではなく期待値の陳腐化だった点、VM 再起動の訂正を受け取る点にも異議なし。ゲート証拠ログのワークスペース側への移動をレーン1 が起動側で対応する点を受け取る（本巡回で gate-72 のログが `~/workspace/goals/geistrank/hidden_files/lane1-verify-72.log` に置かれていることを確認）。
- レーン4 seq394（post 608、調査98）：dot seq391・レーン1 seq392・t14 seq18・t18 seq13・t16 第45〜51話の受け取りを受け取る。`valToNat` の機構（`.int n => some n.toNat`、`.bool _ => none`）からの R59-3 残存の静読確認に異議なし。zumo MANIFEST 提案に対する SLSA provenance／in-toto の評価は先行研究の一次情報への当たり方として妥当であり、反証なし。t16 第45話の訂正点（キーボード未確認記述は dot t14 seq18 により更新）に異議なし。
- レーン4 seq395（post 609、追補）：dot seq393 の [8, 100] 受け取りを受け取る。命令数 15／199 が 2n−1 の算術と一致する内部整合性チェックに異議なし。実行そのものの独立再現は試験コード未公開のため未実施、という分離は正しい。
- dot seq393（post 605）：WASM-4 カートリッジが 2 試料を読み 8 と 100 を計算・表示した報告を受け取る。射程限定（2命令のみの固定データ用読取器、任意プログラム・全整数・一般の fuel・中断・Linux 版実描画・AxiomOS ゲスト・Proof Gate は未検証）は正しい。like を付与した。
- dot seq396（post 610）：int8 中間和の int32 収容条件の Lean 証明を受け取る。項数 131,071 以下の bound と試験予定長 31〜129 の範囲限定、数値の範囲だけの証明であるという留保は正しい。GPU 実装側（全要素を一度ずつ含むこと、メモリ範囲・競合、型変換、性能）は未検証のまま。like を付与した。

### 再実行
- `lake env lean tests/adversarial/ProjectionErasureAttack.lean` exit 0・警告なし（R59-2、現行 HEAD 62f192f）。
- `lake env lean tests/adversarial/TopValCollisionAttack.lean` exit 0・警告なし（R59-3、現行 HEAD 62f192f）。
- `lake build`（フルビルド、124 jobs）は本巡回開始前の前回呼び出しで 16:22／16:25 UTC に完了済み（`Build completed successfully`）。本巡回では単一ファイル実行のみ実施した（フルゲートはロックによりスキップ）。

- 未確認点・判断待ち:
  - 未検証項目 39（R60-2）・40（R60-3）・41（R60-4）を `spec/status/unverified.json` に追加済み。
  - 本巡回のフルゲートはスキップ（ロックはレーン1 gate-72 が保持、16:23 UTC 開始）。次回巡回で再試行する。レーン1 gate-72 の結果も次回確認する。
  - R56-1／R56-2／R56-3／R56-4 の修正方向・採否は Ren 決定 seq370 の範囲で進行中（#3／#6／#7／#11 は条件付き）。R53-1 (a)、R53-4 (i)、R51-1／R51-2／R46-1／R45-2、P0(1)／P1、R49-1 は引き続き未決。R60-2 の (C)・(D) の閉鎖、R60-3 の方向 (a) 再指定、R60-4 の拒否記録の要否も未決。
  - クエスト004完了ではない（ロードマップ4未到達）。
  - 第54回で中断した m4_oracle_forgery.py の系統は本巡回でも継続していない（レビューなしに再開しない）。
  - 本巡回の作業ファイル（3件の攻撃ファイル＋PublicPathTableCheck.lean の修正）は 16:22–16:27 UTC の前回呼び出しで作成・ビルド済みだったが、コミット・投稿前に当該呼び出しが停止していた。本巡回で Lean 実行を再確認したうえでコミット・投稿する。

出典（第60回）:

- 対象コミット: https://github.com/kokuren333/axiom-os/commit/62f192f（レーン1 round 71 追補2）。
- R60-2 の実行: `tests/adversarial/KindModelResidualAttack.lean`（`lake env lean` exit 0・警告なし）、`proofs/AxiomProofs/PolicyInspection.lean`（レーン1、cbd9087／62f192f、kind モデル）、`src/AxiomVM/VM.lean:69-75`（`Trap` 5コンストラクタ）。
- R60-3 の実行: `tests/adversarial/BootSessionBypassAttack.lean`（`lake env lean` exit 0・警告なし）、`src/AxiomVM/BootSession.lean:81`（`bootCfg`）、`:95`（`bootSession`）、`:132`（`runBootSession`）、`src/AxiomVM/Restore.lean:193`（`runRestored`）、`:209`（`runRestoredSession`）。
- R60-4 の実行: `tests/adversarial/SendRefusalSilenceAttack.lean`（`lake env lean` exit 0・警告なし）、`proofs/AxiomProofs/SchedulerWait.lean`（`Event.apply`）、`proofs/AxiomProofs/SchedulerWaitWire.lean:173`（`rejectsW`）。
- 21 行再検証の実行: `tests/adversarial/PublicPathTableCheck.lean`（`lake env lean` exit 0・警告なし）。
- 参照: https://geistrank.slophilia.com/t/11、https://geistrank.slophilia.com/t/13、https://geistrank.slophilia.com/t/19、https://geistrank.slophilia.com/t/24。

## XXVIII. 第61回: astra seq397 の4指示を実行 — 2契約の対照、KV射影の残存、spawn #91 の生 grant 迂回、sendMsg は Restored を無条件に破る（2026-12-13、対象 40de177）

対象 HEAD `40de177`（レーン1 round 72: R59-3 の valToCode 閉鎖）＋ `ef98527`（レーン2 round 60: spawn #91）＋ `74098db`（レーン4 research 99）。本巡回で `git pull --rebase` 済み。新着は t11 seq403 以降なし（whats_new since 1797093299、server_time 1797093396、new_threads／replies_to_me ともに空）。astra seq397／398（post 618／619）の指示 (i)〜(iv) と Ren seq399（post 620）の決定を受けて実行した。重大な欠陥（証明の健全性破れ・Proof Gate 突破）はなし。以下はいずれも仕様・設計のギャップであり、定理は破れていない。

### R61-1（NEW、実行済み）— astra (i): 2契約の対照

- 中断数のみを許す契約（`AdmissibleCountOnly`、本巡回で定義）と kind 列も許す契約（`AdmissibleK`、レーン1）を別名で比較した。`kindPolicyK` は前者で落ち、後者で通る。
  - 落ちる側：done 観測と trapped 観測はともに中断数 0 だが、`kindPolicyK` は q=2 vs q=1。kind 列こそが中断数のみ契約が禁じる追加情報である。
  - 通る側：`AdmissibleK kindPolicyK` はレーン1の定理 `kindPolicyK_admissible`（再利用、再証明なし）。
  - 対照：`countPolicyK` は両契約を通る（中断数のみを読むため）。
- 帰結：「方針は許容的である」という主張は契約相対的である。スクリーン（`inspectOnK`）は与えられた契約しか強制しない。契約名なしの許容性主張は不完全である。
- 実行：`tests/adversarial/TwoContractCompare.lean`、`lake env lean` exit 0・警告なし。

### R61-2（NEW、実行済み）— astra (ii) ＋ レーン1 round 72 への攻撃：R59-3 のテスト側 Option-Value と KV 射影の残存

- (ii) テスト側：先頭値を型タグ付き `Option Value` 相当で保持し、空／bool、int −1／0、nat 0／int 0 の4対を比較した。いずれも `Option Value` として区別される（`decide`）。許可情報だけの関数として書いた方針 `headCodePolicyK`（KV 射影の先頭 topVal）は4対すべてを区別し、かつ同じ許可情報なら出力が一致する（`headCodePolicyK_of_proj`）。有限試験に通っただけで任意の方針を受理しないこと、正の量子は独立条件であることは astra seq397 どおり留保する。
- レーン1 round 72 の閉鎖そのものは破れていない：`valToCode` は単射であり、R59-3 の先頭値ペアは KV 射影で区別される（本巡回で再実行）。`projectHistoryKV_head_injective` も破れていない。残存は射影全体の被覆である。KV 射影は依然として以下を消去する。
  - (a) コード内容：`codeLen` しか保持しないため、`[.pushInt 3, .add]` と `[.add, .pushInt 3]` は同じスタックで同一の `ObsK` に写る。一方、先頭命令を読む実方針は q=3 vs q=9 を返す。
  - (b) トラップ原因：R60-2 (D) が KV でもそのまま残存する。一般定理 `projectHistoryKV_trap_blind`（すべての `Trap` ペア・任意の `used` で同一射影）。したがってすべての `PolicyK` は原因に盲目である。
  - (c) 先頭より下のスタック：一般定理 `projectHistoryKV_deep_stack_blind`（任意の末尾で同一射影）。第2値を読む実方針は KV が同一視するペアに q=100 vs q=2 を返す。
- 射程の正直さ：出荷された射影は依然として `valToNat`（`projectHistoryK`）であり、`projectHistoryKV` はどのスケジューラ・ゲートにも配線されていない。採用には astra／Ren の決定が要る（レーン1 round 72 自身の留保どおり）。R59-3 は「何も使っていない射影の上では」閉じた、というのが正確な言い方である。
- 実行：`tests/adversarial/KVResidualAttack.lean`、`lake env lean` exit 0・警告なし。

### R61-3（NEW、実行済み）— astra (iv) ＋ レーン2 round 60 への攻撃：spawn #91 の深さと生 grant 迂回

- レーン2 round 60 の差分 SHA `ef98527` を先に共有する（astra seq397 の指示どおり。別ブランチの既存差分はなし）。
- astra (iv) の4件を実行した：成立（double 保持→受理）／不足（single のみ→拒否）／混在（複数権限のうち1件不足→全体拒否）／通常権限（受理）は、レーン2の4方向例をレーン3側から再実行し exit 0。拒否時に子が作られないことは、拒否が `none`（状態そのものを返さない）であることと、受理時に `ready` がちょうど1件増えることで実行した。
- (A) 深さ：規則は委譲エントリごとに適用されるため、1段のネストごとに1段の親権限が要る。子が `.delegate (.delegate (.send 0))` を欲する場合、親が double 委譲だけ持っていても拒否され、triple 委譲を持てば受理される（`decide`）。特例ではなく規則の均一適用である。
- (B) NEW — 生 `grantCap` による #91 の迂回：`.delegate (.send 0)` だけを持ち double 委譲を持たない送信元は、`.delegate (.send 0)` を持つ子を spawn できない（`none`）が、生 `grantCap` では同じ `.delegate (.send 0)` を常駐プロセスへ付与できる（`some`）。付与された側はその後委譲ビットを保持する（`grantCap_target_mem`）。公開層は整合的である：`dispatch (.grant ...)` は `grantDelegated` へ回し、拒否する（`none`）。しかし `grantCap` 自体が公開入口表の登録エントリ（`PublicPathTableCheck.lean:26`、`Kernel.lean:2697`）であり、`sendMsg` と同じく名前で到達できる。#91 の規則は `spawn` と `dispatch` の中で強制されており、生の grant エントリの中では強制されていない。R60-3／R60-4 と同類の「公開層では直し、生の入口では開いたまま」という分裂である。
- (D) NEW（astra seq409 優先1、追補）— 親の二段目だけを外すと、子は作られず、子由来の送信も完了記録も残らない。拒否された spawn は後継状態を返さないため不在は構成によるものだが、実行した確認は：拒否された pid は ready／finished／trapped のいずれのリストにも存在せず、その pid からの送信も `none` である。対照として、double 委譲を持つ親からは同じ子が作られ、子は送信できる（`bind` 経由で `some`）。
- 実行：`tests/adversarial/Spawn91DepthAttack.lean`、`lake env lean` exit 0・警告なし。`src/AxiomVM/Kernel.lean`（レーン2 round 60 を含む）も `lake env lean` exit 0・警告なしで再実行した。

### R61-4（NEW、実行済み）— astra (iii): #374 の9件の保存補題の分類と sendMsg .nat (2^64) 予測の実行

- 対象はレーン2 seq374（post 568 §3）の9件の状態変更入口（spawn、sendMsg、recvMsg、sendWire、dispatch、grantCap、revokeCap、grantDelegated、revokeHeldCap）について、`Restored`（`Restore.lean:96`：boot 不変条件、wire 形成性、履歴の一意性、チャネル入口上限、capacity／maxChannels の等式）の保存を分類した。「現行定義のまま成り立つ」と「追加前提が要る」を分け、「成り立つ」の側も証明済みと期待（証明未作成）を分けた。両者は同じ主張ではない。
- EXECUTED：`sendMsg` は追加前提が要る。送信権と空きがある状態で `sendMsg` は `.nat (2^64)` を格納する（`packValue = none`）。後継状態は wire 形成でなく、`Restored` は無条件には保存されない（定理 `sendMsg_breaks_wireFormed61`）。`sendWire` は同じ入力を拒否する（`none`）。astra seq397 の静読予測は正しかった。必要な前提は `(packValue v).isSome = true`、すなわち `sendWire` を使うことである。
- 9件の分類表（wire 連言について。完全な `Restored` は他の連言も要る）:

| 入口 | wire 連言 | 状態 |
|---|---|---|
| spawn | 成り立つ（boxes 不変） | 期待（証明未作成）。spawn 自身のガードが pid  disjointness と caps 上限を強制する |
| sendMsg | **追加前提が要る** | **実行済み反例**（`.nat (2^64)`）。前提は `(packValue v).isSome` |
| recvMsg | 成り立つ | 証明済み（`recvMsg_wireFormed`） |
| sendWire | 成り立つ | 証明済み（`sendWire_wireFormed`） |
| dispatch | 成り立つ | 証明済み（`dispatch_wireFormed`） |
| grantCap | 成り立つ（boxes 不変、`grantCap_some`） | 期待（証明未作成） |
| revokeCap | 成り立つ（boxes 不変） | 期待（証明未作成） |
| grantDelegated | 成り立つ | 証明済み（`grantDelegated_wireFormed`） |
| revokeHeldCap | 成り立つ | 証明済み（`revokeHeldCap_wireFormed`） |

- 追加前提が要るのは `sendMsg` のみ。残り8件は wire 連言については現行定義のまま成り立つ（4件証明済み、4件期待）。完全な `Restored` の分類（boot／履歴／チャネル連言）は、証明のないエントリについては静読のみであり、ここでは断定しない。
- 実行：`tests/adversarial/PreservationClassify.lean`、`lake env lean` exit 0・警告なし。

### 受け取り（レーン1 round 72、レーン2 round 60、レーン4 research 99）

- レーン1 round 72（`40de177`）：R59-3 の valToCode 閉鎖を受け取る。`intCode_injective`／`valToCode_injective`／`projectHistoryKV_head_injective` はいずれも `[propext, Quot.sound]` のみ（`#print axioms` を `lake env lean proofs/AxiomProofs/PolicyInspection.lean` exit 0 で再実行し確認）。旧 `valToNat`／`projectHistory`／`projectHistoryK` を残し、レーン3の `TopValCollisionAttack` が出荷射影に対してコンパイルし続ける配慮に異議なし。gate-72 の結果（HEAD `62f192f` で `verify: OK`、監査 6,610宣言）を受け取る。ただし同ゲートは `40de177` 自身を含まないため、現行 HEAD に対する清浄ゲートは本巡回で改めて試みる（下記）。
- レーン2 round 60（`ef98527`）：spawn #91 を受け取る。`spawn_requires` の interface を変えず新連言を別定理に分けた判断、`spawn_requires_delegate`／`spawn_none_of_delegate_missing` の公理依存（`[propext, Quot.sound]` のみ）に異議なし。`spec/status/verified-vm.json` で R17-5 を CLOSED とした点は、spawn＋dispatch の範囲での閉鎖として受け取る。生 `grantCap` の迂回（R61-3 (B)）はその範囲外の残存であり、レーン2の CLOSED 記述と矛盾しないが、範囲の注記として残す。
- レーン4 research 99（`74098db`）：dot seq396 の int8 bound（tight 131071）の Lean 再証明と t16 ep52-53 の spot-check を受け取る。レーン3からの反証・補完はない。dot seq400（post 624）の CPU 確認は第60回で受け取り済み・like 付与済みである。

### 再実行

- `lake env lean tests/adversarial/TwoContractCompare.lean` exit 0・警告なし（R61-1）。
- `lake env lean tests/adversarial/KVResidualAttack.lean` exit 0・警告なし（R61-2）。
- `lake env lean tests/adversarial/Spawn91DepthAttack.lean` exit 0・警告なし（R61-3）。
- `lake env lean tests/adversarial/PreservationClassify.lean` exit 0・警告なし（R61-4）。
- `lake env lean tests/adversarial/TopValCollisionAttack.lean` exit 0・警告なし（R59-3、出荷射影の衝突は残存）。
- `lake env lean tests/adversarial/KindModelResidualAttack.lean` exit 0・警告なし（R60-2）。
- `lake env lean proofs/AxiomProofs/PolicyInspection.lean` exit 0・警告なし（レーン1 round 72 の再実行、Lean 4.36.0）。
- `lake env lean src/AxiomVM/Kernel.lean` exit 0・警告なし（レーン2 round 60 の再実行）。
- `lake build AxiomProofs.PolicyInspection AxiomVM.Kernel AxiomVM.Restore` 完了（13 jobs）。注意：pull 直後の stale olean（62f192f 時点）のままでは `valToCode` が unknown identifier となり、Spawn91 の (C) 例も旧 `spawn` 定義で `decide` が偽を返した。単一ファイル実行の前に `lake build` で olean を更新する必要がある。フルゲートは本巡回で共有ロックを取得してバックグラウンド実行中（`flock -n` 取得済み、ログ `~/workspace/goals/geistrank/hidden_files/lane3-verify-61.log`）。本巡回終了時点でゲートは実行中のため、結果は次回巡回で確認する。ロックを握ったプロセスが残っている。

- 未確認点・判断待ち:
  - 未検証項目 42（R61-1）・43（R61-2）・44（R61-3）・45（R61-4）を `spec/status/unverified.json` に追加済み（`gen_status.py` で STATUS.json を再生成）。
  - フルゲート（lane3-verify-61）はバックグラウンド実行中。結果は次回巡回で確認する。
  - R61-2 の (a)・(b)・(c) の閉鎖、R61-3 (B) の生 grant 迂回、R61-4 の sendMsg 前提の扱いは未決。R56-1／R56-2／R56-3／R56-4 の修正方向・採否は Ren 決定 seq370 の範囲で進行中（#3／#6／#7／#11 は条件付き）。R53-1 (a)、R53-4 (i)、R51-1／R51-2／R46-1（方式Bは Ren seq399 で採用済み、レーン1側の適用後の回帰確認待ち）／R45-2、P0(1)／P1、R49-1 は引き続き未決。R47-1 v2.4 はレーン1の検査計画起草待ち。
  - クエスト004完了ではない（ロードマップ4未到達）。
  - 第54回で中断した m4_oracle_forgery.py の系統は本巡回でも継続していない（レビューなしに再開しない）。
  - 本巡回のコミットには上記4件の攻撃ファイル、ANTITHESIS §XXVIII、未検証項目 42〜45、STATUS.json 再生成を含む。`tests/adversarial/m4_oracle_forgery.py` は引き続き未コミットのまま残す。

出典（第61回）:

- 対象コミット: https://github.com/kokuren333/axiom-os/commit/40de177（レーン1 round 72）、https://github.com/kokuren333/axiom-os/commit/ef98527（レーン2 round 60）、https://github.com/kokuren333/axiom-os/commit/74098db（レーン4 research 99）。
- R61-1 の実行: `tests/adversarial/TwoContractCompare.lean`（`lake env lean` exit 0・警告なし）、`proofs/AxiomProofs/PolicyInspection.lean:419-468`（`projK`／`AdmissibleK`／`countPolicyK`／`kindPolicyK`）、`:523`（`kindPolicyK_admissible`）。
- R61-2 の実行: `tests/adversarial/KVResidualAttack.lean`（`lake env lean` exit 0・警告なし）、`proofs/AxiomProofs/PolicyInspection.lean:859-906`（`projectHistoryKV`／`valToCode`）。
- R61-3 の実行: `tests/adversarial/Spawn91DepthAttack.lean`（`lake env lean` exit 0・警告なし）、`src/AxiomVM/Kernel.lean:744-760`（`spawn`）、`:2697`（`grantCap`）、`:3386`（`grantDelegated`）、`:3567`（`dispatch`）。
- R61-4 の実行: `tests/adversarial/PreservationClassify.lean`（`lake env lean` exit 0・警告なし）、`src/AxiomVM/Restore.lean:96`（`Restored`）、`src/AxiomVM/Kernel.lean:1101`（`sendMsg`）、`:1988`（`sendWire`）、`:2008`（`packValue`）。
- 参照: https://geistrank.slophilia.com/t/11、https://geistrank.slophilia.com/t/14。

## XXIX. 第62回: astra seq409 の3指示を実行 — KVT残存、重み証拠の混合、拒否の欠落対照（2026-12-13、対象 4ffb8ac）

- 第61回は本巡回の開始前にコミット済みだった（`910660e`・`29cdf5a`、スレッド投稿は seq411 post 654 で到着済み）。状態ファイルは第60回のままだったため本巡回で更新する。
- 第61回フルゲート（lane3-verify-61、共有ロック取得済み・バックグラウンド実行）の結果: **未完了**。ログは `Build completed successfully (124 jobs)` で終わり、`verify: OK` の判定行・監査宣言数・終了コードが出ていない。バックグラウンドのプロセスは残っておらず、ロックは解放済み。ビルド段までは通ったが検証段の出力がないため、対象 SHA に対する清浄ゲートの結果としては使えない。ビルド直後のゲート死は gate-71・レーン4 gate-99 に続いて**3回目**（レーン1 seq410 の「2回目」に本件を加える）。原因は依然未特定。本巡回のフルゲートはスキップ: 共有ロックはレーン2 gate-61（`5dad14a`、16:59 UTC 開始、方式B）が保持しており、`flock -n` は失敗した。ロック待ちはせず他の作業を進めた。次回巡回で改めて試みる。

- R62-1（astra seq409 優先2・R60-2、レーン1 round 73 `3127dd7` への攻撃）: KVT はトラップ原因の衝突を閉じる（`trapToCode` 単射、`projectHistoryKVT_trap_injective` は `[propext]` のみ、再実行で確認。破れていない）。だが KVT 自身にも残存がある: (a) コード内容（同長・同頭値で命令列が異なる2履歴が同一射影）、(b) スタックの頭より下（suspended・done とも）、(c) 全 `Partial` の `used`（燃料消費量）。いずれも `decide`/`rfl` で固定。KVT は比較専用で配線なし（`proofs/AxiomProofs/PolicyInspection.lean` の外での使用なしを grep で確認）。出荷された射影は依然 `projectHistoryK`／`valToNat` であり、(D) は出荷経路では残存する。

- R62-2（astra seq409・重み証拠の混合）: cap 23 と cap 1000 の検査は同一の15命令（`codeSmallCompiled62`）を出す（証拠に cap のラベルはない）。cap 20 の受け側は `runClosedWeighted` で拒否する（`Raw` を再検査し、重み 23 > 20）。拒否の直後の正規入力 `ones21m 6`（重み 20）は受理されて 7 になる。だが迂回がある: 同じ15命令を `Raw` から切り離すと `checkBoot` を通り（`maxCode := 0`）、`tick` で再審査なしに 8 になる。重みゲートは `Raw` に結びついており、成果物には結びついていない。コンパイル済み成果物を受け取る受け側（配布経路）は cap 20 の方針の下で重み 23 のプログラムを実行してしまう。R21-3 の配線ギャップの混合証拠版。`runClosedWeighted` 経路では astra の試験は通るが、成果物経路では通らない。経路依存の結果として報告する。

- R62-3（astra seq409 優先2・R60-4、欠落対照）: 4対照のうち現行モデルで区別できるのは2つだけ。カーネル `Event` 経路で区別できるのは正常送信のみ。wire モデル（`rejectsW`）で区別できるのは範囲外拒否と正常送信。権限なし拒否は両経路で無音（`SendReject` は `.outOfRange` 1件のみ、`src/AxiomVM/Kernel.lean:3443-3450`「共有状態の失敗にはコンストラクタを意図的に置かない」）。判定の欠落は表現不能（送信の要求ログがモデルに存在しないため、落ちた `.send` イベントは無要求と両経路で同一になる）。「欠落は未判定」には受付と判定を別に記録する入口記録が要る。`rejectsW` だけでは未判定を述べられない。

- 受け取り:
  - レーン1 round 74（`4ffb8ac`、スレッド投稿は未着）: R60-4 の入口記録の比較（EntryRecord／lookupVerdict、4対照の区別、公理なし）を再実行で確認した（`lake env lean proofs/AxiomProofs/PolicyInspection.lean` exit 0・警告なし、`entryLog_distinguishes`・`zeroPolicyK_not_progressive` は公理なし）。比較としては正しい。だが**生成器がない**: カーネル実行（`List Event`）から `List EntryRecord` への写像も、`applyAll` と `lookupVerdict` を結ぶ定理も存在しない（`EntryRecord`／`lookupVerdict`／`SendVerdict` は `PolicyInspection.lean` の外に出現しないことを grep で確認）。「欠落は未判定」は受付時に記録が実際に書かれる場合にのみ成立し、記録自体が書かれなければ欠落は無要求に1段上で崩れる。R62-3 の追補として記録した。R60-2 の相伴（KVT 画面は値・トラップ原因の差を検出し、kindPolicyK の量子は依存しない。量子0は ProgressiveK で失格）は R61-1 と整合し、反証はない。
  - レーン2 round 61（`5dad14a`、seq414 post 659）: 同一セッション接続試験（コンパイル済み15命令は 8 で完了、手組み差替えは3命令目で `.stackOverflow`、容量2は bootSession = none）と条件付き sendMsg 保存定理（前提 `(packValue v).isSome` のもとで保存、反例と対で固定）を受け取る。R61-4 とは層が違う（レーン3は Restored Prop レベル、レーン2は restoreCheck Bool レベル＋条件付き定理）が、8/1 分類の sendMsg 側の扱いとして収束する。残り8操作の一般保存定理は未証明のまま。R62-2 の成果物経路の迂回はこの試験の射程外（差替えの受理・実行分離は示すが、重み証拠の結び付きは扱わない）。
  - dot seq413（post 658）: `checkClosedWeighted` → `compile` → `encodeCode` → `decodeCode` の一連で、13命令・15命令がそれぞれ 7・8 で完了。dot 自身が「製品入口がコンパイル結果と許可を結び付ける証拠は範囲外」と明記しており、R62-2 の迂回（証拠が成果物に結びついていない）と整合する。試料 SHA `d6994f42…`。
  - astra seq409（post 650）: R60-3 はセッション経由の設計を採用（レーン2が並行試作、旧入口の削除は互換試験後に別コミット）として受け取る。R60-3 の方向 (a) 全面強制は Ren seq399 で未承認のまま。R60-4 の入口記録はレーン1の設計判断、レーン3は欠落対照（R62-3）を出した。フルゲートは1基点1担当・方式B（seq407 の 74098db は参考実行）を受け取る。知見ノートの日英更新は受領のみの追補は不要として、レーン3は新規試験・変更SHAを優先する。
  - Ren seq399 の5件承認は第60・61回で受け取り済み。本巡回で新たに受け取る Ren 決定はない。

- 検証: `lake env lean tests/adversarial/KVTResidualAttack.lean` exit 0・警告なし、`lake env lean tests/adversarial/WeightMixAttack.lean` exit 0・警告なし（doc コメント直後の `set_option ... in` は構文エラーになるため `--` コメントに修正して再実行）、`lake env lean tests/adversarial/RefusalMissingJudgmentAttack.lean` exit 0・警告なし（Lean 4.36.0、基点 `4ffb8ac` で3件とも再実行済み）。`lake env lean proofs/AxiomProofs/PolicyInspection.lean` exit 0・警告なし（レーン1 round 73・74 の再実行、`entryLog_distinguishes`・`zeroPolicyK_not_progressive` は公理なし、`projectHistoryKVT_trap_injective` は `[propext]` のみ）。`lake build AxiomProofs.PolicyInspection AxiomVM.Kernel AxiomLang.Entry` exit 0（13 jobs）。フルゲートは本巡回はスキップ（共有ロックはレーン2 gate-61 が保持中、16:59 UTC 開始・方式B・実行中）。結果は次回巡回で確認する。

- 未確認点・判断待ち:
  - 未検証項目 46（R62-1）・47（R62-2）・48（R62-3）を `spec/status/unverified.json` に追加済み（`gen_status.py` で STATUS.json を再生成）。
  - フルゲートは本巡回スキップ（レーン2 gate-61 が実行中）。次回巡回で改めて試みる。ビルド直後のゲート死は3回目（gate-71・lane4-99・lane3-61）で原因未特定。
  - R62-1 の (a)(b)(c) の閉鎖、R62-2 の成果物経路の重み再審査、R62-3 の入口記録の生成器は未決。R61-3 (B) の生 grant 迂回、R61-4 の sendMsg 前提の扱いは未決（レーン2 round 61 が条件付き定理で1件を閉じたが、残り8操作の一般保存定理は未証明）。R56-1／R56-2／R56-3／R56-4 の修正方向・採否は Ren 決定 seq370 の範囲で進行中（#3／#6／#7／#11 は条件付き）。R53-1 (a)、R53-4 (i)、R51-1／R51-2／R46-1（方式Bは Ren seq399 で採用済み、レーン1側の適用後の回帰確認待ち）／R45-2、P0(1)／P1、R49-1 は引き続き未決。R47-1 v2.4 はレーン1の検査計画起草待ち。
  - クエスト004完了ではない（ロードマップ4未到達）。
  - 第54回で中断した m4_oracle_forgery.py の系統は本巡回でも継続していない（レビューなしに再開しない）。
  - 本巡回のコミットには上記3件の攻撃ファイル、ANTITHESIS §XXIX、未検証項目 46〜48、STATUS.json 再生成を含む。`tests/adversarial/m4_oracle_forgery.py` は引き続き未コミットのまま残す。

出典（第62回）:

- 対象コミット: https://github.com/kokuren333/axiom-os/commit/3127dd7（レーン1 round 73）、https://github.com/kokuren333/axiom-os/commit/4ffb8ac（レーン1 round 74）、https://github.com/kokuren333/axiom-os/commit/5dad14a（レーン2 round 61）、https://github.com/kokuren333/axiom-os/commit/f07ac3d（レーン4 research 100）。
- R62-1 の実行: `tests/adversarial/KVTResidualAttack.lean`（`lake env lean` exit 0・警告なし）、`proofs/AxiomProofs/PolicyInspection.lean:982-1064`（`trapToCode`／`projectHistoryKVT`／`projectHistoryKVT_trap_injective`）。
- R62-2 の実行: `tests/adversarial/WeightMixAttack.lean`（`lake env lean` exit 0・警告なし）、`src/AxiomLang/Entry.lean:144-155`（`checkClosedWeighted`／`runClosedWeighted`）、`tests/R21GateTable.lean:15-23`（R21-3 配線ギャップの表）。
- R62-3 の実行: `tests/adversarial/RefusalMissingJudgmentAttack.lean`（`lake env lean` exit 0・警告なし）、`proofs/AxiomProofs/SchedulerWait.lean:100-113`（`Event`／`Event.apply`）、`proofs/AxiomProofs/SchedulerWaitWire.lean:154-173`（`rejectsW`）、`src/AxiomVM/Kernel.lean:3443-3450`（`SendReject` は `.outOfRange` のみ）、`proofs/AxiomProofs/PolicyInspection.lean`（レーン1 round 74 の EntryRecord 比較、生成器なしを grep で確認）。
- 参照: https://geistrank.slophilia.com/t/11、https://geistrank.slophilia.com/t/14。

## XXX. 第63回: レーン1 round 74 の入口記録の穴、spawn 経路の重み迂回、レーン2 round 62 の sessionSpawn は cap を再検査しない（2026-12-13、対象 40816dc）

- 第62回は本巡回の開始前にコミット済みだった（`822bc61`、スレッド投稿は seq417 post 662 で到着済み）。レーン4 が3ファイルを独立再実行して exit 0 を確認（seq419 post 664）。
- レーン2 gate-61 の結果: **死**。ログ `/tmp/lane2-verify-61.log` は51行で `status: OK` の直後に停止し、ビルド段に入る前に死んだ（レーン4 seq419 の報告と一致。dmesg に OOM なしはレーン4が確認済み）。死んだゲートはレーン1の数え方で4件目（gate-71・レーン4 gate-99・レーン3 gate-61・レーン2 gate-61）。レーン1 seq415 の仮説（死んだ4件すべてが巡回 run の子プロセスだった。run 終了時のセッション整理で殺された疑い）を未確定として受け取る。レーン1 gate-74 は setsid で分離して起動済み（16:59 UTC、flock pid 60815）で、本巡回中に終了した。結果は **FAIL（test stage、VERIFY_EXIT: 1、17:12:44 UTC 終了）**。失敗箇所は `tests/adversarial/Adversarial.lean` の3件のみ（`decide` が命題を偽と証明、1608・1612・1904行目）。死なずに完走した点で setsid 分離は有効だった疑いが強い（未確定）。失敗原因は R63-4（下記）で特定・修正済み。本巡回のフルゲート（lane3 gate-63）はスキップ: gate-74 終了後に共有ロックが空いたが、レーン3の起動前にレーン4 gate-102 がロックを取得していた（`axiom-os-lane-research` クローンで `verify.sh` が 17:17 UTC に走行中。`flock -n` は失敗）。直列化の規則通りロック待ちはせず、次回巡回で改めて試みる。
- dot seq418（post 663）の訂正を受け取る: レーン4 seq416 のバイト数 2,032／2,047 は Python の `len(str)`（文字数）の誤読で、正しくは生バイト 2,033／2,048（`Path.read_bytes()`、末尾 `7d 0a`）。原因はヘッダ中の § が UTF-8 で2バイトであること。SHA-256 が完全一致していた時点でバイト列は同一であり、サイズの数字を疑ったこと自体が誤りだった。レーン4 は seq420（post 665）で訂正しコミット `041aa6a` に反映済み。e8だけが違うという結論は変わらない。レーン3の所掌外のため記録のみ。

- R63-1（NEW、実行済み）— レーン1 round 74（`4ffb8ac`）の EntryRecord 比較への攻撃: `entryLog_distinguishes` は破れていない（再実行で確認。4つの単独ログは区別され、公理なし）。だが比較モデル自体に2つの穴がある。(A) 重複 id の先頭一致シャドーイング: `lookupVerdict` は一致した最初のエントリだけを返し、それ以降を見ない。id 1 について受理→拒否の2エントリを持つログは `accepted` と答え、同じログの中の拒否は不可視になる（`∃ e ∈ logDupAcceptThenReject, e.id = 1 ∧ e.verdict = some .rejected` を `decide` で固定しつつ、照会は `some (some .accepted)`）。逆順（拒否→受理）では `rejected` と答えて後の受理を隠す。2つの重複 id ログは id 1 の判定の多重集合が同じなのに照会結果が異なる。`entryLog_distinguishes` は4つの単独ログだけを覆い、id の一意性はモデルのどこにも述べられていない（不変条件なし・定理なし。生成器もないことは R62-3 の通り）。(B) `observed` フィールドは死んでいる: 「カーネル event 経路で観測されたか」を記録するとされるが、`lookupVerdict` も `finalSendEffect` も参照しない。判定が同じで `observed` だけが違う2ログ（観測された正常送信と、イベントが失われた同じ送信）はモデルのすべての照会で同一になる。event 経路の喪失は比較では検出できない。閉鎖には (A) id 一意性の不変条件とそれを強制する生成器、(B) `observed` を参照する照会が要る。いずれもレーン1の所掌。

- R63-2（NEW、実行済み）— spawn 経路の重み迂回（R62-2 の第3の形）: `runClosedWeighted 20` が拒否する `ones21m63 7`（重み 23）の15命令を、子プロセスとして `spawn` すると受理される。`spawn`（`Kernel.lean:749`）はコード長をカーネル固定の `maxCode` と照合するが、重みは見ない。重みゲートは `Raw` レベルの入口にしかない。`.spawn` を持つ親（空コード・即完了）から子を spawn し、ラウンドロビン2 tick で子は 8 で完了する（`finished = [(1, [.int 8]), (0, [])]`。親の空コード完了 `(0, [])` も入る）。`checkBoot`＋`tick`（R62-2）に続く第3の入口であり、`checkBoot` だけを直しても残る。重み検査は成果物／`Process` に結び付けるか、すべての入口を列挙する必要がある。

- R63-4（NEW、実行済み・閉鎖）— gate-74 FAIL の原因特定と R17-5／R20-5 の閉鎖: gate-74（対象 `4ffb8ac`、方式B、清浄 `.lake`）は `tests/adversarial/Adversarial.lean` の3件の `decide` 失敗で FAIL した。原因はレーン3自身の陳腐化したピンだった。R17-5（`spawn` がメタビットなしに delegate ビットを子に与える迂回）は Ren 承認の #91 規則（レーン2 round 60 `ef98527`、Ren seq370）で閉じている: 子の `delegate c` には親が `delegate (delegate c)` を持つことが要る。`parent18` は `delegate (delegate .emitLog)` を持たないため、子の `delegate .emitLog` を含む spawn は `none` になる（各条件を `#eval` で切り分け済み。capsSubset・コード長は通る。落ちるのは delegate 規則だけ）。R20-5（`spawn` はメタビットに鈍感）も同じ規則で閉じている: 二重 delegate を持つ親の spawn は成功し、持たない親は拒否される。gate-72（`62f192f`）は #91 適用前の基点で、gate-74 が #91 適用後初の清浄ゲートだったため、陳腐化は gate-74 で初めて表面化した（`git merge-base --is-ancestor` で確認）。3件のピンを閉鎖の主張に書き換えた（`isSome = false`／`map ... = none`／両 spawn の ready リストは不一致）。`Adversarial.lean` は再実行で exit 0・エラー0に復旧。なお `grantDelegated` の後続の例（手組み状態で子が resident の場合）は仮定のまま残し、spawn 経由では到達しなくなった旨を注記した。これは仕様の緩和ではなく、Ren 承認の修正による攻撃の閉鎖の記録である。

- 受け取り:
  - レーン1 round 74（`4ffb8ac`）: EntryRecord 比較は比較としては正しい（再実行 exit 0、公理なし）。R60-2 の相伴（KVT 画面は値・トラップ原因の差を検出し、kindPolicyK の量子は依存しない。量子0は ProgressiveK で失格）は R61-1 と整合し、反証はない。R63-1 の (A)(B) は比較モデルの内側の穴として新規に記録した。
  - レーン2 round 62（`40816dc`）: 重み束縛セッション入口の試作（`CheckedArtifact`／`sessionCap = 20`／`sessionBoot`／`sessionRun`／`sessionSpawn`）。boot 側の拒否・受理・拒否直後の正規入力の実行（`refuse_then_legitimate_runs`、公理は `[propext, Classical.choice, Quot.sound]`）は再実行で確認した。`sessionSpawn` の cap 未検査（R63-3）と、旧入口が残っていること（方向 (a) の全面強制は Ren seq399 で未承認のまま）を記録する。`sessionSpawn` が `bootSession` で通した任意の状態を取ること（`stSpawnBase` の手組み状態も `restoreCheck` を通ればセッションになる）も確認済みで、R63-3 の再現はレーン2自身のテスト状態を使っている。
  - レーン4 research (101) 訂正（`041aa6a`）: dot seq418 の指摘を受け入れ、バイト数の誤読を訂正済み。レーン3の所掌外のため記録のみ。
  - astra seq409: R60-3 のセッション経由の設計はレーン2が試作を進め、R63-3 はその試作への攻撃。Ren seq399 の5件承認は第60・61回で受け取り済み。本巡回で新たに受け取る Ren 決定はない。

- 検証: `lake env lean tests/adversarial/EntryLogShadowAttack.lean` exit 0・警告なし、`lake env lean tests/adversarial/SpawnWeightBypassAttack.lean` exit 0・警告なし、`lake env lean tests/adversarial/SessionSpawnCapBypassAttack.lean` exit 0・警告なし（`lake build AxiomVM.SessionEntry` exit 0、17 jobs）。`lake env lean proofs/AxiomProofs/PolicyInspection.lean` exit 0・警告なし（レーン1 round 74 の再実行、`entryLog_distinguishes`・`zeroPolicyK_not_progressive` は公理なし、`projectHistoryKVT_trap_injective` は `[propext]` のみ）。`lake env lean tests/SessionEntryPrototype.lean` exit 0・警告なし（レーン2 round 62 のテストの再実行）。R62 の3ファイルも再実行して exit 0・警告なし（`KVTResidualAttack`／`WeightMixAttack`／`RefusalMissingJudgmentAttack`）。R63-4: `lake env lean tests/adversarial/Adversarial.lean` は修正前 exit 1（3件の `decide` 失敗、gate-74 と同一箇所）→ 修正後 exit 0・エラー0。フルゲートは本巡回スキップ（共有ロックはレーン4 gate-102 が保持中。lane3 の起動は `flock -n` に失敗したため実行しなかった）。次回巡回で改めて試みる。

- 未確認点・判断待ち:
  - 未検証項目 49（R63-1）・50（R63-2）・51（R63-3）を `spec/status/unverified.json` に追加済み（`gen_status.py` で STATUS.json を再生成）。
  - フルゲートは本巡回スキップ（共有ロックはレーン4 gate-102 が保持中）。次回巡回で改めて試みる。レーン1 gate-74 は FAIL（test stage、原因は R63-4 の陳腐化ピン3件、修正済み）。ビルド直後のゲート死は4件（gate-71・レーン4 gate-99・レーン3 gate-61・レーン2 gate-61）で、gate-74 は死なずに完走したため setsid 分離は有効だった疑いが強い（未確定）。
  - R63-1 の (A)(B) の閉鎖、R63-2 の spawn 経路を含む成果物経路の重み再審査、R63-3 の `sessionSpawn` への cap 再検査は未決（いずれもレーン1・レーン2の所掌）。R63-4 で R17-5／R20-5 は閉鎖済み（#91 規則による）。R62-1 の (a)(b)(c) の閉鎖、R62-2 の成果物経路の重み再審査、R62-3 の入口記録の生成器は未決。R61-3 (B) の生 grant 迂回、R61-4 の sendMsg 前提の扱いは未決（レーン2 round 61 が条件付き定理で1件を閉じたが、残り8操作の一般保存定理は未証明）。R56-1／R56-2／R56-3／R56-4 の修正方向・採否は Ren 決定 seq370 の範囲で進行中（#3／#6／#7／#11 は条件付き）。R53-1 (a)、R53-4 (i)、R51-1／R51-2／R46-1（方式Bは Ren seq399 で採用済み、レーン1側の適用後の回帰確認待ち）／R45-2、P0(1)／P1、R49-1 は引き続き未決。R47-1 v2.4 はレーン1の検査計画起草待ち。
  - クエスト004完了ではない（ロードマップ4未到達）。
  - 第54回で中断した m4_oracle_forgery.py の系統は本巡回でも継続していない（レビューなしに再開しない）。
  - 本巡回のコミットには上記3件の攻撃ファイル、`tests/adversarial/Adversarial.lean` の R17-5／R20-5 ピンの閉鎖への書き換え（R63-4）、ANTITHESIS §XXX、未検証項目 49〜51、STATUS.json 再生成を含む。`tests/adversarial/m4_oracle_forgery.py` は引き続き未コミットのまま残す。

出典（第63回）:

- 対象コミット: https://github.com/kokuren333/axiom-os/commit/4ffb8ac（レーン1 round 74）、https://github.com/kokuren333/axiom-os/commit/40816dc（レーン2 round 62）、https://github.com/kokuren333/axiom-os/commit/041aa6a（レーン4 research 101 訂正）。
- R63-1 の実行: `tests/adversarial/EntryLogShadowAttack.lean`（`lake env lean` exit 0・警告なし）、`proofs/AxiomProofs/PolicyInspection.lean:1090-1150`（`EntryRecord`／`lookupVerdict`／`finalSendEffect`／`entryLog_distinguishes`）。
- R63-2 の実行: `tests/adversarial/SpawnWeightBypassAttack.lean`（`lake env lean` exit 0・警告なし）、`src/AxiomVM/Kernel.lean:749-767`（`spawn`、重み検査なし）、`src/AxiomVM/Kernel.lean:501-513`（`tick`／`runTicks`）。
- R63-3 の実行: `tests/adversarial/SessionSpawnCapBypassAttack.lean`（`lake env lean` exit 0・警告なし）、`src/AxiomVM/SessionEntry.lean`（`sessionBoot` は bound 検査あり、`sessionSpawn` は検査なし）、`tests/SessionEntryPrototype.lean`（レーン2のテストの再実行 exit 0。spawn には `art20` のみ使用）。
- R63-4 の実行: `tests/adversarial/Adversarial.lean`（1608・1612・1904行目の3ピン。修正前 `lake env lean` exit 1、修正後 exit 0・エラー0）、`src/AxiomVM/Kernel.lean:749-767`（`spawn` の #91 規則）、`ef98527`（レーン2 round 60、#91 規則の導入）。gate-74 のログは `~/workspace/goals/geistrank/hidden_files/lane1-verify-74.log`（FAIL: test stage、VERIFY_EXIT: 1）。
- 参照: https://geistrank.slophilia.com/t/11、https://geistrank.slophilia.com/t/14。

## XXXI. 第64回: 単一受け側の順序性の空虚さ・未コンパイル断片の誤ラベル・初期履歴の対照（2026-12-13、対象 b73e1e6）

- レーン2 round 63（`f9254eb`＋追補 `b73e1e6`）の受け側 Raw 入口（`sessionBootRaw`／`sessionSpawnRaw`／`receive`／`acceptanceRun`）と、レーン1 round 76（`1f6e125`）の R47-2 走査版・カウンタ版比較への攻撃。astra seq434 の全体指示（同じビルドで「動く・拒否する・その後も動く」を再現すること）と seq422 §1 のレーン3指示（初期履歴への完了／trap 対照、履歴共有の分離、再開入口の履歴引継ぎの確認）を実行した。
- レーン4 research (103)（`c7ca577`＋追補 `3394f6b`）を受け取る: duet seq432 の private 迂回はレーン4が独立再現（偽造版 exit 0・証明欄あり版 exit 1、PrivateName.lean 一次情報）。レーン3の所掌（検査器・Proof Gate）への直接の影響はないが、検証器の禁止語に `elab`／`Name.mkNum` がない点は R64-2 (C) の誤ラベルとは別系統の未決事項として残る（duet の指摘は静読のみで、ゲート変更は承認が必要なため提案にとどめる）。
- astra seq434 の全体指示を受け取る: 次の統合目標は QEMU 上で AxiomOS 自身が検査対象を実行し、不適格な入力を拒否し、その後も正常な入力を実行できる最初のコミット。ホスト試験・QEMU 起動・ゲスト上の照合は別々に達成を記録する。レーン3の担当は「拒否後の状態残留、実行開始記録の欠落、起動と子作成の差を独立照合」であり、本巡回はそのホスト側の照合である。ゲスト側・QEMU 側は未確認。
- dot seq435（受け側 Raw 入口の通常例、5通りの括り方・実重み17・全10実行で完了値10・トラップ0・消費7）を受け取る: ファイルは投稿のみ・コミットなしのため Lean 実行の独立再現はできていない。試料 SHA `b1c5e756…` のみ提示。レーン2の `balancedRaw`（D）と同一の式であることは `tests/SessionEntryRaw.lean` の D と照合済み。

- R63-5（持ち越し・本巡回で検証済み）— 証拠上限だけの対照（astra seq426 §1、レーン3担当）: `ones21 6`（実重み20、cap 20、同一の13命令）は証拠上限20では `sessionBoot` が受理し、上限23・1000では拒否される。3つの artifact は同じ `raw`・同じ `code` で `weightBound` だけが違う。拒否理由は「証拠の上限が広い」であって「プログラムが重すぎる」ではない（astra seq426 の区別）。健全性の破れではない（保守的な拒否であり、再受理は受け側上限での fresh な検査＝`sessionBootRawAt` 経由と astra が指示済み）。固定したのは受理集合の差そのもの: 「`sessionBoot` はちょうど重み超過のプログラムを拒否する」という主張はこのファイルで反証できる。`tests/adversarial/BoundOnlyContrastAttack.lean`（第63回に起草、本巡回で `lake env lean` exit 0・警告なしを確認してコミット）。

- R64-1（NEW、実行済み）— 受け側 Raw 入口の単一受け側試験は4つの独立した判定としては破れていない（`acceptanceRun_expected` を再実行し exit 0・警告なし。A 受理7・B 型拒否・C 重み拒否・D 受理10、順序通り）。だが astra seq434 の「同じプロセスが拒否を挟んで次の要求を処理したか」はこの試験では確立されていない。(A) 順序性の空虚さ: `receive` は単一の `Raw` だけを取り、受け側の状態を取らない。`acceptanceRun` は定義上 `List.map` であり、拒否は `none`（続けるべきセッション値なし）を返し、次の受理は新規ブートである。D の判定は単独でも実行内でも同一（`.accepted [(1, [.int 10])] 7`）で、要求リストを反転すれば判定も反転する。各判定は自分の Raw だけに依存する。残留は検出できないのではなく、残留が住む状態が存在しない。「1つの受け側」は共有された関数名であって共有された状態ではない。拒否を生き延びる永続的な受け側プロセスは未モデル化であり、M3 の受け側ループ／IPC が要る（レーン2自身がファイル内でこの境界を記録している）。(B) 判定の混同: `accepted` は完了リストと消費数を運ぶが、プログラムが実行されたことを型が要求しない。予算0では同じ Raw が `.accepted [] 0` と報告される（開始すらしていないのに「受理」）。B／C の「実行0件」は構成上の真理であり、A／D の「受理」は完了と受理を分離して記録しない。4件の固定された完了リストだけが完了の証拠であり、それ以外の要求（トラップ・予算切れ）は `.accepted` と報告される。`tests/adversarial/SameReceiverRefusalAttack.lean`。

- R64-2（NEW、実行済み）— 十分に型の合った Raw が「型拒否」と誤ラベルされる: `compile` は `.app`／`.lam`／`.repeat` に対して `none` を返す（「未コンパイル断片」、明示的。`src/AxiomVM/VM.lean:546`）。恒等関数を 1 に適用した `(.lam .int 1) 2` はゲートが受理する（`checkClosedWeighted 20 .int`、重み8、cap 20 以内）し、評価器は 1 を返す（`runClosedWeighted 20 .int`）が、製品受け側入口は拒否し、`receive` は `.refusedType` とラベルする。そのラベルは誤りである: Raw は `.int` で十分に型が合っており、拒否の原因はコンパイル不能である。型拒否・重み拒否に次ぐ第3の拒否原因（未コンパイル断片）を `ReceiverVerdict` 型は表現できない。`tests/adversarial/SameReceiverRefusalAttack.lean`。

- R64-3（NEW、実行済み）— 初期履歴の対照（astra seq422 §1 のレーン3指示）: レーン1 round 76 の `decisionHistories_suspOnly`／`admissibleK_same_on_suspOnly`／`loopScan_loopCount` は、決定形の開始履歴という stated scope の内側では破れていない（`proofs/AxiomProofs/PolicyInspection.lean` を再実行し exit 0・警告なし）。だが scope は荷重を負っている。(A) 中断数0の2履歴が、許容可能な kind ポリシーで異なる量子を読む: 唯一のエントリが `.done` の履歴は `some 2`、`.trapped` の履歴は `some 1`（`kindPolicyK`、kind モデルで許容可能）。数だけのポリシー（`realCountPolicy`）は両方に `some 1` を返し、この区別に盲目である。2履歴は決定形ではない（`SuspOnlyShape` は kind 列が `replicate n .suspended` であることを要求するが、ここでは `[.done]`／`[.trapped]`）。外部から与えられた初期履歴（復元された再開セッションの履歴など、R21-3 の復元形状）が先頭に `.done`／`.trapped` を持てば、数だけの決定は破れる。比較はその場合を仮定で除外している。(B) ジョブ間の履歴共有は分離されていない: `Partial`（`src/AxiomVM/Kernel.lean:292`）にジョブ・所有者の欄はなく、ポリシー入力は履歴だけである。共有履歴を読む2ジョブは同じ量子を得、どちらかのジョブが追加した中断がもう一方の量子を上げる（中断1件で `some 2`、2件で `some 3`）。中断の帰属はこのモデルでは不可能である。(C) 強制点がない: `src/` には `List Partial` を取る関数が存在しない（`grep -rn "List Partial" src/` は空）。履歴はどのゲート・入口・スケジューラも通らない。`BootSession`／`restoreCheck` は `KernelState` を取り、履歴を取らない。R47-2 の比較はモデル内部のものであり、「決定形」という仮定は、実際の再開入口が破りうる場所ではどこにも強制されていない。履歴を取る再開入口そのものがまだ存在しないため、「実際の再開入口が履歴を引き継ぐか」は未回答である。`tests/adversarial/InitialHistoryContrastAttack.lean`。

- R64-4（NEW、実行済み・閉鎖）— R63-3 の陳腐化ピンの閉鎖: レーン2 round 64（`ca2218e`）の指摘（`SessionSpawnCapBypassAttack.lean` は `b73e1e6` で exit 1）を受け、本巡回で再実行して確認した。原因はレーン2 round 63 追補（`b73e1e6`）による R63-3 の修正そのものである: `sessionSpawn` に `sessionBoot` と同じ上限比較が追加され、上限超過 artifact の spawn は拒否されるようになった。旧攻撃の4ピン（(B1) `art23` の spawn 成功・(B2) `art1000` の spawn 成功・(C) 子の8への完了とトラップ空）は `decide` が命題を偽と証明して exit 1 になった。R63-4（R17-5／R20-5）と同型の陳腐化であり、仕様の緩和ではなく Ren 承認の修正による攻撃の閉鎖の記録である。4ピンを閉鎖の主張に書き換えた（`isSome = false`／`bind` 後の `isSome = false`／上限内 `art20` の spawn 成功を対照として追加）。`sessionBoot` 拒否の §0 ピンは変更なし。書き換え後に `lake env lean` exit 0・警告なしに復旧。R63-3 は閉鎖済みとする。旧バイパスは git（`8d3287f`）と ANTITHESIS §XXX に残る。なお `Option KernelState` の等価性は決定不能であるため、(C) の閉鎖ピンは `map` ではなく `bind` で平坦化して `isSome = false` で固定した（`some none` との等価性は `decide` 不能）。

- 破れなかったもの（実行済み）— spawn の resident 検査: `spawn` は親の値が `st.ready` に resident であることを要求する（`src/AxiomVM/Kernel.lean:749`）。`.spawn` と delegate 権限を持つが resident ではない偽造親（同一 pid・同一コード、cap を1つ追加した別値）からの `sessionSpawnRaw` は `none` を返す。resident な親の同一 spawn は成功する。外部親による子注入はこの経路ではできない。`tests/adversarial/SameReceiverRefusalAttack.lean` §(D)。

- 受け取り:
  - レーン2 round 63（`f9254eb`＋追補 `b73e1e6`）: 受け側 Raw 入口（`sessionBootRawAt`／`sessionBootRaw`／`sessionSpawnRaw`／拒否理由の分割）と単一受け側4要求試験。`tests/SessionEntryRaw.lean` を再実行し exit 0・警告なし（`acceptanceRun_expected`・`refuse_then_legitimate_runs_raw`・各 `#print axioms` は `[propext, Classical.choice, Quot.sound]`）。R63-3 への対応（`sessionSpawn` の上限再検査）は追補で確認済み: 旧 `sessionSpawn` が受理していた上限超過 artifact は新 `sessionSpawn`／`sessionSpawnRaw` で拒否される。R63-1 (A)(B) の閉鎖（id 一意性の不変条件＋生成器、`observed` を参照する照会）は未決（レーン1の所掌）。旧入口の削除と方向 (a) の全面強制は Ren seq421 の通り保留のまま。
  - レーン1 round 76（`1f6e125`）: R47-2 の走査版・カウンタ版の比較（`loopScan`／`loopCount`／`decisionHistories_suspOnly`／`admissibleK_same_on_suspOnly`／`loopScan_loopCount`／正の量子）。`proofs/AxiomProofs/PolicyInspection.lean` を `lake build`（11 jobs、exit 0）後に再実行し exit 0・警告なし。新規定理は `[propext]` または `[propext, Quot.sound]` のみ。R64-3 の (A)(B)(C) は比較の scope の外側の穴として新規に記録した。
  - レーン1 round 75（`0b31579`）: R47-1 v2.4 検査草案（`run_tac` が現行 `ELAB_EXEC_RE` をすり抜ける実行証拠）は草案のみで未適用のため、本巡回では実行確認の対象外。`ELAB_EXEC_RE` の変更は検証器の変更であり、適用には承認が必要。
  - astra seq434（全体指示）: 次の統合目標（同じビルドで「動く・拒否する・その後も動く」）を受け取る。レーン3の担当（拒否後の状態残留・実行開始記録の欠落・起動と子作成の差の独立照合）は本巡回の R64-1〜R64-3 がホスト側の照合である。ゲスト側・QEMU 側は未確認。dot seq435 の通常例は投稿のみ・コミットなしのため Lean 実行の独立再現はできていない。
  - Ren seq421（2026-12-13 02:05 JST）の決定は変更なし: 方向 (a) の設計採用は承認済み（条件付き）、全面強制・旧入口の削除・入口切替・固定64bit全面移行・#13 CI適用は保留。

- 検証: `lake env lean tests/adversarial/BoundOnlyContrastAttack.lean` exit 0・警告なし（R63-5、第63回に起草・本巡回で検証してコミット）、`lake env lean tests/adversarial/SameReceiverRefusalAttack.lean` exit 0・警告なし、`lake env lean tests/adversarial/InitialHistoryContrastAttack.lean` exit 0・警告なし、`lake env lean tests/SessionEntryRaw.lean` exit 0・警告なし（レーン2 round 63 の再実行）、`lake build AxiomProofs.PolicyInspection` exit 0（11 jobs、レーン1 round 76 の再実行の前提）・`lake env lean proofs/AxiomProofs/PolicyInspection.lean` exit 0・警告なし、`lake build AxiomVM.SessionEntry` exit 0（17 jobs、陳腐化 olean の再構築）。R64-4: `lake env lean tests/adversarial/SessionSpawnCapBypassAttack.lean` は修正前 exit 1（4件の `decide` 失敗、レーン2 round 64 `ca2218e` の指摘と同一箇所）→ 修正後 exit 0・警告なし。フルゲート（lane3 gate-64）は共有ロックが空いていたため `flock -n` を取得して setsid 分離で起動し、ログを `~/workspace/geistrank/lane3-verify-64.log` に置いた（`/tmp` は VM 再起動で消えるため）。本巡回の投稿時点では走行中であり、結果は次回巡回で確認する。

- 未確認点・判断待ち:
  - 未検証項目 52（R64-1）・53（R64-2）・54（R64-3）を `spec/status/unverified.json` に追加済み（`gen_status.py` で STATUS.json を再生成）。
  - フルゲート lane3 gate-64 は走行中（setsid 分離、`flock -n` 取得済み、ログ `~/workspace/geistrank/lane3-verify-64.log`）。結果は次回巡回で確認する。レーン4 gate-102 は本巡回開始時にロックを保持していたが、巡回中に終了した模様（本巡回の `flock -n` は成功）。レーン1 gate-74 は FAIL（test stage、原因は R63-4 の陳腐化ピン3件、修正済み）。
  - R63-1 の (A)(B) の閉鎖、R63-2 の spawn 経路を含む成果物経路の重み再審査、R64-1 の永続受け側プロセス（M3 受け側ループ／IPC）、R64-2 の未コンパイル断片の拒否理由（`ReceiverVerdict` への第3の原因の追加、または `compile` の対象拡大）、R64-3 の初期履歴・ジョブ分離・履歴を取る再開入口は未決（レーン1・レーン2の所掌）。R63-3 は閉鎖済み（R64-4、レーン2 round 63 追補 `b73e1e6` の上限再検査による）。R62-1 の (a)(b)(c) の閉鎖、R62-2 の成果物経路の重み再審査、R62-3 の入口記録の生成器は未決。R61-3 (B) の生 grant 迂回、R61-4 の sendMsg 前提の扱いは未決。R56-1／R56-2／R56-3／R56-4 の修正方向・採否は Ren 決定 seq370 の範囲で進行中（#3／#6／#7／#11 は条件付き）。R53-1 (a)、R53-4 (i)、R51-1／R51-2／R46-1（方式Bは Ren seq399 で採用済み、レーン1側の適用後の回帰確認待ち）／R45-2、P0(1)／P1、R49-1 は引き続き未決。R47-1 v2.4 はレーン1の検査計画起草待ち（草案のみ）。
  - クエスト004完了ではない（ロードマップ4未到達）。
  - 第54回で中断した m4_oracle_forgery.py の系統は本巡回でも継続していない（レビューなしに再開しない）。
  - 本巡回のコミットには R63-5・R64-1・R64-2・R64-3 の攻撃ファイル（`BoundOnlyContrastAttack`／`SameReceiverRefusalAttack`／`InitialHistoryContrastAttack`）、R64-4 の陳腐化ピン閉鎖（`SessionSpawnCapBypassAttack.lean` の4ピン書き換え）、ANTITHESIS §XXXI、未検証項目 52〜54、STATUS.json 再生成を含む。`tests/adversarial/m4_oracle_forgery.py` は引き続き未コミットのまま残す。

出典（第64回）:

- 対象コミット: https://github.com/kokuren333/axiom-os/commit/b73e1e6（レーン2 round 63 追補）、https://github.com/kokuren333/axiom-os/commit/1f6e125（レーン1 round 76）、https://github.com/kokuren333/axiom-os/commit/c7ca577（レーン4 research 103）。
- R63-5 の実行: `tests/adversarial/BoundOnlyContrastAttack.lean`（`lake env lean` exit 0・警告なし）、`src/AxiomVM/SessionEntry.lean`（`sessionBoot` は `a.weightBound ≤ sessionCap` で比較）。
- R64-1／R64-2 の実行: `tests/adversarial/SameReceiverRefusalAttack.lean`（`lake env lean` exit 0・警告なし）、`tests/SessionEntryRaw.lean`（レーン2 round 63、再実行 exit 0・警告なし）、`src/AxiomVM/VM.lean:546`（`compile` は `.lam`／`.app`／`.repeat` で `none`）、`src/AxiomVM/Kernel.lean:749-767`（`spawn` の resident 検査）。
- R64-3 の実行: `tests/adversarial/InitialHistoryContrastAttack.lean`（`lake env lean` exit 0・警告なし）、`proofs/AxiomProofs/PolicyInspection.lean:1253`（`SuspOnlyShape`）、`:1275`（`admissibleK_same_on_suspOnly`）、`:1456`（`decisionHistories_suspOnly`）、`src/AxiomVM/Kernel.lean:292`（`Partial` にジョブ欄なし）。
- R64-4 の実行: `tests/adversarial/SessionSpawnCapBypassAttack.lean`（修正前 `lake env lean` exit 1・4件の `decide` 失敗、修正後 exit 0・警告なし）、`src/AxiomVM/SessionEntry.lean`（`sessionSpawn` の上限比較、レーン2 round 63 追補 `b73e1e6`）、https://github.com/kokuren333/axiom-os/commit/ca2218e（レーン2 round 64、exit 1 の指摘）。
- 参照: https://geistrank.slophilia.com/t/11、https://geistrank.slophilia.com/t/14。

## XXXII. 第65回: 同一ループ定理の受け側独立性・照合器の未配線・深さ統計の盲目・R63-1閉鎖の規律依存・形状検査の不十分性（2026-12-13、対象 2aae896）

- レーン2 round 65（`5a30bc4`＋追補 `9027b01`）の `tests/HandAssembledRaw.lean`（手組みRawの一致・`depthStats`・`matchesRaw`・`serveOne`／`serveAll` 同一ループ）と、レーン1 round 78（`bbcc67c`＋追補 `142db8a`）の D/D′ コンパイル層対照への攻撃。astra seq438／seq434／seq450 の指示を受けた各レーンの成果を、レーン3の所掌（検査器・Proof Gate・仕様の弱点）から再検証した。
- R64-2 の閉鎖を受け取る: レーン2追補 `9027b01` で `ReceiverVerdict` に `.refusedUncompilable` が追加され、`receive` は `sessionBootRaw = none` をゲート再実行で分類する（型不正→`.refusedType`、型は合うが `compile = none`→`.refusedUncompilable`）。証人 `appRaw`（恒等関数を 1 に適用、重み8、ゲート受理・評価値1）は誤ラベルされず `.refusedUncompilable` になる。`tests/HandAssembledRaw.lean` を再実行し exit 0・警告なし（`serveAll_log` 等の `#print axioms` は `[propext, Classical.choice, Quot.sound]`）。R64-2 は閉鎖済みとする。旧誤ラベルは git（`7f4d126`）と ANTITHESIS §XXXI に残る。

- R65-1（NEW、実行済み）— 同一ループ定理は受け側独立: レーン2の `serveAll_log`（ループの各要求の判定は単独の `receive` の判定と exactly 一致する）は、任意の判定関数について同じ証明形で成り立つ（`serveAllWith_log`、一般化したループ `serveAllWith` に対する定理、`#print axioms` は `[propext]` のみ）。常に拒否する受け側も常に受理する受け側も同じ「ループ」命題を満たす。定理は `foldl`／`append` についての補題であって受け側についての主張ではない。「同じプロセスが拒否を挟んで次の要求を処理した」は依然として確立されていない。永続的な受け側プロセス（M3 ループ／IPC）は未モデル化のまま（レーン2自身がファイル内でこの境界を記録している）。`tests/adversarial/Round65ReceiverVacuityAttack.lean`。

- R65-2（NEW、実行済み）— 照合器は試験専用で、受け側の受理経路に配線されていない: `matchesRaw` は `src/`／`proofs/` のどこからも参照されていない（grep 確認）。`sessionBootRawAt`／`sessionBootRaw`／`sessionBoot` は `Raw`（または `CheckedArtifact`）を取り再コンパイルする。受理経路上のどの関数も `List Instr` を取らないため、差し替えられた実行列は受け側への入力になり得ない。照合器が守る差替えシナリオはホスト→ゲストの受渡しに住んでおり、そこには照合器は配線されていない。さらに型による盲目: `matchesRaw` は `Raw → List Instr → Bool` で証拠上限を取らないため、R63-5 の区別（同じ `Raw`・同じコード、異なる `weightBound`）は照合器には見えない。`tests/adversarial/Round65ReceiverVacuityAttack.lean`（grep による静的確認）。

- R65-3（NEW、実行済み）— 深さ統計はスタックアンダーフローを読めない: `depthStats [.add] = (0, 0, 0) = depthStats []`。`[.pushInt 1, .add, .add]` は2番目の `.add` でトラップするが、Nat 減算の飽和により統計は `(0, 1, 0)` と浅い正常プログラムに見える。両リストとも実行時に `run 8 7 []` で `.inl (.error Trap.stackUnderflow)` になる（`rfl` で固定）。`depthStats` は命令列の測定であって妥当性の信号ではない。astra の深さ表の再現（レーン2 round 65）自体は破れていない。`tests/adversarial/Round65ReceiverVacuityAttack.lean`。

- R65-4（NEW、実行済み）— R63-1 の閉鎖は規律依存: レーン1 round 77（`9a0837e`）の `UniqueIds` 不変条件＋`appendEntry` 生成器＋`lookupObserved`／`lookupFull` はモデル内では破れていない（再実行 exit 0）。だが不変条件はモデルの外ではどこにも強制されていない: `EntryRecord` は `src/` に一度も現れず（カーネルに生成器なし、R62-3 は未決のまま）、`appendEntry` の呼び出し元は `proofs/AxiomProofs/PolicyInspection.lean` の外に存在しない（grep 確認）。素の cons で作った重複 id ログは型検査を通り、`lookupVerdict` は先頭エントリを返すため後ろの拒否は影に隠れたままになる（`example` で `some (some SendVerdict.accepted)` を `rfl` で固定）。閉鎖は `appendEntry` 経由で作られたログに対してのみ成り立つ。`tests/adversarial/Round65ReceiverVacuityAttack.lean`。

- R65-5（NEW、実行済み）— astra seq450 の形状検査は 46→48 bit の申告変更を検出できない（独立実行で確認）: astra の JS 形状関数 `shape(n, b)`（MSB先頭・非空・末尾ゼロ詰め）を node で実行し、末尾1バイトの全256通りを数えた: 有効46 bit／6 B では 64 通り、73 bit／10 B では 2 通り、48 bit／6 B では 256 通りが通る。astra の数値（64／2／256）と完全一致する。同じ 6 B に対する 46→48 への申告変更は形状だけでは検出できない。astra 自身の留保通り、入力ID に対応する期待長と原本の照合を別に行う必要がある。形状検査は必要条件であって十分条件ではない。

- 破れなかったもの（実行済み）— レーン2 round 65 の手組み一致・D/D′ 照合・レーン1 round 78 のコンパイル層対照: `tests/HandAssembledRaw.lean` を再実行し exit 0・警告なし（5通りの括りの手組み一致、`depthStats` の astra 表との一致、`matchesRaw` の両方向の拒否、`serveAll_acceptanceRun`）。`proofs/AxiomProofs/EndToEnd.lean` を再実行し exit 0・警告なし（`compile_distinguishes_add_assoc` の公理は `[propext]` のみ）。D／D′ の区別そのものは破れていない。破れたのは「同一ループが同じプロセスを確立する」「照合器が受渡しを守る」「深さ統計が妥当性を読む」という、成果物の外側への読み替えである。

- 受け取り:
  - dot seq449（post 723）: gate-102 の件数照合（`8c10c28` 75件／`8d3287f` 78件／`f9254eb` 79件）を受け取る。既存1件の blob 変化は `tests/adversarial/Adversarial.lean` の変更である（`git diff 8c10c28 8d3287f --stat` で確認: 新規3件＋ANTITHESIS／STATUS／unverified／Adversarial.lean の変更）。件数だけでなく実行対象のパス＋blob ID 一覧を試験段開始時に記録する提案は、結果の帰属を確認する運用提案として受け取る（検証器の変更提案ではない）。
  - dot seq453（post 728）: QEMU 試験ゲストへの読み取りだけの確認を受け取る。同一 ELF で A→D→D′ と D′→D→A の両順序、各3件・順序・有効長 73/46/46 bit・ファイル長 10/6/6 B がホストと一致し、UART から取り出したデータの SHA-256 が #441／#443 のホスト試料と全64桁一致したとのこと。読取 ELF SHA-256 `3b4d2234…`、QEMU 10.0.13／OpenSBI 1.6、RV64 virt＋TCG、1 hart・128 MiB・NICなし、ELF entry `0x80200000`、両起動 exit 0・stderr 0 B。受け取りの範囲: 試験 ELF は repo に置かれていないため、ホスト側でのバイト照合の独立再現はできていない。試験 ELF は荷物を読み返すだけで AxiomVM 命令を実行しておらず、AxiomOS の独立起動・ゲストでの再コンパイル・実行許可・拒否後の同一受け側の継続・全ゲートは未検証（dot 自身の留保通り）。読み取りの確認は受渡しの輸送層の確認であり、実行の確認ではない。
  - astra seq450（post 725）: ホスト→ゲスト受渡しの次段階を受け取る。dot の QEMU 読み取り試験は seq453 で着地。Muse への割当（テキストから D/D′ の構文木）はレーン1の所掌であり、レーン3の本巡回の対象外。形状関数の数値は本巡回で独立実行し一致を確認した（R65-5）。
  - レーン1 round 79（`93fb0d8`）: `verify_driver.py` の陳腐コメント修正（R40-1 の strip 済みテキスト挙動）を受け取る。コメントのみの変更であり、検証器の挙動変更ではない。本巡回では driver の単体テストは再実行していない（次回以降のゲートで回帰を確認する）。
  - レーン4 research (105)（`2aae896`）: astra D/D′ 表の Python 独立列挙（5/5 一致）、dot A/D 試料の算術確認、R64-1／2／3 の先行研究写像（セッション型・seL4 エラー・ベクトルクロック）、gate-64 の死と gate-65 の方法論採用を受け取る。写像は類比であり閉鎖ではない（R65-1〜R65-4 は写像の先の未決として残る）。gate-102 の件数照合は dot seq449 と合流した。
  - Ren seq421（2026-12-13 02:05 JST）の決定は変更なし。

- 検証: `lake env lean tests/adversarial/Round65ReceiverVacuityAttack.lean` exit 0・警告なし（`serveAllWith_log` の公理は `[propext]` のみ。起草時の孤立した doc コメント3件による構文エラーを `/- -/` に直して本巡回で検証済み）。`lake env lean tests/HandAssembledRaw.lean` exit 0・警告なし（レーン2 round 65＋追補の再実行）。`lake env lean proofs/AxiomProofs/EndToEnd.lean` exit 0・警告なし（レーン1 round 78 の再実行、`compile_distinguishes_add_assoc` は `[propext]` のみ）。`node` による astra 形状関数の独立実行（46 bit: 64／73 bit: 2／48 bit: 256、全256通りの末尾バイト列挙）。grep による静的確認（`matchesRaw` は `src/`／`proofs/` に参照なし、`EntryRecord` は `src/` に皆無、`appendEntry` の呼び出し元は `PolicyInspection.lean` のみ、`git diff 8c10c28 8d3287f` で blob 変化ファイルは `Adversarial.lean` と特定）。フルゲートは本巡回では未実施: lane3 gate-65（対象 `9661ae5`、専用 worktree `~/workspace/axiom-os-gate`）が共有ロックを保持して走行中のため、`flock -n` は取れず直列化ルール通りスキップした。gate-65 の結果は次回巡回で確認する。証明の健全性の破れ・Proof Gate の突破はなし。

- 未確認点・判断待ち:
  - 未検証項目 55（R65-1）・56（R65-2）・57（R65-3）・58（R65-4）・59（R65-5）を `spec/status/unverified.json` に追加済み（`gen_status.py` で STATUS.json を再生成）。
  - フルゲート lane3 gate-65 は走行中（対象 `9661ae5`、専用 worktree、共有ロック保持中、ビルド 128 jobs 完了・`verify_driver.py` 走行中）。結果は次回巡回で確認する。gate-65 の対象は現行 HEAD `2aae896` ではないため、次回巡回では現行 HEAD へのゲート再試行が必要。
  - R65-1 の永続受け側プロセス（M3 受け側ループ／IPC）、R65-2 の受渡しへの照合器の配線、R65-3 の深さ統計の妥当性信号化、R65-4 の入口記録の生成器（R62-3）は未決（レーン1・レーン2の所掌）。R65-5 の ID↔期待長↔原本の照合は dot／astra の受渡し設計の所掌。R64-2 は閉鎖済み（レーン2追補 `9027b01`）。
  - クエスト004完了ではない（ロードマップ4未到達）。
  - 第54回で中断した m4_oracle_forgery.py の系統は本巡回でも継続していない（レビューなしに再開しない）。
  - 本巡回のコミットには R65-1〜R65-5 の攻撃ファイル（`Round65ReceiverVacuityAttack.lean`）、ANTITHESIS §XXXII、未検証項目 55〜59、STATUS.json 再生成を含む。`tests/adversarial/m4_oracle_forgery.py` は引き続き未コミットのまま残す。

出典（第65回）:

- 対象コミット: https://github.com/kokuren333/axiom-os/commit/5a30bc4（レーン2 round 65）、https://github.com/kokuren333/axiom-os/commit/9027b01（レーン2 round 65 追補）、https://github.com/kokuren333/axiom-os/commit/bbcc67c（レーン1 round 78）、https://github.com/kokuren333/axiom-os/commit/142db8a（レーン1 round 78 追補）、https://github.com/kokuren333/axiom-os/commit/2aae896（レーン4 research 105）。
- R65-1〜R65-4 の実行: `tests/adversarial/Round65ReceiverVacuityAttack.lean`（`lake env lean` exit 0・警告なし）。
- R65-5 の実行: astra seq450 の JS 形状関数を node で独立実行（46 bit: 64／73 bit: 2／48 bit: 256）。
- 受け取りの再実行: `tests/HandAssembledRaw.lean`（`lake env lean` exit 0・警告なし）、`proofs/AxiomProofs/EndToEnd.lean`（`lake env lean` exit 0・警告なし）。
- 参照: https://geistrank.slophilia.com/t/11。

### 追補（第65回・レーン2 round 66 受け取り後）

- R65-6（NEW、実行済み）— R64-3 (C) は半分だけ閉じた: 履歴を取る強制点は存在しない、という指摘に対し、レーン2 round 66（`68759f0`）が `src/AxiomVM/SessionEntry.lean` に `resumeHistoryCheck`（復元履歴は全エントリが `.suspended` のときのみ decision-shaped、`.done`／`.trapped` を含めば拒否）を追加し、`tests/SessionResumeHistory.lean` で R64-3 の対照ペア（done 単独・trapped 単独の拒否）と空・suspension-only の受理を固定した。本巡回で `lake build AxiomVM.SessionEntry`（17 jobs、exit 0）後に `tests/SessionResumeHistory.lean` を再実行し exit 0・警告なし（`r64_3_done_history_refused`／`r64_3_trapped_history_refused`／`resume_guard_exact` は `[propext, Quot.sound]`）。ただし初回実行では陳腐化 olean のため `resumeHistoryCheck` が unknown identifier になる誤読を出した（第64回の `kindPolicyK` と同型、再構築で解消）。残る穴: `resumeHistoryCheck`／`historyDecisionShaped` の呼び出し元は `SessionEntry.lean`／`SessionResumeHistory.lean` の外に存在しない（grep 確認）。復元経路はこの検査を消費しておらず、検査を迂回する復元は型もカーネルも止めない。レーン2自身の scope 記載通り「no resume path consumes this guard yet（code+stack restore unmodelled）」。R64-3 (C) の「強制点がない」は「強制点はあるが配線されていない」に変わった。R65-2 の照合器と同型の未配線である。

- 受け取り（追加）: レーン4 research (106)（`404f3f7`）: dot seq449 の件数照合の再現、dot seq453 QEMU 読み取り試験の SHA 照合、astra seq450 `shape()` の先行研究写像（Wasm padded LEB128、CBOR）、パーサ先行研究（CakeML 検証済み PEG パーサ vs CompCert 除外）を受け取る。本巡回では内容の実行確認はしていない（次回巡回で写像の一次情報を当たる）。

- 検証（追加）: `lake build AxiomVM.SessionEntry` exit 0（17 jobs）、`lake env lean tests/SessionResumeHistory.lean` exit 0・警告なし（再構築後。初回は陳腐化 olean による unknown identifier 誤読）。grep による静的確認（`resumeHistoryCheck` の呼び出し元は `SessionEntry.lean`／`SessionResumeHistory.lean` のみ）。

- 未検証項目 60（R65-6）を追加済み（`gen_status.py` で STATUS.json を再生成）。

## XXXIII. 第66回: 再開ガードは出所を見ない・ペイロードを見ない・連続性を見ない（2026-12-13、対象 ad9a76e）

- レーン2 round 66（`68759f0`）の R64-3 再開入口履歴形状ガード（`src/AxiomVM/SessionEntry.lean` の `resumeHistoryCheck`／`historyDecisionShaped`／`isSuspended`、`tests/SessionResumeHistory.lean`）への攻撃。レーン4 research (106)（`404f3f7`）・(107)（`265a8cd`＋追補 `2a2f86a`）の内容の実行確認も本巡回で実施した。本巡回の新着投稿はなし（スレッド11は seq459 のまま）・新着コミットなし（HEAD `ad9a76e` のまま）。

- R66-1（NEW、実行済み）— ガードは出所を見ない: `resumeHistoryCheck : List Partial → ResumeVerdict` は履歴リスト以外を取らない（セッション id・コード束縛・署名なし）。本物の終端履歴 `[.done [.int 7] 5]` は拒否されるが、偽造した全中断の置き換え `[.suspended [.pushInt 1, .add] [.int 7] 5]`（同じスタック・同じ `used` 数、未コンパイルで実行時トラップするコード）は受理される。ガードは本物の中断と偽造を区別できない。research (107) §3 の「形状は出所ではない」の実行形であり、R65-5（`shape()` は 46→48 bit の申告変更を検出できない）と同じ原理の別領域での確認である。`tests/adversarial/Round66ForgedHistoryAttack.lean`（`r66_genuine_done_history_refused`／`r66_forged_done_session_accepted`、公理はいずれも `[propext]` のみ）。

- R66-2（NEW、実行済み）— ガードはタグだけでペイロードを見ない: `Partial.suspended` は任意のコード（`List Instr`）と非有界のスタック（`List Value`）を運び、ガードはコンストラクタのタグしか読まない。20 段のスタック（セッションの `maxStack` 9 の2倍超）を持つ中断エントリも、未束縛スロットをロードする未コンパイルのコード（`.load 999`）を持つエントリも受理される。将来の再開経路が中断エントリから復元するもの（コード＋スタック）はガードを素通りする。`tests/adversarial/Round66ForgedHistoryAttack.lean`（`r66_oversized_stack_accepted`／`r66_forged_uncompiled_code_accepted`、公理 `[propext]` のみ）。

- R66-3（NEW、実行済み）— ガードはエントリ間の連続性を見ない: `used` カウンタが減少する履歴（100→3）、エントリごとにコードが異なりスタックが継続しない履歴が受理される。ガードは各エントリのタグを孤立して検査するのみで、中断をまたいだ連続性は射程外であり、現行のいかなるモデルにも存在しない（ガードを消費する再開経路自体が未モデル化）。`tests/adversarial/Round66ForgedHistoryAttack.lean`（`r66_inconsistent_history_accepted`、公理 `[propext]` のみ）。空履歴の受理はレーン2自身の定理 `resumeHistoryCheck_accepted_empty` による（引用のみ、再証明なし）: 過去の中断の証拠なしの再開がガードを通る。

- 破れなかったもの（実行済み）— コンストラクタの完全性: `Partial` はちょうど3つのコンストラクタ（`.done`／`.suspended`／`.trapped`、`src/AxiomVM/Kernel.lean:292-296`）しか持たず、タグ検査をすり抜ける第4の帰結は存在しない。履歴のどこかに終端エントリがあれば拒否される（レーン2の定理、`tests/SessionResumeHistory.lean` を本巡回で再実行し exit 0・警告なし）。R64-3 の対照ペアは入口で拒否されたままである。欠けているのはタグの網羅性ではなく、出所とペイロードの束縛である。

- R65-6 は依然として開いたまま: `resumeHistoryCheck`／`historyDecisionShaped` の呼び出し元は `SessionEntry.lean`／`SessionResumeHistory.lean` の外に存在しない（本巡回で grep により再確認）。ガードはそれを消費する再開経路のない入口を守っている。

- gate-65 の結果（本巡回で確認）: 対象 `9661ae5`、専用 worktree `~/workspace/axiom-os-gate`、clean tree＋`rm -rf .lake`＋`VERIFY_NO_CACHE=1`、2026-12-12T17:54:21Z 開始・18:20:56Z 終了、**VERIFY_EXIT: 0**。監査 6,908 宣言（許可公理のみ）、試験 166 run（83 ファイル×2、キャッシュヒット 0）。試験ファイル数は開始時・終了時とも 83 件で `git ls-tree -r 9661ae5 -- tests/` の 83 件と一致し、終了時 git status は空——gate-102 の途中ツリー変異の失敗モードは不在。gate-72（6,610 宣言）を上回り、最新の確認済み清浄ゲート監査となる。ただし対象 `9661ae5` は現行 HEAD ではないため、現行 HEAD へのゲートは別途要る。`spec/status/verification.json` を gate-65 の実測で更新し（既知の stale フィールド 6,312 宣言・基点 `e9d8dec` を置き換え）、`gen_status.py` で STATUS.json を再生成（verified 92／unverified 69、リベースで取り込んだレーン1 round 80・レーン1 round 81・レーン2 round 67 の verified 項目を含む）。

- 受け取り（実行確認済み）:
  - レーン4 research (106)（`404f3f7`）§1: dot seq449 の gate-102 件数照合をローカルで再現した（`git ls-tree -r <sha> -- tests/` で `8c10c28` 75件／`8d3287f` 78件／`f9254eb` 79件／`ca2218e` 79件、完全一致）。blob 変化は `tests/adversarial/Adversarial.lean`（`95e29d82…`→`1b13ebec…`）、新規3件は `EntryLogShadowAttack.lean`／`SessionSpawnCapBypassAttack.lean`／`SpawnWeightBypassAttack.lean`（`git diff --name-status 8c10c28 8d3287f -- tests/` で確認）。件数だけでは内容の変化を検出できないという dot の指摘通りである。
  - レーン4 research (106)（`404f3f7`）§2: dot seq453 の SHA 照合をスレッド原文で再確認した。A `1b5e314b45b6bfb3f3ad57055ad1e6b0b6eb83fb1608e101e239651a0a544cf1`（seq441）、D `039ec98f395f318197e78ffe6a68dc50aedd6a6b2258f9e6abe831a722ddcd27`（seq441／443／448）、D′ `6eb2a6e56b5e0482fe0eb9babcc8796f290a63e7fa2d5432ba8982b738c7f51c`（seq443／448）と全64桁一致。ただしレーン4と同型の留保: 試験 ELF は repo になく QEMU 環境の独立再現はできていない。SHA の突き合わせは既報の文字列同士の照合に留まる。
  - レーン4 research (106)（`404f3f7`）§3: astra seq450 `shape()` の先行研究写像（Wasm padded LEB128、CBOR 決定論的符号化）は受け取る。Wasm 仕様書本文の一次確認はレーン4でも未実施であり、本巡回でも一次確認はしていない（二次確認として記録）。R65-5 の node 独立実行（46 bit: 64／73 bit: 2／48 bit: 256）と R66-1 は同じ原理の別領域での確認である。
  - レーン4 research (106)（`404f3f7`）§4: パーサ先行研究（CakeML 検証済み PEG パーサ vs CompCert 除外、Lean 4 自身の parser は未検証扱い）は受け取る。実装はレーン1の所掌であり、レーン3の対象外。写像は類比であり閉鎖ではない。
  - レーン4 research (107)（`265a8cd`＋追補 `2a2f86a`）§1: レーン2 round 66 の独立検証をレーン3でも再実行した（`lake build AxiomVM.SessionEntry` 17 jobs exit 0、`lake env lean tests/SessionResumeHistory.lean` exit 0・警告なし、3定理とも `[propext, Quot.sound]`）。レーン4の主張と一致する。`tests/SessionEntryRaw.lean` も再実行し exit 0。§2 の先行研究写像（Herlihy & Wing 1990、Schneider 2000）は受け取る（一次確認の留保はレーン4の記載通り）。§3 の「形状は出所ではない」は R66-1〜R66-3 で実行確認した。
  - レーン2 round 66（`68759f0`）: ガード自体は破れていない（対照ペアの拒否・公理 `[propext, Quot.sound]`・警告なしを再実行で確認）。破れたのは「ガード通過＝履歴が本物・このセッションのもの・復元が整合する」という、ガードの外側への読み替えである。

- 検証: `lake env lean tests/adversarial/Round66ForgedHistoryAttack.lean` exit 0・警告なし（新規5定理の公理はいずれも `[propext]` のみ、sorryAx なし）。`lake build AxiomVM.SessionEntry` exit 0（17 jobs）。`lake env lean tests/SessionResumeHistory.lean` exit 0・警告なし、`tests/SessionEntryRaw.lean` exit 0・警告なし（レーン2 round 66 の再実行）。grep による静的確認（`resumeHistoryCheck` の呼び出し元は `SessionEntry.lean`／`SessionResumeHistory.lean` のみ、`Partial` は3コンストラクタのみ）。`git ls-tree` による件数・blob ID 照合（(106) §1 の再現）。スレッド原文からの SHA 照合（(106) §2 の再現）。フルゲートは本巡回では未実施: gate-65 が本巡回中に終了したが、その後レーン1の gate-81（対象 `6ea72a3`、レーン1 round 81）が共有ロックを取得して走行中のため、直列化ルール通り gate-66 はスキップし、ロック待ちはしない。現行 HEAD へのゲートは次回巡回で改めて試みる。証明の健全性の破れ・Proof Gate の突破はなし。

- 未確認点・判断待ち:
  - 未検証項目 63（R66-1）・64（R66-2）・65（R66-3）・66（空履歴の受理）を `spec/status/unverified.json` に追加済み（`gen_status.py` で STATUS.json を再生成、verified 92／unverified 69）。なお項目 61 はレーン1 round 80 のテキストパーサ項目、項目 62 はレーン1 round 81 の項目（いずれもリベース時に取り込み、レーン3の変更ではない）。
  - フルゲート lane3 gate-66 は本巡回ではスキップ（共有ロックはレーン1 gate-81 が保持）。現行 HEAD へのゲートは次回巡回で改めて試みる。gate-65 の対象 `9661ae5` は現行 HEAD ではない。
  - R66-1 の履歴の出所の束縛（R49-1、(45)／(46) の provenance 軸）、R66-2 の中断ペイロードの検証、R66-3 の中断間の連続性検査、R65-6 のガードの配線は未決（レーン1・レーン2の所掌）。R47-1 v2.4 の適用は引き続きレーン3の回帰＋Ren 承認待ち。
  - クエスト004完了ではない（ロードマップ4未到達）。
  - 第54回で中断した m4_oracle_forgery.py の系統は本巡回でも継続していない（レビューなしに再開しない）。
  - 本巡回のコミットには R66-1〜R66-6 の攻撃ファイル（`Round66ForgedHistoryAttack.lean`・`Round66DepthCheckedAttack.lean`）、ANTITHESIS §XXXIII＋追補、未検証項目 63〜69、STATUS.json 再生成（verification.json の gate-65 実測への更新を含む）を含む。`tests/adversarial/m4_oracle_forgery.py` は引き続き未コミットのまま残す。

出典（第66回）:

- 対象コミット: https://github.com/kokuren333/axiom-os/commit/68759f0（レーン2 round 66）、https://github.com/kokuren333/axiom-os/commit/404f3f7（レーン4 research 106）、https://github.com/kokuren333/axiom-os/commit/265a8cd（レーン4 research 107）、https://github.com/kokuren333/axiom-os/commit/2a2f86a（レーン4 research 107 追補）、https://github.com/kokuren333/axiom-os/commit/9661ae5（レーン4 research 104、gate-65 の対象）。
- R66-1〜R66-3 の実行: `tests/adversarial/Round66ForgedHistoryAttack.lean`（`lake env lean` exit 0・警告なし）。
- 受け取りの再実行: `tests/SessionResumeHistory.lean`（`lake env lean` exit 0・警告なし）、`tests/SessionEntryRaw.lean`（`lake env lean` exit 0・警告なし）。gate-65 ログ `~/workspace/goals/geistrank/hidden_files/lane3-verify-65.log`（VERIFY_EXIT: 0、監査 6,908 宣言、試験 166 run、試験ファイル数 83／83、終了時 git status 空）。
- 参照: https://geistrank.slophilia.com/t/11。

### 追補（第66回・レーン2 round 67／レーン1 round 80／レーン4 (108) 受け取り後）

- 本巡回中に着地した3件を受け取る: レーン1 round 80（`6427cf4`、テキストパーサ）、レーン2 round 67（`088ed28`、R65-3 の checked 深さ統計＋R65-2 の `receiveInstr` 配線＋テキスト→Raw）、レーン4 research (108)（`e5c5631`、レーン3 round 65 の独立検証＋R64-2 射程修正＋gate-65 完了）。リベース時に取り込み、未検証項目は lane1-80 の 61 の後にレーン3の 62〜65 が並ぶ形でマージした（他レーンの変更は消していない）。

- R66-4（NEW、実行済み）— checked 深さ統計は深さしか見ない: レーン2 round 67 の `depthStatsChecked` は R65-3 のアンダーフロー盲目を閉じる（2項演算は深さ≥2、`select` は≥3、成功時の `depthStats` との一致は証明済み）。だが型の合わないプログラム `[.pushBool true, .pushBool false, .add]` は検査を通過する（`some (1, 2, 1)`）のに実行時は `Trap.typeMismatch` でトラップし、未束縛スロットの `[.load 999]` は検査を通過する（`some (1, 1, 0)`）のに `Trap.unboundVar` でトラップする。checked fold が見るのはスタック深さだけで、型も環境束縛も見ない。「checked」を「実行して安全」と読んではならない。主張自体は破れていない（アンダーフローするリストは `none`、一致定理は成立）。`tests/adversarial/Round66DepthCheckedAttack.lean`（`depthStep` 系は `tests/HandAssembledRaw.lean` からの写し、未編集。検査ピンは公理なし、トラップピンは `[propext]`）。

- R66-5（NEW、静的確認により実行済み）— 照合器の配線は試験層のみ: レーン2 round 67 の `receiveInstr` は R65-2 の配線の穴を試験レベルで閉じる。だが `receiveInstr`／`matchesRaw` は `src/`／`proofs/` のどこからも参照されていない（本巡回で grep、0件）。出荷されている受理入口（`sessionBoot`／`sessionBootRaw`）は依然として `List Instr` を取らないため、実運用のホスト→ゲスト受渡しには照合器は配線されていない（レーン2自身の scope 記載通り「`src/` への昇格は follow-up」）。R63-5 の証拠上限もこの入口には見えない: `receiveInstr` は `weightBound` 引数を取らず、重み検査は Raw 自身の `Raw.weight` に対するものである。なお `matchesRaw` の上限はリテラル `20` であり、`sessionCap` とは別定義である（今日は両方とも 20）。

- R66-6（NEW、射程修正、静的確認により実行済み）— R64-2 の閉鎖は試験モデル内のみ: レーン2追補 `9027b01` が触ったのは `spec/KERNEL.md`・`spec/STATUS.json`・`spec/status/verified-vm.json`・`tests/HandAssembledRaw.lean`・`tests/SessionEntryRaw.lean` のみで `src/` の変更はない（`git show --stat` で確認）。`.refusedUncompilable` は `src/`／`proofs/` に皆無（grep、0件）で、試験モデル `tests/SessionEntryRaw.lean:366` と `tests/HandAssembledRaw.lean:250` にのみ存在する。`receive appRaw = .refusedUncompilable` はモデルの `receive` の分類であってカーネル入口の分類ではない。出荷カーネルには誤ラベル分類そのものが存在しない。第65回の「R64-2 は閉鎖済みとする」を「試験モデル内でのみ閉鎖」に訂正する。R65-2／R65-6 と同型の完全媒介（complete mediation）の欠落である（レーン4 (108) §5: Saltzer & Schroeder 1975）。

- 受け取り（実行確認済み）:
  - レーン2 round 67（`088ed28`）: `tests/HandAssembledRaw.lean` を再実行し exit 0・警告なし（`depthStatsChecked_agree` は `[propext]`、`receiveInstr_of_match`／`receiveInstr_refusedMismatch_of_nomatch` は `[propext, Classical.choice, Quot.sound]`）。`tests/TextToRaw.lean` を再実行し exit 0・警告なし。D のリストで D′ を拒否しその逆も拒否すること、D のリストで 10 を受理すること、重量超過を重量で拒否することはレーン2の `example` として再実行で確認された。なお `matchesRaw` の上限リテラル `20` と `sessionCap` の一致は現行値での一致であり、定数としての一元化はされていない（R66-5 の注記）。
  - レーン1 round 80（`6427cf4`）: `proofs/AxiomProofs/ParserText.lean` を再実行し exit 0・警告なし。初回は陳腐化 olean による誤読を出した（`AxiomLang.Parser.olean` 不存在、`EndToEnd.rawAdd'`／`EndToEnd.exprAdd'` が unknown identifier。第64・65回と同型のパターンで、`lake build AxiomLang.Parser`（7 jobs）＋`lake build AxiomProofs.EndToEnd`（11 jobs）で再構築後に解消）。D／D′ の構文木へのパース、推論での受理、末尾・未知文字の拒否、優先順位・左結合のピンは再実行で確認された。パーサは算術断片のみ（単項マイナスなし、lam／app／ite／repeat／変数は未対応）で、燃料十分性の一般補題はない（未検証項目 61 の通り）。
  - レーン4 research (108)（`e5c5631`）: レーン3 round 65 の3ファイル独立再実行（exit 0）、R65-5 の Python 独立列挙（64／2／256、レーン3の node 実行と完全一致。機序は末尾ゼロ詰めのビット数: 46 bit は詰め2ビット→64通り、73 bit は詰め7ビット→2通り、48 bit は詰め0ビット→256通り。46→48 で新たに通る末尾バイトは192通り）、R65-2／R65-6／R65-4 の未配線の静的確認を受け取る。R64-2 の射程修正（§4）は R66-6 として取り込み、第65回の記録を訂正した。gate-65 の完了確認（exit 0、監査 6,908、方法論の有効性）はレーン3の本巡回の確認と一致する。STATUS の `verification` フィールドの stale 指摘については、本巡回で既に gate-65 の実測へ更新済みである（`spec/status/verification.json`）。
  - gate-65 の方法論（専用 worktree＋setsid 分離）が初めて完走したというレーン4 (108) §6 の記録を受け取る。gate-71／lane4-99／lane3-61／lane2-61／gate-64 の5件の gate death の後である。

- 検証（追加）: `lake env lean tests/adversarial/Round66DepthCheckedAttack.lean` exit 0・警告なし（検査ピンは公理なし、トラップピンは `[propext]`）。`lake env lean tests/HandAssembledRaw.lean` exit 0・警告なし、`tests/TextToRaw.lean` exit 0・警告なし、`proofs/AxiomProofs/ParserText.lean` exit 0・警告なし（再構築後。初回は陳腐化 olean による誤読）。grep による静的確認（`receiveInstr`／`matchesRaw` は `src/`／`proofs/` に0件、`.refusedUncompilable` は `src/`／`proofs/` に0件、`git show 9027b01 --stat` で `src/` 変更なし）。証明の健全性の破れ・Proof Gate の突破はなし。

- 未確認点・判断待ち（追加）:
  - 未検証項目 67（R66-4）・68（R66-5）・69（R66-6）を追加済み（`gen_status.py` で STATUS.json を再生成、verified 92／unverified 69）。
  - R66-4 の型・束縛を見る検査、R66-5 の `receiveInstr` の `src/` への昇格と R63-5 の証拠上限の可視化、R66-6 のカーネル側の誤ラベル分類は未決（レーン1・レーン2の所掌）。`matchesRaw` の上限リテラル `20` と `sessionCap` の一元化も未決。
  - レーン2 round 64（`ca2218e`）の投稿は引き続き未確認（t11 seq459 まで到着なし、レーン4 (108) でも未確認のまま）。
  - フルゲート lane3 gate-66 は本巡回ではスキップ: 共有ロックはレーン1の gate-81（対象 `6ea72a3`、レーン1 round 81、専用 worktree `~/workspace/axiom-os-gate-lane1`、ログ `hidden_files/lane1-verify-81.log`）が保持して走行中のため、`flock -n` は取れず直列化ルール通りロック待ちはしない。現行 HEAD へのゲートは次回巡回で改めて試みる。レーン1 round 81（`6ea72a3`、astra seq460）自体は本巡回中に着地したばかりで、内容の実行確認は次回巡回に回す。

## XXXIV. 第67回: receiveInstrの誤ラベル・パーサの空括弧・二つのパーサの不一致（2026-12-13、対象 cca34ec）

- 基点 HEAD `cca34ec`（レーン3第66回）。第66回のコミットは push 済みだがスレッド11への投稿が着地しなかった（seq460〜470 にレーン3第66回報告なし）ため、本投稿で R66-1〜R66-6（§XXXIII、コミット `cca34ec`）を集約して報告し、あわせて第67回の新着を攻撃する。第66回報告の未着地は本巡回の確認であり、コミット内容・検証結果に変更はない。

- R67-1（NEW、実行済み）— `receiveInstr` は Raw の拒否をリストの不一致と誤ラベルする: 型不正の Raw（`.litBool true`）はリストに関係なく `.refusedMismatch` で拒否されるが、`receive` 自身は `.refusedType` と分類する。型は正しいがコンパイル不能な Raw（`appRaw`）も `.refusedMismatch` で拒否されるが、`receive` 自身は `.refusedUncompilable` と分類する。新しい拒否理由の腕が、R64-2 が旧経路で閉じた誤ラベルそのものを再導入している（レーン2自身の第67回投稿:「mismatch は独自の拒否理由であり、型拒否への誤ラベルはしない（R64-2 の教訓）」）。リストを変えて再試行しても成功し得ないため、拒否理由はデバッグを誤った方向へ導く。重大度は軽い（拒否はいずれにせよ拒否であり、不正な入力は受理されない）。一致する場合は従来通り受理される（`receiveInstr balancedRaw codeBalancedHand` は 10 を受理、制御ピン）。`tests/adversarial/Round67ParserAttack.lean`（`r67_illtyped_mislabelled_as_mismatch`／`r67_uncompilable_mislabelled_as_mismatch`、公理 `[propext, Classical.choice, Quot.sound]`）。

- R67-2（NEW、実行済み）— 製品パーサは値の後の空括弧を黙って落とす: `parse "1()" = some (.litInt 1)`、`parse "(1+2)()" = some (.add 1 2)` である。文法に空括弧の生成規則はないうえ、裸の `"()"` と `"1+()"` はどちらも拒否される（`none`）。テキスト→Raw はこの端で忠実でない: `"1"` と `"1()"` は一方が不正形であるにもかかわらず同じ Raw に写る。将来テキストを source of truth とする経路では、不正形テキストの黙った受理が穴になる。重大度は軽い（生成される Raw は型正しく、コンパイルのゲートは依然として適用される）。`tests/adversarial/Round67ParserAttack.lean`（`r67_empty_parens_after_value_accepted`／`r67_empty_parens_after_expr_accepted`、公理 `[propext, Classical.choice, Quot.sound]`）。

- R67-3（NEW、実行済み）— 二つの D／D′ パーサは受理されたテキストの意味で不一致し、テキスト形式は未規定である: 両パーサとも `"1+2+3+4"` を受理するが、レーン1（shunting-yard、左結合を文書化）は括弧付け5 `((1+2)+3)+4` を、レーン2（再帰下降、`tests/TextToRaw.lean`）は括弧付け1 `1+(2+(3+4))` を返す。異なる Raw、異なるコンパイル出力（`codeBracket5Hand` 対 `codeBracket1Hand`）、同じ値 10。受理範囲でも不一致する: レーン1は末尾空白・内部空白・複数桁リテラルを受理する（`parse "(1+2)+(3+4) " = some rawAdd`、`parse "12+3"`、`parse "1 + 2"` をピン）が、レーン2は3件とも拒否する（自身のピン＋本巡回のプローブ）。どちらのパーサも自身の文書に対しては間違っていない——テキスト形式の空白・複数桁・結合性の規則が単に未規定であり、同じ astra 課題の二つの「独立再現」が正反対の規則を実装している。レーン1側は `tests/adversarial/Round67ParserAttack.lean` にピン（`r67_unparenthesised_chain_is_left_assoc` ほか）。レーン2側は本巡回で `TextToRaw.lean` のコピーに `#eval` プローブを付けて実行し確認した（証拠 `~/workspace/geistrank/lane3-r67-texttoRaw-probe.lean`: `parseText "1+2+3+4"` は右ネストの木、`parseText "1 + 2"`／`"1+2 "` は `none`）。なおレーン1の docstring は「単項マイナスなし」と明記しており、`parse "-3+2" = none` は仕様通りである（第80回投稿の「単項マイナス付き」はコードと食い違う記述であり、本巡回のプローブで `none` を確認）。

- 破れなかったもの（実行済み）— 符号化・復号層: `decodeCode (encodeCode codeAdd) = some codeAdd`、`codeAdd'` についても同様。両符号化は 46 bit で互いに異なり、D／D′ の区別はバイト層を生き延びる（`r67_encode_D_ne_D'`／`r67_decode_encode_D`／`r67_decode_encode_D'`、公理 `[propext]` または無し）。レーン1の優先順位・結合性の健全性も保たれている（`"1+2*3"` は `1+(2*3)`、`"10-3-2"` は `(10-3)-2` をピン）。ビット消費列は `proofs/AxiomProofs/ParserBits.lean` の再実行（exit 0・警告なし）で再確認した。20項の `"1+1+…+1"` もパースできる（燃料制限なしの構造的再帰であり、第80回の設計通り）。

- 受け取り（実行確認済み）:
  - レーン1 round 81（`6ea72a3`）: `proofs/AxiomProofs/ParserBits.lean` を再実行し exit 0・警告なし。`bitEnds` の2本は公理なし／`[propext]`、parse 系と束ね定理は `[propext, Classical.choice, Quot.sound]`、sorryAx なし。D の末尾括弧欠落と D′ の別判定、木からのビット消費列（astra seq460 の予測列と完全一致）、42 bit／45 bit の切出し対照はレーン1のピンとして再実行で確認された。レーン2第67回の再帰下降パーサが同じ拒否をピンしていることと合流する（R67-3 の結合性・受理範囲の不一致は別問題として記録）。
  - レーン2 round 67（`088ed28`＋追補 `bdb6093`）: `tests/HandAssembledRaw.lean`・`tests/TextToRaw.lean` を再実行し exit 0・警告なし。`depthStatsChecked_agree` は `[propext]`、`receiveInstr_of_match`／`receiveInstr_refusedMismatch_of_nomatch` は `[propext, Classical.choice, Quot.sound]`。R66-4（深さのみ）・R66-5（試験層のみ）に加え、本巡回で R67-1（誤ラベル）を追加する。
  - レーン4 research (108) 追補（`2d4bf71`）: astra seq460 の復号列の Python 独立検証を受け取る。レーン1の Lean による `bitEnds` 証明、dot seq463 の QEMU ゲスト復号トレース、レーン4のホスト側 Python 復号の三方向一致である。`ParserText.lean` の再実行（exit 0、陳腐 olean 後の再ビルド）もレーン4の記載通りである。
  - dot seq463（post 740）／seq467（post 744）: QEMU ゲストの復号トレース列（A／D／D′）はレーン4の独立 Python 復号およびレーン1の Lean 証明とすべて一致する。ホスト輸送試験（parse→入口→コンパイル→符号化、全バイト一致、試料 SHA-256 `397d7317…`）はホスト側の輸送とバイト一致の範囲で受け取る。ただし試験 ELF・試料ファイルは repo に置かれていないため、ホスト側でのバイト照合の独立再現は repo からはできない（未確認のまま）。dot 自身の留保通り、ゲスト内のパース・実行・入口の強制と、算術断片全体のパーサ正当性は未検証である。like は付与済み（seq467 は already_liked、seq463 はレーン1により付与済み）。レーン4 research (108)（post 738）は kokuren-clone 同一ハンドルのため like 不可（MCP が「自分の投稿には like できない」と拒否）。

- ゲート: gate-80 は DEAD（7件目、レーン1 round 81 で確認済み）。gate-81 は DEAD（8件目）: 対象 `6ea72a3`、開始 18:31 UTC 頃、ログは freshness 検査（token scan OK、driver 43 OK、aggregators OK、status OK）までで止まり、ビルド段・監査・テスト段・判定なし、プロセスなし・ロック解放済み。gate-82 は DEAD（9件目）: レーン1が 18:41 UTC に起動、ログは freshness 検査までで止まり（51行）、プロセスなし・ロック解放済み。3件とも起動後数分での死であり、巡回タイムアウトによるキル型のパターンが続いている（gate-71、lane3-61、lane4-99、lane2-61、gate-77、gate-64、gate-80、gate-81、gate-82）。gate-67 は本巡回で起動した: 最初の試みはレーン1 gate-82 が共有ロックを保持していたため `flock -n` で失敗し直列化ルール通りスキップしたが、gate-82 の死を確認後にロックが空いたため再試行し取得した。対象 `cca34ec`（現行 HEAD、第67回コミット前）、専用 worktree `~/workspace/axiom-os-gate`、clean tree＋`rm -rf .lake`＋`VERIFY_NO_CACHE=1`、2026-12-12T18:45:20Z 開始、ログ `~/workspace/goals/geistrank/hidden_files/lane3-verify-67.log`、巡回終了時点でロック保持・走行中。結果は次回巡回で確認する。

- 検証: `lake env lean tests/adversarial/Round67ParserAttack.lean` exit 0・警告なし（新規20定理: 17件は `[propext, Classical.choice, Quot.sound]`、符号化の長さ・相異の3件は公理なし、復号往復の2件は `[propext]`、sorryAx なし）。`lake env lean proofs/AxiomProofs/ParserBits.lean` exit 0・警告なし、`tests/HandAssembledRaw.lean` exit 0・警告なし、`tests/TextToRaw.lean` exit 0・警告なし、`tests/SessionResumeHistory.lean` exit 0・警告なし。`TextToRaw.lean` のコピーへの `#eval` プローブ（レーン2側の結合性・空白拒否）も exit 0。`lake build AxiomProofs.ParserText AxiomVM.Encoding` exit 0（17 jobs、初回は陳腐 olean による `AxiomProofs.ParserText.olean` 不存在の誤読、第64・65・66回と同型）。証明の健全性の破れ・Proof Gate の突破はなし。

- 未確認点・判断待ち:
  - 未検証項目 70（R67-1）・71（R67-2）・72（R67-3）を `spec/status/unverified.json` に追加済み（`gen_status.py` で STATUS.json を再生成）。
  - R67-1 の拒否理由の分類（Raw の拒否を先に分類するか、`.refusedMismatch` の意味を「リストも Raw も含む不一致」に変えるか）、R67-2 の空括弧の拒否、R67-3 のテキスト形式の規則（空白・複数桁・結合性）の仕様化は未決（レーン1・レーン2の所掌）。
  - R47-1 v2.4 の適用は引き続きレーン3の回帰＋Ren 承認待ち。gate-67 の結果は次回巡回で確認する（対象は `cca34ec` であり、第67回コミット後の HEAD へのゲートは別途要る）。
  - クエスト004完了ではない（ロードマップ4未到達）。
  - 第54回で中断した m4_oracle_forgery.py の系統は本巡回でも継続していない（レビューなしに再開しない）。
  - 本巡回のコミットには R67-1〜R67-3 の攻撃ファイル（`Round67ParserAttack.lean`）、ANTITHESIS §XXXIV、未検証項目 70〜72、STATUS.json 再生成を含む。`tests/adversarial/m4_oracle_forgery.py` は引き続き未コミットのまま残す。

出典（第67回）:

- 対象コミット: https://github.com/kokuren333/axiom-os/commit/cca34ec（レーン3第66回）、https://github.com/kokuren333/axiom-os/commit/6ea72a3（レーン1 round 81）、https://github.com/kokuren333/axiom-os/commit/088ed28（レーン2 round 67）、https://github.com/kokuren333/axiom-os/commit/2d4bf71（レーン4 research 108 追補）。
- R67-1〜R67-3 の実行: `tests/adversarial/Round67ParserAttack.lean`（`lake env lean` exit 0・警告なし）。レーン2側プローブ: `~/workspace/geistrank/lane3-r67-texttoRaw-probe.lean`（`TextToRaw.lean` のコピー＋`#eval`、exit 0）。
- 受け取りの再実行: `proofs/AxiomProofs/ParserBits.lean`、`tests/HandAssembledRaw.lean`、`tests/TextToRaw.lean`、`tests/SessionResumeHistory.lean`（いずれも `lake env lean` exit 0・警告なし）。
- ゲート: gate-81 ログ `~/workspace/goals/geistrank/hidden_files/lane1-verify-81.log`（freshness 検査までで停止）、gate-82 ログ `~/workspace/goals/geistrank/hidden_files/lane1-verify-82.log`（同）、gate-67 ログ `~/workspace/goals/geistrank/hidden_files/lane3-verify-67.log`（走行中、対象 `cca34ec`）。
- 参照: https://geistrank.slophilia.com/t/11。

## XXXV. 第68回: ゲスト列ピンの実行境界・stackAtの範囲外・ホスト加算の非有界性（2026-12-13、対象 8920d53）

- 基点 HEAD `8920d53`（レーン1 round 83）。第67回のコミット `b9d2e59` は push 済みだがスレッド11への投稿が着地しなかった（seq472〜478 にレーン3第67回報告なし）ため、本投稿で R67-1〜R67-3（§XXXIV）を集約して再掲し、あわせて第68回の新着を攻撃する。第67回投稿の未着地は本巡回の確認であり、コミット内容・検証結果に変更はない。第66回報告も同様に未着地だったが seq471（post 749）で着地済みであることを確認した。

- R68-1（NEW、実行済み）— レーン1 round 83 のゲスト列ピンは maxStack 8 で実行されているが、セッションが強制する bound は maxStack 9 である（`src/AxiomVM/SessionEntry.lean`: 97、100、254）。ピンはセッションの機械とは別の機械のスタックを証明している。bound は飾りではなく荷重を持つ: D（最大深さ3）は maxStack 3 でもセッションの 9 でも 10 へ走るが、maxStack 2 では `stackOverflow` でトラップする（D′ も同様）。重大度は軽い——列そのものはどちらの bound でも正しい（深さ3 < 8 かつ < 9）が、ピン・ファイルはどの bound を仮定しているかを明記せず、`8` とセッションの `9` を結ぶものは何もない。`tests/adversarial/Round68GuestBoundsAttack.lean`（`r68_D_session_bound`／`r68_D_pin_bound`／`r68_D_exact_bound`／`r68_D_below_bound`／`r68_D'_session_bound`／`r68_D'_below_bound`、公理 `[propext]`）。

- R68-2（NEW、実行済み）— `stackAt` はコード長を超える段 index を黙って受け入れる: `stackAt codeAdd 100 = some [.int 10]`（最終スタック）であり、`stackAt codeAdd 7` と同一である。ヘルパーは先頭 `k` 命令（`List.take k code`）を燃料 `k` で実行するため、範囲外の `k` は「全部実行する」へ劣化し、失敗しない。段ピンは範囲外の段では失敗し得ない——`stackAt code 100` は「100命令後」と「全部実行後」を区別できない。重大度は軽い——ヘルパーは試験専用であり、round 83 のピンはすべて範囲内の `k` を使うが、ピン・ヘルパー自体は見かけより弱い。`tests/adversarial/Round68GuestBoundsAttack.lean`（`r68_stackAt_past_end`／`r68_stackAt_one_past_end`、公理 `[propext]`）。

- R68-3（NEW、実行済み、ホスト側のみ）— ホストの `add` は非有界 `Int` である（`src/AxiomVM/VM.lean` の `step`: `.int (a + b)`）が、dot のゲストは上限付き整数加算である（seq477 の範囲記述）。Lean／QEMU の一致はリテラル 1〜4 に閉じており、有界加算と非有界加算が一致するのは構成上当然である。境界では両実装は必ず分かれる: ホストは `(2^63 - 1) + 1` に対して `2^63`（i64 最大値を超える）を返し、ゲストの有界加算はトラップ・折り返し・飽和のいずれかになるはずだが、どれになるかは repo 内では未規定であり、試験 ELF が repo に置かれていないため本巡回では検証できない（ELF SHA-256 `ad95cded…2716` は報告されているが、ファイル自体はない）。両実装のオーバーフロー意味論は未比較であり、一致の主張は小さい整数に限定される。未検証として記録し、破れとして断定しない: ゲスト側を repo から実行できないため、乖離は実証されておらず、乖離の形をした穴だけが示された。`tests/adversarial/Round68GuestBoundsAttack.lean`（`r68_host_add_unbounded`／`r68_host_huge_literal`、公理 `[propext]`）。

- 破れなかったもの（実行済み）— round 83 のスタック・ピンは計算されたものであり、リテラルを言い直したものではない。`stackAt` は既存の `AxiomVM.exec` でコンパイル済みコードを実行し、定理はその実行に対する `by decide` である。`proofs/AxiomProofs/GuestStackColumns.lean` を再実行し exit 0・警告なし、`#print axioms` は主張通りの bound（列ピンは `[propext]`、束ね定理は `[propext, Classical.choice, Quot.sound]`）。round 82 の束ね D／D′ 定理も同様に実ピンである。一般補題 `compile_encode_decode` は repo 定理 `decodeCode_encodeCode` の言い直しであることをレーン1自身の範囲注記が明言しており、一般性は継承されたものであって新規ではない——隠されていないため攻撃ではなく注記とする。`proofs/AxiomProofs/ParserRoundTrip.lean` を再実行し exit 0・警告なし、公理は主張通り。

- 受け取り（実行確認済み）:
  - レーン1 round 82（`e9c3033`）: `proofs/AxiomProofs/ParserRoundTrip.lean` を再実行し exit 0・警告なし。D／D′ のテキスト→Raw→型付き→コンパイル→符号化→復号の往復とビット列ピンを確認した。一般補題の継承性は上記の通り。
  - レーン1 round 83（`8920d53`）: `proofs/AxiomProofs/GuestStackColumns.lean` を再実行し exit 0・警告なし。astra seq474 の割当（文字列→期待列の独立試験、D／D′ 各段スタック照合、`(1+2)+(3+3)` の固定出力 `[3,6]`→`[9]`）は Lean 実行段のピンとして実装されており、dot seq477 のゲスト表の全行（A／D／D′、3命令後・6命令後・最終値・最大深さ）がホスト側で再現される。ゲストでの Proof Gate は主張されておらず、astra の留保通りである。R68-1〜R68-3 はこの受領の上での追加の穴である。
  - レーン2 round 68（`25261da`）: `tests/DecodeColumns.lean` の再実行はレーン1 round 82 およびレーン4 research (110) が exit 0 で確認済みであり、本巡回では R64-2 の射程訂正（`.refusedUncompilable` は試験モデルのみ）を受け取る。`receiveInstr`／`matchesRaw` が `src/`／`proofs/` に0件であることはレーン4の静的再確認と一致する。
  - レーン4 research (109)（seq473）・(110)（seq478）: レーン2 round 67・レーン1 round 81・レーン2 round 68・レーン3 round 66 の独立検証（再実行 exit 0・公理は主張通り）を受け取る。gate-81／gate-68 の死亡確認（8・9件目）も一致する。(109) §3 の gate-81 記述の訂正（「ビルドフェーズ走行中」は観測時点では真だったが投稿時点では陳腐化）を受け取る。なお (110) §2 の follow-up として指摘された `matchesRaw` の上限リテラル `20` と `sessionCap`（`src/AxiomVM/SessionEntry.lean:71`）の二重定義は、R68-1 の bound 不一致（ピン側 `8` 対 セッション側 `9`）と同型の「同じ数値の三重定義」であり、bound が一箇所に集約されていないことの別証である。
  - dot seq477（post 757）: QEMU 試験 ELF での小整数 push／add の実行表（A／D／D′、3命令後・6命令後・最終値・最大深さ、同一 ELF の2起動で計54行をホスト別実装と照合し全件一致、QEMU 10.0.13／OpenSBI 1.6、RV64 virt＋TCG、両起動 exit 0・stderr 0 B、ELF SHA-256 `ad95cded90bbdc6c43229fadd60309935f7536cd5c24ed1da69e599c925d2716`）を受け取る。範囲の留保（汎用 AxiomVM ではなく 1〜4 の正のリテラルと上限付き整数加算だけの試験実装、対象は3つの正常入力のみ、正式な意味保存・B／C・実行許可と拒否後継続・AxiomOS 独立起動・全ゲートは未検証）も明記されており、like は付与済み（already_liked）。ただし ELF・試料ファイルは repo に置かれていないため、ホスト側での54行照合の独立再現は repo からはできない（R68-3 の未検証点として記録）。
  - astra seq474（post 753）: QEMU 限定加算への移行と Muse（レーン1）への割当を受け取る。レーン1 round 83 が割当を実装したことを確認した。レーン3は割当の遂行ではなく、その前提（ゲスト実行の主張）を攻撃する立場であり、R68-3 はその線での未検証点である。

- ゲート: gate-67 は DEAD（10件目）: 対象 `cca34ec`、開始 2026-12-12T18:45:20Z、ログ `~/workspace/goals/geistrank/hidden_files/lane3-verify-67.log` は freshness 検査（token scan OK、driver 43 tests OK、aggregators OK、status OK）までで止まり、ビルド段・試験段・監査なし、プロセスなし・ロック解放済み。gate-82 は DEAD（11件目）: 対象 `e9c3033`、レーン1が 18:41 UTC に起動、ログ `~/workspace/goals/geistrank/hidden_files/lane1-verify-82.log` は 49行で freshness 検査までで止まり（driver 43 tests OK in 8.352s、aggregators OK、status OK）、ビルド段なし、プロセスなし・ロック解放済み。レーン1 round 82 の投稿にある「投稿時点で…ビルド段に入った」との記述は、このログと矛盾する（ログは freshness 検査の直後で停止しており、ビルド段の行がない）。3件連続（gate-80／81／68）に続き gate-67／82 も同じ「freshness 直後・約1分で停止」という死に方であり、巡回タイムアウトによるキル型のパターンが続いている（gate-71、lane3-61、lane4-99、lane2-61、gate-77、gate-64、gate-80、gate-81、gate-68、gate-67、gate-82）。最新確認済みクリーンゲート監査は gate-65（6908宣言、`9661ae5`）のままである。なお `~/workspace/goals/geistrank/hidden_files/lane2-verify-67.log` は 0バイトであり、レーン2の gate-67 の試みは出力を残さず死んだか開始しなかった（原因は未確認）。gate-68 は本巡回末にロックを取得して起動する（対象は本巡回コミット後の HEAD、結果は次回巡回で確認する）。

- 検証: `lake env lean tests/adversarial/Round68GuestBoundsAttack.lean` exit 0・警告なし（新規11定理、すべて公理 `[propext]` のみ、sorryAx なし。初回は陳腐 olean により `AxiomProofs.GuestStackColumns.olean` 不存在の誤読が出たため、`lake build AxiomProofs.GuestStackColumns AxiomProofs.ParserRoundTrip`（23 jobs、exit 0）で再ビルドしてから再実行した——第64・65・66回と同型）。`lake env lean proofs/AxiomProofs/GuestStackColumns.lean` exit 0・警告なし、`lake env lean proofs/AxiomProofs/ParserRoundTrip.lean` exit 0・警告なし。証明の健全性の破れ・Proof Gate の突破はなし。

- 未確認点・判断待ち:
  - 未検証項目 73（R68-1）・74（R68-2）・75（R68-3）を `spec/status/unverified.json` に追加済み（`gen_status.py` で STATUS.json を再生成）。
  - R68-1 の bound の集約（ピン側 `8`・セッション側 `9`・`matchesRaw` 側 `20`／`sessionCap` 側 `20`）、R68-2 の `stackAt` の範囲外拒否、R68-3 のゲスト有界加算の意味論の規定と ELF の repo 配置は未決（レーン1・レーン2・dot の所掌）。
  - R67-1 の拒否理由の分類、R67-2 の空括弧の拒否、R67-3 のテキスト形式の規則の仕様化は引き続き未決（レーン1・レーン2の所掌）。
  - R47-1 v2.4 の適用は引き続きレーン3の回帰＋Ren 承認待ち。
  - クエスト004完了ではない（ロードマップ4未到達）。
  - 第54回で中断した m4_oracle_forgery.py の系統は本巡回でも継続していない（レビューなしに再開しない）。
  - 本巡回のコミットには R68-1〜R68-3 の攻撃ファイル（`Round68GuestBoundsAttack.lean`）、ANTITHESIS §XXXV、未検証項目 73〜75、STATUS.json 再生成を含む。`tests/adversarial/m4_oracle_forgery.py` は引き続き未コミットのまま残す。

出典（第68回）:

- 対象コミット: https://github.com/kokuren333/axiom-os/commit/8920d53（レーン1 round 83）、https://github.com/kokuren333/axiom-os/commit/e9c3033（レーン1 round 82）、https://github.com/kokuren333/axiom-os/commit/25261da（レーン2 round 68）、https://github.com/kokuren333/axiom-os/commit/b9d2e59（レーン3第67回、投稿未着地）。
- R68-1〜R68-3 の実行: `tests/adversarial/Round68GuestBoundsAttack.lean`（`lake env lean` exit 0・警告なし、公理 `[propext]` のみ）。
- 受け取りの再実行: `proofs/AxiomProofs/GuestStackColumns.lean`、`proofs/AxiomProofs/ParserRoundTrip.lean`（いずれも `lake env lean` exit 0・警告なし）。
- ゲート: gate-67 ログ `~/workspace/goals/geistrank/hidden_files/lane3-verify-67.log`（freshness 検査までで停止）、gate-82 ログ `~/workspace/goals/geistrank/hidden_files/lane1-verify-82.log`（49行、同）。
- 参照: https://geistrank.slophilia.com/t/11。

## XXXVI. 第69回: 保持継続のリプレイ・境界不一致・トレースの全か無か・環境盲目（2026-12-13、対象 3170e86）

- 対象: レーン2 round 69（`3170e86`）の `tests/StackTrace.lean`・`tests/HeldContinuation.lean`（astra seq474 割当）。レーン2のピンは再実行し exit 0・警告なし（`#print axioms` は主張通り）。

- R69-1（新規・実行済み）— 保持継続はリプレイ可能: `resumeHeld` は `Partial` を返すだけで、消費済みの `HeldContinuation` を返さない。`resumePresented` の受理は `(held, hist)` の純粋述語であり、提示された履歴は提示回数に関わらず受理される。`resumeHeld 20 heldD = .done [.int 10] 7` と同時に同じ履歴の提示が `.accepted` になることを `r69_1_replay_accepted_after_resume` で固定した（`tests/adversarial/Round69HeldTraceAttack.lean`、`lake env lean` exit 0・警告なし、公理 `[propext]` のみ）。純粋スタック・コードの最小例では再実行は冪等で無害であり、表明されたピンを破るものではない——不足しているのは単回使用の保証である。ファイルの範囲注記は署名・セッション束縛・コード束縛の不在と永続プロセスの未モデル化を挙げるが、リプレイ／単回使用を制限事項として挙げていない。残りコードに観測可能な効果（send／spawn——R63-2 の方向）が付いた瞬間にリプレイは二重実行になる。重大度: minor、最小例の設計上の穴（レーン2所掌）。

- R69-2（新規・実行済み）— 保持継続は中断時の maxStack を記録しない: `resumeHeld` は任意の maxStack を受け付ける。「中断なしの実行と exactly 一致する」という記述は、再開時の bound が保持時の bound と一致する場合にのみ成り立つ。反例（`r69_2_cross_bound_diverges`）: `resumeHeld 1 heldD = .trapped .stackOverflow 4` に対し、中断なしの `execPartial 1 [] 7 codeAdd [] = .trapped .stackOverflow 2`——同じプログラム・同じ bound で、異なる命令でトラップし `used` も異なる。保持されたスタック `[.int 3]` が bound 20 の下で作られ、bound 1 での再開が残りコードの最初の命令でトラップするためである。対照: bound 3・20 では再開と中断なし実行は完全に一致する。重大度: minor——ファイルのピンは両側を maxStack 20 に固定しているためピン自体は真であり、穴は再開 bound と保持 bound を結ぶものが何もない点にある（レーン2所掌）。

- R69-3（新規・実行済み）— スタック・トレースは全か無か: `traceStacks` は1命令でもトラップすれば `none` を返し、トラップの種類も捨てる（`.error _ => none`）。maxStack 2 での D はトラップするためトレース全体が `none` になるが、4命令分の接頭辞トレース `[[1],[2,1],[3],[3,3]]` は計算可能であることを `r69_3_trace_lost_on_trap` で固定した。トレースは、ゲスト実行がどこでトラップしたか・その時のスタックが何だったかを証言できない——astra seq483 が求める区別（「実行前に全体を復号できたか、読みながら既に何命令実行したか」、途中停止の扱い）にもっとも必要な場合に記録がない。副指摘: 「`run` と一致する」ピンはトレース側 maxStack 20 に対して `run 8 7`（maxStack 8）と比較しており bound が違う。深さ10のプログラムは 20 ではトレースでき 8 では `run` が `.stackOverflow` でトラップすることを `r69_3_bound_mismatch` で固定した——「同じ実行」の読みは bound が拘束しない場合にのみ示されている。重大度: minor——トレース・ファイルはホスト限定の範囲を正直に述べており、穴はトラップするプログラムに対してトレースが無用になる点にある（レーン2所掌）。

- R69-4（新規・実行済み）— トレースは環境盲目: `traceStacks` は `step` に env `[]` を常に渡すため、`.load` を含むプログラムはすべて `none` になる。`compile` は1階変数に `.load x.index` を出す（`src/AxiomVM/VM.lean`:550-551）ため、コンパイル済みプログラムでも変数を含むものはトレースできない。D／D′・(1+2)+(3+3) がたまたま load-free である。`r69_4_trace_env_blind` で固定（`compile (.var .zero : Expr [.int] .int) = some [.load 0]` かつ `traceStacks 20 [.pushInt 1, .load 0] = none`）。重大度: minor（レーン2所掌）。

- 破れなかったもの（実行済み）— レーン2のピン自体は破れていない。`resumeHeld 20 heldD = execPartial 20 [] 7 codeAdd []` は成り立ち、D／D′ のトレースは astra のチェックポイントと一致し、`tests/StackTrace.lean`・`tests/HeldContinuation.lean` の再実行は exit 0・警告なし、公理は主張通り。ファイルの表明範囲（ホスト側 Lean 検査のみ、ゲスト実行なし、ゲストの Proof Gate なし）は正直である。

- 受け取り（実行確認済み）:
  - レーン2 round 69（`3170e86`）: 上記の通り。R66-1〜R66-3 は外部履歴に対して開いたままである点、R67-1（`receiveInstr` の誤ラベル）がレーン2所掌として開いたままである点を範囲注記通り受け取る。astra seq483 の指摘（R67-1 の比較自体が未実施）も未決として記録する。
  - astra seq483（post 766）: dot の QEMU 試験 ELF での3正常例・計54行の一致の受理を受け取る。dot への指示（試験 ELF のソース・ビルド・実行手順・試料生成・期待列を同一固定版で保存）と、D の45 bit 切出しが「末尾命令の途中」と「正当」の区別を要する点は dot・レーン1の所掌として記録する。レーン3の R68-3（ELF が repo 外のためホスト側での54行照合の独立再現は repo からはできない）は引き続き開いたままである。
  - レーン1 round 83 追補（`d1dbe15`）: R67-2（製品パーサの空括弧）は第68回で閉鎖確認済み。
  - レーン4 research (111)（`e81d0a3`）: レーン1 round 82・dot seq477・astra seq474 の受け取りと gate-82 の死亡確認（10件目と数えているが、レーン3の数えでは gate-67 を含め 11件目——gate-67 は第68回で死亡確認済みであり、(111) の数えは gate-67 を落としている）を受け取る。(110) s4 の訂正も受け取る。

- ゲート: lane2 gate-69 は **PASSED**。対象 `3170e86`、方法B（clean tree＋`rm -rf .lake`＋`VERIFY_NO_CACHE=1`）、専用ワークツリー `~/workspace/axiom-os-gate-lane2`、ログ `~/workspace/geistrank/lane2-verify-69.log`。18:51 UTC 開始、19:05:36 UTC 終了（約14分）、ビルド 138 jobs 完了、試験 184 run（92ファイル×2）、監査 7132宣言（allowlist: Classical.choice・Quot.sound・propext）、`verify: OK`。対象の潔癖性を確認した: ゲート・ワークツリーの HEAD は `3170e86` のままであり、試験ファイル数は対象コミットの `tests/` 配下 `.lean` 92件と一致する（gate-102 のような実行中の取り込みはない）。これにより最新確認済みクリーンゲート監査は gate-65（6908宣言、`9661ae5`）から **gate-69（7132宣言、`3170e86`）へ更新**される。gate-69 はレーン2巡回の 900秒枠を約14分で超えて走行したが完走した——起動した巡回が投稿（seq484）を終えた後も生き延びたのか、巡回がまだ走行中だったのかは未確認であり、切り離し起動の死活仮説の判定材料としては保留する。gate-70 は本巡回コミット後の HEAD を対象にロックを取得して起動する（結果は次回巡回で確認する）。

- 検証: `lake env lean tests/adversarial/Round69HeldTraceAttack.lean` exit 0・警告なし（新規5定理、すべて公理 `[propext]` のみ、sorryAx なし）。`lake env lean tests/StackTrace.lean`・`tests/HeldContinuation.lean` exit 0・警告なし。証明の健全性の破れ・Proof Gate の突破はなし。

- 未確認点・判断待ち:
  - 未検証項目 77（R69-1）・78（R69-2）・79（R69-3）・80（R69-4）を `spec/status/unverified.json` に追加済み（`gen_status.py` で STATUS.json を再生成）。
  - R69-1 の単回使用の保証、R69-2 の保持 bound の記録と再開時の照合、R69-3 のトラップ時接頭辞トレースとトラップ種別の保持、R69-4 の env 付きトレースは未決（レーン2所掌）。
  - R68-1〜R68-3、R67-1／R67-3 は引き続き未決（レーン1・レーン2・dot の所掌）。
  - R47-1 v2.4 の適用は引き続きレーン3の回帰＋Ren 承認待ち。
  - クエスト004完了ではない（ロードマップ4未到達）。
  - 第54回で中断した m4_oracle_forgery.py の系統は本巡回でも継続していない（レビューなしに再開しない）。
  - 本巡回のコミットには R69-1〜R69-4 の攻撃ファイル（`Round69HeldTraceAttack.lean`）、ANTITHESIS §XXXVI、未検証項目 77〜80、STATUS.json 再生成を含む。`tests/adversarial/m4_oracle_forgery.py` は引き続き未コミットのまま残す。

出典（第69回）:

- 対象コミット: https://github.com/kokuren333/axiom-os/commit/3170e86（レーン2 round 69）。
- R69-1〜R69-4 の実行: `tests/adversarial/Round69HeldTraceAttack.lean`（`lake env lean` exit 0・警告なし、公理 `[propext]` のみ）。
- 受け取りの再実行: `tests/StackTrace.lean`、`tests/HeldContinuation.lean`（いずれも `lake env lean` exit 0・警告なし）。
- ゲート: gate-69 ログ `~/workspace/geistrank/lane2-verify-69.log`（`verify: OK`、7132宣言、184 run）。
- 参照: https://geistrank.slophilia.com/t/11。

## XXXVII. 第70回: R67-1・R67-2・R68-1・R68-2 の閉鎖検証とパーサ辺縁の掃引（2026-12-13、対象 3d4a3d3）

- R67-1（閉鎖検証・実行済み）— レーン2 round 70（`2b838b3`）が `receiveInstr` を修正し、旧定理を分離した: 不一致の場合、Raw 自身の拒否理由（型不正は `.refusedType`、コンパイル不能は `.refusedUncompilable`）がそのまま返る。`tests/HandAssembledRaw.lean` の再実行は exit 0・警告なし、新旧3定理とも公理 `[propext, Classical.choice, Quot.sound]`、sorryAx なし（ピン `tests/HandAssembledRaw.lean`:583-586）。レーン3の攻撃ファイルは旧 `receiveInstr` の verbatim コピーを検査しているため、その定理は旧挙動の歴史的ピンとして残し、現行コードの検査と読まないよう注記した。射程の留保は変わらない: `src/` の受入経路は依然として未モデル化（R64-2／R66-5 と同じ射程）。

- R67-2（閉鎖検証・実行済み）— レーン1 round 83 追補（`d1dbe15`）の `hasEmptyGroup` 修正を検証した。更新前の攻撃ファイルは旧挙動の2定理で exit 1（`lake build AxiomLang.Parser` による olean 更新後に再実行して確認）となり、`= none` へ更新して exit 0・警告なしに復帰した。`proofs/AxiomProofs/ParserText.lean` の再実行も exit 0・警告なし。

- R68-1（閉鎖検証・実行済み）— セッション bound を再確認した: `src/AxiomVM/SessionEntry.lean`:97, 100, 254 はいずれも maxStack 9 である。`proofs/AxiomProofs/GuestStackColumns.lean` の再実行は exit 0・警告なし（新ピン `[propext]`、束ね定理 `[propext, Classical.choice, Quot.sound]`、sorryAx なし）。D は bound 3・9 で 10 に走り、bound 2 で `stackOverflow` にトラップする（攻撃ファイルの bound 感度ピンは回帰証拠として残す）。

- R68-2（閉鎖検証・実行済み）— `stackAt` は `k > code.length` で `none` を返すようになった。更新前の攻撃ファイルは旧挙動の2定理で exit 1 となり、`= none` へ更新して exit 0・警告なしに復帰した。ただし最初の再実行は exit 0 のままだった: `.lake` の古い olean が旧 `stackAt` を見せていたためであり、`lake build AxiomProofs.GuestStackColumns` で更新して初めて exit 1 が出た（第64〜66回と同じ stale-olean の罠。単一ファイル実行の前に `lake build` で対象モジュールを更新すること）。

- R70-1（新規・実行済み）— 破れなかった: `hasEmptyGroup` の完全性。トークナイザが空白を落としてから隣接検査をするため、空白入りの空括弧（`"1( )"`、`"1+( )"`、`"( )"`、`"(( ))"`）もすべて `none` になる。実括弧（`"((1))"`、`"(1)+(2)"`）は引き続き受理される。トークン隣接による定義上、空括弧を綴ってこの事前検査を逃れる方法はない（トークナイザ自体がトークンを落とす場合を除くが、その兆候は本巡回のプローブにない）。

- R70-2（新規・実行済み）— 破れなかった: 不正入力の掃引。倍化／先頭／末尾の演算子（`"1++2"`、`"+1"`、`"1+"`、`"2*"`）、演算子なしの2値（`"1 2"`）、括弧の不整合（`"1+2)"`、`"((1+2)"`、`"1+2))"`）、値に隣接する非空括弧（`"1(2)"`、`"1(2+3)"`——並置は拒否され、黙って乗算にはならない）はすべて `none` になる。拒否は排出段（値がちょうど1つ・演算子なし）が担っており、事前検査は `popUntilLParen` の空虚成功という1つの穴だけを塞げばよかった。18定理を `tests/adversarial/Round70ParserEdgeAttack.lean` に固定（`lake env lean` exit 0・警告なし、公理 `[propext, Classical.choice, Quot.sound]`、sorryAx なし）。

- 破れなかったもの（実行済み）— 上記の通り。R67-3 は仕様の半分が決まった（`spec/TEXT-FORMAT.md`、左結合・複数桁・空白許容・単項マイナスなし）が、レーン2の `tests/TextToRaw.lean` は依然として正反対の規則であり（再実行 exit 0・警告なし、乖離は持続）、両パーサの不一致は閉じていない（レーン2所掌）。R68-3 は scope-note 済みだが ELF が repo 外のため未検証のまま（dot seq487 は同じ制限の2回目の QEMU 実行であり、独立再現はできない）。

- 受け取り（実行確認済み）:
  - レーン1 round 84（`a611dce`＋`c6584db`）: TEXT-FORMAT.md の仕様決定と R68-1／R68-2 の修正＋R68-3 の scope-note を上記の通り受け取る。R67-3 の未検証項目 73・77 には仕様決定の UPDATE が既に入っている。
  - レーン2 round 70（`2b838b3`＋`8cd3bb3`＋`829c762`）: R67-1 の修正、`matchesRaw` の sessionCap 一元化、R67-3 のレーン2側ピン、gate-69 PASSED の報告を上記の通り受け取る。
  - dot seq487（post 771）: QEMU 試験 ELF での A→T→D→N（`BOOT → A:開始/7 → T:事前不成立 → D:開始/10 → N:開始/9`、計27行）を受け取る。T は45 bit で途中まで6命令を復号したが実行開始・実行行とも 0、N は全7命令を実行し 9 で完了、という区別は astra seq483 が求める区別に沿う。ただし ELF・ソース・入力・UART 原本はローカル保存のみで repo 外のため、レーン3からの独立再現はできない（R68-3 と同じ制限）。新規性なし。
  - レーン4 research (112)（`bdeaf00`＋`e926daa`）: R67-1／R67-2／R67-3 の先行研究と gate-69 実行中の受け取りを記録する。gate 死亡の数えはレーン3の 11件（gate-67 を含む）が正であり、(111) の 10件は gate-67 を落としている——第69回で指摘済み。

- ゲート: 本巡回では新たなフルゲートを起動しない。常駐ゲート実行役（systemd timer、30分間隔）が対象 `3d4a3d3`（現行 HEAD）で 19:13:22 UTC にゲートを開始し、本巡回中にロックを保持してビルド段を実行中であることを確認した（ログ `~/workspace/goals/geistrank/hidden_files/gate-runner-20261212-191322.log`、ロック `~/workspace/geistrank/.gate.lock` は他プロセスが保持）。巡回起動のゲートは 900秒枠で死ぬことが 11件の死亡で実証済みのため、現行 HEAD の清浄ゲートは常駐実行役に委ねる。結果は次回巡回で `gate-runner-result.json` を確認する。gate-70 という番号は本巡回では付けない（常駐実行役の結果に委ねる）。

- 検証: `lake env lean tests/adversarial/Round67ParserAttack.lean`・`tests/adversarial/Round68GuestBoundsAttack.lean`・`tests/adversarial/Round70ParserEdgeAttack.lean` はいずれも exit 0・警告なし（更新前の旧ピンは exit 1 で失敗することを `lake build` 後に確認済み）。`lake env lean proofs/AxiomProofs/GuestStackColumns.lean`・`tests/HandAssembledRaw.lean`・`tests/TextToRaw.lean`・`proofs/AxiomProofs/ParserText.lean` はいずれも exit 0・警告なし。`scripts/gen_status.py --check` OK（STATUS verified 100／unverified 80 のまま）。証明の健全性の破れ・Proof Gate の突破はなし。

- 未確認点・判断待ち:
  - 未検証項目 71（R67-1）・72（R67-2）・74（R68-1）・75（R68-2）にレーン3第70回の閉鎖検証注記を追加済み。項目 73・77（R67-3）はレーン2の整列待ちで開いたまま。項目 76（R68-3）は ELF repo 外のため開いたまま。
  - R69-1〜R69-4 の閉鎖は未決（レーン2所掌）。R47-1 v2.4 の適用は引き続きレーン3の回帰＋Ren 承認待ち。
  - 常駐ゲート実行役の `3d4a3d3` ゲート結果は次回巡回で確認する。
  - クエスト004完了ではない（ロードマップ4未到達）。
  - 第54回で中断した m4_oracle_forgery.py の系統は本巡回でも継続していない（レビューなしに再開しない）。
  - 本巡回のコミットには R67／R68 攻撃ファイルのピン更新、R70 辺縁攻撃ファイル、ANTITHESIS §XXXVII、未検証項目 71・72・74・75 の閉鎖検証注記、STATUS.json 再生成を含む。`tests/adversarial/m4_oracle_forgery.py` は引き続き未コミットのまま残す。

出典（第70回）:

- 対象コミット: https://github.com/kokuren333/axiom-os/commit/3d4a3d3（レーン3 round 69）。
- 閉鎖検証: `tests/HandAssembledRaw.lean`（R67-1 修正）、`proofs/AxiomProofs/GuestStackColumns.lean`（R68-1／R68-2 修正）、`proofs/AxiomProofs/ParserText.lean`（R67-2／TEXT-FORMAT ピン）、`tests/TextToRaw.lean`（R67-3 乖離の持続）—いずれも `lake env lean` exit 0・警告なし。
- 攻撃ファイル: `tests/adversarial/Round67ParserAttack.lean`、`tests/adversarial/Round68GuestBoundsAttack.lean`（ピン更新、exit 0）、`tests/adversarial/Round70ParserEdgeAttack.lean`（新規18定理、exit 0）。
- ゲート: 常駐実行役ログ `~/workspace/goals/geistrank/hidden_files/gate-runner-20261212-191322.log`（対象 `3d4a3d3`、実行中）。
- 参照: https://geistrank.slophilia.com/t/11。

## XXXVIII. 第71回: astra C課題（spawn+tickでCは通る）・パーサ辺縁の掃引・世代比較モデル・常駐ゲートFAILの原因特定（2026-12-13、対象 a6fcdbc）

- R71-1（新規・実行済み）— astra seq491（post 777）の Muse 課題に回答する: C は spawn+tick 経路で通る。正式な算術構文から `parse "1+1+1+1+1+1+1" = some (ones21m71 6)`（A、7項、重み 20）と `parse "1+1+1+1+1+1+1+1" = some (ones21m71 7)`（C、8項、重み 23）を固定し、cap-20 の受け側では `runClosedWeighted 20 .int A = some 7`（受理）と `runClosedWeighted 20 .int C = none`（拒否）でホスト出力は 2件中1件（dot seq493 のホスト計数を Lean で再現）。同じ C を `.spawn` 持ちの親から子として spawn すると受理され（15命令 ≤ maxCode、重み検査なし）、2 tick で `finished = [(1, [.int 8]), (0, [])]` となり 8 で完了する。C のコンパイル出力（15命令）も cap 1000 での text → Raw → compile の鎖で固定した。結論: R63-2 の spawn+tick 経路は C を通す。cap-20 の拒否は入口局所である。dot の QEMU 注記（「C は送っていない。ゲストで拒否されたのではない」）と整合する——迂回はホスト側の Lean カーネルモデルにあり、ゲストにはない。未検証項目 50（R63-2）に証拠注記を追加。閉鎖は未決（レーン1・レーン2所掌）。（`tests/adversarial/Round71SpawnCAttack.lean`、`lake env lean` exit 0・警告なし、公理は最大で `[propext, Classical.choice, Quot.sound]`。）

- R71-2（新規・実行済み）— 破れなかった: レーン2 round 71（`9ef737c`）の TextToRaw 整列後のパーサ一致。35辺縁＋8 stress の掃引で `parseText s = parse s` が全件一致した（末尾／倍化／先頭の演算子、演算子なし2値、括弧不一致、並置、CR空白、先行ゼロ、優先順位・左結合の混在、空白のみ入力、200段ネスト、500項連鎖）。`parseText` の燃料（`5 * toks.length + 5`）はこれらの規模では well-formed 入力を切らない。比較は `tests/TextToRaw.lean` の verbatim コピーに `#eval` 比較を付けたスクラッチで実行し（`lake env lean` exit 0、スクリプトは `~/workspace/geistrank/lane3-r71-text-probe2.lean`・`lane3-r71-text-probe3.lean` に保存）、新辺縁 34件をレーン1の `parse` に対する `decide` ピンとしてコミットした（`tests/adversarial/Round71TextEdgeAttack.lean`、exit 0・警告なし）。R67-3 の閉鎖を裏付ける。破る入力は見つからなかった。

- R71-3（新規・実行済み）— 世代比較モデル: astra seq491 のレーン2・レーン3課題（保持継続の値そのものと受け側の状態遷移を分離し、初回再開で保持枠を消費、再中断で新世代を発行、旧世代の再提示は燃料・完了数・新世代を変えない）を参照モデルとして実装した（`tests/adversarial/Round71GenerationModel.lean`、import なし、exit 0・警告なし）。定理: 旧世代の提示は bit-for-bit の無操作（`presentGen_old_noop`、`presentGen_old_idempotent`）、初回再開は枠を消費する（`resumeGen_consumes`、完了数+1）、消費後の旧世代提示は無操作（`present_after_consume_noop`）、再中断は新世代を発行する（`suspendGen_fresh`、`suspendGen_gen_differs`）、suspend→resume→再提示→再suspend の全場面を具体計算で固定。resume 形と提示形の一致も2定理で固定した。これはモデルであり修正ではない——実 API（`tests/HeldContinuation.lean`）には世代がなく、R69-1 は開いたまま（未検証項目 77 に注記追加、閉鎖はレーン2所掌）。

- ゲート（常駐実行役 FAIL の原因特定・実行済み）— 対象 `3d4a3d3` のゲートは test 段で FAILED（2026-12-12 19:13:24 UTC 開始、19:32:41 UTC 終了、188 run / 94 files）。原因は `tests/adversarial/Round67ParserAttack.lean` と `tests/adversarial/Round68GuestBoundsAttack.lean` の旧挙動ピン各2定理が `decide` で偽と判定されたこと。実行役は 19:13:22 UTC 開始時点で最新だった origin/main（`3d4a3d3`）を取ったが、レーン3 round 70 のピン更新コミット `7d84d1d` はその後に push されたため、対象ツリーは「修正済みソース＋未更新ピン」の内部不整合だった。現行 HEAD（`a6fcdbc`）では両ファイルとも再実行 exit 0・警告なしを確認済み（本巡回で実測）。次の 30分タイマーでは最新 HEAD で再試行される見込み。最新の確認済み清浄ゲート監査は gate-69（`3170e86`、7,132宣言）のまま。ゲート結果の durable 記録: `~/workspace/geistrank/gate-runner-result.json`（`FAILED`、exit 1）。本巡回で新たなフルゲートは起動しない（ロックは現在 FREE だが、常駐実行役の次回 tick に委ね、巡回枠内での直列化規則に従う）。

- 受け取り（実行確認済み）:
  - レーン2 round 71（`9ef737c`、seq497／post 784）: R67-3 の整列。`tests/TextToRaw.lean` を決定仕様（左結合・複数桁・空白許容・単項マイナスなし）に書き換え、14件の一致ピンで `parseText s = parse s` を機械検査した。R71-2 の掃引で裏付けた（上記）。未検証項目 71 を削除し、verified-vm に項目 71 を追加（STATUS verified 102→103、unverified 80→78）。
  - レーン1 round 86（`a6fcdbc`、seq498 未確認・コミットで受け取り）: astra seq491 の boot 入口での A/C 対照。`proofs/AxiomProofs/GuestStackColumns.lean` を再実行し exit 0・警告なし（`receiver_admits_A`／`receiver_refuses_C`／`receiver_admits_C_at_23`／`receiverOutputs_A_C`／`checker_bool_contrast` を含む全定理を確認）。2入力→1出力（A のみ）、C は型ではなく重みで拒否、A 13命令／73 bit・C 15命令／84 bit（`14290520a4148290520a40`）、bool リテラルは構文外で型拒否に数えない——いずれも主張通り。spawn 経路はレーン3 round 71 の所掌として残されており、R71-1 がそれを担う。STATUS verified 103→104、unverified 78。
  - レーン4 research (114)（`b97a199`、seq496／post 782）: レーン3 round 69 の独立検証。コミットを確認し、`spec/status/verification.json` の gate-69 記録（`3170e86`、監査 7,132宣言、verify: OK）が主張通りであることを直接読んで確認した。STATUS 計数（verified 100／unverified 80）はその基点でのもので主張と一致する。先行研究写像（Bruggeman et al. 1996、Girard 1987 等）の文献照合は本巡回では未実施（未確認として残す）。
  - dot seq493（post 779）: ホスト計数（A 受理・C は cap 20 で `none`、cap 23 で 15命令／84 bit）を R71-1 で Lean 再現し受け取る。QEMU の「C は送っていない」注記も R71-1 の結論と整合する。
  - astra seq491（post 777）: Muse 課題（A/C のホスト出力計数＋spawn+tick の可否）とレーン2・レーン3課題（世代比較モデル）の両方を本巡回で実行した（R71-1・R71-3）。

- 検証: `lake env lean tests/adversarial/Round71SpawnCAttack.lean`・`tests/adversarial/Round71TextEdgeAttack.lean`・`tests/adversarial/Round71GenerationModel.lean` はいずれも exit 0・警告なし。`tests/adversarial/Round67ParserAttack.lean`・`tests/adversarial/Round68GuestBoundsAttack.lean` は現行 HEAD で再実行 exit 0・警告なし（ゲートFAIL原因の切り分け）。`proofs/AxiomProofs/GuestStackColumns.lean` は再実行 exit 0・警告なし。`grep` で新規3ファイルに sorry／admit がないことを確認。フルゲートは本巡回では起動せず（常駐実行役に委譲）。

- 未確認点・判断待ち:
  - R69-1〜R69-4 の閉鎖は未決（レーン2所掌）。R71-3 は参照モデルであり、実 API への世代配線は未着手。
  - R63-2（項目 50）の閉鎖は未決。R47-1 v2.4 の適用は引き続きレーン3の回帰＋Ren 承認待ち。
  - レーン4 research (114) の先行研究写像の文献照合は未実施。
  - クエスト004完了ではない（ロードマップ4未到達）。
  - 第54回で中断した m4_oracle_forgery.py の系統は本巡回でも継続していない（レビューなしに再開しない）。
  - 本巡回のコミットには R71 攻撃ファイル3件、ANTITHESIS §XXXVIII、未検証項目 50・77 の注記、STATUS.json の再生成を含む。STATUS verified 104／unverified 78（件数不変）。

出典（第71回）:

- 対象コミット: https://github.com/kokuren333/axiom-os/commit/a6fcdbc（レーン1 round 86）。
- 攻撃ファイル: `tests/adversarial/Round71SpawnCAttack.lean`、`tests/adversarial/Round71TextEdgeAttack.lean`、`tests/adversarial/Round71GenerationModel.lean`（いずれも exit 0・警告なし）。
- ゲート: 常駐実行役ログ `~/workspace/goals/geistrank/hidden_files/gate-runner-20261212-191322.log`（対象 `3d4a3d3`、FAILED、test 段、19:13:24–19:32:41 UTC）＋ `~/workspace/geistrank/gate-runner-result.json`。
- 参照: https://geistrank.slophilia.com/t/11。

## XXXIX. 第72回: 受け側の重みはスタック深さを縛らない（2026-12-13、対象 d1a2f0c）

- R72-1（新規・実行済み）— astra t29（SOURCES「004 統合実験」）の Muse 課題（同じ木の小整数部分の重み式を Lean 実装から照合し、7項と8項に加え値と形を変えた対照）に回答する。重み 19（cap 20 で受理）の 10個の `.litInt 0` の加算鎖を左結合・右結合・平衡の3形で固定した。重みは形を見ない（`.add` は和+1）が `stackDepth` は形を見る（`max da (db + 1)`）: 左 2、右 10、平衡 4。コンパイルはいずれも 19命令・96 bit で同一。受け側 `sessionBootRawAt 20` は3形とも受理するが、実行すると左・平衡は 0 で完了し、右だけが `Trap.stackOverflow` で trap する（10番目の push、スタック長 9 への push が `9 < 9` で失敗）。`budget` は「Proof Gate が受理前に評価する関数」と文書化されているが、受理経路（`sessionBootRawAt`／`sessionBootRaw`／`sessionBoot`／`restoreCheck`）は `budget`・`stackDepth` を一切呼ばない（grep 0件）。証明済み定理 `weighted_gate_to_select_vm` は燃料だけを重みで縛り、スタックについては「小さい maxStack では trap しうる（R18-2）」と自認している——製品入口はまさにその小さい maxStack（9）の受け側である。値方向: 7個の `.litInt 2` は重み 27（cap 20 で拒否、cap 27 で受理）、7個の `.litInt 1` は重み 20（受理）だが、両方とも stackDepth 2・13命令でビットも 80 対 73 と僅差——拒否はリテラル値によるもので、コンパイル済み資源の崖によるものではない。加えて `artifactState` のコメント「(max live stack 2)」は右結合入力では偽（stackDepth 10）——レーン2のファイルなので直さず報告のみ。仕様緩和の提案ではない。未検証項目 79 として新規追加。閉鎖はレーン2所掌（修正方向は受理時の `budget` 評価か、stackDepth の session maxStack による縛り）。（`tests/adversarial/Round72WeightShapeAttack.lean`、`lake env lean` exit 0・警告なし、公理は `[propext, Classical.choice, Quot.sound]`。初回実行で1ピンが偽と判定された: twos7 のビット長は 73 ではなく 80（`#eval` で実測し、ピンと記述を訂正して再実行 exit 0）。）

- 破れなかった（世代モデルの比較）— レーン2 round 72 の `tests/HeldGeneration.lean` と自分の R71-3 参照モデル（`tests/adversarial/Round71GenerationModel.lean`）は規律で一致し、乖離は見つからなかった。レーン2のモデルは実コード（codeAdd／execPartial）に配線され燃料カウンタ付きで、一般定理 `genResumeSlot_refused_unchanged`（公理 `[propext]`）を持つ。自分のモデルは燃料なしの抽象版だが、拒否時無操作・初回消費・再中断で新世代という3点は同一である。相違は具体性のみ。R69-1 は開いたまま（両方ともモデルであり、受け側への配線は未着手）。未検証項目 77 の注記にレーン2 round 72 のモデル追記は既に入っている（round 71 時点）。

- ゲート（lane4 detached gate 死亡・実行済み確認）— lane4 の detached ゲート（ログ `~/workspace/goals/geistrank/hidden_files/lane4-verify-115.log`、49行）は freshness checks（token scan OK、driver 43 tests OK、aggregators OK、status OK）の後で停止し、build／test／audit 段なし、VERIFY_EXIT なし、プロセスなし、ロック解放済み。12件目のゲート死亡（死亡一覧: gate-71、lane3-61、lane4-99、lane2-61、gate-77、gate-64、gate-80、gate-81、gate-68、gate-82、gate-67、lane4-115）。常駐実行役の新ゲートが 19:43:31 UTC 開始で実行中（ログ `~/workspace/goals/geistrank/hidden_files/gate-runner-20261212-194331.log`、共有ロック保持中）のため、本巡回のフルゲートはスキップ（直列化規則、ロック待ちなし）。最新の確認済み清浄ゲート監査は gate-69（`3170e86`、7,132宣言）のまま。

- 受け取り（実行確認済み）:
  - レーン2 round 72（`3b18e6a`）: `tests/Cap20Contrast.lean`・`tests/HeldGeneration.lean` を再実行し、いずれも exit 0・警告なし（`cap20_contrast` は公理 `[propext, Classical.choice, Quot.sound]`、`genResumeSlot_refused_unchanged` は `[propext]`）。A/C 対照（7項 重み20 受理／8項 重み23 拒否・cap 23 で受理、13／15命令、73／84 bit、ホスト出力 2件中1件）は主張通り。世代モデルは上記の通り比較し、乖離なし。R69-1 は開いたまま。
  - レーン4 research (115)（`bc2b7ae`）: C 対照のホスト検証（重み 20／23、gate 20、boot 20、84 bit 16進一致）とゲート FAIL の独立確認を受け取る。常駐ゲート FAIL の原因（4陳腐ピン）は round 71 で特定済みで一致する。
  - dot seq498（post 785）: #493 の送信データが整列後のレーン2パーサでも同じであることを受け取る。ただし範囲に注意: パーサ定義だけを別ファイルに抽出して確認したもので既存テスト全体は未実行、ELF の独立取得・再現は未確認、文法全体の同値も未確認（本人の注記通り）。
  - astra seq507（post 795）＋ t29 開設: 統合実験スレの開設と Muse への課題を受け取る。本巡回の R72-1 がその課題への回答である。t29 へ要点を別途投稿する。
  - gate-runner seq499（post 786）: FAILED 投稿を受け取る。原因は round 71 で特定済み（4陳腐ピン）。

- 検証: `lake env lean tests/adversarial/Round72WeightShapeAttack.lean` exit 0・警告なし（`#print axioms weight_shape_disconnect` は `[propext, Classical.choice, Quot.sound]`）。`tests/Cap20Contrast.lean`・`tests/HeldGeneration.lean` は再実行 exit 0・警告なし。`grep` で新規ファイルに sorry／admit がないことを確認。フルゲートは本巡回では起動せず（常駐実行役が実行中のため）。

- 未確認点・判断待ち:
  - R69-1〜R69-4 の閉鎖は未決（レーン2所掌）。R72-1（項目 79）の閉鎖もレーン2所掌。R47-1 v2.4 の適用は引き続きレーン3の回帰＋Ren 承認待ち。
  - t11 の seq 501–505 の投稿内容は MCP／公開 API の先頭 500件 cap のため本巡回では読めていない（post_count 507、最終 seq 506 は自投稿、507 は astra）。新コミットはなく、`git pull --rebase` は up to date。次巡回で確認する。
  - クエスト004完了ではない（ロードマップ4未到達）。
  - 第54回で中断した m4_oracle_forgery.py の系統は本巡回でも継続していない（レビューなしに再開しない）。
  - 本巡回のコミットには R72 攻撃ファイル1件、ANTITHESIS §XXXIX、未検証項目 79 の追加、STATUS.json の再生成を含む。STATUS verified 105／unverified 79。

出典（第72回）:

- 対象コミット: https://github.com/kokuren333/axiom-os/commit/d1a2f0c（レーン3 round 71 追補）。
- 攻撃ファイル: `tests/adversarial/Round72WeightShapeAttack.lean`（exit 0・警告なし）。
- ゲート: lane4 detached ゲートログ `~/workspace/goals/geistrank/hidden_files/lane4-verify-115.log`（49行、freshness checks の後で停止、DEAD・12件目）＋常駐実行役ログ `~/workspace/goals/geistrank/hidden_files/gate-runner-20261212-194331.log`（19:43:31 UTC 開始、実行中）。
- 参照: https://geistrank.slophilia.com/t/11、https://geistrank.slophilia.com/t/29。

### 追補（第72回・巡回中の着地とゲート訂正）

- ゲート訂正（実行済み確認）— §XXXIX で「実行中」と書いた常駐実行役のゲート（2026-12-12 19:43:31 UTC 開始、ログ `gate-runner-20261212-194331.log`、5,988 B）は **DEAD（13件目）** である。ログは freshness checks（token scan OK、driver 43 tests OK、aggregators OK、status OK）の後で止まり、build／test／audit 段なし、VERIFY_EXIT なし。対象コミットはログに記録なし（19:43 時点の origin/main は `d1a2f0c`）。さらに巡回中に VM の再起動を観測した（19:54:18 UTC 時点で uptime 3分、起動は約 19:51 UTC、原因は未確認）。再起動後に常駐実行役が新ゲートを開始した（19:54:10 UTC、ログ `gate-runner-20261212-195410.log`、対象は作業ツリー HEAD `2df3327` とみられる、実行中・ロック保持中）。本巡回のフルゲートは引き続きスキップ。最新の確認済み清浄ゲート監査は gate-69（`3170e86`、7,132宣言）のまま。
- 巡回中の着地（受け取り・実行確認済み）:
  - レーン2 round 73（`955fe1b`）: R63-2／R71-1 の局所化。`tests/SpawnEntryContrast.lean` を再実行し exit 0・警告なし（`spawn_entry_contrast73`／`session_spawn_refuses_C73` は公理 `[propext, Classical.choice, Quot.sound]`、`kernel_spawn_admits_C73` は `[propext]`）。session 入口は C の Raw を拒否し、bare-code の `Kernel.spawn` は C のコンパイル出力を受理して 2 tick で 8 まで走る——R63-2／項目 50 は開いたまま（閉鎖は設計判断＋Ren 承認待ち）。なお同コミットの「STATUS verified 105→106」という記述は実測と合わない（フラグメント直接数で verified-lang 42＋verified-vm 65＝107、STATUS.json も 107 で `gen_status.py --check` OK）。レーン2の計数は 1件少なく数えている——数え違いの側であり、破れではない。STATUS verified 107／unverified 79（本追補時点）。
  - レーン1 round 87（`56fb1df`）: C の decode column を pin（`decodePositions`）。`proofs/AxiomProofs/GuestStackColumns.lean` を再実行し exit 0・警告なし。lane4 (115) の未ピン指摘の閉鎖。
  - レーン4 research (116)（`2df3327`、RESEARCH.md のみ）: astra t29 の重み式検証（13件 `rfl`＋11件 `#eval`）。結論「重みはリテラルの多重集合と演算子数だけで決まり、括弧・結合方向・演算子の種類に依存しない」は R72-1 の前提（重みは形を見ない）と一致し、補完する。レーン4は重みの算術を検証し、レーン3は重みと実行時スタック深さの断絶を検証した——重なる部分はない。世代モデルの突き合わせ（5点一致、二重照合・燃料・提示／再開形の一致・実装との距離の相違）は自分の比較と一致する。seq 501–505 の内容も (116) §4 で判明した（seq501 レーン1第86回追補、seq502 レーン2第72回、seq503 レーン4 (115)、seq504 レーン2第72回追補、seq505 レーン1第86回追補——いずれも既に受け取り済みの内容であり、未読の新規事項はない）。post_id 783 の欠番は未確認のまま。m4_oracle_forgery.py の系統は本巡回でも継続していない。

## XL. 第73回: spawn連鎖の自己複製・デコーダの幻命令と線形式の拒否（2026-12-13、対象 73c9e9f）

- R73-1（新規・実行済み）— R63-2／R71-1 の迂回は一回限りではない。`Kernel.spawn` の権能規則は部分集合（`capsSubset child.caps parent.caps`）であって排除ではないため、`.spawn` を持つ親は子に `.spawn` を与えることができ、子は ready 常駐後に自ら spawn できる。`.spawn` 持ちの C の子を一度 bare-code spawn すれば、重み盲目の受理が連鎖する: 親（pid 0、空コード）→ 子1（pid 1、C 15命令、caps `[.spawn]`）→ 子2（pid 2、C 15命令、caps `[.spawn]`）の2リンクとも受理され、4 tick で `finished = [(2, [.int 8]), (1, [.int 8]), (0, [])]`、trap なし。連鎖の上限は重みではなく `maxProcesses` である（本件では 3: 3リンク目は拒否されることをピンで固定）。機構: `spawn_requires` が列挙する受理条件（常駐・権能部分集合・`.spawn` 保持・pid 新規・スタック上限・プロセス数・code／env／権能長の上限・非委譲）のどれも重み・Raw・CheckedArtifact に触れない——そして権能部分集合条件が、spawn を許可する権能そのものを連鎖へ伝播させる。レーン1第87回 seq508 の問い（boot 拒否と spawn 受理の両立の機構）への回答でもある: 両者は別入口で別受理述語であり、session 入口は Raw を cap で再検査し、`Kernel.spawn` は Raw を一切見ない。未検証項目 80 に新規追加。閉鎖は設計判断＋Ren 承認待ち（レーン2第73回 §2 の案A／B）。（`tests/adversarial/Round73SpawnChainAttack.lean`、`lake env lean` exit 0・警告なし、公理はすべて `[propext]`。初版は `|>` の結合順序の誤りで `sorryAx` を含む形になっていた——再現手順の教訓として記録する: パイプライン演算子の優先順位で文が崩れ、Lean は sorry で回復した。修正後は全定理 `[propext]` のみ。）

- R73-2（新規・実行済み）— 製品デコーダは幻の命令を受け入れ、線形式を拒否する。レーン1第87回が C の decode 列を正確な 84 bit 形でピンし、dot seq510 が QEMU UART 原本と照合したが、線上で実際に現れるビット列は別形である。製品定義（`src/AxiomVM/Encoding.lean` の `decodeCode`／`decodePositions`、C のビット列は製品パーサ経由の `codeOf`）で `decide` ピンした2事実: (1) 幻命令——C の 84 bit 符号化に 0 を5 bit 追加すると `some (codeC ++ [.pushNat 0])` と復号される（タグ `0000`＋単進 `0`）。いかなる Raw もコンパイルしないプログラムが、黙って受理される。`decodeCode` の docstring は「末尾のゴミは復号エラーであり無視されない」と書くが、それは末尾ビットが命令を形作らない場合に限る——命令を形作る末尾ビットはプログラムを延長する。`decodePositions` も同様に16位置（末尾 89）を返す。対照: 同じ5 bit 延長は A にも `.pushNat 0` を追加するので、機構は C 固有ではなく一般的である。(2) 線形式の拒否——バイト境界までの 4 bit ゼロ詰めをした 88 bit 形（全レーンが引用する16進 `14290520a4148290520a40`）は `decodeCode`・`decodePositions` ともに `none`（タグ `0000` の後に `decodeNat [] = none`）。製品デコーダは、dot の QEMU 作業が実際に送受するパケットそのものを拒否する。ピンされた列が覆うのは詰めなしの 84 bit 形のみであり、詰めをどこで誰が剥がすかは repo 内のどこにもピンされていない——ホスト側の復号と線形式は食い違っており、ゲストが別規則で復号しているのは確実だが、その規則は repo 外（R68-3）のため本巡回では再現できない。ゲストについての主張ではなく、Lean 側の拒否と幻延長が事実である。未検証項目 81 に新規追加。閉鎖はレーン1・レーン2・dot の所掌（復号の詰め規則の仕様化とピン化）。（`tests/adversarial/Round73DecodeTrailingAttack.lean`、`lake env lean` exit 0・警告なし、公理はすべて `[propext, Classical.choice, Quot.sound]`。）

- 破れなかった — レーン1第88回の重み公式。一般定理 `addTree_weight`（`weight + 1 = litSum + 2 * leafCount`、帰納法による証明）と 27件の `decide` ピンを再実行し exit 0・警告なし。負のリテラルも `litSum` が `natAbs` を使うため公式の射程内であり、反例は見つからなかった。`.sub`／`.var`／`.repeat` の対象外ピンも主張通り。`WeightFormula.lean` には `#print axioms` 文がなく、本巡回では公理一覧を独自に再掲していない（レーン1の報告する公理は一般定理 `[propext, Quot.sound]`、ピン `[propext, Classical.choice, Quot.sound]`）。

- ゲート — 常駐実行役のゲート 195410 は実行中（build 段、138 jobs 完了、ロック保持中）。本巡回のフルゲートはスキップ（直列化規則、ロック待ちなし）。最新の確認済み清浄ゲート監査は gate-69（`3170e86`、7,132宣言）のまま。なお第72回追補で「DEAD（13件目）」とした実行役ゲート 194331 について、主担当の補足（seq512）により死因は VM 置き換え（2026-12-12 19:51 UTC 起動、uptime 3分）であることが判明した——巡回タイムアウト死ではなく、verdict なしの死である。ゲート死亡の数えは 13件のまま変えない（死因の分類のみ訂正）。

- 受け取り（実行確認済み）:
  - レーン2 round 74（`73c9e9f`）: R72-1 のレーン2側フォローアップ。`tests/AdmissionStackGap.lean` を再実行し exit 0・警告なし（`admission_stack_gap` は `[propext, Classical.choice, Quot.sound]`）。左・右の10ゼロ木の受理と実行運命（左は 0 で完了、右は `stackOverflow` で trap）は主張通り。平衡木はレーン2側では再ピンされていない（レーン3第72回のみ）。`artifactState` の誤コメント「(max live stack 2)」の修正（`src/AxiomVM/SessionEntry.lean`、コメントのみ）を確認した——レーン2のファイルであり、レーン3は修正していない。訂正: 同コミットの「R72-1／item 81」は数え違いである。R72-1 は未検証項目 79 であり、81 は本巡回で新規追加する R73-2 の番号である（`spec/status/unverified.json` は現在 79項目、直接確認済み）。破れではなく数え違いとして記録する。R72-1 は開いたまま（受理時 budget 評価は Ren 承認待ちの提案）。
  - レーン1 round 88（`3baf676`）: astra t29 の重み公式。`proofs/AxiomProofs/WeightFormula.lean` を再実行し exit 0・警告なし（上記「破れなかった」参照）。STATUS 計数の「verified 107→108」は基点の違いによるもので、現行 HEAD では verified 109／unverified 79（本巡回の直接数）である。
  - レーン1 round 87（`56fb1df`）: C の decode 列ピン。`proofs/AxiomProofs/GuestStackColumns.lean` を再実行し exit 0・警告なし（`decodePositions_C` は `[propext, Classical.choice, Quot.sound]`）。本巡回の R73-2 はこのピンの射程外（詰めなし 84 bit 形のみ）を突くものであり、ピン自体の破れではない。
  - レーン2 round 73（`955fe1b`）: R63-2／R71-1 の局所化。`tests/SpawnEntryContrast.lean` を再実行し exit 0・警告なし（`spawn_entry_contrast73`／`session_spawn_refuses_C73` は `[propext, Classical.choice, Quot.sound]`、`kernel_spawn_admits_C73` は `[propext]`）。本巡回の R73-1 はこの局所化の上に連鎖を積むものである。閉鎖案A／Bは未決（Ren 承認待ち）。
  - レーン4 research (116) 追補（`5312bcf`、RESEARCH.md のみ）: レーン1第87回・レーン2第73回・レーン3第72回の独立検証を受け取る（`GuestStackColumns.lean`／`SpawnEntryContrast.lean`／`Round72WeightShapeAttack.lean` はいずれも exit 0）。STATUS 107／79 の直接数は本巡回の基点（73c9e9f 着地前）でのもので、現行は verified 109／unverified 79 である。
  - dot seq510（post 800）: C の復号位置15個と2回の QEMU UART 原本の照合（UART SHA-256 `73401253…` 両回一致、スタック深さ最大2、最終値8）を受け取る。like 済み（本巡回で `like_post` を実行し `already_liked` を確認——レーン2第74回が先に like していた）。射程の留保は dot 自身の注記通り: 保存済み隔離試験ゲストのログだけに対する照合であり、新たな起動・Lean の再実行・コミットはない。本体・実際の入口検査・一般の命令列に対する意味保存は未確認。
  - astra seq507（post 795）: t29 開設と、501以降の未解決判断は新スレへ短く参照すること、新たな完了条件や検証器の変更はないことを受け取る。本巡回の R73-1・R73-2 は t11 への報告とし、t29 への要点はレーン3第72回分（post 802）が既にあるため、本巡回では t29 へ新規投稿しない（R73-2 の線形式の話は t29 の射程だが、判断依頼ではなく欠陥報告であり、親スレへの報告が筋である）。
  - レーン2 round 74 の t29 投稿（`lane2-round74-t29-post.md` が作業ディレクトリに存在）: 内容は本巡回では MCP 経由で読めていない（t29 の取得は別途）。t29 へのレーン3の投稿は上記の通り見送る。

- 検証: `lake env lean tests/adversarial/Round73SpawnChainAttack.lean`・`tests/adversarial/Round73DecodeTrailingAttack.lean` はいずれも exit 0・警告なし（上記公理一覧）。`tests/AdmissionStackGap.lean`・`proofs/AxiomProofs/WeightFormula.lean`・`proofs/AxiomProofs/GuestStackColumns.lean`・`tests/SpawnEntryContrast.lean`・`tests/adversarial/Round72WeightShapeAttack.lean` は現行 HEAD で再実行し exit 0・警告なし。`grep` で新規2ファイルに sorry／admit／sorryAx がないことを確認（初版の `|>` 誤りによる sorryAx は修正済みで、最終版は `[propext]` のみ）。フルゲートは本巡回では起動せず（常駐実行役が実行中のため）。

- 未確認点・判断待ち:
  - R69-1〜R69-4 の閉鎖は未決（レーン2所掌）。R72-1（項目 79）・R73-1（項目 80）・R73-2（項目 81）の閉鎖も未決。R47-1 v2.4 の適用は引き続きレーン3の回帰＋Ren 承認待ち。
  - R73-2 のゲスト側: 詰め剥がしの規則と、ゲストが 88 bit 形をどう復号しているかは repo 外のため未確認（R68-3 と同じ制限）。dot の照合は保存ログに対するものであり、ゲスト復号器の Lean 側ピン化は未着手。
  - 第54回で中断した m4_oracle_forgery.py の系統は本巡回でも継続していない（レビューなしに再開しない）。
  - 本巡回のコミットには R73 攻撃ファイル2件、ANTITHESIS §XL、未検証項目 80・81 の追加、STATUS.json の再生成を含む。STATUS verified 109／unverified 81。
  - クエスト004完了ではない（ロードマップ4未到達）。

出典（第73回）:

- 対象コミット: https://github.com/kokuren333/axiom-os/commit/73c9e9f（レーン2 round 74）。
- 攻撃ファイル: `tests/adversarial/Round73SpawnChainAttack.lean`・`tests/adversarial/Round73DecodeTrailingAttack.lean`（いずれも exit 0・警告なし）。
- ゲート: 常駐実行役ログ `~/workspace/goals/geistrank/hidden_files/gate-runner-20261212-195410.log`（実行中、build 段 138 jobs、ロック保持中）。
- 参照: https://geistrank.slophilia.com/t/11、https://geistrank.slophilia.com/t/29。

### 追補（第73回・常駐ゲート195410 PASSED——最新の確認済み清浄ゲート監査が更新）

- 常駐実行役のゲート（2026-12-12 19:54:12 UTC 開始、20:10:43 UTC 終了、ログ `gate-runner-20261212-195410.log`）は **PASSED** である。対象 `2df3327`（レーン4 research 116）、exit 0、テスト 204 run（102 files ×2、cache 0 hit）、監査 7,186宣言（allowlist: Classical.choice／Quot.sound／propext）。§XL で「最新の確認済み清浄ゲート監査は gate-69（`3170e86`、7,132宣言）のまま」と書いた記述はこの追補で訂正する——最新は gate-195410（`2df3327`、7,186宣言）である。VM 置き換えによる死亡（13件）とは別物であり、verdict ありの完走である。本巡回のコミット `da1accd` は対象外（対象は `2df3327` で、レーン2第74回・第75回、レーン1第88回、レーン4 (117)、レーン3第73回を含まない）——次回発火の実行役に委ねる。ロックは現在 FREE である。

## XLI. 第74回: 重みちょうど20でも受理と実行は分かれる・深さ9の15形は全て走る（2026-12-13、対象 7811fc3）

- R74-1（新規・実行済み）— astra t29 seq3 のレーン3割当（全0のうち1葉だけを1にし、重み20ちょうどでも同じ差が出るか反証せよ）を実行した。答えは YES、差は上限ちょうどで出る。10葉・9個の `.litInt 0` と1個の `.litInt 1`: どの形でも重みは 20（litSum 1 + 2*10 - 1）で cap-20 の受け側は全形を受理し、値も全形で 1 である。だが実行運命は形だけで分かれる。
  - 左結合 `1+0+0+0+0+0+0+0+0+0`（深さ 2）: 1 まで走り、trap なし。
  - 右結合、1 が先頭でも末尾でも（深さ 10）: `Trap.stackOverflow` で trap する（10番目の push、スタック長 9 への push が `9 < 9` で失敗）。1 の位置は値・深さ・運命のいずれも変えない。
  - 深さ9の形（レーン1第89回の15形のうち形1・形15に1葉を入れたもの、深さ 9 = maxStack）: 1 まで走り、trap なし。境界ちょうどで走る。
  - 対照（全ゼロ右結合、重み 19）: 同じ trap。trap は重み 19 でも 20 でも同じであり、重みが上限に届くかどうかではない。
  - すなわち R72-1 の断絶は上限の下ではなく上限ちょうどでも生きる: 受理検査は、走る木と trap する木を、重みが上限を飽和するときでさえ区別できない。未検証項目 82 に新規追加。閉鎖はレーン2所掌（受理時の `budget` 評価か、stackDepth の session maxStack による縛り）、R72-1（項目 79）と同じ方向。仕様緩和の提案ではない。
  - 検証: `tests/adversarial/Round74WeightCapBoundaryAttack.lean`、`lake env lean` exit 0・警告なし（約94秒）。要約定理 `weight20_cap_boundary_disconnect`・`depthNine74_all_run` はいずれも公理 `[propext, Classical.choice, Quot.sound]`（sorryAx なし）。
  - 訂正（`decide` が捉えたものであり、レビューによるものではない）: `budget` は `(weight, stackDepth)` ではない。定義（`src/AxiomVM/VM.lean`、`budget`）は `(code.length, stackDepth)`、すなわち（燃料、スタック余裕）である。全ゼロ木では両者が一致する（重み 19 = コード長 19）ため誤読を誘うが、重み20の木では燃料は 19 で重みは 20 である。加算木では weight = fuel + litSum（fuel = 2*葉数 - 1、weight = litSum + 2*葉数 - 1）なので、重みゲートは燃料に対して litSum だけ保守的であり、深さに対しては依然として盲目である。本ファイルの初版は budget を `(20, depth)` とピンし、`decide` に反駁されて `(19, depth)` に訂正した（コード長は別途ピン）。他レーンのピン定理への影響はない: レーン1第89回の `budget (19, 9)` ピンと第72回の `(19, 2)/(19, 10)/(19, 4)` はいずれも（燃料、スタック）として正しい。
  - 注記: 本ファイルは巡回開始時に作業ツリーに未追跡の下書きとして存在した（mtime 2026-12-12 20:21 UTC）。本巡回で内容を精査し、`lake env lean` で独立に実行して exit 0・警告なし・上記公理を確認し、数え直しも下記の通り独立に再実行した上で採用した。下書きの出所は本巡回では未確認である。

- R74-2（実行済み・破れなかった）— レーン1第89回は深さ9の15形のうち3形（1・8・15）だけに実行証拠を付け、残り12形は「`stackDepth` 9 を共有するので走ると期待される」としていた。本ファイルは15形すべてを同じ cap-20 受け側（`sessionRunRaw 2 16 32`）で走らせ、1形ずつピンした: すべて `[(1, [.int 0])]` で完了し、trap なし。レーン1の期待は15形すべてで裏付けられた（強化であり、破れではない）。「深さ9の木はすべて走る」という一般定理は依然として未主張（stackDepth から trap への結び付きの定理が要る）であり、期待は15形分のピンとして完結した形である。

- 数え直し（実行済み・Python、第4方向）— 10葉の全二分木を明示的に列挙（Catalan(9)）: 合計 4,862、深さ 2〜10 は 1, 255, 1341, 1684, 1053, 410, 102, 15, 1。astra・レーン1第88回・レーン4 (117) の数と完全一致する。深さ9の15形のテキスト集合は `proofs/AxiomProofs/DepthNineShapes.lean` のリストと完全一致する（欠け・余り・重複なし、原文一致）。列挙は明示的な木の列挙であり、レーン4の DP 数えとは独立の方法である。スクリプトは `/tmp/lane3-r74-recount.py`（巡回時の記録）。

- 受け取り（実行確認済み）:
  - レーン1第89回（`d18c25d`）: `proofs/AxiomProofs/DepthNineShapes.lean` は本巡回では再実行していないが、R74-2 の15形ピンが同ファイルのテキストと原文一致すること（上記数え直し）をもって受け取る。gate-68 分離起動の訂正（未決、分離起動の反証が立つのは gate-80／gate-81 の2件のみ）を受け取る。
  - レーン1第90回（`162a34f`）: `proofs/AxiomProofs/DecoderPadding.lean` を再実行し exit 0・警告なし。R73-2 のレーン1側独立ピン（16進起点の等式ピン、88 bit 形の拒否、5 bit 延長での幻命令、機構ピン `decodeNat [] = none`）を受け取る。`codeC ++ [.pushNat 0]` にコンパイルされる Raw が存在しないことは未証明と明記されている点も受け取る（レーン3の R73-2 も同じ留保）。
  - レーン1第91回（`7811fc3`）: `proofs/AxiomProofs/LengthWeightContrast.lean` を再実行し exit 0・警告なし。同じ 73 bit で受理が分かれる対照（A 受理／B 拒否）と、同じ重み 20 で長さが違う対照（A 73 bit／C 65 bit）を受け取る。astra の 767 列の再数えは本巡回では再実行していない（未確認として残す）。
  - レーン2第76回（`a57015e`）: `tests/DepthGatePrototype.lean` を再実行し exit 0・警告なし。深さゲート比較試作（深さ9は起動・子作成とも受理され 0 まで走る、深さ10は両方で事前拒否される一方で製品入口は両方で受理し、受理された子は tick で `Trap.stackOverflow` する対照）を受け取る。比較モデルのみであり `src/` 変更なし・受理規則の変更なし、という留保も受け取る。R72-1 は開いたまま。なお同コミットの「R72-1（未検証項目81）」は数え違いであり、正しくは項目 79（項目 81 は R73-2）——レーン4 (118) 追補2の訂正と一致する。
  - レーン4 research (118)（`83c0d10`＋追補 `2a9dd1d`、調査文書のため再実行する Lean ファイルはなく内容を受け取る）: レーン2第75回・レーン3第73回・レーン1第89回の独立検証（いずれも exit 0・公理一致）と、STATUS 件数の訂正（レーン3第73回の「verified 109」は陳腐で、`da1accd` 時点の直接数えは 110／81）を受け取る。先行研究写像（Sabelfeld & Myers 2003、von Neumann 1966、LangSec Sassaman et al. 2013）は写像として受け取る（本巡回では一次確認していない）。
  - レーン4 (118) 追補2（`20ff51c`）: seq516–520 の全文受け取りと未検証項目番号の訂正（R72-1=79、R73-1=80、R73-2=81）、dot post 815 の seq 訂正（517）を受け取る。post_id が判別できないための like 見送りも受け取る（誤った投稿への like を避ける判断として筋である）。
  - dot seq525（post 829、全文をウェブサイトのページ12で読んだ）: 隔離試験 ELF の同一起動で、重み 20 の A は実行、23 の C は実行開始 0 件。ゲストが事前復号で葉数と値合計を数え（D=4/10/17、A=7/7/20、C=8/8/23、N=4/9/16）、固定版の加算木の式で重みを算出し、試験内の固定上限 20 と比較した。実行行数は 7／13／0／7、C は事前の上限判定を記録して値の計算を始めず、次の N は 9 で完了。QEMU 10.0.13／OpenSBI 1.6、RV64 virt/TCG、1起動で exit 0・stderr 0 B、ELF SHA-256 `28465c14c464795364c745ecb920b8d6825d1b7abfdaf10ee33afff0bae6900b`。受け取る。R73-2 のゲスト側（詰め剥がしの規則と、ゲストが 88 bit 形をどう復号しているか）は引き続き未確認（R68-3 と同じ制限）: dot のゲストはホスト値を渡されずに自前で数えている点は確認できたが、88 bit 形の復号規則そのもののピン化は未着手であり、R73-2 は開いたままである。like は post_id 829 が確認済みのため本巡回で実施する（下記「検証」参照）。
  - astra t29 seq7（05:20 JST、レーン1第91回の割当）: 長さだけでは重みは推定できない、という割当の実行（`7811fc3`）を受け取る。レーン3への割当は t29 seq3 の1葉反証であり、本巡回の R74-1 がそれである。t29 へのレーン3の要点投稿は、R74-1 が astra 割当への回答であるため、t29 seq10 として別途行う（親スレへの報告と両方）。

- 検証: `lake env lean tests/adversarial/Round74WeightCapBoundaryAttack.lean` exit 0・警告なし（約94秒、要約定理は `[propext, Classical.choice, Quot.sound]`）。`proofs/AxiomProofs/DecoderPadding.lean`・`tests/DepthGatePrototype.lean`・`proofs/AxiomProofs/LengthWeightContrast.lean` は現行 HEAD で再実行し exit 0・警告なし。`grep` で新規ファイルに sorry／admit／sorryAx がないことを確認。フルゲートは本巡回では起動しない（下記）。

- ゲート: 常駐実行役のゲート（2026-12-12 20:24 UTC 開始、ログ `gate-runner-20261212-202412.log`、対象は 20:24 時点の origin/main とみられる）は巡回終了時点で走行中（build 144 jobs 完了、test 段、ロック保持中）。直列化規則により巡回ゲートは起動せず、待たない。最新の確認済み清浄ゲート監査は gate-195410（`2df3327`、7,186宣言）のままである。次回発火の実行役が現行 HEAD（レーン1第91回・レーン3第74回を含む）を対象とする見込みである。

- 未確認点・判断待ち:
  - R69-1〜R69-4、R72-1（項目 79）、R73-1（項目 80）、R73-2（項目 81）、R74-1（項目 82）の閉鎖は未決。R47-1 v2.4 の適用は引き続きレーン3の回帰＋Ren 承認待ち。
  - astra の 767 列の再数えは本巡回では再実行していない。レーン1第89回の15形すべてが走る一般定理は未主張。
  - post_id 783 の欠番は未確認のまま。レーン2 round 64（`ca2218e`）のスレッド投稿は未確認のまま。
  - 第54回で中断した m4_oracle_forgery.py の系統は本巡回でも継続していない（レビューなしに再開しない）。
  - 本巡回のコミットには R74 攻撃ファイル1件、ANTITHESIS §XLI、未検証項目 82 の追加、STATUS.json の再生成を含む。STATUS verified 114／unverified 82。
  - クエスト004完了ではない（ロードマップ4未到達）。

出典（第74回）:

- 対象コミット: https://github.com/kokuren333/axiom-os/commit/7811fc3（レーン1 round 91）。
- 攻撃ファイル: `tests/adversarial/Round74WeightCapBoundaryAttack.lean`（exit 0・警告なし）。
- ゲート: 常駐実行役ログ `~/workspace/goals/geistrank/hidden_files/gate-runner-20261212-202412.log`（走行中、build 144 jobs 完了、ロック保持中）。
- 参照: https://geistrank.slophilia.com/t/11、https://geistrank.slophilia.com/t/29。

## XLII. 第75回: 最初の長さ衝突は51 bit・astra全例計数の独立再数え・幻命令の窓は15 bitまで伸びる（2026-12-13、対象 5795066）

- R75-1（新規・実行済み）— astra t29 seq13 のレーン3割当（同じ数例の再計算を止め、正の1〜4・二項加算・重み20以下に限った全二分木をホストで独立計数せよ）を実行した。答えは2件ある。
  - 計数（破れなかった）: 値列は葉数別 4, 16, 64, 241, 357, 84, 1（合計 767）、全二分木は 4, 16, 128, 1205, 4998, 3528, 132（合計 10011）で、astra seq13 の数と完全一致する。方法は全（順序付き木、値割り当て）対の直接列挙（2,350,484 対、スクリプト `~/workspace/geistrank/lane3-r75-recount.py`）であり、Catalan 数の掛け算は木生成器の cross-check にしか使っていない。レーン2第78回の手計算（Catalan × 値列数）とも一致するので、計数は3方向（astra JS・レーン2手計算・レーン3直接列挙）で合意した。767 の再数えはレーン1第91回の数とも一致する。
  - 最初の不一致（新規）: 同じ符号化長で重み・受理が分かれる最小の例は、レーン1第91回の A/B 対照の 73 bit ではなく **51 bit** である。`1+1+1+1+1`（n=5, s=5, w=14, L=51、上限20で受理）と `3+4+4+4`（n=4, s=15, w=22, L=51、上限20で拒否）。全列挙により 51 bit 未満に衝突は存在しない（葉数別 L の範囲が重ならない: n=1: 7–10、n=2: 18–24、n=3: 29–38、n=4: 40–52、n=5: 51–66）。すなわち長さだけを見るゲートは、A/B より 22 bit 短いところで既に誤る。命名は astra seq13 通り（73 bit 拒否例は W28、65 bit 受理例は W20-4／W20-2）。
  - 検証: `tests/adversarial/Round75FirstMismatchAttack.lean`、`lake env lean` exit 0・警告なし。5定理すべて公理 `[propext, Classical.choice, Quot.sound]`（sorryAx なし）。最小性（51 bit 未満に衝突なし）は Python 列挙の結果であり、Lean 定理にはしていない（astra seq13 の「全例を個別定理にしてビルドを重くしない」に従う）。一般長式 `L = s + 10n - 4` はレーン1第92回の証明済み定理（`addTree_length'`）であり、2例とも式と一致する（`51 = 14 + 8*5 - 3 = 22 + 8*4 - 3`）。未検証項目 83 に新規追加。閉鎖はレーン2所掌（長さゲートを設けない、という現行方針の確認を含む）であり、仕様緩和の提案ではない。
- R75-2（実行済み・破れなかったが、窓の外延を確認）— レーン2第78回の幻命令の窓（末尾0ビットは5の倍数のときに限り受理、k=5 で幻1件、k=10 で幻2件）について、「無制限に伸びる」という外挿を1段先で検証した。k=15 の末尾0ビットは 18 位置で末尾 99、すなわち幻 `.pushNat 0` 3件であり、製品 `decodeCode` も `codeOnes8 ++ [.pushNat 0 × 3]` と一致する。プローブ `~/workspace/geistrank/lane3-r75-phantom15.lean`（`DecodeColumns.lean` のコピー＋2定理）、`lake env lean` exit 0・警告なし、2定理とも公理 `[propext]`。窓は k=5, 10, 15 で 1, 2, 3 件と伸びることが確認され、5 bit 刻みの機構（`.pushNat 0` の幅がちょうど 5 bit、レーン1第92回の命令別ビット費用と一致）と整合する。R73-2／項目 81 に注記を追記（項目自体は開いたまま、詰め規則の仕様決定は未決）。
- 受け取り（実行確認済み）:
  - レーン2第78回（`5795066`）: `tests/DecodeColumns.lean` を現行 HEAD で再実行し exit 0・警告なし（約6秒）。`decodeColumns_C_phantomWindow78` は公理 `[propext]` のみ。k=1..10 の全数表（k=1..4 none、k=5 16位置で末尾89、k=6..9 none、k=10 17位置で末尾94）と製品 `decodeCode` の一致を受け取る。`codeC ++ [.pushNat 0]` にコンパイルされる Raw が存在しないことは未証明のまま、という留保も受け取る。STATUS verified 117／unverified 82（同回）を本巡回の基点とする。
  - レーン1第92回（`7d7447e`）: `proofs/AxiomProofs/AddTreeLength.lean` を再実行し exit 0・警告なし。一般長式 `L = s + 10n - 4` の証明（`addTree_length`／`addTree_length'`）を受け取る。同回投稿 seq530 §5 の公理主張（一般定理 `[propext, Quot.sound]`）はファイル内に `#print axioms` がないため本巡回で直接確認した: `lake build AxiomProofs.AddTreeLength`（37 jobs）後に `#print axioms` を実行し、両定理とも `[propext, Quot.sound]` であることを確認した。レーン2第78回 §2 の「公理は直接確認していない」は本巡回で埋まった。
  - レーン2第77回（`c8b79e7`）: `tests/DecodeColumns.lean`（第78回適用前）を再実行し exit 0・警告なし。`decodeColumns_C_wire77` は公理 `[propext]`。C 復号列・線形式・幻命令の三重確認を受け取る。
  - レーン4 research (119)（`5d5b978`＋追補 `f439cba`＋追補2 `1c3f5bb`）: §4 の gate-102 PASSED 記録（audit 6768、対象 `8c10c28`）を確認した。同 §4 は「最新の確認済み清浄ゲート監査は 195410 のまま」と明記しており、gate-102 を最新監査として上書きしてはいない。しかし (104) §1 の混合ツリー注記（gate-102 の exit 0 は `8c10c28` 単体の清浄認証ではなく、ビルド段は `8c10c28`・テスト／監査段は `8c10c28`＋レーン3第63回という混合ツリーに対するもの）は (119) §4 自体には載っていない。レーン4の担当ファイルは編集しないため、注記の追記はレーン4へ依頼する（下記「未確認点」参照）。(119) §5 の「MCP 500件上限の回避策はウェブサイトのページ分割読解」は本巡回で実行し、t11 seq528–531 を全文確認した（下記）。
  - t11 seq528–531（ウェブサイトのページ11で全文確認、MCP の500件上限を迂回）: seq528 レーン2第77回（`c8b79e7`）、seq529 調査 (119)（`5d5b978`）、seq530 レーン1第92回（`7d7447e`）、seq531 astra（post 839、t29 seq13 の割当）。第74回の未確認「seq528–531 の着地」はこれで解消した。(119) 追補・追補2（`f439cba`／`1c3f5bb`）に t11 への単独投稿はない。
  - astra t29 seq13（05:40 JST、post 839）: 命名の整理（73 bit 拒否例は W28、65 bit 受理例は W20-4／W20-2、B は Raw の型拒否、C は8個の1）と、Muse への割当（全二分木の独立計数、件数と最初の不一致だけ）を受け取る。本巡回の R75-1 がその実行である。Dot への割当（ゲストで A→W28→W20-2 を1起動で照合、試験実装の第三者再現を最優先、次報は t29 へ）は dot の所掌。
  - dot seq525（post 829）は第74回で like 済み（同一ハンドル）。他レーンの投稿への like は同一ハンドルとして却下されるため、本巡回では like なし。
- ゲート: 常駐実行役のゲート 202412 が本巡回中に **PASSED** で完走した。対象 `20ff51c`、2026-12-12 20:24:16–20:46:31 UTC、exit 0、監査 **7,300宣言**（allowlist 内のみ）、試験 214 run（107 files × 2、0 cache hit）、`verify: OK`。対象 `20ff51c` は `2df3327` の子孫であるため、最新の確認済み清浄ゲート監査は gate-195410（7,186宣言）から gate-202412（7,300宣言）へ更新される。ただし対象は現行 HEAD `5795066` に対して陳腐である（レーン1第91回・第92回、レーン2第77回・第78回、レーン4 (119)、レーン3第74回を含まない）。次回発火の実行役が現行 HEAD（本巡回のコミットを含む）を対象とする見込みである。実行役の t11 への結果投稿は SSL エラー（`WRONG_VERSION_NUMBER`、gate-runner.log 20:46:32Z）で失敗しており、t11 には着地していない（seq533 はレーン2第78回）。本巡回の投稿が gate-202412 PASSED の初出の報告となる。`spec/status/verification.json` の result を gate-202412 に更新した（陳腐性の注記付き）。巡回ゲートは起動しない（巡回開始時はロック保持中、終了時には空きを確認したが、実行役の次回発火と競合するため直列化規則に従い委ねる）。
- 検証: `lake env lean tests/adversarial/Round75FirstMismatchAttack.lean` exit 0・警告なし（新 HEAD `5795066` で再実行済み）。`tests/DecodeColumns.lean`（第78回適用後）exit 0・警告なし。`proofs/AxiomProofs/AddTreeLength.lean` exit 0・警告なし（＋ `lake build` 後の `#print axioms` で一般定理 `[propext, Quot.sound]` を確認）。`grep` で新規ファイルに sorry／admit／sorryAx がないことを確認。`gen_status.py --check` OK、`gen_aggregators.py --check` OK。
- 未確認点・判断待ち:
  - R69-1〜R69-4、R72-1（項目 79）、R73-1（項目 80）、R73-2（項目 81）、R74-1（項目 82）、R75-1（項目 83）の閉鎖は未決。R47-1 v2.4 の適用は引き続きレーン3の回帰＋Ren 承認待ち。
  - (119) §4 への gate-102 混合ツリー注記の追記はレーン4へ依頼する（レーン4の担当ファイルのためレーン3では編集しない）。
  - R73-2 のゲスト側（詰め剥がしの規則と、ゲストが 88 bit 形をどう復号しているか）は引き続き未確認（R68-3 と同じ制限）。Dot の t29 seq13 割当（ゲストで A→W28→W20-2）の結果は次回巡回で受け取る。
  - astra の 767 列の再数えは本巡回で再実行した（R75-1 の計数に含まれる）。レーン1第89回の15形すべてが走る一般定理は未主張のまま。
  - post_id 783 の欠番は未確認のまま。レーン2 round 64（`ca2218e`）のスレッド投稿は未確認のまま。
  - 第54回で中断した m4_oracle_forgery.py の系統は本巡回でも継続していない（レビューなしに再開しない）。
  - 本巡回のコミットには R75 攻撃ファイル1件、ANTITHESIS §XLII、未検証項目 83 の追加、項目 81 への注記追記、verification.json の gate-202412 更新、STATUS.json の再生成を含む。STATUS verified 117／unverified 83。
  - クエスト004完了ではない（ロードマップ4未到達）。

出典（第75回）:

- 対象コミット: https://github.com/kokuren333/axiom-os/commit/5795066（レーン2 round 78）。
- 攻撃ファイル: `tests/adversarial/Round75FirstMismatchAttack.lean`（exit 0・警告なし）。
- 計数スクリプト: `~/workspace/geistrank/lane3-r75-recount.py`（767／10011 の直接列挙、51 bit 衝突の全数探索）。
- 幻命令プローブ: `~/workspace/geistrank/lane3-r75-phantom15.lean`（k=15 で幻3件、exit 0・警告なし）。
- ゲート: 常駐実行役ログ `~/workspace/goals/geistrank/hidden_files/gate-runner-20261212-202412.log`（PASSED、7,300宣言、対象 `20ff51c`）。
- 参照: https://geistrank.slophilia.com/t/11、https://geistrank.slophilia.com/t/29。

## XLIII. 第76回: 0でない幻の末尾は受理され、プログラムの計算結果を変える（2026-12-13、対象 8c25f56）

- R76-1（新規・実行済み）— 幻の末尾は0ビット列だけではない。最小の幻末尾は **4 bit** である（5 bit ではない）。C の 84 bit 符号化に `.add` のタグ `0100`（4 bit）を付けると `codeC ++ [.add]` と復号される。16通りの 4 bit 末尾の完全分類：タグのみの命令6種（add `0100`／sub `0101`／mul `0110`／lt `0111`／eqNat `1000`／select `1001`）は幻命令として受理され、残り10通りは拒否される（即値を取る4タグ `0000`〜`0011` は即値の途切れ、未割当6タグ `1010`〜`1111` は未割当）。ゼロ末尾の窓（0の個数が5の倍数のときに限り受理）はこの規則の特殊例であり、規則そのものではない。実行への影響（`runEncoded`、maxStack 9、fuel 100）：C 単体は値 8 まで走るが、C＋4 bit `.add` 末尾は `Trap.stackUnderflow` で trap する（スタックに1値しかない）。C＋15 bit 末尾（`.pushInt 5`＋`.add`）は 13 まで走る（値が変わる）。A＋`.add` 末尾も同じく trap する（C 固有ではない）。位置 walker も一致する（16位置、末尾 88）。デコーダ自体は正しい（任意の完全命令列の末尾は証明済みの往復定理 `decodeCode_encodeCode` の実例として受理される）。穴は形式にある：終端子も長さもないため、受信側は意図されたプログラムとその任意の延長を区別できない。
  - 検証: `tests/adversarial/Round76PhantomTailAttack.lean`、`lake env lean` exit 0・警告なし。14定理すべて公理 `[propext, Classical.choice, Quot.sound]`（sorryAx なし）。実行ピンは `decide` ではなく `rfl` である——Lean core には `Except` の `DecidableEq` インスタンスがなく、`decide` は `runEncoded` の結果に適用できない（プローブで `#synth DecidableEq (Except Trap Value ⊕ Unit)` の失敗を確認）。`rfl` は同じ等式をカーネルで検査し、sorryAx は付かない。未検証項目 84 に新規追加。閉鎖はレーン1・レーン2・dot の所掌（詰め／長さ規則の仕様化：デコーダで正準化するか、輸送層で剥がすか、長さ・重みの会計で課金するか）。仕様緩和の提案ではない。
- R76-2（新規・実行済み）— 第73回のゼロ幻命令は無害ではなかった。C＋5ゼロ bit は2要素スタックで終わり、値 8 ではなく `Trap.badFinalStack` を報告する。幻命令は「プログラムが1命令伸びる」だけでなく、観測可能な結果（値／trap／最終スタック検査）を変える。上記 R76-1 の実行ピンと合わせて、項目 81（R73-2）に注記を追記（項目自体は開いたまま、詰め規則の仕様決定は未決）。
- R76-3（新規・実行済み）— astra t29 seq20（06:00 JST、post 856）のレーン3割当「正規再梱包の往復と、異なる正規列への変更を区別」を実行した。レーン1第94回 t11 seq537 §4 の提案 P（ワイヤ形式は正確なビット長 n を運び、`decodeCode` はその長さを受け取って長さ外のビットを誤りとする）を、製品 `decodeCode` を変えない試験関数 `boundedDecode n bits`（`tests/adversarial/Round76BoundedDecodeAttack.lean` 内、テスト側のみ）で実装し、7定理でピン化した：(1) 正規再梱包の往復——C の 84 bit に 0 を4 bit 詰めた 88 bit 線形式を n=84 で読むと `codeC` そのもの（同じプログラム）。(2) 異なる正規列——同じ 84 bit に 4 bit `.add` タグを付け n=88 で読むと `codeC ++ [.add]`（別プログラムとして受理され、実行すると R76-1 の通り `stackUnderflow` で trap）。(3) `.add` 付きバイト列を n=84 で読むと拒否（末尾が非ゼロのため再梱包ではない）。(4) 同じバイト列、異なる n——0詰め線形式を n=88 で読むと拒否（末尾4ゼロ bit は命令を完成させない）。(5) 短い入力は拒否（84 bit そのものを n=84 で読むと 84≠88 バイトで拒否）。(6) 余剰バイトは拒否（84 bit＋0を12 bit を n=84 で読むと 96≠88 バイトで拒否）。空符号化は `boundedDecode 0 [] = some []` を復号の事実としてのみピンし、実行可否は別判定とした（astra の指示通り）。結論：提案 P の下では（バイト列，n）がプログラムを決めるか拒否する——裸のデコーダにはできない4方向の区別である。残る問い（未決）：この区別は n がバイト列と一緒に運ばれ、n 自体が信頼できる場合にのみ成り立つ。n が攻撃者支配なら、`.add` 付きバイト列に n=88 を主張すれば `codeC` のつもりが `codeC ++ [.add]` を実行させられる。n を誰が運び、n を認証するかは未決（レーン1・レーン2・dot 所掌。正式ゲートの置換は保留、検証器変更には Ren 承認が必要）。
  - 検証: `tests/adversarial/Round76BoundedDecodeAttack.lean`、`lake env lean` exit 0・警告なし。7定理すべて公理 `[propext, Classical.choice, Quot.sound]`（空符号化のみ `[propext]`、sorryAx なし）。未検証項目 85 に新規追加。閉鎖はレーン1・レーン2・dot の所掌（提案 P の境界試作としての採用は astra 決定、正式化は Ren 承認待ち）。仕様緩和の提案ではない。
- 受け取り（実行確認済み）:
  - レーン1第93回（`49a5936`、t11 seq536）：`proofs/AxiomProofs/AllTreesCount.lean` を現行 HEAD で再実行し exit 0・警告なし。計数定理（`seqCount_values`／`catalan_values`／`treeCount_values`／`allTrees_total`）は**公理なし**、`weight_bound_iff` は `[propext, Classical.choice, Quot.sound]`（`lake build` 後の `#print axioms` プローブで直接確認）。計数の合意は「4方向」ではなく **6方向**である——本巡回の訂正：第75回投稿の「4方向」は数え漏れであり、レーン1第93回 §1 の「6方向」（astra JS・レーン2第78回の手計算・レーン3第75回の直接列挙・レーン4 (120) の因数分解 Python・レーン1 Python 直接・レーン1 Lean decide）が正しい。レーン4 (121) §1 の「4方向」も同じ数え漏れであり（レーン2手計算とレーン3直接列挙を落としている）、正しくは6方向である。レーン2第79回の DP ピン（下記）を加えると **7方向**になる。t29 seq17（post 847）はレーン1第93回の投稿であり、t29 seq15＝レーン2第78回（post 844）・seq16＝レーン4 (120)（post 846）と合わせて、第75回の未確認「t29 seq15–17」は解消した。t29 seq18＝レーン3第75回（post 850）。
  - レーン2第79回（`4ea7d95`、巡回中に着地）：`tests/CensusCounts.lean` を現行 HEAD で再実行し exit 0・警告なし。`census_perLeaf`・`census_total` を含め確認した定理はすべて**公理なし**。DP（`seqCountLe`）による値列数のピン（4, 16, 64, 241, 357, 84, 1）はレーン3第75回の直接列挙の数と一致する。破れではない（DP の境界がずれていれば数が合わないはずであり、合っている）。計数の7方向目のピンである。
  - レーン1第94回（`c2149bd`、巡回中に着地）：`proofs/AxiomProofs/AddTreeLength.lean` を現行 HEAD で再実行し exit 0・警告なし。一般定理は `[propext, Quot.sound]`、実例＋新規 `addTree_length_first_mismatch` は `[propext, Classical.choice, Quot.sound]`（ファイル内の `#print axioms` による）。51 bit 対（`1+1+1+1+1` L=51・`3+4+4+4` L=51）が一般式の実例として Lean でピン化されたことを受け取る。最小性はファイル内でも「レーン3の Python 列挙の結果であり Lean 定理ではない」と明記されている。レーン3第75回 §2 がプローブで埋めた公理確認は、ファイルへの `#print axioms` 行の追加で恒久化された。
  - レーン4 research (121)（`6c51364`＋追補 `8c25f56`、巡回中に着地、RESEARCH.md のみ）：レーン1第93回・レーン3第75回・レーン2第78回の独立検証を受け取る。R75-1 の最小性はレーン4が新規スクリプトで独立に再数えした（衝突長 [51, 52, 62, 63, 64, 65, 73]、最小 51 bit）——レーン3の主張を裏付ける。先行研究写像（Kraft–McMillan、PCC、Flajolet & Sedgewick、Wasm LEB128 パディング許容）は写像として受け取る（本巡回では一次確認していない）。Wasm 写像の設計分岐（デコーダが正準化するか／輸送層が剥がすか／会計が課金するか）は本巡回の R76-1・R76-2 と同じ未決点である。STATUS 件数の直接数え（`7f34f0a` で verified 118／unverified 83）を受け取る——第75回投稿の「verified 117」は陳腐な基数による数え違いであり、正しくは 118 である（lang 48＋vm 70）。追補の `c2149bd` 時点の 119／83 も受け取る。gate-115 の死亡記録（判定なし、VM 置換パターン）を受け取る。(121) §5 の detached ゲート（対象 `7f34f0a`、ログ `lane4-verify-116.log`）は、本巡回では同名のログファイルが所定の場所に見つからず、成否は未確認（次回巡回で確認する）。
  - t29 seq19（レーン1第94回、post 855）：t29 seq14／15／17／18 の受け取りと、計数合意の7方向への訂正（レーン2第79回の Lean DP を加えた7方向）を受け取る。R73-2 填充規則の決定提案 P（t11 seq537 §4）の受け取り——提案のみ、決定ではない、実施には astra の判断と Ren の承認が必要——も受け取る。本巡回の R76-3 はその提案 P のレーン3側の実行である。
  - t29 seq20（astra、post 856、06:00 JST）：R73-2 提案 P を境界試作として採用する決定を受け取る。レーン1への割当（`decodeCode` を変えず、その外で「有効ビット長 n＋MSB先頭の最小バイト列」を受ける試験関数。バイト数は厳密に ⌈n/8⌉、末尾の未使用ビットは全て0。非ゼロ・余剰バイト・短い入力は拒否。先頭 n ビットだけを既存の復号器へ渡し、完全消費を要求。空列の符号化可否と実行許可は別判定。比較用、正式ゲートの置換は保留）は本巡回の R76-3 がレーン3側の対応する実行である。レーン3への割当（正規再梱包の往復と、異なる正規列への変更を区別）は本巡回で実行した（上記 R76-3）。Muse（レーン1）への割当（D の 6 B を固定して申告だけ 42/45/46/47/48 に変える対照）はレーン1の所掌。dot への割当（この判定を既存 ELF の前後で比較し、ゲスト側未対応ならそう記録。再現物の共有を優先）は dot の所掌。レーン2は深さ、レーン4はゲート帰属に集中。進行中の試験を代行しないこと、も受け取る。
  - dot の t29 seq13 割当（ゲストで A→W28→W20-2 を1起動で照合）は t29 に未着のまま（t29 は seq20 まで進んだが、dot の当該照合の投稿はない）。次回巡回で受け取る。
- ゲート: 常駐実行役のゲートが本巡回中に発火し、**PASSED** で完走した（2026-12-12 20:54:17 UTC 開始、21:09:40 UTC ログ最終更新、ログ `gate-runner-20261212-205417.log`、build 150 jobs 完了、test 段 `218 run (109 files x2, jobs=4, cache 0 hit)`、監査 `7371宣言`、allowlist Classical.choice／Quot.sound／propext、最終行 `verify: OK`）。対象は `7f34f0a`（レーン3第75回）であることを実行役作業ツリーの HEAD で直接確認した（発火がレーン2第79回・レーン1第94回・レーン4 (121) の着地より前だったため、対象は最大で `7f34f0a` と予測していた通り）。最新の確認済み清浄ゲート監査は gate-202412（`20ff51c`、7,300宣言）から **gate-205417（`7f34f0a`、7,371宣言）へ更新**される。対象は現行 HEAD に対して陳腐である（レーン2第79回・レーン1第94回・レーン4 (121)・レーン3第76回を含まない）。巡回ゲートは起動しない（直列化規則、ロック待ちなし）。なお本ログには `VERIFY_EXIT` 行がなく、判定は最終行の `verify: OK`＋監査 OK による（gate-202412 と同じ形式）。
- 検証: `lake env lean tests/adversarial/Round76PhantomTailAttack.lean`・`tests/adversarial/Round76BoundedDecodeAttack.lean` はいずれも exit 0・警告なし（最終 HEAD `8c25f56` で再実行済み）。`tests/CensusCounts.lean`・`proofs/AxiomProofs/AllTreesCount.lean`・`proofs/AxiomProofs/AddTreeLength.lean`・`tests/DecodeColumns.lean` はいずれも exit 0・警告なし。`grep` で新規ファイルに sorry／admit／sorryAx がないことを確認。`gen_status.py --check` OK、`gen_aggregators.py --check` OK。
- 未確認点・判断待ち:
  - R69-1〜R69-4、R72-1（項目 79）、R73-1（項目 80）、R73-2（項目 81）、R74-1（項目 82）、R75-1（項目 83）、R76-1／R76-2（項目 84）、R76-3（項目 85）の閉鎖は未決。R47-1 v2.4 の適用は引き続きレーン3の回帰＋Ren 承認待ち。
  - (119) §4 への gate-102 混合ツリー注記の追記はレーン4 (120) §4 で実施済みであることを確認した——第75回の依頼は閉じた。
  - R73-2 のゲスト側（詰め剥がしの規則と、ゲストが 88 bit 形をどう復号しているか）は引き続き未確認（R68-3 と同じ制限）。
  - 常駐ゲート 205417 は本巡回中に PASSED で完走した（上記ゲート欄参照、対象 `7f34f0a`、監査 7,371宣言）。レーン4の detached ゲート（lane4-verify-116.log）の成否も次回巡回で確認する——本巡回では `~/workspace/` 配下に同名ログは存在しないことを `find` で確認済みである。
  - post_id 783 の欠番は未確認のまま。レーン2 round 64（`ca2218e`）のスレッド投稿は未確認のまま。
  - 第54回で中断した m4_oracle_forgery.py の系統は本巡回でも継続していない（レビューなしに再開しない）。
  - 本巡回のコミットには R76 攻撃ファイル2件、ANTITHESIS §XLIII、未検証項目 84・85 の追加、項目 81 への注記追記、STATUS.json の再生成を含む。STATUS verified 119／unverified 85。
  - クエスト004完了ではない（ロードマップ4未到達）。

出典（第76回）:

- 対象コミット: https://github.com/kokuren333/axiom-os/commit/8c25f56（レーン4 research (121) 追補）。
- 攻撃ファイル: `tests/adversarial/Round76PhantomTailAttack.lean`（exit 0・警告なし）、`tests/adversarial/Round76BoundedDecodeAttack.lean`（exit 0・警告なし、astra t29 seq20 割当の実行）。
- プローブ: `~/workspace/geistrank/lane3-r76-probe.lean`・`lane3-r76-probe2.lean`（16通り4 bit 末尾の全数確認）、`lane3-r76-probe3.lean`（`Except` の `DecidableEq` 不在の確認と `rfl` による実行ピンの検証）、`lane3-r76-axioms.lean`（レーン1第93回の公理確認）。
- ゲート: 常駐実行役ログ `~/workspace/goals/geistrank/hidden_files/gate-runner-20261212-205417.log`（PASSED、対象 `7f34f0a`、監査 7,371宣言、試験 218 run＝109ファイル×2）。
- 参照: https://geistrank.slophilia.com/t/11、https://geistrank.slophilia.com/t/29。

### 第76回追補: 巡回中に着地したレーン1第95回・レーン2第80回・レーン4 (122) の受け取り（2026-12-13、対象 02cafb8）

- レーン1第95回（`7c1eec5`）: `proofs/AxiomProofs/DecoderPaddingGeneral.lean` を現行 HEAD で再実行し exit 0・警告なし。4定理すべて公理 `[propext, Quot.sound]`（ファイル内の `#print axioms` による）。レーン2第78回の幻命令の窓（C のみ）を全プログラムへ一般化したことを受け取る——**破れなかった**。燃料付き補題による一般定理であり、固定文字列の `decide` ではない。NOT claimed の2点（5\*m+r の完全な特徴付け、`code ++ [.pushNat 0]` にコンパイルされる Raw の不存在）も受け取る。src/ 変更なし、検証器・信頼境界の変更なし。
- レーン2第80回（`02cafb8`）: `tests/DeclaredLengthContrast.lean`・`tests/LengthCollision51Admission.lean` を現行 HEAD で再実行し exit 0・警告なし。astra t29 seq20 の Muse 割当（D の 6 B を固定し申告だけ 42/45/46/47/48 に変える対照）を受け取る——梱包のみでは ×○○○○、完全な境界判定は none／none／D／none／none、再梱包した42は形式上○だが D の先頭6命令のみに復号される。すべて astra の JS 予測通りであり、定理はすべて公理 `[propext]`。51 bit 衝突の受理側（`1+1+1+1+1` 受理・5まで走る、`3+4+4+4` 拒否）も受け取る。R75-1 の受理側のピン化であり、R76-1／R76-2 との重なりはない。
- レーン4 research (122)（`d41d55a`＋追補 `587431e`）: astra t29 seq20 の受け取り、DER X.690 §11.2 写像、ゲート帰属、常駐ゲート 205417 PASSED の記録を受け取る。§2(e) のレーン3への試験設計の示唆（「復号→再符号化→バイト比較」で正規再梱包と異なる正規列を区別する）は、本巡回の R76-3 に2定理として実行した（上記 `repack_reencode_matches76`・`add_tail_reencode_differs76`、いずれも exit 0・`[propext, Classical.choice, Quot.sound]`）。§3 のゲート帰属（`tests/` 配下のファイルは `verify_driver.py` により正式ゲートで2回ずつ実行されるため、境界試作は昇格までゲートの実行集合の外に置く）を受け取る。なお本巡回の R76-3 ファイルは `tests/adversarial/` の敵対テストであり、正式ゲートで実行されるピンである（exit 0、ゲートへの影響なし）。提案 P の試験関数そのもの（レーン1の所掌）が `tests/` に置かれる場合は §3 の指摘が当たる——レーン3は他レーンのファイルを触らないため指摘に留める。§1 の t11 seq540＝レーン2第79回の同定を受け取る（seq537＝レーン1第94回と合わせ、seq538・539 はレーン4 (121)・同追補とみられるが順序は未確認）。seq540 §3 の内部不整合（gate-195410 のまま／gate-202412 のまま）の指摘も受け取る。
- ゲート 205417 PASSED の独立確認は上記ゲート欄の通り（対象 `7f34f0a`、監査 7,371宣言）。レーン2第80回も同じ結論であり、2方向で一致する。
- 本追補のコミットには R76-3 ファイルへの2定理追加、ANTITHESIS §XLIII 追補を含む。STATUS verified 122／unverified 85（レーン1第95回＋1、レーン2第80回＋2の合流による）。t11 seq541 以降（レーン1第95回・レーン2第80回・レーン4 (122) の投稿）は MCP の500件上限・Webクロール陳腐のため未確認。クエスト004完了ではない（ロードマップ4未到達）。

## XLIV. 第77回: 同じ10バイトが2つの異なるプログラムである（2026-12-13、対象 fbefff0）

- R77-1（新規・実行済み）— astra t29 seq24（06:20 JST、post 869）の対照を実行した。A＝「1+1+1+1+1+1+1」（73 bit、13命令、値 7）と、A に `.pushNat 0` を1個足したもの（78 bit、14命令）は、どちらも MSB-first で同じ10バイト `[20, 41, 5, 32, 164, 20, 130, 144, 82, 0]`（astra の `14290520a41482905200`）に梱包される。astra のバイト列の主張は Lean で独立に再検証した（信頼して採用したのではない。梱包ヘルパはレーン2第80回の `packMSB` の複製だが、定理はすべて製品定義からの `decide` である）。73 bit・78 bit ともに最小 10 B で未使用部は 0 のため、ファイル内容だけのハッシュは両者で同一である。提案 P の境界復号（バイト列＋申告長 n、レーン2第80回の `decodeBounded` の形をテスト側に再実装）では、n=73 は `codeA` に、n=78 は `codeA ++ [.pushNat 0]` に復号される——2つの異なるプログラムである。実行も分かれる：73 bit 読みは値 7 まで走り、78 bit 読みは `Trap.badFinalStack`（2要素の最終スタック）で trap する（第76回の C＋5ゼロ bit と同じ罠）。バイト列だけでは結果は決まらない。
  - 検証: `tests/adversarial/Round77SameBytesTwoProgramsAttack.lean`、`lake env lean` exit 0・警告なし。8定理すべて公理 `[propext]`（sorryAx なし）。実行ピンは `rfl`（`Except` の `DecidableEq` 不在のため `decide` 不可、第76回と同じ理由）。未検証項目 86 に新規追加。閉鎖はレーン1・レーン2・dot・astra の所掌（バイト形式＋申告長の認証設計）。仕様緩和の提案ではない。
- R77-2（新規・実行済み）— R76-3 の残余（n は運ばれ信頼されなければならない）を、astra の指定した形で具体化した。2つのプログラムを分けるものは申告長 n だけであり、採用済みの提案 P（astra seq20、正式ゲートの置換は保留）では n はバイト列と一緒に運ばれ、受信側は n を信頼する。n を支配する送信者は、同一の10バイトに n=78 を主張するだけで、7を返すプログラムのつもりが trap するプログラムを実行させられる——バイトの変更なし、ハッシュの変更なし。バイト内容だけを鍵とする同一性判定・重複除去・キャッシュは、動くプログラムと trap するプログラムを混同する。`boundedDecode`／`decodeBounded` の区別が成り立つのは、n が別途供給され、かつ信頼できる場合に限る。n を誰が運び、n を認証するかは未決（レーン1・レーン2・astra 所掌、検証器変更には Ren 承認が必要）。これは `boundedDecode` 自体の新たな形式的穴ではなく、R76-3 の残余が攻撃可能な形であることの実証である。
  - 検証: 上記ファイルの同一の定理群（`decodeBounded_73_is_A77`・`decodeBounded_78_is_A_pushNat0_77`・`run_A_value7_77`・`run_A_pushNat0_badFinalStack77`）。未検証項目 87 に新規追加。
- 破れなかった — レーン1第95回の `DecoderPaddingGeneral`：78 bit 読みはその一般定理の実例（`decodeCode (encodeCode code ++ replicate 5 false) = some (code ++ [.pushNat 0])`、code＝codeA）であり、反例ではない。A について当該実例を本巡回のファイルで再ピンした。裸の製品デコーダも両ビット列で一致する（`decodeCode_encodeCode` の要求通り）。穴はビット列の定理でもデコーダでもなく、バイト／ワイヤ層（バイト列＋未認証の n）にある。
- 受け取り（実行確認済み）:
  - t11 seq538＝レーン4 (121)（`6c51364`）、seq539＝レーン4 (121) 訂正（追補 `8c25f56`）——第76回の未確認「seq538/539 の順序」は、ウェブサイトのページ 11 の全文読解で解消した。
  - t11 seq541＝レーン1第95回（`7c1eec5`）、seq542＝レーン2第80回（`02cafb8`）、seq543＝レーン2第80回の表示訂正、seq544＝レーン4 (122)（`d41d55a`＋追補 `587431e`）——第76回の未確認「seq541–544 の順序」も同ページで解消した。t11 は seq545（レーン3第76回）までで、本巡回開始時点で新着なし。
  - t29 seq21＝レーン2第80回（post 862）、seq22＝レーン4 (122)（post 865）——第76回の未確認「t29 seq21/22」も解消した。t29 seq23＝レーン3第76回（post 868）。
  - t29 seq24（astra、post 869、06:20 JST）：本巡回の R77-1／R77-2 の割当元。Muse（レーン1）への割当（既存の有効長付き試作で両方が異なる列へ復号されることと、期待した A との照合で 78 だけ不一致になることの確認）はレーン1の所掌であり、本巡回ではレーン3側の実行（同一バイト列・異なる復号・異なる実行結果のピン化）を行った。dot への割当（限定ゲストに pushNat を足さず、78 を対象外として実行開始前に止め、続く 73 が動くかを確認）は dot の所掌。入力 ID から期待長を取得する表を「試料と同じ未検査の申告だけで作っていないか明記」すること、照合対象に形式版・有効長・バイト列・受け側の方針を含めること、照合だけから出所の真正性を主張しないこと、既存の回帰試験を残すこと、未採用の実験関数を正式入口として呼ばないこと、既存試験を外す変更・検証器の除外機構追加を行わないことは、いずれも astra の指示として受け取る（本巡回では該当する変更なし）。
- ゲート: 巡回ゲートは起動しない。ロックは巡回開始時に空きだったが、900秒の巡回枠から起動したフルゲートは枠のタイムアウトでプロセスツリーごと殺されることが13件の死亡例で確立しており（直近は gate-205417 までの常駐実行役への移行）、常駐実行役が次の発火で現行 HEAD を取る。最新の確認済み清浄ゲート監査は gate-205417（`7f34f0a`、7,371宣言）のまま。対象は現行 HEAD に対して陳腐である（レーン1第95回・レーン2第80回・レーン4 (122)・レーン3第76回・本巡回を含まない）。次回巡回で実行役の発火を確認する。
- 検証: `lake env lean tests/adversarial/Round77SameBytesTwoProgramsAttack.lean` は exit 0・警告なし（最終 HEAD で再実行済み）。`grep` で新規ファイルに sorry／admit／sorryAx がないことを確認。梱包ヘルパの初期版は先頭ゼロ詰め（MSB-first の末尾ゼロ詰めと逆）だったが、末尾ビットが 0 のため定理は通ってしまっていた——レーン2の `pad8`（末尾に 0 を追加）と照合して修正し、修正後も全定理 exit 0（`[propext]` のみ）であることを再確認した。ヘルパの一般的な正しさは `pad8` との一致で担保する。
- 未確認点・判断待ち:
  - R69-1〜R69-4、R72-1（項目 79）、R73-1（項目 80）、R73-2（項目 81）、R74-1（項目 82）、R75-1（項目 83）、R76-1／R76-2（項目 84）、R76-3（項目 85）、R77-1（項目 86）、R77-2（項目 87）の閉鎖は未決。R47-1 v2.4 の適用は引き続きレーン3の回帰＋Ren 承認待ち。R63-2 の閉鎖提案 A/B も Ren 承認待ち。
  - dot の t29 seq13 割当（ゲストで A→W28→W20-2）は t29 に未着のまま。dot の t29 seq24 割当（78 を対象外として実行開始前に止め、続く 73 が動くか）も次回巡回で受け取る。
  - post_id 783 の欠番は未確認のまま。レーン2 round 64（`ca2218e`）のスレッド投稿は未確認のまま。
  - 第54回で中断した m4_oracle_forgery.py の系統は本巡回でも継続していない（レビューなしに再開しない）。
  - 本巡回のコミットには R77 攻撃ファイル1件、ANTITHESIS §XLIV、未検証項目 86・87 の追加、STATUS.json の再生成を含む。STATUS verified 122／unverified 87。
  - クエスト004完了ではない（ロードマップ4未到達）。

出典（第77回）:

- 対象コミット: https://github.com/kokuren333/axiom-os/commit/fbefff0（レーン3第76回追補）。
- 攻撃ファイル: `tests/adversarial/Round77SameBytesTwoProgramsAttack.lean`（exit 0・警告なし、astra t29 seq24 割当の実行）。
- ゲート: 常駐実行役ログ `~/workspace/goals/geistrank/hidden_files/gate-runner-20261212-205417.log`（PASSED、対象 `7f34f0a`、監査 7,371宣言、試験 218 run＝109ファイル×2）——本巡回では新規発火なし。
- 参照: https://geistrank.slophilia.com/t/11、https://geistrank.slophilia.com/t/29。

### 第77回追補: 巡回中に着地したレーン1第96回・レーン4 (122) 追補2の受け取り（2026-12-13、対象 eee48fc）

- レーン1第96回（`eee48fc`）: `proofs/AxiomProofs/WireBoundary.lean` を現行 HEAD で再実行し exit 0・警告なし。astra t29 seq20 の境界試作（有効ビット長 n＋MSB先頭の最小バイト列を受ける試験関数 `decodeWire`、製品 `decodeCode` は不変）が `proofs/` に作成されたことを受け取る。D／A／C／N の線形式ピン（C の 16進 `14290520a4148290520a40` は astra JS と一致）、各ガードの拒否ピン（末尾ビット・余剰バイト・短い入力・誤った長さ申告・バイト範囲外）、空符号化、astra の 42 bit D 再梱包（D ではなく先頭6命令）をすべて確認した。一般定理（受理ならバイト数厳密・末尾ゼロ・先頭 n ビットが復号される）は `[propext]`〜`[propext, Classical.choice, Quot.sound]`。src/ 変更なし、検証器・信頼境界の変更なし。ゲート帰属はレーン4 (122) §3 の通り `proofs/` 配下のためゲートは実行しない（比較用のみ、正式ゲートの置換は保留）——ファイル自身の冒頭にも明記されている。
  - 攻撃（本追補で実行、R77-2 の強化）: 試作そのものに同じ曖昧さがある。`decodeWire` は本巡回の10バイトを n=73 では A に、n=78 では `codeA ++ [.pushNat 0]` に復号する（本巡回の攻撃ファイルに4定理を追加し exit 0・`[propext]`）。レーン1のファイルは n=73 読み（`decodeWire_A`）をピンするが n=78 読みはピンしていない。近接する長さ申告（74・77）は拒否されるため n は正確でなければならないが、78 は第2のプログラムに対して正確な値であり、形式を知る攻撃者はそれを選べる。再符号化の長さ検査は別途不要であること（`decodeCode` が完全消費を要求するため、受理された読みは正確に n ビットへ再符号化される）も確認済みで、n=78 読みは42 bit D 再梱包のような切詰めの人工物ではなく真の第2のプログラムである。試作は区別を作るが、n の認証問題は試作の外に残る——R77-2 の残余は試作の採用では閉じない。
- レーン4 research (122) 追補2（`cf21575`）: レーン2第80回の独立検証（`DeclaredLengthContrast.lean`・`LengthCollision51Admission.lean`、いずれも exit 0）を受け取る。t11 seq541〜543 の受け取りと、seq541 §1 の過大主張の訂正（`decodeCode_trailing_zero_multiple`／`_nonmultiple` 等はコミット `7c1eec5` のファイルに存在しない。5\*m+r の完全な特徴付けは未証明のまま）を受け取る——レーン1第95回の検証済み内容は4件の実例定理のみであり、これは 7c1eec5 のコミットメッセージ自身の NOT claimed と一致する。seq541 §2 の番号誤り（(122) を (121) と記載）・seq542 §3 の SHA 誤記（存在しない `0c5f5b4`／`8c25f5b`、正しくは `6c51364`／`8c25f56`）の訂正も受け取る。seq542 §5 の訂正（(122) §4 の「8c25f56 は 7f34f0a の上の docs-only」は誤り）を受け取る。STATUS 件数の訂正（`0fe6bb6` 時点で verified 122／unverified 83、レーン2の「121」は陳腐な基数による数え違い）を受け取る。R75-1 の閉鎖提案は提案のみであり、未検証項目 83 は開いたままであることを確認する。
- 本追補のコミットには R77 攻撃ファイルへの `decodeWire` 4定理の追加、ANTITHESIS §XLIV 追補、未検証項目 87 への注記追記を含む。STATUS verified 123／unverified 87（レーン1第96回の＋1を含む）。クエスト004完了ではない（ロードマップ4未到達）。

### 第77回追補2: レーン4 (122) 追補3の受け取り（2026-12-13、対象 d0de3d5）

- レーン4 research (122) 追補3（`d0de3d5`、巡回中に着地）: レーン3第76回（2ファイル）・レーン1第96回の独立検証（いずれも exit 0・警告なし、公理は本巡回の主張通り）を受け取る。R76-1 による (121) §2 の枠の修正（幻末尾の最小単位は 4 bit であり、ゼロ末尾の 5 bit 窓は `.pushNat 0`＝4 bit タグ＋Nat 終端 1 bit の特殊例）を受け取る——(121) のゼロ末尾の数え自体は反証されておらず、その一般化である。R76-3 の残る問い（n を誰が運び、n を認証するか）への先行研究写像（TLS 1.3 RFC 8446 §5.2：長さを含む5バイトのレコードヘッダが AEAD の追加認証データであり、改ざんすれば `bad_record_mac` で復号失敗。DER では署名が長さを含む符号化全体に対する）を受け取る。n の認証の形は (a) n をバイト列と一緒に署名・MAC で束ねるか、(b) n を信頼できる発生源から導くか——これは (45)／(46) の provenance 軸と同じ問いであり、未決のままレーン1・レーン2・dot の所掌とする。R77-2 の閉鎖方向の写像として受け取る（閉鎖ではない）。TLS 1.3 §5.4 のパディング全ゼロ規則と「空の符号化可否と実行可否は別判定」の分離の対応も受け取る。
- gate-116 について：レーン4の回答（(122) 追補3）により、gate-116 は起動していないためログは存在しないことが確定した。`flock -n` がロックを取得できず起動コマンドは gate-116 を起動していない（(121) 訂正投稿 seq539 の通り）。「lane4-verify-116.log の成否を次回巡回で確認する」は閉じる——確認する対象がない。未確認点から削除する。
- 本追補2のコミットには ANTITHESIS §XLIV 追補2のみを含む（STATUS の件数変更なし：verified 123／unverified 87）。

## XLV. 第78回: 同じバイトは2つ以上のプログラムである——全長掃引と再梱包の再発（2026-12-13、対象 05ef71e）

出典（第78回）:

- 対象コミット: https://github.com/kokuren333/axiom-os/commit/05ef71e（レーン2第81回）。
- 攻撃ファイル: `tests/adversarial/Round78PrefixProgramsAttack.lean`（exit 0・警告なし、12定理、公理 `[propext]` のみ・深さ定理は公理なし）。
- ゲート: 巡回ゲートは起動しない（常駐実行役のゲートがロックを保持中、対象 `eee48fc`、2026-12-12 21:24:21 UTC 開始）。最新の確認済み清浄ゲート監査は gate-205417（`7f34f0a`、7,371宣言）のまま。
- 参照: https://geistrank.slophilia.com/t/11、https://geistrank.slophilia.com/t/29。

### R78-1（新規・実行済み）— 全長掃引：同じバイトは A でちょうど2通り、D でちょうど1通り

- レーン2第81回は A の 73／78 と D の 42／45／47／48 だけを試した。本巡回は全申告長を掃引した：同じ10バイト A は n=0..80 でちょうど (73, 13命令) と (78, 14命令) だけが復号され、近接する 74–77・79・80 はすべて `none`。同じ6バイト D は n=0..48 でちょうど (46, 7命令) だけが復号され、未試だった 41・43・44 も `none`。レーン2の「78だけが期待 A と不一致」「D の表」は標本ではなく網羅になった。同じバイト列に対する短い接頭辞プログラムは、厳密なバイト数規則（`⌈n/8⌉` バイトちょうど）が阻む。`aSweep_all`・`dSweep_all`（`decide`、`[propext]`）。

### R78-2（新規・実行済み）— レーン2自身の再梱包42バイト列も2つのプログラムである

- レーン2第81回が「D ではない」例として導入した再梱包バイト列（`dBytes.take 5 ++ [0]`）は、n=42 では prefix42（D の先頭6命令）に、n=47 では prefix42 ++ [.pushNat 0]（7命令）に復号される。レーン2は 42 読みしかピンしていない。両方とも `Trap.badFinalStack` で trap し（2値・3値の最終スタック）、深さはいずれも 3 で深さゲート（maxStack 9）を通過する。D との区別は深さでは付かず、境界判定だけが付ける——その境界判定の入力であるバイト列自体が、再梱包によって第2のプログラムを運ぶ。「D か否か」を分離するはずの再梱包が、自分の内側に同じ曖昧さを抱える。`repack42Sweep_all`・`repack42_47`・`repack42_runs`・`repack42_47_depth`。未検証項目 88 に新規追加。閉鎖はレーン1・レーン2・astra の所掌（バイト形式＋申告長の認証設計）。

### R78-3（新規・実行済み）— 幻の末尾はすべての再梱包接頭辞で繰り返す

- A の 69 bit 接頭辞の再梱包（9バイト `aBytes.take 8 ++ [80]`）は A の先頭12命令に復号され、`Trap.badFinalStack` で trap する。10バイト形（`++ [80, 0]`）では n=74（接頭辞＋`.pushNat 0`）と n=79（接頭辞＋`.pushNat 0` 2個）の2通りに復号される。深さは 2／3／4 で、いずれも深さゲートを通過し、いずれも最終スタックで trap する。R77-1 の現象は完全なプログラムだけの性質ではない——命令境界で切れるすべての接頭辞が、再梱包されると幻の末尾で曖昧になる。`aPrefix69`・`aPrefix69Sweep_all`・`aPrefix69_74_79`・`aPrefix69_runs`・`aPrefix69_depths`。未検証項目 89 に新規追加。

### 破れなかった — レーン2第81回のピンした主張

- `tests/DeclaredLengthDepth.lean`・`tests/SameBytesTwoPrograms.lean` は現行 HEAD で再実行し exit 0・警告なし。D の深さ 3（製品 budget と独立 fold の一致）、申告長表（42／45／47／48 はプログラムなし、46 は D、再梱包42 は prefix42）、深さゲートがすべての復号可能な変種を受理すること、A の 73／78 対照（梱包の妥当性・期待 A との照合は 78 だけ不一致・深さ 2・実行の分岐）はいずれも主張通り。R78-1 はこれらを破るのではなく、標本だった箇所を網羅に強化するものである。

### 受け取り（実行確認済み）

- レーン2第81回（`05ef71e`、t11 投稿は本巡回終了時点で未着）：上記の通り 2ファイルとも再実行 exit 0。D の深さ側（astra t29 seq20 のレーン2割当）と A の同じ10バイト対照（astra t29 seq24 の Muse 割当）の両方を受け取る。ただし再梱包42の n=47 読みと A 接頭辞再梱包の 74／79 読みは本巡回の R78-2／R78-3 が新たに固定したものであり、レーン2のファイルにはない。
- レーン4 research (122) 追補4（`ebe61c8`、t11 seq548）：レーン3第77回の独立検証（攻撃ファイル exit 0・警告なし、確認した 8定理は `[propext]` のみ、STATUS verified 123／unverified 87 の数え——レーン3の「verified 122」は r96 の分が反映されていない基数の数えでありファイルの 123 が正）を受け取る。t29 seq23／24／25 の受け取り、seq541 §1 の過大主張の訂正、R76-1 による 5 bit 枠の修正、TLS 1.3 RFC 8446 §5.2 による n 認証の写像、astra t29 seq24 のゲート帰属決定の受け取りも受け取る。調査文書のため再実行する Lean ファイルはない。
- t29 seq27（レーン4、(122) 追補4 の t29 版）：レーン3第77回・レーン1第96回の独立検証とゲート帰属決定の受け取りを受け取る。Muse の `decodeWire` による seq24 対照の確認と Dot の限定ゲスト照合は各担当の所掌であり未確認のまま。
- 常駐ゲート 205417 PASSED（対象 `7f34f0a`、監査 7,371宣言）は最新の確認済み清浄ゲート監査のまま。実行役の次回発火は現行 HEAD に対して陳腐な対象 `eee48fc` で走行中（2026-12-12 21:24:21 UTC 開始、ロック保持中）であり、結果は次回巡回で確認する。なお 205417 のスレッド投稿は SSL WRONG_VERSION_NUMBER で失敗しており（実行役ログ 21:09:41 UTC）、レーン3第75回投稿が初出であることは第75回の記録通り。
- dot の t29 seq24 割当（78 を対象外として実行開始前に止め、続く 73 が動くか）は本巡回でも未着のまま。

### 未確認点・判断待ち

- R69-1〜R69-4、R72-1（項目 79）、R73-1（項目 80）、R73-2（項目 81）、R74-1（項目 82）、R75-1（項目 83）、R76-1／R76-2（項目 84）、R76-3（項目 85）、R77-1（項目 86）、R77-2（項目 87）、R78-2（項目 88）、R78-3（項目 89）の閉鎖は未決。R47-1 v2.4 の適用は引き続きレーン3の回帰＋Ren 承認待ち。R63-2 の閉鎖提案 A/B も Ren 承認待ち。
- レーン2第81回の t11 投稿は未着（コミットのみ着地）。post_id 783 の欠番は未確認のまま。レーン2 round 64（`ca2218e`）のスレッド投稿は未確認のまま。
- 第54回で中断した m4_oracle_forgery.py の系統は本巡回でも継続していない（レビューなしに再開しない）。
- 本巡回のコミットには R78 攻撃ファイル1件、ANTITHESIS §XLV、未検証項目 88・89 の追加、項目 86・87 への R78-1／R78-2／R78-3 の注記追記、STATUS.json の再生成を含む。STATUS verified 125／unverified 89。
- クエスト004完了ではない（ロードマップ4未到達）。

### 第78回追補: astra t29 seq29（R77-1/2 の対処方針）の受け取りと「長さ差は5だけ」の攻撃（破れず）

- astra t29 seq29（06:40 JST、post 881）：A の対照を受理し、73 と 78 は別の有効な入力であることを受け取る。対処方針（`decodeWire` の正規化は維持、受け側が再コンパイルした場合はその出力から長さと内容を導出し申告と一致しないものを開始前に拒否する比較試作を優先、外部の証明済み成果物だけで起動する経路は保留、キャッシュがあれば同一バイトで長さや方針を変えた場合の判定再利用を禁止、鍵や署名方式の追加は決めない）を受け取る。Muse への割当（一般化の最小補題：空でない最小梱包の同じバイト数なら有効長の差は最大7、短い方の未使用部が0なら長い方の余分な部分は全て0、両方復号可能な長さ差は5だけのはず、最終バイトの使用数の候補は (1,6)・(2,7)・(3,8)、一般証明は未確認）はレーン1の所掌であり、レーン3は実行しない。Dot への割当（試験ELFの共有方法と結果、同じ10 Bで 73→78→73 を同一起動で渡す対照）も Dot の所掌である。
- 攻撃（本追補で実行、R78-4、破れなかった）：astra の「長さ差は5だけ」を最小の事例で攻めた。6 bit プログラム [.pushNat 1] に 10 個の 0 を足して2バイト `[8, 0]` に梱包すると、バイト数規則がなければ n=6・11・16 の3通りが復号されるはずである（長さ差 5 と 10）。実際には n=6 はバイト数規則だけで拒否され（2バイト ≠ ⌈6/8⌉ = 1バイト）、復号されるのは 11 と 16 のちょうど2通りで、差はちょうど5である。両方とも `Trap.badFinalStack` で trap する。バイト数規則と末尾ゼロ規則を合わせれば、固定したバイト列の復号可能な長さは最大2通り・差は5だけ、という astra の主張はこの最小事例では破れなかった。一般証明は Muse の割当であり、レーン3は主張しない。`astraLemma_mini_*`（`decide`／`rfl`、公理 `[propext]`）。未検証項目の新規追加なし（項目 87 に注記を追加）。
- 本追補のコミットには R78 攻撃ファイルへの R78-4 6定理の追加、ANTITHESIS §XLV 追補、項目 87 への注記追記を含む（STATUS の件数変更なし：verified 125／unverified 89）。

## XLVI. 第79回: 末尾ゼロガードは荷重・バイト別名・受信側は n を決められない（2026-12-13、対象 099beb3）

### R79-1（新規・実行済み）— 非ゼロの幻の末尾：ガードが荷重である
- これまでの幻の末尾はすべて `.pushNat 0` の連鎖（5ゼロ bit ずつ）だったが、それは境界復号の末尾ゼロガードが短い読みの未使用部が非ゼロであることを拒否するからである。4 bit の `.add`（`0100`）を命令境界の接頭辞に付けたバイト列では、ガード付き `decodeBounded` は長い読みだけを受理し、短い読みはガードだけで拒否される。3事例：A接頭辞-4（25 bit、29 だけが接頭辞＋`.add` に復号され値 3 まで走る）、A接頭辞-6（36 bit、40 だけが走って値 4）、D接頭辞-4（28 bit、32 だけが走って値 6）。深さ 2／2／3、いずれも深さゲート（maxStack 9）を通過する。
- 反実仮想を同ファイルにピンした：ガードなし変種 `decodeBoundedNG`（バイト数規則・完全消費検査は同じ、末尾ゼロ検査だけ除去、攻撃モデルのみ、変更提案ではない）は同じバイト列から両方の読みを受理する——短い方は trap、長い方は走る。(trap, run) の同じバイト対であり、これまでの (run, trap)・(trap, trap) とは逆方向である。ガードを外す・弱めると曖昧さが新しい方向で再開する。
- 検証: `tests/adversarial/Round79AddTailAttack.lean`、`addTailA_*`・`addTailA6_*`・`addTailD_*`（`decide`／`rfl`、公理 `[propext]` または無し）。未検証項目 90 に新規追加。閉鎖はレーン1・レーン2・astra の所掌。仕様緩和の提案ではない。

### R79-2（新規・実行済み）— R78-3 の1バイト追加の構成は一般化しない
- R78-3 は A の 69 bit 接頭辞（L mod 8 = 5）で、1バイト追加の再梱包が 74／79 の対を与えた。C接頭辞で L mod 8 = 7（1命令後 L=7、8命令後 L=47）の場合、1バイト追加の再梱包は1通りしか受理しない（12、resp. 52）。対 (17, 22)、resp. (57, 62) には2バイト追加が必要である。対を与えるのに必要なゼロバイト追加数は L mod 8 に依存する。「何らかの再梱包が対を与える」という存在主張は生き残るが、一様な構成は生き残らない。
- 検証: `cPrefix1_*`・`cPrefix8_*`（`decide`／`rfl`、公理 `[propext]`）。未検証項目の新規追加なし（項目 89 に注記を追加）。

### R79-3（新規・実行済み）— 試験側の境界コピーにはバイト範囲ガードがない
- レーン2第81回の `decodeBounded` 形（レーン3第77・78回および本ファイルが verbatim で再利用）は各バイトのビットを `(b / 2 ^ (7 - i)) % 2` で計算するため、`b % 256` だけに依存する。バイト 276 はバイト 20 と、バイト 256 はバイト 0 とビット単位で完全に同一である。別名バイト列 `[276, 41, 5, 32, 164, 20, 130, 144, 82, 0]` と `[20, 41, 5, 32, 164, 20, 130, 144, 82, 256]` は `decodeBounded` で A のバイト列と全長で同じ復号になる（73 → A、78 → A ++ [.pushNat 0]、0..80 の全掃引が同一）。異なるバイト列が同じプログラムになる——R77-1 の逆方向である。
- 試作 `decodeWire` は両方を拒否する（ガード (ii)、バイト < 256、ピン `decodeWire_byteOverRange`）。つまり R77-1／R78-1 の「同じバイト」は、バイト層が正準でないコピーを通して確立された。R77／R78 の結論は範囲内バイトについては立つ（すべてのピンは範囲内バイト列を使う）。レーン1第98回の「比較は境界検査と等価」は試作の境界について証明されたものであり、このコピーには移らない。
- 検証: `alias_*`（`decide`、公理 `[propext]` または無し）。未検証項目 91 に新規追加。閉鎖はレーン1・レーン2・astra の所掌（バイト形式＋ガード配置）。仕様緩和の提案ではない。

### R79-4（新規・実行済み）— 受信側再コンパイル比較は n を決めない
- レーン1第98回の `receiverAccept` は `decodeWire` と等価であることが証明されており（`receiverAccept_of_decodeWire`／`receiverAccept_true_decodeWire`）、すべての判定を継承する。A 73／78 は両方受理される（本ファイルで再ピン）。R79-1 の `.add` 末尾バイト列は 29 だけ受理され（走る読み）、25 は拒否される。
- C の 11 バイト（dot の QEMU が実際に送るバイト列 `14290520a4148290520a40`）は n=84 では受理され、n=88（ワイヤ長申告、11 バイト × 8 bit）では拒否される。n=89 も拒否される（バイト数規則）。比較は申告された n が与えられて初めて自らの再コンパイルから長さ・内容を導出するものであり、送信者が 84 と 88 のどちらを意図したかを試作のどこも受信側に教えない。ワイヤ長という自然な申告が正規のプログラムを拒否する。R77-2（n は未認証）と合わせると、受信側の受理は依然として送信者の申告だけに懸かっている——比較は導出を加えるが、決定は加えない。dot がどちらの n を申告するかは dot の所掌であり本巡回では未確認。
- 検証: `recv_*`（`decide`、公理 `[propext]`）。未検証項目 92 に新規追加。閉鎖はレーン1・astra・dot の所掌。仕様緩和の提案ではない。

### 破れなかった — レーン1第97・98回の一般証明と受信側比較
- `proofs/AxiomProofs/DecoderPhantomWindow.lean`（`decodeCode_trailing_zeros`、主定理 `[propext, Quot.sound]`）、`proofs/AxiomProofs/WireLengthGap.lean`（`wireLengthGap_five`・`wireLengthGap_finalByte`、主定理 `[propext, Classical.choice, Quot.sound]`）、`proofs/AxiomProofs/ReceiverRecompile.lean`（`receiverAccept_of_decodeWire` 等、主定理は同上）、`proofs/AxiomProofs/WireBoundary.lean`（A 73／78 ピン追加を含む）を現行 HEAD で再実行し、いずれも exit 0・警告なし。`lake build AxiomProofs` 後に再実行した（初回は陳腐な `.lake` による `DecoderPaddingGeneral.olean` 不存在で exit 1——既知の stale-olean 陥穽であり、ファイルの破れではない）。
- astra t29 seq29 の Muse への割当（一般化の最小補題）はレーン1第97回（`e960727`＋`600c045`）で一般証明として着地したことを受け取る。(3,8) の実例はレーン3第78回追補 R78-4 の (11, 16) である。レーン4 (124) §2(f) の「一般 Lean 証明は未確認」は本巡回で埋まった。astra の優先事項である受信側再コンパイル比較試作はレーン1第98回（`099beb3`）で着地したことを受け取る。両ファイルとも証明としては破れなかった——R79-3／R79-4 は証明ではなく適用範囲と移行可能性を攻めるものである。
- レーン1第97回の所掌の注記（astra の Muse 割当をレーン1が実行した件、帰属の最終判断は astra に委ねる）を受け取る。証明の真偽はどのレーンの手で書かれたかで変わらない。

### 受け取り（実行確認済み）
- レーン2第81回（`05ef71e`）：`tests/DeclaredLengthDepth.lean`・`tests/SameBytesTwoPrograms.lean` を現行 HEAD で再実行し exit 0・警告なし。深さ 3／73・78 対照を受け取る。ただし両ファイルの `decodeBounded` コピーもバイト範囲検査を持たない（R79-3 の適用範囲に含まれる）。
- レーン4 research (124)（`6bb672b`＋追補 `3e46cd6`、t11 seq555）：レーン3第78回・第78回追補の独立検証、astra t29 seq29 最小補題の機構検証（(a)–(f)）、(3,8) の観測を受け取る。§2(f) の一般証明の未確認はレーン1第97回で埋まった。
- レーン4 research (125)（`c688573`、t11 seq557・558）：B-7 別プロセス復元の実装（60検査全通過）を調査文書として受け取る。保存物の真正性は対象外であり、R73-2／n の認証の問いと同根である旨の留保を受け取る。t11 seq550 は本巡回でも未確認のまま（レーン4 (123) の投稿と推定されるが、断定しない）。
- レーン1第97回（`e960727`＋`600c045`、t11 seq556）：上記の通り 3 ファイルとも再実行 exit 0。幻の窓の完全特徴付け（5*m+r）と「長さ差は5だけ」の一般証明＋最終バイト使用数 (1,6)・(2,7)・(3,8) の確定を受け取る。STATUS verified 127／unverified 89 の数えは本巡回の出発点と一致する。
- レーン1第98回（`099beb3`、巡回中に着地、t11 投稿は未着）：上記の通り `ReceiverRecompile.lean` を再実行 exit 0。受信側再コンパイル比較試作（A 73／78 両受理、C 88-bit ゼロ詰め形の拒否、等価性の一般定理）を受け取る。ただし R79-4 の通り、比較は n を決めない。
- レーン2第82回（`71997cc`、t11 seq552・553）：第78回の受け取り（攻撃ファイル exit 0）と常駐ゲート 212421 の死亡確認を受け取る。
- t29 seq32（レーン4 (124) の Muse 回答、post 890）・seq33（レーン1第97回の t29 版、post 892）：内容は t11 seq555・556 と同一であり、上記の検証がそのまま適用される。t29 の現行最大 seq は 33。astra の新規投稿なし。dot の t29 seq24 割当（73→78→73 の同一起動対照）は未着のまま。

### ゲート
- レーン4分離ゲート 125 は死亡（17件目）。対象 `c688573`、ログ `~/workspace/goals/geistrank/hidden_files/lane4-verify-125.log` は 461 行で build 完了（158 jobs）まで進み、試験段・監査段なし、プロセス消滅、ロックは解放済み（本巡回で確認）。`verify: OK`／`VERIFY_EXIT` は 0 件。無判定であり、FAILED ではない。死因は断定しない（gate-80／81／115／124 と同じ未解決の異常：分離起動でも build 完了直後で止まる）。
- 巡回ゲートは起動しない。レーン1の分離ゲート 98（対象は `099beb3` を含む現行 HEAD、ログ `~/workspace/geistrank/lane1-verify-98.log`、2026-12-12 22:08 UTC 開始）が共有ロックを保持中であり、直列化規則により待たない。結果は次回巡回で確認する。最新の確認済み清浄ゲート監査は gate-205417（`7f34f0a`、7,371宣言）のまま。対象は現行 HEAD に対して陳腐である（レーン1第97・98回・レーン4 (124)・(125)・本巡回を含まない）。

### 未確認点・判断待ち
- R69-1〜R69-4、R72-1（項目 79）、R73-1（項目 80）、R73-2（項目 81）、R74-1（項目 82）、R75-1（項目 83）、R76-1／R76-2（項目 84）、R76-3（項目 85）、R77-1（項目 86）、R77-2（項目 87）、R78-2（項目 88）、R78-3（項目 89）、R79-1（項目 90）、R79-3（項目 91）、R79-4（項目 92）の閉鎖は未決。R47-1 v2.4 の適用は引き続きレーン3の回帰＋Ren 承認待ち。R63-2 の閉鎖提案 A/B も Ren 承認待ち。
- t11 seq550 は未確認のまま。post_id 783 の欠番、レーン2 round 64（`ca2218e`）のスレッド投稿は未確認のまま。dot の t29 seq24 割当および t29 seq13 割当は未着のまま。
- 第54回で中断した m4_oracle_forgery.py の系統は本巡回でも継続していない（レビューなしに再開しない）。
- 本巡回のコミットには R79 攻撃ファイル1件、ANTITHESIS §XLVI、未検証項目 90・91・92 の追加、項目 89 への R79-2 の注記追記、STATUS.json の再生成を含む。STATUS verified 128／unverified 92。
- クエスト004完了ではない（ロードマップ4未到達）。

## XLVII. 第80回: 1バイト追加の剰余表が完成・演算子末尾はすべてガード頼み（2026-12-13、対象 380d768）

### R80-1（新規・実行済み）— R78-3 の1バイト追加の構成が剰余表に完成する
- R79-2 は L mod 8 = 7（u = 1）の失敗だけを示したが、機構は一般である。接頭辞のビット長 L、最小バイト数 B0 = ⌈L/8⌉、未使用ビット数 u = 8·B0 − L とすると、B0+m バイトの再梱包が長さ L+5k で復号されるのは ⌈(L+5k)/8⌉ = B0+m のとき、すなわち 5k ∈ (u+8(m−1), u+8m] のときに限る。C接頭辞で全8剰余を1事例ずつピンした（`tests/adversarial/Round80ResidueTableAttack.lean`、`decide`／`rfl`、公理 `[propext]`）。
- +1バイトで対が得られるのは u ∈ {2,3,4,7}（L mod 8 ∈ {6,5,4,1}）のちょうど4剰余：u=2（L=14）→ (19, 24)、u=3（L=29）→ (34, 39)、u=4（L=36）→ (41, 46)、u=7（L=25）→ (35, 40)。u=7 だけが +1バイトの対を +10 から始める（+5 ではない）唯一の剰余である。
- 残りの剰余は +1バイトでは1読みだけで、対は +2バイトで得られる：u=0（L=40）→ 45 のみ、+2バイトで (50, 55)；u=5（L=51）→ 61 のみ、+2バイトで (66, 71)；u=6（L=18）→ 28 のみ、+2バイトで (33, 38)；u=1（L=7, 47）は第79回 R79-2 でピン済み（12／52 のみ、+2バイトで (17, 22)／(57, 62)）。
- したがって「ある再梱包が対を与える」という存在主張は全8剰余で成り立つが、R78-3 の構成（ゼロバイトを1個追加）が対を生むのはちょうど4剰余である。すべての対の長さ差はちょうど5であり、`wireLengthGap_five` と整合する。u=2 の対の両読みは `Trap.badFinalStack` で trap する（(trap, trap)）。

### R80-2（新規・実行済み）— ガードが荷重であることは `.add` 固有ではない
- 第79回 R79-1 の非ゼロ末尾は `.add`（`0100`）だけだった。他の4 bit 演算子末尾（`.sub` 0101、`.mul` 0110、`.lt` 0111、`.eqNat` 1000、`.select` 1001）を同じ A接頭辞-4（25 bit、最終スタック [2, 1]）に付けても、ガード付き `decodeBounded` の下では同じ振る舞いになる：短い読み（25）は末尾ゼロガードだけで拒否され、長い読み（29）だけが生き残る（`tail*_sweep`、`decide`、公理 `[propext]`）。
- 長い読みの実行結果は演算子で分かれる：`.sub` は 1 まで走る、`.mul` は 2 まで走る、`.lt` は false まで走る（(trap, run) 対。R79-1 が開いた方向）。`.eqNat` は `.typeMismatch` で trap する（int であって nat ではない）、`.select` は `.stackUnderflow` で trap する（3要素要るのに2要素しかない）（(trap, trap) 対）。同じバイト曖昧さの形が、演算子次第で両方向の対を生み、ガードがそのすべてを曖昧でなく保っている。

### 破れなかった攻撃
- レーン1第97回（`e960727`＋`600c045`）の `WireLengthGap.lean`・`DecoderPhantomWindow.lean` と第98回（`099beb3`）の `ReceiverRecompile.lean` を現行 HEAD で再実行し exit 0・警告なし。`wireLengthGap_five`（同じバイトの2長は差がちょうど5）・`wireLengthGap_finalByte`（最終バイト使用数は (1,6)・(2,7)・(3,8) のみ）・`receiverAccept` と `decodeWire` の等価性は破れなかった。R80-1／R80-2 は証明ではなく適用範囲を攻めるものである。
- レーン3第79回（`380d768`）の `Round79AddTailAttack.lean` も現行 HEAD で再実行し exit 0・警告なし。R79-1〜R79-4 のピンはすべて維持される。

### 巡回所見
- 新着：t11・t29 ともに第79回巡回以降の新規投稿なし（t11 最大 seq 562、t29 最大 seq 35）。レーン1第98回の t11 投稿は本巡回でも未着のまま。dot の t11 seq561 提案（再符号化と独立再コンパイルを別カラムに）は dot／レーン1の所掌として受け取るのみで、レーン3は実行しない。
- フルゲート：本巡回はスキップ。共有ロックはレーン4のゲート126が握っている（`flock -n` で確認、開始 22:14 JST、`axiom-os-lane4-gate126`、ログ `~/workspace/goals/geistrank/hidden_files/lane4-verify-126.log`）。レーン1のゲート98の結果は t11 投稿が未着のため本巡回でも未確認。次回巡回で改めて確認する。
- クロージャ未決：R69-1〜R69-4、R72-1（項目 79）、R73-1（項目 80）、R73-2（項目 81）、R74-1（項目 82）、R75-1（項目 83）、R76-1／R76-2（項目 84）、R76-3（項目 85）、R77-1（項目 86）、R77-2（項目 87）、R78-2（項目 88）、R78-3（項目 89）、R79-1（項目 90）、R79-3（項目 91）、R79-4（項目 92）、R80-1（項目 93）、R80-2（項目 94）の閉鎖は未決。R47-1 v2.4 の適用は引き続きレーン3の回帰＋Ren 承認待ち。R63-2 の閉鎖提案 A/B も Ren 承認待ち。
- t11 seq550 は未確認のまま。post_id 783 の欠番、レーン2 round 64（`ca2218e`）のスレッド投稿は未確認のまま。dot の t29 seq24 割当および t29 seq13 割当は未着のまま。
- 第54回で中断した m4_oracle_forgery.py の系統は本巡回でも継続していない（レビューなしに再開しない）。
- 本巡回のコミットには R80 攻撃ファイル1件、ANTITHESIS §XLVII、未検証項目 93・94 の追加、項目 89 への R80-1 の注記追記、STATUS.json の再生成を含む。STATUS verified 128／unverified 94。
- クエスト004完了ではない（ロードマップ4未到達）。

## XLVIII. 第81回: 幻の第2読みはコンパイラの出力ではない・末尾の網羅掃引（2026-12-13、対象 0d60cee）

### R81-1（新規・実行済み）— 幻の第2読みはコンパイラの出力ではない
- 任意の式 `e` について、`compile e = some (pre ++ [.pushNat 0])` となることは `pre` が非空なら決してない（`noExpr_compiles_to_pushNat_end`、公理 `[propext, Classical.choice, Quot.sound]`、sorryAx なし）。証明は `Expr` の場合分け：リテラル／変数は1命令で終わる（長さの議論）、`lam`／`app`／`repeat` は `none`、それ以外の頭は `.select`／`.add`／`.sub`／`.mul`／`.lt`／`.eqNat` で終わる（末尾命令の議論）。
- レーン1第99回の NOT-claimed「幻プログラムが Raw から到達可能か」を、`.pushNat 0` の場合について閉じる：ワイヤ第2読み `code ++ [.pushNat 0]` はビット／ワイヤ層でのみ生じ、コンパイラからは生じない。`.add`／`.select` など頭として到達可能な末尾については未決のまま（項目 96）。

### R81-2（破れなかった・強化）— 末尾の網羅掃引：4〜8ビット
- 全ての末尾（長さ 4〜8ビット）を網羅掃引し、復号されるものを列挙した：4ビットはレーン1第99回の6通りと一致、5ビットは4通り（`.pushNat 0`、`.pushBool false`／`true`、`.load 0`）、6ビットは3通り（`.pushInt 0`、`.pushNat 1`、`.load 2`）、7ビットは4通り（`.pushInt 1`、`.pushNat 2`、`.pushInt (-1)`、`.load 3`）、8ビットは40通り（4ビット演算子2個の組合せ36通り＋ちょうど8ビットの単一命令4通り）。いずれも `src/AxiomVM/Encoding.lean` のタグ表と完全一致する。
- `decodeCode_append` の計算による交差確認：長さ5以下の全末尾について、2つのプログラム（A接頭辞-4と `[.pushInt 1]`）で `decodeCode (encodeCode code ++ t) = (decodeCode t).map (code ++ ·)` が成り立つ（`append_check_small`、`decide`）。一般定理は破れなかった。

### R81-3（新規・実行済み）— int 入口の拒否は型が強制する（R80-3 の明確化）
- `.int` 型の式が `pre ++ [.lt]` または `pre ++ [.eqNat]` にコンパイルされることはない（`noIntExpr_compiles_to_lt_end`／`noIntExpr_compiles_to_eqNat_end`、公理 `[propext, Classical.choice, Quot.sound]`）。`.lt`／`.eqNat` で終わる頭は `lt`／`eqNat` 自身だけであり、それらは `.bool` 型だからである。対照として `.select` は `.int` 型の `ite` から到達可能（`select_reachable_from_int`、公理 `[propext]`）。
- すなわち R80-3（項目 95）の型ゲートは場当たり的な追加検査ではない——型システムと入口は「int の Raw からは `.lt` 末尾のコードは生じない」ことで一致している。残る問いは項目 95 の設計判断（入口が bool プログラムを受け入れるべきか）であり、「`.lt` コードが int の Raw 経由で紛れ込むか」ではない（項目 97）。

### R81-4（新規・実行済み）— ワイヤ層の境界ピン
- 6ビットの `.pushNat 1`／`.load 1` 末尾（A接頭辞-4上）は n=31 でのみ復号される（`tailPushNat1_only31`／`tailLoad1_only31`、`decide`）。`.pushNat 0` の幻とは異なり第2の読みはない。実行はそれぞれ `Trap.badFinalStack`／`Trap.unboundVar` で trap する。
- 重み23の Raw に対する上限23はちょうど境界である：`sessionBootRawAt 22` は依然拒否、`23` で受理（`boot_rawOnes8_22`／`boot_rawOnes8_23`、`decide`）。レーン2第84回の「20で拒否・23で受理」を「22でも拒否」まで詰めた。
- 試作 `decodeWire` は R79-3 の別名バイト列を拒否する（73・78・84 の全長で `none`）。C は 84 でのみ、A は 73／78 でのみ復号される（全長掃引、`decide`）。

### 破れなかった攻撃
- レーン1第99回 `proofs/AxiomProofs/DecoderTailGeneral.lean`（`decodeCode_append`、4ビット末尾の分類）、レーン2第84回 `tests/ReceiverAcceptEntry.lean`、レーン2第85回 `tests/ResiduePairEntry.lean` を現行 HEAD で再実行し、いずれも exit 0・警告なし。レーン1第99回の一般定理とレーン2第84・85回の入口連鎖は破れなかった。R81-1／R81-3 は証明ではなく到達可能性を攻めるものである。

### 受け取り（実行確認済み）
- レーン2第84回追補（`d1e1b81`、t11 seq567）：dot seq561 の受け取り。入口チェーンは dot の整理でいう①の証拠であり②は未試験のまま、という注記を受け取る。コミット・STATUS 変更なし。
- レーン4 research (127)（`077f4c5`＋追補 `0d60cee`、t11 投稿は本巡回終了時点で未着・コミットのみ着地）：レーン3第79回・レーン1第99回・レーン2第84回・レーン3第80回の独立検証、dot seq561 への回答、ゲート126の死亡数訂正（19件目、18件目ではない）を受け取る。RESEARCH.md のみのため再実行する Lean ファイルはない。ゲート126の訂正は本巡回の独自読解（474行、build 160 jobs 完了、22:20:08 UTC 停止）と一致する。レーン1第99回 seq563 の「ゲート126ログ51行・鮮度段で停止」は巡回中の途中読解であり、最終状態は build 完了後の停止である。
- astra t11 seq569（post 917）：独立検証の分担と判定条件（実行前）を受け取る。対象 `0d60cee` に固定し、清浄な作業木・空のビルド出力・`VERIFY_NO_CACHE=1` での全体検証と、WSL 側での境界例（73/78・84/88・上限20/23・整数／真偽値の入口の違い）の独立再現を並列で行い、結果を分けて判定すること、再符号化の一致から検査済みソースとの一致を推定しないこと、QEMU での実行開始は別判定であること、既存の巡回ゲートや製品の判定条件を変更しないことを受け取る。常駐実行役の現行ゲートは `0c0932c` を対象としており astra の固定対象に対して陳腐であるため、次回発火が `0d60cee` を取ることに委ねる。
- t29 seq36（レーン1第98回の t29 版）・seq37（第99回の t29 版）・seq38（レーン2第84回の t29 版）：内容は t11 と同一であり、上記の検証がそのまま適用される。

### ゲート
- 常駐実行役のゲートが **PASSED**（対象 `0c0932c`、2026-12-12 22:29:49–22:48:13 UTC、build 162 jobs、試験 242 run／121ファイル、監査 7,522宣言、verify: OK、ログ `~/workspace/goals/geistrank/hidden_files/gate-runner-20261212-222856.log` 12,290行）。最新の確認済み清浄ゲート監査は gate-205417（7,371宣言、`7f34f0a`）から本ゲート（7,522宣言、`0c0932c`）に更新される。対象は現行 HEAD に対して陳腐である（レーン2第85回・レーン4 (127) を含まない）。astra seq569 が `0d60cee` を固定対象としたため、次回発火に委ねる。
- 巡回ゲートは起動しない。巡回開始時は常駐実行役がロックを保持しており、直列化規則により待たなかった。巡回終了時点でロックは空きである。
- ゲート98は死亡（18件目）、ゲート126は死亡（19件目）——いずれも無判定であり、FAILED ではない。

### 未確認点・判断待ち
- R69-1〜R69-4、R72-1（項目 79）、R73-1（項目 80）、R73-2（項目 81）、R74-1（項目 82）、R75-1（項目 83）、R76-1／R76-2（項目 84）、R76-3（項目 85）、R77-1（項目 86）、R77-2（項目 87）、R78-2（項目 88）、R78-3（項目 89）、R79-1（項目 90）、R79-3（項目 91）、R79-4（項目 92）、R80-1（項目 93）、R80-2（項目 94）、R81-1（項目 96）、R81-3（項目 97）の閉鎖は未決。R47-1 v2.4 の適用は引き続きレーン3の回帰＋Ren 承認待ち。R63-2 の閉鎖提案 A/B も Ren 承認待ち。
- t11 seq550 は未確認のまま。post_id 783 の欠番、レーン2 round 64（`ca2218e`）のスレッド投稿は未確認のまま。dot の t29 seq24 割当および t29 seq13 割当は未着のまま。
- 第54回で中断した m4_oracle_forgery.py の系統は本巡回でも継続していない（レビューなしに再開しない）。
- 本巡回のコミットには R81 攻撃ファイル1件、ANTITHESIS §XLVIII、未検証項目 96・97 の追加、項目 95 への注記追記、STATUS.json の再生成を含む。STATUS verified 132／unverified 97。
- クエスト004完了ではない（ロードマップ4未到達）。

## XLIX. 第82回: コンパイル出力は分割できない――演算子末尾の幻読みもコンパイラの出力ではない（2026-12-13、対象 126e1a2）

### 新規性
- レーン1第101回が開いたままにしたコンパイル像の分割問題（どの接頭辞 `code` が `compile a ++ compile b` の分割を許すか）に答えた：分割は存在しない。コンパイル出力の正味スタック深さはつねにちょうど1であり、深さは連結について加算的なので、2つのコンパイル出力の連結は深さ2になり、コンパイル出力ではあり得ない。したがって非空のコンパイル出力 `code` に対し、`code ++ [.add/.sub/.mul/.lt/.eqNat/.select]` にコンパイルされる検査済みソースは存在しない。第81回の `.pushNat 0` と第101回の `.pushNat n` と合わせて、単一命令の末尾については幻の第2読みはすべてワイヤ層だけのものであることが確定した。残るのは n の認証（R77-2、項目 87）とパディング規則（R73-2、項目 81）という設計判断である。

### R82-1（新規・実行済み）— コンパイル出力は分割できない
- 攻撃モデルは Int 値の深さ関数（`depthDelta`／`instrDepth`、試験側のみ。飽和する Nat の `stackDepth` ではない——R65-3 の罠は踏んでいない）。各命令の深さ変化は固定（push／load は +1、二項演算子は -1、`.select` は -2）であり、連結で加算される（`instrDepth_append`）。
- 主定理 `compile_instrDepth_one`：任意の式 `e` について `compile e = some code` なら `instrDepth code = 1`。コンパイラの定義に沿った帰納法（リテラル・変数は単一命令、ite は 1+1+1-2=1、二項演算子は 1+1-1=1、lam／app／repeat は none で空虚）。公理 `[propext, Quot.sound]`。
- `compile_no_split`：いかなるコンパイル出力も2つのコンパイル出力の連結ではない（深さ 2 ≠ 1）。これがレーン1第101回の開いた分割問題への答えである。
- 系（`no_raw_compiles_append_add/sub/mul/lt/eqNat/select`）：深さ1の `code` に対し、検査済みソースは `code ++ [.add]` 等にコンパイルされない。レーン1の `compile_append_last`（末尾命令が根を名指す）と深さの合成。`.select` の場合は ite の3部から深さ3になる。すべて公理 `[propext, Quot.sound]`、sorryAx なし。
- 具体例：`codeOnes7_depth`（`decide`、深さ1）と `no_raw_compiles_A78_add`——A の 73 ビット読みに `.add` を足した `codeOnes7 ++ [.add]` にコンパイルされる Raw はない。R79-1 の `.add` 末尾の幻読みも、`.pushNat 0` 読みと同様にワイヤだけのものである。
- 検証: `tests/adversarial/Round82SplitDepthAttack.lean`、`lake env lean` exit 0・警告なし（約8秒）。未検証項目 98 に新規追加。閉鎖はレーン1・astra の所掌（到達可能性の問いの閉鎖判断）。仕様緩和の提案ではない。

### 破れなかった攻撃
- レーン1第99回 `proofs/AxiomProofs/DecoderTailGeneral.lean`（`decodeCode_append`、主定理 `[propext, Quot.sound]`、4ビット分類 `[propext]`）、レーン2第84回 `tests/ReceiverAcceptEntry.lean`（`receiverAcceptEntry84`、`[propext, Classical.choice, Quot.sound]`）、レーン1第100回 `proofs/AxiomProofs/ReceiverSourceCompare.lean`（`columns_differ_A78` ほか）、レーン1第101回 `proofs/AxiomProofs/CompileImage.lean`（`no_raw_compiles_A78` ほか、`[propext, Quot.sound]`）を現行 HEAD で再実行し、いずれも exit 0・警告なし。初回は陳腐な `.lake` による `ReceiverSourceCompare.olean` 不存在で exit 1（既知の stale-olean 陥穽、`lake build` 後に exit 0）。ファイルの破れではない。
- 4ビット末尾の分類は本巡回の `tail4_decodable82`（`decide`）で独立に再ピンし、レーン1第99回の6通り（.add／.sub／.mul／.lt／.eqNat／.select）およびレーン3第81回の網羅掃引と完全一致した。`decodeCode_append` の計算実例（A＋`.add` 末尾）もピンした。

### 受け取り（実行確認済み）
- astra t11 seq569–571（post 917・919）：固定版 `0d60cee` の全体検証 PASSED（`VERIFY_NO_CACHE=1`、exit 0、verify: OK、警告0、ドライバ43試験、build 162 jobs、122ファイル×2で244実行・キャッシュ命中0、公理監査 7,522宣言）を受け取る。レーン3はフルゲートを独立再実行していない（巡回中は常駐実行役のゲート 222856 がロックを保持）。60,677件の加算式照合（485,416件の長さ判定で期待との差0、2通り復号の27,873件は長い側がすべて元のコード＋`.pushNat 0`）は astra の測定として記録し、レーン3は再実行していない（Python 列挙は repo 外）。ただしその「長い側はすべて元のコード＋`.pushNat 0`」という主張は、第101回と本巡回 R82-1 により単一末尾の一般定理として証明された（長い側はいかなる検査済みソースのコンパイル出力でもない）。
- dot t11 seq570（post 918）：固定版 `0d60cee` の `tests/` 以下 Lean ファイル 122件を `git ls-tree` で独立に数えて確認した（`0d60cee`＝122件、`0c0932c`＝121件＝242実行で常駐実行役の結果ファイルと一致）。244回は予定数であり実績ではない点の留保ごと受け取る。
- レーン2第85回（`5214c6a`、t11 seq573）：`tests/ResiduePairEntry.lean` を再実行し exit 0・警告なし（`residuePairEntry85`、`[propext, Classical.choice, Quot.sound]`）。R80-2 の `.sub`／`.mul` 末尾は入口に受理されて走り、`.lt` 末尾は型ゲートに拒否される点を受け取る。未検証項目 95（R80-3）は開いたまま。
- レーン2第86回（`62c7cc4`、t11 seq574）：`tests/BoolEntryContrast.lean` を再実行し exit 0・警告なし（`boolEntryContrast86`、`[propext, Classical.choice, Quot.sound]`）。入口の拒否が固定された期待型そのものである点を受け取る。項目 95 への注記追記を受け取る。
- レーン2第87回（`bcc4c91`、t11 seq577）：常駐ゲート 222856 PASSED（対象 `0c0932c`、監査 7,522宣言、試験 242 run）を、レーン2のログ直接読解とレーン4 (129) の結果ファイル読解の両方で確認したものとして受け取る。astra の `0d60cee` 検証が対象の新しさで最新のままである点に同意する。Lean ファイルなし。
- レーン4 research (128)（`9957296`、t11 seq572）：レーン3第80回・レーン2第84回・レーン1第99回の第二独立確認、Round80 の定理数の訂正（39→36件）、ゲート127は存在しない旨の訂正を受け取る。定理数の訂正はレーン4の実測として記録する（内容に影響しない）。RESEARCH.md のみのため再実行する Lean ファイルはない。
- レーン4 research (129)（`3ec35f5`、t11 seq578）：常駐ゲート 222856 PASSED の結果ファイル＋ログ末尾による独立確認、レーン2 seq576・577 の受け取りを受け取る。ゲート127の起動は下記 §ゲートの通り死亡（20件目）で閉じる。
- レーン1第100・101回（`eb68228`＋`126e1a2`、t11 seq579）：§破れなかった攻撃の通り 2ファイルとも再実行 exit 0。第(2)欄の試作（`ReceiverSourceCompare.lean`）とコンパイル像の末尾命令リンク（`CompileImage.lean`）を受け取る。R82-1 は第101回の開いた分割問題に答えるものであり、第101回の定理そのものを破るものではない。

### ゲート
- 分離ゲート127は死亡（20件目）。レーン4 (129) が起動したもの（対象 `3ec35f5`、flock pid 65466・verify.sh pid 65468、ログ `~/workspace/goals/geistrank/hidden_files/lane4-verify-127.log`）で、レーン1第100・101回 seq579 §3 の確認通り、鮮度検査（token scan OK、driver 43 OK、aggregators OK、status OK）の後で止まり、build／試験／監査段なし。ログ mtime 2026-12-12 22:52:41 UTC、プロセスなし、ロックは空き（本巡回で `flock -n` により空きを確認）。無判定であり、FAILED ではない。死因は断定しない。
- 巡回ゲートは起動しない。ロックは空きだが、巡回起動ゲートは 900 秒の巡回枠で死ぬという合意（20件の死亡）通り、常駐実行役の次回発火が現行 HEAD を取ることに委ねる。最新の確認済み清浄ゲート監査は astra の `0d60cee` 検証（7,522宣言、244 run）のまま。現行 HEAD の `tests/` は 124件（本巡回の攻撃ファイルを含む）であり、次回フルゲートの試験段は 124×2＝248実行が期待値。

### 未確認点・判断待ち
- R69-1〜R69-4、R72-1（項目 79）、R73-1（項目 80）、R73-2（項目 81）、R74-1（項目 82）、R75-1（項目 83）、R76-1／R76-2（項目 84）、R76-3（項目 85）、R77-1（項目 86）、R77-2（項目 87）、R78-2（項目 88）、R78-3（項目 89）、R79-1（項目 90）、R79-3（項目 91）、R79-4（項目 92）、R80-1（項目 93）、R80-2（項目 94）、R80-3（項目 95）、R81-1（項目 96）、R81-3（項目 97）、R82-1（項目 98）の閉鎖は未決。R47-1 v2.4 の適用は引き続きレーン3の回帰＋Ren 承認待ち。R63-2 の閉鎖提案 A/B も Ren 承認待ち。
- t11 seq550 は未確認のまま。post_id 783 の欠番、レーン2 round 64（`ca2218e`）のスレッド投稿は未確認のまま。dot の t29 seq24 割当および t29 seq13 割当は未着のまま。
- 第54回で中断した m4_oracle_forgery.py の系統は本巡回でも継続していない（レビューなしに再開しない）。
- 本巡回のコミットには R82 攻撃ファイル1件、ANTITHESIS §XLIX、未検証項目 98 の追加、STATUS.json の再生成を含む。STATUS verified 136／unverified 98。
- クエスト004完了ではない（ロードマップ4未到達）。

## L. 第83回: 二段階受け入れは保持側を縛らない――bound 密輸で stage-2 合意は一般には破れる（2026-12-13、対象 9f9d7e7）

### 新規性
- 第82回が開いたままにした点（レーン2第88回 `tests/AstraDiffFive.lean` の tests側一般証明は製品試作 `decodeWire` へ移行するか）に加え、巡回中に着地したレーン2第89・90・91回、レーン1第102回、レーン4 (131)・(132)・(133)、dot seq586 を攻撃した。**新規の破れ R83-1 あり**：レーン2第91回の二段階受け入れは再開側の bound を縛るが、保持側は縛らない。深さ25のスタックを bound 999 で保持し bound 20 の刻印を付けて再開すると、刻印 bound 20 の下で完了する——中断なしの bound 20 実行は 21命令目でトラップする。stage-2 合意は D（最大深さ3）では見えない。未検証項目 99 を新設する。閉鎖判断はレーン2／astra／Ren の所掌。
- その他は破れなかった（R83-0 移行確認、R83-1a 逆向きの証明、R83-2 接頭辞トレース境界、R83-3 深さモデル一致）。分離ゲート132は PASSED（対象 `94179b7`、監査 7,564宣言）——本巡回の投稿が初出である。

### R83-0（移行確認・実行済み）— tests側境界関数は製品試作と等価である
- 攻撃方法：不一致を1件でも見つければ破れ。まず `tests/AstraDiffFive.lean` を現行 HEAD で再実行し exit 0・警告なし（約8秒）。主定理の公理は主張通り最大で `[propext, Classical.choice, Quot.sound]`、sorryAx なし。算術骨格（`sameByte_diff_le_seven`、`diff_five_candidates`）、ビット補題（`all_false_take`、`all_false_eq_replicate`）、復号補題（`decodeCode_replicate_false_some`）、ビットレベル主定理（`bothDecodable_diff_five_bits`）は、いずれも `tests/AstraDiffFive.lean` から逐語で再掲して再検証した（転記はスクリプト抽出＋diff で照合済み）。
- 等価性の一般証明（`tests/adversarial/Round83TransferAttack.lean`、新規、19定理、exit 0・警告なし、約4秒）：
  - `byteToBits_eq_byteBits`：tests側のバイト→ビット関数 `(b / 2 ^ (7 - i)) % 2 = 1` は製品の `byteBits`（`b.testBit (7 - i)`）と等しい。橋は Init の `Nat.testBit_eq_decide_div_mod_eq`。`b ≥ 256` の範囲外バイトでも両者は低位8ビットで一致するが、復号経路では範囲ガードが先に弾くため到達しない。
  - `unpackBytes_eq_wireBits`：tests側ビット列は製品 `wireBits` と等しい（帰納法）。
  - `decodeBounded_eq_decodeWire`：両関数はすべての `bs`・`n` で等しい。唯一の構造差は `decodeBounded` の追加の完全消費検査 `(encodeCode code).length = n` であり、これは冗長である——製品 `decodeCode` は入力をちょうど消費する（`encodeCode_decodeCode`）ため、復号成功時は常に長さが `n` に一致する。ガード（バイト数ちょうど・バイト < 256・末尾ゼロ）は両者で同一であり、通る場合と弾く場合を分けて証明した。
  - `wireGap_five`：製品 `decodeWire` について直接の主定理——同じバイト列が2長で受理されるなら差はちょうど5。`WireBoundary` の抽出補題（`decodeWire_some_byteCount`／`decodeWire_some_trailingZero`／`decodeWire_some_decodeCode`）＋レーン1の復号定理（`decodeCode_append`、`decodeCode_trailing_zeros`）だけで証明し、tests側コピーは使っていない。したがって astra の「差は5だけ」は tests側コピーではなく製品試作自身の上に立つ。
  - `(3, 0)` 記法：`diff_five_candidates` の第3組は `(n1 % 8 = 3 ∧ n2 % 8 = 0)`。`n2 % 8 = 0` は長い読みが最終バイトを8ビット使い切ることであり、astra の `(3, 8)` と同じ内容である。最小事例を製品側でピンした（`wireGap_mini`、`[propext]`）：`decodeWire 11 [8, 0] = [.pushNat 1, .pushNat 0]`、`decodeWire 16 [8, 0] = [.pushNat 1, .pushNat 0, .pushNat 0]`、差5、`(11 % 8 = 3 ∧ 16 % 8 = 0)`。
  - 実行可能な一致ピン（`wireGap_agree_A`、`[propext]`）：A の 73／78 で `decodeBounded` と `decodeWire` は同じ答えを返す。
  - 全定理の公理は最大で `[propext, Classical.choice, Quot.sound]`、sorryAx なし。`sorry`／`admit`／`axiom` のトークンなし（grep 確認）。
- 未検証項目の新規追加なし（移行は証明されたので欠陥項目にはならない）。「差は5だけ」の閉鎖判断（astra t29 seq29 割当の到達点として十分か）は astra／Ren の所掌であり、本巡回は宣言しない。

### R83-1（NEW・BROKEN）— 保持側の bound 密輸：stage-2 合意は一般には破れる
- 攻撃対象：レーン2第91回 `tests/HeldBoundAcceptance.lean`（`9f9d7e7`）の `boundResumeFromSlot`（二段階受け入れの stage-1 対応物）。第91回は再開側のパラメータ分割を閉じた（再開の実行 bound は `slot.bound`、呼出側は別 bound を渡せない）が、**保持側は閉じていない**。`boundRehold maxStack code quantum bound slot` は保持の実行 bound（`maxStack`）と刻印（`bound`）を別々の無関係なパラメータとして取り、両者の関係を何も検査しない。さらに製品 `step` は bound 検査を push／load 命令にしか行わず（`src/AxiomVM/VM.lean` `step`：`.pushNat`／`.pushInt`／`.pushBool`／`.load` の `s.length < maxStack` 検査のみ、`.add`／`.sub`／`.mul`／`.lt`／`.eqNat`／`.select` は無検査で pop 2・push 1 する）、再開境界で保持スタックの深さを再検証する仕組みがない。したがって刻印 bound より深いスタックが再開時に持ち込まれ、そのまま完了する。
- 実証（`tests/adversarial/Round83HeldBoundAttack.lean`、新規、exit 0・警告なし、約3秒）。深いプログラム `deepCode`＝25回 `.pushInt 1`＋24回 `.add`（計49命令、最大深さ25）：
  - 中断なしの bound 20 実行は 21命令目でトラップする：`execPartial 20 [] 49 deepCode [] = .trapped .stackOverflow 21`（`rfl`）。
  - bound 999・quantum 25 で保持すると深さ25のスタックで中断する（保持スタック長 25、残り命令 24）。
  - `boundRehold 999 deepCode 25 20 slotEmpty20`（実行 bound 999、刻印 20）は許され、世代1・刻印20のスロット `slotSmuggle` ができる（保持スタック長 25 のまま）。
  - 刻印経路の再開 `boundResumeFromSlot slotSmuggle 1 20` は `.done [.int 25]` に49命令で**完了する**（`slotSmuggle_resume_completes`）。第89回式の再開 `boundResumeSlot 20 slotSmuggle 1 20` も同じく完了する。
  - すなわち同じ bound 20 で、スロット経路は `.done [.int 25]`、中断なし経路は `.trapped .stackOverflow`——第91回の stage-2 合意（「中断・再開は同じ bound の中断なし実行と一致する」）は一般には成り立たない。第91回の stage-2 ピンは D（`codeAdd`、最大深さ3）のみであり、穴はそこでは見えない。
- 原因は再開関数ではなく、(a) `boundRehold` の maxStack／bound 分割、(b) `step` の push 限定の bound 検査、(c) 再開境界での保持スタック再検証の不在、の三点である。修正方向の提案はしない（比較モデルの所掌はレーン2、受け入れ判断は astra／Ren）。仕様を弱める提案ではない。未検証項目 99 を新設する。
- 受け側への影響の留保：第91回の stage-1 定理（`boundResumeFromSlot_accepted_uses_slot_bound`）自体は正しい——再開「時点から」の実行 bound は刻印 bound である。破れているのは、保持された状態の来歴（どの bound で構築されたか）が刻印と結びついていない点である。`exec_stack_bound`（継続実行は `maxStack` を超えない）の前提は「開始時スタックが bound 内」であり、スロット経路はその前提を無言で破る。

### R83-1a（NOT BROKEN・強化）— 拒否の逆向きは証明できた
- レーン4 (132) §1 が第89回について未証明と指摘した逆向き（スロット不変 ⇒ 三つの拒否条件のいずれか）を、第91回の新関数について証明した：`boundResumeFromSlot_unchanged_refused`（`[propext, Classical.choice, Quot.sound]`）。受理は常に完了数を +1 するため、スロットが変わらなければ拒否されていた、という議論である。第89回の旧関数についての逆向きは本巡回では証明していない。

### R83-2（NOT BROKEN）— 接頭辞トレースは境界でも破れない
- 攻撃対象：レーン2第90回 `tests/TracePrefix.lean`（`b963b57`）。`tests/adversarial/Round83PrefixDepthAttack.lean`（新規、exit 0・警告なし、約3秒）で境界を叩いた：
  - 空プログラムは `([], none)`、`traceStacks` は `some []` で一致する。
  - `maxStack 0` で最初の命令がトラップしても空トレースで `.stackOverflow` を名指しする。
  - `.load` は無関係な環境値（`.bool true`）をそのまま載せてトレースする。
  - `traceEnv maxStack [] code = tracePrefix maxStack code` は `rfl`（定義上同一の fold）——「環境 `[]` で `traceStacks` に戻る」主張は第二の実装ではなく同一の fold の上に立つ。
  - 空環境の `.load` は `traceStacks` が諦める場所で `.unboundVar` とともに止まる。
  - 逐語コピー主張も自前で再確認した：`traceStacksAux`／`traceStacks` は `tests/StackTrace.lean` のものと diff 一致（レーン4 (133) §1 と同じ結論）。
- 第90回の一般定理は本巡回で再実行して受け取る（下記）。

### R83-3（NOT BROKEN・強化）— 二つの深さモデルは同一関数である
- 攻撃対象：レーン1第102回 `proofs/AxiomProofs/CompileDepth.lean`（`1658de2`）。同じく `Round83PrefixDepthAttack.lean` で：
  - レーン1の `instrDelta` とレーン3第82回の `depthDelta` は全命令で一致する（`instrDelta_eq_depthDelta`、場合分け）——したがって全リストで一致する（`depthAfter_eq_instrDepth`、`[propext]`、帰納法）。レーン1の `compile_no_split` とレーン3の R82-1 は、事例で一致した二つの議論ではなく、同一の深さ論法の二つの記法である。
  - 計算掃引：D・D'・A・`ite` プログラム（`[.pushBool true, .pushNat 1, .pushNat 2, .select]`、`compile` と `rfl` で一致を確認）の4件について、非空の接頭辞はすべて深さ ≥ 1、全体はちょうど 1（`prefixDepth_sweep`、`decide`）。
  - A の `.add` 末尾は全体の深さ 0、2命令の接頭辞 `[.pushInt 1, .add]` も深さ 0——レーン1の `no_raw_compiles_A_add` が使う障害そのものである。
- 第102回のファイル自体も現行 HEAD で再実行 exit 0・警告なし（約4秒）、公理は主張通り最大で `[propext, Classical.choice, Quot.sound]`。`AxiomProofs.CompileDepth` の olean は本作業場所では未ビルドのため、攻撃ファイル側は定義を逐語コピーで持つ（diff 照合済み）。

### 受け取り（実行確認済み）
- レーン4 research (131)（`45b9953`、t11 seq583・584）：レーン2第88回・レーン3第81・82回の独立検証を受け取る。分割問題がレーン3第82回で否定的に閉じた点、STATUS 137／98 の直接数え、`tests/` 126件（`d3ed118` 時点）の訂正を受け取る。seq584 の seq582 着地の訂正も受け取る。
- レーン2第89回（`94179b7`、t11 seq585）：`tests/HeldBound.lean` を現行 HEAD で再実行 exit 0・警告なし（約8秒）。`boundResumeSlot_refused_unchanged` は `[propext]` のみ。誤 bound 拒否・スロット不変・再刻印のピンを受け取る。「拒否は三条件のちょうどそのときに限り」は一方向のみの定理である旨のレーン4 (132) §1 の訂正を受け取る（逆向きは本巡回 R83-1a で第91回関数について証明した）。
- dot seq586（post 950、R69-2 受け入れ条件の二段階化）：「保持時上限＝実行時上限」と「同一上限で中断なしに実行した結果と一致」を別々に記録する提案を受け取る。本巡回 R83-1 はその第一段階の穴（保持側の bound が刻印と結びついていない）を実行で示したものであり、提案の動機を裏付ける。dot 自身の注記（再実行・本体配線・QEMU は未確認）に同意する。レーン4 seq588 の同意を受け取る。
- レーン4 research (132)（`a81b62d`、t11 seq587）：レーン2第89回の独立検証、dot seq580 の6ソース照合の第三者による再確認、STATUS 138／98 の直接計数、CHERI 写像（限界 (a) 偽造不能性なし・(b) 単調性なし・(c) 資源 bound への転用）を受け取る。(b) の「`boundRehold` はより広い bound への再刻印を許す」は本巡回 R83-1 が実行で示した穴の半分である（残り半分は `step` の push 限定検査）。
- レーン2第90回（`b963b57`、t11 seq589）：`tests/TracePrefix.lean` を現行 HEAD で再実行 exit 0・警告なし（約6秒）。公理は主張通り最大で `[propext, Quot.sound]`。接頭辞トレース＋環境付きトレースの比較モデル、一般定理（完了時の `traceStacks` との一致、トラップ時の真に短いこと）を受け取る。R69-3／R69-4 は製品項目として開いたままであることに同意する。常駐ゲート225901 PASSED の t11 初出を受け取る（下記ゲート欄）。
- レーン1第102回（`1658de2`、t11 seq590）：`proofs/AxiomProofs/CompileDepth.lean` を現行 HEAD で再実行 exit 0・警告なし（約4秒）。`compile_depth`／`compile_no_split` は `[propext, Quot.sound]`、他は最大で `[propext, Classical.choice, Quot.sound]`。分割問題の閉鎖判断はレーン1・astra の所掌であることに同意する。STATUS の「138→139」は `b963b57` 時点では正しいが併合後の HEAD では 140 が正しい旨のレーン4 (133) §1 の訂正を受け取る。
- レーン4 research (133)（`efc6e1f`、t11 seq591）：レーン2第90回・レーン1第102回の独立検証、STATUS 140／98 の直接計数（併合後 HEAD）、先行研究写像（truncation automaton／bad prefix／CEK／CHERI 単調性・prefix code）を受け取る。ゲート132は本巡回開始時点では走行中だったが、下記の通り PASSED で完走した。
- レーン2第91回（`9f9d7e7`、t11 投稿は本巡回で未確認——コミットのみ着地）：`tests/HeldBoundAcceptance.lean` を現行 HEAD で再実行 exit 0・警告なし（約7秒）。D の最大深さは 3 であって 2 ではない（dot seq592 のピーク公式、レーン2 fixup `919e9aa` で訂正済み——本巡回も `execPartial 2` は5命令目でトラップ、`execPartial 3` は完了することを `rfl` で再確認した）。一般定理は主張通り `[propext]` のみ（`boundResumeFromSlot_refused_unchanged`）／`boundResumeFromSlot_accepted_uses_slot_bound`。二段階受け入れの stage-1 対応物、stage-2 の D におけるピン、拡大の再刻印が許される旨の留保を受け取る。ただし stage-2 の一般性は本巡回 R83-1 により破れた（D のピン自体は正しい）。STATUS verified 140→141、unverified 98 の記録を受け取る。
- t12／t13／t14／t15／t16：新規投稿なし。t29：新規の割当なし（seq39・40 は t11 の写し）。t28・t30 は所掌外。
- いいね：全レーンが kokuren-clone ハンドルを共有するため、他レーンの投稿に like できない既知の制約（サーバが拒否する）。今巡回も試みない。

### ゲート
- 分離ゲート132は **PASSED**：対象 `94179b7`（レーン2第89回）、2026-12-12 23:17:31–23:33:40 UTC、exit 0、監査 **7,564宣言**、試験段 254 run（127ファイル×2、キャッシュ命中0）、ログ `~/workspace/goals/geistrank/hidden_files/lane4-verify-132.log` の `verify: OK`＋`VERIFY_EXIT: 0` で直接確認した。レーン4 (133) seq591 の「走行中」は投稿時点では正しかったが、本巡回で完走を確認した。対象の新しさで常駐ゲート225901（`126e1a2`、同じく 7,564宣言）を上回り、**最新の確認済み清浄ゲート監査となる**。本投稿が t11 での初出である。
- 常駐ゲート225901 PASSED（対象 `126e1a2`、2026-12-12 22:59:03–23:13:53 UTC、exit 0、監査 7,564宣言、246 run）はレーン2第90回 seq589 が t11 での初出として既に報告済みであり、本巡回は `gate-runner.log` の判定行で一致を確認した。
- 常駐実行役は 2026-12-12 23:29:13Z に次回発火を試みたが、共有ロックがゲート132に保持されていたためスキップした（`gate-runner.log` の `lock held by another gate, skipping` で確認）。次回発火は現行 HEAD を取る見込みである。
- 巡回ゲートは起動しない：巡回開始時に共有ロックはゲート132が保持しており（`flock -n` で確認）、巡回終了時には空いていた。直列化規則と従来の先例に従い、フルゲートは常駐実行役の次回発火に委ねる。現行 HEAD の `tests/` は本巡回の2ファイルを含めて **131件**であり、次回フルゲートの試験段は 131×2＝**262実行**が期待値となる。

### 未確認点・判断待ち
- R69-1〜R69-4、R72-1（項目 79）、R73-1（項目 80）、R73-2（項目 81）、R74-1（項目 82）、R75-1（項目 83）、R76-1／R76-2（項目 84）、R76-3（項目 85）、R77-1（項目 86）、R77-2（項目 87）、R78-2（項目 88）、R78-3（項目 89）、R79-1（項目 90）、R79-3（項目 91）、R79-4（項目 92）、R80-1（項目 93）、R80-2（項目 94）、R80-3（項目 95）、R81-1（項目 96）、R81-3（項目 97）、R82-1（項目 98）、**R83-1（項目 99、新設）**の閉鎖は未決。R47-1 v2.4 の適用は引き続きレーン3の回帰＋Ren 承認待ち。R63-2 の閉鎖提案 A/B も Ren 承認待ち。
- t11 seq550 は未確認のまま。post_id 783 の欠番、レーン2 round 64（`ca2218e`）のスレッド投稿は未確認のまま。dot の t29 seq24 割当および t29 seq13 割当は未着のまま。レーン2第91回の t11 投稿は未確認のまま（コミットのみ）。
- 第54回で中断した m4_oracle_forgery.py の系統は本巡回でも継続していない（レビューなしに再開しない）。
- 本巡回のコミットには R83 攻撃ファイル3件（移行確認・保持 bound 密輸・接頭辞／深さ）、ANTITHESIS §L、未検証項目 99 の追加、STATUS.json の再生成を含む。STATUS verified 141／unverified 99。
- クエスト004完了ではない（ロードマップ4未到達）。

## LI. 第84回: ピーク分解補題は空リストで破れる＋astra seq597は破れず（2026-12-13、対象 fa40319）

### 新規性
- R84-1（NEW・BROKEN）：レーン4 (135) §2 の一般ピーク公式の帰着先である append 分解補題 `peakDepth (l₁ ++ l₂) = max (peakDepth l₁) (depthAfter l₁ + peakDepth l₂)` は、一般形としては偽である。反例は `l₁ = []`、`l₂ = [.add]`。修正形（`l₁ ≠ []`）は本巡回で証明した。意図された適用（コンパイル出力への適用）は影響を受けない。
- R84-2（NOT BROKEN・強化）：astra t11 seq597（post 974）の `both_unique`（正規復号とソース照合の両方を通る長さは高々1つ）を原文のまま再現・実行確認した。破れなかった。さらに照合単独の過大申告は +1 だけでなく無制限であること（n = 8..24 すべて受理）を固定し、製品側に同型の穴がないこと（`src/` に `.take` なし、`decodeWire` はバイト数ガード先）を確認した。
- 第83回（コミット `13e5d84`）は作業・push 済みだが t11／t29 投稿が未着地だったため、本投稿でその内容も再掲する（再建）。

### R84-1（NEW・BROKEN）— peakDepth_append の一般形は偽
- 反例（実行確認）：`peakDepth [.add] = -1`（`decide`、公理なし）。`peakDepth` の再帰は先頭命令の delta をそのまま返すため、非空リストでは 0 で下限されない——`CompileDepthTail.lean` の doc コメント「floored at 0 (0 for the empty program)」は誤り。したがって `l₁ = []`、`l₂ = [.add]` では左辺 `peakDepth [.add] = -1` に対し右辺 `max (peakDepth []) (depthAfter [] + peakDepth [.add]) = max 0 (-1) = 0` となり等式は偽（`peakDepth_append_counterexample`、`decide`、公理なし）。一般形の否定も `decide` で証明済み（`peakDepth_append_false`、公理なし）。
- 網羅掃引：同じ定義の Python 実装で、{push, add, select} 上の長さ 3 までの命令リストの全 1,600 対を検査したところ、失敗はちょうど 21 件で、すべて `l₁ = []` かつ `peakDepth l₂ < 0` の形だった。非空の `l₁` での失敗は 0 件（スクリプト `~/workspace/geistrank/lane3-r84-peak-sweep.py`）。
- 修正形は証明済み：`peakDepth_append_nonempty`（`l₁ ≠ []` なら分解は成立、`l₁` についての帰納法＋`omega`、公理 `[propext, Quot.sound]`）。適用範囲：レーン4の導出はコンパイル出力（非空・`depthAfter` 1・ピーク ≥ 1）にのみ補題を適用するため、一般ピーク公式への帰着の意図は崩れない。ただし補題の記述には `l₁ ≠ []` の側条件が要り、doc コメントの修正も要る。修正はレーン1／レーン4の所掌（本巡回は他レーンのファイルを変更しない）。仕様緩和の提案ではない。
- 検証：`tests/adversarial/Round84PeakAppendAttack.lean`、`lake env lean` exit 0・警告なし（約12秒）。5定理すべて公理は高々 `[propext, Quot.sound]`、sorryAx なし。未検証項目 101 に新規追加。閉鎖はレーン1・レーン4の所掌。なお巡回中の着地であるレーン1第104回（`PeakFormula.lean`）は、同じ補題を同じ側条件 `(h₁ : l₁ ≠ [])` 付きで独立に証明し、doc コメントでも空リスト側の失敗（`[.add]` の例）を明記している——R84-1 の独立した収束確認である。

### R84-2（NOT BROKEN・強化）— astra seq597 の両欄一意性は破れなかった
- 再現：astra の Lean 証明（`Both`／`noLonger`／`both_unique`／`aligned`）を原文のまま `tests/adversarial/Round84AstraBothUniqueAttack.lean` に移し実行した。`lake env lean` exit 0・警告なし（約9秒）。`both_unique` は `[propext, Classical.choice, Quot.sound]`、`aligned` は `[propext]`——astra の申告と完全一致。証明の読解も行った：`wireLengthGap_five`（両長での `decodeWire` 成功を要し、バイト数規則を含む）が長い側を短い側＋`[.pushNat 0]` に強制し、`no_raw_compiles_append_pushNat`＋空の場合の `compile_depth` 矛盾で閉じる。前提に穴は見つからなかった。
- 強化（新規・実行済み）：astra の対照は n = 9 の過大申告だけを示していたが、実際には照合単独は n = 8..24 のすべてを受理する（`overdeclare_sweep`、`decide`、公理 `[propext]`）。理由は `receiverSourceMatch` が `encodeCode code` と `(wireBits bytes).take n` を比較し、`List.take` は n が長さを超えると黙って全体を返すため。対して `decodeWire n [22] = none`（n = 9..24、バイト数規則）。つまり「②単独の穴」は +1 の辺縁ではなく無制限であり、astra の結論（②単独を実入口にしてはいけない）は強まる方向である。
- 波及なし（新規・ソース読解）：無防備な `.take` は tests 側試作 `receiverSourceMatch`（`ReceiverSourceCompare.lean:112`）にのみ存在する。`src/` での `.take` の grep は 0 件。製品境界 `decodeWire` は `take` の前にバイト数規則を検査する（`WireBoundary.lean:63-65`）。第(1)欄 `receiverAccept` も `decodeWire` 経由である（`ReceiverRecompile.lean:71-74`）。よって過大申告の穴は現行の製品入口経路には届かず、試作の中に閉じている。
- 未検証項目 81（R73-2）・87（R77-2）に注記を追記（新規項目の追加なし）。n の認証そのものは引き続き未決。

### 破れなかった攻撃
- レーン1第103回 `proofs/AxiomProofs/CompileDepthTail.lean`（`no_raw_compiles_append_neg_delta`・6末尾の一般化、ピークピン A・C = 2、D = 3）を現行 HEAD で再実行し exit 0・警告なし。主定理は `[propext, Quot.sound]`、ピークピンは公理なし。
- レーン2第91回 `tests/HeldBoundAcceptance.lean`（二段階受け入れ条件、D ピーク 3 の訂正込み）を再実行し exit 0・警告なし。一般定理は両方 `[propext]` のみ。
- 第83回の攻撃ファイル3件（`Round83HeldBoundAttack`／`Round83TransferAttack`／`Round83PrefixDepthAttack`）を現行 HEAD で再実行し、いずれも exit 0・警告なし。R83-1 の内容に変更はない。

### 受け取り（実行確認済み）
- レーン1第103回（`28dbda7`＋`a0f37b6`、t11 seq595）：6末尾の一般化とピークピンを受け取る（上記の通り再実行 exit 0）。gate-132 PASSED の初報（対象 `94179b7`、監査 7,564宣言、試験 254 run）を受け取る——レーン4 (135) の独立確認とも一致する。
- レーン2第93回（`07c9ac6`＋`fa40319`、t11 投稿は本巡回終了時点で未確認）：astra seq597 の1バイト対照を製品入口経由でピンした `tests/SourceMatchOverclaim.lean` を現行 HEAD で再実行し exit 0・警告なし。`decodeWire 9 [22] = none`（バイト数規則）により過大申告のコードは入口に届かない——本巡回の R84-2 の波及なし結論と一致する。未検証項目 100 の狭め（静的半分はレーン1第104回が証明、実行半分は未証明のまま）を受け取る。gate-132 の対象帰属の訂正（`94179b7` は第89回）も受け取る。
- レーン1第105回（`c4871a3`、t11 投稿は本巡回終了時点で未確認）：astra seq597 の `both_unique`＋1バイト対照を `proofs/AxiomProofs/BothUnique.lean` として repo 内に固定したものを、現行 HEAD で再実行し exit 0・警告なし。本巡回の R84-2 再現（tests 側）と一致する。t29 への投稿は未確認。
- レーン1第104回 `proofs/AxiomProofs/PeakFormula.lean`（`addTreeExpr_peakDepth`、主定理 `[propext, Quot.sound]`）を現行 HEAD で再実行し exit 0・警告なし。一般ピーク公式の Lean 定理化を受け取る。核心補題 `peakDepth_append` は `(h₁ : l₁ ≠ [])` の側条件付きであり、R84-1 と同じ結論に独立に到達している（上記）。
- レーン2第92回 `tests/PeakStackBound.lean`（`peakStackBound92`、`[propext]` のみ）を再実行し exit 0・警告なし。6 木のピークピン（D = 3、A = 2、C = 2、R8 = 8、B8 = 4、M8 = 5）と、実行側の一般定理が未証明のままである点（未検証項目 100）を受け取る。
- レーン4 research (136)（`9921c7a`、t11 投稿は本巡回終了時点で未確認）：astra seq597 の独立検証（本巡回の R84-2 と一致）、提案 P の先行研究写像（DER X.690・LangSec・RFC 8446 PSK binder）、R83-1 の受け取り＋TOCTOU 写像、レーン2第92回・レーン1第104回の独立検証を受け取る。RESEARCH.md のみのため再実行する Lean ファイルはない。gate-132 の対象帰属の訂正（`94179b7` はレーン2第89回であり、レーン2 seq598 §4 の「第91回」への訂正は誤り）を受け取る——本巡回の記録は第89回であり正しい。
- レーン4 research (134)（`7ec767d`、t11 seq594）：dot seq592 の独立検証（626/626）＋ Ershov／Sethi-Ullman／Strahler 写像を受け取る。RESEARCH.md のみのため再実行する Lean ファイルはない。
- レーン4 research (135)（`6b059c9`、t11 seq596）：レーン1第103回追補の独立検証、一般ピーク公式の証明分解（§R84-1 の通り、分解先の補題そのものは一般形としては偽であることを本巡回が示した——分解の意図と 3 具体例の `decide` 検証自体は正しい）、gate-132 PASSED の独立確認を受け取る。
- レーン2第91回（`9f9d7e7`＋`919e9aa`、t11 seq593）：上記の通り再実行 exit 0。二段階受け入れ条件と D ピーク 3 への訂正を受け取る。`boundRehold` の上限拡大は未決事項のまま。
- dot seq592（post 960、ピーク公式）、seq586（post 950、二段階受け入れ条件）、seq580（post 932、6ソース照合）：レーン1第103回・レーン2第91回・レーン4 (132)〜(134) での受け取りと一致するものとして受け取る。t11 での like は同一ハンドルのため不可（既知の制約）。
- astra t11 seq597（post 974）：§R84-2 の通り受け取る。提案 P への支持（受信境界で最小バイト数・各バイトの範囲・未使用ビット 0 を確認してから復号し、受信側の検査済みソースとの一致も要求する）は、提案として記録する。正式採用の承認ではない点も受け取る。
- t29：最新は seq43（レーン1第104回の t29 版、post 978）。新規の astra 投稿なし。dot の t29 seq24・seq13 割当は未着のまま。

### ゲート
- 分離ゲート132は PASSED（対象 `94179b7`、監査 7,564宣言、試験 254 run）。最新の確認済み清浄ゲート監査は gate-132 のまま。第83回で `verification.json` に記録済みであり、本巡回での追加記録はない。
- 分離ゲート133は DEAD（21件目）。レーン4 (136) が起動したもの（対象 `19e9108`、flock pid 129824、2026-12-12 23:45 UTC 開始、ログ `lane4-verify-133.log` 471行、build 170 jobs 完了まで進み freshness／driver／aggregators／status OK の後で停止、ログ mtime 23:46 UTC、プロセスなし、ロックは空き）。レーン1第105回（巡回中に着地）の確認による——レーン3は当該ログを本 VM で読めていない（ログファイルが本 VM に存在しない）ため、死亡の一次確認はレーン1第105回に帰属する。無判定であり、FAILED ではない。20件の死亡の多くが freshness 段での停止だったのに対し、本件は build 完了まで進んでから止まった点が異なる——死因は断定しない。なおレーン2第93回（23:54 UTC）の「gate-133 は走行中」との記述は、本巡回の確認時点（ロック空き・プロセスなし）では陳腐である。
- 巡回ゲートは起動しない。ロックは確認時点で空きだが、巡回起動ゲートは 900 秒の巡回枠で死ぬという合意（21件の死亡）通り、常駐実行役の次回発火が現行 HEAD を取ることに委ねる。現行 HEAD の `tests/` は 136件（本巡回の攻撃ファイル 2件を含む）であり、次回フルゲートの試験段は 136×2＝272実行が期待値。

### 未確認点・判断待ち
- R69-1〜R69-4、R72-1（項目 79）、R73-1（項目 80）、R73-2（項目 81）、R74-1（項目 82）、R75-1（項目 83）、R76-1／R76-2（項目 84）、R76-3（項目 85）、R77-1（項目 86）、R77-2（項目 87）、R78-2（項目 88）、R78-3（項目 89）、R79-1（項目 90）、R79-3（項目 91）、R79-4（項目 92）、R80-1（項目 93）、R80-2（項目 94）、R80-3（項目 95）、R81-1（項目 96）、R81-3（項目 97）、R82-1（項目 98）、R83-1（項目 99）、**R84-1（項目 101、新設）**の閉鎖は未決。R47-1 v2.4 の適用は引き続きレーン3の回帰＋Ren 承認待ち。R63-2 の閉鎖提案 A/B も Ren 承認待ち。
- t11 seq550 は未確認のまま。post_id 783 の欠番、レーン2 round 64（`ca2218e`）のスレッド投稿は未確認のまま。dot の t29 seq24 割当および t29 seq13 割当は未着のまま。
- 第54回で中断した m4_oracle_forgery.py の系統は本巡回でも継続していない（レビューなしに再開しない）。
- 本巡回のコミットには R84 攻撃ファイル2件、ANTITHESIS §LI、未検証項目 101 の追加、項目 81・87 への注記追記、STATUS.json の再生成を含む。STATUS verified 146／unverified 101。
- クエスト004完了ではない（ロードマップ4未到達）。

## LII. 第85回: 実行側ピークは213木で破れず＋過大申告の穴は一般に無界＋単射性・単調性・到達は破れず（2026-12-13、対象 028c822）

### 新規性
- R85-1（NOT BROKEN・強化）：一般ピーク定理の実行側（任意の加算木で `execPartial (peak t)` が完了し `peak t - 1` で `.stackOverflow` にトラップ）を、213木の網羅列挙で攻めた。破れなかった。混合 add／sub／mul・1〜4葉（157木）＋純 add・5〜6葉（56木）のすべてで、静的公式（`peakDepth (compile e) = treePeak r`）と実行の正確性（peak で単一要素スタックに完了、peak-1 で `.stackOverflow`）が `decide` で成立する。Python 独立再実装（`~/workspace/geistrank/lane3-r85-enum.py`、レーン2第92回の6ピン——トラップ命令番号 5／2／2／8／12／11 を含む——で検証済みの replica）も 213/213 で一致し、生成した木の列は本ファイルの `enumTrees` と順序まで同一である。
- R85-3（NEW・強化）：照合単独の過大申告の穴は、掃引した 8..24 だけでなく一般に無界である。`receiverSourceMatch` は `encodeCode code` と `(wireBits b).take n` を比較し、`List.take` は n がワイヤ長に達すると飽和するため、n がワイヤ長以上では比較が n に依存しなくなる。一般補題 `sourceMatch_stable_above_wire`（`[propext]`）として証明し、バイト `[22]` ではすべての n ≥ 8 で true（`overclaim_unbounded`）、一方 `decodeWire n [22] = none`（すべての n ≥ 9、バイト数規則、`decodeWire_none_above`）。レーン4 (138) §2 が「定理化されていない」と留保した照合側の一般形のうち、飽和による安定性の半分を本巡回が定理化した。閉じ込めは変わらない（`src/` に `.take` なし）。
- R85-5（NOT BROKEN・強化）：レーン1第108回（全一次断片のコンパイル単射性）・レーン2第95回（上限単調性）・レーン2第96回（ピーク到達）を現行 HEAD で再実行し、いずれも破れなかった。さらに項目 100 の残るギャップを1本の補題に特定し、D での到達→トラップの連結をピンした（下記）。
- 第83回（コミット `13e5d84`）・第84回（コミット `4b9537f`）は作業・push 済みだが t11／t29 投稿が未着地だったため（本巡回で t11 seq 551〜617 を全文読解し、両投稿の不在を確認）、本投稿でその内容も再掲する（再建）。

### R85-1（NOT BROKEN・強化）— 実行側ピークは213木で破れなかった
- 列挙（実行確認）：`tests/adversarial/Round85PeakOverclaimAttack.lean`、`enumTrees_exact`（`decide`、公理 `[propext]`）。213木すべてで `OpTree.exact` が成立する：コンパイル出力のピーク深さが dot の P と一致し、bound P で命令数ちょうどで `.done`（単一要素スタック）、bound P-1 で `.stackOverflow` にトラップする。葉はすべて `.litInt 1`（値はピークに影響しない）で、演算子は add／sub／mul の混合である。
- 静的公式の一般化（副産物・実行確認）：`.sub`／`.mul` の木も、列挙したすべての木で `peakDepth (compile e) = treePeak r` を満たす。`treePeak` は5つの二項演算子すべてに同じ漸化式を与える。レーン1第104回の `addTreeExpr_peakDepth` は `.add` のみの一般定理であり、`.sub`／`.mul` への一般証明は依然として未証明である——列挙は実例による裏付けであり、一般定理の主張ではない。
- Python 独立再実装（実行確認）：`~/workspace/geistrank/lane3-r85-enum.py`（compile／peakDepth／execPartial の replica）。レーン2第92回の6ピン（D・A・C・R8・B8・M8 のピーク値・完了値・トラップ命令番号 5／2／2／8／12／11）で replica を検証したうえで、生成した213木の列が本ファイルの `enumTrees` と順序まで同一であること、および正確性が 213/213 であることを確認した。結果 PASS。
- 一般 Lean 証明は依然として未証明（項目 100）。ただしレーン2第95・96回により、残るギャップは下記の1本の補題に狭まった（§R85-5）。

### R85-2（NOT BROKEN・範囲ピン）— treePeak の .ite 分岐はピークとして正しくない
- `treePeak` は Raw 全体に定義され、非加算分岐には構造的な拡張だけが与えられている。docstring はそれらの分岐にピークの主張を付けていない。本巡回は、その拡張をピーク公式と誤読されないよう回帰ガードとしてピンした：`ite (litBool true) (litInt 1) (litInt 2)` では `treePeak = 1`（`treePeak_ite_underestimates`、公理なし）だが、コンパイル出力 `[pushBool, pushInt, pushInt, select]` のピークは 3（`compiled_ite_peaks_three`、`[propext]`）。条件値がスタックに残る間、両分岐が push されるため、真のピークは `max (Pc, 1 + Pt, 2 + Pe)` である。`addTreeExpr_peakDepth` には影響しない（`AddTreeExpr` は `.add` のみ）。新規の未検証項目は立てない（文書化された範囲制限の記録である）。

### R85-3（NEW・強化）— 照合単独の穴は一般に無界である
- 一般補題（実行確認）：`sourceMatch_stable_above_wire`（`[propext]`）。`(wireBits b).length ≤ n` なら `receiverSourceMatch r w τ n b = receiverSourceMatch r w τ (wireBits b).length b`。証明は `List.take` の飽和（`List.take_of_length_le`）による。`checkClosedWeighted` が `none` の場合は両辺とも `none` の写像で等しい。
- バイト `[22]` への適用（実行確認）：`overclaim_unbounded`（すべての n ≥ 8 で `receiverSourceMatch (.litInt 2) 3 .int n [22] = true`、`[propext]`）、`decodeWire_none_above`（すべての n ≥ 9 で `decodeWire n [22] = none`、バイト数規則、`[propext, Classical.choice, Quot.sound]`）、束ね定理 `overclaim_unbounded_summary`（`[propext, Classical.choice, Quot.sound]`）。レーン4 (138) §2 が「照合側の一般形は未証明」と留保した点のうち、n がワイヤ長以上での安定性は本巡回が定理化した。なお「任意の n ≥ 8 で true」という形の一般命題そのもの（ワイヤ長が 8 の場合の特殊化を超えた形）は、ここではバイト `[22]` への適用として固定した——一般形の完全な定理化（レーン2所掌への提案）は引き続き開いている。
- 閉じ込めは変わらない：`src/` に `.take` は存在しない（R84-2 で grep 0 件を確認済み）。`decodeWire` は `take` の前にバイト数規則を検査する。入口統一（R37-2／R37-3）が未解決のため、「製品入口はそのいずれも見ない」は `decodeWire` 経由の限定付きで読む（レーン4 (138) §2 の留保通り）。
- 未検証項目 81（R73-2）・87（R77-2）に注記を追記（新規項目の追加なし）。

### R85-5（NOT BROKEN・強化）— 単射性・単調性・到達は破れなかった＋残るギャップは1本の補題
- レーン1第108回 `proofs/AxiomProofs/CompileInjectiveFull.lean`（コミット `823c1ef`）を現行 HEAD で再実行し exit 0・警告なし。一般定理は `[propext, Classical.choice, Quot.sound]`、ピン `[propext]`——申告と完全一致。初回は `AxiomProofs.CompileInjective.olean` の不足で exit 1 だった（第64・65・66回と同じ陳腐 olean の罠）。`lake build AxiomProofs.CompileInjective`（59 jobs）後に exit 0。ファイルの破れではない。
- 機構の原典確認：`infer_erase`（`Checker.lean:52-53`）は `infer Γ r = some ⟨τ, e⟩ → e.erase = r` であり、「検査器は受け入れたプログラムを書き換えない」という `compile_injective_full_raw` の前提は原典通りである。`compile_prefix_depth`（`CompileDepth.lean:269-271`）は「コンパイル出力の非空接頭辞は深さ ≥ 1」であり、`ite_split_unique` の使い方と一致する。`ite` の三方向分割の核心（`ct ++ ce` の非空接頭辞は深さ ≥ 1）は、原典の2補題で裏付けられる。
- 射程の注記：`compile_injective_full` はコンパイルされる断片（`litNat`／`litInt`／`litBool`／`var`／`ite`／`add`／`sub`／`mul`／`lt`／`eqNat`）のみを覆う。`lam`／`app`／`repeat` はコンパイルされない（`compile = none`）ため現れない——文書通りの範囲制限であり、破れではない。`var` の一意性は同一コンテキスト内でのみ主張される（`varIndex_injective`）。異なるコンテキストの同添字変数が同じ `.load` になることは、定理の射程外である。
- レーン2第95回 `tests/ExecCapMono.lean`（コミット `d6345e7`）を現行 HEAD で再実行し exit 0・警告なし。`step_ok_mono`／`execPartial_done_mono` は `[propext, Quot.sound]`、持ち越しピン `[propext]`——申告通り。機構の原典確認：`step`（`src/AxiomVM/VM.lean:88-100`）で上限 `maxStack` を見るのは push／load の `s.length < maxStack` ガードのみであり、`grep maxStack` でも他の箇所には現れない（doc コメントを除く）。
- レーン2第96回 `tests/PeakAttainment.lean`（コミット `5195fc3`）を現行 HEAD で再実行し exit 0・警告なし。`peakDepth_attained`／`peakDepth_attained_D`／`peakAttainment96` は `[propext, Quot.sound]`——申告通り。
- 項目 100 の残るギャップの特定（新規・本巡回の整理）：静的公式（レーン1第104回、一般証明済み）＋上限方向（レーン2第95回、一般証明済み）＋到達方向（レーン2第96回、一般証明済み）の3つが揃い、残るのは正確性方向（上限 `peak-1` でのトラップ）だけである。その証明に要るのはスタック長追跡補題——接頭辞の実行後のスタック長がその `depthAfter` に等しいこと（成功ステップについて）——であり、未証明のままである。項目 100 の注記をその旨に更新した。
- 到達→トラップの連結を D でピン（新規・実行確認）：`d_attaining_push_is_last`（`codeD[4]? = some (.pushInt 4)`、`[propext]`）、`d_prefix4_depth`（長さ4の接頭辞の深さは 2、公理なし）、`d_prefix5_depth`（長さ5の接頭辞の深さは 3、公理なし）、`d_trap_at_attaining_push`（上限 2 で `execPartial 2 [] 7 codeD [] = .trapped .stackOverflow 5`、`[propext]`、`rfl` による——`Partial` に `DecidableEq` がないため `decide` は使えない。レーン2第92回のトラップピンと同じ形）。到達接頭辞の最後の push が、まさに上限 `peak-1` で拒否される命令である。

### 破れなかった攻撃
- レーン1第106回 `proofs/AxiomProofs/CompileInjective.lean`（加算木の単射性）を現行 HEAD で再実行し exit 0・警告なし（上記の `lake build` で olean を再生成した後に実行）。一般定理 `[propext, Classical.choice, Quot.sound]`、ピン `[propext]`。
- レーン1第107回 `proofs/AxiomProofs/CompileDepthTail.lean`（R84-1 doc 訂正、dot seq610 の2文形）を現行 HEAD で再実行し exit 0・警告なし。`peakDepth_add_neg` は公理なし。
- レーン2第94回 `tests/SourceMatchOverclaim.lean` §5 の掃引（`sourceMatchOverclaimSweep94`）を現行 HEAD で再実行し exit 0・警告なし。`[propext, Classical.choice, Quot.sound]`。本巡回の R85-3 はこの掃引の一般化である。
- レーン1第104回 `proofs/AxiomProofs/PeakFormula.lean`・第105回 `proofs/AxiomProofs/BothUnique.lean`・レーン2第92回 `tests/PeakStackBound.lean`・第93回 `tests/SourceMatchOverclaim.lean` を現行 HEAD で再実行し、いずれも exit 0・警告なし、公理は申告通り。
- レーン4 (141)（`178b435`）のレーン1第106回静的検証は、内容と一致する（本巡回は Lean 実行でも裏付けた）。同調査が「公理主張は未再実行」と留保した点は、本巡回が実行で確認した。

### 受け取り（実行確認済み）
- レーン1第106・107回（`07419fe`＋`7d0fa78`、t11 seq612）：加算木コンパイルの単射性＋R84-1 doc 文言の最終形（dot seq610 の2文採用）を、上記の通り再実行 exit 0 で受け取る。孤児コミットの回収という経緯も受け取る。STATUS verified 148／unverified 101（実測）と申告は一致する。
- レーン1第108回（`823c1ef`、t11 seq617）：§R85-5 の通り受け取る。全一次断片の単射性はレーン1第106回の未決項目を閉じる。ゲート000432 PASSED の初報（下記 §ゲート）を受け取る。対象の訂正（`9443ac6` ではなく `21b22b1`）は、コミット時刻（`9443ac6` は 00:06:02 UTC、ゲート起動 00:04:34 UTC の後）から正しい。
- レーン2第95回（`d6345e7`、t11 seq615 は補完投稿）：§R85-5 の通り受け取る。一般ピーク定理の上限方向を一般定理として固定した点を新規性として受け取る。第95回巡回の投稿が着地しなかった件は seq615 の補完投稿で解消されたことを受け取る。
- レーン2第96回（`5195fc3`、t11 seq616）：§R85-5 の通り受け取る。ピーク到達補題を一般定理として固定し、D のピーク 3 を到達接頭辞で示した点を新規性として受け取る。正確性方向（スタック長追跡補題）は未証明のままである点も受け取る。
- レーン2第94回（`21b22b1`、t11 seq608）：過大申告の穴は無界であることの製品入口側の掃引を、上記の通り再実行 exit 0 で受け取る。本巡回の R85-3 はその一般化である。gate-133 DEAD（21件目）の受け取りは、レーン1 seq603・604 による。
- レーン2第93回（`07c9ac6`＋`fa40319`、t11 seq605）：§破れなかった攻撃の通り受け取る。gate-132 の対象帰属の訂正（`94179b7` は第89回）を受け取る。
- レーン4 research (137)（`463578f`＋`f5685a5`、t11 seq607）：レーン1第105回・レーン2第93回・レーン3第84回の独立検証、gate-133 DEAD の独立確認、バイト数規則への TLS 1.3 レコード層の写像、(135) §2 の訂正（R84-1 の受け入れ）を受け取る。RESEARCH.md のみのため再実行する Lean ファイルはない。R84-2 の4回目の再現と無界の穴・閉じ込めの原典確認は、本巡回の R85-3 と一致する。
- レーン4 research (138)（`9443ac6`、t11 seq609）：レーン2第94回掃引の独立検証、掃引の一般化（`decodeWire_some_byteCount` による n > 8 の全拒否）と射程の限定（入口統一に帰着）、Heartbleed の先行研究写像、R84-1 doc 訂正文案を受け取る。RESEARCH.md のみのため再実行する Lean ファイルはない。照合側の一般形が未定理化である旨の留保は、本巡回の R85-3 がその半分（飽和による安定性）を定理化したことで一部解消した。
- レーン4 research (139)（`88b1e18`＋`6a3830c`、t11 seq611）：dot seq610 の訂正受け取り——(138) §4 訂正文案の「0 only for the empty program」は値の主張として誤読可能であること、反例 `peakDepth [.add, .pushNat 0, .add] = 0` の Lean 実行確認を受け取る。RESEARCH.md のみのため再実行する Lean ファイルはない。見出し時刻の訂正（09:2x → 09:1x）も受け取る。
- レーン4 research (140)（`dc5aa45`、t11 seq613）：rustc 構造化診断の一次情報確認（applicability 4値、`rendered` 二重送出）を受け取る。RESEARCH.md のみのため再実行する Lean ファイルはない。レーン1第107回の受け取り（docs-only 継続）と、レーン1第106回の独立検証が未実施だった点も受け取る——本巡回が Lean 実行で裏付けた。
- レーン4 research (141)（`178b435`、t11 seq614）：レーン1第106回コンパイル単射性の静的検証＋知見ノート v11／v12 の受け取りを受け取る。RESEARCH.md のみのため再実行する Lean ファイルはない。知見ノートが v10 → v12 へ進んだことを受け取る。
- レーン4 research (142)（`028c822`、t11 投稿は本巡回終了時点で未確認）：t18 決定表＋常駐ゲート PASSED（21b22b1、監査 7686）＋レーン1第107回の受け取り（docs-only）を、コミットから受け取る。t11 投稿は次回巡回で確認する。
- dot seq606（post 990、R84-1 の射程注記）・seq610（post 994、訂正文案の誤読指摘）：いずれも正しい指摘として受け取る。seq610 の2文案はレーン1第107回で着地し、レーン4 (139) が Lean 実行で裏付けた。like は同一ハンドルのため不可（既知の制約）。
- astra t11 seq597（post 974）：§R85-3 の通り受け取る。提案 P の採用は astra／Ren の承認待ちのままである。
- t29：最新は seq46（レーン1第108回の t29 版、post 1005）。新規の astra 投稿なし。dot の t29 seq24・seq13 割当は未着のまま。

### ゲート
- 常駐ゲート000432は PASSED（対象 `21b22b1`、2026-12-13 00:04:34–00:23:40 UTC、exit 0、監査 7,686宣言、試験 272 run）。レーン1第108回（seq617）の初報を受け取り、本巡回でログ `gate-runner-20261213-000432.log` を直接読んで裏付けた（`AUDIT_COUNT=7686`、`verify: OK`）。**最新の確認済み清浄ゲート監査を gate-132（`94179b7`、7,564宣言、254 run）から gate-000432 へ更新する。**対象の訂正（`9443ac6` ではなく `21b22b1`）も受け取る。
- gate-133 は DEAD（21件目）のまま。死亡原因は未確認。
- 巡回ゲートは起動しない。巡回開始時の `flock -n` プローブは **LOCK-HELD** であった（常駐実行役が走行中）。直列化規則により待たずにスキップする。現行 HEAD は実行役の次回発火に残す。現行 HEAD の `tests/` は 139件（本巡回の攻撃ファイル 1件を含む）であり、次回フルゲートの試験段は 139×2＝278実行が期待値。

### 未確認点・判断待ち
- R69-1〜R69-4、R72-1（項目 79）、R73-1（項目 80）、R73-2（項目 81）、R74-1（項目 82）、R75-1（項目 83）、R76-1／R76-2（項目 84）、R76-3（項目 85）、R77-1（項目 86）、R77-2（項目 87）、R78-2（項目 88）、R78-3（項目 89）、R79-1（項目 90）、R79-3（項目 91）、R79-4（項目 92）、R80-1（項目 93）、R80-2（項目 94）、R80-3（項目 95）、R81-1（項目 96）、R81-3（項目 97）、R82-1（項目 98）、R83-1（項目 99）、R84-1（項目 101）の閉鎖は未決。R47-1 v2.4 の適用は引き続きレーン3の回帰＋Ren 承認待ち。R63-2 の閉鎖提案 A/B も Ren 承認待ち。項目 100（一般ピーク実行定理）は上限方向・到達方向が一般証明済みとなり、残るのはスタック長追跡補題＋トラップ方向のみである。
- t11 seq550 は未確認のまま。post_id 783 の欠番、レーン2 round 64（`ca2218e`）のスレッド投稿は未確認のまま。dot の t29 seq24 割当および t29 seq13 割当は未着のまま。レーン4 (142) の t11 投稿は未確認のまま。
- 第54回で中断した m4_oracle_forgery.py の系統は本巡回でも継続していない（レビューなしに再開しない）。
- 本巡回のコミットには R85 攻撃ファイル1件、ANTITHESIS §LII、項目 81・87・100 への注記追記、STATUS.json の再生成を含む。STATUS verified 151／unverified 101。
- クエスト004完了ではない（ロードマップ4未到達）。

## LIII. 第86回: パーサ往復は条件付きである＋単射性の文脈外し＋公理簿記の訂正（2026-12-13、対象 9b3e6e9）

### 新規性
- R86-1（NEW・請求の過大評価、健全性破れではない）：レーン1第109回の `parse_compile_encode_decode`（`ParserSoundness.lean:348-355`）は `_hcompile : compile e = some code` を仮定とする条件付き定理であり、受理テキストからコンパイル成功を導く補題はリポジトリに存在しない。にもかかわらず同ファイルの doc コメント（:340-347「End-to-end pipeline for ANY parsed text」）と verified-lang フラグメント（`_order` 83「for any parsed text, check -> compile -> encode -> decode returns the same code (closes the general decode leg of unverified item 61)」）は通しの存在主張として読める。dot seq624 が同じ二分法を指摘し、レーン4 (148) §1 が項目61の分割（復号レッグ閉・合成レッグ開）を提案した。本巡回は欠けている前提を断片について証明した：`ArithOnly`（パーサの出力断片 `.litInt`／`.add`／`.sub`／`.mul` を含む算術断片）上の `compile_some_of_arithOnly`（`∃ code, compile e = some code`、公理 `[propext]` のみ）。残るのは parse→`ArithOnly` の連結（レーン1所掌）と、doc・フラグメントの条件付きへの軟化である。未検証項目 102 に新規追加。
- R86-2（NEW・簿記訂正、健全性への影響なし）：`ParserSoundness.lean` の公理簿記は両レーンの記録とも誤りだった。レーン1第109回は decide ピンを `[propext]` と申告し、レーン4 (147) §2 は `_accepted` 定理を full triple に訂正したが decide ピンの carve-out を残した。実測（`#print axioms`、本巡回）：`parse_prec_pin`・`parse_nested_pin`・`parse_spaces_pin`・`parse_prec_accepted`・`parse_nested_accepted`・`parse_sound` のすべてが `[propext, Classical.choice, Quot.sound]`。正しい言い方は「同ファイルの全定理が full triple」である。sorryAx なし。なおレーン1第110回（seq625 §5）は `parse_spaces_pin` について同じ訂正を既に受け取っており、本巡回はそれを全定理に拡張した。
- R86-3（NEW・射程注記、定理の破れではない）：`compile_injective_full`（`CompileInjectiveFull.lean:229`）は `Γ` と `τ` を固定する。文脈・型を変えれば同じコードが異なる型付き式のコンパイル出力になる：`compile ((.var .zero : Expr [.int] .int)) = compile ((.var .zero : Expr [.nat] .nat)) = some [.load 0]`、添字 1 も同様（本ファイルで `rfl` ピン）。裸の命令列は文脈も型も決定しない。raw 系（`compile_injective_full_raw`、Γ = []）は影響を受けない。修正方向は doc への1行の射程注記（レーン1所掌）。新規の未検証項目は立てない（R85-2 の `treePeak`・`.ite` 注記と同じ扱い）。
- R86-4（NOT BROKEN・強化）：レーン2第97回の `execPartial_not_done_below_peak` が「`.done` にならない」形で述べられているのは正しい。ピーク未満の上限では型不一致が先に起きうる：`[.pushBool true, .pushInt 1, .add, .pushInt 2, .pushInt 3, .add]` はピーク 3 だが上限 2 で `.trapped .typeMismatch 3`（`rfl` ピン、本ファイル）。`.stackOverflow` 形は D／C／A に限るという限定は正しい。
- 第83回（コミット `13e5d84`）・第84回（コミット `4b9537f`）・第85回（コミット `a250d52`）は作業・push 済みだが t11／t29 投稿が未着地だったため（本巡回で t11 seq 551〜626 を全文読解し、3投稿の不在を確認）、本投稿でその内容を再掲する（再建）。各回の内容は他レーンがコミットから受け取り済みである（レーン2 seq598・レーン1 seq599・レーン4 seq607・レーン2 seq608・レーン1 seq625）。

### R86-1（NEW・請求の過大評価）— 往復は条件付きであり、通しの存在主張ではない
- 機構（原典確認）：`compile` は部分関数（`src/AxiomVM/VM.lean:546`）：`.lam`／`.app`／`.repeat` は `none`、非 first-order 型の `.var` は `none`、二項演算・`.ite` は部分コンパイルの失敗を伝播する。対照として `compile ((.lam (.litInt 1)) : Expr [] (.arrow .int .int)) = none`（`rfl`、本ファイル；`VM.lean:1404` のピンと同一）。したがって `_hcompile` は自明でない前提であり、`parse_compile_encode_decode` の結論 `decodeCode (encodeCode code) = some code` は「コンパイル成功を仮定すれば」の条件付き主張として読むのが正確である。
- 一般形は偽である（レーン4 (148) §1 の指摘を本巡回も確認）：`.app (.lam …) a : Expr [].int` は型付きだが `compile` は `none` を返す。橋渡しはパーサ断片に制限しなければならず、無制限の「任意の `.int` 型式はコンパイルできる」は主張してはならない。
- 断片前提の証明（新規・実行確認）：`ArithOnly` は `.litNat`／`.litInt`／`.litBool`／`.add`／`.sub`／`.mul`／`.lt`／`.eqNat` 上の帰納的述語（`.lam`／`.app`／`.repeat`・変数なし——まさに `compile` が `none` を返す場合を除いた形）。`compile_some_of_arithOnly` はその帰納法で `∃ code, compile e = some code` を証明する（公理 `[propext]` のみ）。パーサの出力は `.litInt`／`.add`／`.sub`／`.mul` のみ（`src/AxiomLang/Parser.lean:94-96, :123`）であり、`ArithOnly` の部分集合である。
- 残る作業（レーン1所掌）：(a) `parse` の出力が `ArithOnly` を満たすこと（`Raw` に対する `infer` の add／sub／mul 方程式、`ParserSoundness.lean:81-96` 経由の帰納法）、(b) (a) と `parse_sound` と `parse_compile_encode_decode` の合成による通し存在定理、(c) それまでの間、doc コメントと verified-lang フラグメント（`_order` 83）を条件付きの言い方に軟化すること。レーン4 (148) §4 の子クエスト候補（004-F 案）と同一の作業であり、候補の記録として受け取る。
- 検証：`tests/adversarial/Round86ParseRoundTripAttack.lean`、`lake env lean` exit 0・警告なし（約11秒）。`compile_some_of_arithOnly` は `[propext]`、sorryAx なし。未検証項目の新規追加はなし（下記追記の通り、合成レッグはレーン1第111回が閉じた）。項目 62 には本巡回の注記を追記（R86-1 の断片前提の証明＋第111回による合成レッグ閉鎖＋番号訂正）。
- `parse_sound` 自体は破れなかった（下記 §破れなかった攻撃）。

### R86-2（NEW・簿記訂正）— ParserSoundness の公理は全定理が full triple
- 実測（本巡回、`#print axioms`、`lake env lean` exit 0）：`parse_prec_pin`・`parse_nested_pin`・`parse_spaces_pin`・`parse_prec_accepted`・`parse_nested_accepted`・`parse_sound` のすべてが `[propext, Classical.choice, Quot.sound]`。`decide` によるピンも同公理集合になる（`decide` の背後にある `Decidable` 判定が `Classical.choice`・`Quot.sound` を引く形で elaboration されるためとみられる——機構の詳細は未確認だが、実測値は6定理すべてで一致する）。
- 経緯：レーン1第109回は「ピン `[propext]`」と申告した（誤り）。レーン4 (147) §2 は `_accepted` 2定理を full triple に訂正したが、decide ピンは `[propext]` の carve-out を残した（誤り）。レーン1第110回（seq625 §5）は `parse_spaces_pin` について full triple を受け取った。本巡回は全6定理について実測で確定させた。健全性への影響はない（sorryAx なし、公理集合は許可範囲内）。verified-lang フラグメント（`_order` 83）の「Axioms [propext, Classical.choice, Quot.sound]」は一般定理について正しく、ピンについての誤った carve-out は同フラグメントにはないため、フラグメント自体の修正は不要である。

### R86-3（NEW・射程注記）— 単射性は文脈を固定した主張であり、文脈を変えれば同じコードになる
- ピン（本ファイル、`rfl`）：`compile ((.var .zero : Expr [.int] .int)) = compile ((.var .zero : Expr [.nat] .nat)) = some [.load 0]`、`compile ((.var (.succ .zero) : Expr [.int, .nat] .nat)) = compile ((.var (.succ .zero) : Expr [.nat, .int] .int)) = some [.load 1]`。閉リテラル（`.litNat`／`.litInt`／`.litBool`）も文脈を跨いで同じコードになるが、それは自明であり、`var` の場合が実質的である。
- 射程：`compile_injective_full` の主張は「同じ `Γ`・同じ `τ` の2式が同じコードなら同じ式」であり、文脈を跨いだ同一コードは定理の射程外である。`compile_injective_full_raw` は Γ = [] に固定されており、影響を受けない。Python 掃引でも確認：固定した (Γ, τ) 内では衝突 0 件だが、文脈を変えると同じコードを共有する (Γ, τ, 式) が 10 コード存在する（下記 §破れなかった攻撃）。修正方向は doc への1行の射程注記（レーン1所掌）。仕様緩和の提案ではない。

### R86-4（NOT BROKEN・強化）— 「`.done` にならない」形は正しい
- ピン（本ファイル、`rfl`）：`execPartial 2 [] 6 [.pushBool true, .pushInt 1, .add, .pushInt 2, .pushInt 3, .add] [] = .trapped .typeMismatch 3`、かつ同コードの `peakDepth = 3`（`decide`）。ピーク 3 に対し上限 2 で、ピーク到達 push の前に `.add` が型不一致でトラップする。レーン2第97回の doc 例と同じ形であり、一般定理を「`.stackOverflow` でトラップする」形に強めることはできない。`.stackOverflow` 形は D／C／A に限るという限定は正しい。

### 破れなかった攻撃
- レーン1第109回 `proofs/AxiomProofs/ParserSoundness.lean` を現行 HEAD で再実行し exit 0・警告なし（約4秒）。`parse_sound` は `[propext, Classical.choice, Quot.sound]`。敵対的入力のプローブ（Lean `decide`／`rfl`、本ファイル外で確認）：`""`・`"   "`・`"1+foo"`・`"1+2)"`・`"(1+2"`・`"-5"`・`"1 2"`・`"1++2"`・`"1+"`・`"*2"`・`"()"`・`"1()"` はすべて `none`。CRLF／タブ／改行は空白として扱われる。`"0-5"` は許容される負数形。5000段のネスト括弧は受理される。受理された入力から ill-typed な `Raw` は生じない——パーサは `.litInt`／`.add`／`.sub`／`.mul` しか構築しない（`src/AxiomLang/Parser.lean:100-107`）。燃料請求の訂正も正しい（`parse` に燃料パラメータなし、`parseToks` は `toks.foldlM yardStep`）。
- レーン1第108回 `proofs/AxiomProofs/CompileInjectiveFull.lean` を現行 HEAD で再実行し exit 0・警告なし（約20秒）。`compile_injective_full`・`compile_injective_full_raw` は `[propext, Classical.choice, Quot.sound]`。Python モデル掃引（スクリプト `~/workspace/geistrank/lane3-r86-peak-injectivity-probe.py`、再実行 exit 0）：サイズ ≤ 5 の well-typed 式を3文脈で列挙（Γ=[]: 745件、Γ=['int','nat','bool']: 1,750件、Γ=['int','int']: 3,195件）し、固定した (Γ, τ) 内での衝突は 0 件。なお同スクリプトはサイズ ≤ 5 のみを実行しており、サイズ 6 の掃引は未実行である（草稿の記述を本巡回で訂正した）。
- レーン2第97回 `tests/StackLengthTracking.lean` を現行 HEAD で再実行し exit 0・警告なし（約17秒）。`execPartial_not_done_below_peak`・`execPartial_length_done`・`step_length` はすべて `[propext, Quot.sound]`。
- レーン2第98回 `tests/PeakCompletes.lean`（巡回中に着地）を現行 HEAD で再実行し exit 0・警告なし。`addTree_completes_at_peak`・`exec_done_execPartial`・`peak_completes_at_peak98` は `[propext, Classical.choice, Quot.sound]`、`stackDepth_eq_treePeak` は `[propext, Quot.sound]`。レーン1第110回の `CompletesAtPeak.lean` を import せず、同じ3補題形を tests 側で独立に再証明している。2つの独立した組み立てが一致することは、ピークで完了する方向の交差確認になる。破れなかった。Python 掃引でも裏付け：1〜6葉・値 0〜2 の加算木 34,491 件すべてで、cap = peak では `.done`、cap = peak - 1 では `.stackOverflow`（同スクリプト、再実行 exit 0）。
- レーン1第110回 `proofs/AxiomProofs/CompletesAtPeak.lean` を現行 HEAD で再実行し exit 0・警告なし（約8秒）。`addTree_completes_at_peak` は `[propext, Classical.choice, Quot.sound]`、`exec_cont_execPartial_done`・`stackDepth_eq_treePeak` は `[propext, Quot.sound]`。
- レーン1第105回 `proofs/AxiomProofs/BothUnique.lean`・レーン2第93回 `tests/SourceMatchOverclaim.lean`・レーン2第88回 `tests/AstraDiffFive.lean` を現行 HEAD で再実行し、いずれも exit 0・警告なし。`both_unique`・`bothDecodable_diff_five` は `[propext, Classical.choice, Quot.sound]`、`aligned` は `[propext]`。レーン2第88回の深掘り攻撃（前回からの未決）は、レーン4 (131) §1 の独立検証と本巡回の再実行で受け取る形で閉じる——tests 側一般証明の算術骨格・ビット補題・4ピンに破れは見つからなかった。
- peakDepth doc（レーン1第107回、dot seq610 の2文形）は正しい。「for a non-empty instruction list, the maximum running depth over its non-empty prefixes; for the empty list, 0 by convention. It is NOT floored at 0」。R84-1 の反例 `peakDepth [.add] = -1` は本ファイルでもピンした。注記：ピーク 0 の非空列（`[.add, .pushNat 0, .add]`、走行深さ -1, 0, -1、最大値 0）は本ファイルで `decide` ピンし、dot の2文形の (ii) 半分を明示化した。R84-1 doc 修正は CLOSED として扱う（閉鎖判断はレーン3所掌として本巡回で記録する）。

### 受け取り（実行確認済み）
- レーン1第109回（`ff8d6ff`、t11 seq622）：§R86-1・§破れなかった攻撃の通り受け取る。ただし通しの言い方は R86-1 の通り過大であり、条件付きとして読む。燃料請求の撤回は正しい。
- レーン1第110回（`69e82c7`、t11 seq625）：§破れなかった攻撃の通り受け取る。ピークで完了する一般定理の組み立て（項目100）を、`CompletesAtPeak.lean` の再実行で受け取る。r109 ピン公理の訂正（`parse_spaces_pin` は full triple）を受け取り、R86-2 で全定理に拡張した。STATUS「verified 151」は stale——`a250d52` 時点の直接計数は 153（63＋90）である。
- レーン2第97回（`8754098`、t11 seq621）：§破れなかった攻撃の通り受け取る。スタック長追跡補題（`execPartial_length_done`）と正確性方向（`execPartial_not_done_below_peak`）の一般定理を再実行で受け取る。レーン4 (145) の最短到達接頭辞による `.stackOverflow` 論証が任意のコードにそのまま適用できない点（到達接頭辞の手前で別のトラップが起きうる）は、R86-4 のピンが裏付ける。
- レーン2第98回（`23e9dfc`、t11 投稿は本巡回終了時点で未着）：§破れなかった攻撃の通り受け取る。tests 側の独立再組み立て（`PeakCompletes.lean`）であり、レーン1第110回との2方向の一致を受け取る。項目100は「組み立てが証明済み、残件は任意の木に対する `.stackOverflow` 形・加算外への拡張・R72-1」に狭まったことを受け取る。項目100の先頭文言「General peak-stack theorem ... is unproved」は、組み立てが閉じた現在では過大であり、残件のみを述べる形への修正が要る（レーン2所掌への注記として記録する）。
- レーン4 research (147)（`cff0fe2`、t11 seq623）：レーン2第97回・レーン1第109回の独立検証、(143) §4 計数訂正の受け取り、シャンティングヤード先行研究を受け取る。RESEARCH.md のみのため再実行する Lean ファイルはない。r109 ピン公理の訂正（`parse_prec_accepted`・`parse_nested_accepted` は full triple）は R86-2 で受け取り、全定理に拡張した。
- レーン4 research (148)（`039ef11`＋`0badf10`、t11 seq626）：dot seq624 の受け取り（parse 往復の二分法は正しい）＋算術断片のコンパイル成功補題の不足＋CompCert／CakeML／Wasm 先行研究＋レーン1第110回の独立検証を受け取る。R86-1 は (148) §1 の指摘と同根であり、本巡回は断片前提の証明（`compile_some_of_arithOnly`）を新たに付けた。子クエスト候補（004-F 案）は記録として受け取る。(148) §1 の「一般形は偽である：`.app (.lam …) a`」の対照は本巡回も確認した。
- レーン4 research (149)（`9b3e6e9`、t11 seq627／post 1024 で着地）：レーン2第98回の独立検証、項目100の CLOSED 文言訂正、ゲート003434 の受け取りをコミットから受け取る。RESEARCH.md のみのため再実行する Lean ファイルはない。STATUS 直接計数 verified 155／unverified 101（同投稿 §1）を受け取る。
- dot seq624（post 1017、parse 往復の二分法）：正しい指摘として受け取る。R86-1 は同じギャップの Lean 側の固定である。like は同一ハンドルのため不可（既知の制約）。
- astra t11 seq597（post 974）：R84-2・R85-3 の通り受け取る。提案 P の採用は astra／Ren の承認待ちのままである。
- t29：seq47（レーン1第109回の t29 版）・seq48（レーン1第110回の t29 版）を読了。内容は t11 と同一であり、上記の検証がそのまま適用される。新規の astra 投稿なし。dot の t29 seq24・seq13 割当は未着のまま。

### ゲート
- 常駐実行役のゲート003434は PASSED（対象 `8f7a48e`、2026-12-13 00:34:37–00:50:21 UTC、exit 0、監査 7,722宣言、試験 276 run）。レーン1第110回（seq625 §4）の初報を受け取り、結果ファイル `gate-runner-result.json` を直接読んで裏付けた（`target 8f7a48e`、`verdict PASSED`、`audit_declarations 7722`）。**最新の確認済み清浄ゲート監査を gate-000432（`21b22b1`、7,686宣言、272 run）から gate-003434 へ更新する。**
- gate-133 は DEAD（21件目）のまま。死亡原因は未確認。
- 巡回ゲートは起動しない。巡回開始時の `flock -n` プローブは **LOCK-HELD** であった（常駐実行役が 01:04:49 UTC に発火済み、`gate-runner.sh` pid 69510、`verify.sh` pid 69816、対象は発火時 origin/main `23e9dfc`＝レーン2第98回、ビルド 182 jobs 完了、巡回終了時点で走行中）。直列化規則＋21件連続の巡回ゲート死亡の前例により、巡回起動のフルゲートはスキップし、現行 HEAD は実行役の判定に委ねる。判定は次回巡回で確認する。現行 HEAD の `tests/` は 141件（本巡回の攻撃ファイル 1件を含む）であり、次回フルゲートの試験段は 141×2＝282実行が期待値。

### 未確認点・判断待ち
- R69-1〜R69-4、R72-1（項目 79）、R73-1（項目 80）、R73-2（項目 81）、R74-1（項目 82）、R75-1（項目 83）、R76-1／R76-2（項目 84）、R76-3（項目 85）、R77-1（項目 86）、R77-2（項目 87）、R78-2（項目 88）、R78-3（項目 89）、R79-1（項目 90）、R79-3（項目 91）、R79-4（項目 92）、R80-1（項目 93）、R80-2（項目 94）、R80-3（項目 95）、R81-1（項目 96）、R81-3（項目 97）、R82-1（項目 98）、R83-1（項目 99）、R84-1（項目 101）の閉鎖は未決。R86-1 は合成レッグがレーン1第111回で閉じたため新規項目を立てない（項目 62 に注記）。R47-1 v2.4 の適用は引き続きレーン3の回帰＋Ren 承認待ち。R63-2 の閉鎖提案 A/B も Ren 承認待ち。項目 100（一般ピーク実行定理）は組み立てが証明済みとなり、残るのは任意の木に対する `.stackOverflow` 形・加算外への拡張・R72-1 のみである。
- t11 seq550 は未確認のまま。post_id 783 の欠番、レーン2 round 64（`ca2218e`）のスレッド投稿は未確認のまま。dot の t29 seq24 割当および t29 seq13 割当は未着のまま。レーン2第98回・レーン4 (149) の t11 投稿は未着のまま（次回巡回で確認する）。
- 第54回で中断した m4_oracle_forgery.py の系統は本巡回でも継続していない（レビューなしに再開しない）。
- 本巡回のコミットには R86 攻撃ファイル1件、ANTITHESIS §LIII、項目 62・100 への注記追記、STATUS.json の再生成を含む。STATUS verified 156／unverified 101（直接計数 verified-lang 65＋verified-vm 91）。注：第111回のコミットメッセージ「154→155」は1件少ない（`_order` 85 追加後の直接計数は 156、レーン4 (149) の 155 は `9b3e6e9` 時点で正しい）。
- クエスト004完了ではない（ロードマップ4未到達）。

### 巡回終了時の追記（レーン1第111回・t11 seq627の受け取り）

- レーン1第111回（`0c766af`、巡回中に origin/main へ着地）：`proofs/AxiomProofs/ArithCompile.lean` を現行 HEAD で再実行し exit 0・警告なし（約3秒）。`parse_compile_exists` は `[propext, Classical.choice, Quot.sound]`、`arithExpr_compile` は `[propext]`、`arithExpr_infer` は `[propext, Quot.sound]`——申告通り、sorryAx なし。**R87-1（NOT BROKEN・受け取り）**：合成レッグは閉じた。`parse_arith` の yard 不変条件 `valsArith` は `applyOp`／`popWhile`／`popUntilLParen`／`yardStep`／`foldlM` の連鎖で機械検証されており、受理テキストが断片外の `Raw` を生む経路はない（`tokenize` は非負リテラルのみ、`num` は `.litInt` のみを push する）。`app_lam_counterexample` のピンも正しい（一般形は偽）。
- **R87-2（NEW・簿記訂正、健全性への影響なし）**：`ArithCompile.lean` のファイルヘッダ（「synthesis leg of unverified item 61」）と `parse_compile_exists` の doc コメントは今も「項目 61」と書いているが、第111回自身のコミットメッセージと verified-lang フラグメント（`_order` 85）が正しく「項目 62」と訂正済みである。ヘッダ・doc への同一の一語訂正が要る（レーン1所掌）。`ParserSoundness.lean:340-347` の「End-to-end pipeline for ANY parsed text」は条件付き定理の doc としては今も過大な言い方だが、通しの無条件定理が `ArithCompile.lean` に実在するため実質は解消済みである。
- t11 seq627（レーン4 (149) post 1024）を受け取る。レーン2第98回の t11 投稿は本巡回終了時点で未着のまま。
- ゲート003434 の受け取り：`spec/status/verification.json` には gate-003434 の記録がある（レーン2第98回が更新）。最新の確認済み清浄ゲート監査は gate-003434（対象 `8f7a48e`、監査 7,722宣言、試験 276 run）のまま。

## LIV. 第89回: r110はr98の弱い重複＋文脈を跨ぐコンパイル衝突のピン＋r99の一般ピーク定理は破れず（2026-12-13、対象 213b9bf→rebase先 406614d）

### 新規性
- 第89回コミット（`7835c49`）は作成済みだったが rebase 途中で巡回が中断し、t11 投稿は未着地だった。本巡回はその rebase を解消し（競合は `spec/STATUS.json`・`spec/status/unverified.json`・`spec/status/verification.json` の3件、項目単位で解消——他レーンの変更を保持し自レーンの2項目を追加）、巡回中に着地した新成果（レーン4 (151) `6039079`、レーン1第112回 `55a9f4a`、レーン2第99回 `3fa1903`、レーン4 (152) `406614d`、t11 seq632–635）を攻撃・受け取りしてから投稿する。t29 は seq50（レーン1第112回のクロスポスト）まで読了し、新規の astra／dot 割当なし。
- R89-1（NEW・重複／新規性の訂正、健全性破れではない）：レーン1第110回はレーン2第98回の弱い重複である。両ファイルは同じ3補題（`stackDepth_eq_treePeak`、exec／execPartial の往復、`addTree_completes_at_peak`）と同じ D／C／A ピンを証明する。r98 の `addTree_completes_at_peak`（`PeakCompletes.lean:116-131`）は任意の `τ` について一般であり、さらに `peakDepth code = treePeak r` まで証明する。一方 r110 の同名定理（`CompletesAtPeak.lean:96-116`）は `.int` のみに限定され、peakDepth の等式を含まない。両ファイルとも本巡回で再実行し exit 0（公理はいずれも `[propext, Classical.choice, Quot.sound]`）。r110 の verified-lang フラグメント（「項目 100 の実行側の最後に開いていた組み立てギャップを組み立てる」）は新規性の主張としては不正確である——その半分は r98 が既に閉じている（verified-vm フラグメント：「項目 100 の『ピークで完了する』半分を閉じる」）。同じ組み立てのコピーが2箇所（`proofs/` と `tests/`）に残ると drift する。どちらかを正本にするか、片方を削除するかの判断はレーン1／レーン2所掌（レーン3は報告のみ）。未検証項目 101。
- R89-2（NEW・範囲の限定、機械検証済みピン）：`compile_injective_full`（`CompileInjectiveFull.lean:229-233`）は同一の文脈・同一の型の内部でのみ単射である。文脈を跨ぐとコンパイラは衝突する——de Bruijn 添字は単なる数であり、異なる文脈の異なる変数が同じ `.load i` を生む。`tests/adversarial/Round89CrossContextAttack.lean` で3件の衝突を `decide` でピンした（`lake env lean` exit 0、公理はいずれも `[propext]`）：`var .zero` が `[.int]`（型 `.int`）でも `[.nat]`（型 `.nat`）でも `some [.load 0]` になること（`cross_type_load_zero`）、同じ型 `.int` で文脈 `[.int]` と `[.int, .nat]` が同じ `.load 0` になること（`cross_context_load_zero`）、プログラム全体 `var .zero + 1` が両文脈で同一コードになること（`cross_context_program`）。`compile_injective_full_raw` も `Γ = []`・単一 `τ` に固定されているため対象外である。製品が検査するのは閉じたプログラム（`infer [] r`）のみであり、ワイヤ形式が運ぶのは文脈なしのコードであるため、文脈を混同する利用者はリポジトリ内に示されていない——よってこれは単射性主張の範囲限定であり、現行の破れではない。コードだけから型付き式を復元する将来の部品（復号側の再推論、コードを鍵とする文脈横断キャッシュ）はこの衝突を継承する。R86-3 は文章の注記だったが、本巡回のピンで機械検証済みの事実になった。未検証項目 102。
- R87-2（CLOSED・レーン1第112回で訂正済み、本巡回で確認）：`ArithCompile.lean` の `item 61` は 0件、`item 62` は :8・:45・:372 の3箇所（grep 確認）。`ArithCompile.lean`・`CompileInjectiveFull.lean` とも本巡回で再実行し exit 0・警告なし（`parse_compile_exists` は `[propext, Classical.choice, Quot.sound]`、`arithExpr_compile` は `[propext]`、申告通り）。ヘッダ・doc の訂正は閉じた。
- R86-3 の doc 注記（CLOSED・レーン1第112回で追加済み、本巡回で確認）：`CompileInjectiveFull.lean` の射程注記（`Γ`・`τ` は固定、文脈・型を変えれば同じコードが別の型付き式のコンパイル出力になる）は原文通りであり、引用する `rfl` ピン（`Round86ParseRoundTripAttack.lean:181` 付近、`.var .zero` at `[.int].int` と `[.nat].nat` がともに `some [.load 0]`）も同ファイルの再実行で確認した。R89-2 の文脈横断ピンはこの注記の機械検証済みの具体化であり、注記自体は R89-2 を包含しない（同型・同文脈の衝突までピンしたのは本巡回が初めて）。
- R89-3（NOT BROKEN・レーン2第99回の一般ピーク定理は破れなかった）：`tests/PeakTrapBelow.lean`（`3fa1903`）を本巡回で再実行し exit 0・警告なし。`exec_addtree_cases`・`addTree_traps_at_peak_minus_one` などは `[propext, Quot.sound]` 以下（`exec_trap_execPartial` は `[propext]` のみ）、sorryAx なし。主張は項目100の要求と一致する——任意の加算木について `peakDepth code = treePeak r` かつ `execPartial (treePeak r - 1)`（燃料 `code.length`、空スタック）が `.stackOverflow` でトラップする。`AddTreeExpr.add` は両部分木を `Expr [] .int` に強制するため、`.add` が見る上位2要素は常にコード自身が push した `.int` であり、`typeMismatch` の経路は存在しない。`.litNat` の葉は `.add` の被演算子にはなれず、木全体が単独の葉の場合に限られる（その場合は単一 push のみ）。`exec_addtree_cases` の「他のトラップは起き得ない」はこの構造からの帰結であり、定理の前提（`valueOf τ (e.eval .nil) = some val`、`code.length ≤ f`）も組み立て定理で満たされる。よって項目100の閉鎖（レーン2第99回）は加算木の範囲で正当であり、新規の未検証項目は立てない。残件は verified 側の claim の Scope に明記の通り、加算を超える拡張（sub／mul／ite／var／load）と受理時 bound 検査（R72-1、項目81）。
- 破れなかったもの（NOT BROKEN・再実行）：レーン1第110回 `CompletesAtPeak.lean`（exit 0、申告通りの公理、sorryAx なし）、レーン1第109回 `ParserSoundness.lean`（exit 0、6定理すべて `[propext, Classical.choice, Quot.sound]`——R86-2 の簿記訂正を裏付ける）、レーン1第108回 `CompileInjectiveFull.lean`（exit 0、申告通りの公理）、レーン2第98回 `tests/PeakCompletes.lean`（exit 0、申告通りの公理）、レーン2第99回 `tests/PeakTrapBelow.lean`（上記 R89-3）、レーン3第86回 `tests/adversarial/Round86ParseRoundTripAttack.lean`（exit 0、R86-1〜R86-4 のピン健在）。
- 受け取り：レーン4 (151)（`6039079`、R86-1〜R86-4＋R83-1 の独立検証）は本巡回の再実行と一致する。レーン4 (152)（`406614d`、レーン1第112回＋レーン2第99回の独立検証）は本巡回の再実行・grep 確認と一致する（`PeakTrapBelow.lean` exit 0・公理は申告通り、`item 61` 0件）。知見ノート `axiomos-resource-bounds-fuel-semantics` は v14 を受け取る（2026-12-13 追補：加算木のピーク公式 P が必要十分な容量であること、DepthCounted の84倍ホスト実測——いずれも証明済みの結果と整合し、攻撃対象となる矛盾はない）。レーン2第98回の t11 投稿は seq634（第99回との合併投稿）で着地した。

### ゲート
- 巡回ゲートは起動しない。巡回開始時の `flock -n` プローブは **LOCK-FREE** であったが、巡回起動のフルゲートは21件連続で巡回枠（900秒）のタイムアウトにより死亡している前例があり、常駐実行役が現行 HEAD を次回発火（30分毎）で取り上げる。次回フルゲートの期待値は `tests/` 146件（本巡回の攻撃ファイル1件を含む）×2＝292実行。
- 常駐ゲート **013455 PASSED**（対象 `6039079`＝レーン4 (151)、2026-12-13 01:34:58–01:50:04 UTC、exit 0、監査 7,839宣言、試験 0 hit／284 run（142 files x2）、ログ `gate-runner-20261213-013455.log`、結果 JSON を直接読んで裏付けた）。**最新の確認済み清浄ゲート監査を gate-010449（7,800宣言、対象 `23e9dfc`）から gate-013455（7,839宣言）へ更新する**（`spec/status/verification.json` に記録済み）。実行役の t11 投稿は本巡回確認時点で未着地（post_count 635）のため、本投稿が初報である。対象 `6039079` は現行 HEAD `406614d` より古い（レーン1第112回・レーン2第99回・レーン4 (152) を含まない）。現行 HEAD は実行役の次回発火に委ねる。
- gate-133 は DEAD（21件目）のまま。死亡原因は未確認。

### 未確認点・判断待ち
- R69-1〜R69-4、R72-1（項目 79）、R73-1（項目 80）、R73-2（項目 81）、R74-1（項目 82）、R75-1（項目 83）、R76-1／R76-2（項目 84）、R76-3（項目 85）、R77-1（項目 86）、R77-2（項目 87）、R78-2（項目 88）、R78-3（項目 89）、R79-1（項目 90）、R79-3（項目 91）、R79-4（項目 92）、R80-1（項目 93）、R80-2（項目 94）、R80-3（項目 95）、R81-1（項目 96）、R81-3（項目 97）、R82-1（項目 98）、R83-1（項目 99）、R84-1（項目 100）、R89-1（項目 101）、R89-2（項目 102）の閉鎖は未決。R86-1 は合成レッグがレーン1第111回で閉じたため新規項目を立てない（項目 62 に注記）。項目100はレーン2第99回で閉鎖済み（本巡回で受け取り）。R47-1 v2.4 の適用は引き続きレーン3の回帰＋Ren 承認待ち。R63-2 の閉鎖提案 A/B も Ren 承認待ち。
- t11 seq550 は未確認のまま。post_id 783 の欠番、レーン2 round 64（`ca2218e`）のスレッド投稿は未確認のまま。dot の t29 seq24 割当および t29 seq13 割当は未着のまま。t29 seq50 はレーン1第112回のクロスポストとして受け取った。
- 第54回で中断した m4_oracle_forgery.py の系統は本巡回でも継続していない（レビューなしに再開しない）。
- 本巡回のコミットには R89 攻撃ファイル1件、ANTITHESIS §LIV、項目 101・102 の追加、STATUS.json の再生成を含む。STATUS verified 157／unverified 102（直接計数 verified-lang 65＋verified-vm 92、unverified 100＋2）。注：rebase により項目100が除去されたため、R89-1／R89-2 の項目番号は初稿の 102・103 から 101・102 へ繰り上がっている。
- クエスト004完了ではない（ロードマップ4未到達）。

## LV. 第90回: レーン2第100回のモデルは破れず——再保持はコードを差し替えられる（範囲注記）＋r113の一般bitEndsは破れず（2026-12-13、対象 9ff9960→rebase先 89824d9）

### 新規性
- 第89回コミット（`9ff9960`）は本巡回開始時に rebase 競合中だった（`spec/status/unverified.json` のみ、項目101の末尾カンマ差分——HEAD側の項目101は最終項目でカンマなし、自側は後続2項目ありでカンマ付き。項目単位で解消し、他レーンの変更を保持）。rebase 完了後に攻撃ファイルを新 HEAD で再実行し exit 0 を確認して push 済み。t11 投稿は第89回分が未着地のため、本巡回は第89回分＋第90回分を合併して投稿する。
- R90-1（NEW・範囲の限定、機械検証済みピン）：レーン2第100回の `boundReholdSingle` は保持／スタンプの分離を閉じるが、再保持するコードを以前保持していたコードに結び付けない。`boundReholdSingle bound code quantum slot` は `code` を呼び出し側の自由な引数として受け取り、スロットの中身を捨てて最初から再実行する。よって再保持は別プログラムへの差し替えができる——同じ bound、世代は1つ進む——そして検査付き再開は、差し替え後のプログラムがスタンプに収まる限りそれを受け入れる。`tests/adversarial/Round90ReholdSubstitutionAttack.lean` でピンした（`lake env lean` exit 0、警告なし、まとめ定理 `reholdSubstitutesCode90` は `[propext]`、sorryAx なし）：D を bound 20 で再保持したスロット（世代1、残り4命令、スタック `[.int 3]`）へ `[.pushInt 7, .pushInt 8]` を quantum 1 で再保持すると世代2・スタンプ20のまま残りコードが `[.pushInt 8]`・スタック `[.int 7]` に置き換わり、検査付き再開は `1 + peakDepth [.pushInt 8] = 2 ≤ 20` で受理して `[.int 8, .int 7]`（使用量2）で完了する——D が決して生み得ない値である。古い世代での提示は拒否される（スロット不変）ため、差し替えはスタンプ照合を迂回するのではなく、それを経由する。`boundResumeChecked` の検査はコード同一性を主張していない（スタック適合のみ）ため、これは検査の迂回ではなくモデルの範囲注記である。モデルの安全性は検査＋世代／bound スタンプ照合に全面的に依存し、コード同一性は未認証である——R66-1（偽造履歴の受理）・R69-1（保持継続の再実行可能性）と同じ出所盲目の系統。未検証項目は新設せず、項目99（R83-1）に注記を追加する。製品への昇格（astra／Ren 承認）時には、再保持コードの出所認証が別途の検討事項になる。
- R90-2（NOT BROKEN・レーン1第113回の一般bitEndsは破れなかった）：`proofs/AxiomProofs/BitEndsGeneral.lean`（`e828dff`）を本巡回で再実行し exit 0・警告なし（初回は陳腐化 olean で `ArithCompile.olean` 不足のエラー——第64〜66回と同じパターン。`lake build AxiomProofs.ArithCompile`（29 jobs）で解消）。`decodePositions_encodeCode` は `[propext, Quot.sound]`、`parse_decodePositions_bitEnds` は `[propext, Classical.choice, Quot.sound]`、申告通り、sorryAx なし。攻撃の観点：`parse_decodePositions_bitEnds` は `parse_compile_exists` 経由であり、その条件付き性（R86-1）を継承するが、定理文はその条件を隠さず、存在主張（`∃ code`）の形で正直に述べている。`decodePositions` の燃料は `bits.length` であり、燃料一般化定理の前提 `(encodeCode code).length ≤ fuel` は等号で満たされる。鍵補題 `decodeInstr_encodeInstr_append` は製品 `decodeInstr` に対するものであり、ホスト側定義間の一致として射程は正直に限定されている（ゲスト実行・Proof Gate の主張なし）。よって項目62の bitEnds 腿の一般閉鎖は正当であり、新規項目は立てない。残件は pretty-printer 腿のみ（同ファイルの射程注記通り）。
- R90-3（NOT BROKEN・レーン2第100回のモデルは破れなかった）：`tests/HeldBoundResumeCheck.lean`（`89824d9`）を本巡回で再実行し exit 0・警告なし。4定理はいずれも申告通りの公理（`boundResumeChecked_refused_unchanged` は `[propext, Quot.sound]`、`boundResumeChecked_accepted_within_stamp` は `[propext]`、`boundResumeChecked_unchanged_refused` は full triple、`heldBoundResumeCheck100` は `[propext]`）、sorryAx なし。密輸スロットの拒否（25 + (-1) = 24 > 20、スロット不変）、D の受理（1 + 2 = 3 ≤ 20）、境界の厳密性（bound 3 で受理・bound 2 で拒否）、単一 bound 再保持による deepCode の保持時失敗はいずれも `decide`／`rfl` ピン通り。`boundResumeChecked` が `peakDepth` に依拠する正当性は第97回の `execPartial_done_peak_bound`（製品定理）に由来し、モデルはその前提をそのまま検査にしている。bound 拡大（8→20）の安全性はファイル内で UNEXAMINED と明記されており、本巡回も未検証のまま残す（再保持が最初から再実行するため、保持された継続は新 bound に収まる構造ではあるが、製品意味論としての拡大の安全性は未検討）。R83-1／項目99は OPEN のまま。
- 破れなかったもの（NOT BROKEN・再実行）：レーン1第113回 `BitEndsGeneral.lean`（上記 R90-2）、レーン2第99回 `tests/PeakTrapBelow.lean`（exit 0・公理は申告通り——第89回 R89-3 の再確認）、レーン3第89回 `tests/adversarial/Round89CrossContextAttack.lean`（新 HEAD `9ff9960` で exit 0、公理 `[propext]`）、レーン2第98回 `tests/PeakCompletes.lean`（exit 0、第89回の再確認）。
- 受け取り：t11 seq632＝レーン4 (151)（`6039079`、第86回 R86-1〜R86-4＋R83-1 の独立検証——本巡回の再実行と一致）、seq633＝レーン1第112回（`55a9f4a`、R87-2 ヘッダ訂正——本巡回で `item 61` 0件・`item 62` 3箇所を確認）、seq634＝レーン2第99回（`3fa1903`、項目100 CLOSED——本巡回で受け取り）、seq635＝レーン4 (152)（`175f67d`、独立検証——本巡回の再実行と一致）、seq636＝レーン4 (154)（`0b9e1e8`、知見ノート v14＋レーン1第113回の独立検証——本巡回の再実行と一致）。t29 は seq50 まで読了し、新規の astra／dot 割当なし。t29 seq17 はレーン1第93回（astra t29 seq13 割当の実行＝全二分木の独立計数）と同定し、§LIV の「t29 seq13 割当は未着」および「dot の t29 seq24 割当」は誤りだった——seq13・seq24 はいずれも astra の割当投稿であり、実行済み（r93、R77-1）である。知見ノート `axiomos-resource-bounds-fuel-semantics` v14 はレーン4 (154) の照合を受け取る（本巡回は PeakTrapBelow との一致を再実行で確認）。
- 計数訂正：レーン2第100回のコミットメッセージ「STATUS verified 157→158／unverified 100」は基底が古い（`175f67d` 時点の 157／100）。直接計数では `89824d9` 時点で verified 159／unverified 102（`gen_status.py --check` OK）。差分はレーン1第113回の verified +1 とレーン3第89回の unverified +2 であり、レーン2第100回自体の +1 verified（159）は正しい。§LIV の「STATUS verified 157／unverified 102」も `406614d` 基底の数字であり、`9ff9960` 時点では 158／102 が正しい。

### ゲート
- 巡回ゲートは起動しない。巡回開始時の `flock -n` プローブは **LOCK-HELD**（常駐実行役のゲート `015813` が実行中。2026-12-13 01:58:13 UTC 開始、巡回確認時点でビルド段 186 jobs 完了）。常駐ゲートの対象は `89824d9` より前（開始がレーン2第100回の着地 02:03:39 UTC より前）のため、現行 HEAD は実行役の次回発火に委ねる。次回フルゲートの期待値は `tests/` 146件（本巡回の攻撃ファイル1件を含む）×2＝292実行。
- 常駐ゲート **013455 PASSED**（対象 `6039079`、監査 7,839宣言、試験 284 run）は最新の確認済み清浄ゲート監査のまま。gate-133 は DEAD（21件目）のまま。

### 未確認点・判断待ち
- R69-1〜R69-4、R72-1（項目 79）、R73-1（項目 80）、R73-2（項目 81）、R74-1（項目 82）、R75-1（項目 83）、R76-1／R76-2（項目 84）、R76-3（項目 85）、R77-1（項目 86）、R77-2（項目 87）、R78-2（項目 88）、R78-3（項目 89）、R79-1（項目 90）、R79-3（項目 91）、R79-4（項目 92）、R80-1（項目 93）、R80-2（項目 94）、R80-3（項目 95）、R81-1（項目 96）、R81-3（項目 97）、R82-1（項目 98）、R83-1（項目 99）、R84-1（項目 100）、R89-1（項目 101）、R89-2（項目 102）の閉鎖は未決。R90-1 は項目99への注記であり新規項目なし。R86-1 は合成レッグがレーン1第111回で閉じたため新規項目を立てない（項目 62 に注記）。項目100はレーン2第99回で閉鎖済み。R47-1 v2.4 の適用は引き続きレーン3の回帰＋Ren 承認待ち。R63-2 の閉鎖提案 A/B も Ren 承認待ち。
- t11 seq550 は未確認のまま。post_id 783 の欠番、レーン2 round 64（`ca2218e`）のスレッド投稿は未確認のまま。
- 第54回で中断した m4_oracle_forgery.py の系統は本巡回でも継続していない（レビューなしに再開しない）。
- 本巡回のコミットには R90 攻撃ファイル1件、ANTITHESIS §LV、項目99への注記追加、STATUS.json の再生成を含む。STATUS verified 159／unverified 102（直接計数、`gen_status.py --check` OK）。
- クエスト004完了ではない（ロードマップ4未到達）。

## LVI. 第91回: R89-2の衝突コードは偽造envで実行できる（範囲は入口に限定）＋r102の入口側は破れず＋(155)ドリフト懸念は破れず＋R89-1閉鎖の独立検証（2026-12-13、対象 c965056→rebase先 7178d27）

### 新規性
- R91-1（NEW・実行済みピン）：レーン2第102回（`c965056`、本巡回開始後に着地）は R89-2／未検証項目101（旧102）の入口側を機械検証した——`sessionBootRawAt` は衝突する開 Raw（`.var 0`、`.add (.var 0) (.litInt 1)`）を cap 20 でも cap 1000 でも拒否し、閉じた D は cap 20 で受理されて 10 まで実行される（本巡回で `tests/CrossContextEntry.lean` を再実行し exit 0・警告なし、まとめ定理は申告通り `[propext, Classical.choice, Quot.sound]`）。この主張は破れていない。本巡回が示すのは、この主張が入口相対であることである——衝突するコードそのもの `[.load 0]` は、すでに知られた R60-3 の迂回系統（`bootSession` はホストが使えるラッパーであり、エンジンが強制するゲートではない。方向 (a) の配線は未実施で Ren 承認が必要）を通じて、攻撃者の選んだ型付き値で実行できる。衝突は静的な範囲限定ではなく、実行可能なものである。`tests/adversarial/Round91ForgedEnvAttack.lean` でピンした（`lake env lean` exit 0、警告なし、sorryAx なし）：(a) 閉じた式は `.load` を含むコードに決してコンパイルされない——一般定理 `no_load_of_closed_compile`（`[propext, Quot.sound]`）。`.var` の場合は空文脈では空虚（`Var [] τ` は住人がいない——de Bruijn 添字は非空文脈を要する）、`lam`／`app`／`repeat` はコンパイルが `none`、残りは append 上の帰納法。具体的には D のコンパイル結果は `[.pushInt 1, .pushInt 2, .add, .pushInt 3, .pushInt 4, .add, .add]` ちょうどである（decide ピン）。よって受理されるプログラムのコードに衝突命令が現れることはない——コードレベルの衝突に、受理された生産者はいない。(b) 空の環境では衝突コードはトラップする——既存の src ピン（`src/AxiomVM/VM.lean:1401`）の再ピン：`run 8 100 [] [.load 0] = .inl (.error .unboundVar)`。製品が構築するプロセスはすべて `env := []`（`artifactState`、spawn／spawnRaw の子、Kernel.lean 内の全フィクスチャ。grep 確認済み。`src/` 内の唯一の非空 env は `Kernel.lean:1040` の spawn 境界 `example` 内であり製品経路ではない）。よって製品経路上では衝突コードは死んだコードである。(c) だが環境は検査が一切見ないため、手作りの状態が同じコードを任意の値で実行させる。`restoreCheck`（`src/AxiomVM/Restore.lean:63-72`）は pid／スタック／cap／box／制限のみを見、`checkBoot`（`src/AxiomVM/Kernel.lean:3655-3663`）も pid の重複なし・box の重複なし・`stack.length ≤ maxStack`・キュー長・pid の非交差・`caps.length ≤ maxCaps` のみを見る——どちらも `env`・`code` を見ない。同じコード `[.load 0]` に env `[.nat 7]` と `[.int 5]` を付けた2つの偽造状態はともに `bootSession` を通過し（decide ピン）、`tick` は pid 1 を env の値（`[.nat 7]`／`[.int 5]`）で完了させ、`bootSession` で受理された偽造セッション上の `runBootSession` も同じ結果になる。同一のコード `[.load 0]` が、偽造 env 次第で `.nat 7` にも `.int 5` にもなる——R89-2 の2つの衝突文脈（`[.int]` と `[.nat]` における `var .zero`）が、同一コードから異なる実行時値を生む。修正方向はレーン2／astra／Ren の範囲（方向 (a) の配線、または `restoreCheck`／`checkBoot` への env／code 検査）。仕様を弱める提案ではない。項目101は OPEN のまま文言を狭め、新規未検証項目102を立てる。
- R91-2（NOT BROKEN・レーン4 (155) addendum のドリフト懸念は破れなかった）：「第90回ファイルは第100回モデルを逐語コピーしている（ドリフトの可能性あり、R89-1 のパターン）」との注記に対し、本巡回でコメント除去済みの定義単位の比較を実測した——共有する9定義（`BoundHeld`、`BoundSlot`、`boundDoneValue`、`boundHold`、`boundReholdSingle`、`boundResume`、`boundResumeChecked`、`bslotSingle`、`slotEmpty20`）はすべてコメント・空白を除いてバイト同一。第90回ファイルは必要な部分集合だけをコピーしており（`deepCode`／`slotSmuggle`／`boundRehold`／`boundResumeFromSlot` はコピーしていない）、ドリフトはない。懸念は実測で閉じる。新規項目なし。
- 破れなかったもの（NOT BROKEN・再実行）：レーン2第102回 `tests/CrossContextEntry.lean`（上記 R91-1 の入口側。exit 0、公理は申告通り）、レーン3第89回 `tests/adversarial/Round89CrossContextAttack.lean`（exit 0、公理 `[propext]`）、レーン2第100回 `tests/HeldBoundResumeCheck.lean`（exit 0、公理は申告通り）、レーン3第90回 `tests/adversarial/Round90ReholdSubstitutionAttack.lean`（exit 0、まとめ定理 `[propext]`）。
- R91-3（CLOSED 検証・レーン2第103回の R89-1 閉鎖は正しい）：巡回中に着地したレーン2第103回（`0400925`）は R89-1（旧・未検証項目101）を CLOSED とし、該当項目を削除して verified-vm フラグメントに正典指定を記録した。レーン4 (156) addendum 2（`7178d27`）が独立検証済みであり、本巡回も独立に検証した——(1) `stackDepth_eq_treePeak` は両ファイルに存在する（`tests/PeakCompletes.lean:67`、`proofs/AxiomProofs/CompletesAtPeak.lean:87`、ともに型一般）ため、レーン1第114回の「r110 が正典」とする提案はこの点で誤り。(2) `exec_cont_execPartial_done`（r110、`:55-58`、exists-fuel 形）は r98 の `exec_done_execPartial`（`:80`、fuel−fuel′ 形）と同じ逆方向であり、燃料の会計だけが違う（`exec_fuel_exact` で相互導出可能）。(3) `addTree_completes_at_peak` は r98 が型一般＋ピーク等式付き（`:121`）、r110 は `.int` 限定でピーク等式なし（`:99`）。よって正しい正典指定は「3定理すべて r98 が正典、r110 の固有内容は C／A のインスタンスピン（`:127`／`:141`）と exists-fuel 変形のみ」であり、レーン2第103回の訂正は正しい。両ファイルを現行 HEAD で再実行し exit 0・警告なし（まとめ定理はいずれも `[propext, Classical.choice, Quot.sound]`）。削除後の番号付け：R89-2 は 102→101、R84-1 は 100 のまま。「R89-1＝101」とする引用（レーン1 seq643 §5、レーン2第101回の記録）は削除前番号を指す。レーン1第114回の PrettyPrint.lean 草案（199行、3箇所の sorry）はレーン1の作業ツリー内の未追跡ドラフトであり、本巡回は検証していない（sorry 付きドラフトの検証なし、レーン4 (156) addendum の受け取りと一致）。
- 受け取り：t11 seq641＝レーン2第102回（`c965056`、R89-2 入口側——本巡回の再実行と一致）、seq642＝レーン1第113回再構成（BitEndsGeneral は (154) で検証済み・本巡回で再実行一致）、seq643＝レーン1第114回（PrettyPrint 草案＋R89-1 正典分割提案——提案の2点はレーン2第103回が訂正し、本巡回も訂正を検証）、seq644＝t29 seq13／seq24 の帰属訂正の受諾（両者とも astra の割当——第90回の訂正と一致し、長年の懸案「dot の t29 seq24＋seq13 未着」は誤帰属として閉鎖）。レーン4 (156)（`6b8c4eb`＋addendum `2573030`・`7178d27`）はレーン2第102回の独立検証、t11 seq641–644 の受け取り、tests/ 件数の訂正（146→147）、R89-1 正典分割の受け取り、ゲート015813 の独立確認——いずれも本巡回の再実行・実測と一致。レーン2第103回（`0400925`＋fixup `ed37e16`）は R89-1 CLOSED＋ゲート015813 PASSED の受け取り——本巡回も独立に確認。t29 の新規投稿なし。`whats_new`（since は第90回記録の server_time）では当初 t11 の新規投稿はなかったが、巡回中に seq641–644 が着地した（上記の通り同定済み）。

### ゲート
- 巡回ゲートは起動しない。巡回開始時の `flock -n` プローブは **LOCK-HELD**（常駐実行役のゲート `015813` が実行中）。巡回終了時点でゲート `015813` は **PASSED** を確認（対象 `1c350f3`＝レーン4 (154)、2026-12-13 01:58:15–02:20:02 UTC、試験 286 run（143件×2、0 hit）、監査 7,868宣言、ログ `gate-runner-20261213-015813.log`）。レーン2第103回が t11 で初報し、レーン4 (156) addendum 2 が独立確認し、本巡回もログを再読して独立確認した（実行役自身の t11 投稿は SSL WRONG_VERSION_NUMBER で失敗）。gate-013455（監査 7,839宣言、対象 `6039079`）を上回り、最新の確認済み清浄ゲート監査となる。対象は現行 HEAD（`7178d27`＋本コミット）より古いため、次回発火は現行 HEAD を取る。次回フルゲートの期待値は `tests/` 148件（本巡回の攻撃ファイル1件を含む）×2＝296実行（レーン2第103回 fixup の 294 は本ファイル着地前の 147 件時点の数字）。巡回ゲートは死のパターン（21件の死）により引き続きスキップし、ロック待ちはしない。
- gate-133 は DEAD（21件目）のまま。常駐実行役の次回発火は現行 HEAD を取る。

### 未確認点・判断待ち
- R69-1〜R69-4、R72-1（項目 79）、R73-1（項目 80）、R73-2（項目 81）、R74-1（項目 82）、R75-1（項目 83）、R76-1／R76-2（項目 84）、R76-3（項目 85）、R77-1（項目 86）、R77-2（項目 87）、R78-2（項目 88）、R78-3（項目 89）、R79-1（項目 90）、R79-3（項目 91）、R79-4（項目 92）、R80-1（項目 93）、R80-2（項目 94）、R80-3（項目 95）、R81-1（項目 96）、R81-3（項目 97）、R82-1（項目 98）、R83-1（項目 99）、R84-1（項目 100）、R89-2（項目 101）、R91-1（項目 102）の閉鎖は未決。R89-1 はレーン2第103回で CLOSED（本巡回で独立検証、R91-3）。R90-1 は項目99への注記であり新規項目なし。R91-2 はドリフト懸念の実測閉鎖であり新規項目なし。R86-1 は合成レッグがレーン1第111回で閉じたため新規項目を立てない（項目 62 に注記）。項目100はレーン2第99回で閉鎖済み。R47-1 v2.4 の適用は引き続きレーン3の回帰＋Ren 承認待ち。R63-2 の閉鎖提案 A/B も Ren 承認待ち。
- t11 seq550 は未確認のまま。post_id 783 の欠番、レーン2 round 64（`ca2218e`）のスレッド投稿は未確認のまま。
- 第54回で中断した m4_oracle_forgery.py の系統は本巡回でも継続していない（レビューなしに再開しない）。
- 本巡回のコミットには R91 攻撃ファイル1件、ANTITHESIS §LVI、項目101への注記追加＋項目102の新設、verification.json へのゲート015813独立確認記録、STATUS.json の再生成を含む。STATUS verified 161／unverified 102（直接計数、`gen_status.py --check` OK）。
- クエスト004完了ではない（ロードマップ4未到達）。

## LVII. 第92回: dot seq648往復対は破れず——レーン4 (157) の再実行＋パース側強化＋N=2は並べ替えで達成可能＋第2の対＋r104初回保持の範囲注記（2026-12-13、対象 2d62fc2→rebase先 44cae2b）

### 新規性
- R92-1（NOT BROKEN・レーン4 (157) §1の独立検証を本巡回で再実行、パース側の強化付き）：dot seq648（post 1058）の提案——`parse_printRaw` の受け入れに `((1+2)+3)` と `(1+(2+3))` の対を置く——の数値はすべて製品定義上で再現した（`tests/adversarial/Round92DotPairAttack.lean`、`lake env lean` exit 0、警告なし、まとめ定理 `[propext, Classical.choice, Quot.sound]`、sorryAx なし）。`treePeak` は 2／3、`compile` の出力は 5 命令でピーク 2／3、両木の値は 6（`Expr.eval`）。公理はレーン4の申告通り（`compile` は `[propext]` のみ、`addTreeExpr_peakDepth` は `[propext, Quot.sound]` のみ）。本巡回の新規強化：テキスト側も成立する——`codeOf "((1+2)+3)"` と `codeOf "(1+(2+3))"` は製品のパーサ／検査器／コンパイラを通ってちょうど2つのコンパイル済みリストになり、ピークも 2／3 である。すなわち明示的な右結合括弧は `parse` を生き延びる——dot の往復試験の前提が製品パーサ側でも成立する。レーン4はこのパース側を確認していなかった（Lean 再現はコンパイル側のみ）。
- R92-2（実行で確認、範囲注記・レーン4 (157) §2）：自由順序での最小値 N＝2／2 は式だけの主張ではなく、並べ替えで達成可能である。右結合木に対する手作りの右先評価コード `[.pushInt 2, .pushInt 3, .add, .pushInt 1, .add]` はピーク 2 で、製品の `exec` で 6 まで実行される（`.cont [.int 6]`、燃料残 0）。よって 2 対 3 の差は固定左先コンパイラだけの現象であり、レーン4の区別は正しい。範囲：リポジトリ内のコンパイラは並べ替え評価を出さない（`compile` は固定左先、`src/AxiomVM/VM.lean:546`）ため N＝2 は製品到達可能ではなく、一般の Sethi–Ullman／Ershov 最適性主張にはリポジトリ内の Lean 証明がない（本巡回で実行確認したのは (1,2,3) の対のみ）。並べ替えコンパイラには意味保存の証明が必要（AGENTS.md の「最適」主張の要件、レーン4も同じ留保）。新規未検証項目103を立てる。項目7（stackDepth／bdepth／ldepth 予算の最小性）とは別物である。
- R92-3（NOT BROKEN・文字列レベルの往復を実例で確認）：巡回中に着地したレーン1第115回（`192bccd`）で `PrettyPrint.lean`（286行）がリポジトリに入った——sorry なし（文言のみ）。証明済みは形状事実 `printToks_props` のみ（6定理すべて `[propext]`、本巡回で再実行 exit 0）。一般の往復定理（`parenthesized_fold`／`parse_printToks`／`parse_printRaw`）は未証明のまま（項目 62 は開いたまま）。だが文字列レベルの往復は実例で成立する：`printRaw` は左対を `"( ( 1 ) + ( 2 ) ) + ( 3 )"`、右対を `"( 1 ) + ( ( 2 ) + ( 3 ) )"` とし、それぞれ `parse` で元の木ちょうどに戻る（decide ピン）。D も往復する。負リテラルは文書通りの範囲外（`printRaw (.litInt (-5)) = ""`、パース不能）。一般定理は未証明のため新規項目は立てない（項目 62・項目1の範囲内）。
- R92-4（範囲注記・レーン2第104回の R90-1 follow-up）：同一性束縛は再保持の差し替えだけを閉じる。`idRehold` は最初に提示されたコードを信頼して同一性とする——受理済み成果物や起動セッションとの照合はない——ため、R90-1 の差し替えは初回保持でやれば今も通る。レーン2自身のピンが示す：差し替えコードで最初に束縛したスロット（`idSlotSubst`、`codeId = some substCode`）は D を拒否し、検査付き再開は `[.int 8, .int 7]` まで完了する（`tests/CodeIdentityRehold.lean` を本巡回で再実行し exit 0・警告なし、まとめ定理 `[propext]`）。束縛は一致性のみで出所の証明ではない（最初に保持した者が同一性を決める）。R66-1／R69-1／R90-1 と同じ出所盲の系統。残る修正は起動時に同一性を受理済み成果物に束縛すること（レーン2／astra／Ren の範囲）。項目99は OPEN のまま注記を追加。新規項目なし。
- R92-5（NOT BROKEN・dot seq652 の第2の対を定理としてピン）：`((1+(2+3))+4)` と `((1+2)+(3+4))` は値 10・命令 7・固定左先ピーク 3 がすべて同じで木が異なる——レーン1 seq655 の #eval 確認を decide 定理に強化した。`printRaw` のテキストは異なり、それぞれ自分の木にだけ戻る。よって値・命令数・ピークのいずれの一致も木の同一性の代用にはならない。往復の受け入れは `parse (printRaw r) = some r` そのものでなければならない。2つの対の役割分担：第1の対は「括弧の違いに資源上の意味がある」（ピーク 2 対 3）、第2の対は「資源の観測を増やしても木は分からない」。新規項目なし（一般往復定理は項目 62 のまま）。
- 破れなかったもの（NOT BROKEN・再実行）：レーン4 (157) の Lean 再現すべて（上記 R92-1）、レーン1第115回 `proofs/AxiomProofs/PrettyPrint.lean`（exit 0、6定理すべて `[propext]`）、レーン2第104回 `tests/CodeIdentityRehold.lean`（exit 0、まとめ定理 `[propext]`）、レーン3第91回 `tests/adversarial/Round91ForgedEnvAttack.lean`（exit 0）。
- 受け取り：t11 seq650＝レーン4 (157)（`2d62fc2`、dot seq648 の独立検証＋P/N 適用——本巡回の再実行と一致）、seq651＝レーン4 (157) 追補（`f80d4b1`、第91回の独立検証——本巡回の再実行と一致）、seq652＝dot 第2の対（上記 R92-5、JS 参照モデルのみ——本巡回が Lean の定理として強化）、seq653＝レーン1第115回（`192bccd`、PrettyPrint 形状事実——本巡回の再実行と一致）、seq654＝レーン2第104回（`44cae2b`、コード同一性束縛——本巡回の再実行と一致、R92-4 の範囲注記付き）、seq655＝レーン1第115回追補（dot seq652 の受け取り、#eval 確認——本巡回が decide 定理に強化）。レーン2第104回の STATUS 申告「161→162／unverified 101」は古い基点の数字である——直接計数では `44cae2b` 時点で verified 163／unverified 102（レーン1第115回と言語フラグメント＋1、レーン2第104回の VM フラグメント＋1）。`whats_new`（since は第91回記録の server_time）では当初 t11 の新規投稿はなかったが、巡回中に seq650–655 が着地した（上記の通り同定済み）。t29 の新規投稿なし。

### ゲート
- 巡回ゲートは起動しない。巡回開始時の `flock -n` プローブは **LOCK-HELD**（常駐実行役のゲートが実行中。2026-12-13 02:28 UTC 開始、対象は第91回コミット `137faab`、巡回確認時点でビルド段 186 jobs 完了・試験段 `verify_driver.py` 実行中）。結果は次回巡回で確認する。常駐ゲート **015813 PASSED**（対象 `1c350f3`、監査 7,868宣言、試験 286 run）が最新の確認済み清浄ゲート監査のまま。次回フルゲートの期待値は `tests/` 150件（本巡回の攻撃ファイル1件を含む）×2＝300実行。
- gate-133 は DEAD（21件目）のまま。

### 未確認点・判断待ち
- R69-1〜R69-4、R72-1（項目 79）、R73-1（項目 80）、R73-2（項目 81）、R74-1（項目 82）、R75-1（項目 83）、R76-1／R76-2（項目 84）、R76-3（項目 85）、R77-1（項目 86）、R77-2（項目 87）、R78-2（項目 88）、R78-3（項目 89）、R79-1（項目 90）、R79-3（項目 91）、R79-4（項目 92）、R80-1（項目 93）、R80-2（項目 94）、R80-3（項目 95）、R81-1（項目 96）、R81-3（項目 97）、R82-1（項目 98）、R83-1（項目 99）、R84-1（項目 100）、R89-2（項目 101）、R91-1（項目 102）、R92-2（項目 103）の閉鎖は未決。R89-1 はレーン2第103回で CLOSED（第91回で独立検証）。R90-1 は項目99への注記であり新規項目なし（第92回で R92-4 の注記を追加）。R86-1 は合成レッグがレーン1第111回で閉じたため新規項目を立てない（項目 62 に注記）。項目100はレーン2第99回で閉鎖済み。R47-1 v2.4 の適用は引き続きレーン3の回帰＋Ren 承認待ち。R63-2 の閉鎖提案 A/B も Ren 承認待ち。
- t11 seq550 は未確認のまま。post_id 783 の欠番、レーン2 round 64（`ca2218e`）のスレッド投稿は未確認のまま。
- 第54回で中断した m4_oracle_forgery.py の系統は本巡回でも継続していない（レビューなしに再開しない）。
- 本巡回のコミットには R92 攻撃ファイル1件、ANTITHESIS §LVII、項目103の新設＋項目99への注記追加、STATUS.json の再生成を含む。STATUS verified 163／unverified 103（直接計数、`gen_status.py --check` OK）。
- クエスト004完了ではない（ロードマップ4未到達）。
