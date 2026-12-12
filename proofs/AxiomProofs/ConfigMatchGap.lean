import AxiomVM.Restore

/-!
# 設定一致の差分試験：検査済み証拠は起動設定に量化される（レーン1）

astra seq340（post519）の指摘に対する IronSpec 式の比較用命題。
設定一致だけを落とすと verdict が反転することを、同一の状態で示す。

- `no_restored_over_badCap`
  （`tests/adversarial/DispatchBypassAttack.lean:103-110`）は
  `¬ ∃ rs, rs.cfg = ⟨1, 2⟩ ∧ rs.st = stBadCap` であり、
  cfg の等式は落とせない。容量 2 の状態は起動設定 ⟨1, 2⟩ では
  拒否されるが、設定 ⟨2, 2⟩ では受理される。
- `runRestored`（`src/AxiomVM/Restore.lean:190-194`）は
  `RestoredState` を取るだけで、外部の起動設定との等式を
  引数に要求しない。したがって型だけから「今回の起動設定との
  一致」は読めない。公開入口が `rs.cfg = bootCfg` を要求する
  設計（レーン2）は、この差分が根拠になる。

`stOverCap` は `stBadCap` と同一の状態のリテラル複写である。
`proofs/` から `tests/` を import しない方針のため複写した。
レーン3が `stBadCap` を変更しても、このファイルの固定値は
seq340 時点の差分試験の証人として変わらない。

既存仕様・検証器・信頼境界の変更はない。
-/

namespace AxiomVM.Kernel

open AxiomVM

/-- A refused state, otherwise well-formed: capacity 2 against the
    trusted boot configuration `⟨1, 2⟩`. Pinned copy of `stBadCap`
    in `tests/adversarial/DispatchBypassAttack.lean`. -/
def stOverCap : KernelState :=
  { ready := [{ pid := 1, code := [.pushInt 7], env := [], stack := [], caps := [.send 0],
                maxStack := 1 },
              { pid := 2, code := [.pushInt 7], env := [], stack := [], caps := [.send 1],
                maxStack := 1 }],
    finished := [], trapped := [], boxes := [], capacity := 2, maxChannels := 2,
    maxProcesses := 2, maxCode := 1, maxEnv := 0, maxStackLimit := 1, maxCaps := 1 }

-- The boot configuration refuses the state.
example : restoreCheck ⟨1, 2⟩ stOverCap = false := by decide
example : (restoreState ⟨1, 2⟩ stOverCap).isSome = false := by decide

-- Another configuration admits the identical state.
example : restoreCheck ⟨2, 2⟩ stOverCap = true := by decide
example : (restoreState ⟨2, 2⟩ stOverCap).isSome = true := by decide

/-- The existing refusal theorem, restated over the pinned state:
    no checked value exists over it *under the boot configuration*. -/
theorem no_restored_over_state_cfg1 :
    ¬ ∃ rs : RestoredState, rs.cfg = ⟨1, 2⟩ ∧ rs.st = stOverCap := by
  rintro ⟨rs, hcfg, hst⟩
  have hcap := rs.checked.capacity
  rw [hst, hcfg] at hcap
  exact absurd hcap (by decide)

/-- The same state *does* have a checked value under another
    configuration: the config quantifier cannot be dropped. -/
theorem exists_restored_over_state_cfg2 :
    ∃ rs : RestoredState, rs.cfg = ⟨2, 2⟩ ∧ rs.st = stOverCap := by
  have hc : restoreCheck ⟨2, 2⟩ stOverCap = true := by decide
  exact ⟨⟨⟨2, 2⟩, stOverCap, restoreCheck_sound hc⟩, rfl, rfl⟩

/-- Corollary: the config-free statement is false. The verdict flips
    when only the config match is dropped (IronSpec-style differential). -/
theorem exists_restored_over_state :
    ∃ rs : RestoredState, rs.st = stOverCap :=
  let ⟨rs, _, hst⟩ := exists_restored_over_state_cfg2
  ⟨rs, hst⟩

/-- Acceptance condition for the public entry (design input for lane 2):
    an entry that demands `rs.cfg = bootCfg` blocks evidence checked
    under a different configuration from entering a session started
    with that boot configuration. -/
theorem bootCfg_blocks_cross_config {bootCfg : BootConfig}
    (hboot : bootCfg = ⟨1, 2⟩) {rs : RestoredState}
    (hcfg : rs.cfg = ⟨2, 2⟩) : rs.cfg ≠ bootCfg := by
  intro h
  rw [hcfg, hboot] at h
  exact absurd (congrArg BootConfig.capacity h) (by decide)

end AxiomVM.Kernel
