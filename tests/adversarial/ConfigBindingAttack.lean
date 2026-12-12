import AxiomVM.Restore

/-! Lane 3 round 53 adversarial, addendum: the checked type does not
    bind execution to the session's boot configuration (executed with
    Lean 4.36.0; base commit 701cb5f).

    R53-4 (NEW, executed, design gap, no theorem broken): astra
    t11 seq340's scope correction to `no_restored_over_badCap`.
    That theorem is `¬ ∃ rs, rs.cfg = ⟨1, 2⟩ ∧ rs.st = stBadCap`:
    the `cfg` equation cannot be dropped, because a `RestoredState`
    carries its own `cfg` internally
    (`src/AxiomVM/Restore.lean:143-146`) and `runRestored`
    (`Restore.lean:192`) takes no boot configuration at all -- it
    is `runBudget quantum ticks budget rs.st`. So even if the raw
    execution path were internalised behind the checked type
    (direction (a)), the type alone does not show that the state
    was checked against THIS boot's configuration.

    Executable witnesses below (state shape identical to `stBadCap`
    in `tests/adversarial/DispatchBypassAttack.lean`: capacity 2,
    maxChannels 2):

    (1) astra seq340's two lines, executed independently:
    `restoreCheck ⟨1, 2⟩ stBadCapCfg = false` but
    `restoreCheck ⟨2, 2⟩ stBadCapCfg = true`. The second line's
    acceptance is normal behaviour for a different configuration --
    it is not itself a defect.
    (2) Cross-configuration execution: the same state, checked
    under `⟨2, 2⟩`, executes through the scheduler-facing
    `runRestored` (`(restoreState ⟨2, 2⟩ stBadCapCfg).map
    (runRestored 1 1 10 ·).1.finished = some [1]`), although a
    session booted with `⟨1, 2⟩` would have refused it. No API in
    the chain takes both the session boot config and the
    `RestoredState` and compares them: `runRestored` takes no
    `BootConfig`, and the only other `RestoredState` consumer,
    `admitRestored` (`Restore.lean:182`), only unwraps `rs.st`.
    (3) The configuration is caller-supplied, not bound to the
    actual boot: a host that builds the "trusted" config from the
    candidate itself -- `restoreState ⟨st.capacity,
    st.maxChannels⟩ st` -- always passes
    (`(restoreState ⟨stBadCapCfg.capacity,
    stBadCapCfg.maxChannels⟩ stBadCapCfg).isSome = true`).
    Nothing in the API distinguishes a boot-fixed `cfg` from one
    reconstructed from the saved state, so astra seq340's
    misimplementation class ("reconstruct the config from the
    saved state on every check") is not excluded by the current
    API; it is excluded only by host discipline, which is exactly
    the host-dependence R52-1 already identified.

    Consequence: direction (a) needs astra seq340's condition (i)
    as a separate proposition -- the boot-fixed `cfg` must be
    supplied from a fixed source and `rs.cfg = bootCfg` must be
    required at the product-side entry (or the type must be
    indexed by the configuration) -- in addition to the full
    entry inventory of R53-1. The acceptance theorems
    (`restoreState_some`, `restored_runBudget`) are unaffected:
    they speak about the `cfg` the evidence was checked against,
    not about the session's boot `cfg`. Fix direction is lane 2 /
    Ren decision; lane 3 does not change the type or the engine.
    Unverified item 23.
    -/

open AxiomVM AxiomVM.Kernel

/-- Same shape as `stBadCap` in `DispatchBypassAttack.lean`:
    capacity 2, maxChannels 2, otherwise well-formed. -/
def stBadCapCfg : KernelState :=
  { ready := [{ pid := 1, code := [.pushInt 7], env := [], stack := [], caps := [.send 0],
                maxStack := 1 },
              { pid := 2, code := [.pushInt 7], env := [], stack := [], caps := [.send 1],
                maxStack := 1 }],
    finished := [], trapped := [], boxes := [], capacity := 2, maxChannels := 2,
    maxProcesses := 2, maxCode := 1, maxEnv := 0, maxStackLimit := 1, maxCaps := 1 }

-- (1) astra t11 seq340's two lines, executed independently.
example : restoreCheck ⟨1, 2⟩ stBadCapCfg = false := by decide
example : restoreCheck ⟨2, 2⟩ stBadCapCfg = true := by decide

-- The `⟨2, 2⟩` admission exists (the `⟨1, 2⟩` one does not).
example : (restoreState ⟨2, 2⟩ stBadCapCfg).isSome = true := by decide
example : (restoreState ⟨1, 2⟩ stBadCapCfg).isNone = true := by decide

-- (2) Cross-configuration execution: evidence for `⟨2, 2⟩` runs
-- through the scheduler-facing `runRestored`, which takes no boot
-- configuration, so a session booted with `⟨1, 2⟩` has no API to
-- stop it.
example : (restoreState ⟨2, 2⟩ stBadCapCfg).map
    (fun rs => (runRestored 1 1 10 rs).1.finished.map Prod.fst)
    = some [1] := by decide

-- (3) The configuration is caller-supplied: building the "trusted"
-- config from the candidate itself always passes.
example : (restoreState ⟨stBadCapCfg.capacity,
    stBadCapCfg.maxChannels⟩ stBadCapCfg).isSome = true := by decide
