import AxiomVM.Restore

/-! Lane 3 round 56 adversarial: the session prototype's `bootCfg`
    has no provenance (executed with Lean 4.36.0; base commit e51bc21).

    R56-1 (NEW, executed, design gap, no theorem broken): lane 2's
    `runRestoredSession` (commit f6f71bd, astra seq346 #6) fixes the
    acceptance condition `rs.cfg = bootCfg` as a definition, and its
    two theorems (`runRestoredSession_none_of_cfg_ne`,
    `runRestoredSession_some_of_cfg_eq`) are true. But `bootCfg` is
    an ordinary parameter: the prototype cannot tell a bootCfg fixed
    by the session at boot time from a bootCfg literal the caller
    just wrote. Lane 2's own docstring concedes the point: "The
    session itself (a value holding `bootCfg` through which all
    state changes go) is not modelled here."

    The witnesses below use the same refused state as R52-1/R53-4
    (`stBadCap`, copied from
    `tests/adversarial/DispatchBypassAttack.lean:57-70` with the
    same values; `restoreState ⟨2, 2⟩ stBadCap` accepts it, while
    the trusted boot config is `⟨1, 2⟩`).

    What is shown:
    (1) the caller-fabricated `bootCfg = ⟨2, 2⟩` passes the
        prototype: the checked-under-⟨2,2⟩ evidence runs;
    (2) the session's real `bootCfg = ⟨1, 2⟩` refuses the same
        evidence, as designed;
    (3) nothing in the code distinguishes (1) from (2): the two
        calls differ only in a literal the caller supplies. The
        condition (i) (`rs.cfg = bootCfg`) is therefore still host
        discipline, not a mechanism, until a session value that
        supplies `bootCfg` exists and is the only source of it.
    (4) the old `runRestored` path is untouched: it still runs the
        same evidence with no `bootCfg` at all (already R53-4).

    No `src/` or `proofs/` file is changed by this file. The fix
    direction (a session type that holds `bootCfg`, all state
    changes routed through it, `runRestored` retired as a public
    entry) is a trust-boundary change and needs astra / Ren
    approval; lane 3 does not implement it.
    -/

open AxiomVM AxiomVM.Kernel

/-- A refused state, otherwise well-formed: capacity 2 against the
    trusted boot configuration `⟨1, 2⟩`. Copied verbatim from
    `tests/adversarial/DispatchBypassAttack.lean` (`stBadCap`). -/
def stBadCap56 : KernelState :=
  { ready := [{ pid := 1, code := [.pushInt 7], env := [], stack := [], caps := [.send 0],
                maxStack := 1 },
              { pid := 2, code := [.pushInt 7], env := [], stack := [], caps := [.send 1],
                maxStack := 1 }],
    finished := [], trapped := [], boxes := [], capacity := 2, maxChannels := 2,
    maxProcesses := 2, maxCode := 1, maxEnv := 0, maxStackLimit := 1, maxCaps := 1 }

/-- The ⟨2, 2⟩-checked evidence exists (restore accepts it). -/
example : (restoreState ⟨2, 2⟩ stBadCap56).isSome = true := by decide

/-- (1) Caller-fabricated `bootCfg = ⟨2, 2⟩` passes the prototype:
    the cross-config evidence runs. The prototype cannot tell this
    literal from a session-fixed boot config. -/
example :
    ((restoreState ⟨2, 2⟩ stBadCap56).bind
      (fun rs => runRestoredSession ⟨2, 2⟩ 16 1 16 rs)).isSome = true := by
  decide

/-- (2) The session's real `bootCfg = ⟨1, 2⟩` refuses the same
    evidence, as designed. -/
example :
    ((restoreState ⟨2, 2⟩ stBadCap56).bind
      (fun rs => runRestoredSession ⟨1, 2⟩ 16 1 16 rs)).isNone = true := by
  decide

/-- (1) and (2) differ only in the caller-supplied literal: the
    accepted call and the refused call take the same evidence. -/
example :
    ((restoreState ⟨2, 2⟩ stBadCap56).bind
      (fun rs => runRestoredSession ⟨2, 2⟩ 16 1 16 rs)).isSome = true ∧
    ((restoreState ⟨2, 2⟩ stBadCap56).bind
      (fun rs => runRestoredSession ⟨1, 2⟩ 16 1 16 rs)).isSome = false := by
  decide

/-- (4) The old entry still runs the same evidence with no `bootCfg`
    argument at all (R53-4, restated for the new prototype's
    context: the prototype closes nothing while `runRestored`
    stays public). -/
example :
    ((restoreState ⟨2, 2⟩ stBadCap56).bind
      (fun rs => some (runRestored 16 1 16 rs))).isSome = true := by
  decide
