import AxiomVM.VM
import AxiomVM.SessionEntry
import AxiomVM.Kernel

open AxiomVM AxiomVM.Kernel

/-! Lane 3 round 66 (addendum): adversarial checks on lane 2
    round 67 (`tests/HandAssembledRaw.lean`, commit `088ed28`)
    and a scope correction of the R64-2 closure (lane 4
    research (108) §4, commit `e5c5631`).

    * R66-4 (NEW, executed): `depthStatsChecked` closes the
      R65-3 underflow blindness but is depth-only, not a
      validity signal. A binary operator on booleans passes the
      check yet traps at runtime (`typeMismatch`), and a load of
      an unbound slot passes the check yet traps (`unboundVar`).
      The checked fold sees stack depth only: it cannot see
      types or environment bindings. "Checked" must not be read
      as "safe to run". The claim itself is not broken:
      underflowing lists are `none` (lane 2's pins, re-run
      exit 0 this round) and the agreement theorem holds.
    * R66-5 (NEW, executed as a static check): `receiveInstr`
      closes the R65-2 wiring gap only at the test level.
      `receiveInstr` / `matchesRaw` are referenced nowhere in
      `src/` or `proofs/` (grep this round); the shipped
      acceptance entries (`sessionBoot` / `sessionBootRaw`)
      still take no `List Instr`. Lane 2 states this scope
      itself ("Promotion of this entry to `src/` is a
      follow-up, not done here"). The R63-5 evidence bound is
      also still invisible here: `receiveInstr` takes no
      `weightBound` argument -- its weight check is on the
      Raw's intrinsic `Raw.weight`, not on an evidence bound.
    * R66-6 (NEW, scope correction, executed as a static
      check): the R64-2 "closure" is model-internal. Lane 2
      addendum `9027b01` touched no `src/` file (`git show
      --stat`), and `.refusedUncompilable` appears nowhere in
      `src/` or `proofs/` (grep this round) -- it lives only in
      the test models `tests/SessionEntryRaw.lean:366` and
      `tests/HandAssembledRaw.lean:250`. `receive appRaw =
      .refusedUncompilable` classifies the model's `receive`,
      not a kernel entry: the shipped kernel has no
      mislabelling classification at all. Same complete-
      mediation pattern as R65-2 / R65-6 (lane 4 (108) §5:
      Saltzer & Schroeder 1975). My round-65 "R64-2 は閉鎖済み"
      is corrected to "closed inside the test model only".

    `depthStep` / `depthStepChecked` / `depthStatsCheckedFrom` /
    `depthStatsChecked` below are copied from lane 2's
    `tests/HandAssembledRaw.lean` (round 67, never edited there);
    `run` / `Trap` come from `src/AxiomVM/VM.lean`. -/

/-- One unchecked depth step (copied). -/
def depthStep (s : Nat × Nat × Nat) (i : AxiomVM.Instr) : Nat × Nat × Nat :=
  match i with
  | .pushNat _ => (s.1 + 1, max s.2.1 (s.1 + 1), s.2.2 + s.1)
  | .pushInt _ => (s.1 + 1, max s.2.1 (s.1 + 1), s.2.2 + s.1)
  | .pushBool _ => (s.1 + 1, max s.2.1 (s.1 + 1), s.2.2 + s.1)
  | .load _ => (s.1 + 1, max s.2.1 (s.1 + 1), s.2.2 + s.1)
  | .add => (s.1 - 1, s.2.1, s.2.2)
  | .sub => (s.1 - 1, s.2.1, s.2.2)
  | .mul => (s.1 - 1, s.2.1, s.2.2)
  | .lt => (s.1 - 1, s.2.1, s.2.2)
  | .eqNat => (s.1 - 1, s.2.1, s.2.2)
  | .select => (s.1 - 2, s.2.1, s.2.2)

/-- One checked step: pushes and loads always succeed; a binary
    operator needs depth ≥ 2, `select` needs depth ≥ 3 (copied). -/
def depthStepChecked (s : Nat × Nat × Nat) (i : AxiomVM.Instr) :
    Option (Nat × Nat × Nat) :=
  match i with
  | .pushNat _ | .pushInt _ | .pushBool _ | .load _ => some (depthStep s i)
  | .add | .sub | .mul | .lt | .eqNat =>
      if 2 ≤ s.1 then some (depthStep s i) else none
  | .select => if 3 ≤ s.1 then some (depthStep s i) else none

/-- The checked fold, from an explicit start state (copied). -/
def depthStatsCheckedFrom (s : Nat × Nat × Nat) :
    List AxiomVM.Instr → Option (Nat × Nat × Nat)
  | [] => some s
  | i :: rest => match depthStepChecked s i with
    | none => none
    | some s' => depthStatsCheckedFrom s' rest

/-- Underflow-aware statistics (copied). -/
def depthStatsChecked (code : List AxiomVM.Instr) :
    Option (Nat × Nat × Nat) :=
  depthStatsCheckedFrom (0, 0, 0) code

/-- R66-4: adding two booleans passes the depth check -- depth
    is fine (2 → 1) -- but traps at runtime with a type error.
    The check sees depth only, not types. -/
theorem r66_typemismatch_passes_checked :
    depthStatsChecked [.pushBool true, .pushBool false, .add]
      = some (1, 2, 1) := by decide

theorem r66_typemismatch_traps :
    run 8 7 [] ([.pushBool true, .pushBool false, .add] : List Instr)
      = .inl (.error Trap.typeMismatch) := by rfl

/-- R66-4: loading an unbound slot passes the depth check --
    `load` always succeeds in the checked step -- but traps at
    runtime. The check sees depth only, not bindings. -/
theorem r66_unbound_load_passes_checked :
    depthStatsChecked [.load 999] = some (1, 1, 0) := by decide

theorem r66_unbound_load_traps :
    run 8 7 [] ([.load 999] : List Instr)
      = .inl (.error Trap.unboundVar) := by rfl

#print axioms r66_typemismatch_passes_checked
#print axioms r66_typemismatch_traps
#print axioms r66_unbound_load_passes_checked
#print axioms r66_unbound_load_traps
