import AxiomVM.VM
import AxiomLang.Entry
import AxiomProofs.EndToEnd
import AxiomProofs.CompileImage
import AxiomProofs.ReceiverSourceCompare

/- Lane 3 round 83: attacks on lane 2 round 90
    (`tests/TracePrefix.lean`, `b963b57`) and lane 1 round 102
    (`proofs/AxiomProofs/CompileDepth.lean`, `1658de2`).

    R83-2 (NOT BROKEN): the prefix trace survives its boundary cases.
    Empty code traces to `([], none)` and `traceStacks` agrees
    (`some []`); a first-instruction trap under `maxStack 0` leaves an
    empty trace and names `.stackOverflow`; `.load` under an unrelated
    environment value traces the value actually loaded; and
    `traceEnv` with the empty environment is DEFINITIONALLY
    `tracePrefix` (`traceEnv_empty_eq_tracePrefix`, `rfl`), so the
    "environment `[]` recovers `traceStacks`" claim rests on the same
    fold, not on a second implementation. The verbatim-copy claim for
    `traceStacksAux` / `traceStacks` was re-checked by diff against
    `tests/StackTrace.lean` (identical except the doc comment, as lane 4
    (133) §1 already found). The general theorems of round 90 were
    re-run, not re-proved here (see the patrol receipts).

    R83-3 (NOT BROKEN, strengthening): the two depth models agree.
    Lane 1 round 102's `instrDelta` / `depthAfter` and lane 3 round
    82's `depthDelta` / `instrDepth` are the same function on every
    instruction (`instrDelta_eq_depthDelta`, by cases) and on every
    list (`depthAfter_eq_instrDepth`, by induction) -- so lane 1's
    `compile_no_split` and lane 3's R82-1 are the same depth argument
    in two notations, not two arguments that merely agree on examples.
    A computational sweep pins the prefix-depth bound on four concrete
    compiled programs (D, D', A, and an `ite` program): every non-empty
    prefix has depth ≥ 1 and every total is exactly 1
    (`prefixDepth_sweep`). The `.add` tail on A has total depth 0 and
    its two-instruction prefix `[.pushInt 1, .add]` sits at depth 0,
    which is exactly the obstruction lane 1's `no_raw_compiles_A_add`
    uses. No `src/` change, no verifier or trust-boundary change.
    No `sorry` / `admit` / new `axiom`.

    The `traceStacksAux` / `traceStacks` / `tracePrefixAux` /
    `tracePrefix` / `traceEnv` definitions are verbatim copies from
    `tests/TracePrefix.lean` at `b963b57`; `instrDelta` /
    `depthAfter` are verbatim copies from
    `proofs/AxiomProofs/CompileDepth.lean` at `1658de2`; `depthDelta`
    / `instrDepth` are verbatim copies from
    `tests/adversarial/Round82SplitDepthAttack.lean` at `d3ed118`.
    Test files run standalone and cannot import each other, and the
    proofs-side `AxiomProofs.CompileDepth` olean is not built in this
    worktree, so the copies are the checkable form. -/

open AxiomLang AxiomVM AxiomProofs.EndToEnd
open AxiomProofs.CompileImage
open AxiomProofs.ReceiverSourceCompare

/-- Verbatim copy of `traceStacksAux` / `traceStacks` from
    tests/StackTrace.lean (lane 2 round 69), via
    tests/TracePrefix.lean (lane 2 round 90). -/
def traceStacksAux (maxStack : Nat) :
    List Instr → List Value → List (List Value) → Option (List (List Value))
  | [], _, acc => some acc.reverse
  | i :: rest, s, acc =>
      match step maxStack [] i s with
      | .error _ => none
      | .ok s' => traceStacksAux maxStack rest s' (s' :: acc)

/-- The per-instruction stack trace of a program, from the empty
    stack. `none` if any step traps. (Verbatim copy, see above.) -/
def traceStacks (maxStack : Nat) (code : List Instr) :
    Option (List (List Value)) :=
  traceStacksAux maxStack code [] []

/-- Fold `step` over the instruction list, recording the stack after
    each successful instruction and stopping at the first trap.
    `acc` holds the stacks seen so far, newest first; the result
    trace is in execution order. -/
def tracePrefixAux (maxStack : Nat) (env : List Value) :
    List Instr → List Value → List (List Value) →
    List (List Value) × Option Trap
  | [], _, acc => (acc.reverse, none)
  | i :: rest, s, acc =>
      match step maxStack env i s with
      | .error t => (acc.reverse, some t)
      | .ok s' => tracePrefixAux maxStack env rest s' (s' :: acc)

/-- The prefix trace of a program from the empty stack, with an
    empty environment: the trace of the successful prefix together
    with the trap kind, or `none` when the program completes. -/
def tracePrefix (maxStack : Nat) (code : List Instr) :
    List (List Value) × Option Trap :=
  tracePrefixAux maxStack [] code [] []

/-- The prefix trace of a program under an explicit environment, so
    `.load` programs trace instead of returning `none`. -/
def traceEnv (maxStack : Nat) (env : List Value) (code : List Instr) :
    List (List Value) × Option Trap :=
  tracePrefixAux maxStack env code [] []

/-- Stack effect of one instruction: a push/load adds one value, a
    binary operator consumes two and produces one, `select` consumes
    three and produces one. (Verbatim copy of lane 1 round 102.) -/
def instrDelta : Instr → Int
  | .pushNat _ => 1
  | .pushInt _ => 1
  | .pushBool _ => 1
  | .load _ => 1
  | .add => -1
  | .sub => -1
  | .mul => -1
  | .lt => -1
  | .eqNat => -1
  | .select => -2

/-- Running stack depth after a list of instructions, from depth 0.
    (Verbatim copy of lane 1 round 102.) -/
def depthAfter : List Instr → Int
  | [] => 0
  | i :: is => instrDelta i + depthAfter is

/-- Net stack-depth change of one instruction (verbatim copy of
    lane 3 round 82). -/
def depthDelta : Instr → Int
  | .pushNat _ => 1
  | .pushInt _ => 1
  | .pushBool _ => 1
  | .load _ => 1
  | .add => -1
  | .sub => -1
  | .mul => -1
  | .lt => -1
  | .eqNat => -1
  | .select => -2

/-- Net stack-depth change of an instruction list. (Verbatim copy
    of lane 3 round 82.) -/
def instrDepth (code : List Instr) : Int := (code.map depthDelta).sum

/-! ## R83-2: prefix-trace boundary cases -/

/-- Empty code: empty trace, no trap; `traceStacks` agrees. -/
theorem tracePrefix_empty :
    tracePrefix 20 [] = ([], none) ∧ traceStacks 20 [] = some [] := by
  decide

/-- A trap on the very first instruction leaves an empty trace and
    still names the trap kind. -/
theorem tracePrefix_first_trap :
    tracePrefix 0 [.pushInt 1] = ([], some .stackOverflow) := by decide

/-- `.load` under an unrelated environment value traces the value
    actually loaded, not a fixed one. -/
theorem traceEnv_unrelated_value :
    traceEnv 20 [.bool true] [.pushInt 1, .load 0] =
      ([[.int 1], [.bool true, .int 1]], none) := by decide

/-- The empty-environment trace is definitionally the plain prefix
    trace: one fold, not two implementations. -/
theorem traceEnv_empty_eq_tracePrefix {maxStack : Nat} {code : List Instr} :
    traceEnv maxStack [] code = tracePrefix maxStack code := rfl

/-- The `.load` program under the empty environment traps exactly
    where `traceStacks` gives up, naming `.unboundVar`. -/
theorem tracePrefix_load_empty :
    tracePrefix 20 [.pushInt 1, .load 0] =
      ([[.int 1]], some .unboundVar) := by decide

/-! ## R83-3: the two depth models agree -/

/-- Lane 1's `instrDelta` and lane 3's `depthDelta` agree on every
    instruction. -/
theorem instrDelta_eq_depthDelta (i : Instr) :
    instrDelta i = depthDelta i := by
  cases i <;> rfl

/-- ... hence on every instruction list. -/
theorem depthAfter_eq_instrDepth (code : List Instr) :
    depthAfter code = instrDepth code := by
  induction code with
  | nil => rfl
  | cons i is ih =>
    simp only [depthAfter, instrDepth, List.map_cons, List.sum_cons,
      instrDelta_eq_depthDelta, ih]

#print axioms depthAfter_eq_instrDepth

/-- An `ite` program, compiled: `[.pushBool true, .pushNat 1,
    .pushNat 2, .select]`. -/
def iteCode : List Instr := [.pushBool true, .pushNat 1, .pushNat 2, .select]

theorem iteCode_is_compiled :
    compile (Expr.ite (.litBool true) (.litNat 1) (.litNat 2) : Expr [] .nat)
      = some iteCode := rfl

/-- Every non-empty prefix of `code` has depth ≥ 1. -/
def prefixDepthOk (code : List Instr) : Bool :=
  (List.range (code.length + 1)).all (fun k => k = 0 || 1 ≤ depthAfter (code.take k))

/-- Computational sweep: D, D', A, and the `ite` program all satisfy
    the prefix-depth bound, and all end at depth exactly 1. -/
theorem prefixDepth_sweep :
    [codeAdd, codeAdd', codeOnes7, iteCode].all prefixDepthOk = true ∧
    [codeAdd, codeAdd', codeOnes7, iteCode].all (fun c => depthAfter c = 1)
      = true := by
  decide

/-- The `.add` tail on A: total depth 0, and its two-instruction
    prefix sits at depth 0 -- the obstruction behind lane 1's
    `no_raw_compiles_A_add`. -/
theorem a_add_depth_zero :
    depthAfter (codeOnes7 ++ [.add]) = 0 ∧
    depthAfter ([.pushInt 1, .add] : List Instr) = 0 := by decide

/-- Summary: the boundary cases hold, the depth models agree, and
    the prefix-depth sweep passes. -/
theorem prefixDepthAttack83 :
    tracePrefix 20 [] = ([], none) ∧
    tracePrefix 0 [.pushInt 1] = ([], some .stackOverflow) ∧
    [codeAdd, codeAdd', codeOnes7, iteCode].all prefixDepthOk = true ∧
    (∀ code : List Instr, depthAfter code = instrDepth code) := by
  exact ⟨tracePrefix_empty.1, tracePrefix_first_trap, prefixDepth_sweep.1,
    depthAfter_eq_instrDepth⟩

#print axioms prefixDepthAttack83
