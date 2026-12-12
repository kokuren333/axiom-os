import AxiomVM.VM
import AxiomLang.Entry
import AxiomProofs.EndToEnd

/-! Lane 2 round 69: per-instruction stack traces for D / D' (astra t11 seq474).

    Astra seq474 accepted the decode columns and the host-side string
    match, and gave a JS stack simulation (bottom to top) for the
    limited addition in the QEMU guest: after 3 instructions D's
    stack is [3] and D''s is [1, 2, 3]; after 6 instructions D's is
    [3, 7] and D''s is [6, 4]; both finish at [10]. It also asked
    for a fixed-output check: `(1+2)+(3+3)` runs [3, 6] -> [9].
    Dot does the guest execution; lane 1 does the independent
    string -> expected-column test; this file is the lane 2 side:
    the same traces, produced inside Lean by the repo's own `step`
    function on the compiled instruction lists, so decode and
    execution can be checked against each other instruction by
    instruction.

    * `traceStacks`: fold `step` over the code, recording the stack
      after each instruction (top of stack first, as Lean lists;
      astra's lists read bottom to top, so they appear reversed).
      `none` if any step traps.
    * Pins (`decide`): the full traces of D, D' and (1+2)+(3+3),
      with astra's checkpoints (after 3, after 6, final) named
      separately. The (1+2)+(3+3) program is compiled from its Raw
      in-file, so the check covers compile as well as execution.
    * General: `traceStacks_length` (a trace has exactly one entry
      per instruction) and `traceStacks_D_final_agrees_run` (the
      trace's final stack is the same value the repo's top-level
      `run` returns, so the trace records the same execution rather
      than a second one).

    Scope, stated not hidden: host-side Lean check only. No guest
    execution (the test ELF is not in the repo; Dot's guest run is
    the guest side), no Proof Gate in the guest. The trace is a
    record of `step`, not a proof that the guest's decoder and the
    host's `step` agree instruction by instruction -- that agreement
    is what dot's guest execution plus this file jointly make
    checkable. No verifier or trust-boundary change. No new axiom:
    the trace pins are `[propext]` and the general theorems at most
    `[propext, Classical.choice, Quot.sound]` (checked in this round).
    -/

open AxiomLang AxiomVM AxiomProofs.EndToEnd

/-- Fold `step` over the instruction list, recording the stack after
    each instruction. `acc` holds the stacks seen so far, newest
    first; the result is in execution order. -/
def traceStacksAux (maxStack : Nat) :
    List Instr → List Value → List (List Value) → Option (List (List Value))
  | [], _, acc => some acc.reverse
  | i :: rest, s, acc =>
      match step maxStack [] i s with
      | .error _ => none
      | .ok s' => traceStacksAux maxStack rest s' (s' :: acc)

/-- The per-instruction stack trace of a program, from the empty
    stack. `none` if any step traps. -/
def traceStacks (maxStack : Nat) (code : List Instr) :
    Option (List (List Value)) :=
  traceStacksAux maxStack code [] []

/-- The trace has exactly one entry per instruction. -/
theorem traceStacksAux_length {maxStack : Nat} :
    ∀ (code : List Instr) (s : List Value) (acc : List (List Value))
      (tr : List (List Value)),
    traceStacksAux maxStack code s acc = some tr →
    tr.length = acc.length + code.length := by
  intro code
  induction code with
  | nil =>
      intro s acc tr h
      simp only [traceStacksAux] at h
      injection h with h
      subst h
      simp
  | cons i code ih =>
      intro s acc tr h
      simp only [traceStacksAux] at h
      cases hstep : step maxStack [] i s with
      | error _ => simp [hstep] at h
      | ok s' =>
          simp only [hstep] at h
          have hlen := ih s' (s' :: acc) tr h
          simp only [List.length_cons] at hlen ⊢
          omega

theorem traceStacks_length {maxStack : Nat} {code : List Instr}
    {tr : List (List Value)} (h : traceStacks maxStack code = some tr) :
    tr.length = code.length := by
  have hlen := traceStacksAux_length code [] [] tr h
  simpa using hlen

/-- D's full stack trace: after 3 instructions [3], after 6 [7, 3]
    (top first; astra's bottom-to-top [3, 7]), final [10]. -/
theorem traceStacks_D :
    traceStacks 20 codeAdd = some
      [[.int 1], [.int 2, .int 1], [.int 3], [.int 3, .int 3],
       [.int 4, .int 3, .int 3], [.int 7, .int 3], [.int 10]] := by
  decide

/-- Astra seq474's checkpoints for D, named separately. -/
theorem traceStacks_D_checkpoints :
    (traceStacks 20 codeAdd).bind (fun tr => tr[2]?) = some [.int 3] ∧
    (traceStacks 20 codeAdd).bind (fun tr => tr[5]?) =
      some [.int 7, .int 3] ∧
    (traceStacks 20 codeAdd).bind (fun tr => tr.getLast?) =
      some [.int 10] := by
  decide

/-- D''s full stack trace: after 3 instructions [3, 2, 1] (astra's
    bottom-to-top [1, 2, 3]), after 6 [4, 6] (astra's [6, 4]),
    final [10]. -/
theorem traceStacks_D' :
    traceStacks 20 codeAdd' = some
      [[.int 1], [.int 2, .int 1], [.int 3, .int 2, .int 1],
       [.int 5, .int 1], [.int 6], [.int 4, .int 6], [.int 10]] := by
  decide

/-- Astra seq474's checkpoints for D'. -/
theorem traceStacks_D'_checkpoints :
    (traceStacks 20 codeAdd').bind (fun tr => tr[2]?) =
      some [.int 3, .int 2, .int 1] ∧
    (traceStacks 20 codeAdd').bind (fun tr => tr[5]?) =
      some [.int 4, .int 6] ∧
    (traceStacks 20 codeAdd').bind (fun tr => tr.getLast?) =
      some [.int 10] := by
  decide

/-- The fixed-output check from astra seq474: `(1+2)+(3+3)`. -/
def rawAdd33 : Raw :=
  .add (.add (.litInt 1) (.litInt 2)) (.add (.litInt 3) (.litInt 3))

def codeAdd33 : List Instr :=
  [.pushInt 1, .pushInt 2, .add, .pushInt 3, .pushInt 3, .add, .add]

example : (checkClosedWeighted 20 .int rawAdd33).bind compile =
    some codeAdd33 := by
  decide

/-- After 6 instructions the stack is [6, 3] (astra's bottom-to-top
    [3, 6]); the final stack is [9]. -/
theorem traceStacks_add33 :
    traceStacks 20 codeAdd33 = some
      [[.int 1], [.int 2, .int 1], [.int 3], [.int 3, .int 3],
       [.int 3, .int 3, .int 3], [.int 6, .int 3], [.int 9]] := by
  decide

theorem traceStacks_add33_checkpoints :
    (traceStacks 20 codeAdd33).bind (fun tr => tr[5]?) =
      some [.int 6, .int 3] ∧
    (traceStacks 20 codeAdd33).bind (fun tr => tr.getLast?) =
      some [.int 9] := by
  decide

/-- The trace's final stack agrees with the repo's top-level `run`:
    the trace records the same execution, not a second one. -/
theorem traceStacks_D_final_agrees_run :
    (traceStacks 20 codeAdd).bind (fun tr => tr.getLast?) =
      some [.int 10] ∧
    run 8 7 [] codeAdd = .inl (.ok (.int 10)) := by
  refine ⟨by decide, rfl⟩
