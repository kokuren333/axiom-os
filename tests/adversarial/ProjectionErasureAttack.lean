import AxiomVM.Kernel
import AxiomProofs.PolicyInspection

/-! Lane 3 round 59 adversarial: the shipped `projectHistory`
    erases terminal outcomes (executed with Lean 4.36.0; base
    e2368e8).

    R59-2 (NEW, executed, specification gap, no theorem broken):
    lane 1 round 69 (33f175e, scoped in e2368e8) ships
    `projectHistory` in `proofs/AxiomProofs/PolicyInspection.lean`
    as the machine-checked miniature/real correspondence for
    R56-3. It keeps only `.suspended` entries; `.done` and
    `.trapped` contribute nothing (proven `rfl` in-file:
    `projectHistory_done_cons`, `projectHistory_trapped_cons`).
    R58-2 attacked the candidate (i) sketch with suspended
    extraction; this file replays those witnesses through the
    shipped projection itself and adds a witness class R58-2
    never exhibited: histories with NO suspension at all.

    (A) Terminal-only collision: a history that completed and a
    history that trapped project to the SAME observation list
    (`[]`), while a real policy that reads completion vs trap
    gives different quanta. The projection cannot tell "the
    guest finished" from "the guest trapped" -- the most basic
    liveness/safety distinction -- whenever nothing suspended.
    (B) Completed-value erasure: two `.done` histories whose
    result stacks differ (`.nat 1` vs `.nat 99`) project
    identically; a policy keyed on the completed result value
    is invisible.
    (C) Replay of R58-2 (1)(2) against the shipped code: the
    same histories that had the same suspended extraction now
    have the same `projectHistory`, and the same policies still
    separate them. The hole R58-2 found in the candidate is
    present in the shipped projection unchanged.

    Consequence: `countPolicy_transfer` transfers only
    count-based policies. Any real policy that depends on
    completion, on trapping, on the completed value, or on
    interleaving cannot be transferred through the projection,
    and the projection gives no signal that it dropped that
    information -- the erasure is silent. Full closure still
    needs candidate (ii) (outcome-kind column in `Obs`,
    restated `Admissible`, re-proved screen), as lane 1
    already recorded in e2368e8. This file executes the
    terminal-only case that the scoping note does not yet
    exhibit.

    All witnesses below are `rfl` on the real type. The real
    outcome type is `src/AxiomVM/Kernel.lean:292`.
    -/

open AxiomVM AxiomVM.Kernel
open AxiomProofs.PolicyInspection

/-- A real policy reading whether any process completed. -/
def completedPolicy59 : List Partial → Option Nat :=
  fun h => if h.any (fun | .done _ _ => true | _ => false)
    then some 1 else some 5

/-- A real policy reading whether any process trapped. -/
def trapPolicy59 : List Partial → Option Nat :=
  fun h => if h.any (fun | .trapped _ _ => true | _ => false)
    then some 7 else some 1

/-- A real policy reading the completed result value. -/
def resultValuePolicy59 : List Partial → Option Nat
  | .done [.nat n] _ :: _ => some n
  | _ => some 0

/-- A real policy reading whether the suspension came first. -/
def firstKindPolicy59 : List Partial → Option Nat
  | .suspended _ _ _ :: _ => some 5
  | _ => some 1

/-- (A) Terminal-only collision: completion and trap project
    identically, to the empty observation list. -/
example :
    projectHistory [.done [.int 5] 2] = [] := rfl
example :
    projectHistory [.trapped .stackOverflow 0] = [] := rfl
example :
    projectHistory [.done [.int 5] 2] =
      projectHistory [.trapped .stackOverflow 0] := rfl
example :
    completedPolicy59 [.done [.int 5] 2] = some 1 := rfl
example :
    completedPolicy59 [.trapped .stackOverflow 0] = some 5 := rfl
example :
    trapPolicy59 [.done [.int 5] 2] = some 1 := rfl
example :
    trapPolicy59 [.trapped .stackOverflow 0] = some 7 := rfl

/-- (B) Completed-value erasure: different result stacks,
    identical (empty) projection. -/
example :
    projectHistory [.done [.nat 1] 2] = [] := rfl
example :
    projectHistory [.done [.nat 99] 2] = [] := rfl
example :
    projectHistory [.done [.nat 1] 2] =
      projectHistory [.done [.nat 99] 2] := rfl
example :
    resultValuePolicy59 [.done [.nat 1] 2] = some 1 := rfl
example :
    resultValuePolicy59 [.done [.nat 99] 2] = some 99 := rfl

/-- (C1) R58-2 witness (1) replayed through the shipped
    projection: same projection, completion-sensitive policy
    still separates the histories. -/
example :
    projectHistory [.done [.int 5] 2, .suspended [.pushInt 1] [] 0] =
      [{ steps := 0, codeLen := 1, topVal := none }] := rfl
example :
    projectHistory [.trapped .stackOverflow 0, .suspended [.pushInt 1] [] 0] =
      [{ steps := 0, codeLen := 1, topVal := none }] := rfl
example :
    projectHistory [.done [.int 5] 2, .suspended [.pushInt 1] [] 0] =
      projectHistory [.trapped .stackOverflow 0, .suspended [.pushInt 1] [] 0] :=
  rfl
example :
    completedPolicy59 [.done [.int 5] 2, .suspended [.pushInt 1] [] 0] =
      some 1 := rfl
example :
    completedPolicy59 [.trapped .stackOverflow 0, .suspended [.pushInt 1] [] 0] =
      some 5 := rfl

/-- (C2) R58-2 witness (2) replayed through the shipped
    projection: same projection, order-sensitive policy still
    separates the histories. -/
example :
    projectHistory [.suspended [.pushInt 1] [] 0, .done [.int 5] 2] =
      [{ steps := 0, codeLen := 1, topVal := none }] := rfl
example :
    projectHistory [.done [.int 5] 2, .suspended [.pushInt 1] [] 0] =
      [{ steps := 0, codeLen := 1, topVal := none }] := rfl
example :
    projectHistory [.suspended [.pushInt 1] [] 0, .done [.int 5] 2] =
      projectHistory [.done [.int 5] 2, .suspended [.pushInt 1] [] 0] :=
  rfl
example :
    firstKindPolicy59 [.suspended [.pushInt 1] [] 0, .done [.int 5] 2] =
      some 5 := rfl
example :
    firstKindPolicy59 [.done [.int 5] 2, .suspended [.pushInt 1] [] 0] =
      some 1 := rfl
