import AxiomVM.Kernel
import AxiomProofs.PolicyInspection

/-! Lane 3 round 60 adversarial: candidate (ii) kind model residuals
    (executed with Lean 4.36.0; base 62f192f).

    R60-2 (NEW, executed, specification gap, no theorem broken):
    lane 1 round 71 (cbd9087, addendum 62f192f) implements the
    R58-2 redesign: every outcome entry projects to one `ObsK`
    carrying its `OutcomeKind` (done/suspended/trapped), and the
    admissible projection is (suspension count, kind sequence).
    Lane 1 pins that R59-2 terminal histories ARE distinguished
    in the kind model, and that R59-3 is NOT closed by it. This
    file independently re-executes both pins from the lane-3 side
    and adds what lane 1 did not pin:

    (A) R59-2 kind part: CONFIRMED distinguished. A completed
        history and a trapped history project to different kind
        sequences, and `kindPolicyK` gives q 2 vs q 1. The
        kind-model screen sees what the old projection erased.
    (B) R59-2 value part: CONFIRMED closed in the detectability
        sense -- the part lane 1 did not pin. Two `.done`
        histories with result stacks [.nat 1] vs [.nat 99] still
        have the SAME admissible projection `(0, [.done])`, so no
        admissible policy may distinguish them (by design: guest
        data must not steer the quantum). But unlike the old
        model, the screen can now CATCH a value-reading policy:
        the two histories project to DIFFERENT `ObsK` lists
        (`topVal` some 1 vs some 99), and `inspectOnK` on that
        pair returns `false` for `valueKeyedPolicyK`. In the old
        model both histories projected to `[]`, so the same pair
        was `([], [])` and the screen passed it. Candidate (ii)
        closes R59-2 by making value dependence detectable, not
        by making it admissible.
    (C) R59-3: CONFIRMED still colliding (independent replay of
        lane 1's 62f192f pin, plus the bool case). `.int (-1)` vs
        `.int 0`, and `.bool true` vs `.bool false` vs empty
        stack, still project to the IDENTICAL `ObsK` list, hence
        to identical `projK` -- and therefore EVERY `PolicyK`
        gives equal outputs on them (`rfl` below). The screen
        cannot even form a distinguishing pair: a sign- or
        bool-reading policy is invisible to it, exactly as in
        the old model.
    (D) NEW: trap-cause collision, not pinned by lane 1.
        `Trap` has five constructors (`VM.lean:69-75`:
        stackOverflow, stackUnderflow, typeMismatch, unboundVar,
        badFinalStack), but `projectHistoryK` maps every trapped
        entry to `{ kind := .trapped, codeLen := 0, topVal :=
        none }`. Two histories differing ONLY in the trap cause
        project to the IDENTICAL `ObsK` list, so every `PolicyK`
        is blind to the cause, while a real trap-cause policy
        (e.g. different backoff for stackOverflow vs
        typeMismatch) separates them. Same class as R59-3: the
        kind column records THAT it trapped, not WHY. Closing
        (C) and (D) needs an injective value projection and a
        trap-cause column (or the full `Value` / `Trap`) -- a
        further redesign, as lane 1 notes for (C).

    No `src/` or `proofs/` file is changed by this file. The
    candidate-(ii) miniature itself is lane 1's; adoption
    (replacing the old miniature in the R47 v2.4 proposal,
    wiring the new screen) still needs an astra / Ren decision.
    -/

open AxiomVM AxiomVM.Kernel
open AxiomProofs.PolicyInspection

/-- (A) R59-2 kind part, independently re-executed: a completed
    history and a trapped history project to different kind
    sequences, and the kind reader gives different quanta. -/
example : projectHistoryK [.done [.int 5] 2] =
    [{ steps := 0, kind := .done, codeLen := 0, topVal := some 5 }] := rfl
example : projectHistoryK [.trapped .stackOverflow 0] =
    [{ steps := 0, kind := .trapped, codeLen := 0, topVal := none }] := rfl
example : projK (projectHistoryK [.done [.int 5] 2]) ≠
    projK (projectHistoryK [.trapped .stackOverflow 0]) := by decide
example : kindPolicyK (projectHistoryK [.done [.int 5] 2]) = some 2 := rfl
example : kindPolicyK (projectHistoryK [.trapped .stackOverflow 0]) = some 1 := rfl

/-- (B) R59-2 value part: the admissible projection still erases
    the completed result value (by design), but the observations
    differ, so the screen now catches a value-reading policy. -/
example : projK (projectHistoryK [.done [.nat 1] 2]) =
    projK (projectHistoryK [.done [.nat 99] 2]) := rfl
example : projectHistoryK [.done [.nat 1] 2] =
    [{ steps := 0, kind := .done, codeLen := 0, topVal := some 1 }] := rfl
example : projectHistoryK [.done [.nat 99] 2] =
    [{ steps := 0, kind := .done, codeLen := 0, topVal := some 99 }] := rfl
example : kindPolicyK (projectHistoryK [.done [.nat 1] 2]) =
    kindPolicyK (projectHistoryK [.done [.nat 99] 2]) := rfl
example : inspectOnK valueKeyedPolicyK
    [(projectHistoryK [.done [.nat 1] 2],
      projectHistoryK [.done [.nat 99] 2])] = false := rfl

/-- (C) R59-3 sign collision, independently re-executed: the two
    suspended entries project to the identical observation, so
    EVERY kind-model policy is blind to the sign. -/
example : projectHistoryK [.suspended [.pushInt 3, .add] [.int (-1)] 1] =
    projectHistoryK [.suspended [.pushInt 3, .add] [.int 0] 1] := rfl
example (next : PolicyK) :
    next (projectHistoryK [.suspended [.pushInt 3, .add] [.int (-1)] 1]) =
    next (projectHistoryK [.suspended [.pushInt 3, .add] [.int 0] 1]) := rfl

/-- (C) R59-3 bool collision, independently re-executed: true,
    false, and an empty stack all project identically. -/
example : projectHistoryK [.suspended [.pushInt 3, .add] [.bool true] 1] =
    projectHistoryK [.suspended [.pushInt 3, .add] [.bool false] 1] := rfl
example : projectHistoryK [.suspended [.pushInt 3, .add] [.bool true] 1] =
    projectHistoryK [.suspended [.pushInt 3, .add] [] 1] := rfl
example (next : PolicyK) :
    next (projectHistoryK [.suspended [.pushInt 3, .add] [.bool true] 1]) =
    next (projectHistoryK [.suspended [.pushInt 3, .add] [] 1]) := rfl

/-- (D) NEW trap-cause collision: stackOverflow vs typeMismatch
    project to the identical observation, so EVERY kind-model
    policy is blind to the trap cause. -/
example : projectHistoryK [.trapped .stackOverflow 0] =
    projectHistoryK [.trapped .typeMismatch 0] := rfl
example : projectHistoryK [.trapped .stackUnderflow 0] =
    projectHistoryK [.trapped .badFinalStack 0] := rfl
example (next : PolicyK) :
    next (projectHistoryK [.trapped .stackOverflow 0]) =
    next (projectHistoryK [.trapped .typeMismatch 0]) := rfl

/-- A real trap-cause policy separates the two histories that the
    kind model conflates (q 1 for stackOverflow, q 7 for
    typeMismatch). -/
def trapCausePolicy60 : List Partial → Option Nat
  | .trapped .stackOverflow _ :: _ => some 1
  | .trapped _ _ :: _ => some 7
  | _ => some 1

example : trapCausePolicy60 [.trapped .stackOverflow 0] = some 1 := rfl
example : trapCausePolicy60 [.trapped .typeMismatch 0] = some 7 := rfl
