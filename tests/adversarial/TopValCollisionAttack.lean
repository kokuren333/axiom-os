import AxiomVM.Kernel
import AxiomProofs.PolicyInspection

/-! Lane 3 round 59 adversarial: `topVal` collisions in the
    shipped `projectHistory` (executed with Lean 4.36.0; base
    e2368e8).

    R59-3 (NEW, executed, specification gap, no theorem broken):
    lane 1 round 69 (33f175e) records in prose that `.int`
    negatives truncate via `Int.toNat` (`-1` and `0` both
    project to `some 0`), and that `.bool` has no numeric
    reading (`valToNat` gives `none`). Neither collision is
    executed as a witness anywhere. This file executes both,
    against the shipped projection in
    `proofs/AxiomProofs/PolicyInspection.lean`.

    (A) Sign truncation: two suspended histories differing
    only in a negative vs zero `.int` top value project to the
    SAME observation (`topVal = some 0`), while a
    sign-sensitive real policy gives different quanta.
    (B) Bool/empty collision: a `.bool true` top, a `.bool
    false` top, and an EMPTY stack all project to `topVal =
    none` -- three distinct guest states collapse to one
    observation, while a bool-sensitive real policy
    distinguishes all three.

    Consequence: `topVal` is not even injective on the value
    it claims to record. A policy keyed on the sign of an
    `.int` top value, or on a `.bool` top value, is outside
    the projected model -- and, unlike the `.done` / `.trapped`
    erasure (R59-2), the colliding histories DO suspend, so
    the observation list is non-empty and looks informative
    while carrying the collision silently. Full closure still
    needs candidate (ii) (outcome-kind column in `Obs`,
    restated `Admissible`, re-proved screen); a sign- or
    bool-faithful `topVal` would additionally need the value
    projection to be injective on the values policies read.

    All witnesses below are `rfl` on the real type. The real
    outcome type is `src/AxiomVM/Kernel.lean:292`; the value
    projection is `valToNat` in
    `proofs/AxiomProofs/PolicyInspection.lean`.
    -/

open AxiomVM AxiomVM.Kernel
open AxiomProofs.PolicyInspection

/-- A real policy reading the sign of an `.int` top value. -/
def signPolicy59 : List Partial → Option Nat
  | .suspended _ [.int n] _ :: _ => if n < 0 then some 1 else some 2
  | _ => some 0

/-- A real policy reading a `.bool` top value (and empty stack). -/
def boolTopPolicy59 : List Partial → Option Nat
  | .suspended _ [.bool true] _ :: _ => some 1
  | .suspended _ [.bool false] _ :: _ => some 2
  | .suspended _ [] _ :: _ => some 3
  | _ => some 0

/-- (A) Sign truncation: `-1` and `0` project identically. -/
example :
    projectHistory [.suspended [.pushInt 3, .add] [.int (-1)] 1] =
      [{ steps := 0, codeLen := 2, topVal := some 0 }] := rfl
example :
    projectHistory [.suspended [.pushInt 3, .add] [.int 0] 1] =
      [{ steps := 0, codeLen := 2, topVal := some 0 }] := rfl
example :
    projectHistory [.suspended [.pushInt 3, .add] [.int (-1)] 1] =
      projectHistory [.suspended [.pushInt 3, .add] [.int 0] 1] := rfl
example :
    signPolicy59 [.suspended [.pushInt 3, .add] [.int (-1)] 1] =
      some 1 := rfl
example :
    signPolicy59 [.suspended [.pushInt 3, .add] [.int 0] 1] =
      some 2 := rfl

/-- (B) Bool/empty collision: `true`, `false`, and an empty
    stack all project to `topVal = none`. -/
example :
    projectHistory [.suspended [.pushInt 3, .add] [.bool true] 1] =
      [{ steps := 0, codeLen := 2, topVal := none }] := rfl
example :
    projectHistory [.suspended [.pushInt 3, .add] [.bool false] 1] =
      [{ steps := 0, codeLen := 2, topVal := none }] := rfl
example :
    projectHistory [.suspended [.pushInt 3, .add] [] 1] =
      [{ steps := 0, codeLen := 2, topVal := none }] := rfl
example :
    projectHistory [.suspended [.pushInt 3, .add] [.bool true] 1] =
      projectHistory [.suspended [.pushInt 3, .add] [.bool false] 1] := rfl
example :
    projectHistory [.suspended [.pushInt 3, .add] [.bool true] 1] =
      projectHistory [.suspended [.pushInt 3, .add] [] 1] := rfl
example :
    boolTopPolicy59 [.suspended [.pushInt 3, .add] [.bool true] 1] =
      some 1 := rfl
example :
    boolTopPolicy59 [.suspended [.pushInt 3, .add] [.bool false] 1] =
      some 2 := rfl
example :
    boolTopPolicy59 [.suspended [.pushInt 3, .add] [] 1] =
      some 3 := rfl
