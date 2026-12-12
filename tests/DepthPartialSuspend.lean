import AxiomVM.DepthPartial

/-!
Concrete checks for the depth-keeping suspension candidate
(`AxiomVM.DepthPartial`, astra t11 seq 213).  Each example compares
the candidate quantum with `execPartial` on the same input, at fuel 0,
fuel 1 with resume from the kept counted stack, the budget boundary,
and a trap; the last block pins a stale saved depth on which the two
disagree, which is why every theorem assumes `DStack.WF`.
-/

namespace AxiomVM.DepthPartialSuspendTest

open AxiomVM
open AxiomVM.Kernel (Partial execPartial)

/-- Compare two partial outcomes field by field (`Partial` derives no
    `DecidableEq`). -/
def samePartial : Partial → Partial → Bool
  | .done s u, .done s' u' => s == s' && u == u'
  | .suspended c s u, .suspended c' s' u' => c == c' && s == s' && u == u'
  | .trapped t u, .trapped t' u' => t == t' && u == u'
  | _, _ => false

def isTrapped : Partial → Bool
  | .trapped _ _ => true
  | _ => false

def isDone : Partial → Bool
  | .done _ _ => true
  | _ => false

/-- 2 + 3. -/
def code23 : List Instr := [.pushInt 2, .pushInt 3, .add]

def d0 : DStack := DStack.ofList []

-- fuel 0: suspended with the whole code and nothing used, on both paths.
example : samePartial (execPartialD 16 [] 0 code23 d0).toPartial
    (execPartial 16 [] 0 code23 []) = true := by decide
example : samePartial (execPartialD 16 [] 0 code23 d0).toPartial
    (.suspended code23 [] 0) = true := by decide

-- fuel 1: one instruction, suspended on the rest; then resume twice
-- from the kept counted stack (no `ofList` between quanta).
example : samePartial (execPartialD 16 [] 1 code23 d0).toPartial
    (.suspended [.pushInt 3, .add] [.int 2] 1) = true := by decide
example : samePartial
    (execPartialD 16 [] 1 [.pushInt 3, .add] ⟨[.int 2], 1⟩).toPartial
    (execPartial 16 [] 1 [.pushInt 3, .add] [.int 2]) = true := by decide
example : samePartial
    (execPartialD 16 [] 1 [.add] ⟨[.int 3, .int 2], 2⟩).toPartial
    (.done [.int 5] 1) = true := by decide

-- the stack the candidate hands back on suspension carries the right depth
example : (match execPartialD 16 [] 2 code23 d0 with
    | .suspended _ d _ => d.depth == d.vals.length && d.depth == 2
    | _ => false) = true := by decide

-- budget boundary: fuel 3 finishes, fuel 2 stops just before `add`.
example : samePartial (execPartialD 16 [] 3 code23 d0).toPartial
    (.done [.int 5] 3) = true := by decide
example : samePartial (execPartialD 16 [] 2 code23 d0).toPartial
    (execPartial 16 [] 2 code23 []) = true := by decide

-- trap: `add` on naturals traps with the same count on both paths.
example : samePartial
    (execPartialD 16 [] 4 [.pushNat 1, .pushNat 2, .add] d0).toPartial
    (execPartial 16 [] 4 [.pushNat 1, .pushNat 2, .add] []) = true := by decide
example : isTrapped
    (execPartialD 16 [] 4 [.pushNat 1, .pushNat 2, .add] d0).toPartial
    = true := by decide

-- stack bound: maxStack 1, second push overflows on both paths.
example : samePartial
    (execPartialD 1 [] 4 [.pushNat 1, .pushNat 2] d0).toPartial
    (execPartial 1 [] 4 [.pushNat 1, .pushNat 2] []) = true := by decide

/-- A stale saved depth (not `WF`): one value on the stack, depth
    recorded as 0.  With `maxStack = 1` the candidate accepts a push
    that `execPartial` rejects.  This is why the theorems assume
    `DStack.WF` and why an unchecked saved depth is not trusted
    (astra seq 213, lane 3 R40-3(b)). -/
def stale : DStack := ⟨[.nat 0], 0⟩

example : stale.WF → False := by
  intro h; simp [stale, DStack.WF] at h
example : isDone (execPartialD 1 [] 1 [.pushNat 1] stale).toPartial
    = true := by decide
example : isTrapped (execPartial 1 [] 1 [.pushNat 1] stale.vals)
    = true := by decide

-- statement pins
example : ∀ {maxStack : Nat} {env : List Value} (fuel : Nat)
    (code : List Instr) (d : DStack), d.WF →
    (execPartialD maxStack env fuel code d).toPartial
      = execPartial maxStack env fuel code d.vals :=
  @execPartialD_toPartial
example : ∀ (maxStack : Nat) (env : List Value) (fuel : Nat)
    (code : List Instr) (s : List Value),
    (execPartialD maxStack env fuel code (DStack.ofList s)).toPartial
      = execPartial maxStack env fuel code s :=
  execPartialD_ofList

end AxiomVM.DepthPartialSuspendTest
