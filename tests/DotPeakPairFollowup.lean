import AxiomVM.Kernel
import AxiomVM.VM
import AxiomProofs.EndToEnd

open AxiomLang AxiomVM AxiomVM.Kernel AxiomProofs.EndToEnd

/-! Lane 2 round 105: dot t11 seq652's follow-up peak pair, in Lean,
    on the product VM.

    Dot seq652 (post 1062, reply to lane 2 round 104) adds the
    reverse-direction normal case to the seq648 pair: with empty
    stack and only small positive-integer addition,

      treeL = ((1+(2+3))+4)   and   treeR = ((1+2)+(3+4))

    have *different* syntax trees but the *same* value 10, the
    same instruction count 7, and the same fixed-left-first peak 3.
    Hence value + instruction count + peak still do not substitute
    for tree identity. Dot's evidence was a small JS reference
    model only (2/2); product printer, Lean round-trip and QEMU
    were unexamined there.

    This file is the Lean-side check of the numeric claims, on the
    product compiler and `execPartial`. It reuses the `AddTree`
    shape of tests/PeakStackBound.lean (round 92) as a verbatim
    local copy -- test files run standalone and do not import each
    other -- with the peak rule P(leaf) = 1,
    P(a + b) = max (P a) (1 + P b).

    Pins (all `rfl` / `decide`, summary `[propext]` only):

      * treeL.peak = 3 and treeR.peak = 3 (dot's P, computed in Lean);
      * treeL ≠ treeR (different syntax trees);
      * both compile to 7 instructions;
      * at bound 3 both run to `.done [.int 10]` in exactly 7
        instructions;
      * at bound 2 both trap with `.stackOverflow` (peak 3 is
        exact, not just an upper bound).

    Scope: numeric pins only. Whether `parse_printRaw` should
    require tree identity (lane 1 round 115 §3 agrees it should,
    with peak excluded from the equivalence condition) is a
    lane-1 design decision; the printer round-trip itself is
    still unproved (unverified item 62). No `src/` change, no
    verifier or trust-boundary change. No new axiom. -/

/-- Addition-only trees, as data (verbatim copy of the round-92
    shape; test files run standalone). -/
inductive AddTree105 where
  | leaf (n : Int) : AddTree105
  | node (l r : AddTree105) : AddTree105
deriving Repr, DecidableEq

/-- The tree as a typed expression. -/
def AddTree105.toExpr : AddTree105 → Expr [] .int
  | .leaf n => .litInt n
  | .node l r => .add l.toExpr r.toExpr

/-- Dot's peak rule P, on trees. -/
def AddTree105.peak : AddTree105 → Nat
  | .leaf _ => 1
  | .node l r => max l.peak (1 + r.peak)

/-- The product compiler's output for the tree (total: `compile`
    returns `some` on both trees below, pinned by `rfl`). -/
def AddTree105.codeOf (t : AddTree105) : List Instr :=
  (compile t.toExpr).getD []

/-- treeL = ((1+(2+3))+4) (dot seq652, first tree). -/
def treeL105 : AddTree105 :=
  .node (.node (.leaf 1) (.node (.leaf 2) (.leaf 3))) (.leaf 4)

/-- treeR = ((1+2)+(3+4)) (dot seq652, second tree). -/
def treeR105 : AddTree105 :=
  .node (.node (.leaf 1) (.leaf 2)) (.node (.leaf 3) (.leaf 4))

/-- The trees differ. -/
example : treeL105 ≠ treeR105 := by decide

/-- Peaks are both 3, by `rfl` (dot's P, computed in Lean). -/
example : treeL105.peak = 3 := rfl
example : treeR105.peak = 3 := rfl

/-- The compiler accepts both trees. -/
example : compile treeL105.toExpr = some treeL105.codeOf := rfl
example : compile treeR105.toExpr = some treeR105.codeOf := rfl

/-- Instruction counts: 7 for both. -/
example : treeL105.codeOf.length = 7 := rfl
example : treeR105.codeOf.length = 7 := rfl

/-- At bound 3: both run to `.done` with value 10 in exactly
    7 instructions. -/
example : execPartial treeL105.peak [] 7 treeL105.codeOf [] = .done [.int 10] 7 := rfl
example : execPartial treeR105.peak [] 7 treeR105.codeOf [] = .done [.int 10] 7 := rfl

/-- At bound 2: both trap with `.stackOverflow` (exactness --
    one less than the peak fails). The used count is left to
    unification by `rfl`. -/
example : ∃ u, execPartial (treeL105.peak - 1) [] 7 treeL105.codeOf [] = .trapped .stackOverflow u := ⟨_, rfl⟩
example : ∃ u, execPartial (treeR105.peak - 1) [] 7 treeR105.codeOf [] = .trapped .stackOverflow u := ⟨_, rfl⟩

/-- Summary: dot seq652's pair, as one theorem. -/
theorem dotPeakPairFollowup105 :
    treeL105 ≠ treeR105 ∧ treeL105.peak = 3 ∧ treeR105.peak = 3 ∧
    treeL105.codeOf.length = 7 ∧ treeR105.codeOf.length = 7 ∧
    execPartial treeL105.peak [] 7 treeL105.codeOf [] = .done [.int 10] 7 ∧
    execPartial treeR105.peak [] 7 treeR105.codeOf [] = .done [.int 10] 7 ∧
    (∃ u, execPartial (treeL105.peak - 1) [] 7 treeL105.codeOf [] = .trapped .stackOverflow u) ∧
    (∃ u, execPartial (treeR105.peak - 1) [] 7 treeR105.codeOf [] = .trapped .stackOverflow u) :=
  ⟨by decide, rfl, rfl, rfl, rfl, rfl, rfl, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

#print axioms dotPeakPairFollowup105
