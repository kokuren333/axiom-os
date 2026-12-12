import AxiomVM.Kernel
import AxiomVM.VM
import AxiomProofs.EndToEnd

open AxiomLang AxiomVM AxiomVM.Kernel AxiomProofs.EndToEnd

/-! Lane 2 round 92: the exact peak-stack rule for addition trees,
    in Lean, on the product VM.

    Dot t11 seq592 proposed, from the guest-side formula, the exact
    peak stack depth for left-to-right evaluation of an addition
    tree:

      P(leaf) = 1,  P(a + b) = max (P a) (1 + P b).

    Lane 4 (134) independently reproduced the rule in Python over
    all 626 binary-tree shapes with 1-8 leaves (626/626 agreement)
    and mapped it to the fixed-order Strahler number (Ershov 1958,
    Sethi-Ullman 1970, Flajolet-Raoult-Vuillemin 1979), noting the
    distinction from the optimal (order-free) Sethi-Ullman number N:
    for the 8-leaf right-deep tree P = 8 while N = 2, because the
    product `compile` fixes left-to-right order (VM.lean:558-561).
    Lane 4 left the Lean-side upper-bound proof UNPROVED (a
    sub-quest candidate).

    This file pins the rule on the product VM (`execPartial`) for
    six concrete trees, in both directions (exactness):

      * at bound P(t) the compiled tree runs to `.done` with the
        correct value in exactly `(codeOf t).length` instructions;
      * at bound P(t) - 1 the same run traps with
        `.stackOverflow` (so P(t) is not just an upper bound, it is
        the exact peak: one less fails).

    Trees: D = (1+2)+(3+4) (balanced, P = 3); A = left-deep 7
    ones (P = 2); C = left-deep 8 ones (P = 2); R8 = right-deep
    8 ones (P = 8); B8 = balanced 8 ones (P = 4); M8 = mixed
    8-leaf tree (P = 5). All leaves are 1 except D, so every tree
    evaluates to its leaf count (D to 10).

    Scope: concrete pins only. The general theorem "for every
    addition tree t, `execPartial (peak t)` completes and
    `execPartial (peak t - 1)` traps" is NOT proved here -- it is
    the open sub-quest candidate from lane 4 (134) §2. No `src/`
    change, no verifier or trust-boundary change. No new axiom:
    the pins are `rfl`, the summary theorem is proved by
    `⟨rfl, ...⟩` (checked below). `Partial` has no `DecidableEq`
    instance, so the trap pins use an existential over the used
    count instead of a literal equality. -/

/-- Addition-only trees, as data. -/
inductive AddTree where
  | leaf (n : Int) : AddTree
  | node (l r : AddTree) : AddTree
deriving Repr

/-- The tree as a typed expression. -/
def AddTree.toExpr : AddTree → Expr [] .int
  | .leaf n => .litInt n
  | .node l r => .add l.toExpr r.toExpr

/-- Dot's peak rule P, on trees. -/
def AddTree.peak : AddTree → Nat
  | .leaf _ => 1
  | .node l r => max l.peak (1 + r.peak)

/-- The product compiler's output for the tree (total: `compile`
    returns `some` on every tree below, pinned by `rfl`). -/
def AddTree.codeOf (t : AddTree) : List Instr :=
  (compile t.toExpr).getD []

/-- Left-deep chain of `n + 1` ones (fold-based, no paren soup). -/
def onesLeft : Nat → AddTree
  | 0 => .leaf 1
  | n + 1 => .node (onesLeft n) (.leaf 1)

/-- Right-deep chain of `n + 1` ones. -/
def onesRight : Nat → AddTree
  | 0 => .leaf 1
  | n + 1 => .node (.leaf 1) (onesRight n)

/-- One pair `1 + 1`, and two pairs, as building blocks. -/
def pair1 : AddTree := .node (.leaf 1) (.leaf 1)
def quad1 : AddTree := .node pair1 pair1

/-- D: (1+2)+(3+4). -/
def treeD : AddTree := .node (.node (.leaf 1) (.leaf 2)) (.node (.leaf 3) (.leaf 4))

/-- A: left-deep 7 ones. -/
def treeA : AddTree := onesLeft 6

/-- C: left-deep 8 ones. -/
def treeC : AddTree := onesLeft 7

/-- R8: right-deep 8 ones. -/
def treeR8 : AddTree := onesRight 7

/-- B8: balanced 8 ones. -/
def treeB8 : AddTree := .node quad1 quad1

/-- M8: mixed 8-leaf tree, peak 5. -/
def treeM8 : AddTree := .node quad1 (.node (.leaf 1) (.node (.leaf 1) pair1))

/-- Peak values, by `rfl` (dot seq592's P, computed in Lean). -/
example : treeD.peak = 3 := rfl
example : treeA.peak = 2 := rfl
example : treeC.peak = 2 := rfl
example : treeR8.peak = 8 := rfl
example : treeB8.peak = 4 := rfl
example : treeM8.peak = 5 := rfl

/-- The compiler accepts every tree, and D compiles to the
    known `codeAdd`. -/
example : compile treeD.toExpr = some treeD.codeOf := rfl
example : compile treeA.toExpr = some treeA.codeOf := rfl
example : compile treeC.toExpr = some treeC.codeOf := rfl
example : compile treeR8.toExpr = some treeR8.codeOf := rfl
example : compile treeB8.toExpr = some treeB8.codeOf := rfl
example : compile treeM8.toExpr = some treeM8.codeOf := rfl
example : treeD.codeOf = codeAdd := rfl

/-- Instruction counts: 7 for D, 13 for A, 15 for the 8-leaf trees. -/
example : treeD.codeOf.length = 7 := rfl
example : treeA.codeOf.length = 13 := rfl
example : treeC.codeOf.length = 15 := rfl
example : treeR8.codeOf.length = 15 := rfl
example : treeB8.codeOf.length = 15 := rfl
example : treeM8.codeOf.length = 15 := rfl

/-- At bound P(t): every tree runs to `.done` with the right
    value in exactly its instruction count. -/
example : execPartial treeD.peak [] 7 treeD.codeOf [] = .done [.int 10] 7 := rfl
example : execPartial treeA.peak [] 13 treeA.codeOf [] = .done [.int 7] 13 := rfl
example : execPartial treeC.peak [] 15 treeC.codeOf [] = .done [.int 8] 15 := rfl
example : execPartial treeR8.peak [] 15 treeR8.codeOf [] = .done [.int 8] 15 := rfl
example : execPartial treeB8.peak [] 15 treeB8.codeOf [] = .done [.int 8] 15 := rfl
example : execPartial treeM8.peak [] 15 treeM8.codeOf [] = .done [.int 8] 15 := rfl

/-- At bound P(t) - 1: every tree traps with `.stackOverflow`
    (exactness -- one less than the peak fails). The used count
    is existentially bound: D traps at instruction 5, A/C at 2,
    R8 at 8, B8 at 12, M8 at 11 (checked by the `rfl` below). -/
example : ∃ u, execPartial (treeD.peak - 1) [] 7 treeD.codeOf [] = .trapped .stackOverflow u := ⟨5, rfl⟩
example : ∃ u, execPartial (treeA.peak - 1) [] 13 treeA.codeOf [] = .trapped .stackOverflow u := ⟨2, rfl⟩
example : ∃ u, execPartial (treeC.peak - 1) [] 15 treeC.codeOf [] = .trapped .stackOverflow u := ⟨2, rfl⟩
example : ∃ u, execPartial (treeR8.peak - 1) [] 15 treeR8.codeOf [] = .trapped .stackOverflow u := ⟨8, rfl⟩
example : ∃ u, execPartial (treeB8.peak - 1) [] 15 treeB8.codeOf [] = .trapped .stackOverflow u := ⟨12, rfl⟩
example : ∃ u, execPartial (treeM8.peak - 1) [] 15 treeM8.codeOf [] = .trapped .stackOverflow u := ⟨11, rfl⟩

/-- Summary: peak values and exactness for all six trees. -/
theorem peakStackBound92 :
    treeD.peak = 3 ∧ treeA.peak = 2 ∧ treeC.peak = 2 ∧
    treeR8.peak = 8 ∧ treeB8.peak = 4 ∧ treeM8.peak = 5 ∧
    execPartial treeD.peak [] 7 treeD.codeOf [] = .done [.int 10] 7 ∧
    execPartial treeR8.peak [] 15 treeR8.codeOf [] = .done [.int 8] 15 ∧
    (∃ u, execPartial (treeD.peak - 1) [] 7 treeD.codeOf [] = .trapped .stackOverflow u) ∧
    (∃ u, execPartial (treeR8.peak - 1) [] 15 treeR8.codeOf [] = .trapped .stackOverflow u) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨5, rfl⟩, ⟨8, rfl⟩⟩

#print axioms peakStackBound92
