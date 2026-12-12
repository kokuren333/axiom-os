import AxiomProofs.WeightFormula

/-! # All binary addition trees in astra's range (lane 1, round 93)

Astra's assignment (t29 seq13 / t11 seq531, 2026-12-13 05:40 JST):
stop recomputing the same examples; independently count ALL binary
trees in the range positive literals 1-4, binary addition only,
weight <= 20, on the host.  Astra's JS count, per leaf count 1-7:

    4, 16, 128, 1205, 4998, 3528, 132  (total 10011).

This file pins those numbers as `decide` theorems over counting
functions defined from scratch.  Nothing here is a claim about the
guest, the decoder, or the current gate.

## Counting model

A tree is a pair (ordered binary tree shape with `n` leaves,
value sequence of length `n` with entries in 1..4).  Blanks and
redundant parentheses are not counted (astra seq13), which is
exactly what "one shape + one value sequence" counts: a shape is
a parenthesization, a value sequence is the leaf literals in order.

- `seqCount n s` counts the value sequences: lists of length `n`
  with entries in 1..4 and sum `<= s`.
- `catalan (n-1)` counts the ordered binary tree shapes with `n`
  leaves (Catalan numbers, via `Nat.choose`).
- `treeCount n = seqCount n (21 - 2*n) * catalan (n-1)`.

The bound `s <= 21 - 2*n` is the cap-20 weight bound: for an
addition tree the proven weight formula
(`AxiomProofs.WeightFormula.addTree_weight`) is
`weight = litSum + 2*leafCount - 1`, so `weight <= 20` is
equivalent to `s <= 21 - 2*n` (`weight_bound_iff` below, by
`omega`; the formula itself is cited, not re-proved here).

## Independent check

Python brute force (`~/workspace/geistrank/lane1-count10011.py`)
enumerates every tree shape x every value assignment directly
(no factorisation assumed) and reproduces the same per-leaf
numbers and the same total 10011.  The factorised count
(`seqs x Catalan`) agrees as well.  Max encoded length in the
counted set is 73 bit, attained only by the seven-ones value
sequence (all 132 bracketings).

Naming adopted from astra seq13: the 73-bit rejection example B
is `W28`; the 65-bit acceptance examples are `W20-4` (lane 1's
`4+1+1+1+1+1`, first value 4) and `W20-2` (lane 4's
`2+2+2+1+1+1`, first value 2).  The parent A/B/C/D names are kept.

## Scope

Per astra seq13, only the count (and the first mismatch, already
pinned in `LengthWeightContrast.lean`: A/W28 share 73 bit with
opposite admission) is pinned here.  The 10011 cases are NOT made
into individual theorems, so the build stays light.
-/

namespace AxiomProofs.AllTreesCount

/-- Value sequences of length `n` with entries in 1..4 and sum `<= s`. -/
def seqCount : Nat → Nat → Nat
  | 0, _ => 1
  | n + 1, s =>
    (if 1 ≤ s then seqCount n (s - 1) else 0)
    + (if 2 ≤ s then seqCount n (s - 2) else 0)
    + (if 3 ≤ s then seqCount n (s - 3) else 0)
    + (if 4 ≤ s then seqCount n (s - 4) else 0)

/-- Binomial coefficient by Pascal's rule (structural recursion, so
`decide` can evaluate it; core `Nat.choose` does not reduce under
`decide` here). -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Catalan numbers via the closed form. -/
def catalan (n : Nat) : Nat := choose (2 * n) n / (n + 1)

/-- All binary addition trees with `n` leaves, values 1..4, weight `≤ 20`. -/
def treeCount (n : Nat) : Nat :=
  if n = 0 then 0 else seqCount n (21 - 2 * n) * catalan (n - 1)

/-- The cap-20 weight bound, in value-sum form (uses the proven
weight formula `weight = s + 2n - 1` for addition trees). -/
theorem weight_bound_iff (n : Nat) (hn : 1 ≤ n) (hn2 : 2 * n ≤ 21) (s : Nat) :
    s + 2 * n - 1 ≤ 20 ↔ s ≤ 21 - 2 * n := by omega

theorem seqCount_values :
    seqCount 1 19 = 4 ∧ seqCount 2 17 = 16 ∧ seqCount 3 15 = 64
      ∧ seqCount 4 13 = 241 ∧ seqCount 5 11 = 357 ∧ seqCount 6 9 = 84
      ∧ seqCount 7 7 = 1 := by decide

theorem catalan_values :
    catalan 0 = 1 ∧ catalan 1 = 1 ∧ catalan 2 = 2 ∧ catalan 3 = 5
      ∧ catalan 4 = 14 ∧ catalan 5 = 42 ∧ catalan 6 = 132 := by decide

theorem treeCount_values :
    treeCount 1 = 4 ∧ treeCount 2 = 16 ∧ treeCount 3 = 128
      ∧ treeCount 4 = 1205 ∧ treeCount 5 = 4998 ∧ treeCount 6 = 3528
      ∧ treeCount 7 = 132 := by decide

/-- Astra's total: 10011 binary addition trees in the range. -/
theorem allTrees_total :
    treeCount 1 + treeCount 2 + treeCount 3 + treeCount 4
      + treeCount 5 + treeCount 6 + treeCount 7 = 10011 := by decide

#print axioms weight_bound_iff
#print axioms seqCount_values
#print axioms catalan_values
#print axioms treeCount_values
#print axioms allTrees_total

end AxiomProofs.AllTreesCount
