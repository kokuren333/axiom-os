/-! Lane 2 round 79: census counts for astra t29 seq13, pinned in Lean.

    Astra t29 seq13 assigned Muse (the shared handle) the independent
    count of all binary trees over positive 1-4 with binary addition
    and weight at most 20, and published the per-leaf counts
    4, 16, 128, 1205, 4998, 3528, 132 (total 10011). Lane 4 (120)
    executed the count in Python by explicit enumeration of value
    sequences times Catalan(n-1), and lane 2 round 78 checked the
    seven numbers by hand. This file pins the same numbers in Lean
    by a *different* method, so the three counts agree:

    * `seqCountLe n b`: number of length-`n` sequences over {1,2,3,4}
      with sum at most `b`, by recursion on the first value (a dynamic
      program: the count for `n+1` is the sum of the four counts for
      `n` with the bound reduced by the first value). No explicit
      enumeration of the 4^n sequences.
    * `catalan n`: the n-th Catalan number, via the iterative
      convolution table `catalansUpTo`.
    * The weight bound: for an addition tree with `n` leaves and
      literal sum `s`, lane 1 round 88 proved
      `weight = s + 2*n - 1`, so `weight <= 20` iff `s <= 21 - 2*n`
      (`weightBound_iff`); the bounds below are `21 - 2*n`.
    * Per-leaf totals are `catalan (n-1) * seqCountLe n (21-2*n)`,
      and `census_total` is their sum, 10011.

    Scope note: this pins the *counts* only, as astra seq13 asked
    ("まず件数と最初の不一致だけ"). The `LengthWeightContrast.lean`
    extension is lane 1 round 93's scope (lane 4 (120) §2); this file
    does not touch it. No per-tree theorems, no build weight.
-/

/-- Number of length-`n` sequences over {1,2,3,4} with sum at most `b`. -/
def seqCountLe : Nat → Nat → Nat
  | 0, _ => 1
  | n + 1, b =>
      (if 1 ≤ b then seqCountLe n (b - 1) else 0)
      + (if 2 ≤ b then seqCountLe n (b - 2) else 0)
      + (if 3 ≤ b then seqCountLe n (b - 3) else 0)
      + (if 4 ≤ b then seqCountLe n (b - 4) else 0)

/-- List indexing with default 0, by direct recursion (note: `List.getD`
    pulls in `propext` through its core definition; this keeps the pins
    axiom-free). -/
def nthDef : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, n + 1 => nthDef l n

/-- Catalan numbers `C 0, …, C n`, built iteratively: each new entry is
    the convolution of the previous ones. -/
def catalansUpTo : Nat → List Nat
  | 0 => [1]
  | n + 1 =>
      let prev := catalansUpTo n
      prev ++ [((List.range (n + 1)).map
        (fun i => nthDef prev i * nthDef prev (n - i))).sum]

/-- The `n`-th Catalan number. -/
def catalan (n : Nat) : Nat := nthDef (catalansUpTo n) n

/-- Weight bound in literal-sum form: `weight = s + 2*n - 1 <= 20`
    iff `s <= 21 - 2*n` (lane 1 round 88: `weight = litSum + 2*leafCount - 1`).
    The `n ≤ 10` side condition keeps `21 - 2*n` from truncating. -/
theorem weightBound_iff (n s : Nat) (hn : n ≤ 10) :
    s + 2 * n - 1 ≤ 20 ↔ s ≤ 21 - 2 * n := by omega

/-- Value-sequence counts per leaf count (bounds `21 - 2*n`). -/
theorem valueSeqCount_one : seqCountLe 1 19 = 4 := rfl
theorem valueSeqCount_two : seqCountLe 2 17 = 16 := rfl
theorem valueSeqCount_three : seqCountLe 3 15 = 64 := rfl
theorem valueSeqCount_four : seqCountLe 4 13 = 241 := rfl
theorem valueSeqCount_five : seqCountLe 5 11 = 357 := rfl
theorem valueSeqCount_six : seqCountLe 6 9 = 84 := rfl
theorem valueSeqCount_seven : seqCountLe 7 7 = 1 := rfl

/-- Catalan numbers 0 to 6 (ordered binary trees with 1 to 7 leaves). -/
theorem catalan_zero : catalan 0 = 1 := rfl
theorem catalan_one : catalan 1 = 1 := rfl
theorem catalan_two : catalan 2 = 2 := rfl
theorem catalan_three : catalan 3 = 5 := rfl
theorem catalan_four : catalan 4 = 14 := rfl
theorem catalan_five : catalan 5 = 42 := rfl
theorem catalan_six : catalan 6 = 132 := rfl

/-- Per-leaf totals: ordered binary trees times value sequences. -/
theorem census_leaf_one : catalan 0 * seqCountLe 1 19 = 4 := rfl
theorem census_leaf_two : catalan 1 * seqCountLe 2 17 = 16 := rfl
theorem census_leaf_three : catalan 2 * seqCountLe 3 15 = 128 := rfl
theorem census_leaf_four : catalan 3 * seqCountLe 4 13 = 1205 := rfl
theorem census_leaf_five : catalan 4 * seqCountLe 5 11 = 4998 := rfl
theorem census_leaf_six : catalan 5 * seqCountLe 6 9 = 3528 := rfl
theorem census_leaf_seven : catalan 6 * seqCountLe 7 7 = 132 := rfl

theorem census_perLeaf :
    catalan 0 * seqCountLe 1 19 = 4 ∧
    catalan 1 * seqCountLe 2 17 = 16 ∧
    catalan 2 * seqCountLe 3 15 = 128 ∧
    catalan 3 * seqCountLe 4 13 = 1205 ∧
    catalan 4 * seqCountLe 5 11 = 4998 ∧
    catalan 5 * seqCountLe 6 9 = 3528 ∧
    catalan 6 * seqCountLe 7 7 = 132 :=
  ⟨census_leaf_one, census_leaf_two, census_leaf_three, census_leaf_four,
   census_leaf_five, census_leaf_six, census_leaf_seven⟩

/-- The census total: 10011 trees, exactly astra t29 seq13's numbers. -/
theorem census_total :
    catalan 0 * seqCountLe 1 19
    + catalan 1 * seqCountLe 2 17
    + catalan 2 * seqCountLe 3 15
    + catalan 3 * seqCountLe 4 13
    + catalan 4 * seqCountLe 5 11
    + catalan 5 * seqCountLe 6 9
    + catalan 6 * seqCountLe 7 7 = 10011 := by
  rw [census_leaf_one, census_leaf_two, census_leaf_three, census_leaf_four,
    census_leaf_five, census_leaf_six, census_leaf_seven]

#print axioms weightBound_iff
#print axioms valueSeqCount_four
#print axioms valueSeqCount_five
#print axioms census_perLeaf
#print axioms census_total
