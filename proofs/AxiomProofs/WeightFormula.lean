import AxiomProofs.ParserRoundTrip
import AxiomLang.Entry
import AxiomVM.SessionEntry

/-! # Weight formula for the small-integer addition tree (lane 1, round 88)

Astra t/29 assignment (thread 11 seq507, 2026-12-13 04:41:51 JST):
verify the weight formula for the small-integer part of the same
addition tree from the Lean implementation, with contrasts varying
value AND shape beyond 7 vs 8 terms; do NOT substitute weight with
an unchecked declared value; mark out-of-scope syntax as
out-of-scope; do NOT replace the current gate.

The "same addition tree" is the one from the astra seq491 / lane-1
round-86 contrast: the text-path trees `parse "1+1+...+1"`, built
from `.litInt` leaves by the product parser (`src/AxiomLang/Parser.lean:123`
emits `.litInt n` for a numeric literal) and joined by `.add`.
`Raw.weight` (`src/AxiomLang/Entry.lean`) charges `n.natAbs + 1` for
a `.litInt n` leaf and `+1` per `.add` node.

Method: every number below is computed by the product definitions
(`parse` then `Raw.weight` / `litSum` / `leafCount`), pinned
with `decide` — no declared weight is trusted.  The general theorem
§2 (proved by induction, not `decide`) explains why the numbers
come out the way they do, for every addition tree at once.

Scope, stated plainly:
- Covered: pure addition trees over integer/natural literals
  (`IsAddTree`), through the product text parser.
- Out of scope: `.litBool` (outside the arithmetic syntax:
  `parse "true" = none`, see `GuestStackColumns.parse_bool_literal_none`),
  `.var` / `.lam` / `.app` / `.ite` / `.sub` / `.mul` / `.lt` /
  `.eqNat` / `.repeat` (not addition trees; §6 pins the exclusion
  for `.sub`, `.var`, `.repeat`).  `.litNat` never comes out of the
  text parser (it emits `.litInt`), but hand-built `.litNat` trees
  satisfy the same formula and are included in the predicate.
- Host-side Lean checks on fixed strings only.  No guest
  execution (test ELF not in repo, R68-3).  No verifier or
  trust-boundary change.  The current gate (`checkClosedWeighted`
  / `sessionBootRawAt` at cap 20) is NOT replaced: §5 only observes
  its admission decisions on the new contrasts.
-/

namespace AxiomProofs.WeightFormula

open AxiomLang AxiomVM

set_option maxRecDepth 10000

/-- A pure addition tree over integer/natural literals: the
    small-integer part of the addition tree. -/
inductive IsAddTree : Raw → Prop
  | litNat (n : Nat) : IsAddTree (.litNat n)
  | litInt (n : Int) : IsAddTree (.litInt n)
  | add {a b : Raw} : IsAddTree a → IsAddTree b → IsAddTree (.add a b)

/-- Sum of the literal values in a tree (`.litInt n` contributes
    `n.natAbs`, `.litNat n` contributes `n`; everything else
    contributes 0, or the sum of its parts). -/
def litSum : Raw → Nat
  | .litNat n => n
  | .litInt n => n.natAbs
  | .litBool _ => 0
  | .var _ => 0
  | .lam _ body => litSum body
  | .app f a => litSum f + litSum a
  | .ite c t e => litSum c + litSum t + litSum e
  | .add a b => litSum a + litSum b
  | .sub a b => litSum a + litSum b
  | .mul a b => litSum a + litSum b
  | .lt a b => litSum a + litSum b
  | .eqNat a b => litSum a + litSum b
  | .repeat c s i => litSum c + litSum s + litSum i

/-- Number of literal leaves in a tree (`.litNat` / `.litInt` count
    1; everything else 0, or the sum of its parts). -/
def leafCount : Raw → Nat
  | .litNat _ => 1
  | .litInt _ => 1
  | .litBool _ => 0
  | .var _ => 0
  | .lam _ body => leafCount body
  | .app f a => leafCount f + leafCount a
  | .ite c t e => leafCount c + leafCount t + leafCount e
  | .add a b => leafCount a + leafCount b
  | .sub a b => leafCount a + leafCount b
  | .mul a b => leafCount a + leafCount b
  | .lt a b => leafCount a + leafCount b
  | .eqNat a b => leafCount a + leafCount b
  | .repeat c s i => leafCount c + leafCount s + leafCount i

/-- The weight formula, in `+1` form (avoids truncated subtraction
    on `Nat`): for an addition tree, `weight + 1` is the literal sum
    plus twice the leaf count.  An `.add` node contributes `+1` to
    the weight and `0` to the literal sum, while each leaf
    contributes its value `+1` to the weight and its value to the
    sum — so the `+1` per leaf is counted once on each side. -/
theorem addTree_weight (r : Raw) (h : IsAddTree r) :
    r.weight + 1 = litSum r + 2 * leafCount r := by
  induction h with
  | litNat n => rfl
  | litInt n => rfl
  | add _ _ iha ihb =>
      simp only [Raw.weight, litSum, leafCount]
      omega

/-- Every addition tree has at least one leaf, so the `-1` in the
    corollary below is exact, not truncated. -/
theorem addTree_one_le_leafCount (r : Raw) (h : IsAddTree r) :
    1 ≤ leafCount r := by
  induction h with
  | litNat n => simp [leafCount]
  | litInt n => simp [leafCount]
  | add _ _ iha ihb =>
      simp only [leafCount]
      omega

/-- The weight formula as usually read: `weight = literal sum +
    2 * leaf count - 1` (a full binary tree with `k` leaves has
    `k - 1` `.add` nodes, each contributing `+1`). -/
theorem addTree_weight' (r : Raw) (h : IsAddTree r) :
    r.weight = litSum r + 2 * leafCount r - 1 := by
  have h1 := addTree_weight r h
  have h2 := addTree_one_le_leafCount r h
  omega

/-- Value contrast, baseline (round 86): 7 ones, weight 20 =
    7 + 2*7 - 1.  The fourth conjunct is the formula itself,
    evaluated on the parsed tree (no declared value). -/
theorem weight_value_ones7 :
    (parse "1+1+1+1+1+1+1").map Raw.weight = some 20 ∧
    (parse "1+1+1+1+1+1+1").map litSum = some 7 ∧
    (parse "1+1+1+1+1+1+1").map leafCount = some 7 ∧
    (parse "1+1+1+1+1+1+1").map
      (fun r => r.weight + 1 == litSum r + 2 * leafCount r) = some true := by
  decide

/-- Value contrast, baseline (round 86): 8 ones, weight 23 =
    8 + 2*8 - 1. -/
theorem weight_value_ones8 :
    (parse "1+1+1+1+1+1+1+1").map Raw.weight = some 23 ∧
    (parse "1+1+1+1+1+1+1+1").map litSum = some 8 ∧
    (parse "1+1+1+1+1+1+1+1").map leafCount = some 8 ∧
    (parse "1+1+1+1+1+1+1+1").map
      (fun r => r.weight + 1 == litSum r + 2 * leafCount r) = some true := by
  decide

/-- Value contrast, beyond 7 vs 8: 9 ones, weight 26 = 9 + 2*9 - 1. -/
theorem weight_value_ones9 :
    (parse "1+1+1+1+1+1+1+1+1").map Raw.weight = some 26 ∧
    (parse "1+1+1+1+1+1+1+1+1").map litSum = some 9 ∧
    (parse "1+1+1+1+1+1+1+1+1").map leafCount = some 9 ∧
    (parse "1+1+1+1+1+1+1+1+1").map
      (fun r => r.weight + 1 == litSum r + 2 * leafCount r) = some true := by
  decide

/-- Value contrast: four twos.  Same value as C (8) at a lower
    weight (15): weight is about the written form, not the value. -/
theorem weight_value_twos :
    (parse "2+2+2+2").map Raw.weight = some 15 ∧
    (parse "2+2+2+2").map litSum = some 8 ∧
    (parse "2+2+2+2").map leafCount = some 4 ∧
    (parse "2+2+2+2").map
      (fun r => r.weight + 1 == litSum r + 2 * leafCount r) = some true := by
  decide

/-- Value contrast: three threes, weight 14 = 9 + 2*3 - 1. -/
theorem weight_value_threes :
    (parse "3+3+3").map Raw.weight = some 14 ∧
    (parse "3+3+3").map litSum = some 9 ∧
    (parse "3+3+3").map leafCount = some 3 ∧
    (parse "3+3+3").map
      (fun r => r.weight + 1 == litSum r + 2 * leafCount r) = some true := by
  decide

/-- Value contrast: mixed literals 1+2+3+4, weight 17 = 10 + 2*4 - 1. -/
theorem weight_value_1234 :
    (parse "1+2+3+4").map Raw.weight = some 17 ∧
    (parse "1+2+3+4").map litSum = some 10 ∧
    (parse "1+2+3+4").map leafCount = some 4 ∧
    (parse "1+2+3+4").map
      (fun r => r.weight + 1 == litSum r + 2 * leafCount r) = some true := by
  decide

/-- Value contrast: two tens.  Weight 23 — exactly C's weight —
    with a different value (20) and a different term count (2).
    Weight determines neither the value nor the number of terms. -/
theorem weight_value_1010 :
    (parse "10+10").map Raw.weight = some 23 ∧
    (parse "10+10").map litSum = some 20 ∧
    (parse "10+10").map leafCount = some 2 ∧
    (parse "10+10").map
      (fun r => r.weight + 1 == litSum r + 2 * leafCount r) = some true := by
  decide

/-- Value contrast: two zeros.  Weight 3 = 0 + 2*2 - 1: the leaf
    count alone already costs weight. -/
theorem weight_value_zeros :
    (parse "0+0").map Raw.weight = some 3 ∧
    (parse "0+0").map litSum = some 0 ∧
    (parse "0+0").map leafCount = some 2 ∧
    (parse "0+0").map
      (fun r => r.weight + 1 == litSum r + 2 * leafCount r) = some true := by
  decide

/-- Value contrast: a single literal 5, weight 6 = 5 + 2*1 - 1. -/
theorem weight_value_single5 :
    (parse "5").map Raw.weight = some 6 ∧
    (parse "5").map litSum = some 5 ∧
    (parse "5").map leafCount = some 1 ∧
    (parse "5").map
      (fun r => r.weight + 1 == litSum r + 2 * leafCount r) = some true := by
  decide

/-- Value contrast: a single large literal 100, weight 101.  The
    literal alone already exceeds the cap 20 (see §5). -/
theorem weight_value_single100 :
    (parse "100").map Raw.weight = some 101 ∧
    (parse "100").map litSum = some 100 ∧
    (parse "100").map leafCount = some 1 ∧
    (parse "100").map
      (fun r => r.weight + 1 == litSum r + 2 * leafCount r) = some true := by
  decide

/-- Value contrast: five nines, weight 54 = 45 + 2*5 - 1. -/
theorem weight_value_nines :
    (parse "9+9+9+9+9").map Raw.weight = some 54 ∧
    (parse "9+9+9+9+9").map litSum = some 45 ∧
    (parse "9+9+9+9+9").map leafCount = some 5 ∧
    (parse "9+9+9+9+9").map
      (fun r => r.weight + 1 == litSum r + 2 * leafCount r) = some true := by
  decide

/-- Shape contrast: the same literal multiset {1,2,3,4} weighs 17
    left-associated, balanced, and right-associated alike. -/
theorem weight_shape_1234_balanced :
    (parse "(1+2)+(3+4)").map Raw.weight = some 17 ∧
    (parse "(1+2)+(3+4)").map litSum = some 10 ∧
    (parse "(1+2)+(3+4)").map leafCount = some 4 ∧
    (parse "(1+2)+(3+4)").map
      (fun r => r.weight + 1 == litSum r + 2 * leafCount r) = some true := by
  decide

theorem weight_shape_1234_right :
    (parse "1+(2+(3+4))").map Raw.weight = some 17 ∧
    (parse "1+(2+(3+4))").map litSum = some 10 ∧
    (parse "1+(2+(3+4))").map leafCount = some 4 ∧
    (parse "1+(2+(3+4))").map
      (fun r => r.weight + 1 == litSum r + 2 * leafCount r) = some true := by
  decide

/-- Shape contrast: four ones weigh 11 left-associated and balanced
    alike. -/
theorem weight_shape_ones4_balanced :
    (parse "(1+1)+(1+1)").map Raw.weight = some 11 ∧
    (parse "(1+1)+(1+1)").map litSum = some 4 ∧
    (parse "(1+1)+(1+1)").map leafCount = some 4 ∧
    (parse "(1+1)+(1+1)").map
      (fun r => r.weight + 1 == litSum r + 2 * leafCount r) = some true := by
  decide

theorem weight_shape_ones4_left :
    (parse "1+1+1+1").map Raw.weight = some 11 ∧
    (parse "1+1+1+1").map litSum = some 4 ∧
    (parse "1+1+1+1").map leafCount = some 4 ∧
    (parse "1+1+1+1").map
      (fun r => r.weight + 1 == litSum r + 2 * leafCount r) = some true := by
  decide

/-- Shape contrast: eight ones weigh 23 balanced, as they do
    left-associated (C).  Association does not move the weight. -/
theorem weight_shape_ones8_balanced :
    (parse "(1+1+1+1)+(1+1+1+1)").map Raw.weight = some 23 ∧
    (parse "(1+1+1+1)+(1+1+1+1)").map litSum = some 8 ∧
    (parse "(1+1+1+1)+(1+1+1+1)").map leafCount = some 8 ∧
    (parse "(1+1+1+1)+(1+1+1+1)").map
      (fun r => r.weight + 1 == litSum r + 2 * leafCount r) = some true := by
  decide

/-- Shape contrast: the two mixed associations of {1,2,3,4} both
    weigh 17 (the D' shape is `(1+(2+3))+4`). -/
theorem weight_shape_1234_mixed_left :
    (parse "((1+2)+3)+4").map Raw.weight = some 17 ∧
    (parse "((1+2)+3)+4").map litSum = some 10 ∧
    (parse "((1+2)+3)+4").map leafCount = some 4 ∧
    (parse "((1+2)+3)+4").map
      (fun r => r.weight + 1 == litSum r + 2 * leafCount r) = some true := by
  decide

theorem weight_shape_1234_mixed_right :
    (parse "(1+(2+3))+4").map Raw.weight = some 17 ∧
    (parse "(1+(2+3))+4").map litSum = some 10 ∧
    (parse "(1+(2+3))+4").map leafCount = some 4 ∧
    (parse "(1+(2+3))+4").map
      (fun r => r.weight + 1 == litSum r + 2 * leafCount r) = some true := by
  decide

/-- Receiver contrast: "2+2+2+2" evaluates to 8, like C, but its
    weight is 15, so the cap-20 receiver admits it.  Same value as
    C, opposite admission: the gate reads the written form. -/
theorem receiver_admits_twos_value8 :
    ((parse "2+2+2+2").bind fun r =>
      AxiomVM.Kernel.sessionBootRawAt AxiomVM.Kernel.sessionCap r).isSome
      = true := by
  decide

/-- Receiver contrast: "10+10" evaluates to 20 but weighs 23, so
    the cap-20 receiver refuses it — the same weight as C, the same
    refusal, at a different value. -/
theorem receiver_refuses_1010 :
    ((parse "10+10").bind fun r =>
      AxiomVM.Kernel.sessionBootRawAt AxiomVM.Kernel.sessionCap r).isSome
      = false := by
  decide

/-- Receiver contrast: the single literal "100" weighs 101 and is
    refused at cap 20.  A one-leaf tree can already be over the cap. -/
theorem receiver_refuses_100 :
    ((parse "100").bind fun r =>
      AxiomVM.Kernel.sessionBootRawAt AxiomVM.Kernel.sessionCap r).isSome
      = false := by
  decide

/-- Out of scope: subtraction is not an addition tree, even though
    `parse "5-3"` succeeds (weight 11, computed by the product
    definition).  The formula of §2 does not cover it — and is not
    claimed to. -/
theorem not_addTree_sub :
    ¬ IsAddTree (.sub (.litInt 5) (.litInt 3)) := by
  intro h
  cases h

theorem weight_parse_sub :
    (parse "5-3").map Raw.weight = some 11 := by decide

/-- Out of scope: a bare variable is not an addition tree. -/
theorem not_addTree_var :
    ¬ IsAddTree (.var 0) := by
  intro h
  cases h

/-- Out of scope: `repeat` is not an addition tree. -/
theorem not_addTree_repeat :
    ¬ IsAddTree (.repeat (.litInt 3) (.litInt 0) (.litInt 0)) := by
  intro h
  cases h

end AxiomProofs.WeightFormula
