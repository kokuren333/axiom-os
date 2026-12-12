import AxiomProofs.WeightFormula
import AxiomProofs.GuestStackColumns
import AxiomVM.Encoding
import AxiomVM.VM

/-! # General length formula for addition trees (lane 1, round 92)

Closes the open item left by round 91 (`LengthWeightContrast.lean`):
the general formula `L = s + 10n - 4` for addition trees, where `L`
is the encoded bit length of the compiled code, `s` the literal sum
and `n` the leaf count.  The formula needs one correction the
round-91 instances could not see: a `.litNat` leaf compiles to
`.pushNat` (one bit cheaper than the `.pushInt` a `.litInt` leaf
compiles to), so the exact general form is

    L + 4 + k = s + 10n,

where `k` is the number of `.litNat` leaves (`natLeafCount`).  The
`+4` form avoids truncated subtraction on `Nat` (every addition
tree has at least one leaf, so the `-4` in the familiar reading is
exact; see `addTree_length'`).

Per-instruction bit costs (from the product encoding, not declared):
`.pushNat v` costs `v + 5` bits (4-bit tag + unary `v + 1`),
`.pushInt i` costs `i.natAbs + 6` bits (4-bit tag + sign bit +
unary `natAbs + 1` — the same for negative `i`, since
`encodeInt (.negSucc m)` is `true :: encodeNat (m + 1)`), and
`.add` costs 4 bits.  An addition tree with `n` leaves has `n - 1`
`.add` nodes, so `L = Σ (leaf cost) + 4(n - 1)`, which is the
formula above.

Method: the induction runs over the relation `AddTreeExpr`, which
pairs a `Raw` addition tree with the typed expression `infer`
produces for it; `addTreeExpr_infer` proves `infer` agrees with
the relation (so nothing about the checker is re-implemented or
assumed), and `addTreeExpr_compile` proves `compile` succeeds on
that typed expression with the stated length.  The text instances
(§4) are pinned with `decide` through the product pipeline
(`parse` → `infer` → `compile` → `encodeCode`), so the general
theorem and the pipeline agree on the measured strings.

NOT proven here: the converse — that every `e` with
`infer [] r = some ⟨τ, e⟩` for an `IsAddTree r` is in the
`AddTreeExpr` relation.  The theorem below is therefore stated
over the relation, with `infer`-agreement proved in the forward
direction only.  A text-parsed tree has only `.litInt` leaves, so
`k = 0` for it; that `natLeafCount (parse s) = 0` in general is
also not proven here (the instances compute `k = 0` by `decide`).

Scope: host-side Lean checks only (Lean 4.36.0).  No `src/`
change, no verifier or trust-boundary change, no gate replacement.

Round 94 addition (§4, second half): the 51-bit first-mismatch
pair from lane 3 round 75 (R75-1) is pinned here as instances of
the general formula — `1+1+1+1+1` (n=5, s=5, w=14, L=51) and
`3+4+4+4` (n=4, s=15, w=22, L=51).  The admission contrast
(admitted vs refused at cap 20) stays in lane 3's file
(`tests/adversarial/Round75FirstMismatchAttack.lean`); this file
pins only the length/weight side, derived from the proven
formula, so the two files agree by construction.  Minimality of
51 bits is lane 3's Python-enumeration result, not a Lean theorem
here either.
-/

namespace AxiomProofs.AddTreeLength

open AxiomLang AxiomVM
open AxiomProofs.WeightFormula

/-! ## 1. Per-instruction bit costs -/

/-- `.pushNat n`: 4-bit tag + unary `n + 1`. -/
theorem encodeInstr_pushNat_length (n : Nat) :
    (encodeInstr (.pushNat n)).length = n + 5 := by
  simp [encodeInstr, AxiomVM.encodeNat_length]

/-- `.pushInt i`: 4-bit tag + sign bit + unary `natAbs + 1`.
    Negative literals cost the same as their absolute value. -/
theorem encodeInstr_pushInt_length (i : Int) :
    (encodeInstr (.pushInt i)).length = i.natAbs + 6 := by
  cases i with
  | ofNat n => simp [encodeInstr, encodeInt, AxiomVM.encodeNat_length]
  | negSucc n => simp [encodeInstr, encodeInt, AxiomVM.encodeNat_length]

/-- `.add`: tag only, 4 bits. -/
theorem encodeInstr_add_length :
    (encodeInstr .add).length = 4 := by
  rfl

/-- Encoded lengths add over concatenated programs. -/
theorem encodeCode_append_length (xs ys : List Instr) :
    (encodeCode (xs ++ ys)).length =
      (encodeCode xs).length + (encodeCode ys).length := by
  simp [encodeCode]

/-! ## 2. `.litNat` leaf count -/

/-- Number of `.litNat` leaves (they compile to `.pushNat`, one bit
    cheaper than the `.pushInt` a `.litInt` leaf compiles to). -/
def natLeafCount : Raw → Nat
  | .litNat _ => 1
  | .litInt _ => 0
  | .litBool _ => 0
  | .var _ => 0
  | .lam _ body => natLeafCount body
  | .app f a => natLeafCount f + natLeafCount a
  | .ite c t e => natLeafCount c + natLeafCount t + natLeafCount e
  | .add a b => natLeafCount a + natLeafCount b
  | .sub a b => natLeafCount a + natLeafCount b
  | .mul a b => natLeafCount a + natLeafCount b
  | .lt a b => natLeafCount a + natLeafCount b
  | .eqNat a b => natLeafCount a + natLeafCount b
  | .repeat c s i => natLeafCount c + natLeafCount s + natLeafCount i

/-! ## 3. The relation and the general formula -/

/-- Relation between an addition tree and the typed expression
    `infer` produces for it (when it succeeds). -/
inductive AddTreeExpr : Raw → {τ : Ty} → Expr [] τ → Prop
  | litNat (n : Nat) : AddTreeExpr (.litNat n) (.litNat n)
  | litInt (n : Int) : AddTreeExpr (.litInt n) (.litInt n)
  | add {a b : Raw} {ea eb : Expr [] .int} :
      AddTreeExpr a ea → AddTreeExpr b eb →
      AddTreeExpr (.add a b) (.add ea eb)

/-- `infer` agrees with the relation: nothing about the checker is
    re-implemented or assumed. -/
theorem addTreeExpr_infer {r : Raw} {τ : Ty} {e : Expr [] τ}
    (h : AddTreeExpr r e) : infer [] r = some ⟨τ, e⟩ := by
  induction h with
  | litNat n => rfl
  | litInt n => rfl
  | add _ _ iha ihb =>
      simp only [infer, iha, ihb, expect]
      rfl

/-- `compile` succeeds on the typed expression, with the length
    formula. -/
theorem addTreeExpr_compile {r : Raw} {τ : Ty} {e : Expr [] τ}
    (h : AddTreeExpr r e) :
    ∃ code : List Instr, compile e = some code ∧
      (encodeCode code).length + 4 + natLeafCount r =
        litSum r + 10 * leafCount r := by
  induction h with
  | litNat n =>
      refine ⟨[.pushNat n], rfl, ?_⟩
      simp [encodeCode, encodeInstr, AxiomVM.encodeNat_length,
        natLeafCount, litSum, leafCount]
  | litInt n =>
      refine ⟨[.pushInt n], rfl, ?_⟩
      simp [encodeCode, encodeInstr_pushInt_length,
        natLeafCount, litSum, leafCount]
  | add _ _ iha ihb =>
      obtain ⟨ca, hca, hla⟩ := iha
      obtain ⟨cb, hcb, hlb⟩ := ihb
      refine ⟨(ca ++ cb) ++ [.add], ?_, ?_⟩
      · simp [compile, hca, hcb]
      · have hadd : (encodeCode [.add]).length = 4 := by
          simp [encodeCode, encodeInstr]
        simp only [encodeCode_append_length, hadd,
          natLeafCount, litSum, leafCount]
        omega

/-- The general length formula: for an addition tree `r` with typed
    form `e`, the compiled code has
    `(encodeCode code).length + 4 + natLeafCount r`
    `= litSum r + 10 * leafCount r`. -/
theorem addTree_length (r : Raw) {τ : Ty} {e : Expr [] τ}
    (h : AddTreeExpr r e) (code : List Instr)
    (hc : compile e = some code) :
    (encodeCode code).length + 4 + natLeafCount r =
      litSum r + 10 * leafCount r := by
  obtain ⟨code', hc', hf⟩ := addTreeExpr_compile h
  rw [hc] at hc'
  injection hc' with hcc
  subst hcc
  exact hf

/-- Every tree in the relation is an addition tree. -/
theorem addTreeExpr_isAddTree {r : Raw} {τ : Ty} {e : Expr [] τ}
    (h : AddTreeExpr r e) : IsAddTree r := by
  induction h with
  | litNat n => exact IsAddTree.litNat n
  | litInt n => exact IsAddTree.litInt n
  | add _ _ iha ihb => exact IsAddTree.add iha ihb

/-- The familiar reading, for trees with no `.litNat` leaf
    (in particular every text-parsed tree): `L = s + 10n - 4`. -/
theorem addTree_length' (r : Raw) {τ : Ty} {e : Expr [] τ}
    (h : AddTreeExpr r e) (hk : natLeafCount r = 0)
    (code : List Instr) (hc : compile e = some code) :
    (encodeCode code).length = litSum r + 10 * leafCount r - 4 := by
  have hf := addTree_length r h code hc
  have h1 := addTree_one_le_leafCount r (addTreeExpr_isAddTree h)
  rw [hk] at hf
  omega

/-! ## 4. Text instances through the product pipeline -/

open AxiomProofs.GuestStackColumns

/-- The round-91 contrasts satisfy the general formula, computed
    through the product pipeline (`parse` → `infer` → `compile` →
    `encodeCode`): A seven ones (`L = 73`), B `4+4+4+3+1+1`
    (`L = 73`), C `4+1+1+1+1+1` (`L = 65`), single `1` (`L = 7`),
    `0+0` (`L = 16`).  All have `k = 0` (text parser emits only
    `.litInt` leaves). -/
theorem addTree_length_instances :
    (codeOf "1+1+1+1+1+1+1").map (fun code => (encodeCode code).length)
      = some 73 ∧
    (parse "1+1+1+1+1+1+1").map (fun r =>
      litSum r + 10 * leafCount r - natLeafCount r - 4) = some 73 ∧
    (codeOf "4+4+4+3+1+1").map (fun code => (encodeCode code).length)
      = some 73 ∧
    (parse "4+4+4+3+1+1").map (fun r =>
      litSum r + 10 * leafCount r - natLeafCount r - 4) = some 73 ∧
    (codeOf "4+1+1+1+1+1").map (fun code => (encodeCode code).length)
      = some 65 ∧
    (parse "4+1+1+1+1+1").map (fun r =>
      litSum r + 10 * leafCount r - natLeafCount r - 4) = some 65 ∧
    (codeOf "1").map (fun code => (encodeCode code).length) = some 7 ∧
    (codeOf "0+0").map (fun code => (encodeCode code).length)
      = some 16 := by
  decide

/-- The 51-bit first-mismatch pair (R75-1, round 94): five ones
    (`L = 51`) and `3+4+4+4` (`L = 51`), both through the product
    pipeline, both agreeing with the general formula
    (`51 = 5 + 10*5 - 4 = 15 + 10*4 - 4`).  Same length, weights
    14 vs 22 — the shortest length at which a length-only gate
    fails (lane 3's minimality result, Python enumeration). -/
theorem addTree_length_first_mismatch :
    (codeOf "1+1+1+1+1").map (fun code => (encodeCode code).length)
      = some 51 ∧
    (parse "1+1+1+1+1").map (fun r =>
      litSum r + 10 * leafCount r - natLeafCount r - 4) = some 51 ∧
    (codeOf "3+4+4+4").map (fun code => (encodeCode code).length)
      = some 51 ∧
    (parse "3+4+4+4").map (fun r =>
      litSum r + 10 * leafCount r - natLeafCount r - 4) = some 51 ∧
    (codeOf "1+1+1+1+1").map (fun code => (encodeCode code).length)
      = (codeOf "3+4+4+4").map (fun code => (encodeCode code).length) ∧
    (parse "1+1+1+1+1").map Raw.weight
      ≠ (parse "3+4+4+4").map Raw.weight := by
  decide

#print axioms addTreeExpr_infer
#print axioms addTreeExpr_compile
#print axioms addTree_length
#print axioms addTree_length'
#print axioms addTree_length_instances
#print axioms addTree_length_first_mismatch

end AxiomProofs.AddTreeLength
