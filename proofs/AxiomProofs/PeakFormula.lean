import AxiomProofs.CompileDepthTail
import AxiomProofs.WeightFormula
import AxiomProofs.AddTreeLength

/-! # Peak stack depth: dot's formula as a Lean theorem (lane 1, round 104)

Proves the general peak formula left open by round 103
(`CompileDepthTail.lean`: only the three instances A / C / D were
pinned there, with the general formula explicitly NOT proved).

Dot's formula (t11 seq592, post 960): for left-to-right addition
evaluation, the peak stack depth of a leaf is 1 and of a sum is
`P(a+b) = max (P(a), 1 + P(b))` — while the right side is evaluated,
the left side's result stays on the stack. Dot checked it by JS
enumeration over all 626 addition shapes with 1–8 leaves; lane 2
round 91 checked it by `execPartial` (fixing D's peak to 3, not 2);
lane 4 (134) re-enumerated it in Python. This file is the proof-side
statement: `treePeak` is dot's formula on `Raw` addition trees, and
`addTreeExpr_peakDepth` shows the product compiler's output really
peaks there — `peakDepth (compile e) = treePeak r` for every addition
tree, proved by induction on `AddTreeExpr`, not by `decide` on
instances. The shape contrast (same three leaves, left-associated
peak 2 vs right-associated peak 3) is pinned both on `treePeak` and
on the compiled code.

Scope: pure addition trees (`IsAddTree` / `AddTreeExpr`) only.
`treePeak` is defined on all of `Raw` by a total structural
recursion, but only its `IsAddTree` values carry the peak meaning;
other branches are a plain structural extension with no peak claim
attached. No `src/` change, no verifier or trust-boundary change.
All theorems below are inductions on the compiler / checker
definitions plus `decide` pins on concrete terms; no `sorry` /
`admit`.
-/

namespace AxiomProofs.PeakFormula

open AxiomLang AxiomVM
open AxiomProofs.CompileDepth
open AxiomProofs.CompileDepthTail
open AxiomProofs.WeightFormula
open AxiomProofs.AddTreeLength

/-- Dot's peak formula on `Raw`: a leaf peaks at 1; a binary
    operator evaluates its left side first, so the right side's
    peak is shifted by the one value left on the stack. The
    `.add` / `.sub` / `.mul` / `.lt` / `.eqNat` branches share
    the same recurrence (they all compile to `ca ++ cb ++ [op]`);
    the other branches are a plain structural extension — no peak
    claim is attached to them, since `compile` is `none` there
    (`.lam` / `.app`) or the fragment is out of scope. -/
def treePeak : Raw → Nat
  | .litNat _ => 1
  | .litInt _ => 1
  | .litBool _ => 1
  | .var _ => 1
  | .lam _ body => treePeak body
  | .app f a => max (treePeak f) (treePeak a)
  | .ite c t e => max (treePeak c) (max (treePeak t) (treePeak e))
  | .add a b => max (treePeak a) (1 + treePeak b)
  | .sub a b => max (treePeak a) (1 + treePeak b)
  | .mul a b => max (treePeak a) (1 + treePeak b)
  | .lt a b => max (treePeak a) (1 + treePeak b)
  | .eqNat a b => max (treePeak a) (1 + treePeak b)
  | .repeat c s i => max (treePeak c) (max (treePeak s) (treePeak i))

/-- Every addition tree peaks at depth at least 1. -/
theorem treePeak_pos (r : Raw) (h : IsAddTree r) : 1 ≤ treePeak r := by
  induction h with
  | litNat n => simp [treePeak]
  | litInt n => simp [treePeak]
  | add _ _ iha ihb =>
      simp only [treePeak]
      omega

/-- Unfolding `peakDepth` on a cons cell, as a rewrite rule (so
    the append lemma below can control exactly how far the
    definition is unfolded). -/
theorem peakDepth_cons (i : Instr) (is : List Instr) :
    peakDepth (i :: is) = max (instrDelta i) (instrDelta i + peakDepth is) :=
  rfl

/-- `peakDepth` splits over append, for a non-empty left part:
    the peak of `l₁ ++ l₂` is the deeper of the left part's own
    peak and the left part's final depth plus the right part's
    peak. The non-empty side condition is load-bearing:
    `peakDepth [] = 0` floors the empty list, so for `l₁ = []`
    the right side would read `max 0 (peakDepth l₂)`, which
    disagrees with `peakDepth l₂` when the right part alone peaks
    below 0 (e.g. `[.add]`). -/
theorem peakDepth_append {l₁ l₂ : List Instr} (h₁ : l₁ ≠ []) :
    peakDepth (l₁ ++ l₂)
      = max (peakDepth l₁) (depthAfter l₁ + peakDepth l₂) := by
  cases l₁ with
  | nil => exact absurd rfl h₁
  | cons i is =>
    cases is with
    | nil =>
        simp only [List.cons_append, List.nil_append,
          peakDepth, depthAfter]
        omega
    | cons j js =>
        have ih := peakDepth_append (l₁ := j :: js) (l₂ := l₂) (by simp)
        rw [List.cons_append, peakDepth_cons, peakDepth_cons, ih]
        simp only [depthAfter]
        omega

/-- A single instruction peaks at its own stack effect. -/
theorem peakDepth_singleton (i : Instr) :
    peakDepth [i] = instrDelta i := by
  simp [peakDepth]

/-- The compiled shape of a binary-operator node, as a standalone
    lemma (so the main induction below never has to name the
    sub-expressions). -/
theorem compile_add_shape {Γ : List Ty} {a b : Expr Γ .int}
    {code : List Instr} (h : compile (.add a b) = some code) :
    ∃ ca cb : List Instr, compile a = some ca ∧ compile b = some cb ∧
      code = (ca ++ cb) ++ [.add] := by
  by_cases hca : compile a = none
  · simp [compile, hca] at h
  · obtain ⟨ca, hca⟩ := (Option.eq_none_or_eq_some _).resolve_left hca
    by_cases hcb : compile b = none
    · simp [compile, hca, hcb] at h
    · obtain ⟨cb, hcb⟩ := (Option.eq_none_or_eq_some _).resolve_left hcb
      simp only [compile, hca, hcb, Option.some.injEq] at h
      exact ⟨ca, cb, hca, hcb, h.symm⟩

/-- The general peak formula: the product compiler's output for
    an addition tree peaks exactly at dot's formula value. -/
theorem addTreeExpr_peakDepth {r : Raw} {τ : Ty} {e : Expr [] τ}
    (h : AddTreeExpr r e) :
    ∀ {code : List Instr}, compile e = some code →
      peakDepth code = (treePeak r : Int) := by
  induction h with
  | litNat n =>
      intro code hc
      simp only [compile, Option.some.injEq] at hc
      subst hc
      rfl
  | litInt n =>
      intro code hc
      simp only [compile, Option.some.injEq] at hc
      subst hc
      rfl
  | add _ _ iha ihb =>
      intro code hc
      obtain ⟨ca, cb, hca, hcb, hcode⟩ := compile_add_shape hc
      subst hcode
      have hpa := iha hca
      have hpb := ihb hcb
      have hda := compile_depth _ hca
      have hdb := compile_depth _ hcb
      have hca_ne : ca ≠ [] := compile_ne_nil hca
      rw [peakDepth_append (by simp [hca_ne]),
        peakDepth_append hca_ne, peakDepth_singleton,
        depthAfter_append, hda, hdb, hpa, hpb]
      simp only [treePeak, instrDelta]
      omega

/-! ## Instances through the product pipeline -/

open AxiomProofs.GuestStackColumns

/-- A, C and D through `parse` → `infer` → `compile`: A and C
    (left-associated ones) peak at 2, D (`(1+2)+(3+4)`, balanced)
    peaks at 3. This is the general theorem's instances, computed
    by the product definitions. -/
theorem peak_instances :
    (codeOf "1+1+1+1+1+1+1").map peakDepth = some 2 ∧
    (codeOf "1+1+1+1+1+1+1+1").map peakDepth = some 2 ∧
    (codeOf "(1+2)+(3+4)").map peakDepth = some 3 := by
  decide

/-- Shape contrast on the formula side: the same three leaves
    peak at 2 left-associated and at 3 right-associated — the
    peak is a property of the tree's shape, not of its leaves. -/
theorem peak_shape_contrast :
    treePeak (.add (.add (.litInt 1) (.litInt 1)) (.litInt 1)) = 2 ∧
    treePeak (.add (.litInt 1) (.add (.litInt 1) (.litInt 1))) = 3 := by
  decide

/-- The same contrast on the compiled code: the compiler really
    emits code peaking at 2 resp. 3 for the two shapes. -/
theorem peak_shape_contrast_compiled :
    (compile ((.add (.add (.litInt 1) (.litInt 1)) (.litInt 1)) :
      Expr [] .int)).map peakDepth = some 2 ∧
    (compile ((.add (.litInt 1) (.add (.litInt 1) (.litInt 1))) :
      Expr [] .int)).map peakDepth = some 3 := by
  decide

/-- The shape contrast, as an instance of the general theorem
    rather than of `decide` on the compiled lists: the two
    `AddTreeExpr` witnesses connect the checked source to the
    compiled code, and `addTreeExpr_peakDepth` reads the peak
    off the formula. -/
theorem peak_shape_contrast_via_formula :
    ∀ {code : List Instr},
      compile ((.add (.add (.litInt 1) (.litInt 1)) (.litInt 1)) :
          Expr [] .int)
        = some code → peakDepth code = 2 := by
  intro code hc
  have h := addTreeExpr_peakDepth
    (AddTreeExpr.add (AddTreeExpr.add (AddTreeExpr.litInt 1)
      (AddTreeExpr.litInt 1)) (AddTreeExpr.litInt 1)) hc
  rw [h]
  rfl

#print axioms treePeak_pos
#print axioms peakDepth_cons
#print axioms peakDepth_append
#print axioms peakDepth_singleton
#print axioms compile_add_shape
#print axioms addTreeExpr_peakDepth
#print axioms peak_instances
#print axioms peak_shape_contrast
#print axioms peak_shape_contrast_compiled
#print axioms peak_shape_contrast_via_formula

end AxiomProofs.PeakFormula
