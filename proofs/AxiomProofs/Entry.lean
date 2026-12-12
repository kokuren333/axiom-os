import AxiomLang.Entry
import AxiomProofs.Completeness

/-!
# Entry-point (`checkClosed`) soundness, fidelity, completeness

The gate fixes the context to `[]` and the expected type to `τ`
(see `src/AxiomLang/Entry.lean` for why).  These theorems state
exactly what acceptance and rejection mean, in terms of the
independent declarative relation `HasType`:

- `checkClosed_hasType`: acceptance ⇒ `HasType [] r τ`.
- `checkClosed_erase`: the accepted program erases back to the
  submitted `r` (the gate does not rewrite what it accepted).
- `hasType_checkClosed`: `HasType [] r τ` ⇒ acceptance.
- `checkClosed_none_iff`: rejection ⇔ no declarative typing at `τ`
  in the empty context (no false negatives, and no acceptance of
  open or wrongly-typed programs).
-/

namespace AxiomLang

/-- Soundness: gate acceptance implies declarative typing at the
expected type in the empty context. -/
theorem checkClosed_hasType {τ : Ty} {r : Raw} {e : Expr [] τ}
    (h : checkClosed τ r = some e) : HasType [] r τ := by
  obtain ⟨e₀, h₀⟩ := expect_infer h
  exact infer_hasType r [] τ e₀ h₀

/-- Fidelity: the accepted typed program is the submitted program. -/
theorem checkClosed_erase {τ : Ty} {r : Raw} {e : Expr [] τ}
    (h : checkClosed τ r = some e) : e.erase = r := by
  obtain ⟨σ, e₀, h₀, herase⟩ := expect_erase h
  rw [herase]
  exact infer_erase r [] σ e₀ h₀

/-- Completeness: a closed program with declarative type `τ` is
accepted by the gate at `τ`. -/
theorem hasType_checkClosed {τ : Ty} {r : Raw}
    (h : HasType [] r τ) : ∃ e : Expr [] τ, checkClosed τ r = some e := by
  obtain ⟨e, he⟩ := hasType_infer h
  exact ⟨e, by simp [checkClosed, he, expect_self]⟩

/-- Rejection is exact: the gate rejects iff the program has no
declarative typing at the expected type in the empty context.
In particular an open program (free variable) and a program of a
different type are both rejected, and nothing well-typed at `τ`
is rejected. -/
theorem checkClosed_none_iff {τ : Ty} {r : Raw} :
    checkClosed τ r = none ↔ ¬ HasType [] r τ := by
  constructor
  · intro hnone htype
    obtain ⟨e, he⟩ := hasType_checkClosed htype
    rw [hnone] at he
    cases he
  · intro hnot
    cases h : checkClosed τ r with
    | none => rfl
    | some e => exact absurd (checkClosed_hasType h) hnot

end AxiomLang

#print axioms AxiomLang.checkClosed_hasType
#print axioms AxiomLang.checkClosed_erase
#print axioms AxiomLang.hasType_checkClosed
#print axioms AxiomLang.checkClosed_none_iff
