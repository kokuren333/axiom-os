import AxiomVM.SessionEntry
import AxiomProofs.Entry

namespace RawRunOrigin
open AxiomLang AxiomVM AxiomVM.Kernel

/-- Relate the actual admitted state and the entire result to one
    elaboration of the submitted Raw. This covers fresh entry only. -/
theorem origin {r : Raw} {s : BootSession} (h : sessionBootRaw r = some s) :
    ∃ (e : Expr [] .int) (code : List Instr),
      checkClosedWeighted sessionCap .int r = some e ∧
      HasType [] r .int ∧ r.weight ≤ sessionCap ∧ e.erase = r ∧
      compile e = some code ∧ s.rs.st = artifactState code ∧
      ∀ q t b, sessionRunRaw q t b r = some (runBudget q t b (artifactState code)) := by
  have ha := h
  unfold sessionBootRaw sessionBootRawAt at h
  cases he : checkClosedWeighted sessionCap .int r with
  | none => simp [he] at h
  | some e =>
    cases hc : compile e with
    | none => simp [he, hc] at h
    | some code =>
      obtain ⟨ht, hw, herase, _⟩ := checkClosedWeighted_some he
      have hb : bootSession (artifactState code) = some s := by
        simpa [he, hc] using h
      have hs : s.rs.st = artifactState code := by
        unfold bootSession at hb
        split at hb
        · cases hb
          rfl
        · contradiction
      refine ⟨e, code, rfl, ht, hw, herase, hc, hs, ?_⟩
      intro q t b
      simp [sessionRunRaw, ha, runBootSession, runRestored, hs]

/-- Pin the result even when there is no admitted session. In particular,
    rejection cannot silently turn into a run of a default program. -/
theorem exactRun (r : Raw) (q t b : Nat) :
    sessionRunRaw q t b r =
      ((checkClosedWeighted sessionCap .int r).bind compile).map
        (fun code => runBudget q t b (artifactState code)) := by
  cases h : sessionBootRaw r with
  | none =>
    have hn := sessionBootRawAt_isSome_iff_accepts (cap := sessionCap) (raw := r)
    rw [← sessionBootRaw, h] at hn
    unfold acceptsAtCap at hn
    cases hc : (checkClosedWeighted sessionCap .int r).bind compile <;>
      simp [hc, sessionRunRaw, h] at hn ⊢
  | some s =>
    obtain ⟨e, code, he, _, _, _, hc, _, run⟩ := origin h
    simp [he, hc, run]

#print axioms origin
#print axioms exactRun
end RawRunOrigin
