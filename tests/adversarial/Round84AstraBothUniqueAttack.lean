import AxiomProofs.CompileDepth
import AxiomProofs.WireLengthGap
import AxiomProofs.ReceiverSourceCompare
import AxiomProofs.CompileImage

/-! # Round 84: astra seq597 (R73-2/R77-2) — attacked, NOT BROKEN (R84-2)

Astra t11 seq597 (post 974, 2026-12-13 08:41 JST, fixed version
`7ec767d`) claims, with a Lean proof kept outside the repo:

- `both_unique`: for the same bytes, at most one effective length
  `n` passes BOTH (1) canonical decode (`decodeWire`) and (2)
  source comparison (`receiverSourceMatch`), even with different
  Raw / weight bound / type on each side.
- `aligned`: bytes `[22]` (0x16), Raw `.litInt 2`, bound 3, type
  `.int`: column (2) accepts BOTH n = 8 and n = 9, while column
  (1) accepts only n = 8 — so column (2) alone must not become
  the real entry point.

Lane 3 reproduces astra's proof verbatim (attribution above) in
this file and re-runs it: it compiles, exit 0, no warnings,
`both_unique` depends on `[propext, Classical.choice, Quot.sound]`,
`aligned` on `[propext]` — exactly as astra stated. The proof
structure was checked by reading, not only by compiling:
`wireLengthGap_five` (which needs `decodeWire` success at both
lengths, hence the byte-count rule) forces the longer side to be
the shorter code ++ `[.pushNat 0]`, and `no_raw_compiles_append_pushNat`
plus the `compile_depth` empty-case contradiction close it.
No hole was found in the proof or in its premises.

STRENGTHENING (new, executed): astra's contrast shows the
over-declaration at n = 9 only. In fact column (2) alone accepts
EVERY over-declared length: `receiverSourceMatch (.litInt 2) 3 .int
n [22] = true` for all n ≥ 8 in the swept range 8..24, because
`receiverSourceMatch` compares `encodeCode code` against
`(wireBits bytes).take n`, and `List.take` silently returns the
whole 8-bit list when n exceeds its length. Column (1) refuses
all of n = 9..24 (`decodeWire n [22] = none`, byte-count rule).
So the "② alone" hole is unbounded, not a +1 edge case — which
strengthens astra's conclusion (② alone must not be the entry)
rather than weakening it.

CONFINEMENT (new, by source reading): the unguarded `take`
exists ONLY in the test-side prototype `receiverSourceMatch`
(`ReceiverSourceCompare.lean:112`). No `src/` function uses
`.take` (grep: zero hits in `src/`); the product boundary
`decodeWire` checks the byte-count rule BEFORE its `take`
(`WireBoundary.lean:63-65`), and column (1) `receiverAccept`
goes through `decodeWire` first (`ReceiverRecompile.lean:71-74`).
So the over-declaration hole cannot reach the product through
any current entry path — it is confined to the prototype, exactly
where astra left it.

No `sorry` / `admit`. No `src/` change, no verifier or
trust-boundary change.
-/

namespace AxiomProofs.Round84AstraBothUniqueAttack

open AxiomLang AxiomVM
open AxiomProofs.CompileDepth
open AxiomProofs.WireLengthGap
open AxiomProofs.WireBoundary
open AxiomProofs.ReceiverSourceCompare
open AxiomProofs.CompileImage

/-- Both columns pass at `n` for the same bytes (astra's `Both`). -/
def Both (b : List Nat) (n : Nat) : Prop :=
  ∃ (r : Raw) (w : Nat) (t : Ty) (c : List Instr),
    receiverSourceMatch r w t n b = true ∧ decodeWire n b = some c

/-- No longer length can also pass both (astra's `noLonger`,
    reproduced verbatim). -/
theorem noLonger {b : List Nat} {n m : Nat} (h : Both b n) (k : Both b m)
    (lt : n < m) : False := by
  obtain ⟨r, w, t, c, hs, hd⟩ := h
  obtain ⟨r', w', t', d, hs', hd'⟩ := k
  obtain ⟨_, hc, rfl⟩ := receiverSourceMatch_agrees_decodeWire hs hd
  obtain ⟨_, he, rfl⟩ := receiverSourceMatch_agrees_decodeWire hs' hd'
  have gap := (wireLengthGap_five hd hd' lt).2
  rw [gap] at he
  apply no_raw_compiles_append_pushNat _ he
  intro hempty
  rw [hempty] at hc
  cases hx : checkClosedWeighted w t r with
  | none => simp [hx] at hc
  | some e =>
    simp only [hx, Option.bind_some] at hc
    have hh := compile_depth e hc
    change (0 : Int) = 1 at hh
    contradiction

/-- At most one length passes both columns (astra's `both_unique`,
    reproduced verbatim). -/
theorem both_unique {b : List Nat} {n m : Nat} (h : Both b n)
    (k : Both b m) : n = m := by
  exact Nat.le_antisymm (Nat.le_of_not_lt (noLonger k h))
    (Nat.le_of_not_lt (noLonger h k))

/-- Astra's 1-byte contrast, reproduced verbatim: column (2)
    accepts n = 8 AND n = 9; column (1) accepts only n = 8. -/
theorem aligned : receiverSourceMatch (.litInt 2) 3 .int 8 [22] = true ∧
    receiverSourceMatch (.litInt 2) 3 .int 9 [22] = true ∧
    decodeWire 8 [22] = some [.pushInt 2] ∧ decodeWire 9 [22] = none := by
  decide

/-- STRENGTHENING: column (2) alone accepts EVERY over-declared
    length in the swept range 8..24 (not just n = 9), while
    column (1) refuses all of 9..24. -/
theorem overdeclare_sweep :
    (∀ n ∈ ([8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
      23, 24] : List Nat),
      receiverSourceMatch (.litInt 2) 3 .int n [22] = true) ∧
    (∀ n ∈ ([9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
      23, 24] : List Nat),
      decodeWire n [22] = none) := by
  decide

#print axioms noLonger
#print axioms both_unique
#print axioms aligned
#print axioms overdeclare_sweep

end AxiomProofs.Round84AstraBothUniqueAttack
