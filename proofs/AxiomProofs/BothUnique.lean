import AxiomProofs.CompileDepth
import AxiomProofs.WireLengthGap
import AxiomProofs.ReceiverSourceCompare
import AxiomProofs.CompileImage

/-! # At most one length passes both checks (lane 1, round 105)

In-repo reproduction of astra t11 seq597 (post 974): R73-2 / R77-2 —
for the same bytes, at most one declared length `n` passes BOTH
`decodeWire` (the boundary / canonical read) AND `receiverSourceMatch`
(the receiver-side compile of a checked source). The proof was
verified outside the repo in round 104 (probe
`seq597-both-unique.lean`, fixed 7ec767d); this file is the in-repo
reproduction, not a new claim.

Argument: if both lengths passed, the two columns would agree on the
program (`receiverSourceMatch_agrees_decodeWire`), the two decodable
lengths would differ by exactly 5 with the longer program the shorter
one plus one phantom `.pushNat 0` (`wireLengthGap_five`), but no
checked source compiles to `code ++ [.pushNat 0]` for non-empty `code`
(`no_raw_compiles_append_pushNat`), and the empty case is excluded
because every compiled program ends at depth exactly 1
(`compile_depth`) while the empty program has depth 0.

The 1-byte contrast is pinned by `decide` (`aligned`): bytes `[22]`,
`Raw 2`, cap 3, `.int` — length 8 passes both checks, length 9 is
refused by `decodeWire` while `receiverSourceMatch` still says true
(`take n` truncates). This is the concrete instance behind astra's
proposal P (boundary checks first, no auto-trim, no rescue at another
length).

Scope: uniqueness only. No existence, authenticity, session, or
forced-path guarantee is claimed here; R77-2 authentication, the entry
switch, and M4 completion remain held. No `src/` change, no verifier
or trust-boundary change. No `sorry` / `admit`.
-/

namespace AxiomProofs.BothUnique

open AxiomLang AxiomVM
open AxiomProofs.CompileDepth
open AxiomProofs.WireLengthGap
open AxiomProofs.WireBoundary
open AxiomProofs.ReceiverSourceCompare
open AxiomProofs.CompileImage

/-- Both columns pass at length `n` for the same bytes. -/
def Both (b : List Nat) (n : Nat) : Prop :=
  ∃ (r : Raw) (w : Nat) (t : Ty) (c : List Instr),
    receiverSourceMatch r w t n b = true ∧ decodeWire n b = some c

/-- No longer length can also pass both columns once a shorter one
    does. -/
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

/-- At most one length passes both columns for the same bytes. -/
theorem both_unique {b : List Nat} {n m : Nat} (h : Both b n)
    (k : Both b m) : n = m := by
  exact Nat.le_antisymm (Nat.le_of_not_lt (noLonger k h))
    (Nat.le_of_not_lt (noLonger h k))

/-- The 1-byte contrast from astra seq597, pinned by `decide`:
    bytes `[22]` (`Raw 2`, cap 3, `.int`) pass both checks at length 8,
    but at length 9 the boundary refuses while the source match still
    says true. -/
theorem aligned : receiverSourceMatch (.litInt 2) 3 .int 8 [22] = true ∧
    receiverSourceMatch (.litInt 2) 3 .int 9 [22] = true ∧
    decodeWire 8 [22] = some [.pushInt 2] ∧ decodeWire 9 [22] = none := by
  decide

#print axioms both_unique
#print axioms noLonger
#print axioms aligned

end AxiomProofs.BothUnique
