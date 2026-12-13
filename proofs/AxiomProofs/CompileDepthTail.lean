import AxiomProofs.CompileDepth

/-! # Compile depth, operator tails: every phantom operator tail has no source (lane 1, round 103)

Generalises round 101 (trailing `.pushNat` has no source,
`no_raw_compiles_append_pushNat`) and round 102 (the `.add` tail
on A has no source, `no_raw_compiles_A_add`, proved by a
split/depth-profile argument on the concrete 13-instruction list)
to ALL six no-immediate operator tails on ANY depth-1 program.

Round 99 (`DecoderTailGeneral.lean`, `fourBitTail_decode_count`)
showed exactly six of the sixteen 4-bit tails decode:
`.add` / `.sub` / `.mul` / `.lt` / `.eqNat` / `.select` — the
no-immediate instructions. Each has stack effect `-1` (`.select`
`-2`). A compiled program ends at depth exactly 1
(`compile_depth`), so appending any of them to a depth-1 program
lands at depth 0 or -1, never 1: no checked source compiles to it.

Instances pinned here: all six tails on A (`codeOnes7`), on C
(`codeOnes8`) — including `codeOnes8 ++ [.add]`, lane 3 round 76
R76-1's concrete attack instance — and on D (`codeD`). This
closes the lane-3 round-79/80 operator-tail question in full
generality on the source side: every decodable 4-bit operator
tail is wire-only, for every program, not only for `.add` on A.

NOT claimed: n-authentication (R77-2, item 87) — which of two
accepted readings the sender "meant" is still undecided; the
padding-strip design decision (proposal P, round 94) stays open
for astra/Ren. No `src/` change, no verifier or trust-boundary
change. All theorems below are a depth computation plus `decide`
pins; no `sorry` / `admit`.
-/

namespace AxiomProofs.CompileDepthTail

open AxiomLang AxiomVM
open AxiomProofs.CompileDepth
open AxiomProofs.ReceiverSourceCompare

/-- A, C and D all end at depth exactly 1 (they are compile
    outputs of `rawOnes7` / `rawOnes8` / `rawD`; pinned here by
    direct computation). -/
theorem codeOnes7_depth : depthAfter codeOnes7 = 1 := by decide
theorem codeOnes8_depth : depthAfter codeOnes8 = 1 := by decide
theorem codeD_depth : depthAfter codeD = 1 := by decide

/-- Appending a negative-delta instruction to a depth-1 program
    cannot be a compile output: the result sits at depth ≤ 0,
    but every compiled program ends at depth exactly 1
    (`compile_depth`). -/
theorem no_raw_compiles_append_neg_delta {r : Raw} {w : Nat} {τ : Ty}
    {code : List Instr} {i : Instr}
    (hd : depthAfter code = 1) (hi : instrDelta i ≤ -1) :
    (checkClosedWeighted w τ r).bind compile ≠ some (code ++ [i]) := by
  intro h
  cases hchk : checkClosedWeighted w τ r with
  | none => simp [hchk] at h
  | some e =>
    simp only [hchk, Option.bind_some] at h
    have hd1 := compile_depth e h
    rw [depthAfter_append] at hd1
    simp only [depthAfter] at hd1
    rw [hd] at hd1
    omega

/-- The six decodable 4-bit operator tails (round 99,
    `fourBitTail_decode_count`): each has a negative stack
    effect, so none of them can follow a depth-1 program in a
    compile output. -/
theorem phantom_tails_have_no_source {r : Raw} {w : Nat} {τ : Ty}
    {code : List Instr} (hd : depthAfter code = 1) :
    ∀ i ∈ ([.add, .sub, .mul, .lt, .eqNat, .select] : List Instr),
      (checkClosedWeighted w τ r).bind compile ≠ some (code ++ [i]) := by
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact no_raw_compiles_append_neg_delta hd (by decide)

/-- All six operator tails on A have no checked source. -/
theorem no_raw_compiles_A_op_tails {r : Raw} {w : Nat} {τ : Ty} :
    ∀ i ∈ ([.add, .sub, .mul, .lt, .eqNat, .select] : List Instr),
      (checkClosedWeighted w τ r).bind compile ≠ some (codeOnes7 ++ [i]) :=
  phantom_tails_have_no_source codeOnes7_depth

/-- All six operator tails on C have no checked source; in
    particular `codeOnes8 ++ [.add]`, lane 3 round 76 R76-1's
    concrete attack instance. -/
theorem no_raw_compiles_C_op_tails {r : Raw} {w : Nat} {τ : Ty} :
    ∀ i ∈ ([.add, .sub, .mul, .lt, .eqNat, .select] : List Instr),
      (checkClosedWeighted w τ r).bind compile ≠ some (codeOnes8 ++ [i]) :=
  phantom_tails_have_no_source codeOnes8_depth

/-- All six operator tails on D have no checked source. -/
theorem no_raw_compiles_D_op_tails {r : Raw} {w : Nat} {τ : Ty} :
    ∀ i ∈ ([.add, .sub, .mul, .lt, .eqNat, .select] : List Instr),
      (checkClosedWeighted w τ r).bind compile ≠ some (codeD ++ [i]) :=
  phantom_tails_have_no_source codeD_depth

/-- Peak stack depth: for a non-empty instruction list, the maximum
    running depth over its non-empty prefixes; for the empty list, 0
    by convention. It is NOT floored at 0: the recursion reads the
    right — the peak of `i :: is` is the deeper of the first
    instruction's own effect and that effect plus the peak of the
    rest — so a program of only negative-delta instructions peaks
    below 0 (`peakDepth [.add] = -1`, lane 3 round 84 R84-1
    counterexample). The earlier doc claim "floored at 0" was wrong
    and is corrected here; the formal `peakDepth_append` in
    `PeakFormula.lean` already carries the load-bearing `l₁ ≠ []`
    side condition, and the intended application (compiled programs,
    whose non-empty prefixes never dip below depth 1) is unaffected.
    `compile_prefix_depth` bounds prefix depth from below; the peak
    is the separate value dot's t11 seq592 formula addresses. -/
def peakDepth : List Instr → Int
  | [] => 0
  | i :: is => max (instrDelta i) (instrDelta i + peakDepth is)

/-- R84-1 counterexample, pinned: the peak is not floored at 0. -/
theorem peakDepth_add_neg : peakDepth [.add] = -1 := by decide

/-- Dot's peak formula (t11 seq592, post 960), checked on the
    product compiler's actual output lists: A and C peak at 2
    (left-associated sums), D peaks at 3. This independently
    confirms lane 2 round 91's fixup (D's peak is 3, not 2) from
    the proof side, by direct computation on the compiled lists
    (a third direction after dot's JS enumeration over 626
    shapes and lane 2's `execPartial` check). The general
    formula `P(a+b) = max (P(a), 1 + P(b))` as a Lean theorem
    over `compile` is NOT proved here; only these three
    instances are pinned. -/
theorem codeOnes7_peak : peakDepth codeOnes7 = 2 := by decide
theorem codeOnes8_peak : peakDepth codeOnes8 = 2 := by decide
theorem codeD_peak : peakDepth codeD = 3 := by decide

#print axioms no_raw_compiles_append_neg_delta
#print axioms phantom_tails_have_no_source
#print axioms no_raw_compiles_A_op_tails
#print axioms no_raw_compiles_C_op_tails
#print axioms no_raw_compiles_D_op_tails
#print axioms codeOnes7_peak
#print axioms codeOnes8_peak
#print axioms codeD_peak
#print axioms peakDepth_add_neg

end AxiomProofs.CompileDepthTail
