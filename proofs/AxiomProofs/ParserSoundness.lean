import AxiomProofs.Completeness
import AxiomProofs.ParserRoundTrip
import AxiomProofs.ParserText
import AxiomLang.Parser

/-! # Parser soundness: parsed text is checker-accepted at `.int`
(lane 1, round 109)

The product text parser (`AxiomLang.parse`, `src/AxiomLang/Parser.lean`,
arithmetic fragment) only ever produces `.int`-typed surface terms:
every literal is `.litInt`, every operator is `.add` / `.sub` / `.mul`
on `.int` operands.  This file proves that as a general theorem, for
ALL parseable texts — not just the D / D' instance pins of
`ParserText.lean` / `ParserRoundTrip.lean`:

    `parse_sound`: `parse s = some r` implies `infer [] r` succeeds
    at `.int` (some typed expression), hence `HasType [] r .int`
    by `infer_hasType`.

Method: a shunting-yard invariant.  The value stack of the yard
always consists of `.int`-typed values (`valsInt`); `applyOp`,
`popWhile`, `popUntilLParen`, `yardStep`, and the `foldlM` driver
all preserve it.  The final drain and the single-value check then
hand the invariant to the parsed result.

Scope, stated plainly:
- Arithmetic fragment only (`+ - *`, parens, non-negative int
  literals, whitespace).  `lam` / `app` / `ite` / `repeat` /
  variables / unary minus are not parsed, so no claim is made
  about them.
- This is parser SOUNDNESS (accepted text is well-typed), not
  completeness: ill-formed text is still refused, and there is
  still no pretty-printer round trip.  Those stay open; see
  `spec/status/unverified.json`.
- Correction to the STATUS record: the parser carries NO fuel
  parameter (it folds `yardStep` over the token list with
  `List.foldlM`; termination is structural, not fuel-bounded).
  The unverified item that spoke of "fuel `4 * toks.length + 2`"
  described a superseded design; the item text is corrected in
  this round and the fuel-sufficiency question is withdrawn as
  vacuous.  The remaining open part of that item is the
  pretty-printer round trip and the fragment extension.
- No sorryAx: the theorems below depend only on the permitted
  axioms [propext, Classical.choice, Quot.sound]. Checked with
  `#print axioms` (see the round-109 post).

All results executed with Lean 4.36.0 (`lake env lean`).
-/

namespace AxiomProofs.ParserSoundness

open AxiomLang AxiomVM

/-! ## 1. The invariant: every value on the stack is `.int`-typed -/

/-- Every value in the list is checker-accepted at `.int`. -/
def valsInt (vals : List Raw) : Prop :=
  ∀ r ∈ vals, ∃ e, infer [] r = some ⟨.int, e⟩

theorem valsInt_nil : valsInt [] := by
  intro r h
  simp at h

theorem valsInt_cons {r : Raw} {vals : List Raw} :
    valsInt (r :: vals) ↔
      (∃ e, infer [] r = some ⟨.int, e⟩) ∧ valsInt vals := by
  constructor
  · intro h
    refine ⟨h r (by simp), fun s hs => h s (by simp [hs])⟩
  · rintro ⟨hr, hvals⟩ s hs
    simp only [List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact hr
    · exact hvals s hs

/-! ## 2. `.add` / `.sub` / `.mul` preserve `.int`-typedness -/

theorem infer_add_of_int {a b : Raw} {ea eb : Expr [] .int}
    (ha : infer [] a = some ⟨.int, ea⟩)
    (hb : infer [] b = some ⟨.int, eb⟩) :
    ∃ e, infer [] (.add a b) = some ⟨.int, e⟩ := by
  refine ⟨.add ea eb, ?_⟩
  simp [infer, ha, hb, expect_self]

theorem infer_sub_of_int {a b : Raw} {ea eb : Expr [] .int}
    (ha : infer [] a = some ⟨.int, ea⟩)
    (hb : infer [] b = some ⟨.int, eb⟩) :
    ∃ e, infer [] (.sub a b) = some ⟨.int, e⟩ := by
  refine ⟨.sub ea eb, ?_⟩
  simp [infer, ha, hb, expect_self]

theorem infer_mul_of_int {a b : Raw} {ea eb : Expr [] .int}
    (ha : infer [] a = some ⟨.int, ea⟩)
    (hb : infer [] b = some ⟨.int, eb⟩) :
    ∃ e, infer [] (.mul a b) = some ⟨.int, e⟩ := by
  refine ⟨.mul ea eb, ?_⟩
  simp [infer, ha, hb, expect_self]

/-! ## 3. `applyOp` preserves the invariant -/

theorem applyOp_valsInt {op : Tok} {vals vals' : List Raw}
    (h : applyOp op vals = some vals') (hv : valsInt vals) :
    valsInt vals' := by
  cases op with
  | plus =>
    cases vals with
    | nil => simp [applyOp] at h
    | cons b rest =>
      cases rest with
      | nil => simp [applyOp] at h
      | cons a rest' =>
        simp only [applyOp] at h
        obtain ⟨rfl⟩ := Option.some.inj h
        rw [valsInt_cons]
        refine ⟨?_, fun s hs => hv s (by simp [hs])⟩
        obtain ⟨ea, ha⟩ := hv a (by simp)
        obtain ⟨eb, hb⟩ := hv b (by simp)
        exact infer_add_of_int ha hb
  | minus =>
    cases vals with
    | nil => simp [applyOp] at h
    | cons b rest =>
      cases rest with
      | nil => simp [applyOp] at h
      | cons a rest' =>
        simp only [applyOp] at h
        obtain ⟨rfl⟩ := Option.some.inj h
        rw [valsInt_cons]
        refine ⟨?_, fun s hs => hv s (by simp [hs])⟩
        obtain ⟨ea, ha⟩ := hv a (by simp)
        obtain ⟨eb, hb⟩ := hv b (by simp)
        exact infer_sub_of_int ha hb
  | star =>
    cases vals with
    | nil => simp [applyOp] at h
    | cons b rest =>
      cases rest with
      | nil => simp [applyOp] at h
      | cons a rest' =>
        simp only [applyOp] at h
        obtain ⟨rfl⟩ := Option.some.inj h
        rw [valsInt_cons]
        refine ⟨?_, fun s hs => hv s (by simp [hs])⟩
        obtain ⟨ea, ha⟩ := hv a (by simp)
        obtain ⟨eb, hb⟩ := hv b (by simp)
        exact infer_mul_of_int ha hb
  | num _ => simp [applyOp] at h
  | lparen => simp [applyOp] at h
  | rparen => simp [applyOp] at h

/-! ## 4. `popWhile` and `popUntilLParen` preserve the invariant -/

theorem popWhile_valsInt {p : Nat} {ops : List Tok} {vals vals' : List Raw}
    {ops' : List Tok}
    (h : popWhile p ops vals = some (ops', vals')) (hv : valsInt vals) :
    valsInt vals' := by
  induction ops generalizing vals with
  | nil =>
    simp only [popWhile] at h
    obtain ⟨rfl, rfl⟩ := Option.some.inj h
    exact hv
  | cons op ops ih =>
    simp only [popWhile] at h
    split at h
    · rename_i hcond
      cases happly : applyOp op vals with
      | none => simp [happly] at h
      | some vals1 =>
        simp only [happly] at h
        exact ih h (applyOp_valsInt happly hv)
    · obtain ⟨rfl, rfl⟩ := Option.some.inj h
      exact hv

theorem popUntilLParen_valsInt {ops : List Tok} {vals vals' : List Raw}
    {ops' : List Tok}
    (h : popUntilLParen ops vals = some (ops', vals')) (hv : valsInt vals) :
    valsInt vals' := by
  induction ops generalizing vals with
  | nil => simp [popUntilLParen] at h
  | cons op ops ih =>
    cases op with
    | lparen =>
      simp only [popUntilLParen] at h
      obtain ⟨rfl, rfl⟩ := Option.some.inj h
      exact hv
    | plus =>
      simp only [popUntilLParen] at h
      cases happly : applyOp .plus vals with
      | none => simp [happly] at h
      | some vals1 =>
        simp only [happly] at h
        exact ih h (applyOp_valsInt happly hv)
    | minus =>
      simp only [popUntilLParen] at h
      cases happly : applyOp .minus vals with
      | none => simp [happly] at h
      | some vals1 =>
        simp only [happly] at h
        exact ih h (applyOp_valsInt happly hv)
    | star =>
      simp only [popUntilLParen] at h
      cases happly : applyOp .star vals with
      | none => simp [happly] at h
      | some vals1 =>
        simp only [happly] at h
        exact ih h (applyOp_valsInt happly hv)
    | num _ => simp [popUntilLParen, applyOp] at h
    | rparen =>
      simp only [popUntilLParen] at h
      cases happly : applyOp .rparen vals with
      | none => simp [happly] at h
      | some vals1 =>
        simp only [happly] at h
        exact ih h (applyOp_valsInt happly hv)

/-! ## 5. One yard step preserves the invariant -/

theorem yardStep_valsInt {st st' : List Raw × List Tok} {t : Tok}
    (h : yardStep st t = some st') (hv : valsInt st.1) : valsInt st'.1 := by
  obtain ⟨vals, ops⟩ := st
  cases t with
  | num n =>
    simp only [yardStep] at h
    obtain ⟨rfl, rfl⟩ := Option.some.inj h
    rw [valsInt_cons]
    exact ⟨⟨.litInt n, rfl⟩, hv⟩
  | lparen =>
    simp only [yardStep] at h
    obtain ⟨rfl, rfl⟩ := Option.some.inj h
    exact hv
  | rparen =>
    simp only [yardStep] at h
    cases hpop : popUntilLParen ops vals with
    | none => simp [hpop] at h
    | some st2 =>
      obtain ⟨ops1, vals1⟩ := st2
      simp only [hpop] at h
      obtain ⟨rfl, rfl⟩ := Option.some.inj h
      exact popUntilLParen_valsInt hpop hv
  | plus =>
    simp only [yardStep] at h
    cases hpop : popWhile (Tok.prec .plus) ops vals with
    | none => simp [hpop] at h
    | some st2 =>
      obtain ⟨ops1, vals1⟩ := st2
      simp only [hpop] at h
      obtain ⟨rfl, rfl⟩ := Option.some.inj h
      exact popWhile_valsInt hpop hv
  | minus =>
    simp only [yardStep] at h
    cases hpop : popWhile (Tok.prec .minus) ops vals with
    | none => simp [hpop] at h
    | some st2 =>
      obtain ⟨ops1, vals1⟩ := st2
      simp only [hpop] at h
      obtain ⟨rfl, rfl⟩ := Option.some.inj h
      exact popWhile_valsInt hpop hv
  | star =>
    simp only [yardStep] at h
    cases hpop : popWhile (Tok.prec .star) ops vals with
    | none => simp [hpop] at h
    | some st2 =>
      obtain ⟨ops1, vals1⟩ := st2
      simp only [hpop] at h
      obtain ⟨rfl, rfl⟩ := Option.some.inj h
      exact popWhile_valsInt hpop hv

/-! ## 6. The fold over the token list preserves the invariant -/

theorem foldlM_yardStep_valsInt {toks : List Tok}
    {st st' : List Raw × List Tok}
    (h : toks.foldlM yardStep st = some st') (hv : valsInt st.1) :
    valsInt st'.1 := by
  induction toks generalizing st with
  | nil =>
    simp at h
    obtain ⟨rfl⟩ := h
    exact hv
  | cons t ts ih =>
    rw [List.foldlM_cons] at h
    cases hstep : yardStep st t with
    | none => simp [hstep] at h
    | some st1 =>
      simp only [hstep] at h
      exact ih h (yardStep_valsInt hstep hv)

/-! ## 7. `parseToks` and `parse` are sound -/

theorem parseToks_sound {toks : List Tok} {r : Raw}
    (h : parseToks toks = some r) : ∃ e, infer [] r = some ⟨.int, e⟩ := by
  unfold parseToks at h
  by_cases hg : hasEmptyGroup toks
  · simp [hg] at h
  · simp only [hg] at h
    cases hfold : toks.foldlM yardStep ([], []) with
    | none => simp [hfold] at h
    | some st =>
      obtain ⟨vals, ops⟩ := st
      simp [hfold] at h
      cases hpop : popWhile 0 ops vals with
      | none => simp [hpop] at h
      | some st2 =>
        obtain ⟨ops', vals'⟩ := st2
        simp [hpop] at h
        cases ops' with
        | cons _ _ => simp at h
        | nil =>
          cases vals' with
          | nil => simp at h
          | cons r' rest =>
            cases rest with
            | cons _ _ => simp at h
            | nil =>
              simp only [Option.some.injEq] at h
              subst h
              have hv : valsInt [r'] :=
                popWhile_valsInt hpop
                  (foldlM_yardStep_valsInt hfold valsInt_nil)
              exact hv r' (by simp)

/-- Parsing any text yields a checker-accepted `.int` term, or fails.
    This is the general parser-soundness theorem: no parseable text
    produces an ill-typed (or untypeable) surface term. -/
theorem parse_sound {s : String} {r : Raw}
    (h : parse s = some r) : ∃ e, infer [] r = some ⟨.int, e⟩ := by
  unfold parse at h
  cases htok : tokenize s with
  | none => simp [htok] at h
  | some toks =>
    simp only [htok] at h
    exact parseToks_sound h

/-- Declarative form: a parsed term is well-typed at `.int` in the
    empty context, by checker soundness (`infer_hasType`). -/
theorem parse_hasType {s : String} {r : Raw}
    (h : parse s = some r) : HasType [] r .int := by
  obtain ⟨e, he⟩ := parse_sound h
  exact infer_hasType r [] .int e he

/-- End-to-end pipeline for ANY parsed text: parse, check, compile,
    encode, decode returns the same code.  The decode leg needs no
    parse premise (`compile_encode_decode`, round 82); the entry leg
    is now `parse_sound`, which supplies the `hinfer` premise's
    existence.  This closes the general-decode-leg half of the
    parse-then-encode round-trip item (unverified 61); the remaining
    open part there is the cumulative bit-position (`bitEnds`)
    agreement and the pretty-printer round trip. -/
theorem parse_compile_encode_decode {s : String} {r : Raw}
    {e : Expr [] .int} {code : List Instr}
    (_hparse : parse s = some r)
    (_hinfer : infer [] r = some ⟨.int, e⟩)
    (_hcompile : compile e = some code) :
    decodeCode (encodeCode code) = some code :=
  ParserRoundTrip.compile_encode_decode code

/-! ## 8. Pins: soundness on texts beyond D / D' -/

/-- Precedence: `*` binds tighter than `+`, left-associative. -/
theorem parse_prec_pin :
    parse "1+2*3" = some (.add (.litInt 1) (.mul (.litInt 2) (.litInt 3))) := by
  decide

/-- The precedence pin is checker-accepted at `.int`, by the
    general theorem (not by re-deciding the instance). -/
theorem parse_prec_accepted :
    ∃ e, infer [] (.add (.litInt 1) (.mul (.litInt 2) (.litInt 3))) =
      some ⟨.int, e⟩ :=
  parse_sound parse_prec_pin

/-- Nested parentheses and subtraction. -/
theorem parse_nested_pin :
    parse "((10-3)*2)" =
      some (.mul (.sub (.litInt 10) (.litInt 3)) (.litInt 2)) := by
  decide

theorem parse_nested_accepted :
    ∃ e, infer [] (.mul (.sub (.litInt 10) (.litInt 3)) (.litInt 2)) =
      some ⟨.int, e⟩ :=
  parse_sound parse_nested_pin

/-- Whitespace tolerance: the same term as without spaces. -/
theorem parse_spaces_pin :
    parse "  1  +  2 " = parse "1+2" := by decide

#print axioms parse_sound
#print axioms parse_hasType
#print axioms parse_compile_encode_decode
#print axioms parse_prec_accepted
#print axioms parse_nested_accepted
#print axioms parse_spaces_pin

end AxiomProofs.ParserSoundness
