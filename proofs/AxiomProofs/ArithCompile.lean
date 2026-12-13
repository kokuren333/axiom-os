import AxiomProofs.ParserSoundness
import AxiomProofs.ParserRoundTrip
import AxiomLang.Parser

/-! # Compile-existence for the parser's arithmetic fragment
(lane 1, round 111)

Closes the synthesis leg of unverified item 62 (the gap dot
identified in t11 seq624, post 1017, and lane 4 (148) §1 recorded):
`parse_sound` (round 109) shows every accepted text is
checker-accepted at `.int`, and `compile_encode_decode` (round 82)
shows the decode leg needs no parse premise, but the through-claim
"parse → check → compile → encode → decode returns the same code"
needs one more link — that the checked expression of an accepted
text actually compiles.  The general form is FALSE: `.app (.lam …) a`
is well-typed at `.int` yet `compile` returns `none` (pinned below
as `app_lam_counterexample`), so the bridge must be fragment-limited.

This file proves the bridge for exactly the fragment the product
parser produces (lane 4 (148) §1, proposal (a)–(c) of the 004-F
candidate):

* `ArithExpr`: the relation pairing a `Raw` built from `.litInt` /
  `.add` / `.sub` / `.mul` only with the typed expression `infer`
  produces for it (the `AddTreeExpr` of `AddTreeLength.lean`,
  extended from `+` to `+ - *`).
* `arithExpr_infer`: `infer` agrees with the relation.
* `arithExpr_compile`: `compile` succeeds on every expression in
  the relation — the missing existence link, by induction over the
  relation (no re-implementation of the compiler or the checker).
* `parse_arith`: the product parser's output is always in the
  relation — a second shunting-yard invariant (`valsArith`), proved
  by the same `applyOp` / `popWhile` / `popUntilLParen` /
  `yardStep` / `foldlM` chain as `valsInt` in `ParserSoundness.lean`.
* `parse_compile_exists`: the through-theorem, unconditional —
  for every accepted text there ARE an expression and a code with
  `infer` succeeding, `compile` succeeding, and
  `decodeCode (encodeCode code) = some code`.

Scope, stated plainly:
- Arithmetic fragment only (`+ - *`, parens, non-negative int
  literals, whitespace).  `.lam` / `.app` / `.ite` / `.repeat` /
  variables are outside the fragment, and the general
  compile-existence claim is false for them (see the pin).
- This closes the synthesis leg of item 62 only.  Still open in
  that item: fragment extension (lam/app/ite/repeat/variables/
  unary minus) and a pretty-printer round trip.
- No sorryAx: the theorems below depend only on the permitted
  axioms [propext, Classical.choice, Quot.sound].  Checked with
  `#print axioms` (see the round-111 post).

All results executed with Lean 4.36.0 (`lake env lean`).
-/

namespace AxiomProofs.ArithCompile

open AxiomLang AxiomVM

/-! ## 1. The fragment relation -/

/-- Relation between an arithmetic-fragment `Raw` and the typed
    expression `infer` produces for it.  Only the constructors the
    product parser can emit: `.litInt` leaves and `.add` / `.sub` /
    `.mul` nodes. -/
inductive ArithExpr : Raw → Expr [] .int → Prop
  | litInt (n : Int) : ArithExpr (.litInt n) (.litInt n)
  | add {a b : Raw} {ea eb : Expr [] .int} :
      ArithExpr a ea → ArithExpr b eb →
      ArithExpr (.add a b) (.add ea eb)
  | sub {a b : Raw} {ea eb : Expr [] .int} :
      ArithExpr a ea → ArithExpr b eb →
      ArithExpr (.sub a b) (.sub ea eb)
  | mul {a b : Raw} {ea eb : Expr [] .int} :
      ArithExpr a ea → ArithExpr b eb →
      ArithExpr (.mul a b) (.mul ea eb)

/-- `infer` agrees with the relation: nothing about the checker is
    re-implemented or assumed. -/
theorem arithExpr_infer {r : Raw} {e : Expr [] .int}
    (h : ArithExpr r e) : infer [] r = some ⟨.int, e⟩ := by
  induction h with
  | litInt n => rfl
  | add _ _ iha ihb =>
      simp only [infer, iha, ihb, expect]
      rfl
  | sub _ _ iha ihb =>
      simp only [infer, iha, ihb, expect]
      rfl
  | mul _ _ iha ihb =>
      simp only [infer, iha, ihb, expect]
      rfl

/-- `compile` succeeds on every expression in the relation: the
    existence link the parse → compile chain was missing. -/
theorem arithExpr_compile {r : Raw} {e : Expr [] .int}
    (h : ArithExpr r e) : ∃ code : List Instr, compile e = some code := by
  induction h with
  | litInt n =>
      exact ⟨[.pushInt n], rfl⟩
  | add _ _ iha ihb =>
      obtain ⟨ca, hca⟩ := iha
      obtain ⟨cb, hcb⟩ := ihb
      exact ⟨(ca ++ cb) ++ [.add], by simp [compile, hca, hcb]⟩
  | sub _ _ iha ihb =>
      obtain ⟨ca, hca⟩ := iha
      obtain ⟨cb, hcb⟩ := ihb
      exact ⟨(ca ++ cb) ++ [.sub], by simp [compile, hca, hcb]⟩
  | mul _ _ iha ihb =>
      obtain ⟨ca, hca⟩ := iha
      obtain ⟨cb, hcb⟩ := ihb
      exact ⟨(ca ++ cb) ++ [.mul], by simp [compile, hca, hcb]⟩

/-! ## 2. The yard invariant: every value on the stack is in the fragment -/

/-- Every value in the list is in the arithmetic fragment. -/
def valsArith (vals : List Raw) : Prop :=
  ∀ r ∈ vals, ∃ e, ArithExpr r e

theorem valsArith_nil : valsArith [] := by
  intro r h
  simp at h

theorem valsArith_cons {r : Raw} {vals : List Raw} :
    valsArith (r :: vals) ↔
      (∃ e, ArithExpr r e) ∧ valsArith vals := by
  constructor
  · intro h
    refine ⟨h r (by simp), fun s hs => h s (by simp [hs])⟩
  · rintro ⟨hr, hvals⟩ s hs
    simp only [List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact hr
    · exact hvals s hs

/-! ## 3. `applyOp` preserves the invariant -/

theorem applyOp_valsArith {op : Tok} {vals vals' : List Raw}
    (h : applyOp op vals = some vals') (hv : valsArith vals) :
    valsArith vals' := by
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
        rw [valsArith_cons]
        refine ⟨?_, fun s hs => hv s (by simp [hs])⟩
        obtain ⟨ea, ha⟩ := hv a (by simp)
        obtain ⟨eb, hb⟩ := hv b (by simp)
        exact ⟨.add ea eb, ArithExpr.add ha hb⟩
  | minus =>
    cases vals with
    | nil => simp [applyOp] at h
    | cons b rest =>
      cases rest with
      | nil => simp [applyOp] at h
      | cons a rest' =>
        simp only [applyOp] at h
        obtain ⟨rfl⟩ := Option.some.inj h
        rw [valsArith_cons]
        refine ⟨?_, fun s hs => hv s (by simp [hs])⟩
        obtain ⟨ea, ha⟩ := hv a (by simp)
        obtain ⟨eb, hb⟩ := hv b (by simp)
        exact ⟨.sub ea eb, ArithExpr.sub ha hb⟩
  | star =>
    cases vals with
    | nil => simp [applyOp] at h
    | cons b rest =>
      cases rest with
      | nil => simp [applyOp] at h
      | cons a rest' =>
        simp only [applyOp] at h
        obtain ⟨rfl⟩ := Option.some.inj h
        rw [valsArith_cons]
        refine ⟨?_, fun s hs => hv s (by simp [hs])⟩
        obtain ⟨ea, ha⟩ := hv a (by simp)
        obtain ⟨eb, hb⟩ := hv b (by simp)
        exact ⟨.mul ea eb, ArithExpr.mul ha hb⟩
  | num _ => simp [applyOp] at h
  | lparen => simp [applyOp] at h
  | rparen => simp [applyOp] at h

/-! ## 4. `popWhile` and `popUntilLParen` preserve the invariant -/

theorem popWhile_valsArith {p : Nat} {ops : List Tok} {vals vals' : List Raw}
    {ops' : List Tok}
    (h : popWhile p ops vals = some (ops', vals')) (hv : valsArith vals) :
    valsArith vals' := by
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
        exact ih h (applyOp_valsArith happly hv)
    · obtain ⟨rfl, rfl⟩ := Option.some.inj h
      exact hv

theorem popUntilLParen_valsArith {ops : List Tok} {vals vals' : List Raw}
    {ops' : List Tok}
    (h : popUntilLParen ops vals = some (ops', vals')) (hv : valsArith vals) :
    valsArith vals' := by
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
        exact ih h (applyOp_valsArith happly hv)
    | minus =>
      simp only [popUntilLParen] at h
      cases happly : applyOp .minus vals with
      | none => simp [happly] at h
      | some vals1 =>
        simp only [happly] at h
        exact ih h (applyOp_valsArith happly hv)
    | star =>
      simp only [popUntilLParen] at h
      cases happly : applyOp .star vals with
      | none => simp [happly] at h
      | some vals1 =>
        simp only [happly] at h
        exact ih h (applyOp_valsArith happly hv)
    | num _ => simp [popUntilLParen, applyOp] at h
    | rparen =>
      simp only [popUntilLParen] at h
      cases happly : applyOp .rparen vals with
      | none => simp [happly] at h
      | some vals1 =>
        simp only [happly] at h
        exact ih h (applyOp_valsArith happly hv)

/-! ## 5. One yard step preserves the invariant -/

theorem yardStep_valsArith {st st' : List Raw × List Tok} {t : Tok}
    (h : yardStep st t = some st') (hv : valsArith st.1) : valsArith st'.1 := by
  obtain ⟨vals, ops⟩ := st
  cases t with
  | num n =>
    simp only [yardStep] at h
    obtain ⟨rfl, rfl⟩ := Option.some.inj h
    rw [valsArith_cons]
    exact ⟨⟨.litInt (↑n : Int), ArithExpr.litInt (↑n : Int)⟩, hv⟩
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
      exact popUntilLParen_valsArith hpop hv
  | plus =>
    simp only [yardStep] at h
    cases hpop : popWhile (Tok.prec .plus) ops vals with
    | none => simp [hpop] at h
    | some st2 =>
      obtain ⟨ops1, vals1⟩ := st2
      simp only [hpop] at h
      obtain ⟨rfl, rfl⟩ := Option.some.inj h
      exact popWhile_valsArith hpop hv
  | minus =>
    simp only [yardStep] at h
    cases hpop : popWhile (Tok.prec .minus) ops vals with
    | none => simp [hpop] at h
    | some st2 =>
      obtain ⟨ops1, vals1⟩ := st2
      simp only [hpop] at h
      obtain ⟨rfl, rfl⟩ := Option.some.inj h
      exact popWhile_valsArith hpop hv
  | star =>
    simp only [yardStep] at h
    cases hpop : popWhile (Tok.prec .star) ops vals with
    | none => simp [hpop] at h
    | some st2 =>
      obtain ⟨ops1, vals1⟩ := st2
      simp only [hpop] at h
      obtain ⟨rfl, rfl⟩ := Option.some.inj h
      exact popWhile_valsArith hpop hv

/-! ## 6. The fold over the token list preserves the invariant -/

theorem foldlM_yardStep_valsArith {toks : List Tok}
    {st st' : List Raw × List Tok}
    (h : toks.foldlM yardStep st = some st') (hv : valsArith st.1) :
    valsArith st'.1 := by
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
      exact ih h (yardStep_valsArith hstep hv)

/-! ## 7. `parseToks` and `parse` stay in the fragment -/

theorem parseToks_arith {toks : List Tok} {r : Raw}
    (h : parseToks toks = some r) : ∃ e, ArithExpr r e := by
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
              have hv : valsArith [r'] :=
                popWhile_valsArith hpop
                  (foldlM_yardStep_valsArith hfold valsArith_nil)
              exact hv r' (by simp)

/-- Parsing any text yields a term in the arithmetic fragment. -/
theorem parse_arith {s : String} {r : Raw}
    (h : parse s = some r) : ∃ e, ArithExpr r e := by
  unfold parse at h
  cases htok : tokenize s with
  | none => simp [htok] at h
  | some toks =>
    simp only [htok] at h
    exact parseToks_arith h

/-! ## 8. The through-theorem: parse → check → compile → encode → decode -/

/-- Unconditional through-theorem for ANY accepted text: there ARE
    an expression and a code with `infer` succeeding, `compile`
    succeeding, and decode-after-encode returning the same code.
    This is the synthesis leg of unverified item 62 — the link dot
    (t11 seq624) and lane 4 (148) §1 identified as missing. -/
theorem parse_compile_exists {s : String} {r : Raw}
    (h : parse s = some r) :
    ∃ e code, infer [] r = some ⟨.int, e⟩ ∧ compile e = some code ∧
      decodeCode (encodeCode code) = some code := by
  obtain ⟨e, he⟩ := parse_arith h
  obtain ⟨code, hc⟩ := arithExpr_compile he
  exact ⟨e, code, arithExpr_infer he, hc,
    AxiomProofs.ParserRoundTrip.compile_encode_decode code⟩

/-! ## 9. Pins: the fragment on texts, and the fragment boundary -/

/-- The precedence pin is in the fragment, by the general theorem. -/
theorem arith_prec_exists :
    ∃ e, ArithExpr (.add (.litInt 1) (.mul (.litInt 2) (.litInt 3))) e :=
  parse_arith AxiomProofs.ParserSoundness.parse_prec_pin

/-- The through-theorem on the precedence pin. -/
theorem arith_prec_through :
    ∃ e code,
      infer [] (.add (.litInt 1) (.mul (.litInt 2) (.litInt 3))) =
          some ⟨.int, e⟩ ∧
        compile e = some code ∧
        decodeCode (encodeCode code) = some code :=
  parse_compile_exists AxiomProofs.ParserSoundness.parse_prec_pin

/-- The through-theorem on the nested-subtraction pin. -/
theorem arith_nested_through :
    ∃ e code,
      infer [] (.mul (.sub (.litInt 10) (.litInt 3)) (.litInt 2)) =
          some ⟨.int, e⟩ ∧
        compile e = some code ∧
        decodeCode (encodeCode code) = some code :=
  parse_compile_exists AxiomProofs.ParserSoundness.parse_nested_pin

/-- Scope pin: the general form is FALSE.  Applying a lambda is
    well-typed at `.int`, but `compile` refuses it (`none`) — so no
    fragment-free compile-existence theorem can hold, and the
    `ArithExpr` restriction above is load-bearing, not decorative. -/
theorem app_lam_counterexample :
    ∃ r e, infer [] r = some ⟨.int, e⟩ ∧ compile e = none := by
  refine ⟨.app (.lam .int (.litInt 1)) (.litInt 2),
    .app (.lam (.litInt 1)) (.litInt 2), ?_, rfl⟩
  rfl

#print axioms arithExpr_infer
#print axioms arithExpr_compile
#print axioms parse_arith
#print axioms parse_compile_exists
#print axioms arith_prec_exists
#print axioms arith_prec_through
#print axioms arith_nested_through
#print axioms app_lam_counterexample

end AxiomProofs.ArithCompile
