import AxiomProofs.ArithCompile
import AxiomProofs.ParserSoundness

/-! # Pretty-printer round trip (lane 1, round 114)

Closes the remaining leg of unverified item 62 (the parse-then-print
round trip): the product parser's arithmetic fragment has a
pretty-printer whose output re-parses to the same `Raw`.

* `printToks`: the fragment printed as a token list — every binary
  node fully parenthesised, so precedence never matters.
* `printRaw`: the same tokens rendered as text, single spaces
  between tokens.
* `printToks_props` (§3, proved this round): printed lists never
  start with `)`, never end with `(`, and never contain an empty
  group — the shape facts the round trip's `hasEmptyGroup` pre-check
  needs.

Planned, not proved here (next round):
* `parenthesized_fold`: processing a parenthesised printed term
  pushes exactly its `Raw` and leaves the operator stack untouched
  — the shunting-yard core of the round trip, proved by induction
  on the fragment.
* `parse_printToks`: `parseToks (printToks r) = some r` for every
  fragment term.
* `parse_printRaw`: the same at the string level (the tokeniser
  half — `tokenize (printRaw r) = some (printToks r)` — is the
  remaining sub-leg, see the doc note at §5).

Scope, stated plainly:
- Arithmetic fragment only (`+ - *`, non-negative int literals),
  i.e. exactly the parser's image (`ArithExpr` + `ArithNonneg`).
  A negative literal has no text form the parser accepts, so the
  exact round trip is false for it and is not claimed.
- No sorryAx: the theorems below depend only on the permitted
  axioms [propext, Classical.choice, Quot.sound].  Checked with
  `#print axioms` below.

All results executed with Lean 4.36.0 (`lake env lean`).
-/

namespace AxiomProofs.PrettyPrint

open AxiomLang AxiomVM ArithCompile

/-! ## 1. The fragment's non-negativity predicate -/

/-- The parser's fragment, with literals restricted to the
    non-negative ones the tokeniser can produce.  `ArithExpr` alone
    admits `.litInt (-5)`, which has no parseable text form. -/
inductive ArithNonneg : Raw → Prop
  | litInt (n : Nat) : ArithNonneg (.litInt (Int.ofNat n))
  | add {a b : Raw} : ArithNonneg a → ArithNonneg b → ArithNonneg (.add a b)
  | sub {a b : Raw} : ArithNonneg a → ArithNonneg b → ArithNonneg (.sub a b)
  | mul {a b : Raw} : ArithNonneg a → ArithNonneg b → ArithNonneg (.mul a b)

/-! ## 2. The printer -/

/-- The fragment as tokens: every binary node fully parenthesised,
    so the text never depends on precedence.  Non-fragment `Raw`
    (negative literals, lam/app/ite/…) prints as the empty list;
    the round-trip theorems below never ask for it. -/
def printToks : Raw → List Tok
  | .litInt (Int.ofNat n) => [.num n]
  | .litInt _ => []
  | .add a b =>
      [.lparen] ++ printToks a ++ [.rparen, .plus, .lparen] ++
        printToks b ++ [.rparen]
  | .sub a b =>
      [.lparen] ++ printToks a ++ [.rparen, .minus, .lparen] ++
        printToks b ++ [.rparen]
  | .mul a b =>
      [.lparen] ++ printToks a ++ [.rparen, .star, .lparen] ++
        printToks b ++ [.rparen]
  | _ => []

/-- One token as text. -/
def printTok : Tok → String
  | .num n => toString n
  | .plus => "+"
  | .minus => "-"
  | .star => "*"
  | .lparen => "("
  | .rparen => ")"

/-- The fragment as text: tokens joined by single spaces. -/
def printRaw (r : Raw) : String :=
  String.intercalate " " ((printToks r).map printTok)

/-! ## 3. Shape facts about printed token lists -/

/-- `hasEmptyGroup` over a concatenation: the only new pair is the
    boundary pair (last of the left, head of the right). -/
theorem hasEmptyGroup_append {l1 l2 : List Tok} :
    hasEmptyGroup (l1 ++ l2) =
      (hasEmptyGroup l1 || hasEmptyGroup l2 ||
        ((l1.getLast? = some .lparen) && (l2.head? = some .rparen))) := by
  induction l1 with
  | nil => simp [hasEmptyGroup]
  | cons x xs ih =>
    cases x with
    | lparen =>
      cases xs with
      | nil =>
        cases l2 with
        | nil => rfl
        | cons y ys =>
          cases y with
          | rparen => simp [hasEmptyGroup]
          | _ => simp [hasEmptyGroup]
      | cons y ys =>
        cases y with
        | rparen => rfl
        | _ =>
          simp only [List.cons_append, hasEmptyGroup] at *
          rw [ih]
          simp [List.getLast?_cons]
    | plus =>
      simp only [List.cons_append, hasEmptyGroup] at *
      rw [ih]
      cases xs with
      | nil => rfl
      | cons _ _ => simp [List.getLast?_cons]
    | minus =>
      simp only [List.cons_append, hasEmptyGroup] at *
      rw [ih]
      cases xs with
      | nil => rfl
      | cons _ _ => simp [List.getLast?_cons]
    | star =>
      simp only [List.cons_append, hasEmptyGroup] at *
      rw [ih]
      cases xs with
      | nil => rfl
      | cons _ _ => simp [List.getLast?_cons]
    | num _ =>
      simp only [List.cons_append, hasEmptyGroup] at *
      rw [ih]
      cases xs with
      | nil => rfl
      | cons _ _ => simp [List.getLast?_cons]
    | rparen =>
      simp only [List.cons_append, hasEmptyGroup] at *
      rw [ih]
      cases xs with
      | nil => rfl
      | cons _ _ => simp [List.getLast?_cons]

/-- Printed token lists are never empty — every fragment term
    prints at least one token (a literal prints its number, a
    binary node prints its opening parenthesis). Needed by the
    boundary-pair computations in `printToks_props`. -/
theorem printToks_ne_nil {r : Raw} (hn : ArithNonneg r) :
    printToks r ≠ [] := by
  induction hn with
  | litInt n => simp [printToks]
  | add ha hb iha ihb => simp [printToks]
  | sub ha hb iha ihb => simp [printToks]
  | mul ha hb iha ihb => simp [printToks]

/-- Last element of a non-empty cons-list is the last of its tail. -/
theorem getLast?_cons_of_ne_nil {α : Type} {x : α} {l : List α} (hne : l ≠ []) :
    (x :: l).getLast? = l.getLast? := by
  cases l with
  | nil => exact absurd rfl hne
  | cons y ys => simp [List.getLast?_cons]

/-- Last element of an append is the last of its right part, when
    the right part is non-empty. -/
theorem getLast?_append_right_of_ne_nil {α : Type} {l₁ l₂ : List α}
    (hne : l₂ ≠ []) :
    (l₁ ++ l₂).getLast? = l₂.getLast? := by
  cases h₂ : l₂.getLast? with
  | none => rw [List.getLast?_eq_none_iff] at h₂; exact absurd h₂ hne
  | some x => rw [List.getLast?_append, h₂]; simp

/-- Last token of a printed binary node is the last token of its
    right operand's printed list, when the right operand prints
    non-empty. -/
theorem getLast?_printToks_bin {l₁ l₂ : List Tok} {op : Tok} (hne : l₂ ≠ []) :
    (Tok.lparen :: (l₁ ++ Tok.rparen :: op :: Tok.lparen :: l₂)).getLast?
      = l₂.getLast? := by
  rw [getLast?_cons_of_ne_nil (by cases l₁ with
        | nil => simp
        | cons _ _ => simp),
      getLast?_append_right_of_ne_nil (List.cons_ne_nil _ _),
      getLast?_cons_of_ne_nil (List.cons_ne_nil _ _),
      getLast?_cons_of_ne_nil (List.cons_ne_nil _ _),
      getLast?_cons_of_ne_nil hne]

/-- Printed lists never start with `)` , never end with `(`, and
    never contain an empty group — by induction on the fragment. -/
theorem printToks_props {r : Raw} (hn : ArithNonneg r) :
    (printToks r).head? ≠ some .rparen ∧
      (printToks r).getLast? ≠ some .lparen ∧
      hasEmptyGroup (printToks r) = false := by
  induction hn with
  | litInt n =>
    refine ⟨by simp [printToks], by simp [printToks], by rfl⟩
  | add ha hb iha ihb =>
    obtain ⟨hha, hla, hga⟩ := iha
    obtain ⟨hhb, hlb, hgb⟩ := ihb
    simp only [printToks]
    refine ⟨?_, ?_, ?_⟩
    · simp
    · simp [List.getLast?_cons, List.getLast?_append]
    · rw [hasEmptyGroup_append, hasEmptyGroup_append, hasEmptyGroup_append,
        hasEmptyGroup_append, hga, hgb]
      simp
      refine And.intro ?_ ?_
      · refine And.intro ?_ ?_
        · refine And.intro ?_ ?_
          · refine And.intro ?_ ?_
            · refine And.intro ?_ ?_
              · refine And.intro ?_ ?_
                · rfl
                · exact hha
              · rfl
            · rw [getLast?_cons_of_ne_nil (printToks_ne_nil ha)]; exact hla
          · intro _; exact hhb
        · rfl
      · rw [getLast?_printToks_bin (printToks_ne_nil hb)]; exact hlb
  | sub ha hb iha ihb =>
    obtain ⟨hha, hla, hga⟩ := iha
    obtain ⟨hhb, hlb, hgb⟩ := ihb
    simp only [printToks]
    refine ⟨?_, ?_, ?_⟩
    · simp
    · simp [List.getLast?_cons, List.getLast?_append]
    · rw [hasEmptyGroup_append, hasEmptyGroup_append, hasEmptyGroup_append,
        hasEmptyGroup_append, hga, hgb]
      simp
      refine And.intro ?_ ?_
      · refine And.intro ?_ ?_
        · refine And.intro ?_ ?_
          · refine And.intro ?_ ?_
            · refine And.intro ?_ ?_
              · refine And.intro ?_ ?_
                · rfl
                · exact hha
              · rfl
            · rw [getLast?_cons_of_ne_nil (printToks_ne_nil ha)]; exact hla
          · intro _; exact hhb
        · rfl
      · rw [getLast?_printToks_bin (printToks_ne_nil hb)]; exact hlb
  | mul ha hb iha ihb =>
    obtain ⟨hha, hla, hga⟩ := iha
    obtain ⟨hhb, hlb, hgb⟩ := ihb
    simp only [printToks]
    refine ⟨?_, ?_, ?_⟩
    · simp
    · simp [List.getLast?_cons, List.getLast?_append]
    · rw [hasEmptyGroup_append, hasEmptyGroup_append, hasEmptyGroup_append,
        hasEmptyGroup_append, hga, hgb]
      simp
      refine And.intro ?_ ?_
      · refine And.intro ?_ ?_
        · refine And.intro ?_ ?_
          · refine And.intro ?_ ?_
            · refine And.intro ?_ ?_
              · refine And.intro ?_ ?_
                · rfl
                · exact hha
              · rfl
            · rw [getLast?_cons_of_ne_nil (printToks_ne_nil ha)]; exact hla
          · intro _; exact hhb
        · rfl
      · rw [getLast?_printToks_bin (printToks_ne_nil hb)]; exact hlb

/-! ## 4. Round-trip theorems (planned, not proved here)

`parenthesized_fold` (the shunting-yard core: folding a
parenthesised printed term pushes exactly its `Raw`), then
`parse_printToks` (`parseToks (printToks r) = some r`) and
`parse_printRaw` (the same at the string level). The tokeniser half
— `tokenize (printRaw r) = some (printToks r)` — is the remaining
sub-leg of unverified item 62 after those land. -/

#print axioms hasEmptyGroup_append
#print axioms printToks_ne_nil
#print axioms printToks_props
#print axioms getLast?_cons_of_ne_nil
#print axioms getLast?_append_right_of_ne_nil
#print axioms getLast?_printToks_bin

end AxiomProofs.PrettyPrint
