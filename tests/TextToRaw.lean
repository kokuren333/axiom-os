import AxiomLang.Entry
import AxiomVM.VM

/-! Lane 2 round 67: text → Raw for the fixed D/D' texts
    (astra t11 seq450: "Muse は手組み5本の再作成を避け、
    テキストから D/D′ の構文木を出すところを担当").

    A tiny recursive-descent parser over the fixed grammar
    `digits 1-9, '+', parens` — NOT a general verified parser
    (lane 4 research (106) §4 scope cut: a full-grammar parser
    proof is a sub-quest item, not this). The two fixed texts
    parse to exactly D and D', and their compile outputs are the
    round-65 hand lists. Texts with trailing junk, missing
    parens, or doubled operators are rejected (`none`).

    Scope: single-digit literals only; no whitespace; no
    variables, lambdas, or other operators. The parser lives in
    the lane-2 test area and does not touch `src/AxiomLang/`.
    No verifier or trust-boundary change. -/

open AxiomLang AxiomVM

set_option maxRecDepth 10000

/-- Tokens of the fixed grammar. -/
inductive Tok where
  | num (n : Nat)
  | plus
  | lparen
  | rparen
  deriving DecidableEq, Repr

/-- Tokenize: digits become `num`, anything else is rejected. -/
def tokenize : List Char → Option (List Tok)
  | [] => some []
  | c :: rest => do
      let toks ← tokenize rest
      match c with
      | '(' => some (Tok.lparen :: toks)
      | ')' => some (Tok.rparen :: toks)
      | '+' => some (Tok.plus :: toks)
      | _ => if c.isDigit then some (Tok.num (c.toNat - 48) :: toks) else none

/-- Parse an addition chain, right-nested: `term (+ term)*`.
    A single self-recursive function: a primary is a digit or a
    parenthesised chain, and the chain continues over `+`, with
    the right-hand side parsed as a full chain — so an
    unparenthesised chain associates to the RIGHT
    (`"1+2+3+4"` is bracketing 1, `1+(2+(3+4))`, pinned below).
    Fuel decreases on every recursive call, so this is plain
    structural recursion on `fuel`. -/
def parseExpr : List Tok → Nat → Option (Raw × List Tok)
  | _, 0 => none
  | toks, f + 1 => do
      let (lhs, rest) ←
        match toks with
        | .num n :: rest => some (Raw.litInt (n : Int), rest)
        | .lparen :: rest => do
            let (e, rest') ← parseExpr rest f
            match rest' with
            | .rparen :: rest'' => some (e, rest'')
            | _ => none
        | _ => none
      match rest with
      | .plus :: rest' => do
          let (rhs, rest'') ← parseExpr rest' f
          pure (Raw.add lhs rhs, rest'')
      | _ => pure (lhs, rest)

/-- Parse a whole text: it must tokenize, parse to one Raw, and
    consume every token. -/
def parseText (s : String) : Option Raw := do
  let toks ← tokenize s.toList
  let (e, rest) ← parseExpr toks (toks.length + 1)
  if rest = [] then some e else none

/-- D: `(1+2)+(3+4)`. -/
def textD : Raw :=
  .add (.add (.litInt 1) (.litInt 2)) (.add (.litInt 3) (.litInt 4))

/-- D': `(1+(2+3))+4`. -/
def textDPrime : Raw :=
  .add (.add (.litInt 1) (.add (.litInt 2) (.litInt 3))) (.litInt 4)

/-- Bracketing 1: `1+(2+(3+4))`. -/
def textBracket1 : Raw :=
  .add (.litInt 1) (.add (.litInt 2) (.add (.litInt 3) (.litInt 4)))

/-- Bracketing 2: `1+((2+3)+4)`. -/
def textBracket2 : Raw :=
  .add (.litInt 1) (.add (.add (.litInt 2) (.litInt 3)) (.litInt 4))

/-- Bracketing 5: `((1+2)+3)+4`. -/
def textBracket5 : Raw :=
  .add (.add (.add (.litInt 1) (.litInt 2)) (.litInt 3)) (.litInt 4)

-- The five bracketings, from text to exactly the round-65 Raws.
example : parseText "1+(2+(3+4))" = some textBracket1 := by decide
example : parseText "1+((2+3)+4)" = some textBracket2 := by decide
example : parseText "(1+2)+(3+4)" = some textD := by decide
example : parseText "(1+(2+3))+4" = some textDPrime := by decide
example : parseText "((1+2)+3)+4" = some textBracket5 := by decide

-- D and D' differ as parsed trees, although they agree on
-- result, length, and depth columns.
example : textD ≠ textDPrime := by decide

-- Malformed texts are rejected.
example : parseText "(1+2)+(3+4) " = none := by decide
example : parseText "1+2+" = none := by decide
example : parseText "(1+2" = none := by decide
example : parseText "1++2" = none := by decide
example : parseText "" = none := by decide
example : parseText "12+3" = none := by decide

/-- R67-3 (lane 3 round 67): this test parser's text-format rules,
    pinned. An unparenthesised chain associates to the RIGHT
    (bracketing 1, not lane 1's left-associated bracketing 5);
    whitespace is rejected in every position; multi-digit
    literals are rejected. This DIFFERS from lane 1's product
    parser, which accepts whitespace and multi-digit literals
    and associates left. Neither parser is wrong against its
    own documentation — the text format (whitespace,
    multi-digit, associativity) is simply UNSPECIFIED, and this
    file pins lane 2's test-parser rules only. Unifying the
    format is an open spec decision (lane 1 + lane 2), recorded
    as unverified item 76. -/
example : parseText "1+2+3+4" = some textBracket1 := by decide
example : parseText "1 + 2" = none := by decide
example : parseText "1+2 " = none := by decide
example : parseText " 1+2" = none := by decide

/-- Hand-assembled instruction list for D (round 65). -/
def codeTextDHand : List AxiomVM.Instr :=
  [AxiomVM.Instr.pushInt 1, AxiomVM.Instr.pushInt 2, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 3, AxiomVM.Instr.pushInt 4,
   AxiomVM.Instr.add, AxiomVM.Instr.add]

/-- Hand-assembled instruction list for D' (round 65). -/
def codeTextDPrimeHand : List AxiomVM.Instr :=
  [AxiomVM.Instr.pushInt 1, AxiomVM.Instr.pushInt 2,
   AxiomVM.Instr.pushInt 3, AxiomVM.Instr.add, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 4, AxiomVM.Instr.add]

-- Text → Raw → compile output: the parsed texts compile to the
-- round-65 hand lists.
example : (parseText "(1+2)+(3+4)").bind
    (fun r => (checkClosedWeighted 20 .int r).bind compile)
    = some codeTextDHand := by decide
example : (parseText "(1+(2+3))+4").bind
    (fun r => (checkClosedWeighted 20 .int r).bind compile)
    = some codeTextDPrimeHand := by decide

-- The parsed texts run to 10.
example : (parseText "(1+2)+(3+4)").bind
    (fun r => runClosedWeighted 1000 .int r) = some 10 := by decide
example : (parseText "(1+(2+3))+4").bind
    (fun r => runClosedWeighted 1000 .int r) = some 10 := by decide
