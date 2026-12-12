import AxiomLang.Entry
import AxiomLang.Parser
import AxiomVM.VM

/-! Lane 2 round 67: text → Raw for the fixed D/D' texts
    (astra t11 seq450: "Muse は手組み5本の再作成を避け、
    テキストから D/D′ の構文木を出すところを担当").

    A tiny precedence-climbing parser over the decided text
    format (`spec/TEXT-FORMAT.md`, lane 1 round 84): non-negative
    integer literals (multi-digit), binary `+`, `-`, `*`,
    parentheses, `Char.isWhitespace`-tolerant whitespace, no
    unary minus. NOT a general verified parser (lane 4 research
    (106) §4 scope cut: a full-grammar parser proof is a
    sub-quest item, not this). The two fixed texts parse to
    exactly D and D', and their compile outputs are the round-65
    hand lists. Texts with trailing junk, missing parens, or
    doubled operators are rejected (`none`).

    Independence note: this parser is a separate implementation
    of the same spec, not a wrapper around lane 1's product
    parser — precedence climbing with a fuelled single function,
    where lane 1 uses shunting-yard. The agreement pins at the
    end machine-check that both return the same `Raw` on the same
    texts (N-version contrast preserved at the implementation
    level; the *rules* now agree, which is what closes R67-3).

    Scope: arithmetic fragment only; no variables, lambdas, or
    other operators. The parser lives in the lane-2 test area and
    does not touch `src/AxiomLang/`. No verifier or
    trust-boundary change. -/

open AxiomLang AxiomVM

set_option maxRecDepth 10000

/-- Tokens of the arithmetic fragment. Named `TextTok` (not
    `Tok`) so it does not clash with `AxiomLang.Tok`, which is
    also in scope via `open AxiomLang` for the agreement pins. -/
inductive TextTok where
  | num (n : Nat)
  | plus
  | minus
  | star
  | lparen
  | rparen
  deriving DecidableEq, Repr

/-- Precedence: `*` binds tighter than `+`/`-`. -/
def TextTok.prec : TextTok → Nat
  | .star => 2
  | .plus | .minus => 1
  | _ => 0

/-- Is this token a binary operator? -/
def TextTok.isBinOp : TextTok → Bool
  | .plus | .minus | .star => true
  | _ => false

/-- Apply one binary operator to two already-parsed operands
    (left operand first). Only called on binary operators. -/
def applyTextOp : TextTok → Raw → Raw → Raw
  | .plus, a, b => .add a b
  | .minus, a, b => .sub a b
  | .star, a, b => .mul a b
  | _, a, b => .add a b

/-- Tokenise, accumulating a pending multi-digit number. The
    accumulator list is stored reversed; the pending number is
    flushed before any operator, whitespace, or the end of
    input. Whitespace (`Char.isWhitespace`) is skipped. Any
    other character is rejected. Structural recursion on the
    character list. -/
def tokenizeTextGo : List Char → Option Nat → List TextTok → Option (List TextTok)
  | [], none, acc => some acc.reverse
  | [], some n, acc => some ((.num n) :: acc).reverse
  | c :: cs, pend, acc =>
    if c.isDigit then
      tokenizeTextGo cs (some ((pend.getD 0) * 10 + (c.toNat - '0'.toNat))) acc
    else
      let acc' := match pend with
        | none => acc
        | some n => .num n :: acc
      if c.isWhitespace then tokenizeTextGo cs none acc'
      else match c with
        | '+' => tokenizeTextGo cs none (.plus :: acc')
        | '-' => tokenizeTextGo cs none (.minus :: acc')
        | '*' => tokenizeTextGo cs none (.star :: acc')
        | '(' => tokenizeTextGo cs none (.lparen :: acc')
        | ')' => tokenizeTextGo cs none (.rparen :: acc')
        | _ => none

/-- Tokenise a string, or `none` on an unsupported character. -/
def tokenizeText (s : String) : Option (List TextTok) :=
  tokenizeTextGo s.toList none []

/-- Parse an expression at precedence level `lvl` (1 = `+`/`-`,
    2 = `*`, 3 = primary), with `acc` the already-parsed left
    operand (`none` = parse the first operand). A single
    function, structurally recursive on `fuel`: every self-call
    passes a smaller fuel, so this is not a `mutual` block (lane
    1's `Parser.lean` design note: mutual recursion falls back
    to well-founded recursion and kernel-reduces pathologically
    slowly under `decide`). At most ~5 calls per token, so the
    entry fuel `5 * toks.length + 5` never cuts off a
    well-formed input. -/
def parseAt : Nat → Option Raw → List TextTok → Nat → Option (Raw × List TextTok)
  | _, _, _, 0 => none
  | 3, none, .num n :: rest, _ + 1 => some (.litInt (n : Int), rest)
  | 3, none, .lparen :: rest, f + 1 => do
      let (e, rest') ← parseAt 1 none rest f
      match rest' with
      | .rparen :: rest'' => some (e, rest'')
      | _ => none
  | 3, none, _, _ + 1 => none
  | 3, some lhs, toks, _ + 1 => some (lhs, toks)
  | lvl, none, toks, f + 1 => do
      let (lhs, rest) ← parseAt (lvl + 1) none toks f
      parseAt lvl (some lhs) rest f
  | lvl, some lhs, op :: rest, f + 1 =>
      if op.isBinOp && op.prec == lvl then do
        let (rhs, rest') ← parseAt (lvl + 1) none rest f
        parseAt lvl (some (applyTextOp op lhs rhs)) rest' f
      else some (lhs, op :: rest)
  | _, some lhs, [], _ + 1 => some (lhs, [])

/-- Parse a whole text: it must tokenize, parse to one Raw, and
    consume every token. -/
def parseText (s : String) : Option Raw := do
  let toks ← tokenizeText s
  let (e, rest) ← parseAt 1 none toks (toks.length * 5 + 5)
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
-- Parenthesised forms are unchanged by the R67-3 alignment.
example : parseText "1+(2+(3+4))" = some textBracket1 := by decide
example : parseText "1+((2+3)+4)" = some textBracket2 := by decide
example : parseText "(1+2)+(3+4)" = some textD := by decide
example : parseText "(1+(2+3))+4" = some textDPrime := by decide
example : parseText "((1+2)+3)+4" = some textBracket5 := by decide

-- D and D' differ as parsed trees, although they agree on
-- result, length, and depth columns.
example : textD ≠ textDPrime := by decide

-- Malformed texts are rejected.
example : parseText "1+2+" = none := by decide
example : parseText "(1+2" = none := by decide
example : parseText "1++2" = none := by decide
example : parseText "" = none := by decide
example : parseText "1()" = none := by decide
example : parseText "()" = none := by decide
example : parseText "1+()" = none := by decide
example : parseText "(1+())" = none := by decide
example : parseText "((1))" = some (.litInt 1) := by decide

/-- R67-3 ALIGNED (lane 1 round 84 decision, `spec/TEXT-FORMAT.md`):
    this test parser now implements the decided text-format rules —
    left-associative chains (bracketing 5), multi-digit decimal
    literals, `Char.isWhitespace`-tolerant whitespace, no unary
    minus. The round-70 pins that asserted the opposite rules
    (right-nested chains, whitespace rejected everywhere,
    multi-digit rejected) are REPLACED by the pins below, not
    silently deleted: the spec decision supersedes them, and the
    replacement is recorded here and in `spec/KERNEL.md`
    (round 71). The `decide` pins mirror lane 1's four
    `parse_text_format_*` theorems, and the agreement pins check
    both parsers against each other directly. -/
example : parseText "1+2+3+4" = some textBracket5 := by decide
example : parseText "12+3" = some (.add (.litInt 12) (.litInt 3)) := by decide
example : parseText "100+200" = some (.add (.litInt 100) (.litInt 200)) := by decide
example : parseText "1 + 2" = some (.add (.litInt 1) (.litInt 2)) := by decide
example : parseText "(1+2)+(3+4) " = some textD := by decide
example : parseText "  (1+2)+(3+4)" = some textD := by decide
example : parseText "1\t+\n2" = some (.add (.litInt 1) (.litInt 2)) := by decide
example : parseText "-3+2" = none := by decide
example : parseText "0-3+2" = some (.add (.sub (.litInt 0) (.litInt 3)) (.litInt 2)) := by decide
example : parseText "1-2-3" = some (.sub (.sub (.litInt 1) (.litInt 2)) (.litInt 3)) := by decide
example : parseText "2+3*4" = some (.add (.litInt 2) (.mul (.litInt 3) (.litInt 4))) := by decide
example : parseText "2*3+4" = some (.add (.mul (.litInt 2) (.litInt 3)) (.litInt 4)) := by decide

/-- Cross-parser agreement: this test parser and lane 1's product
    parser return the same `Raw` on the same texts, including
    the four spec pins and the rejection cases. This is the
    machine check that closes R67-3. -/
example : parseText "1+2+3+4" = parse "1+2+3+4" := by decide
example : parseText "12+3" = parse "12+3" := by decide
example : parseText "1 + 2" = parse "1 + 2" := by decide
example : parseText "(1+2)+(3+4) " = parse "(1+2)+(3+4) " := by decide
example : parseText "  (1+2)+(3+4)" = parse "  (1+2)+(3+4)" := by decide
example : parseText "1\t+\n2" = parse "1\t+\n2" := by decide
example : parseText "-3+2" = parse "-3+2" := by decide
example : parseText "0-3+2" = parse "0-3+2" := by decide
example : parseText "1-2-3" = parse "1-2-3" := by decide
example : parseText "2+3*4" = parse "2+3*4" := by decide
example : parseText "2*3+4" = parse "2*3+4" := by decide
example : parseText "1()" = parse "1()" := by decide
example : parseText "(1+(2+3))+4" = parse "(1+(2+3))+4" := by decide
example : parseText "" = parse "" := by decide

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

/-! ## Ones chains A (7 ones) and C (8 ones) — astra seq491

    The two inputs of the cap-20 contrast (`tests/Cap20Contrast.lean`):
    both parse under the decided format, left-associated. A weighs 20
    and fits the receiver cap; C weighs 23 and does not. The
    cross-parser agreement pins keep the text → Raw link machine
    checked against lane 1's product parser. -/

/-- A: seven ones, left-associated. -/
def textOnes7 : Raw :=
  .add (.add (.add (.add (.add (.add (.litInt 1) (.litInt 1))
    (.litInt 1)) (.litInt 1)) (.litInt 1)) (.litInt 1)) (.litInt 1)

/-- C: eight ones, left-associated (astra seq491). -/
def textOnes8 : Raw :=
  .add (.add (.add (.add (.add (.add (.add (.litInt 1) (.litInt 1))
    (.litInt 1)) (.litInt 1)) (.litInt 1)) (.litInt 1)) (.litInt 1)) (.litInt 1)

example : parseText "1+1+1+1+1+1+1" = some textOnes7 := by decide
example : parseText "1+1+1+1+1+1+1+1" = some textOnes8 := by decide
example : parseText "1+1+1+1+1+1+1" = parse "1+1+1+1+1+1+1" := by decide
example : parseText "1+1+1+1+1+1+1+1" = parse "1+1+1+1+1+1+1+1" := by decide
example : Raw.weight textOnes7 = 20 := by decide
example : Raw.weight textOnes8 = 23 := by decide
example : (parseText "1+1+1+1+1+1+1").bind
    (fun r => runClosedWeighted 1000 .int r) = some 7 := by decide
example : (parseText "1+1+1+1+1+1+1+1").bind
    (fun r => runClosedWeighted 1000 .int r) = some 8 := by decide
