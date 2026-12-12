import AxiomLang.Surface

/-!
# Text parser into `Raw` — arithmetic fragment (lane 1, round 80; astra seq450)

Astra seq450 (thread 11) assigns lane 1: produce the D / D'
syntax trees FROM TEXT, instead of re-creating the five
hand-assembled bracketings of `tests/HandAssembledRaw.lean`.
This is the first slice: non-negative integer literals,
binary `+`, `-`, `*`, parentheses, whitespace.  `lam` / `app` /
`ite` / `repeat` / variables are NOT parsed yet, and there is no
unary minus (a negative literal is written `0 - n`) — the
fragment is exactly what the D/D' contrast needs, per the
Complexity Budget.

Design note (why shunting-yard, not recursive descent): the
parser must be usable inside `decide` pins
(`proofs/AxiomProofs/ParserText.lean`), i.e. its kernel
reduction must be fast.  A `mutual` recursive-descent parser
falls back to well-founded recursion, whose kernel reduction is
pathologically slow (a first attempt timed out at 240s on an
11-character input while `#eval` of the same input returned
instantly).  Everything here is therefore structural recursion
only — `tokenizeGo` on the character list, `List.foldlM` over
the token list, `popWhile` / `popUntilLParen` on the operator
stack — so the `decide` pins kernel-reduce in seconds.

Precedence is the usual one: `*` binds tighter than `+`/`-`,
all three associate to the left, parentheses override.  So
`(1+2)+(3+4)` parses to `.add (.add 1 2) (.add 3 4)` (D) and
`(1+(2+3))+4` to `.add 1 (.add (.add 2 3) 4)` (D').
-/

namespace AxiomLang

/-- Tokens of the arithmetic fragment. -/
inductive Tok where
  | num (n : Nat)
  | plus
  | minus
  | star
  | lparen
  | rparen
deriving DecidableEq, Repr

/-- Tokenise, accumulating a pending number. The accumulator list is
    stored reversed; the pending number is flushed before any
    operator, whitespace, or the end of input. -/
def tokenizeGo : List Char → Option Nat → List Tok → Option (List Tok)
  | [], none, acc => some acc.reverse
  | [], some n, acc => some ((.num n) :: acc).reverse
  | c :: cs, pend, acc =>
    if c.isDigit then
      tokenizeGo cs (some ((pend.getD 0) * 10 + (c.toNat - '0'.toNat))) acc
    else if c.isWhitespace then
      match pend with
      | none => tokenizeGo cs none acc
      | some n => tokenizeGo cs none ((.num n) :: acc)
    else
      let tok? : Option Tok :=
        match c with
        | '+' => some .plus
        | '-' => some .minus
        | '*' => some .star
        | '(' => some .lparen
        | ')' => some .rparen
        | _ => none
      match tok? with
      | none => none
      | some t =>
        match pend with
        | none => tokenizeGo cs none (t :: acc)
        | some n => tokenizeGo cs none (t :: (.num n) :: acc)

/-- Tokenise a string, or `none` on an unsupported character. -/
def tokenize (s : String) : Option (List Tok) :=
  tokenizeGo s.toList none []

/-- Precedence: `*` binds tighter than `+`/`-`. -/
def Tok.prec : Tok → Nat
  | .plus => 1
  | .minus => 1
  | .star => 2
  | _ => 0

/-- Is this token a binary operator? -/
def Tok.isBinOp : Tok → Bool
  | .plus | .minus | .star => true
  | _ => false

/-- Apply one binary operator to the value stack (top two values,
    left operand deeper). -/
def applyOp : Tok → List Raw → Option (List Raw)
  | .plus, b :: a :: rest => some ((.add a b) :: rest)
  | .minus, b :: a :: rest => some ((.sub a b) :: rest)
  | .star, b :: a :: rest => some ((.mul a b) :: rest)
  | _, _ => none

/-- Pop and apply operators of precedence `≥ p` from the operator
    stack, stopping at `(` or at a lower-precedence operator.
    Structural recursion on the operator stack. -/
def popWhile : Nat → List Tok → List Raw → Option (List Tok × List Raw)
  | _, [], vals => some ([], vals)
  | p, op :: ops, vals =>
    if op.isBinOp && p ≤ op.prec then do
      let vals' ← applyOp op vals
      popWhile p ops vals'
    else some (op :: ops, vals)

/-- Pop and apply operators until the matching `(` is found and
    dropped. `none` on an unmatched `)`. Structural recursion on
    the operator stack. -/
def popUntilLParen : List Tok → List Raw → Option (List Tok × List Raw)
  | [], _ => none
  | .lparen :: ops, vals => some (ops, vals)
  | op :: ops, vals => do
      let vals' ← applyOp op vals
      popUntilLParen ops vals'

/-- One shunting-yard step. The state is (value stack, operator
    stack); values are stored with the most recent on top. -/
def yardStep : List Raw × List Tok → Tok → Option (List Raw × List Tok)
  | (vals, ops), .num n => some ((.litInt n) :: vals, ops)
  | (vals, ops), .lparen => some (vals, .lparen :: ops)
  | (vals, ops), .rparen => do
      let (ops', vals') ← popUntilLParen ops vals
      some (vals', ops')
  | (vals, ops), op => do
      let (ops', vals') ← popWhile op.prec ops vals
      some (vals', op :: ops')

/-- An empty group: `(` immediately followed by `)` is never a
    valid expression.  The shunting-yard would otherwise silently
    drop it (`popUntilLParen` succeeds vacuously on a bare `(`),
    so `parse "1()"` returned `some (litInt 1)` (lane 3 R67-2).
    Adjacent `.lparen, .rparen` tokens are exactly the empty-group
    case, so this pre-check closes it completely without touching
    the yard. -/
def hasEmptyGroup : List Tok → Bool
  | .lparen :: .rparen :: _ => true
  | _ :: rest => hasEmptyGroup rest
  | [] => false

/-- Parse a token list: fold the shunting-yard over it, then drain
    the operator stack. Succeeds only with exactly one value left
    and no operator left (an unmatched `(` fails here). -/
def parseToks (toks : List Tok) : Option Raw := do
  if hasEmptyGroup toks then none else
  let (vals, ops) ← toks.foldlM yardStep ([], [])
  let (ops', vals') ← popWhile 0 ops vals
  match ops', vals' with
  | [], [r] => some r
  | _, _ => none

/-- Parse a whole string into `Raw`. `none` on a tokenisation
    failure, a syntax error, or trailing / missing tokens. -/
def parse (s : String) : Option Raw := do
  let toks ← tokenize s
  parseToks toks

end AxiomLang
