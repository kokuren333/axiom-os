import AxiomLang.Surface

/-!
# Closed-program entry point (Proof Gate front door)

Lane 3's adversarial round (commit 004ebad, `spec/ANTITHESIS.md`)
showed that `infer Γ r` leaves two entry-point decisions to the
caller: the ambient context `Γ` (a caller-supplied context is ambient
authority — `.var 0` is accepted under `[.int]`) and the expected
result type (a bare function is accepted with no stated expectation).

`checkClosed` fixes both: the context is empty (the program must be
closed — no free variables, hence no ambient authority) and the
expected result type `τ` is an explicit argument chosen by the gate,
not by the submitted program.  Acceptance returns an intrinsically
typed `Expr [] τ`; rejection is `none`.

Properties proved in `proofs/AxiomProofs/Entry.lean`:
soundness and fidelity w.r.t. the declarative relation `HasType`,
completeness, and rejection iff the program has no declarative typing
at the expected type in the empty context.

Not covered: resource bounds (a closed, well-typed program can still
`repeat` an enormous number of times — acceptance here is *not*
execution permission under a budget), capabilities, parsing text
into `Raw`.  See `spec/STATUS.json`.
-/

namespace AxiomLang

/-- Proof Gate entry check: accept `r` only if it is closed
(empty context) and has exactly the expected type `τ`. -/
def checkClosed (τ : Ty) (r : Raw) : Option (Expr [] τ) :=
  expect τ (infer [] r)

/-- Run a submitted closed program through the gate: evaluate it in
the empty environment iff `checkClosed` accepts it at type `τ`,
otherwise reject (`none`).  This is the only execution entry point
for untrusted `Raw` programs in this slice; there is no path that
evaluates a program the gate rejected.  Acceptance still does not
imply a resource budget (see the module note above). -/
def runClosed (τ : Ty) (r : Raw) : Option τ.denote :=
  (checkClosed τ r).map fun e => e.eval .nil

/-- Syntactic size of a submitted program: number of `Raw` nodes.
This is an input-size measure only.  It does *not* bound evaluation
cost: a small program can `repeat` an enormous literal count, so a
size bound is a gate on submission size, not an execution budget
(the execution budget is the VM lane's `budget`; connecting the two
is not yet done). -/
def Raw.size : Raw → Nat
  | .litNat _ => 1
  | .litInt _ => 1
  | .litBool _ => 1
  | .var _ => 1
  | .lam _ body => body.size + 1
  | .app f a => f.size + a.size + 1
  | .ite c t e => c.size + t.size + e.size + 1
  | .add a b => a.size + b.size + 1
  | .sub a b => a.size + b.size + 1
  | .mul a b => a.size + b.size + 1
  | .lt a b => a.size + b.size + 1
  | .eqNat a b => a.size + b.size + 1
  | .repeat count step init => count.size + step.size + init.size + 1

/-- Size-bounded gate: like `checkClosed`, but the gate (not the
submitter) also fixes a maximum submission size `maxSize`, and an
oversize program is rejected before type checking.  Exactness is
proved in `proofs/AxiomProofs/Entry.lean`: acceptance iff closed
declarative typing at `τ` *and* `r.size ≤ maxSize`. -/
def checkClosedBounded (maxSize : Nat) (τ : Ty) (r : Raw) :
    Option (Expr [] τ) :=
  if r.size ≤ maxSize then checkClosed τ r else none

/-- Bounded execution entry point: evaluate iff the size-bounded
gate accepts.  `runClosed` alone bypasses the size bound, so this
is the entry point a gate that fixed `maxSize` must actually call;
exactness is proved in `proofs/AxiomProofs/Entry.lean`.  Still not
an evaluation-cost budget (see `Raw.size`). -/
def runClosedBounded (maxSize : Nat) (τ : Ty) (r : Raw) :
    Option τ.denote :=
  (checkClosedBounded maxSize τ r).map fun e => e.eval .nil

/-- Size of a type annotation (number of `Ty` nodes).  A lambda
binder annotation is part of the submission, so a deeply nested
arrow annotation must count against the submission bound too. -/
def Ty.size : Ty → Nat
  | .nat => 1
  | .int => 1
  | .bool => 1
  | .arrow dom cod => dom.size + cod.size + 1

/-- Literal-aware submission weight.  Unlike `Raw.size` (node count),
a natural-number literal costs its value and an integer literal its
absolute value, a variable index its value, and a lambda annotation
its `Ty.size`.  This closes the specific hole `Raw.size` leaves open:
`repeat (litNat 1000000000) …` is a small program by node count but
a heavy submission by weight, so a weight-bounded gate rejects it
before type checking.  Weight is still *not* an evaluation-cost
budget: a count can be computed (e.g. by a nested `repeat`) rather
than written as a literal, and bounding that is the VM budget's job,
not this gate's. -/
def Raw.weight : Raw → Nat
  | .litNat n => n + 1
  | .litInt n => n.natAbs + 1
  | .litBool _ => 1
  | .var i => i + 1
  | .lam dom body => dom.size + body.weight + 1
  | .app f a => f.weight + a.weight + 1
  | .ite c t e => c.weight + t.weight + e.weight + 1
  | .add a b => a.weight + b.weight + 1
  | .sub a b => a.weight + b.weight + 1
  | .mul a b => a.weight + b.weight + 1
  | .lt a b => a.weight + b.weight + 1
  | .eqNat a b => a.weight + b.weight + 1
  | .repeat count step init => count.weight + step.weight + init.weight + 1

/-- Largest natural-number literal occurring anywhere in the program
(0 if none).  This is the quantity a weight bound controls: every
written loop count is at most `maxNatLit`, hence at most the weight
(proved in `proofs/AxiomProofs/Entry.lean`). -/
def Raw.maxNatLit : Raw → Nat
  | .litNat n => n
  | .litInt _ => 0
  | .litBool _ => 0
  | .var _ => 0
  | .lam _ body => body.maxNatLit
  | .app f a => max f.maxNatLit a.maxNatLit
  | .ite c t e => max c.maxNatLit (max t.maxNatLit e.maxNatLit)
  | .add a b => max a.maxNatLit b.maxNatLit
  | .sub a b => max a.maxNatLit b.maxNatLit
  | .mul a b => max a.maxNatLit b.maxNatLit
  | .lt a b => max a.maxNatLit b.maxNatLit
  | .eqNat a b => max a.maxNatLit b.maxNatLit
  | .repeat count step init =>
      max count.maxNatLit (max step.maxNatLit init.maxNatLit)

/-- Weight-bounded gate: like `checkClosedBounded`, but the
gate-fixed bound is on literal-aware `Raw.weight` instead of node
count, checked before type checking.  Exactness is proved in
`proofs/AxiomProofs/Entry.lean`: acceptance iff closed declarative
typing at `τ` *and* `r.weight ≤ maxWeight`, which in particular
bounds `r.size` and every written natural-number literal. -/
def checkClosedWeighted (maxWeight : Nat) (τ : Ty) (r : Raw) :
    Option (Expr [] τ) :=
  if r.weight ≤ maxWeight then checkClosed τ r else none

/-- Weighted execution entry point: evaluate iff the weight-bounded
gate accepts.  This is the entry point a gate that fixed
`maxWeight` must actually call; `runClosed`/`runClosedBounded` alone
would bypass the literal bound.  Still not an evaluation-cost
budget (see `Raw.weight`). -/
def runClosedWeighted (maxWeight : Nat) (τ : Ty) (r : Raw) :
    Option τ.denote :=
  (checkClosedWeighted maxWeight τ r).map fun e => e.eval .nil

end AxiomLang
