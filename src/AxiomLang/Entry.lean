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

end AxiomLang
