import AxiomVM.Kernel

/-! Lane 3 round 56 adversarial: the miniature `Obs` model does not
    cover the real `Partial` history (executed with Lean 4.36.0;
    base commit e51bc21).

    R56-3 (NEW, executed, specification gap, no theorem broken):
    lane 1's `proofs/AxiomProofs/PolicyInspection.lean` (commit
    c2db145, astra seq346 #2) restates the three R47-2 policies in a
    miniature model where one observation is
    `Obs = { steps, codeLen, topVal }` and the admissible projection
    is `proj h = h.length` ("the number of suspensions so far").
    The file itself states the correspondence to the real `Partial`
    history "is by construction and is NOT machine-checked here".

    The correspondence is not merely un-machine-checked: it is
    undefined on two of the three `Partial` constructors. The real
    outcome type (`src/AxiomVM/Kernel.lean:292`) is

      inductive Partial where
        | done (stack : List Value) (used : Nat)
        | suspended (code : List Instr) (stack : List Value) (used : Nat)
        | trapped (t : Trap) (used : Nat)

    and real traces contain `.done` entries (lane 3's own
    `tests/adversarial/AdaptivePolicyVacuity.lean` shows a real
    trace `[.done [.int 5] 2, .suspended [.pushInt 3, .add] [.int 2] 1]`).
    For a `.done` or `.trapped` entry there is no "suspended code"
    and no "suspended stack", so `codeLen` / `topVal` have no
    meaning there; and `h.length` counts every outcome, not
    suspensions. The witnesses below are all `rfl` / `decide` on
    the real type:

    (1) two real histories of length 1 have suspension counts 0
        and 1: `proj` (history length) is NOT the suspension count;
    (2) a real trace of length 2 contains exactly 1 suspension
        (the `traceCounted` example shape);
    (3) a real policy branching on the outcome kind (`.done` vs
        `.suspended`) gives different quanta on two histories of
        the same length -- a dependence the miniature `Obs` cannot
        even express, since it has no outcome-kind field.

    Consequence: `countPolicy`'s miniature admissibility ("reads
    only the history length") does not transfer to the real
    scheduler as "reads only the suspension count", and the
    miniature screen (`inspectOn` / `progressOn`) cannot see
    kind-dependent policies at all. The miniature file's theorems
    are correct inside the miniature model (lane 3 re-ran the
    file this round: `lake env lean` exit 0, `#print axioms`
    matches lane 1's measured claims -- see the round report);
    what is missing is the correspondence lemma, which has to
    state -- for real histories -- what `steps`, `codeLen`,
    `topVal` mean on `.done` / `.trapped` entries, or restrict
    the claim to suspension-only histories and prove the
    scheduler only ever feeds those. Until then, wiring the
    miniature screen into the scheduler / gate would check the
    model, not the system.

    `Policy` here mirrors `tests/adversarial/AdaptivePolicyVacuity.lean:41`
    (`Policy := List Partial → Option Nat`); the miniature file
    is not imported (lane 1 owns `proofs/`; this file only
    attacks it from the outside).
    -/

open AxiomVM AxiomVM.Kernel

/-- The real policy type (cf. `AdaptivePolicyVacuity.lean:41`). -/
abbrev Policy56 := List Partial → Option Nat

/-- Number of suspensions in a real history. -/
def suspCount : List Partial → Nat
  | [] => 0
  | .suspended _ _ _ :: rest => suspCount rest + 1
  | _ :: rest => suspCount rest

/-- (1) Same history length (1), different suspension counts
    (0 vs 1): history length is not the suspension count. -/
example : ([.done [.int 5] 2] : List Partial).length = 1 := rfl
example : ([.suspended [.pushInt 1] [] 0] : List Partial).length = 1 := rfl
example : suspCount [.done [.int 5] 2] = 0 := rfl
example : suspCount [.suspended [.pushInt 1] [] 0] = 1 := rfl

/-- (2) A real trace of length 2 holds exactly 1 suspension
    (the `traceCounted` example shape from
    `AdaptivePolicyVacuity.lean`: a `.done` followed by a
    `.suspended`). -/
example :
    suspCount [.done [.int 5] 2,
      .suspended [.pushInt 3, .add] [.int 2] 1] = 1 := rfl
example :
    ([.done [.int 5] 2,
      .suspended [.pushInt 3, .add] [.int 2] 1] : List Partial).length = 2 := rfl

/-- (3) A real policy branching on the outcome kind: different
    quanta on two same-length histories. The miniature `Obs`
    has no outcome-kind field, so this dependence is invisible
    to `Admissible` / `inspectOn` as defined in the miniature
    model. -/
def kindPolicy56 : Policy56
  | .suspended _ _ _ :: _ => some 5
  | _ => some 1

example : kindPolicy56 [.done [.int 5] 2] = some 1 := rfl
example : kindPolicy56 [.suspended [.pushInt 1] [] 0] = some 5 := rfl
example :
    ([.done [.int 5] 2] : List Partial).length =
      ([.suspended [.pushInt 1] [] 0] : List Partial).length := rfl
