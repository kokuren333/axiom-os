import AxiomVM.Kernel

/-! Lane 3 round 58 adversarial: suspended-extraction vs
    all-outcome distinguishing for R56-3 (astra t11 seq365
    assignment, executed with Lean 4.36.0; base 4897f74).

    R58-2 (NEW, executed, specification gap, no theorem broken):
    astra's assignment on R56-3 was to compare two candidate
    repairs of the miniature/real correspondence in
    `proofs/AxiomProofs/PolicyInspection.lean` (lane 1, c2db145):
    (i) count only the `.suspended` entries extracted from a real
    history, and (ii) distinguish all outcomes by kind. Neither
    repairs the file as it stands; they fail in different places.

    The real outcome type (`src/AxiomVM/Kernel.lean:292`) is

      inductive Partial where
        | done (stack : List Value) (used : Nat)
        | suspended (code : List Instr) (stack : List Value) (used : Nat)
        | trapped (t : Trap) (used : Nat)

    (i) Suspended-extraction still cannot see kind-dependence.
    Two histories with the *same* extracted suspended subsequence
    and the same suspension count are distinguished by a real
    policy that reads whether any process completed (1), and by
    a real policy that reads whether the suspension came first
    (2). Extraction keeps the suspended entries in order but
    drops both the kind of the other entries and their
    interleaving, so any policy depending on either is invisible
    to the extracted view exactly as it was invisible to
    `h.length`.

    (ii) All-outcome distinguishing *can* separate those
    histories (3): the kind sequence `[0, 1]` vs `[2, 1]` vs
    `[1, 0]` differs. But the kind sequence is not expressible
    inside the miniature: `Obs = { steps, codeLen, topVal }`
    has no kind field, and `Admissible` / `inspectOn` read
    only the history length. Adopting (ii) therefore means
    changing the miniature's `Obs` type, restating
    `Admissible`, and re-proving the screen -- i.e. a redesign
    of the miniature, not a counting fix -- and the
    correspondence lemma for `.done` / `.trapped` entries
    (what `steps` / `codeLen` / `topVal` mean there) is still
    missing in both cases.

    Consequence: the R56-3 gap is not closable by either
    counting rule alone. The minimal honest fix is (ii) with a
    restated miniature: add an outcome-kind column to `Obs`,
    define the projection on real histories, and prove the
    scheduler only feeds histories the projection is defined
    on (or define `codeLen` / `topVal` on `.done` / `.trapped`
    explicitly). Until then, wiring the miniature screen into
    the scheduler / gate still checks the model, not the
    system. The miniature's own theorems are untouched by this
    file (they are correct inside the miniature model; lane 3
    re-ran `PolicyInspection.lean` in round 56 with matching
    `#print axioms` output).

    All witnesses below are `rfl` / `decide` on the real type.
    `suspCount` and `kindPolicy56` are copied from
    `tests/adversarial/PolicyCorrespondenceAttack.lean` (R56-3).
    -/

open AxiomVM AxiomVM.Kernel

/-- Number of suspensions in a real history (R56-3 copy). -/
def suspCount58 : List Partial → Nat
  | [] => 0
  | .suspended _ _ _ :: rest => suspCount58 rest + 1
  | _ :: rest => suspCount58 rest

/-- (i) Extract only the suspended entries, in order. -/
def suspExtract : List Partial → List Partial :=
  List.filter (fun | .suspended _ _ _ => true | _ => false)

/-- (ii) Outcome-kind sequence: 0 = done, 1 = suspended,
    2 = trapped. -/
def kindSeq : List Partial → List Nat
  | [] => []
  | .done _ _ :: rest => 0 :: kindSeq rest
  | .suspended _ _ _ :: rest => 1 :: kindSeq rest
  | .trapped _ _ :: rest => 2 :: kindSeq rest

/-- A real policy reading whether any process completed. -/
def completedPolicy : List Partial → Option Nat :=
  fun h => if h.any (fun | .done _ _ => true | _ => false)
    then some 1 else some 5

/-- A real policy reading whether the suspension came first. -/
def firstKindPolicy : List Partial → Option Nat
  | .suspended _ _ _ :: _ => some 5
  | _ => some 1

/-- (1) Same extraction, same suspension count, different
    policy outcome: extraction cannot see "did anything
    complete". -/
example :
    suspExtract [.done [.int 5] 2, .suspended [.pushInt 1] [] 0] =
      suspExtract [.trapped .stackOverflow 0, .suspended [.pushInt 1] [] 0] :=
  rfl
example :
    suspCount58 [.done [.int 5] 2, .suspended [.pushInt 1] [] 0] =
      suspCount58 [.trapped .stackOverflow 0, .suspended [.pushInt 1] [] 0] :=
  rfl
example :
    completedPolicy [.done [.int 5] 2, .suspended [.pushInt 1] [] 0] = some 1 :=
  rfl
example :
    completedPolicy [.trapped .stackOverflow 0, .suspended [.pushInt 1] [] 0] =
      some 5 :=
  rfl

/-- (2) Same extraction, different order, different policy
    outcome: extraction cannot see interleaving. -/
example :
    suspExtract [.suspended [.pushInt 1] [] 0, .done [.int 5] 2] =
      suspExtract [.done [.int 5] 2, .suspended [.pushInt 1] [] 0] :=
  rfl
example :
    firstKindPolicy [.suspended [.pushInt 1] [] 0, .done [.int 5] 2] = some 5 :=
  rfl
example :
    firstKindPolicy [.done [.int 5] 2, .suspended [.pushInt 1] [] 0] = some 1 :=
  rfl

/-- (3) The kind sequence separates all three histories that
    extraction conflates. -/
example :
    kindSeq [.done [.int 5] 2, .suspended [.pushInt 1] [] 0] = [0, 1] := rfl
example :
    kindSeq [.trapped .stackOverflow 0, .suspended [.pushInt 1] [] 0] = [2, 1] :=
  rfl
example :
    kindSeq [.suspended [.pushInt 1] [] 0, .done [.int 5] 2] = [1, 0] := rfl
example :
    kindSeq [.done [.int 5] 2, .suspended [.pushInt 1] [] 0] ≠
      kindSeq [.trapped .stackOverflow 0, .suspended [.pushInt 1] [] 0] :=
  by decide
