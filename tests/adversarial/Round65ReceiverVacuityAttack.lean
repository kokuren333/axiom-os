import AxiomVM.SessionEntry
import AxiomVM.BootSession
import AxiomVM.Kernel
import AxiomVM.VM
import AxiomLang.Entry
import AxiomProofs.RestoreLimits
import AxiomProofs.PolicyInspection

/-! Lane 3 round 65: adversarial checks on lane 2 round 65
    (`tests/HandAssembledRaw.lean`, commit `5a30bc4`) and lane 1
    round 77 (`proofs/AxiomProofs/PolicyInspection.lean` R63-1
    closure + `proofs/AxiomProofs/EndToEnd.lean`, commit `9a0837e`).

    * R65-1 (NEW, executed): the same-loop continuation theorem
      `serveAll_log` is receiver-independent -- it is a lemma about
      `List.foldl` / `List.append`, not about the receiver. The
      generalised loop over an arbitrary verdict function satisfies
      the identical statement, and it holds for a receiver that
      always refuses. "The same process takes the next request
      after a refusal" is therefore still not established; the
      persistent receiver process (M3 loop / IPC) remains
      unmodelled, as lane 2 itself states in scope.
    * R65-2 (NEW, executed): the D/D' matcher `matchesRaw` is a
      test-only predicate: it is referenced nowhere in `src/` or
      `proofs/` (grep), and the receiver's acceptance path takes
      only a `Raw` and recompiles it -- no execution list ever
      reaches the receiver, so a swapped list cannot be an input
      to the receiver at all. The swap scenario the matcher guards
      lives in the host-to-guest handoff, where no matcher is
      wired. The matcher is also blind to evidence bounds by type
      (`Raw → List Instr → Bool` takes no bound).
    * R65-3 (NEW, executed): the depth statistics `depthStats`
      cannot tell a trapping instruction list from a valid one:
      `depthStats [.add] = (0, 0, 0) = depthStats []`, and
      `[.pushInt 1, .add, .add]` (which traps at runtime) has the
      same max-depth / push-depth-sum shape as a valid program.
      Nat subtraction saturates, so stack underflow is silently
      masked. `depthStats` is a measurement over instruction
      lists, not a validity signal.
    * R65-4 (NEW, executed): lane 1's R63-1 closure is
      discipline-only. The model theorems hold (re-run exit 0),
      but the invariant is enforced nowhere outside the model:
      `EntryRecord` never appears in `src/` (no kernel producer,
      R62-3 still open), `appendEntry` has no caller outside
      `PolicyInspection.lean`, and a duplicate-id log built by
      plain cons still typechecks and still shadows under
      `lookupVerdict`. The closure holds only for logs built via
      `appendEntry`; nothing in the type system or the kernel
      enforces that discipline.

    Scope: none of R65-1..R65-4 is a soundness break or a Proof
    Gate bypass. R65-1 and R65-4 show that stated closures hold
    only inside their stated scope; R65-2 and R65-3 are scope
    limits of test/measurement predicates. The files under attack
    were re-run and exit 0 (see ANTITHESIS §XXXII).

    `receive` / `ReceiverVerdict` / `ReceiverState` / `serveOne` /
    `serveAll` / `depthStep` / `depthStats` / `matchesRaw` /
    `ones21` / `balancedRaw` are copied from lane 2's
    `tests/HandAssembledRaw.lean` (round 65, never edited there);
    this file copies, never edits. No verifier or trust-boundary
    change. No new axiom: `#print axioms` for `serveAllWith_log`
    below is `[propext]` (measured in this round; in the gate
    allowlist).
    -/

open AxiomLang AxiomVM AxiomVM.Kernel
open AxiomProofs.PolicyInspection

set_option maxRecDepth 10000

/-- The R21-3 term: a sum of `n + 1` ones (copied from lane 2). -/
def ones21 : Nat → Raw
  | 0 => .litInt 1
  | n + 1 => .add (ones21 n) (.litInt 1)

/-- Bracketing 3 (D): `(1+2)+(3+4)` (copied from lane 2). -/
def balancedRaw : Raw :=
  .add (.add (.litInt 1) (.litInt 2)) (.add (.litInt 3) (.litInt 4))

/-- One request's verdict at the single receiver (copied). -/
inductive ReceiverVerdict where
  | refusedWeight : ReceiverVerdict
  | refusedType : ReceiverVerdict
  | accepted : List (Nat × List Value) → Nat → ReceiverVerdict
  deriving DecidableEq, Repr

/-- Serve one request at the single receiver (copied). -/
def receive (raw : Raw) : ReceiverVerdict :=
  if sessionCap < raw.weight then .refusedWeight
  else match sessionBootRaw raw with
    | none => .refusedType
    | some s => let (st, used) := runBootSession 2 16 16 s
                .accepted st.finished used

/-- The receiver state threaded across requests (copied). -/
structure ReceiverState where
  served : Nat
  log : List (Nat × ReceiverVerdict)
  deriving DecidableEq, Repr

/-- Serve one request, threading the receiver state (copied). -/
def serveOne (st : ReceiverState) (req : Nat × Raw) : ReceiverState :=
  { served := st.served + 1, log := st.log ++ [(req.1, receive req.2)] }

/-- Serve a list of requests through the one receiver (copied). -/
def serveAll (reqs : List (Nat × Raw)) : ReceiverState :=
  reqs.foldl serveOne { served := 0, log := [] }

/-- The four requests of the round-64 acceptance run (copied). -/
def acceptanceRequests : List (Nat × Raw) :=
  [(0, ones21 6), (1, .litBool true), (2, ones21 7), (3, balancedRaw)]

/-! ## R65-1: the loop theorem is receiver-independent -/

/-- The same loop, but over an arbitrary verdict function: the
    receiver is a parameter, not the fixed `receive`. -/
def serveOneWith (recv : Raw → ReceiverVerdict) (st : ReceiverState)
    (req : Nat × Raw) : ReceiverState :=
  { served := st.served + 1, log := st.log ++ [(req.1, recv req.2)] }

/-- The generalised loop. -/
def serveAllWith (recv : Raw → ReceiverVerdict)
    (reqs : List (Nat × Raw)) : ReceiverState :=
  reqs.foldl (serveOneWith recv) { served := 0, log := [] }

/-- Lane 2's `serveAll_log`, proved for ANY verdict function with
    the identical proof shape: the statement never inspects the
    receiver. It is a lemma about `foldl` and `append`. -/
theorem serveAllWith_log :
    ∀ (recv : Raw → ReceiverVerdict) (reqs : List (Nat × Raw))
      (st : ReceiverState),
    (reqs.foldl (serveOneWith recv) st).log
      = st.log ++ reqs.map fun (id, raw) => (id, recv raw) := by
  intro recv reqs
  induction reqs with
  | nil => intro st; simp
  | cons req rest ih =>
      intro st
      simp only [List.foldl, List.map_cons]
      rw [ih]
      simp [serveOneWith, List.append_assoc]

/-- Lane 2's loop is the special case `recv = receive`. -/
example : serveAll acceptanceRequests
    = serveAllWith receive acceptanceRequests := rfl

/-- A receiver that always refuses satisfies the same "loop"
    statement: the refusal-then-acceptance shape collapses, and
    the loop theorem cannot distinguish a live receiver from a
    dead one. -/
def receiveAlwaysRefuse : Raw → ReceiverVerdict := fun _ => .refusedWeight

example : (serveAllWith receiveAlwaysRefuse
    [(2, ones21 7), (3, balancedRaw)]).log
      = [(2, .refusedWeight), (3, .refusedWeight)] := by decide

/-- Likewise a receiver that always accepts: the loop theorem
    holds for it too. The theorem is vacuous with respect to
    receiver behaviour. -/
def receiveAlwaysAccept : Raw → ReceiverVerdict :=
  fun _ => .accepted [(1, [.int 10])] 7

example : (serveAllWith receiveAlwaysAccept
    [(2, ones21 7), (3, balancedRaw)]).log
      = [(2, .accepted [(1, [.int 10])] 7),
         (3, .accepted [(1, [.int 10])] 7)] := by decide

/-! ## R65-2: the matcher is test-only and takes no execution list -/

/-- The test matcher: a code list matches a Raw iff it is exactly
    that Raw's compile output at the receiver's cap (copied). -/
def matchesRaw (raw : Raw) (code : List AxiomVM.Instr) : Bool :=
  ((checkClosedWeighted 20 .int raw).bind compile) == some code

/- Static facts (verified by grep in this round, not by Lean):
    `matchesRaw` is referenced nowhere in `src/` or `proofs/`;
    `sessionBootRawAt` / `sessionBootRaw` / `sessionBoot` take a
    `Raw` (or a `CheckedArtifact`) and recompile it -- no function
    on the acceptance path takes a `List Instr`. A swapped
    execution list therefore cannot be an input to the receiver;
    the swap scenario lives in the host-to-guest handoff, where
    no matcher is wired. -/

/- The matcher is also blind to evidence bounds by type: it takes
    a `Raw`, not a `CheckedArtifact`, so the R63-5 distinction
    (same `Raw` and code, different `weightBound`) is invisible
    to it. -/

/-! ## R65-3: depth statistics are blind to stack underflow -/

/-- One step of the depth fold (copied from lane 2). -/
def depthStep (s : Nat × Nat × Nat) (i : AxiomVM.Instr) : Nat × Nat × Nat :=
  match i with
  | .pushNat _ => (s.1 + 1, max s.2.1 (s.1 + 1), s.2.2 + s.1)
  | .pushInt _ => (s.1 + 1, max s.2.1 (s.1 + 1), s.2.2 + s.1)
  | .pushBool _ => (s.1 + 1, max s.2.1 (s.1 + 1), s.2.2 + s.1)
  | .load _ => (s.1 + 1, max s.2.1 (s.1 + 1), s.2.2 + s.1)
  | .add => (s.1 - 1, s.2.1, s.2.2)
  | .sub => (s.1 - 1, s.2.1, s.2.2)
  | .mul => (s.1 - 1, s.2.1, s.2.2)
  | .lt => (s.1 - 1, s.2.1, s.2.2)
  | .eqNat => (s.1 - 1, s.2.1, s.2.2)
  | .select => (s.1 - 2, s.2.1, s.2.2)

/-- `(final depth, max depth, push-depth sum)` (copied). -/
def depthStats (code : List AxiomVM.Instr) : Nat × Nat × Nat :=
  code.foldl depthStep (0, 0, 0)

/-- A lone `add` (which traps at runtime on an empty stack) has
    exactly the same statistics as the empty program. -/
example : depthStats [.add] = (0, 0, 0) := by decide
example : depthStats [] = (0, 0, 0) := by decide
example : depthStats [.add] = depthStats [] := by decide

/-- `[push 1, add, add]` traps on the second `add`, but Nat
    subtraction saturates: the underflow is silently masked and
    the statistics look like a shallow valid program. -/
example : depthStats [.pushInt 1, .add, .add] = (0, 1, 0) := by decide

/-- Both lists trap at runtime (`stackUnderflow`) while their
    statistics are indistinguishable from valid programs. -/
example : run 8 7 [] ([.add] : List Instr)
    = .inl (.error Trap.stackUnderflow) := by rfl
example : run 8 7 [] ([.pushInt 1, .add, .add] : List Instr)
    = .inl (.error Trap.stackUnderflow) := by rfl

/-! ## R65-4: the R63-1 closure is discipline-only -/

/-- A duplicate-id log built by plain cons (no `appendEntry`
    involved) still typechecks -- and `lookupVerdict` still
    returns the FIRST entry, so the recorded rejection in the
    second entry stays shadowed. Lane 1's closure holds only for
    logs built via `appendEntry`. -/
example : lookupVerdict
    [{ id := 1, verdict := some .accepted, observed := true },
     { id := 1, verdict := some .rejected, observed := false }] 1
    = some (some SendVerdict.accepted) := rfl

/- Static facts (verified by grep in this round, not by Lean):
    `EntryRecord` never appears in `src/` (the kernel has no
    producer for entry records; R62-3 is still open), and
    `appendEntry` has no caller outside
    `proofs/AxiomProofs/PolicyInspection.lean`. The invariant is
    therefore enforced nowhere except inside the model file. -/

#print axioms serveAllWith_log
