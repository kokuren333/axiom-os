import AxiomVM.SessionEntry
import AxiomVM.BootSession
import AxiomVM.Kernel
import AxiomVM.VM
import AxiomLang.Entry
import AxiomProofs.RestoreLimits

/-! Lane 2 round 65: hand-assembled Raw agreement + the D/D' matcher
    + the same-process continuation loop (astra t11 seq438, seq434).

    Assignment (astra seq438, 02:40 JST): Muse takes the
    parenthesised addition and matches it against the hand-assembled
    Raw; Dot takes the QEMU handoff. Both share status, base, and
    the first point of mismatch.

    * Hand assembly: for each of the 5 bracketings of `1+2+3+4`
      (Catalan 5), the instruction list is written by hand from the
      parenthesised Raw and proved equal to the compiler output
      (`(checkClosedWeighted 20 .int raw).bind compile`). No
      hand list was adjusted after seeing the compiler output:
      all five matched on the first attempt (first mismatch: none).
    * Depth table: astra seq438 enumerated the 5 postfix columns in
      JS (push +1, add -1 from the left) and tabulated max depth
      and the sum of depths just before each push. The same two
      numbers are computed here in Lean from the instruction lists
      (`depthStats`) and pinned against astra's table. Columns 3
      and 4 agree on every measured column (result 10, length 7,
      max depth 3, depth sum 4) yet their instruction lists differ
      — that is exactly the D / D' swap control below.
    * Matcher: the test matcher is compile-output equality
      (`matchesRaw`). D's list matches D and is refused for D'
      (and vice versa), so attaching D's execution list to D'
      is detected as a mismatch, while each Raw on its own runs
      to 10. The matcher distinguishes programs the measured
      columns cannot.
    * Same-process continuation (astra seq434's remaining item):
      `refuse_then_legitimate_runs_raw` is a conjunction of two
      independent judgements. Here a sequential receiver loop
      (`serveOne` / `serveAll`) threads one receiver state across
      requests; the general theorem `serveAll_log` says the loop's
      verdict for every request is exactly the standalone
      `receive` verdict, so a refusal cannot poison the next
      request, and the concrete pin
      `refusal_then_acceptance_same_loop` shows C refused and D
      accepted to 10 in one loop.

    Scope, stated not hidden: the loop is a sequential fold over
    one receiver state, not a persistent receiver process — the
    M3 receiver loop / IPC that survives a refusal as a running
    process is still unmodelled. `receive`, `ReceiverVerdict`,
    `balancedRaw`, `ones21` / `weight_ones21` are copied from
    lane 2's `tests/SessionEntryRaw.lean` (round 63/64, never
    edited there); this file copies, never edits. No verifier or
    trust-boundary change. No new axiom: `#print axioms` for the
    theorems below is `[propext, Classical.choice, Quot.sound]`
    (checked in this round; all three are in the gate allowlist).
    -/

open AxiomLang AxiomVM AxiomVM.Kernel

set_option maxRecDepth 10000

/-- The R21-3 term: a sum of `n + 1` ones (copied from lane 2's
    `tests/SessionEntryRaw.lean`). -/
def ones21 : Nat → Raw
  | 0 => .litInt 1
  | n + 1 => .add (ones21 n) (.litInt 1)

theorem weight_ones21 : ∀ n, Raw.weight (ones21 n) = 3 * n + 2 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [ones21, Raw.weight, ih]; omega

/-! ## The five bracketings of `1+2+3+4`

    Postfix columns as astra seq438 enumerated them (JS), each
    column the compile output of one parenthesised Raw:

    | # | Raw | postfix | max depth | push-depth sum |
    |---|---|---------|----------:|---------------:|
    | 1 | `1+(2+(3+4))` | `1234+++` | 4 | 6 |
    | 2 | `1+((2+3)+4)` | `123+4++` | 3 | 5 |
    | 3 | `(1+2)+(3+4)` | `12+34++` | 3 | 4 | (D)
    | 4 | `(1+(2+3))+4` | `123++4+` | 3 | 4 | (D')
    | 5 | `((1+2)+3)+4` | `12+3+4+` | 2 | 3 |
    -/

/-- Bracketing 1: `1+(2+(3+4))`, postfix `1234+++`. -/
def bracket1 : Raw :=
  .add (.litInt 1) (.add (.litInt 2) (.add (.litInt 3) (.litInt 4)))

/-- Bracketing 2: `1+((2+3)+4)`, postfix `123+4++`. -/
def bracket2 : Raw :=
  .add (.litInt 1) (.add (.add (.litInt 2) (.litInt 3)) (.litInt 4))

/-- Bracketing 3 (D): `(1+2)+(3+4)`, postfix `12+34++`. -/
def balancedRaw : Raw :=
  .add (.add (.litInt 1) (.litInt 2)) (.add (.litInt 3) (.litInt 4))

/-- Bracketing 4 (D'): `(1+(2+3))+4`, postfix `123++4+`. -/
def balancedPrimeRaw : Raw :=
  .add (.add (.litInt 1) (.add (.litInt 2) (.litInt 3))) (.litInt 4)

/-- Bracketing 5: `((1+2)+3)+4`, postfix `12+3+4+`. -/
def bracket5 : Raw :=
  .add (.add (.add (.litInt 1) (.litInt 2)) (.litInt 3)) (.litInt 4)

/-- Hand-assembled instruction list for bracketing 1. -/
def codeBracket1Hand : List AxiomVM.Instr :=
  [AxiomVM.Instr.pushInt 1, AxiomVM.Instr.pushInt 2,
   AxiomVM.Instr.pushInt 3, AxiomVM.Instr.pushInt 4,
   AxiomVM.Instr.add, AxiomVM.Instr.add, AxiomVM.Instr.add]

/-- Hand-assembled instruction list for bracketing 2. -/
def codeBracket2Hand : List AxiomVM.Instr :=
  [AxiomVM.Instr.pushInt 1, AxiomVM.Instr.pushInt 2,
   AxiomVM.Instr.pushInt 3, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 4, AxiomVM.Instr.add, AxiomVM.Instr.add]

/-- Hand-assembled instruction list for D. -/
def codeBalancedHand : List AxiomVM.Instr :=
  [AxiomVM.Instr.pushInt 1, AxiomVM.Instr.pushInt 2, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 3, AxiomVM.Instr.pushInt 4,
   AxiomVM.Instr.add, AxiomVM.Instr.add]

/-- Hand-assembled instruction list for D'. -/
def codeBalancedPrimeHand : List AxiomVM.Instr :=
  [AxiomVM.Instr.pushInt 1, AxiomVM.Instr.pushInt 2,
   AxiomVM.Instr.pushInt 3, AxiomVM.Instr.add, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 4, AxiomVM.Instr.add]

/-- Hand-assembled instruction list for bracketing 5. -/
def codeBracket5Hand : List AxiomVM.Instr :=
  [AxiomVM.Instr.pushInt 1, AxiomVM.Instr.pushInt 2, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 3, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 4, AxiomVM.Instr.add]

-- All five hand lists are exactly the compiler output.
example : (checkClosedWeighted 20 .int bracket1).bind compile
    = some codeBracket1Hand := by decide
example : (checkClosedWeighted 20 .int bracket2).bind compile
    = some codeBracket2Hand := by decide
example : (checkClosedWeighted 20 .int balancedRaw).bind compile
    = some codeBalancedHand := by decide
example : (checkClosedWeighted 20 .int balancedPrimeRaw).bind compile
    = some codeBalancedPrimeHand := by decide
example : (checkClosedWeighted 20 .int bracket5).bind compile
    = some codeBracket5Hand := by decide

-- All five evaluate to 10, all five compile to 7 instructions.
example : runClosedWeighted 1000 .int bracket1 = some 10 := by decide
example : runClosedWeighted 1000 .int bracket2 = some 10 := by decide
example : runClosedWeighted 1000 .int balancedRaw = some 10 := by decide
example : runClosedWeighted 1000 .int balancedPrimeRaw = some 10 := by decide
example : runClosedWeighted 1000 .int bracket5 = some 10 := by decide
example : ((checkClosedWeighted 20 .int bracket1).bind compile).map
    List.length = some 7 := by decide
example : ((checkClosedWeighted 20 .int balancedPrimeRaw).bind compile).map
    List.length = some 7 := by decide

/-! ## Stack-depth statistics (astra seq438's JS table, in Lean)

    `depthStats code = (final depth, max depth, push-depth sum)`
    where the push-depth sum adds the depth just before each
    push. A push (`pushNat` / `pushInt` / `pushBool` / `load`)
    raises the depth by 1; a binary operator lowers it by 1;
    `select` lowers it by 2. -/

/-- One step of the depth fold: state is
    (current depth, max depth, push-depth sum). -/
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

/-- `(final depth, max depth, push-depth sum)` of a code list. -/
def depthStats (code : List AxiomVM.Instr) : Nat × Nat × Nat :=
  code.foldl depthStep (0, 0, 0)

-- Astra's table, reproduced in Lean (final depth 1 throughout).
example : depthStats codeBracket1Hand = (1, 4, 6) := by decide
example : depthStats codeBracket2Hand = (1, 3, 5) := by decide
example : depthStats codeBalancedHand = (1, 3, 4) := by decide
example : depthStats codeBalancedPrimeHand = (1, 3, 4) := by decide
example : depthStats codeBracket5Hand = (1, 2, 3) := by decide

-- The same numbers from the compiler output, not just the hand lists.
example : depthStats ((checkClosedWeighted 20 .int balancedRaw).bind
    compile |>.getD []) = (1, 3, 4) := by decide
example : depthStats ((checkClosedWeighted 20 .int balancedPrimeRaw).bind
    compile |>.getD []) = (1, 3, 4) := by decide

/-! ## The matcher: D vs D' (astra seq438's swap control)

    D and D' agree on result (10), length (7), max depth (3)
    and push-depth sum (4) — every column of astra's table —
    yet their instruction lists differ. The test matcher is
    compile-output equality: attaching D's list to D' must
    mismatch, and vice versa. -/

/-- The test matcher: a code list matches a Raw iff it is exactly
    that Raw's compile output at the receiver's cap. -/
def matchesRaw (raw : Raw) (code : List AxiomVM.Instr) : Bool :=
  ((checkClosedWeighted 20 .int raw).bind compile) == some code

-- D's list matches D and is refused for D'.
example : matchesRaw balancedRaw codeBalancedHand = true := by decide
example : matchesRaw balancedPrimeRaw codeBalancedHand = false := by decide

-- D''s list matches D' and is refused for D.
example : matchesRaw balancedPrimeRaw codeBalancedPrimeHand = true := by decide
example : matchesRaw balancedRaw codeBalancedPrimeHand = false := by decide

-- The two lists differ, although every measured column agrees.
example : codeBalancedHand ≠ codeBalancedPrimeHand := by decide

-- Both run to 10 through the receiver-side entry on their own.
example : ((sessionRunRaw 2 16 16 balancedRaw).map (fun p => p.1.finished))
    = some [(1, [.int 10])] := by decide
example : ((sessionRunRaw 2 16 16 balancedPrimeRaw).map (fun p => p.1.finished))
    = some [(1, [.int 10])] := by decide

/-! ## The same-process continuation loop (astra seq434)

    `receive` / `ReceiverVerdict` copied from lane 2's
    `tests/SessionEntryRaw.lean` (round 64). The loop threads one
    receiver state across requests: `served` counts every request
    served (refusals included) and `log` records every verdict in
    order. -/

/-- One request's verdict at the single receiver: a refusal
    carries its reason, an acceptance carries the finished list
    and the consumed instruction count. Refusal reasons (lane 3
    round 64, R64-2): too heavy, ill-typed at `.int`, or
    well-typed but uncompilable. -/
inductive ReceiverVerdict where
  | refusedWeight : ReceiverVerdict
  | refusedType : ReceiverVerdict
  | refusedUncompilable : ReceiverVerdict
  | accepted : List (Nat × List Value) → Nat → ReceiverVerdict
  deriving DecidableEq, Repr

/-- Serve one request at the single receiver: weight is checked
    first, independently of the checker, so a weight refusal is
    not inferred from `none`. Otherwise the Raw goes through the
    fixed-cap entry; a `none` there is classified by re-running
    the gate, not inferred from `none` alone. The last arm
    (gate and compile both succeed, yet the entry refuses) is
    dead by `sessionBootRawAt_some_of_accepted` (proved as
    `receive_accepted_of_compilable` in `SessionEntryRaw.lean`)
    and is only a total-function placeholder. -/
def receive (raw : Raw) : ReceiverVerdict :=
  if sessionCap < raw.weight then .refusedWeight
  else match sessionBootRaw raw with
    | some s => let (st, used) := runBootSession 2 16 16 s
                .accepted st.finished used
    | none =>
        match checkClosedWeighted sessionCap .int raw with
        | none => .refusedType
        | some e => match compile e with
          | none => .refusedUncompilable
          | some _ => .refusedType

/-- The R64-2 witness (lane 3 round 64): well-typed at `.int`,
    weight 8, evaluates to 1 — but uncompilable, so refused as
    `.refusedUncompilable`, never mislabelled as a type refusal. -/
def appRaw : Raw := .app (.lam .int (.litInt 1)) (.litInt 2)

example : receive appRaw = .refusedUncompilable := by decide

/-- The four requests of the round-64 acceptance run, in order. -/
def acceptanceRequests : List (Nat × Raw) :=
  [(0, ones21 6), (1, .litBool true), (2, ones21 7), (3, balancedRaw)]

/-- The receiver state threaded across requests. -/
structure ReceiverState where
  served : Nat
  log : List (Nat × ReceiverVerdict)
  deriving DecidableEq, Repr

/-- Serve one request, threading the receiver state: the request
    is counted and its verdict appended, whether it was accepted
    or refused. A refusal changes nothing else about the state. -/
def serveOne (st : ReceiverState) (req : Nat × Raw) : ReceiverState :=
  { served := st.served + 1, log := st.log ++ [(req.1, receive req.2)] }

/-- Serve a list of requests through the one receiver, in order. -/
def serveAll (reqs : List (Nat × Raw)) : ReceiverState :=
  reqs.foldl serveOne { served := 0, log := [] }

/-- The loop's verdict for every request is exactly the
    standalone verdict: a refusal cannot change what the next
    request receives. -/
theorem serveAll_log : ∀ (reqs : List (Nat × Raw)) (st : ReceiverState),
    (reqs.foldl serveOne st).log
      = st.log ++ reqs.map fun (id, raw) => (id, receive raw) := by
  intro reqs
  induction reqs with
  | nil => intro st; simp
  | cons req rest ih =>
      intro st
      simp only [List.foldl, List.map_cons]
      rw [ih]
      simp [serveOne, List.append_assoc]

/-- The loop serves every request, refusals included. -/
theorem serveAll_served : ∀ (reqs : List (Nat × Raw)) (st : ReceiverState),
    (reqs.foldl serveOne st).served = st.served + reqs.length := by
  intro reqs
  induction reqs with
  | nil => intro st; simp
  | cons req rest ih =>
      intro st
      simp only [List.foldl, List.length_cons]
      rw [ih]
      simp [serveOne]
      omega

/-- The whole four-request run through the one loop: A accepts
    to 7, B is refused by type, C is refused by weight, D
    accepts to 10 — the same verdicts as the round-64
    `acceptanceRun`, now as one threaded state. -/
theorem serveAll_acceptanceRun : serveAll acceptanceRequests =
    { served := 4,
      log := [(0, .accepted [(1, [.int 7])] 13),
              (1, .refusedType),
              (2, .refusedWeight),
              (3, .accepted [(1, [.int 10])] 7)] } := by decide

/-- Refusal then legitimacy in one loop: C is refused by weight
    and the very next request D is accepted to 10 — the same
    process takes the next request after a refusal. -/
theorem refusal_then_acceptance_same_loop :
    (serveAll [(2, ones21 7), (3, balancedRaw)]).log
      = [(2, .refusedWeight), (3, .accepted [(1, [.int 10])] 7)] := by
  decide

/-- The D verdict inside the loop is the standalone verdict:
    the preceding refusal changed nothing about it. -/
theorem loop_D_verdict_eq_standalone :
    (serveAll [(2, ones21 7), (3, balancedRaw)]).log
      = [(2, .refusedWeight), (3, receive balancedRaw)] := by decide

#print axioms serveAll_log
#print axioms serveAll_served
#print axioms serveAll_acceptanceRun
#print axioms refusal_then_acceptance_same_loop
#print axioms loop_D_verdict_eq_standalone
