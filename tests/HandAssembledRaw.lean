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
  ((checkClosedWeighted sessionCap .int raw).bind compile) == some code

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
    well-typed but uncompilable. `.refusedMismatch` (lane 2
    round 67, R65-2) is for a guest-supplied instruction list
    that is not this Raw's compile output. -/
inductive ReceiverVerdict where
  | refusedWeight : ReceiverVerdict
  | refusedType : ReceiverVerdict
  | refusedUncompilable : ReceiverVerdict
  | refusedMismatch : ReceiverVerdict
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

/-! ## Lane 2 round 67: R65-3 underflow-aware depth statistics
    + R65-2 wiring the matcher into an acceptance entry
    (lane 3 round 65, commit 5b685fd).

    R65-3: `depthStats` saturates `Nat` subtraction, so
    `depthStats [.add] = (0, 0, 0) = depthStats []` and the
    trapping list `[.pushInt 1, .add, .add]` still reports
    `(0, 1, 0)`. A measurement that cannot see underflow cannot
    distinguish a trapping list from a well-formed one.
    `depthStatsChecked` is the same fold with underflow as
    failure: a binary operator needs depth ≥ 2, `select` needs
    depth ≥ 3; anything less is `none`. On success it agrees
    with `depthStats` (proved below, not pinned).

    R65-2: `matchesRaw` was referenced nowhere on any acceptance
    path, and no acceptance-path function took a `List Instr`.
    `receiveInstr` closes that wiring gap at the test level: a
    guest-supplied list is accepted iff it is exactly this Raw's
    compile output at the receiver cap; on a match the receiver
    runs its own recompiled output via `receive` — the supplied
    list itself is never executed. A mismatch is its own refusal
    reason (`.refusedMismatch`), not a type refusal: mislabelling
    refusals is what R64-2 closed. The weight bound is checked
    first, so the R63-5 evidence bound is visible to this entry.
    Promotion of this entry to `src/` is a follow-up, not done
    here. -/

/-- One checked step: pushes always succeed; a binary operator
    needs two stack items, `select` needs three. The successful
    step is exactly `depthStep`. -/
def depthStepChecked (s : Nat × Nat × Nat) (i : AxiomVM.Instr) :
    Option (Nat × Nat × Nat) :=
  match i with
  | .pushNat _ | .pushInt _ | .pushBool _ | .load _ => some (depthStep s i)
  | .add | .sub | .mul | .lt | .eqNat =>
      if 2 ≤ s.1 then some (depthStep s i) else none
  | .select => if 3 ≤ s.1 then some (depthStep s i) else none

/-- The checked fold, from an explicit start state. -/
def depthStatsCheckedFrom (s : Nat × Nat × Nat) :
    List AxiomVM.Instr → Option (Nat × Nat × Nat)
  | [] => some s
  | i :: rest => match depthStepChecked s i with
    | none => none
    | some s' => depthStatsCheckedFrom s' rest

/-- The unchecked fold, from an explicit start state, for the
    agreement proof below. -/
def depthStatsFrom (s : Nat × Nat × Nat) :
    List AxiomVM.Instr → Nat × Nat × Nat
  | [] => s
  | i :: rest => depthStatsFrom (depthStep s i) rest

/-- Underflow-aware statistics: `none` iff some prefix
    underflows the stack. -/
def depthStatsChecked (code : List AxiomVM.Instr) :
    Option (Nat × Nat × Nat) :=
  depthStatsCheckedFrom (0, 0, 0) code

/-- A successful checked step is the unchecked step. -/
theorem depthStepChecked_some : ∀ (s s' : Nat × Nat × Nat) (i : AxiomVM.Instr),
    depthStepChecked s i = some s' → depthStep s i = s' := by
  intro s s' i h
  cases i with
  | pushNat n => exact Option.some.inj h
  | pushInt n => exact Option.some.inj h
  | pushBool b => exact Option.some.inj h
  | load x => exact Option.some.inj h
  | add =>
      simp only [depthStepChecked] at h
      split at h
      · exact Option.some.inj h
      · nomatch h
  | sub =>
      simp only [depthStepChecked] at h
      split at h
      · exact Option.some.inj h
      · nomatch h
  | mul =>
      simp only [depthStepChecked] at h
      split at h
      · exact Option.some.inj h
      · nomatch h
  | lt =>
      simp only [depthStepChecked] at h
      split at h
      · exact Option.some.inj h
      · nomatch h
  | eqNat =>
      simp only [depthStepChecked] at h
      split at h
      · exact Option.some.inj h
      · nomatch h
  | select =>
      simp only [depthStepChecked] at h
      split at h
      · exact Option.some.inj h
      · nomatch h

/-- The checked fold agrees with the unchecked fold whenever it
    succeeds. -/
theorem depthStatsCheckedFrom_agree : ∀ (code : List AxiomVM.Instr)
    (s t : Nat × Nat × Nat),
    depthStatsCheckedFrom s code = some t → depthStatsFrom s code = t := by
  intro code
  induction code with
  | nil => intro s t h; exact Option.some.inj h
  | cons i rest ih =>
      intro s t h
      simp only [depthStatsCheckedFrom] at h
      cases hstep : depthStepChecked s i with
      | none => simp [hstep] at h
      | some s' =>
          simp only [hstep] at h
          show depthStatsFrom (depthStep s i) rest = t
          rw [depthStepChecked_some s s' i hstep]
          exact ih s' t h

/-- The explicit-start fold is the `foldl` fold. -/
theorem depthStatsFrom_eq_foldl : ∀ (code : List AxiomVM.Instr)
    (s : Nat × Nat × Nat),
    depthStatsFrom s code = code.foldl depthStep s := by
  intro code
  induction code with
  | nil => intro s; rfl
  | cons i rest ih =>
      intro s
      simp only [depthStatsFrom, List.foldl, ih]

/-- On success, the checked statistics are the plain statistics. -/
theorem depthStatsChecked_agree : ∀ (code : List AxiomVM.Instr)
    (s : Nat × Nat × Nat),
    depthStatsChecked code = some s → depthStats code = s := by
  intro code s h
  have hagree := depthStatsCheckedFrom_agree code (0, 0, 0) s h
  rw [depthStatsFrom_eq_foldl] at hagree
  exact hagree

-- R65-3 pins: underflow is now visible as `none`.
example : depthStatsChecked [.add] = none := by decide
example : depthStatsChecked [] = some (0, 0, 0) := by decide
example : depthStatsChecked [.pushInt 1, .add, .add] = none := by decide
example : depthStatsChecked [.pushInt 1, .pushInt 2, .select] = none := by decide
example : depthStatsChecked [.pushInt 1, .pushInt 2, .pushBool true, .select]
    = some (1, 3, 3) := by decide

-- The five hand lists still check, with astra's numbers.
example : depthStatsChecked codeBracket1Hand = some (1, 4, 6) := by decide
example : depthStatsChecked codeBracket2Hand = some (1, 3, 5) := by decide
example : depthStatsChecked codeBalancedHand = some (1, 3, 4) := by decide
example : depthStatsChecked codeBalancedPrimeHand = some (1, 3, 4) := by decide
example : depthStatsChecked codeBracket5Hand = some (1, 2, 3) := by decide

#print axioms depthStepChecked_some
#print axioms depthStatsCheckedFrom_agree
#print axioms depthStatsFrom_eq_foldl
#print axioms depthStatsChecked_agree

/-! ## R65-2: the matcher wired into an acceptance entry

    `receiveInstr` takes a guest-supplied instruction list as
    evidence alongside the Raw: the weight bound is checked
    first (the R63-5 evidence bound is visible here), then the
    list must match this Raw's compile output exactly
    (`matchesRaw`, cap = `sessionCap` = 20 on both sides). On a
    match the receiver runs its own recompiled output via
    `receive`; the supplied list is never executed. -/

/-- Guest-supplied code enters only as evidence: match the Raw's
    compile output, then run the Raw's own entry. On a mismatch the
    Raw's own verdict is kept first (R67-1): an acceptable Raw is
    refused as `.refusedMismatch`, but a Raw refused on its own
    (ill-typed, uncompilable) keeps its own refusal reason instead
    of being mislabelled as a mismatch. -/
def receiveInstr (raw : Raw) (code : List AxiomVM.Instr) : ReceiverVerdict :=
  if sessionCap < raw.weight then .refusedWeight
  else if matchesRaw raw code then receive raw
  else match receive raw with
  | .accepted _ _ => .refusedMismatch
  | v => v

/-- On a match, the entry is exactly the Raw's own entry. -/
theorem receiveInstr_of_match : ∀ (raw : Raw) (code : List AxiomVM.Instr),
    matchesRaw raw code = true → receiveInstr raw code = receive raw := by
  intro raw code h
  by_cases hw : sessionCap < raw.weight
  · have hrecv : receive raw = .refusedWeight := by simp [receive, hw]
    simp [receiveInstr, hw, hrecv]
  · simp [receiveInstr, hw, h]

/-- On a mismatch, an acceptable Raw is refused with the mismatch
    reason (R67-1: the old statement mislabelled Raw refusals as
    mismatches, so the accepted case is now stated separately). -/
theorem receiveInstr_refusedMismatch_of_nomatch_accepted :
    ∀ (raw : Raw) (code : List AxiomVM.Instr)
      (fin : List (Nat × List Value)) (used : Nat),
    ¬ sessionCap < raw.weight → matchesRaw raw code = false →
    receive raw = .accepted fin used →
    receiveInstr raw code = .refusedMismatch := by
  intro raw code fin used hw h hrecv
  simp [receiveInstr, hw, h, hrecv]

/-- On a mismatch, a Raw refused on its own keeps its own refusal
    reason: the mismatch arm no longer reintroduces the R64-2
    mislabelling class (lane 3 round 67, R67-1). -/
theorem receiveInstr_of_nomatch_refused : ∀ (raw : Raw)
    (code : List AxiomVM.Instr),
    ¬ sessionCap < raw.weight → matchesRaw raw code = false →
    (∀ fin used, receive raw ≠ .accepted fin used) →
    receiveInstr raw code = receive raw := by
  intro raw code hw h hnacc
  simp only [receiveInstr, hw, h, ite_false]
  cases hrecv : receive raw with
  | accepted fin used => exact absurd hrecv (hnacc fin used)
  | refusedWeight => rfl
  | refusedType => rfl
  | refusedUncompilable => rfl
  | refusedMismatch => rfl

/-- R67-1 pins: an ill-typed Raw is refused as a type refusal, and
    an uncompilable Raw as uncompilable, whatever list is attached. -/
example : receiveInstr (.litBool true) codeBalancedHand
    = .refusedType := by decide
example : receiveInstr appRaw codeBalancedHand
    = .refusedUncompilable := by decide

-- D's list through the evidence entry: accepted to 10.
example : receiveInstr balancedRaw codeBalancedHand
    = .accepted [(1, [.int 10])] 7 := by decide

-- D's list attached to D', and vice versa: mismatch, refused.
example : receiveInstr balancedPrimeRaw codeBalancedHand
    = .refusedMismatch := by decide
example : receiveInstr balancedRaw codeBalancedPrimeHand
    = .refusedMismatch := by decide

-- Weight is checked before the matcher: an over-cap Raw is
-- refused by weight whatever list is attached.
example : receiveInstr (ones21 7) codeBalancedHand = .refusedWeight := by decide

#print axioms receiveInstr_of_match
#print axioms receiveInstr_refusedMismatch_of_nomatch_accepted
#print axioms receiveInstr_of_nomatch_refused
