import AxiomVM.SessionEntry
import AxiomVM.BootSession
import AxiomVM.Kernel
import AxiomVM.VM
import AxiomLang.Entry

/-! Lane 3 round 64 adversarial (astra t11 seq434, lane-3 assignment:
    "拒否後の状態残留、実行開始記録の欠落、起動と子作成の差を独立照合").
    Attack on lane 2 round 63's single-receiver acceptance test
    (`tests/SessionEntryRaw.lean` @ `b73e1e6`, `f9254eb`).

    The test is NOT broken as four independent verdicts: the
    acceptance run pins A accepts to 7, B refused by type, C refused
    by weight, D accepts to 10, in that order (re-proved below).
    What is pinned here is what the test does NOT establish:

    (A) The "one receiver, four requests in order" is sequential in
        name only. `receive` takes a single `Raw` and no receiver
        state; `acceptanceRun` is definitionally a `List.map` over
        independent calls. A refusal returns `none` (no session
        value to continue with), and the next acceptance boots a
        fresh session from scratch. The verdict for D is identical
        with and without the preceding refusals, and permuting the
        request list permutes the verdicts. No residue could be
        detected even if the real receiver had one -- there is no
        state for it to live in. The single persistent receiver
        process that survives a refusal (astra seq434's "同じプロ
        セスが拒否を挖んで次の要求を処理したか") is still unmodelled;
        lane 2 records this boundary itself, but the claim "one
        receiver" is only a shared function name, not a shared
        state. This needs the M3 receiver loop / IPC, out of scope
        for the host test.

    (B) The verdict conflates admission with execution. `accepted`
        carries the finished list and the used count, but nothing
        in the verdict type requires the program to have run at
        all: with budget 0 the same Raw is reported
        `.accepted [] 0` -- a program that never started. "0
        executions" for B/C is true by construction (a refusal
        builds no session), and "accepted" for A/D does not by
        itself record completion separately from admission; the
        four pinned finished lists do that work, for those four
        requests only. A future request that traps or exhausts its
        budget would still be reported `.accepted`.

    (C) NEW mislabelling: `receive` calls any `sessionBootRaw =
        none` with weight in cap a *type* refusal ("a `none` there
        is a type refusal"). But `compile` returns `none` for
        `.app` / `.lam` / `.repeat` ("not compiled yet,
        explicitly", `src/AxiomVM/VM.lean:546`), so a Raw that is
        well-typed at `.int` and within weight can be refused for
        lack of compilation -- a third cause the `ReceiverVerdict`
        type cannot express. Executed below: the identity applied
        to 1, `(.lam .int 1) 2`, is accepted by the gate
        (`checkClosedWeighted 20 .int`, weight 8), evaluates to 1
        under `runClosedWeighted`, but is refused by the product
        receiver entry and labelled `.refusedType`. The label is
        wrong: the Raw is well-typed; it is uncompilable.

    (D) Did NOT break -- spawn residency holds: a fabricated
        parent that is not resident in the session state cannot
        spawn, even holding `spawn` and the delegate rights
        (`spawn` checks `st.ready.contains parent`,
        `src/AxiomVM/Kernel.lean:749`). Executed below as a
        negative pin.

    `ones21` / `codeOnes6Compiled` / `codeSmallCompiled` /
    `balancedRaw` / `boolRaw` / `parentSpawn` / `stSpawnBase` /
    `ReceiverVerdict` / `receive` / `acceptanceRequests` /
    `acceptanceRun` are copied from lane 2's
    `tests/SessionEntryRaw.lean` (round 63, never edited there);
    this file copies, never edits. No `src/` or `proofs/` file is
    changed by this file. Executed with Lean 4.36.0.
    -/

open AxiomLang AxiomVM AxiomVM.Kernel

set_option maxRecDepth 10000

/-- The R21-3 term (copied from lane 2's test file). -/
def ones21r : Nat → Raw
  | 0 => .litInt 1
  | n + 1 => .add (ones21r n) (.litInt 1)

/-- Exact compile output of the gate-20 inspection of `ones21 6`. -/
def codeOnes6CompiledR : List AxiomVM.Instr :=
  [AxiomVM.Instr.pushInt 1, AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add]

/-- Exact compile output of the gate-1000 inspection of `ones21 7`. -/
def codeSmallCompiledR : List AxiomVM.Instr :=
  [AxiomVM.Instr.pushInt 1, AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add]

/-- Request D: dot seq424's balanced sum (copied). -/
def balancedRawR : Raw :=
  .add (.add (.litInt 1) (.litInt 2)) (.add (.litInt 3) (.litInt 4))

/-- Request B: a bool where the entry expects an int (copied). -/
def boolRawR : Raw := .litBool true

/-- One request's verdict at the single receiver (copied). -/
inductive ReceiverVerdictR where
  | refusedWeight : ReceiverVerdictR
  | refusedType : ReceiverVerdictR
  | accepted : List (Nat × List Value) → Nat → ReceiverVerdictR
  deriving DecidableEq, Repr

/-- Serve one request at the single receiver (copied verbatim from
    lane 2's `receive`: weight checked first, independently of the
    checker; otherwise the fixed-cap entry, and a `none` there is
    labelled a type refusal). -/
def receiveR (raw : Raw) : ReceiverVerdictR :=
  if sessionCap < raw.weight then .refusedWeight
  else match sessionBootRaw raw with
    | none => .refusedType
    | some s => let (st, used) := runBootSession 2 16 16 s
                .accepted st.finished used

/-- The same receiver with a caller-supplied budget: only the
    budget differs from `receiveR`. -/
def receiveAtR (budget : Nat) (raw : Raw) : ReceiverVerdictR :=
  if sessionCap < raw.weight then .refusedWeight
  else match sessionBootRaw raw with
    | none => .refusedType
    | some s => let (st, used) := runBootSession 2 16 budget s
                .accepted st.finished used

/-- The four requests, in order, each with its id (copied). -/
def acceptanceRequestsR : List (Nat × Raw) :=
  [(0, ones21r 6), (1, boolRawR), (2, ones21r 7), (3, balancedRawR)]

/-- The whole acceptance run (copied). -/
def acceptanceRunR : List (Nat × ReceiverVerdictR) :=
  acceptanceRequestsR.map fun (id, raw) => (id, receiveR raw)

/-! ## (A) Sequentiality is vacuous: the run is a `map` over independent calls. -/

/-- The acceptance run is definitionally a map of `receiveR` over
    independent requests: no receiver state is threaded between
    requests. -/
theorem acceptanceRun_is_map :
    acceptanceRunR =
      acceptanceRequestsR.map (fun (id, raw) => (id, receiveR raw)) := rfl

/-- The four verdicts, re-proved (lane 2's `acceptanceRun_expected`,
    re-executed here, not imported). -/
theorem acceptanceRunR_expected : acceptanceRunR =
    [(0, .accepted [(1, [.int 7])] 13),
     (1, .refusedType),
     (2, .refusedWeight),
     (3, .accepted [(1, [.int 10])] 7)] := by decide

/-- D's verdict in isolation is identical to its verdict inside the
    run: the two preceding refusals left no observable residue --
    because there is no state for residue to live in. -/
example : receiveR balancedRawR = .accepted [(1, [.int 10])] 7 := by decide

/-- Permuting the request list permutes the verdicts: each verdict
    depends only on its own Raw, never on the requests before it. -/
example : (acceptanceRequestsR.reverse.map
    (fun (id, raw) => (id, receiveR raw))) = acceptanceRunR.reverse := by decide

/-- A refusal yields no session value to continue with: the next
    acceptance is a fresh boot, not a continuation of the refused
    receiver. -/
example : sessionBootRawAt 20 (ones21r 7) = none := by decide
example : (sessionBootRawAt 20 (ones21r 6)).isSome = true := by decide

/-! ## (B) The verdict conflates admission with execution. -/

/-- With budget 0 the program never starts -- yet the verdict is
    `.accepted [] 0`. "Accepted" records admission, not execution:
    the verdict type cannot tell "ran to completion" from "never
    started". -/
example : receiveAtR 0 (ones21r 6) = .accepted [] 0 := by decide

/-- At the fixed budget the same Raw does run to 7: the difference
    between the two verdicts above is the budget, not the request. -/
example : receiveAtR 16 (ones21r 6) = .accepted [(1, [.int 7])] 13 := by decide

/-! ## (C) NEW: a well-typed Raw mislabelled as a type refusal. -/

/-- The identity applied to 1: well-typed at `.int`. -/
def appRawR : Raw := .app (.lam .int (.litInt 1)) (.litInt 2)

-- The gate accepts it, at weight 8, well within cap 20.
example : (checkClosedWeighted 20 .int appRawR).isSome = true := by decide
example : Raw.weight appRawR = 8 := by decide

-- But compilation fails: `.app` is in the uncompiled fragment
-- (`compile` returns `none` for `.lam` / `.app` / `.repeat`).
example : ((checkClosedWeighted 20 .int appRawR).bind compile).isSome
    = false := by decide

-- So the product receiver entry refuses it ...
example : (sessionBootRaw appRawR).isSome = false := by decide

-- ... while the evaluator runs it to 1: the program is meaningful,
-- well-typed, and within weight. The refusal cause is "not
-- compilable", not "ill-typed".
example : runClosedWeighted 20 .int appRawR = some 1 := by decide

/-- `receiveR` labels the refusal `.refusedType`. That label is
    wrong: the Raw is well-typed at `.int` (gate accepts) and the
    refusal comes from `compile` returning `none`. The
    `ReceiverVerdict` type has no verdict for "well-typed but
    uncompilable", so the third refusal cause is misfiled as a
    type refusal. -/
example : receiveR appRawR = .refusedType := by decide

/-! ## (D) Did NOT break: spawn residency holds for a fabricated parent. -/

/-- Parent process in the session state (copied from lane 2). -/
def parentSpawnR : Process :=
  { pid := 1, code := codeSmallCompiledR, env := [], stack := [],
    caps := [Cap.spawn, Cap.delegate (Cap.send 0),
             Cap.delegate (Cap.delegate (Cap.send 0))],
    maxStack := 9 }

/-- Session base state for the spawn pins (copied from lane 2). -/
def stSpawnBaseR : KernelState :=
  { ready := [parentSpawnR], finished := [], trapped := [], boxes := [],
    capacity := 1, maxChannels := 2,
    maxProcesses := 2, maxCode := 15, maxEnv := 0, maxStackLimit := 9,
    maxCaps := 3 }

/-- A fabricated parent: same pid and code as the resident parent,
    but an extra capability, so it is NOT the resident process
    value (`st.ready.contains` is value equality). -/
def parentForeignR : Process :=
  { parentSpawnR with caps := Cap.send 1 :: parentSpawnR.caps }

/-- The fabricated parent cannot spawn, even though it holds
    `spawn` and the delegate rights: `spawn` requires the parent
    value to be resident in `st.ready`. The foreign-parent
    injection is refused. -/
example : ((bootSession stSpawnBaseR).map
    (fun s => (sessionSpawnRaw s parentForeignR (ones21r 6) 2
      [Cap.delegate (Cap.send 0)]).isSome))
    = some false := by decide

/-- Control: the resident parent spawns the same child. -/
example : ((bootSession stSpawnBaseR).map
    (fun s => (sessionSpawnRaw s parentSpawnR (ones21r 6) 2
      [Cap.delegate (Cap.send 0)]).isSome))
    = some true := by decide

#print axioms acceptanceRunR_expected
#print axioms receiveR
