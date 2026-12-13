import AxiomVM.SessionEntry
import AxiomVM.BootSession
import AxiomVM.Kernel
import AxiomVM.VM
import AxiomLang.Entry
import AxiomProofs.RestoreLimits

/-! Lane 2 round 63: the receiver-side Raw entry (astra t11 seq422
    §2, seq426). The product-entry acceptance test, executed
    through one entry (`sessionBootRawAt` / `sessionBootRaw`).

    * cap 20: the weight-23 Raw (`ones21 7`) is refused, the
      weight-20 Raw (`ones21 6`) is accepted and runs to 7.
    * cap 23: the same weight-23 Raw is accepted.
    * swap: a different Raw with the same weight (20) and the same
      result (7) but a different compile output (`onesRight 6`,
      right-associated) is not substituted: the session for a Raw
      carries exactly that Raw's own compile output. There is no
      code argument to swap through.
    * spawn uses the same acceptance predicate: a Raw child is
      re-inspected at the session cap, so an over-cap child Raw is
      refused at spawn exactly as at boot.
    * refusal reasons for the evidence-carrying entry are split:
      too-heavy Raw versus too-wide evidence on a fitting Raw.

    `ones21` / `weight_ones21` / `codeSmallCompiled` /
    `codeOnes6Compiled` / `art23` / `art1000` / `art20` /
    `parentSpawn` / `parentSpawnWeak` / `stSpawnBase` /
    `stSpawnBaseWeak` are copied from lane 2's
    `tests/SessionEntryPrototype.lean` (round 62, never edited
    there); this file copies, never edits. All pins are `decide`
    over concrete states (Lean 4.36.0). No verifier or
    trust-boundary change. No new axiom: `#print axioms` for the
    theorems below is `[propext, Classical.choice, Quot.sound]`
    (checked in this round; all three are in the gate allowlist).
    -/

open AxiomLang AxiomVM AxiomVM.Kernel

set_option maxRecDepth 10000

/-- The R21-3 term: a sum of `n + 1` ones (copied from lane 1's
    `tests/R21GateTable.lean`). -/
def ones21 : Nat → Raw
  | 0 => .litInt 1
  | n + 1 => .add (ones21 n) (.litInt 1)

theorem weight_ones21 : ∀ n, Raw.weight (ones21 n) = 3 * n + 2 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [ones21, Raw.weight, ih]; omega

/-- Right-associated sum of `n + 1` ones: the swap control. Same
    weight and same result as `ones21 n`, different compile output. -/
def onesRight : Nat → Raw
  | 0 => .litInt 1
  | n + 1 => .add (.litInt 1) (onesRight n)

theorem weight_onesRight : ∀ n, Raw.weight (onesRight n) = 3 * n + 2 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [onesRight, Raw.weight, ih]; omega

/-- Exact compile output of the gate-1000 inspection of `ones21 7`
    (copied from `tests/R21GateTable.lean`): interleaved push/add. -/
def codeSmallCompiled : List AxiomVM.Instr :=
  [AxiomVM.Instr.pushInt 1, AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add]

/-- Exact compile output of the gate-20 inspection of `ones21 6`
    (7 ones, 13 instructions): the same interleaved shape. -/
def codeOnes6Compiled : List AxiomVM.Instr :=
  [AxiomVM.Instr.pushInt 1, AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add]

-- Weight facts.
example : Raw.weight (ones21 7) = 23 := by rw [weight_ones21]
example : Raw.weight (ones21 6) = 20 := by rw [weight_ones21]
example : Raw.weight (onesRight 6) = 20 := by rw [weight_onesRight]

-- Both Raws evaluate to the same result (7).
example : runClosedWeighted 1000 .int (ones21 6) = some 7 := by decide
example : runClosedWeighted 1000 .int (onesRight 6) = some 7 := by decide

-- Both compile to 13 instructions (same length).
example : ((checkClosedWeighted 20 .int (ones21 6)).bind compile).map
    List.length = some 13 := by decide
example : ((checkClosedWeighted 20 .int (onesRight 6)).bind compile).map
    List.length = some 13 := by decide

-- ...but to different instruction lists.
example : (checkClosedWeighted 20 .int (onesRight 6)).map
    (fun e => compile e) ≠ some (some codeOnes6Compiled) := by decide
example : (checkClosedWeighted 20 .int (ones21 6)).map (fun e => compile e)
    = some (some codeOnes6Compiled) := by decide

/-! ## The acceptance test (astra seq422 §2), one entry

    cap 20 refuses the weight-23 Raw and admits the weight-20 Raw;
    cap 23 admits the same weight-23 Raw. -/

example : sessionBootRawAt 20 (ones21 7) = none := by decide
example : (sessionBootRawAt 20 (ones21 6)).isSome = true := by decide
example : (sessionBootRawAt 23 (ones21 7)).isSome = true := by decide
example : sessionBootRaw (ones21 7) = none := by decide
example : (sessionBootRaw (ones21 6)).isSome = true := by decide

/-- Refusal then legitimacy at the Raw entry, in that order. -/
theorem refuse_then_legitimate_runs_raw :
    sessionBootRawAt 20 (ones21 7) = none ∧
    (sessionBootRawAt 20 (ones21 6)).isSome = true := by
  exact ⟨by decide, by decide⟩

/-- The admitted Raw runs to 7 inside the session (quantum 2,
    16 ticks, budget 16; 13 instructions). -/
example : ((sessionRunRaw 2 16 16 (ones21 6)).map (fun p => p.1.finished))
    = some [(1, [.int 7])] := by decide

/-- The acceptance predicate agrees with the entry, at both caps. -/
example : acceptsAtCap 20 (ones21 7) = false := by decide
example : acceptsAtCap 20 (ones21 6) = true := by decide
example : acceptsAtCap 23 (ones21 7) = true := by decide
example : (sessionBootRawAt 20 (ones21 6)).isSome
    = acceptsAtCap 20 (ones21 6) := by decide

/-! ## The swap is refused structurally

    The pid-1 code of a session. -/

/-- The code of the first ready process of a session, if any. -/
def sessionCode (s : BootSession) : Option (List AxiomVM.Instr) :=
  (s.rs.st.ready.head?).map (fun p => p.code)

/-- The session for `ones21 6` carries exactly its own compile
    output. -/
example : ((sessionBootRawAt 20 (ones21 6)).map sessionCode)
    = some (some codeOnes6Compiled) := by decide

/-- The session for the swapped Raw (`onesRight 6`, same weight,
    same result, same code length) carries its own compile output,
    never `codeOnes6Compiled`: there is no code argument through
    which the other list could be substituted. -/
example : ((sessionBootRawAt 20 (onesRight 6)).map sessionCode)
    ≠ some (some codeOnes6Compiled) := by decide

/-! ## Refusal reasons (astra seq426 §1)

    The cap-23 and cap-1000 artifacts for `ones21 7`, and the
    legitimate cap-20 artifact for `ones21 6` (copied from round
    62). -/

/-- The cap-23 artifact for `ones21 7`. -/
def art23 : CheckedArtifact where
  raw := ones21 7
  weightBound := 23
  hweight := by decide
  code := codeSmallCompiled
  hcode := by decide

/-- The cap-1000 artifact for the same Raw and the same code. -/
def art1000 : CheckedArtifact where
  raw := ones21 7
  weightBound := 1000
  hweight := by decide
  code := codeSmallCompiled
  hcode := by decide

/-- The legitimate cap-20 artifact for `ones21 6`. -/
def art20 : CheckedArtifact where
  raw := ones21 6
  weightBound := 20
  hweight := by decide
  code := codeOnes6Compiled
  hcode := by decide

/-- A fitting Raw with too-wide evidence: `ones21 6` weighs 20,
    but the evidence was inspected at bound 23. -/
def art20wide : CheckedArtifact where
  raw := ones21 6
  weightBound := 23
  hweight := by decide
  code := codeOnes6Compiled
  hcode := by decide

/-- Over-cap evidence is refused as "the Raw is too heavy". -/
example : refusalReason art23 = some .tooHeavy := by decide
example : refusalReason art1000 = some .tooHeavy := by decide
example : sessionBoot art23 = none := by decide
example : sessionBoot art1000 = none := by decide

/-- Too-wide evidence on a fitting Raw is refused as "the
    evidence's bound is too wide" — the conservative refusal is
    maintained, and the Raw must be re-inspected through the Raw
    entry (which admits it: see the acceptance test above). -/
example : refusalReason art20wide = some .evidenceTooWide := by decide
example : sessionBoot art20wide = none := by decide

/-- A fitting Raw with fitting evidence has no refusal reason. -/
example : refusalReason art20 = none := by decide
example : (sessionBoot art20).isSome = true := by decide

/-! ## Spawn through a session from a Raw (astra seq426 §2)

    The session state holds a parent with `spawn` and the
    second-level delegate right; the child code arrives as the
    child's Raw, re-inspected at the session cap. -/

/-- Parent process in the session state: holds `spawn`, the
    first-level delegate `delegate (send 0)`, and the second-level
    delegate `delegate (delegate (send 0))` the #91 rule requires
    for spawning a child that carries `delegate (send 0)`. -/
def parentSpawn : Process :=
  { pid := 1, code := codeSmallCompiled, env := [], stack := [],
    caps := [Cap.spawn, Cap.delegate (Cap.send 0),
             Cap.delegate (Cap.delegate (Cap.send 0))],
    maxStack := 9 }

/-- Parent holding only the first-level delegate (no
    `delegate (delegate (send 0))`). -/
def parentSpawnWeak : Process :=
  { pid := 1, code := codeSmallCompiled, env := [], stack := [],
    caps := [Cap.spawn, Cap.delegate (Cap.send 0)],
    maxStack := 9 }

/-- Session base state for the spawn pins: the parent resident,
    limits matching `bootCfg`, room for one more process. -/
def stSpawnBase : KernelState :=
  { ready := [parentSpawn], finished := [], trapped := [], boxes := [],
    capacity := 1, maxChannels := 2,
    maxProcesses := 2, maxCode := 15, maxEnv := 0, maxStackLimit := 9,
    maxCaps := 3 }

def stSpawnBaseWeak : KernelState :=
  { stSpawnBase with ready := [parentSpawnWeak] }

/-- The full-rights parent spawns a child from the Raw `ones21 6`
    (weight 20, within the session cap). -/
example : ((bootSession stSpawnBase).map
    (fun s => (sessionSpawnRaw s parentSpawn (ones21 6) 2
      [Cap.delegate (Cap.send 0)]).isSome))
    = some true := by decide

/-- The weak parent (first-level delegate only) cannot spawn the
    same Raw child: the #91 rule refuses the whole request. -/
example : ((bootSession stSpawnBaseWeak).map
    (fun s => (sessionSpawnRaw s parentSpawnWeak (ones21 6) 2
      [Cap.delegate (Cap.send 0)]).isSome))
    = some false := by decide

/-- An over-cap child Raw is refused at spawn exactly as at boot:
    boot and spawn share the acceptance predicate. -/
example : ((bootSession stSpawnBase).map
    (fun s => (sessionSpawnRaw s parentSpawn (ones21 7) 2
      [Cap.delegate (Cap.send 0)]).isSome))
    = some false := by decide

/-- The spawned child's code is the compile output of the
    admitted Raw: the child pid appears in the ready list with
    `codeOnes6Compiled`. -/
example : ((bootSession stSpawnBase).bind
    (fun s => sessionSpawnRaw s parentSpawn (ones21 6) 2
      [Cap.delegate (Cap.send 0)])).map
    (fun st => (st.ready.find? (fun p => p.pid = 2)).map (fun p => p.code))
    = some (some codeOnes6Compiled) := by decide

/-! ## The comparison version (astra seq426 §2, lane 3 round 63 R63-3)

    The artifact spawn entry now requires the same cap comparison
    as boot: an over-cap artifact refused at boot is refused at
    spawn, and a within-cap artifact spawns. -/

/-- The over-cap artifacts are refused at spawn exactly as at boot. -/
example : ((bootSession stSpawnBase).map
    (fun s => (sessionSpawn s parentSpawn art23 2 []).isSome))
    = some false := by decide
example : ((bootSession stSpawnBase).map
    (fun s => (sessionSpawn s parentSpawn art1000 2 []).isSome))
    = some false := by decide

/-- The within-cap artifact still spawns. -/
example : ((bootSession stSpawnBase).map
    (fun s => (sessionSpawn s parentSpawn art20 2 []).isSome))
    = some true := by decide

#print axioms sessionBootRawAt_none_of_tooHeavy
#print axioms sessionBootRawAt_some_of_accepted
#print axioms sessionBootRawAt_isSome_iff_accepts
#print axioms sessionSpawnRaw_some_of_accepted
#print axioms sessionSpawnRaw_child_within_cap
#print axioms sessionBoot_none_of_tooHeavy
#print axioms sessionBoot_none_of_evidenceTooWide
#print axioms refusalReason_some_of_boot_none
#print axioms refuse_then_legitimate_runs_raw

/-! ## The single-receiver acceptance test (astra t11 seq434)

    One receiver, four requests in order, fixed cap 20, fixed
    quantum 2 (ticks 16, budget 16). The receiver is a single
    definition: the fixed-cap product entry `sessionBootRaw`
    (cap `sessionCap`) with the fixed quantum; the cap and the
    quantum are never request arguments. Each request boots a
    fresh `BootSession` through that same entry — the VM state is
    renewed per request, and that boundary is recorded here, not
    hidden: a single persistent receiver process that survives a
    refusal and takes the next request is NOT modelled (it needs
    the M3 receiver loop / IPC; out of scope for this round).

    | ID | input | expected |
    | A | `ones21 6` (weight 20, 13 instrs) | accept, 7 |
    | B | `.litBool true` (weight 1, bool where int expected) | type refusal, 0 executions |
    | C | `ones21 7` (weight 23, 15 instrs) | weight refusal, 0 executions |
    | D | `(1+2)+(3+4)` (weight 17, 7 instrs) | accept, 10 |

    Refusal reasons are not inferred from `none` alone: the
    weight refusal is checked independently by `Raw.weight`
    against the cap, and the type refusal by the independent
    contrast that the same Raw is accepted at `.bool` while the
    `.int` gate refuses it. D is also compared against its
    standalone host-side run (`runClosedWeighted`). A refused
    request builds no session, so no execution starts: the
    execution count for B and C is 0 by construction, and the
    entry returning `none` is pinned for both.

    Reachability (astra seq434): the product receiver is
    `sessionBootRaw`, definitionally `sessionBootRawAt
    sessionCap` — the cap-argument entry is reachable only
    through the fixed cap, and only in tests is it called with
    another cap (the cap-23 contrast). The old entries
    (`sessionBoot`, `runClosedWeighted`, the bare `tick` path)
    still exist in the module; deleting them is pending (Ren
    seq421: deletion after compatibility tests, separate
    commit). Direction (a) — the Raw entry as the only public
    path — is not enforced here. -/

/-- Request D: dot seq424's balanced sum. -/
def balancedRaw : Raw :=
  .add (.add (.litInt 1) (.litInt 2)) (.add (.litInt 3) (.litInt 4))

/-- Request B: a bool where the entry expects an int. -/
def boolRaw : Raw := .litBool true

/-- One request's verdict at the single receiver: a refusal
    carries its reason, an acceptance carries the finished list
    and the consumed instruction count (`runBudget`'s second
    component). Refusal reasons (lane 3 round 64, R64-2): a Raw
    can be refused because it is too heavy, because it is
    ill-typed at the entry's expected type `.int`, or because it
    is well-typed but uncompilable (`.lam` / `.app` / `.repeat`
    have no compile output). The third reason was missing in
    round 64, so well-typed uncompilable Raws were mislabelled
    as type refusals; it is distinguished here. -/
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
    the gate, not inferred from `none` alone: ill-typed at
    `.int` is a type refusal, well-typed but uncompilable is a
    separate refusal. The last arm (gate and compile both
    succeed, yet the entry refuses) is dead by
    `sessionBootRawAt_some_of_accepted` — proved as
    `receive_accepted_of_compilable` below — and is only a
    total-function placeholder. -/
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

/-- The four requests, in order, each with its id. -/
def acceptanceRequests : List (Nat × Raw) :=
  [(0, ones21 6), (1, boolRaw), (2, ones21 7), (3, balancedRaw)]

/-- The whole acceptance run: one receiver, four requests, one
    ordered list of (id, verdict) pairs. The full-column match
    (astra seq434: ID-inclusive whole-sequence comparison) is
    pinned in `acceptanceRun_expected` below. -/
def acceptanceRun : List (Nat × ReceiverVerdict) :=
  acceptanceRequests.map fun (id, raw) => (id, receive raw)

-- Weight facts for B and D.
example : Raw.weight boolRaw = 1 := by decide
example : Raw.weight balancedRaw = 17 := by decide
example : runClosedWeighted 1000 .int balancedRaw = some 10 := by decide

-- B is well-formed as a bool: the refusal is type, not weight or syntax.
example : (checkClosedWeighted 20 .bool boolRaw).isSome = true := by decide
example : checkClosedWeighted 20 .int boolRaw = none := by decide
example : sessionBootRaw boolRaw = none := by decide

-- C is well-typed at a wider cap: the refusal is weight, not type.
example : (checkClosedWeighted 23 .int (ones21 7)).isSome = true := by decide
example : checkClosedWeighted 20 .int (ones21 7) = none := by decide

-- The product receiver is the fixed-cap entry: no cap argument
-- reaches it from a request.
example : ∀ raw, sessionBootRaw raw = sessionBootRawAt sessionCap raw :=
  fun _ => rfl

-- Per-request verdicts.
example : receive (ones21 6) = .accepted [(1, [.int 7])] 13 := by decide
example : receive boolRaw = .refusedType := by decide
example : receive (ones21 7) = .refusedWeight := by decide
example : receive balancedRaw = .accepted [(1, [.int 10])] 7 := by decide

/-! ## The third refusal reason (lane 3 round 64, R64-2)

    The identity applied to 1: well-typed at `.int`, weight 8,
    evaluates to 1 — but `compile` returns `none` for `.app` /
    `.lam`, so the product entry refuses it. Round 64 labelled
    this `.refusedType`; the label was wrong. It is now
    `.refusedUncompilable`, and the theorem below says no
    well-typed, compilable Raw is ever refused at all. -/

/-- The R64-2 witness (copied from lane 3's
    `tests/adversarial/SameReceiverRefusalAttack.lean`). -/
def appRaw : Raw := .app (.lam .int (.litInt 1)) (.litInt 2)

example : Raw.weight appRaw = 8 := by decide
example : (checkClosedWeighted 20 .int appRaw).isSome = true := by decide
example : runClosedWeighted 20 .int appRaw = some 1 := by decide
example : ((checkClosedWeighted 20 .int appRaw).bind compile).isSome
    = false := by decide
example : sessionBootRaw appRaw = none := by decide
example : receive appRaw = .refusedUncompilable := by decide

/-- A well-typed, compilable Raw is never refused: the gate's
    success bounds its weight by the cap, and the accepted
    entry then admits it, so `receive` returns an acceptance.
    In particular no such Raw can be mislabelled as a type (or
    any other) refusal. The dead arm of `receive` never fires. -/
theorem receive_accepted_of_compilable {raw : Raw} {e : Expr [] .int}
    {code : List AxiomVM.Instr}
    (h1 : checkClosedWeighted sessionCap .int raw = some e)
    (h2 : compile e = some code) :
    ∃ f u, receive raw = .accepted f u := by
  have hw : raw.weight ≤ sessionCap := by
    unfold checkClosedWeighted at h1
    by_cases hle : raw.weight ≤ sessionCap
    · exact hle
    · rw [ite_eq_right hle] at h1
      simp at h1
  have hboot : sessionBootRaw raw
      = bootSession (artifactState code) := by
    simp [sessionBootRaw, sessionBootRawAt, h1, h2]
  have hsome : (bootSession (artifactState code)).isSome = true :=
    bootSession_some_of_check (artifactState_restoreCheck code)
  obtain ⟨s, hs⟩ : ∃ s, bootSession (artifactState code) = some s := by
    cases hb : bootSession (artifactState code) with
    | none => simp [hb] at hsome
    | some s => exact ⟨s, rfl⟩
  refine ⟨(runBootSession 2 16 16 s).1.finished,
          (runBootSession 2 16 16 s).2, ?_⟩
  unfold receive
  rw [ite_eq_right (Nat.not_lt.mpr hw), hboot, hs]

#print axioms receive_accepted_of_compilable

/-- The full acceptance run, ID-inclusive whole-sequence match:
    A accepts to 7, B is refused by type, C is refused by
    weight, D accepts to 10 — in that order, through the one
    receiver. -/
theorem acceptanceRun_expected : acceptanceRun =
    [(0, .accepted [(1, [.int 7])] 13),
     (1, .refusedType),
     (2, .refusedWeight),
     (3, .accepted [(1, [.int 10])] 7)] := by decide

#print axioms acceptanceRun_expected

namespace MultiLimbComparison

/-- Discarding all but the low word aliases these operands for every suffix. -/
theorem lowWordAlias (n : Nat) :
    (2^64 + n) % 2^64 = (2^65 + n) % 2^64 ∧
    2^64 + n < 2^65 + n := by
  omega

/-- Stack top is the right operand. Equal low words must not hide a
    difference, and increasing the magnitude reverses negative order. -/
theorem highWordSteps :
    AxiomVM.step 2 [] .eqNat [.nat (2^65), .nat (2^64)] = .ok [.bool false] ∧
    AxiomVM.step 2 [] .eqNat [.nat (2^64), .nat (2^64)] = .ok [.bool true] ∧
    AxiomVM.step 2 [] .lt [.int (-(2^64)), .int (-(2^65))] = .ok [.bool true] ∧
    AxiomVM.step 2 [] .lt [.int (-(2^65)), .int (-(2^64))] = .ok [.bool false] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A negative literal with a small low magnitude word still exceeds
    the receiver's cap. Check completion and fuel on the matching control. -/
theorem negativeAdmission :
    (sessionRunRaw 2 16 16 (.litInt (-(2^130 + 19)))).isSome = false ∧
    (sessionRunRaw 2 16 16 (.litInt (-19))).map (fun p => (p.1.finished, p.2)) =
      some ([(1, [.int (-19)])], 1) := by decide

end MultiLimbComparison
#print axioms MultiLimbComparison.lowWordAlias
#print axioms MultiLimbComparison.highWordSteps
#print axioms MultiLimbComparison.negativeAdmission
