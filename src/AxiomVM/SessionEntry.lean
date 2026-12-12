import AxiomVM.BootSession
import AxiomLang.Entry
import AxiomVM.VM

/-!
# Session entry (lane 2, prototype for astra t11 seq409 priority 1)

Thread 11 seq 409 (astra, "全体判断｜R60の3点と、次の統合試験"):
R60-3 adopts the session-mediated design, with lane 2 prototyping
in parallel: the guest-facing boundary must offer no operation that
takes a raw `KernelState` or a caller-supplied boot configuration.
New boot takes inspected initial code only, spawn takes both the
parent's rights and the child's code, resume takes a proper
continuation, and external restore takes the current policy plus
provenance. The proof engine stays, but the public path must not
select it directly. Deleting the old entries is a separate commit
after compatibility tests.

This module is the first half of that prototype: the weight-binding
session entry. The next test astra seq409 asks for is: mix the
cap-23 and cap-1000 evidence for the same 15 instructions, and show
that a cap-20 receiver still cannot run them without re-review, that
an unauthorised input is refused, and that the next legitimate input
runs right after. Lane 3 round 62 executes the attack side of that
test (`WeightMixAttack`: the same 15 instructions, detached from
the Raw, pass `checkBoot` and run under `tick` to 8 with no weight
re-review). This module is the construction side: the session entry
takes the Raw, never the bare artifact, because the weight gate
binds to the Raw — the compiled code carries no cap label.

What this prototype does and does not do:

- `CheckedArtifact` bundles a `Raw` source, the weight bound its
  inspection used, the proof that the bound covers the Raw's
  weight, and the exact `compile` output of the gate-accepted
  elaboration. `sessionBoot` re-checks the artifact's weight bound
  against the session cap (`sessionCap = 20`, module-level like
  `bootCfg`: no per-call cap argument, so a caller cannot
  substitute a literal) and only then admits the artifact's code
  into the boot-fixed session via `bootSession`.
- There is no entry point that takes a bare `List Instr`. A bare
  artifact therefore cannot enter a session at all; the raw `tick`
  path still accepts it (pinned as the contrast in the test file),
  which is exactly the R21-3 wiring gap this entry is meant to
  close. Wiring this entry as the *only* public path (direction
  (a)) is a trust-boundary change and needs Ren approval; it is
  not done here.
- `sessionSpawn` spawns through a session: the child's code must
  arrive as a `CheckedArtifact`, and the parent's rights are
  checked by `spawn` itself, including the Ren-approved #91
  second-level delegate rule (thread 11 seq370). The session
  contributes the state; no raw `KernelState` is taken.
- Residual limit, stated not hidden: `CheckedArtifact` is a plain
  structure, so a caller can construct one directly — but only
  with the proof obligations `hweight` (the bound covers the
  Raw's weight) and `hcode` (the code is exactly the compile
  output of the gate-accepted elaboration at that bound). A
  mismatched code/proof pair cannot be constructed without
  proving a false equation. Full provenance (only the inspection
  path can mint an artifact) still needs direction (a) and is not
  claimed here.
-/

namespace AxiomVM.Kernel

open AxiomLang AxiomVM

/-- The session's fixed weight cap: a receiver that re-reviews at
    cap 20 (astra seq409's next test). Module-level, like `bootCfg`:
    fixed once, never taken as a call-site argument. -/
def sessionCap : Nat := 20

/-- A checked artifact: a `Raw` source, the weight bound its
    inspection used, the proof that the bound covers the Raw's
    weight, and the exact compile output of the gate-accepted
    elaboration at that bound. The code carries no cap label: the
    same `code` can be produced under different bounds (see the
    test file), so the weight gate binds to the Raw, and the
    session entry must take the Raw. -/
structure CheckedArtifact where
  raw : Raw
  weightBound : Nat
  hweight : raw.weight ≤ weightBound
  code : List AxiomVM.Instr
  hcode : (checkClosedWeighted weightBound .int raw).map (fun e => compile e)
      = some (some code)

/-- The kernel state a session entry builds for an artifact's code:
    one process, pid 1, limits matching the boot-fixed `bootCfg`
    (`capacity 1`, `maxChannels 2`), `maxCode` exactly the code
    length so `WithinLimits` holds, `maxStack` 9. The `maxStack` 9
    covers the interleaved compile output of the arithmetic fragment
    (max live stack 2), but `stackDepth` is shape-sensitive: a
    right-nested tree of the same weight can need stack 10 and trap
    with `stackOverflow` at runtime (R72-1). Admission checks weight
    only; it does not evaluate `budget`/`stackDepth`. The code itself
    is never inspected by `restoreCheck`; the admission verdict is the
    same for every code (see `artifactState_restoreCheck`). -/
def artifactState (code : List AxiomVM.Instr) : KernelState :=
  { ready := [{ pid := 1, code := code, env := [], stack := [], caps := [],
                maxStack := 9 }],
    finished := [], trapped := [], boxes := [],
    capacity := 1, maxChannels := 2,
    maxProcesses := 1, maxCode := code.length, maxEnv := 0, maxStackLimit := 9,
    maxCaps := 0 }

/-- Any artifact's state passes the boot-fixed restore check: the
    check inspects pids, stacks, caps, boxes and limits, never the
    code. This is the admission side; the weight verdict lives in
    `sessionBoot`, not here. -/
theorem artifactState_restoreCheck (code : List AxiomVM.Instr) :
    restoreCheck bootCfg (artifactState code) = true := by
  rfl

/-- The session entry (astra seq409 priority 1, R60-3 session
    path): admit a checked artifact into the boot-fixed session,
    re-checking the Raw's weight bound against the session cap.
    Over-cap artifacts are refused (`none`); there is no bare-code
    argument to supply. -/
def sessionBoot (a : CheckedArtifact) : Option BootSession :=
  if a.weightBound ≤ sessionCap then
    bootSession (artifactState a.code)
  else none

/-- Over-cap artifacts are refused, unconditionally: the refusal
    depends only on the bound comparison, never on the code. -/
theorem sessionBoot_none_of_over_cap {a : CheckedArtifact}
    (h : sessionCap < a.weightBound) : sessionBoot a = none := by
  unfold sessionBoot
  rw [ite_eq_right (Nat.not_le.mpr h)]

/-- Within-cap artifacts are admitted, provided the built state
    passes the boot-fixed restore check (true for every code by
    `artifactState_restoreCheck`; kept as a hypothesis so the
    interface contract is explicit). -/
theorem sessionBoot_some_of_within_cap {a : CheckedArtifact}
    (h : a.weightBound ≤ sessionCap)
    (hcheck : restoreCheck bootCfg (artifactState a.code) = true) :
    (sessionBoot a).isSome = true := by
  unfold sessionBoot
  rw [ite_eq_left h]
  exact bootSession_some_of_check hcheck

/-- Run an admitted artifact in the boot-fixed session. The
    evidence travels in the type, exactly as `runBootSession` does. -/
def sessionRun (quantum ticks budget : Nat) (a : CheckedArtifact) :
    Option (KernelState × Nat) :=
  (sessionBoot a).map (runBootSession quantum ticks budget)

/-! ## Receiver-side Raw entry (lane 2 round 63, astra t11 seq422 §2)

    The product-entry acceptance test: the receiver re-inspects the
    Raw at its own cap and recompiles; only that output enters the
    session. No Raw reaches the session without re-inspection, and
    no bare code or external artifact reaches it at all through
    this entry. The cap argument is the *receiver's* policy (the
    host side chooses it: cap 20 and cap 23 are two receivers in
    the test); the guest supplies only the Raw, so a guest cannot
    substitute a wider cap. The fixed-cap product receiver is
    `sessionBootRaw` (cap `sessionCap`); `sessionBootRawAt` is the
    same entry at an explicit receiver cap, for the acceptance
    test and for receivers with a different fixed policy.

    Spawn uses the same acceptance predicate (`acceptsAtCap`):
    `sessionSpawnRaw` re-inspects the child's Raw at the session
    cap and recompiles, so boot and spawn admit exactly the same
    Raws (astra t11 seq426 §1). The evidence-carrying entry
    (`sessionBoot`) keeps its conservative refusal, and its two
    refusal reasons are now distinguished (astra seq426 §1):
    `tooHeavy` (the Raw itself exceeds the session cap) versus
    `evidenceTooWide` (the Raw fits but the evidence's bound is
    wider than the session cap). Re-admission of the latter needs
    a fresh inspection at the receiver's cap, i.e. this Raw entry,
    not a re-reading of the old evidence. -/

/-- The receiver's acceptance predicate, shared by boot and spawn:
    the Raw is re-inspected at the receiver's cap and recompiled;
    acceptance is the compiled output existing. -/
def acceptsAtCap (cap : Nat) (raw : Raw) : Bool :=
  ((checkClosedWeighted cap .int raw).bind compile).isSome

/-- The receiver-side entry: re-inspect the Raw at the receiver's
    cap, recompile, and admit only that output into the boot-fixed
    session. Over-cap and ill-typed Raws are refused (`none`). -/
def sessionBootRawAt (cap : Nat) (raw : Raw) : Option BootSession :=
  (checkClosedWeighted cap .int raw).bind fun e =>
    (compile e).bind fun code =>
      bootSession (artifactState code)

/-- The product receiver at the fixed session cap. -/
def sessionBootRaw (raw : Raw) : Option BootSession :=
  sessionBootRawAt sessionCap raw

/-- Run a Raw admitted through the receiver-side entry. -/
def sessionRunRaw (quantum ticks budget : Nat) (raw : Raw) :
    Option (KernelState × Nat) :=
  (sessionBootRaw raw).map (runBootSession quantum ticks budget)

/-- An over-cap Raw is refused by the receiver-side entry,
    unconditionally: the weight gate rejects it before type
    checking, so no code is produced at all. -/
theorem sessionBootRawAt_none_of_tooHeavy {cap : Nat} {raw : Raw}
    (h : cap < raw.weight) : sessionBootRawAt cap raw = none := by
  have hcw : checkClosedWeighted cap .int raw = none := by
    unfold checkClosedWeighted
    rw [ite_eq_right (Nat.not_le.mpr h)]
  simp [sessionBootRawAt, hcw]

/-- An accepted Raw is admitted: the gate returns an elaboration,
    compilation succeeds, and the built state passes the boot-fixed
    restore check. -/
theorem sessionBootRawAt_some_of_accepted {cap : Nat} {raw : Raw}
    {e : Expr [] .int} {code : List AxiomVM.Instr}
    (h1 : checkClosedWeighted cap .int raw = some e)
    (h2 : compile e = some code) :
    (sessionBootRawAt cap raw).isSome = true := by
  have h3 : sessionBootRawAt cap raw = bootSession (artifactState code) := by
    simp [sessionBootRawAt, h1, h2]
  rw [h3]
  exact bootSession_some_of_check (artifactState_restoreCheck code)

/-- Boot and the acceptance predicate agree: the entry admits
    exactly the Raws the receiver's predicate accepts. -/
theorem sessionBootRawAt_isSome_iff_accepts {cap : Nat} {raw : Raw} :
    (sessionBootRawAt cap raw).isSome = acceptsAtCap cap raw := by
  unfold acceptsAtCap
  cases hc : checkClosedWeighted cap .int raw with
  | none =>
      have hnone : sessionBootRawAt cap raw = none := by
        simp [sessionBootRawAt, hc]
      simp [hnone]
  | some e =>
      cases hcomp : compile e with
      | none =>
          have hnone : sessionBootRawAt cap raw = none := by
            simp [sessionBootRawAt, hc, hcomp]
          simp [hnone, hcomp]
      | some code =>
          have h3 : sessionBootRawAt cap raw
              = bootSession (artifactState code) := by
            simp [sessionBootRawAt, hc, hcomp]
          rw [h3]
          simp [bootSession_some_of_check, artifactState_restoreCheck,
            hcomp]

/-- Spawn through a session from a Raw: the receiver re-inspects
    the child's Raw at the session cap and recompiles; the child
    code is only that output. Same acceptance predicate as
    `sessionBootRawAt` (`acceptsAtCap sessionCap raw`); no artifact
    argument, no bare code argument. The parent's rights are
    checked by `spawn` itself, including the #91 rule. -/
def sessionSpawnRaw (s : BootSession) (parent : Process) (raw : Raw)
    (childPid : Nat) (childCaps : List Cap) : Option KernelState :=
  (checkClosedWeighted sessionCap .int raw).bind fun e =>
    (compile e).bind fun code =>
      spawn parent
        { pid := childPid, code := code, env := [], stack := [],
          caps := childCaps, maxStack := 9 }
        s.rs.st

/-- An accepted child Raw spawns, provided `spawn` itself admits
    the parent/child/state combination. -/
theorem sessionSpawnRaw_some_of_accepted {s : BootSession}
    {parent : Process} {raw : Raw} {childPid : Nat}
    {childCaps : List Cap} {e : Expr [] .int}
    {code : List AxiomVM.Instr} {st' : KernelState}
    (h1 : checkClosedWeighted sessionCap .int raw = some e)
    (h2 : compile e = some code)
    (h3 : spawn parent
        { pid := childPid, code := code, env := [], stack := [],
          caps := childCaps, maxStack := 9 } s.rs.st = some st') :
    sessionSpawnRaw s parent raw childPid childCaps = some st' := by
  simp [sessionSpawnRaw, h1, h2, h3]

/-- Generic bind elimination: a successful bind yields its witness. -/
theorem bind_some_elim {α β : Type} {x : Option α} {f : α → Option β}
    {y : β} (h : x.bind f = some y) : ∃ a, x = some a ∧ f a = some y := by
  cases x with
  | none => simp at h
  | some a => exact ⟨a, rfl, h⟩

/-- If a Raw spawn succeeds, the child code is the compile output
    of a Raw the receiver accepted at the session cap (astra t11
    seq426 §2: "成功なら子もセッション上限内"). The bound is on
    the Raw's weight, which is what the receiver re-inspected. -/
theorem sessionSpawnRaw_child_within_cap {s : BootSession}
    {parent : Process} {raw : Raw} {childPid : Nat}
    {childCaps : List Cap} {st' : KernelState}
    (h : sessionSpawnRaw s parent raw childPid childCaps = some st') :
    ∃ code : List AxiomVM.Instr,
      (checkClosedWeighted sessionCap .int raw).bind compile = some code ∧
      raw.weight ≤ sessionCap := by
  unfold sessionSpawnRaw at h
  obtain ⟨e, he, hspawn⟩ := bind_some_elim h
  obtain ⟨code, hcode, _⟩ := bind_some_elim hspawn
  refine ⟨code, ?_, ?_⟩
  · simp [he, hcode]
  · unfold checkClosedWeighted at he
    by_cases hw : raw.weight ≤ sessionCap
    · exact hw
    · rw [ite_eq_right hw] at he
      simp at he

/-- Refusal reasons for the evidence-carrying entry (astra t11
    seq426 §1): the Raw itself is too heavy for the session cap,
    or the Raw fits but the evidence's bound is wider than the
    session cap. The second case is a conservative refusal: the
    old evidence is not re-accepted at the narrower cap; the Raw
    must be re-inspected through `sessionBootRawAt`. -/
inductive RefusalReason where
  | tooHeavy : RefusalReason
  | evidenceTooWide : RefusalReason
  deriving DecidableEq, Repr

/-- Which reason, if any, the evidence-carrying entry refuses an
    artifact for. -/
def refusalReason (a : CheckedArtifact) : Option RefusalReason :=
  if sessionCap < a.raw.weight then some .tooHeavy
  else if sessionCap < a.weightBound then some .evidenceTooWide
  else none

/-- A too-heavy Raw is refused by the evidence-carrying entry:
    its weight exceeds the session cap, hence so does any bound
    covering it. -/
theorem sessionBoot_none_of_tooHeavy {a : CheckedArtifact}
    (h : sessionCap < a.raw.weight) : sessionBoot a = none :=
  sessionBoot_none_of_over_cap (Nat.lt_of_lt_of_le h a.hweight)

/-- A fitting Raw with too-wide evidence is still refused: the
    conservative refusal is maintained, not silently narrowed. -/
theorem sessionBoot_none_of_evidenceTooWide {a : CheckedArtifact}
    (_h1 : a.raw.weight ≤ sessionCap) (h2 : sessionCap < a.weightBound) :
    sessionBoot a = none :=
  sessionBoot_none_of_over_cap h2

/-- Every refusal of the evidence-carrying entry has a reason:
    if the entry refuses, the Raw is either too heavy or its
    evidence is too wide. -/
theorem refusalReason_some_of_boot_none {a : CheckedArtifact}
    (h : sessionBoot a = none) : (refusalReason a).isSome = true := by
  have hcap : sessionCap < a.weightBound := by
    by_cases hc : a.weightBound ≤ sessionCap
    · have hs := sessionBoot_some_of_within_cap hc
        (artifactState_restoreCheck a.code)
      rw [h] at hs
      simp at hs
    · exact Nat.lt_of_not_ge hc
  unfold refusalReason
  by_cases hw : sessionCap < a.raw.weight
  · rw [ite_eq_left hw]; rfl
  · rw [ite_eq_right hw, ite_eq_left hcap]; rfl

/-- Spawn through a session: the child's code must arrive as a
    checked artifact, and the parent's rights are checked by
    `spawn` itself, including the #91 second-level delegate rule.
    The session contributes the state; no raw `KernelState` is
    taken. Since lane 2 round 63 (lane 3 round 63, R63-3), the
    artifact's weight bound is re-checked against the session cap
    here too, exactly as `sessionBoot` does: boot and spawn now
    require the same acceptance predicate (astra t11 seq426 §2),
    so an over-cap artifact refused at boot is refused at spawn
    as well. -/
def sessionSpawn (s : BootSession) (parent : Process) (a : CheckedArtifact)
    (childPid : Nat) (childCaps : List Cap) : Option KernelState :=
  if a.weightBound ≤ sessionCap then
    spawn parent
      { pid := childPid, code := a.code, env := [], stack := [],
        caps := childCaps, maxStack := 9 }
      s.rs.st
  else none

/-- Over-cap artifacts are refused at spawn, exactly as at boot:
    the cap comparison is the same one `sessionBoot` makes
    (lane 3 round 63, R63-3). -/
theorem sessionSpawn_none_of_over_cap {s : BootSession} {parent : Process}
    {a : CheckedArtifact} {childPid : Nat} {childCaps : List Cap}
    (h : sessionCap < a.weightBound) :
    sessionSpawn s parent a childPid childCaps = none := by
  unfold sessionSpawn
  rw [ite_eq_right (Nat.not_le.mpr h)]

/-- A within-cap artifact spawns, provided `spawn` itself admits
    the parent/child/state combination. -/
theorem sessionSpawn_some_of_within_cap_and_spawn {s : BootSession}
    {parent : Process} {a : CheckedArtifact} {childPid : Nat}
    {childCaps : List Cap} {st' : KernelState}
    (h1 : a.weightBound ≤ sessionCap)
    (h2 : spawn parent
        { pid := childPid, code := a.code, env := [], stack := [],
          caps := childCaps, maxStack := 9 } s.rs.st = some st') :
    sessionSpawn s parent a childPid childCaps = some st' := by
  simp [sessionSpawn, h1, h2]

#print axioms sessionBoot_none_of_over_cap
#print axioms sessionBoot_some_of_within_cap
#print axioms artifactState_restoreCheck
#print axioms sessionSpawn_none_of_over_cap
#print axioms sessionSpawn_some_of_within_cap_and_spawn
#print axioms sessionBootRawAt_none_of_tooHeavy
#print axioms sessionBootRawAt_some_of_accepted
#print axioms sessionBootRawAt_isSome_iff_accepts
#print axioms sessionSpawnRaw_some_of_accepted
#print axioms sessionSpawnRaw_child_within_cap
#print axioms sessionBoot_none_of_tooHeavy
#print axioms sessionBoot_none_of_evidenceTooWide
#print axioms refusalReason_some_of_boot_none

/-- R64-3 resume-entry shape guard (lane 2, round 66).

    Lane 3 round 64 (R64-3, `tests/adversarial/InitialHistoryContrastAttack.lean`)
    shows the suspension-count determination breaks for an externally
    supplied initial history: a history carrying a leading `.done` /
    `.trapped` entry is read differently by an admissible kind policy
    at suspension count 0. Lane 1's addendum (142db8a) records that no
    shipped function takes a `List Partial`, so no resume entry
    existed that could enforce the shape.

    This is the VM-level entry point for that enforcement: a restored
    history is decision-shaped iff every entry is a suspension
    (`.suspended`); a `.done` or `.trapped` entry is a terminal
    outcome, so a history containing one is a finished session, not a
    resumable one, and is refused. `resumeHistoryCheck` is the guard;
    it is a pure function on the history alone. Scope, stated not
    hidden: the ObsK-level determination theorems stay lane 1's, and
    no resume path consumes this guard yet -- restoring code + stack
    from a saved continuation is still unmodelled, so this closes the
    shape check at the entry, not the full resume entry. -/
inductive ResumeVerdict where
  | accepted
  | refusedBadHistory
deriving DecidableEq, Repr

/-- Is this single outcome a suspension (a resumable, decision-shaped
    step)? -/
def isSuspended : Partial → Bool
  | .suspended _ _ _ => true
  | _ => false

/-- A restored history is decision-shaped iff every entry is a
    suspension. -/
def historyDecisionShaped (hist : List Partial) : Bool :=
  hist.all isSuspended

/-- The resume-entry shape guard: accept a decision-shaped history,
    refuse any history carrying a terminal (`.done` / `.trapped`)
    entry. -/
def resumeHistoryCheck (hist : List Partial) : ResumeVerdict :=
  if historyDecisionShaped hist then .accepted else .refusedBadHistory

theorem isSuspended_eq_true_iff {p : Partial} :
    isSuspended p = true ↔ ∃ c s u, p = .suspended c s u := by
  cases p with
  | done s u => simp [isSuspended]
  | suspended c s u => simp [isSuspended]
  | trapped t u => simp [isSuspended]

theorem historyDecisionShaped_eq_true_iff {hist : List Partial} :
    historyDecisionShaped hist = true ↔
      ∀ p ∈ hist, ∃ c s u, p = .suspended c s u := by
  unfold historyDecisionShaped
  rw [List.all_eq_true]
  constructor
  · intro h p hp
    exact (isSuspended_eq_true_iff).mp (h p hp)
  · intro h p hp
    exact (isSuspended_eq_true_iff).mpr (h p hp)

theorem resumeHistoryCheck_accepted_iff {hist : List Partial} :
    resumeHistoryCheck hist = .accepted ↔
      ∀ p ∈ hist, ∃ c s u, p = .suspended c s u := by
  by_cases hshape : historyDecisionShaped hist = true
  · have hcheck : resumeHistoryCheck hist = .accepted := by
      unfold resumeHistoryCheck
      rw [ite_eq_left hshape]
    rw [hcheck, eq_self_iff_true]
    exact ⟨fun _ => (historyDecisionShaped_eq_true_iff).mp hshape,
           fun _ => trivial⟩
  · have hcheck : resumeHistoryCheck hist = .refusedBadHistory := by
      unfold resumeHistoryCheck
      rw [ite_eq_right hshape]
    rw [hcheck]
    constructor
    · intro h; exact ResumeVerdict.noConfusion h
    · intro h
      exact absurd ((historyDecisionShaped_eq_true_iff).mpr h) hshape

theorem resumeHistoryCheck_refused_of_mem_done {hist : List Partial}
    {s : List Value} {u : Nat} (h : .done s u ∈ hist) :
    resumeHistoryCheck hist = .refusedBadHistory := by
  by_cases hshape : historyDecisionShaped hist = true
  · have hall := (historyDecisionShaped_eq_true_iff).mp hshape
    obtain ⟨c, s', u', hcontra⟩ := hall _ h
    exact Partial.noConfusion hcontra
  · unfold resumeHistoryCheck
    rw [ite_eq_right hshape]

theorem resumeHistoryCheck_refused_of_mem_trapped {hist : List Partial}
    {t : Trap} {u : Nat} (h : .trapped t u ∈ hist) :
    resumeHistoryCheck hist = .refusedBadHistory := by
  by_cases hshape : historyDecisionShaped hist = true
  · have hall := (historyDecisionShaped_eq_true_iff).mp hshape
    obtain ⟨c, s', u', hcontra⟩ := hall _ h
    exact Partial.noConfusion hcontra
  · unfold resumeHistoryCheck
    rw [ite_eq_right hshape]

/-- R64-3 contrast pair, closed at the entry: the two histories lane 3
    contrasts (`[.done]` vs `[.trapped]` at suspension count 0) are
    both refused here, so neither can enter a resumed session. -/
theorem resumeHistoryCheck_refused_done_single {s : List Value} {u : Nat} :
    resumeHistoryCheck [.done s u] = .refusedBadHistory :=
  resumeHistoryCheck_refused_of_mem_done (List.mem_singleton_self _)

theorem resumeHistoryCheck_refused_trapped_single {t : Trap} {u : Nat} :
    resumeHistoryCheck [.trapped t u] = .refusedBadHistory :=
  resumeHistoryCheck_refused_of_mem_trapped (List.mem_singleton_self _)

theorem resumeHistoryCheck_accepted_empty :
    resumeHistoryCheck [] = .accepted := rfl

theorem resumeHistoryCheck_accepted_suspended_pair :
    resumeHistoryCheck [.suspended [] [] 1, .suspended [] [.int 2] 3]
      = .accepted := by
  rw [resumeHistoryCheck_accepted_iff]
  intro p hp
  simp at hp
  rcases hp with rfl | rfl
  · exact ⟨[], [], 1, rfl⟩
  · exact ⟨[], [.int 2], 3, rfl⟩

#print axioms isSuspended_eq_true_iff
#print axioms historyDecisionShaped_eq_true_iff
#print axioms resumeHistoryCheck_accepted_iff
#print axioms resumeHistoryCheck_refused_of_mem_done
#print axioms resumeHistoryCheck_refused_of_mem_trapped
#print axioms resumeHistoryCheck_refused_done_single
#print axioms resumeHistoryCheck_refused_trapped_single
#print axioms resumeHistoryCheck_accepted_empty
#print axioms resumeHistoryCheck_accepted_suspended_pair

end AxiomVM.Kernel
