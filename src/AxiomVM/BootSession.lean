import AxiomVM.Restore

/-!
# Boot-fixed session (lane 2, prototype for Ren decision seq370 #6)

Thread 11 seq 370 (Ren, 2026-12-13 00:48 JST): astra seq365 #6 is
adopted conditionally — prototype a session that cannot be supplied
with `bootCfg` per call.  The previous prototype,
`runRestoredSession` (`Restore.lean:209`), fixes the acceptance
condition `rs.cfg = bootCfg` as a definition but still takes
`bootCfg` as an ordinary argument, so a caller literal `⟨2, 2⟩`
passes it while the session's real `⟨1, 2⟩` refuses the same
evidence (lane 3 round 56, R56-1,
`tests/adversarial/SessionSupplyAttack.lean`; lane 2 re-ran it at
HEAD `4692fb2`, `lake env lean` exit 0, no warnings).  Condition (i)
(`rs.cfg = bootCfg`) was therefore still host discipline, not a
mechanism.

This module is the next step: the configuration is fixed once, at
module level (`bootCfg` below), and no public function in this
module takes a `BootConfig` argument at all.  A `BootSession` is a
restored state plus the proof that it was checked against exactly
that fixed configuration.  The supply-side precedents are lane 4
research (94) (thread 11 seq 377 §2, verified against primary
sources by lane 4): seL4's BootInfo — the kernel hands the initial
capability-space map to the root task, which receives it and never
specifies it — and Fuchsia's capability routing — a component can
only access capabilities routed to it by its parent.  In both,
the trusted description is supplied by the boot path, never by
the caller.  Here the boot path is the module-level `bootCfg`;
the M4 boot path that will supply the real value does not exist
yet, so the value `⟨1, 2⟩` is a placeholder (the trusted config of
the R56-1 witness) and the mechanism — no per-call `bootCfg`
argument — is what is prototyped.

What this prototype does and does not do:

- It reuses the existing restore predicate verbatim:
  `restoreCheck` (base conjuncts plus the two configuration
  equalities; the byte bound follows by `restored_bytes_le`).
  No new check conjunct is added, so the before/after comparison
  is: refusal reasons identical (the same predicate refuses the
  same states), first execution identical (the same `runRestored`
  on the same checked state), fuel identical (the same `runBudget`
  arguments), no added latency or RAM (one check at session
  construction, none per tick; the evidence travels in the type).
  Wall-clock / RSS measurement of before vs after is NOT
  performed in this round and is not claimed here.
- It distinguishes the evidence new boot and restore need:
  new boot needs `checkBoot` only (`admitBoot`), restore needs the
  full `restoreCheck bootCfg` (`bootSession`).  A `BootSession`
  only covers the restore path; a new-boot session is not
  modelled here.
- It does NOT retire `runRestored` / `runRestoredSession`, and it
  does NOT change any existing entry.  The indexed-type variant
  (案B, `RestoredState` indexed by `cfg`) is deferred, per the
  Ren decision.  Promoting this prototype to a production entry
  is a trust-boundary change and needs separate Ren approval.
- Residual limit, stated not hidden: the `BootSession`
  constructor is public, as Lean structure constructors are by
  default, so a caller already holding a `RestoredState` checked
  against `bootCfg` can construct one directly.  What the type
  enforces is the proof obligation `rs.cfg = bootCfg`:
  cross-config evidence provably cannot form a session
  (`no_bootSession_of_cfg_ne`).  The R56-1 attack shape — a
  caller literal `⟨2, 2⟩` — has no argument slot to be supplied
  through.  Full provenance (only the boot path can mint a
  session, and no state-changing entry is reachable except
  through a session) still needs direction (a) and is not
  claimed here.
-/

namespace AxiomVM.Kernel

/-- The boot-fixed configuration for this boot.  Placeholder value
    `⟨1, 2⟩`: the trusted configuration of the R56-1 witness
    (`tests/adversarial/SessionSupplyAttack.lean`).  The value is
    arbitrary until the M4 boot path supplies the real one; what
    matters is that it is fixed here, once, and never taken as a
    call-site argument. -/
def bootCfg : BootConfig := ⟨1, 2⟩

/-- A boot-fixed session: a restored state checked against exactly
    the boot-fixed configuration, with the evidence carried in the
    type.  The proof obligation is the binding: `rs.cfg = bootCfg`.
    `bootSession` below is the only public constructor function;
    it takes only the candidate state. -/
structure BootSession where
  rs : RestoredState
  hcfg : rs.cfg = bootCfg

/-- The only public constructor: admit a candidate state against
    the boot-fixed configuration.  There is no `BootConfig`
    argument to supply, so a caller cannot substitute a literal. -/
def bootSession (st : KernelState) : Option BootSession :=
  if h : restoreCheck bootCfg st = true then
    some ⟨⟨bootCfg, st, restoreCheck_sound h⟩, rfl⟩
  else none

/-- A state passing the boot-fixed check is admitted as a session. -/
theorem bootSession_some_of_check {st : KernelState}
    (h : restoreCheck bootCfg st = true) : (bootSession st).isSome = true := by
  simp [bootSession, h]

/-- A state failing the boot-fixed check admits no session. -/
theorem bootSession_none_of_check_fail {st : KernelState}
    (h : restoreCheck bootCfg st = false) : bootSession st = none := by
  simp [bootSession, h]

/-- Every session carries a state checked against the fixed
    configuration; nothing else can be in one. -/
theorem bootSession_cfg {st : KernelState} {s : BootSession}
    (_h : bootSession st = some s) : s.rs.cfg = bootCfg :=
  s.hcfg

/-- The after side of R56-1, as a theorem: cross-config evidence
    provably cannot form a boot-fixed session.  The caller literal
    `⟨2, 2⟩` that passed `runRestoredSession` has no argument slot
    here, and a `RestoredState` checked under `⟨2, 2⟩` satisfies
    `rs.cfg ≠ bootCfg`, so no `BootSession` holds it. -/
theorem no_bootSession_of_cfg_ne {rs : RestoredState}
    (h : rs.cfg ≠ bootCfg) : ¬ ∃ s : BootSession, s.rs = rs := by
  rintro ⟨s, hs⟩
  have hcontra : rs.cfg = bootCfg := by
    rw [← hs]
    exact s.hcfg
  exact h hcontra

/-- The scheduler-facing handoff for a boot-fixed session: run the
    checked state.  No `BootConfig` argument, no re-scan: the
    evidence travels in the type, exactly as `runRestored` does. -/
def runBootSession (quantum ticks budget : Nat) (s : BootSession) :
    KernelState × Nat :=
  runRestored quantum ticks budget s.rs

/-- A boot-fixed session run stays in the checked class, against
    the fixed configuration: re-admission needs no fresh scan. -/
theorem runBootSession_restored {quantum ticks budget : Nat}
    {s : BootSession} :
    Restored bootCfg (runBootSession quantum ticks budget s).1 := by
  have h : Restored s.rs.cfg (runRestored quantum ticks budget s.rs).1 :=
    runRestored_restored
  rw [s.hcfg] at h
  exact h

#print axioms bootSession_some_of_check
#print axioms bootSession_none_of_check_fail
#print axioms bootSession_cfg
#print axioms no_bootSession_of_cfg_ne
#print axioms runBootSession_restored

end AxiomVM.Kernel
