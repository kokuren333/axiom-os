import AxiomVM.SessionEntry
import AxiomVM.BootSession
import AxiomVM.Kernel
import AxiomVM.VM
import AxiomLang.Entry
import AxiomProofs.RestoreLimits

/-! Lane 2 round 73: R63-2 / R71-1 localisation — the session entry
    refuses C, the bare-code Kernel spawn admits C's own compiled
    output (astra t11 seq491; lane 3 round 71 R71-1, executed).

    * The session entry is CLOSED for its scope (round 63, R63-3):
      `sessionSpawnRaw` re-inspects the child's Raw at the session
      cap and recompiles, so the weight-23 Raw (`ones21m73 7`) is
      refused at spawn exactly as at boot. This file re-pins that
      refusal at the current HEAD, in the same file as the bypass.
    * The bypass lives in `Kernel.spawn` (src/AxiomVM/Kernel.lean),
      the bare-code entry: it admits any child `Process` whose code
      fits `maxCode` (plus caps / pid / length checks) and never
      looks at a weight, a Raw, or an artifact. Lane 3 round 71
      pinned the admission on a hand-written code list; here the
      admitted code is the product compiler's own output for the
      refused Raw (`compile_C73`, `decide`), so the contrast is
      exact: the same Raw is refused by the session entry and its
      own compiled code is admitted by bare-code spawn, then runs
      to 8 in two round-robin ticks.
    * Scope: pins only, no `src/` change. The closure is a DESIGN
      decision, not taken here: either retire bare-code `spawn`
      (direction (a), Ren-approved in principle at seq421 with
      conditions — compatibility tests first, separate commit, full
      enforcement on hold) or thread the weight / CheckedArtifact
      through `spawn` (a Kernel API + permission-model change,
      proposal to thread 11, Ren approval required). R63-2 /
      unverified item 50 stays open.

    All pins are `decide` over concrete states (Lean 4.36.0).
    No verifier or trust-boundary change. No new axiom: `#print
    axioms` for the contrast theorem below is `[propext,
    Classical.choice, Quot.sound]` (checked in this round; in the
    gate allowlist); the bare-code admission alone is `[propext]`.
-/

open AxiomLang AxiomVM AxiomVM.Kernel

set_option maxRecDepth 10000

/-- The R21-3 term: a sum of `n + 1` ones. -/
def ones21m73 : Nat → Raw
  | 0 => .litInt 1
  | n + 1 => .add (ones21m73 n) (.litInt 1)

theorem weight_ones21m73 : ∀ n, Raw.weight (ones21m73 n) = 3 * n + 2 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [ones21m73, Raw.weight, ih]; omega

/-- The product compiler's output for C (8 ones): 8 pushes + 7 adds,
    15 instructions. Pinned against the compiler, not trusted. -/
def codeC73 : List AxiomVM.Instr :=
  [AxiomVM.Instr.pushInt 1, AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add]

theorem weight_C73 : Raw.weight (ones21m73 7) = 23 := by
  simp [weight_ones21m73]

theorem compile_C73 :
    (checkClosedWeighted 1000 .int (ones21m73 7)).bind compile
      = some codeC73 := by
  decide

/-- The parent: empty code (finishes immediately), holds `.spawn`. -/
def parent73 : Process :=
  { pid := 0, code := [], env := [], stack := [], caps := [.spawn],
    maxStack := 9 }

/-- The child: the refused C as bare compiled code, no caps. -/
def child73 : Process :=
  { pid := 1, code := codeC73, env := [], stack := [], caps := [],
    maxStack := 9 }

/-- Session base state for the contrast: the parent resident,
    limits matching `bootCfg`, room for one more process. -/
def stContrast73 : KernelState :=
  { ready := [parent73], finished := [], trapped := [], boxes := [],
    capacity := 1, maxChannels := 2,
    maxProcesses := 2, maxCode := 15, maxEnv := 0, maxStackLimit := 9,
    maxCaps := 3 }

/-- §1. The session entry refuses C at spawn: the over-cap child
    Raw is refused exactly as at boot (same acceptance predicate). -/
theorem session_spawn_refuses_C73 :
    ((bootSession stContrast73).map
      (fun s => (sessionSpawnRaw s parent73 (ones21m73 7) 1
        []).isSome))
      = some false := by
  decide

/-- §1 (control). The session entry admits A (weight 20, within
    the cap) at spawn, so the refusal above is weight-based, not
    a blanket spawn refusal. -/
theorem session_spawn_admits_A73 :
    ((bootSession stContrast73).map
      (fun s => (sessionSpawnRaw s parent73 (ones21m73 6) 1
        []).isSome))
      = some true := by
  decide

/-- §2. Bare-code `Kernel.spawn` admits the same C: every `spawn`
    condition holds (parent ready, caps subset, `.spawn` held,
    fresh pid, stack bound, process count, code/env/caps lengths,
    no delegate) — and none of them is the weight. -/
theorem kernel_spawn_admits_C73 :
    (spawn parent73 child73 stContrast73).isSome = true := by
  decide

/-- §2. Two round-robin ticks: the parent finishes at once (empty
    code, `finished` entry `(0, [])`), then the child runs its 15
    instructions to completion with value 8. C got through the
    spawn+tick path under the cap-20 policy. -/
theorem kernel_spawn_tick_C_completes73 :
    (spawn parent73 child73 stContrast73).map
      (fun st => (runTicks 16 2 st).finished)
      = some [(1, [.int 8]), (0, [])] := by
  decide

theorem kernel_spawn_tick_C_no_trap73 :
    (spawn parent73 child73 stContrast73).map
      (fun st => (runTicks 16 2 st).trapped) = some [] := by
  decide

/-- The localisation, in one theorem: the session spawn entry
    refuses C while bare-code `Kernel.spawn` admits C's own
    compiled code. The weight gate is entry-local to the session
    entry; `Kernel.spawn` is weight-blind. -/
theorem spawn_entry_contrast73 :
    ((bootSession stContrast73).map
      (fun s => (sessionSpawnRaw s parent73 (ones21m73 7) 1
        []).isSome) = some false)
    ∧ (spawn parent73 child73 stContrast73).isSome = true :=
  ⟨session_spawn_refuses_C73, kernel_spawn_admits_C73⟩

#print axioms spawn_entry_contrast73
#print axioms session_spawn_refuses_C73
#print axioms kernel_spawn_admits_C73
