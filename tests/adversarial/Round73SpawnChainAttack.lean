import AxiomVM.SessionEntry
import AxiomVM.BootSession
import AxiomVM.Kernel
import AxiomVM.VM
import AxiomLang.Entry
import AxiomProofs.RestoreLimits

/-! Lane 3 round 73: R63-2 / R71-1 is transitively self-replicating
    (R73-1, executed).

    Lane 2 round 73 (955fe1b, `tests/SpawnEntryContrast.lean`) localised
    R71-1: the session entry refuses C's Raw (weight 23 > cap 20) while
    bare-code `Kernel.spawn` admits C's own compiled output (15
    instructions) and it runs to 8 in two ticks. This file shows the
    bypass is not a one-shot: `spawn`'s capability rule is subset
    (`capsSubset child.caps parent.caps`), not exclusion, so a parent
    holding `.spawn` may confer `.spawn` on the child — and the child,
    once resident, may itself spawn. One bare-code spawn of a
    `.spawn`-holding child yields a chain of weight-blind admissions,
    each executing C to completion, bounded only by `maxProcesses`
    (here 3: a third link is refused, pinned below).

    Mechanism, in one line: no `spawn` acceptance condition mentions
    a weight, a Raw, or a CheckedArtifact (`spawn_requires` lists
    residency, caps subset, `.spawn` held, fresh pid, stack bound,
    process count, code/env/caps lengths, no-delegate) — and the
    caps-subset condition lets the very capability that authorises
    spawning propagate down the chain. This also answers lane 1
    round 87's question (seq508) about how the boot refusal and the
    spawn acceptance coexist: they are different entries with
    different acceptance predicates; the session entry re-checks the
    Raw at the cap, `Kernel.spawn` never sees a Raw at all.

    Scope: host-side Lean checks on fixed states only (Lean 4.36.0).
    No `src/` change, no verifier or trust-boundary change. Closure
    of R63-2 stays a design decision for Ren (lane 2 round 73 §2,
    proposals A/B). All pins are `decide` over concrete states.
-/

open AxiomLang AxiomVM AxiomVM.Kernel

set_option maxRecDepth 10000

/-- C (8 ones) compiled: 15 instructions, copied from lane 2 round 73. -/
def codeC73x : List AxiomVM.Instr :=
  [AxiomVM.Instr.pushInt 1, AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add]

/-- The parent: empty code (finishes immediately), holds `.spawn`. -/
def parent73x : Process :=
  { pid := 0, code := [], env := [], stack := [], caps := [.spawn],
    maxStack := 9 }

/-- First child: the refused C as bare compiled code, WITH `.spawn`
    (conferred by the parent; caps subset permits it). -/
def child1_73 : Process :=
  { pid := 1, code := codeC73x, env := [], stack := [], caps := [.spawn],
    maxStack := 9 }

/-- Second child: C again, WITH `.spawn`, fresh pid. -/
def child2_73 : Process :=
  { pid := 2, code := codeC73x, env := [], stack := [], caps := [.spawn],
    maxStack := 9 }

/-- Third child: C a third time (used only for the bound pin). -/
def child3_73 : Process :=
  { pid := 3, code := codeC73x, env := [], stack := [], caps := [.spawn],
    maxStack := 9 }

/-- Base state: parent resident, room for two more processes. -/
def st73x : KernelState :=
  { ready := [parent73x], finished := [], trapped := [], boxes := [],
    capacity := 1, maxChannels := 2,
    maxProcesses := 3, maxCode := 15, maxEnv := 0, maxStackLimit := 9,
    maxCaps := 3 }

/-- First link: the parent spawns a `.spawn`-holding C child. -/
theorem spawn_chain_first73 :
    (spawn parent73x child1_73 st73x).isSome = true := by
  decide

/-- Second link: the spawned child, now resident and holding
    `.spawn`, spawns a second C child. The bypass replicates. -/
theorem spawn_chain_second73 :
    ((spawn parent73x child1_73 st73x).bind
      (fun s => spawn child1_73 child2_73 s)).isSome = true := by
  decide

/-- Both C children run to 8; nothing traps; the ready queue drains. -/
theorem spawn_chain_both_complete73 :
    ((spawn parent73x child1_73 st73x).bind
      (fun s => spawn child1_73 child2_73 s)).map
      (fun st => (runTicks 16 4 st).finished)
      = some [(2, [.int 8]), (1, [.int 8]), (0, [])] := by
  decide

theorem spawn_chain_no_trap73 :
    ((spawn parent73x child1_73 st73x).bind
      (fun s => spawn child1_73 child2_73 s)).map
      (fun st => (runTicks 16 4 st).trapped) = some [] := by
  decide

/-- The chain is bounded by `maxProcesses`, not by any weight: with
    three processes present, a third C spawn is refused. -/
theorem spawn_chain_bounded_by_maxProcesses73 :
    (((spawn parent73x child1_73 st73x).bind
      (fun s => spawn child1_73 child2_73 s)).bind
      (fun s => spawn child2_73 child3_73 s)).isSome = false := by
  decide

/-- The localisation, in one theorem: the R63-2 bypass replicates
    down a spawn chain up to `maxProcesses`, and every link runs C
    to completion. -/
theorem spawn_chain_contrast73 :
    (spawn parent73x child1_73 st73x).isSome = true ∧
    ((spawn parent73x child1_73 st73x).bind
      (fun s => spawn child1_73 child2_73 s)).isSome = true ∧
    ((spawn parent73x child1_73 st73x).bind
      (fun s => spawn child1_73 child2_73 s)).map
      (fun st => (runTicks 16 4 st).finished)
      = some [(2, [.int 8]), (1, [.int 8]), (0, [])] ∧
    (((spawn parent73x child1_73 st73x).bind
      (fun s => spawn child1_73 child2_73 s)).bind
      (fun s => spawn child2_73 child3_73 s)).isSome = false :=
  ⟨by decide, by decide, by decide, by decide⟩

#print axioms spawn_chain_contrast73
#print axioms spawn_chain_first73
#print axioms spawn_chain_second73
#print axioms spawn_chain_both_complete73
#print axioms spawn_chain_bounded_by_maxProcesses73
