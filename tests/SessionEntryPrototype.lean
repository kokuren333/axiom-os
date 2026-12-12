import AxiomVM.SessionEntry
import AxiomVM.BootSession
import AxiomVM.Kernel
import AxiomVM.VM
import AxiomLang.Entry
import AxiomProofs.RestoreLimits

/-! Lane 2 round 62: the weight-binding session entry (astra t11
    seq409 priority 1, R60-3 session path).

    Scope: astra seq409's next test, construction side. Lane 3 round
    62 executes the attack side (`WeightMixAttack`): the same 15
    instructions, detached from the Raw, pass `checkBoot` and run
    under `tick` to 8 with no weight re-review. This file pins the
    construction that closes it: the session entry takes the Raw,
    never the bare artifact.

    * The cap-23 and cap-1000 inspections of `ones21 7` compile to
      the identical 15-instruction list: the artifact carries no cap
      label, so the weight gate binds to the Raw.
    * A cap-20 session entry refuses both over-cap artifacts
      (`sessionBoot = none`) and admits the legitimate cap-20
      artifact (`ones21 6`, weight 20), which then runs to 7 in the
      session — refusal of the unauthorised input, then the next
      legitimate input running, in that order.
    * The bare-artifact contrast, restated: the same 15 instructions
      under raw `tick` finish at 8 with no weight re-review, while
      the session entry has no bare-code argument to supply. The
      absence of a bare-code entry is a design claim (the module's
      only admission function takes `CheckedArtifact`); it is not
      a `decide` pin.
    * Spawn through a session: the child's code arrives as a checked
      artifact and the parent's rights are checked by `spawn`,
      including the #91 second-level delegate rule. A parent holding
      only the first-level delegate cannot spawn a child carrying
      `delegate c`.

    `ones21` / `weight_ones21` / `codeSmallCompiled` are copied from
    lane 1's `tests/R21GateTable.lean` (never edited there); this
    file copies, never edits. All pins are `decide` over concrete
    states (Lean 4.36.0). No verifier or trust-boundary change.
    No new axiom: `#print axioms` for the theorems below is
    `[propext, Classical.choice, Quot.sound]` (checked in this
    round; all three are in the gate allowlist).
    -/

open AxiomLang AxiomVM AxiomVM.Kernel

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

-- Weight facts (lane 1's table, re-pinned here for the entry).
example : Raw.weight (ones21 7) = 23 := by rw [weight_ones21]
example : Raw.weight (ones21 6) = 20 := by rw [weight_ones21]

-- The cap-23 and cap-1000 inspections of the same Raw compile to
-- the identical instruction list: the artifact carries no cap label.
set_option maxRecDepth 10000 in
example : (checkClosedWeighted 23 .int (ones21 7)).map (fun e => compile e)
    = some (some codeSmallCompiled) := by decide
set_option maxRecDepth 10000 in
example : (checkClosedWeighted 1000 .int (ones21 7)).map (fun e => compile e)
    = some (some codeSmallCompiled) := by decide
set_option maxRecDepth 10000 in
example : (checkClosedWeighted 23 .int (ones21 7)).map (fun e => compile e)
    = (checkClosedWeighted 1000 .int (ones21 7)).map (fun e => compile e) := by
  decide

-- The legitimate cap-20 input compiles to the 13-instruction list.
set_option maxRecDepth 10000 in
example : (checkClosedWeighted 20 .int (ones21 6)).map (fun e => compile e)
    = some (some codeOnes6Compiled) := by decide

set_option maxRecDepth 10000 in
/-- The cap-23 artifact for `ones21 7`. -/
def art23 : CheckedArtifact where
  raw := ones21 7
  weightBound := 23
  hweight := by decide
  code := codeSmallCompiled
  hcode := by decide

set_option maxRecDepth 10000 in
/-- The cap-1000 artifact for the same Raw and the same code. -/
def art1000 : CheckedArtifact where
  raw := ones21 7
  weightBound := 1000
  hweight := by decide
  code := codeSmallCompiled
  hcode := by decide

set_option maxRecDepth 10000 in
/-- The legitimate cap-20 artifact for `ones21 6`. -/
def art20 : CheckedArtifact where
  raw := ones21 6
  weightBound := 20
  hweight := by decide
  code := codeOnes6Compiled
  hcode := by decide

/-- The two over-cap evidences yield the identical artifact code:
    no cap label travels with the instructions. -/
example : art23.code = art1000.code := rfl

/-- The cap-20 session entry refuses both over-cap artifacts. -/
example : sessionBoot art23 = none := by decide
example : sessionBoot art1000 = none := by decide

/-- ...and admits the legitimate cap-20 artifact. -/
example : (sessionBoot art20).isSome = true := by decide

/-- Refusal then legitimacy, in that order: the over-cap input is
    refused and the next legitimate input runs, in the same session
    entry. -/
theorem refuse_then_legitimate_runs :
    sessionBoot art23 = none ∧ (sessionBoot art20).isSome = true := by
  exact ⟨by decide, by decide⟩

/-- The admitted artifact runs to 7 inside the session (quantum 2,
    16 ticks, budget 16; 13 instructions). -/
example : ((sessionRun 2 16 16 art20).map (fun p => p.1.finished))
    = some [(1, [.int 7])] := by decide

/-! ## Bare-artifact contrast (the R21-3 gap, restated)

    The same 15 instructions, detached from the Raw, pass the raw
    path with no weight re-review: `checkBoot` and `restoreCheck`
    hold for the bare state and `tick` finishes at 8. The session
    entry has no bare-code argument, so this path cannot enter a
    session — but the raw path is still open, and closing it
    (direction (a)) needs Ren approval. -/

example : checkBoot (artifactState codeSmallCompiled) = true := by decide
example : restoreCheck bootCfg (artifactState codeSmallCompiled) = true := by
  decide
example : (tick 16 (artifactState codeSmallCompiled)).finished
    = [(1, [.int 8])] := by decide

/-! ## Spawn through a session (#91 second-level delegate rule)

    The session state holds a parent with `spawn` and the
    second-level delegate right; the child code arrives as the
    checked artifact `art20`. -/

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

example : restoreCheck bootCfg stSpawnBase = true := by decide
example : (bootSession stSpawnBase).isSome = true := by decide
example : restoreCheck bootCfg stSpawnBaseWeak = true := by decide
example : (bootSession stSpawnBaseWeak).isSome = true := by decide

/-- The full-rights parent spawns a child carrying
    `delegate (send 0)` with the checked artifact's code. -/
example : ((bootSession stSpawnBase).map
    (fun s => (sessionSpawn s parentSpawn art20 2 [Cap.delegate (Cap.send 0)]).isSome))
    = some true := by decide

/-- The weak parent (first-level delegate only) cannot spawn the
    same child: the #91 rule refuses the whole request, and no
    child is created. -/
example : ((bootSession stSpawnBaseWeak).map
    (fun s => (sessionSpawn s parentSpawnWeak art20 2 [Cap.delegate (Cap.send 0)]).isSome))
    = some false := by decide

#print axioms refuse_then_legitimate_runs
#print axioms sessionBoot_none_of_over_cap
#print axioms sessionBoot_some_of_within_cap
#print axioms artifactState_restoreCheck
