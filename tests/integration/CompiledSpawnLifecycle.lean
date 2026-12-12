import AxiomLang.Entry
import AxiomVM.Kernel

/-!
Verify the lifecycle of a compiled child across admission, scheduling,
and the finished-process record. These tests exercise the Lean model
only; they do not claim wall-clock, heap, or QEMU coverage.
-/
namespace Lane6.CompiledSpawnLifecycle

open AxiomVM AxiomVM.Kernel

private def parent : Process :=
  { pid := 1, code := [.pushInt 1, .pushInt 2, .add], env := [],
    stack := [], caps := [.spawn], maxStack := 2 }

private def boot (slots codeLimit : Nat) : KernelState :=
  { ready := [parent], finished := [], trapped := [], boxes := [],
    maxProcesses := slots, maxCode := codeLimit, maxEnv := 0,
    maxStackLimit := 2 }

private def submitted : AxiomLang.Raw :=
  .add (.litInt 9) (.litInt 3)

private def childAt (pid : Nat) : Option Process := do
  let checked ← AxiomLang.checkClosedWeighted 100 .int submitted
  let code ← AxiomVM.compile checked
  pure { pid, code, env := [], stack := [], caps := [], maxStack := 2 }

private def launchFirst (slots codeLimit : Nat) : Option KernelState := do
  let child ← childAt 2
  spawn parent child (boot slots codeLimit)

private def afterChildFinishes (slots : Nat) : Option KernelState :=
  (launchFirst slots 3).map (fun st => tick 3 (tick 2 st))

private def admitNext (slots : Nat) : Option KernelState := do
  let st ← afterChildFinishes slots
  let residentParent ← st.ready.head?
  let child ← childAt 3
  spawn residentParent child st

-- The compiled child has three instructions, so lowering only the
-- admitted code size from three instructions to two rejects it.
example : launchFirst 2 2 = none := by
  rfl

-- At the boundary the child runs, the parent is still resident, and
-- the finished child still occupies one of the process-record slots.
example :
    (afterChildFinishes 2).map (fun st =>
      (st.ready.map Process.pid, st.finished, totalProcesses st)) =
      some ([1], [(2, [.int 12])], 2) := by
  rfl

-- Holding all other inputs fixed, a third slot admits the next child.
example : admitNext 2 = none := by
  rfl

example :
    (admitNext 3).map (fun st =>
      (st.ready.map Process.pid, st.finished, totalProcesses st)) =
      some ([1, 3], [(2, [.int 12])], 3) := by
  rfl

end Lane6.CompiledSpawnLifecycle
