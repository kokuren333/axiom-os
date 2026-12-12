import AxiomProofs.WireVerdict

/-! Lane 5 tests: lane 3 round 20, R20-6.  Applying one event reports
    whether it was refused; the state is the one `EventW.apply` gives. -/

open AxiomVM AxiomVM.Kernel

def wvProc (pid : Nat) (caps : List Cap) : Process :=
  { pid, code := [.pushInt 1, .pushInt 2, .add], env := [], stack := [], caps, maxStack := 4 }

def wvSt : KernelState :=
  { ready := [wvProc 1 [.send 0, .recv 0], wvProc 2 []], finished := [], trapped := [], boxes := [] }

-- out-of-range wire send, accepted wire send, send without capability (pid 2),
-- receive on an empty channel (pid 1 after its own message is taken), a tick
def wvEvents : List EventW :=
  [.sendWire 1 0 (.nat (2 ^ 64)), .sendWire 1 0 (.nat 5), .send 2 0 (.nat 1),
   .recv 1 0, .recv 1 0, .tick]

example : (applyAllV 1 wvEvents wvSt).2
    = [.refused (some .outOfRange), .done, .refused none, .done, .refused none, .done] := by
  decide
-- the per-event outcomes carry the same input reasons as `rejectsW`
example : ((applyAllV 1 wvEvents wvSt).2.filterMap Outcome.input) = rejectsW wvEvents :=
  applyAllV_inputs 1 wvEvents wvSt
example : rejectsW wvEvents = [.outOfRange] := by decide
-- and the same final state as `applyAllW`
example : (applyAllV 1 wvEvents wvSt).1 = applyAllW 1 wvEvents wvSt :=
  applyAllV_fst 1 wvEvents wvSt
-- a shared-state refusal used to be silent on every path; now it is `.refused none`
example : rejectsW [EventW.send 2 0 (.nat 1)] = [] := by decide
example : ((EventW.send 2 0 (.nat 1)).applyV 1 wvSt).2 = .refused none := by decide
example : ((EventW.send 2 0 (.nat 1)).applyV 1 wvSt).1 = wvSt :=
  applyV_refused_keeps 1 wvSt _ (by decide)
