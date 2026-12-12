import AxiomProofs.RestoreReason

/-! Lane 5 tests: the first failed restore condition (thread 11 seq 107
    open item), on the examples already in the thread. -/

open AxiomVM AxiomVM.Kernel AxiomVM.Kernel.ResumeProvenance AxiomVM.Kernel.RestoreReason

def rrProc (pid : Nat) (code : List Instr) (stack : List Value) (ms : Nat) : Process :=
  { pid, code, env := [], stack, caps := [], maxStack := ms }

def rrState (ps : List Process) (boxes : Mailboxes) : KernelState :=
  { ready := ps, finished := [], trapped := [], boxes, capacity := 1, maxChannels := 1 }

-- a state that passes reports nothing
def rrOk : KernelState := rrState [rrProc 1 [.pushInt 7] [] 1] []
example : restoreRejectFrom 1 1 rrOk rrOk = none := by decide

-- astra seq 93: a value with no wire encoding (2^64 does not fit)
def rrBig : KernelState := rrState [] [(0, [.nat (2 ^ 64)])]
example : checkBoot rrBig = true := by decide
example : restoreReject rrBig = some (.unpackable 0) := by decide

-- astra seq 93: two channels with maxChannels 1
def rrTwo : KernelState := rrState [] [(0, [.nat 0]), (1, [.nat 0])]
example : checkBoot rrTwo = true := by decide
example : restoreReject rrTwo = some .tooManyChannels := by decide
-- a queue longer than the capacity names the channel
example : restoreReject (rrState [] [(5, [.nat 0, .nat 1])]) = some (.queueOver 5) := by decide

-- boot match: a larger capacity than the boot configuration
example : restoreRejectBoot 1 1 { rrOk with capacity := 2 } = some (.capacityMismatch 2 1) := by decide
example : restoreRejectBoot 1 1 { rrOk with maxChannels := 3 } = some (.channelsMismatch 3 1) := by
  decide

-- a stack over its bound names the pid
example : restoreReject (rrState [rrProc 4 [] [.int 0, .int 1] 1] []) = some (.stackOver 4) := by
  decide

-- astra seq 103 item 1: candidate B passes the boot match but is not reachable
def rrB : KernelState := rrState [rrProc 1 [.pushInt 7] [.int 0] 1] []
example : restoreRejectBoot 1 1 rrB = none := by decide
example : restoreRejectFrom 1 1 rrOk rrB = some (.notReachable 1) := by decide

-- the order is fixed: the first failed condition is reported
example : restoreRejectFrom 1 1 rrOk { rrB with capacity := 2 } = some (.capacityMismatch 2 1) := by
  decide

-- lane 2's entry refuses exactly when a reason exists
example : restoreState ⟨1, 1⟩ rrBig = none :=
  (restoreState_eq_none_iff _ _).mpr ⟨.unpackable 0, by decide⟩
example : restoreRejectBoot 1 1 rrOk = none := by decide
example : (restoreState ⟨1, 1⟩ rrOk).isSome = true := by
  cases h : restoreState ⟨1, 1⟩ rrOk with
  | some _ => rfl
  | none =>
      obtain ⟨r, hr⟩ := (restoreState_eq_none_iff _ _).mp h
      have h0 : restoreRejectBoot 1 1 rrOk = none := by decide
      exact absurd hr (by simp [h0])
