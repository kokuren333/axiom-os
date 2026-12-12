import AxiomProofs.ResumeProvenance

/-! Lane 5 tests: astra's thread 11 seq 103 item 1.  Two restore
    candidates with the same code pass the boot-matched restore check;
    only the one a run of the audited program reaches passes the
    proposed provenance check. -/

open AxiomVM AxiomVM.Kernel AxiomVM.Kernel.ResumeProvenance

def rpProc (code : List Instr) (stack : List Value) (ms : Nat) : Process :=
  { pid := 1, code, env := [], stack, caps := [], maxStack := ms }

def rpState (ps : List Process) : KernelState :=
  { ready := ps, finished := [], trapped := [], boxes := [], capacity := 1, maxChannels := 1 }

-- seq 103: audited start = A; B has the same code and a stack of [0]
def rpA : Process := rpProc [.pushInt 7] [] 1
def rpB : Process := rpProc [.pushInt 7] [.int 0] 1
def rpSt0 : KernelState := rpState [rpA]
def rpStB : KernelState := rpState [rpB]

-- both pass the boot check and the boot-matched restore check (astra's prediction)
example : checkBoot rpSt0 = true ∧ checkBoot rpStB = true := by decide
example : checkRestoreBoot 1 1 rpSt0 = true ∧ checkRestoreBoot 1 1 rpStB = true := by decide
-- one tick: A finishes with 7, B traps on stack overflow
example : (tick 1 rpSt0).finished = [(1, [.int 7])] := by decide
example : (tick 1 rpStB).trapped = [(1, .stackOverflow)] := by decide
-- provenance: A continues A, B does not
example : checkRunFrom rpA rpA = true := by decide
example : checkRunFrom rpA rpB = false := by decide
example : checkRestoreFrom 1 1 rpSt0 rpSt0 = true := by decide
example : checkRestoreFrom 1 1 rpSt0 rpStB = false := by decide
-- the general reason: same full code forces the audited stack
example : ¬ RunFrom rpA rpB := by
  intro h
  have := runFrom_full_code h rfl
  simp [rpA, rpB, rpProc] at this

-- a genuine mid-run continuation is accepted, a forged one is not
def rpC0 : Process := rpProc [.pushInt 7, .pushInt 8, .add] [] 2
def rpCmid : Process := rpProc [.pushInt 8, .add] [.int 7] 2
def rpCforged : Process := rpProc [.pushInt 8, .add] [.int 0] 2
example : (tick 1 (rpState [rpC0])).ready = [rpCmid] := by decide
example : checkRunFrom rpC0 rpCmid = true := by decide
example : checkRunFrom rpC0 rpCforged = false := by decide
-- the forged one would finish with 8, the real one with 15
example : execPartial 2 [] 9 rpCmid.code rpCmid.stack = .done [.int 15] 2 := rfl
example : execPartial 2 [] 9 rpCforged.code rpCforged.stack = .done [.int 8] 2 := rfl
-- pid, env or stack bound may not change either
example : checkRunFrom rpC0 { rpCmid with maxStack := 3 } = false := by decide
example : checkRunFrom rpC0 { rpCmid with pid := 2 } = false := by decide
-- states the scheduler reaches pass, whatever the quanta
example : (runQuanta [1, 1] (rpState [rpC0])).ready.all
    (fun q => (rpState [rpC0]).ready.any (fun p => checkRunFrom p q)) = true :=
  checkRestoreFrom_runQuanta _ _
