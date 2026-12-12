import AxiomProofs.GenSend
import AxiomProofs.RestoreReason
import AxiomProofs.RestoreLimits

/-! Lane 5: the restore and generation surface pinned at base
    5432d809df327cffa7b8f5407fa66b462f1cd994, for the seq 132
    refactor (lane 2 merges `restoreCheck` and `checkRestore` on the
    implementation side; lane 5 keeps the proof-side names).

    Each `example` restates a definition or theorem exactly as it
    stands at the base.  A move that keeps the name, the premises and
    the conclusion passes unchanged; a move that narrows a premise,
    weakens a conclusion or reorders the checked conjuncts fails here
    first, with the name of what changed.  If a change is intended,
    the pin is updated in the same commit with the reason stated, not
    deleted. -/

open AxiomVM AxiomVM.Kernel AxiomVM.Kernel.ResumeProvenance
open AxiomVM.Kernel.RestoreReason AxiomVM.Kernel.RestoreLimits
open AxiomVM.Kernel.RestorePolicy AxiomVM.Kernel.GenSend

/-! ## The checked conjuncts, in order -/

example (st : KernelState) :
    checkRestore st =
      (checkBoot st
        && decide (st.finished.map Prod.fst ++ st.trapped.map Prod.fst).Nodup
        && st.boxes.all (fun e => e.2.all (fun v => (packValue v).isSome))
        && decide (st.boxes.length ≤ st.maxChannels)) := rfl

example (bootCap bootCh : Nat) (st : KernelState) :
    checkRestoreBoot bootCap bootCh st =
      (checkRestore st && decide (st.capacity = bootCap)
        && decide (st.maxChannels = bootCh)) := rfl

example (cfg : BootConfig) (st : KernelState) :
    restoreCheck cfg st = checkRestoreBoot cfg.capacity cfg.maxChannels st := rfl

example (bootCap bootCh : Nat) (st0 st : KernelState) :
    checkRestoreFrom bootCap bootCh st0 st =
      (checkRestoreBoot bootCap bootCh st &&
        st.ready.all (fun q => st0.ready.any (fun p => checkRunFrom p q))) := rfl

example (bootCap bootCh : Nat) (st0 : KernelState) (pol : CapPolicy) (st : KernelState) :
    checkRestorePolicy bootCap bootCh st0 pol st =
      (checkRestoreFrom bootCap bootCh st0 st && capsWithin pol st) := rfl

example (bootCap bootCh : Nat) (st0 : KernelState) (pol : CapPolicy) (t : GenTable)
    (st : KernelState) (reqs : List SendReq) :
    checkRestoreGen bootCap bootCh st0 pol t st reqs =
      (checkRestorePolicy bootCap bootCh st0 pol st && pendingFresh t reqs) := rfl

/-! ## Restore theorems: premises and conclusions -/

example {st : KernelState} (h : checkRestore st = true) :
    BootWellFormed st ∧ HistoryFresh st ∧ WireFormed st
      ∧ st.boxes.length ≤ st.maxChannels := checkRestore_sound h

example {bootCap bootCh : Nat} {st : KernelState}
    (h : checkRestoreBoot bootCap bootCh st = true) :
    BootWellFormed st ∧ HistoryFresh st ∧ WireFormed st ∧
      st.boxes.length ≤ bootCh ∧ st.capacity = bootCap ∧ st.maxChannels = bootCh :=
  checkRestoreBoot_sound h

example {bootCap bootCh : Nat} {st : KernelState}
    (h : checkRestoreBoot bootCap bootCh st = true) :
    totalWireBytes st.boxes ≤ 9 * bootCh * bootCap := checkRestoreBoot_bytes_le h

example {cfg : BootConfig} {st : KernelState} (h : restoreCheck cfg st = true) :
    Restored cfg st := restoreCheck_sound h

example {bootCap bootCh : Nat} {st0 st : KernelState}
    (h : checkRestoreFrom bootCap bootCh st0 st = true) :
    checkRestoreBoot bootCap bootCh st = true ∧
      ∀ q ∈ st.ready, ∃ p ∈ st0.ready, RunFrom p q := checkRestoreFrom_sound h

example {bootCap bootCh : Nat} {st0 st : KernelState} {pol : CapPolicy}
    (h : checkRestorePolicy bootCap bootCh st0 pol st = true) :
    checkRestoreFrom bootCap bootCh st0 st = true ∧
      ∀ q ∈ st.ready, ∀ c ∈ q.caps, c ∈ pol q.pid := checkRestorePolicy_sound h

example {b : BootLimits} {st : KernelState} (h : checkRestoreLimits b st = true) :
    BootWellFormed st ∧ HistoryFresh st ∧ WireFormed st ∧
      st.boxes.length ≤ st.maxChannels ∧ limitsOf st = b ∧ WithinLimits st :=
  checkRestoreLimits_sound h

/-! ## Rejection reasons -/

example (bootCap bootCh : Nat) (st : KernelState) :
    restoreRejectBoot bootCap bootCh st = none ↔ checkRestoreBoot bootCap bootCh st = true :=
  restoreRejectBoot_eq_none_iff bootCap bootCh st

example (bootCap bootCh : Nat) (st0 st : KernelState) :
    ∀ r, restoreRejectBoot bootCap bootCh st = some r → Genuine bootCap bootCh st0 st r :=
  restoreRejectBoot_genuine bootCap bootCh st0 st

example (cfg : BootConfig) (st : KernelState) :
    restoreCheck cfg st = true ↔ restoreRejectBoot cfg.capacity cfg.maxChannels st = none :=
  restoreCheck_iff_reason_none cfg st

example (cfg : BootConfig) (st : KernelState) :
    restoreState cfg st = none ↔
      ∃ r, restoreRejectBoot cfg.capacity cfg.maxChannels st = some r :=
  restoreState_eq_none_iff cfg st

/-! ## Generation surface (seq 129) -/

example {t : GenTable} {st : KernelState} {r : SendReq}
    (h : (commitStep t st r).2 = false) : (commitStep t st r).1 = st :=
  commitStep_refused_keeps h

example {t : GenTable} {st : KernelState} {pid chan : Nat} {v : Value} {r : SendReq}
    (h : mkReq t pid chan v = some r) : commitSend t st r = sendWire st pid chan v :=
  commitSend_of_mkReq h

example {t : GenTable} (hwf : t.WF) {pid chan : Nat} {v : Value} {r : SendReq}
    (hr : mkReq t pid chan v = some r) (pre post : List GenOp) (st : KernelState) :
    commitSend (applyOps t (pre ++ GenOp.revoke pid (.send chan) :: post)) st r = none :=
  commit_after_revoke hwf hr pre post st

example (t : GenTable) (st : KernelState) (r : SendReq) (ops : List GenOp)
    (h : ∀ op ∈ ops, op.key ≠ (r.pid, .send r.chan)) :
    commitSend (applyOps t ops) st r = commitSend t st r :=
  commit_unrelated t st r ops h

example (t : GenTable) (pid chan : Nat) (v : Value) (st : KernelState) :
    ∃ r, mkReq (grantG (revokeG t pid (.send chan)) pid (.send chan)) pid chan v = some r ∧
      commitSend (grantG (revokeG t pid (.send chan)) pid (.send chan)) st r =
        sendWire st pid chan v :=
  fresh_after_regrant t pid chan v st

example {t : GenTable} (h : t.WF) (ops : List GenOp) : (applyOps t ops).WF := wf_ops h ops

example (bootCap bootCh : Nat) (st0 : KernelState) (pol : CapPolicy) (t : GenTable)
    (st : KernelState) :
    checkRestoreGen bootCap bootCh st0 pol t st [] =
      checkRestorePolicy bootCap bootCh st0 pol st :=
  checkRestoreGen_nil bootCap bootCh st0 pol t st

example {bootCap bootCh : Nat} {st0 st : KernelState} {pol : CapPolicy}
    {t : GenTable} {reqs : List SendReq}
    (h : checkRestoreGen bootCap bootCh st0 pol t st reqs = true) :
    checkRestorePolicy bootCap bootCh st0 pol st = true ∧
      ∀ r ∈ reqs, t.cur r.pid (.send r.chan) = some r.gen :=
  checkRestoreGen_sound h
