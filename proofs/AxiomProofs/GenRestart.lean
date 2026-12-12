import AxiomProofs.GenSend

/-!
# Lane 5: generations across a host restart (thread 11 R27-2, research (52))

Lane 3's R27-2 (thread 11 seq 141): if the generation record is rebuilt
from scratch after a restart (`next` back to 0), a request made before
the restart can come back to life after a few grant/revoke cycles.
Lane 4's research (52) (seq 138) lists the known remedies: a volatile
record that invalidates every pending request at restart, and a
persisted (or reserved) high-water mark for `next`.

This module states, on the proofs side only, the condition a rebuilt
record must meet, and proves it sufficient:

* `SafeRebuild t t'`: every key is not live in `t'` (pending requests
  are not carried over: fail closed), and `t'.next` is at least
  `t.next` for every key (the high-water mark is kept, or reserved
  above it).
* `restartG t`: the simplest such rebuild (`cur` cleared, `next`
  kept); `safe_restartG`, `wf_restartG`.
* `reserveG k t`: `next` raised by a reserved block of `k` (research
  (52) option (c): a crash loses at most the unused reservation);
  `safe_reserveG`.
* `commit_after_rebuild`: a request made before the restart, after
  any operations before it, a safe rebuild, and any operations after
  it, never commits.
* `fresh_after_rebuild`: after a safe rebuild and a grant, a new
  request commits exactly when `sendWire` does (the rebuild does not
  lock the key out).

The naive rebuild from an empty record is not safe, and
`tests/GenRestart.lean` pins R27-2's revival on it as the contrast.

Not covered: how `next` is written to stable storage and when (the
order against the reply, research (52) option (b)), the epoch
alternative, a finite counter, and wiring into the kernel (lane 2).
The kernel, the restore entry and the public send are not changed.
-/

namespace AxiomVM.Kernel

open AxiomVM

namespace GenSend

/-- A rebuilt record is safe if nothing is live and no key's `next`
    went down. -/
def SafeRebuild (t t' : GenTable) : Prop :=
  (∀ p d, t'.cur p d = none) ∧ ∀ p d, t.next p d ≤ t'.next p d

/-- Restart keeping the high-water mark: `cur` cleared, `next` kept. -/
def restartG (t : GenTable) : GenTable := ⟨fun _ _ => none, t.next⟩

/-- Restart from a reserved block: `next` raised by `k`. -/
def reserveG (k : Nat) (t : GenTable) : GenTable := ⟨fun _ _ => none, fun p d => t.next p d + k⟩

theorem safe_restartG (t : GenTable) : SafeRebuild t (restartG t) :=
  ⟨fun _ _ => rfl, fun _ _ => Nat.le_refl _⟩

theorem safe_reserveG (k : Nat) (t : GenTable) : SafeRebuild t (reserveG k t) :=
  ⟨fun _ _ => rfl, fun _ _ => Nat.le_add_right _ _⟩

theorem wf_of_safe {t t' : GenTable} (h : SafeRebuild t t') : t'.WF := by
  intro p d g hg
  rw [h.1 p d] at hg
  cases hg

theorem wf_restartG (t : GenTable) : (restartG t).WF := wf_of_safe (safe_restartG t)

/-- A request made before the restart never commits afterwards, after
    any operations before the restart, a safe rebuild, and any
    operations after it. -/
theorem commit_after_rebuild {t : GenTable} (hwf : t.WF) {pid chan : Nat} {v : Value}
    {r : SendReq} (hr : mkReq t pid chan v = some r) (pre : List GenOp) {t' : GenTable}
    (hs : SafeRebuild (applyOps t pre) t') (post : List GenOp) (st : KernelState) :
    commitSend (applyOps t' post) st r = none := by
  obtain ⟨hp, hc, -, hg⟩ := mkReq_some hr
  have hlt : r.gen < t'.next pid (.send chan) :=
    Nat.lt_of_lt_of_le (hwf _ _ _ hg)
      (Nat.le_trans (next_mono t pre _ _) (hs.2 _ _))
  have hdead : Dead r.gen pid (.send chan) t' := by
    refine ⟨hlt, ?_⟩
    intro g' hg'
    rw [hs.1] at hg'
    cases hg'
  have hfin := dead_ops hdead post
  unfold commitSend
  rw [hp, hc]
  have : (applyOps t' post).cur pid (.send chan) ≠ some r.gen := by
    intro h; have := hfin.2 _ h; omega
  simp [this]

/-- The simplest safe restart, stated directly. -/
theorem commit_after_restart {t : GenTable} (hwf : t.WF) {pid chan : Nat} {v : Value}
    {r : SendReq} (hr : mkReq t pid chan v = some r) (pre post : List GenOp)
    (st : KernelState) :
    commitSend (applyOps (restartG (applyOps t pre)) post) st r = none :=
  commit_after_rebuild hwf hr pre (safe_restartG _) post st

/-- After a safe rebuild, a grant lets a new request through exactly
    when `sendWire` does. -/
theorem fresh_after_rebuild {t t' : GenTable} (hs : SafeRebuild t t') (pid chan : Nat)
    (v : Value) (st : KernelState) :
    ∃ r, mkReq (grantG t' pid (.send chan)) pid chan v = some r ∧
      commitSend (grantG t' pid (.send chan)) st r = sendWire st pid chan v := by
  have hcur : (grantG t' pid (.send chan)).cur pid (.send chan) =
      some (t'.next pid (.send chan)) := by
    simp [grantG, hs.1 pid (.send chan)]
  refine ⟨⟨pid, chan, v, t'.next pid (.send chan)⟩, ?_, ?_⟩
  · simp [mkReq, hcur]
  · simp [commitSend, hcur]

end GenSend

end AxiomVM.Kernel
