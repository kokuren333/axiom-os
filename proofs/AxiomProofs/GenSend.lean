import AxiomProofs.RestorePolicy

/-!
# Lane 5: per-capability generations, checked again at send commit (thread 11 seq 129)

Ren-approved direction (thread 11 seq 129, post 240): a request made
before a revocation must not come back to life after a re-grant.
`RestorePolicy` alone cannot do this: after a legitimate re-grant the
old `S` has the same capabilities as `R` and passes (seq 126).

Model, lane 5's part only (proofs side; the kernel, the restore entry
and the public send are not changed; wiring and the spec order are
lane 2's, `spec/KERNEL.md`):

* `GenTable`: the authoritative record kept outside the snapshot.
  For each key (holder pid, capability) it has the live generation
  (`cur`, `none` when not held) and the next unused one (`next`).
  `GenTable.WF`: a live generation is below `next`.
* `grantG` gives a fresh generation (`next`) when the key is not live;
  `revokeG` clears it; `next` never goes down, so a generation is
  never reused.  Other keys are untouched.
* `mkReq`: the trusted side binds the request to the generation live
  when it is made; a caller cannot choose it.
* `commitSend`: one transition that checks the generation and runs the
  existing `sendWire` (capability, capacity, channel limit, wire
  range unchanged).  `commitStep` keeps the state on refusal.

Theorems:
* `commitSend_of_mkReq`: a request made now commits exactly when
  `sendWire` does (success keeps the existing conditions);
* `commitStep_refused_keeps`: refusal leaves the state, so the queue,
  unchanged;
* `commit_after_revoke`: once the key is revoked after the request,
  no sequence of later grants/revokes makes it commit again (covers
  revoke, revoke→re-grant, and repeated cycles);
* `commit_unrelated`: operations on other keys do not change the
  verdict (non-interference);
* `fresh_after_regrant`: after revoke→re-grant a new request commits
  exactly when `sendWire` does;
* `pendingFresh` / `checkRestoreGen`: restore keeps `checkRestorePolicy`
  and additionally refuses pending requests whose generation is not
  live; with no pending requests it is `checkRestorePolicy`
  (the legitimate `T` is not refused wholesale).

Not covered: persistence of `GenTable` across a host restart, a finite
generation counter (here `Nat`, never wraps), agreement between
`GenTable` and the `caps` lists of the kernel state, receive and other
operations, external I/O after commit.
-/

namespace AxiomVM.Kernel

open AxiomVM

namespace GenSend

open RestorePolicy

/-- The authoritative generation record, outside the snapshot. -/
structure GenTable where
  cur : Nat → Cap → Option Nat
  next : Nat → Cap → Nat

def GenTable.WF (t : GenTable) : Prop :=
  ∀ pid c g, t.cur pid c = some g → g < t.next pid c

/-- Grant: a fresh generation if the key is not live. -/
def grantG (t : GenTable) (pid : Nat) (c : Cap) : GenTable :=
  match t.cur pid c with
  | some _ => t
  | none =>
      { cur := fun p d => if p = pid ∧ d = c then some (t.next pid c) else t.cur p d
        next := fun p d => if p = pid ∧ d = c then t.next pid c + 1 else t.next p d }

/-- Revoke: the live generation of this key only becomes invalid. -/
def revokeG (t : GenTable) (pid : Nat) (c : Cap) : GenTable :=
  { t with cur := fun p d => if p = pid ∧ d = c then none else t.cur p d }

inductive GenOp where
  | grant (pid : Nat) (c : Cap)
  | revoke (pid : Nat) (c : Cap)
deriving DecidableEq, Repr

def GenOp.key : GenOp → Nat × Cap
  | .grant p c => (p, c)
  | .revoke p c => (p, c)

def GenOp.apply (t : GenTable) : GenOp → GenTable
  | .grant p c => grantG t p c
  | .revoke p c => revokeG t p c

def applyOps (t : GenTable) (ops : List GenOp) : GenTable := ops.foldl GenOp.apply t

/-- A send request with the generation bound by the trusted side. -/
structure SendReq where
  pid : Nat
  chan : Nat
  v : Value
  gen : Nat
deriving DecidableEq, Repr

def mkReq (t : GenTable) (pid chan : Nat) (v : Value) : Option SendReq :=
  (t.cur pid (.send chan)).map fun g => ⟨pid, chan, v, g⟩

/-- Commit: the generation check and the queue update in one step. -/
def commitSend (t : GenTable) (st : KernelState) (r : SendReq) : Option KernelState :=
  if t.cur r.pid (.send r.chan) = some r.gen then sendWire st r.pid r.chan r.v else none

def commitStep (t : GenTable) (st : KernelState) (r : SendReq) : KernelState × Bool :=
  match commitSend t st r with
  | some st' => (st', true)
  | none => (st, false)

theorem commitStep_refused_keeps {t : GenTable} {st : KernelState} {r : SendReq}
    (h : (commitStep t st r).2 = false) : (commitStep t st r).1 = st := by
  unfold commitStep at *
  cases hc : commitSend t st r <;> simp [hc] at h ⊢

theorem commitStep_boxes_of_refused {t : GenTable} {st : KernelState} {r : SendReq}
    (h : (commitStep t st r).2 = false) : (commitStep t st r).1.boxes = st.boxes := by
  rw [commitStep_refused_keeps h]

theorem mkReq_some {t : GenTable} {pid chan : Nat} {v : Value} {r : SendReq}
    (h : mkReq t pid chan v = some r) :
    r.pid = pid ∧ r.chan = chan ∧ r.v = v ∧ t.cur pid (.send chan) = some r.gen := by
  unfold mkReq at h
  cases hc : t.cur pid (.send chan) with
  | none => simp [hc] at h
  | some g =>
      simp only [hc, Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨rfl, rfl, rfl, rfl⟩

/-- A request made now commits exactly when the existing send does. -/
theorem commitSend_of_mkReq {t : GenTable} {st : KernelState} {pid chan : Nat} {v : Value}
    {r : SendReq} (h : mkReq t pid chan v = some r) :
    commitSend t st r = sendWire st pid chan v := by
  obtain ⟨hp, hc, hv, hg⟩ := mkReq_some h
  subst hp hc hv
  simp [commitSend, hg]

/-- `next` never decreases. -/
theorem next_mono_apply (t : GenTable) (op : GenOp) (p : Nat) (d : Cap) :
    t.next p d ≤ (op.apply t).next p d := by
  cases op with
  | grant q c =>
      simp only [GenOp.apply, grantG]
      split
      · exact Nat.le_refl _
      · simp only
        split
        · rename_i h; obtain ⟨rfl, rfl⟩ := h; omega
        · exact Nat.le_refl _
  | revoke q c => exact Nat.le_refl _

theorem next_mono (t : GenTable) (ops : List GenOp) (p : Nat) (d : Cap) :
    t.next p d ≤ (applyOps t ops).next p d := by
  induction ops generalizing t with
  | nil => exact Nat.le_refl _
  | cons op ops ih =>
      exact Nat.le_trans (next_mono_apply t op p d) (ih (op.apply t))

/-- After the key was revoked: `next` is above `g`, and any live
    generation of the key is above `g`. -/
def Dead (g : Nat) (p : Nat) (d : Cap) (t : GenTable) : Prop :=
  g < t.next p d ∧ ∀ g', t.cur p d = some g' → g < g'

theorem dead_apply {g p : Nat} {d : Cap} {t : GenTable} (h : Dead g p d t) (op : GenOp) :
    Dead g p d (op.apply t) := by
  obtain ⟨hn, hc⟩ := h
  cases op with
  | grant q c =>
      simp only [GenOp.apply, grantG]
      split
      · exact ⟨hn, hc⟩
      · rename_i hnone
        by_cases hk : p = q ∧ d = c
        · obtain ⟨rfl, rfl⟩ := hk
          refine ⟨by simp; omega, ?_⟩
          intro g' hg'
          simp only [and_self, ↓reduceIte, Option.some.injEq] at hg'
          omega
        · refine ⟨by simp [hk]; exact hn, ?_⟩
          intro g' hg'
          simp only [hk, ↓reduceIte] at hg'
          exact hc g' hg'
  | revoke q c =>
      simp only [GenOp.apply, revokeG]
      refine ⟨hn, ?_⟩
      intro g' hg'
      by_cases hk : p = q ∧ d = c
      · simp [hk] at hg'
      · simp only [hk, ↓reduceIte] at hg'
        exact hc g' hg'

theorem dead_ops {g p : Nat} {d : Cap} {t : GenTable} (h : Dead g p d t) (ops : List GenOp) :
    Dead g p d (applyOps t ops) := by
  induction ops generalizing t with
  | nil => exact h
  | cons op ops ih => exact ih (dead_apply h op)

/-- Once the key of a request is revoked after the request was made,
    no later grants or revokes make it commit: it is refused after a
    revoke, after revoke→re-grant, and after any number of cycles. -/
theorem commit_after_revoke {t : GenTable} (hwf : t.WF) {pid chan : Nat} {v : Value}
    {r : SendReq} (hr : mkReq t pid chan v = some r) (pre post : List GenOp)
    (st : KernelState) :
    commitSend (applyOps t (pre ++ GenOp.revoke pid (.send chan) :: post)) st r = none := by
  obtain ⟨hp, hc, -, hg⟩ := mkReq_some hr
  have hlt : r.gen < (applyOps t pre).next pid (.send chan) :=
    Nat.lt_of_lt_of_le (hwf _ _ _ hg) (next_mono t pre _ _)
  have hdead : Dead r.gen pid (.send chan) ((GenOp.revoke pid (.send chan)).apply (applyOps t pre)) := by
    refine ⟨hlt, ?_⟩
    intro g' hg'
    simp [GenOp.apply, revokeG] at hg'
  have hfin := dead_ops hdead post
  have happ : applyOps t (pre ++ GenOp.revoke pid (.send chan) :: post) =
      applyOps ((GenOp.revoke pid (.send chan)).apply (applyOps t pre)) post := by
    simp [applyOps, List.foldl_append]
  rw [happ]
  unfold commitSend
  rw [hp, hc]
  have : (applyOps ((GenOp.revoke pid (.send chan)).apply (applyOps t pre)) post).cur pid
      (.send chan) ≠ some r.gen := by
    intro h; have := hfin.2 _ h; omega
  simp [this]

/-- Operations on other keys leave a key's live generation as it was. -/
theorem cur_unrelated (t : GenTable) (ops : List GenOp) (p : Nat) (d : Cap)
    (h : ∀ op ∈ ops, op.key ≠ (p, d)) : (applyOps t ops).cur p d = t.cur p d := by
  induction ops generalizing t with
  | nil => rfl
  | cons op ops ih =>
      have hop := h op (List.mem_cons_self ..)
      rw [show applyOps t (op :: ops) = applyOps (op.apply t) ops from rfl,
        ih (op.apply t) (fun o ho => h o (List.mem_cons_of_mem _ ho))]
      cases op with
      | grant q c =>
          simp only [GenOp.key, ne_eq, Prod.mk.injEq] at hop
          simp only [GenOp.apply, grantG]
          split
          · rfl
          · simp only
            have : ¬ (p = q ∧ d = c) := fun ⟨h1, h2⟩ => hop ⟨h1.symm, h2.symm⟩
            simp [this]
      | revoke q c =>
          simp only [GenOp.key, ne_eq, Prod.mk.injEq] at hop
          simp only [GenOp.apply, revokeG]
          have : ¬ (p = q ∧ d = c) := fun ⟨h1, h2⟩ => hop ⟨h1.symm, h2.symm⟩
          simp [this]

/-- Non-interference: updates of other keys do not change the verdict. -/
theorem commit_unrelated (t : GenTable) (st : KernelState) (r : SendReq) (ops : List GenOp)
    (h : ∀ op ∈ ops, op.key ≠ (r.pid, .send r.chan)) :
    commitSend (applyOps t ops) st r = commitSend t st r := by
  unfold commitSend
  rw [cur_unrelated t ops _ _ h]

/-- After revoke→re-grant a new request is allowed exactly when the
    existing send is. -/
theorem fresh_after_regrant (t : GenTable) (pid chan : Nat) (v : Value) (st : KernelState) :
    ∃ r, mkReq (grantG (revokeG t pid (.send chan)) pid (.send chan)) pid chan v = some r ∧
      commitSend (grantG (revokeG t pid (.send chan)) pid (.send chan)) st r =
        sendWire st pid chan v := by
  have hcur : (grantG (revokeG t pid (.send chan)) pid (.send chan)).cur pid (.send chan)
      = some (t.next pid (.send chan)) := by
    simp [grantG, revokeG]
  refine ⟨⟨pid, chan, v, t.next pid (.send chan)⟩, by simp [mkReq, hcur], ?_⟩
  exact commitSend_of_mkReq (by simp [mkReq, hcur])

/-- `grantG` and `revokeG` keep `WF`. -/
theorem wf_apply {t : GenTable} (h : t.WF) (op : GenOp) : (op.apply t).WF := by
  intro p d g hg
  cases op with
  | grant q c =>
      simp only [GenOp.apply, grantG] at hg ⊢
      split at hg
      · rename_i heq; rw [heq] at *; exact h p d g hg
      · rename_i heq
        rw [heq] at *
        simp only at hg ⊢
        by_cases hk : p = q ∧ d = c
        · obtain ⟨rfl, rfl⟩ := hk
          simp at hg ⊢; omega
        · simp only [hk, ↓reduceIte] at hg ⊢
          exact h p d g hg
  | revoke q c =>
      simp only [GenOp.apply, revokeG] at hg ⊢
      by_cases hk : p = q ∧ d = c
      · simp [hk] at hg
      · simp only [hk, ↓reduceIte] at hg
        exact h p d g hg

theorem wf_ops {t : GenTable} (h : t.WF) (ops : List GenOp) : (applyOps t ops).WF := by
  induction ops generalizing t with
  | nil => exact h
  | cons op ops ih => exact ih (wf_apply h op)

/-- Pending requests restored with the snapshot are all live. -/
def pendingFresh (t : GenTable) (reqs : List SendReq) : Bool :=
  reqs.all fun r => decide (t.cur r.pid (.send r.chan) = some r.gen)

/-- Restore: the existing policy check, plus live pending requests. -/
def checkRestoreGen (bootCap bootCh : Nat) (st0 : KernelState) (pol : CapPolicy)
    (t : GenTable) (st : KernelState) (reqs : List SendReq) : Bool :=
  checkRestorePolicy bootCap bootCh st0 pol st && pendingFresh t reqs

theorem checkRestoreGen_nil (bootCap bootCh : Nat) (st0 : KernelState) (pol : CapPolicy)
    (t : GenTable) (st : KernelState) :
    checkRestoreGen bootCap bootCh st0 pol t st [] = checkRestorePolicy bootCap bootCh st0 pol st := by
  simp [checkRestoreGen, pendingFresh]

theorem checkRestoreGen_sound {bootCap bootCh : Nat} {st0 st : KernelState} {pol : CapPolicy}
    {t : GenTable} {reqs : List SendReq}
    (h : checkRestoreGen bootCap bootCh st0 pol t st reqs = true) :
    checkRestorePolicy bootCap bootCh st0 pol st = true ∧
      ∀ r ∈ reqs, t.cur r.pid (.send r.chan) = some r.gen := by
  simp only [checkRestoreGen, pendingFresh, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at h
  exact h

/-- A pending request that passed the restore check commits exactly when
    the existing send does, if nothing changed its key in between. -/
theorem commit_of_restored {t : GenTable} {r : SendReq} {st : KernelState}
    (h : t.cur r.pid (.send r.chan) = some r.gen) :
    commitSend t st r = sendWire st r.pid r.chan r.v := by
  simp [commitSend, h]

end GenSend

end AxiomVM.Kernel
