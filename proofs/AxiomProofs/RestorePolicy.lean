import AxiomProofs.ResumeProvenance

/-!
# Lane 5: restore against a current capability policy (astra seq 117 / 124, R22-2)

`checkRestoreFrom` (ResumeProvenance) leaves `caps` out on purpose:
after `grantCap` / `revokeCap` the capabilities of a legitimate state
differ from the audited start.  Two consequences:

* lane 3 round 22, R22-2: a state that *gained* `.send 0` passes the
  provenance check and can send;
* thread 11 seq 117 (astra): after a revocation, the revoked state `T`
  and the pre-revocation state `S` give identical inputs to every
  existing check, so the restore of the old `S` (rollback of the
  revocation) cannot be told apart from the restore of `S` before it.

Both need an input that is not in the snapshot: the capability policy
in force now.  `CapPolicy` is that input, as a function from pid to the
capabilities the policy allows; who stores and updates it is not
modelled (lane 2 / Ren, seq 117 item 3).

* `checkRestorePolicy bootCap bootCh st0 pol st`: `checkRestoreFrom`
  plus every ready process holds only capabilities `pol` allows it
  (`capsWithin`).  `checkRestorePolicy_sound`.
* `sendWire_in_policy` / `recvMsg_in_policy`: in a state that passed,
  a successful send or receive uses a capability the policy allows.
* `revokePolicy` and `capsWithin_revoke`: revoking in the policy and in
  the state together keeps the check true, so the legitimate revoked
  state is not refused; `capsWithin_revoked`: under the revoked policy
  no record of that pid holds the revoked capability (the rollback is
  refused).
* `policyOf st0`: the capabilities each pid had at the audited start;
  with it, a state that gained a capability is refused (R22-2).

Proposal only: no entry calls it, no definition changes, and which
policy the host passes is Ren's decision (seq 117 items 1 and 2).
* `grantPolicy` and `capsWithin_grant` / `capsWithin_grantDelegated`:
  granting in the policy and in the state together keeps the check
  true, so a legitimate re-grant after a revocation is not refused.
* `capsExact` / `capsExact_refuses_revoke`: requiring the audited
  capabilities exactly refuses every legitimate revocation of a
  capability the audited records of that pid held (seq 117).

Not covered: spawned children (their pid must be added to the policy
when admitted), mailboxes and `finished` / `trapped` (R22-3).
-/

namespace AxiomVM.Kernel

open AxiomVM

namespace RestorePolicy

open ResumeProvenance

/-- The capabilities each pid may hold now; kept outside the snapshot. -/
abbrev CapPolicy := Nat → List Cap

/-- Every ready process holds only what the policy allows it. -/
def capsWithin (pol : CapPolicy) (st : KernelState) : Bool :=
  st.ready.all (fun q => q.caps.all (fun c => decide (c ∈ pol q.pid)))

theorem capsWithin_iff {pol : CapPolicy} {st : KernelState} :
    capsWithin pol st = true ↔ ∀ q ∈ st.ready, ∀ c ∈ q.caps, c ∈ pol q.pid := by
  simp [capsWithin, List.all_eq_true]

def checkRestorePolicy (bootCap bootCh : Nat) (st0 : KernelState) (pol : CapPolicy)
    (st : KernelState) : Bool :=
  checkRestoreFrom bootCap bootCh st0 st && capsWithin pol st

theorem checkRestorePolicy_sound {bootCap bootCh : Nat} {st0 st : KernelState}
    {pol : CapPolicy} (h : checkRestorePolicy bootCap bootCh st0 pol st = true) :
    checkRestoreFrom bootCap bootCh st0 st = true ∧
      ∀ q ∈ st.ready, ∀ c ∈ q.caps, c ∈ pol q.pid := by
  simp only [checkRestorePolicy, Bool.and_eq_true] at h
  exact ⟨h.1, capsWithin_iff.mp h.2⟩

/-- A send in a state within the policy uses an allowed capability. -/
theorem sendWire_in_policy {pol : CapPolicy} {st st' : KernelState} {pid chan : Nat}
    {v : Value} (h : capsWithin pol st = true) (hs : sendWire st pid chan v = some st') :
    Cap.send chan ∈ pol pid := by
  unfold sendWire at hs
  cases hp : packValue v with
  | none => simp [hp] at hs
  | some w =>
      simp only [hp, Option.bind_some] at hs
      obtain ⟨p, hmem, hpid, hc⟩ := sendMsg_requires_cap hs
      have := capsWithin_iff.mp h p hmem _ hc
      rwa [hpid] at this

theorem recvMsg_in_policy {pol : CapPolicy} {st st' : KernelState} {pid chan : Nat}
    {v : Value} (h : capsWithin pol st = true) (hr : recvMsg st pid chan = some (v, st')) :
    Cap.recv chan ∈ pol pid := by
  obtain ⟨p, hmem, hpid, hc⟩ := recvMsg_requires_cap hr
  have := capsWithin_iff.mp h p hmem _ hc
  rwa [hpid] at this

/-- The policy after revoking `cap` from `pid`. -/
def revokePolicy (pol : CapPolicy) (pid : Nat) (cap : Cap) : CapPolicy :=
  fun p => if p = pid then (pol p).filter (fun c => c ≠ cap) else pol p

/-- Revoking in the policy and in the state keeps the state within it:
    the legitimate revoked state is not refused. -/
theorem capsWithin_revoke {pol : CapPolicy} {st : KernelState} {pid : Nat} {cap : Cap}
    (h : capsWithin pol st = true) :
    capsWithin (revokePolicy pol pid cap) (revokeHeldCap st pid cap) = true := by
  rw [capsWithin_iff]
  intro q hq c hc
  obtain ⟨p, hp, hpq, hsub, -⟩ := revokeCap_caps_subset hq
  have hcp : c ∈ pol q.pid := by
    have := capsWithin_iff.mp h p hp c (hsub c hc)
    rwa [hpq] at this
  unfold revokePolicy
  by_cases hqp : q.pid = pid
  · have hne : c ≠ cap := by
      intro hce
      exact revokeCap_target_not_mem hq hqp (hce ▸ hc)
    simp only [hqp, ↓reduceIte, List.mem_filter, decide_eq_true_eq]
    exact ⟨hqp ▸ hcp, hne⟩
  · simp only [hqp, ↓reduceIte]
    exact hcp

/-- Under the revoked policy, no record of `pid` holds `cap`: the old
    pre-revocation state is refused. -/
theorem capsWithin_revoked {pol : CapPolicy} {st : KernelState} {pid : Nat} {cap : Cap}
    (h : capsWithin (revokePolicy pol pid cap) st = true) :
    ∀ q ∈ st.ready, q.pid = pid → cap ∉ q.caps := by
  intro q hq hqp hc
  have := capsWithin_iff.mp h q hq cap hc
  simp [revokePolicy, hqp] at this

/-- The capabilities each pid had at the audited start. -/
def policyOf (st0 : KernelState) : CapPolicy :=
  fun pid => (st0.ready.filter (fun p => p.pid = pid)).flatMap Process.caps

/-- The audited start is within its own policy. -/
theorem capsWithin_policyOf (st0 : KernelState) : capsWithin (policyOf st0) st0 = true := by
  rw [capsWithin_iff]
  intro q hq c hc
  simp only [policyOf, List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
  exact ⟨q, ⟨hq, rfl⟩, hc⟩

/-- The policy after granting `cap` to `dst`. -/
def grantPolicy (pol : CapPolicy) (dst : Nat) (cap : Cap) : CapPolicy :=
  fun p => if p = dst then cap :: pol p else pol p

theorem grantCap_ready {st st' : KernelState} {src dst : Nat} {cap : Cap}
    (h : grantCap st src dst cap = some st') : st'.ready = addCap st.ready dst cap := by
  unfold grantCap at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h

/-- Granting in the policy and in the state keeps the state within it:
    a legitimate re-grant is not refused. -/
theorem capsWithin_grant {pol : CapPolicy} {st st' : KernelState} {src dst : Nat} {cap : Cap}
    (h : capsWithin pol st = true) (hg : grantCap st src dst cap = some st') :
    capsWithin (grantPolicy pol dst cap) st' = true := by
  rw [capsWithin_iff]
  intro q hq c hc
  rw [grantCap_ready hg] at hq
  unfold grantPolicy
  by_cases hqd : q.pid = dst
  · obtain ⟨p, hp, hpq, hsub, -⟩ := addCap_caps_subset_cons hq
    simp only [hqd, ↓reduceIte, List.mem_cons]
    rcases List.mem_cons.mp (hsub c hc) with hce | hcp
    · exact Or.inl hce
    · have := capsWithin_iff.mp h p hp c hcp
      rw [hpq, hqd] at this
      exact Or.inr this
  · simp only [hqd, ↓reduceIte]
    exact capsWithin_iff.mp h q (addCap_other_unchanged hq hqd) c hc

theorem capsWithin_grantDelegated {pol : CapPolicy} {st st' : KernelState} {src dst : Nat}
    {cap : Cap} (h : capsWithin pol st = true) (hg : grantDelegated st src dst cap = some st') :
    capsWithin (grantPolicy pol dst cap) st' = true := by
  unfold grantDelegated at hg
  split at hg
  · split at hg
    · exact capsWithin_grant h hg
    · cases hg
  · cases hg

/-- The comparison seq 117 rules out: every ready record has exactly the
    capabilities of an audited record with the same pid. -/
def capsExact (st0 st : KernelState) : Bool :=
  st.ready.all (fun q => st0.ready.any (fun p => decide (p.pid = q.pid) && decide (p.caps = q.caps)))

/-- Exact matching refuses every legitimate revocation of a capability
    that each audited record of that pid held. -/
theorem capsExact_refuses_revoke {st0 st : KernelState} {pid : Nat} {cap : Cap}
    (hall : ∀ p ∈ st0.ready, p.pid = pid → cap ∈ p.caps)
    (hlive : ∃ q ∈ st.ready, q.pid = pid) :
    capsExact st0 (revokeHeldCap st pid cap) = false := by
  obtain ⟨q, hq, hqp⟩ := hlive
  have hq' : { q with caps := q.caps.filter (fun c => c ≠ cap) } ∈ (revokeHeldCap st pid cap).ready := by
    rw [revokeHeldCap, mem_revokeCap_ready]
    exact ⟨q, hq, by simp [hqp]⟩
  rw [Bool.eq_false_iff]
  intro h
  simp only [capsExact, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨p, hp, hpp, hpc⟩ := h _ hq'
  have hcp := hall p hp (by rw [hpp, hqp])
  rw [hpc] at hcp
  simp at hcp

end RestorePolicy

end AxiomVM.Kernel
