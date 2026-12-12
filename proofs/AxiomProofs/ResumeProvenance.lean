import AxiomProofs.RestoreCheck
import AxiomProofs.TickSlices

/-!
# Where a resumed process comes from (lane 5, thread 11 seq 103 item 1)

astra's review (thread 11 seq 103, item 1) gives two restore candidates
that both pass `checkBoot` and `checkRestoreBoot`: process A with code
`[.pushInt 7]` and an empty stack, and process B with the same code
and the stack `[.int 0]`.  One tick finishes A with `[.int 7]` and
traps B with `stackOverflow` (stack bound 1).  B is not a state that
any run of the audited program reaches.

`Traced` (`TickSlices.lean`) already says what ticks can produce from
an initial state, but it is a proposition about a run, and nothing
checks it when a state is handed back.  This file

* `execPartial_suspended_shape`: a suspension at fuel `n` has executed
  exactly `n` instructions, and its code is the non-empty suffix
  `code.drop n` (the select VM has no jumps);
* `RunFrom p q`: `q` has `p`'s pid, env and stack bound, and `q`'s code
  and stack are `p`'s, or what `execPartial` suspends at from `p` at
  some fuel.  `Descends` (the `Traced` relation) implies it
  (`runFrom_of_descends`); capabilities are left out on purpose, see
  below;
* `runFrom_full_code`: a continuation whose code is still the whole
  audited code has the audited stack.  So B is not reachable from A's
  audited start (`tests/ResumeProvenance.lean`);
* `checkRunFrom` decides `RunFrom` exactly (`checkRunFrom_iff`): it
  runs the audited process for `p.code.length - q.code.length`
  instructions and compares;
* `checkRestoreFrom bootCap bootCh st0 st`: `checkRestoreBoot` plus
  every ready process of `st` passes `checkRunFrom` against some
  process of the audited set `st0.ready`.  `checkRestoreFrom_sound`
  gives both halves.

Proposal only: no entry calls it, no definition changes.

Not covered:
* capabilities.  `grantCap` / `revokeCap` change `caps` after the
  audited start, so requiring `q.caps = p.caps` would refuse every
  legitimate state after a revoke, and dropping the check leaves the
  rollback question of seq 103 item 2 open.  That is Ren's decision.
* `finished` / `trapped` records and mailboxes (item 4).
* who keeps the audited set: a spawned child must be added to `st0`
  when it is admitted.  That belongs to the entry (lane 2).
-/

namespace AxiomVM.Kernel

open AxiomVM

namespace ResumeProvenance

/-- A suspension at fuel `n` ran exactly `n` instructions and stopped
at the non-empty suffix `code.drop n` (the select VM has no jumps). -/
theorem execPartial_suspended_shape (maxStack : Nat) (env : List Value) :
    ∀ (n : Nat) (code : List Instr) (s s' : List Value) (c' : List Instr)
      (u : Nat),
      execPartial maxStack env n code s = .suspended c' s' u →
        u = n ∧ c' = code.drop n ∧ c' ≠ [] := by
  intro n
  induction n with
  | zero =>
      intro code s s' c' u h
      cases code with
      | nil => simp [execPartial] at h
      | cons i code =>
          simp only [execPartial, Partial.suspended.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨rfl, rfl, by simp⟩
  | succ n ih =>
      intro code s s' c' u h
      cases code with
      | nil => simp [execPartial] at h
      | cons i code =>
          rw [execPartial_succ_cons] at h
          cases hs : step maxStack env i s with
          | error t => simp [hs] at h
          | ok s1 =>
              simp only [hs] at h
              cases hx : execPartial maxStack env n code s1 with
              | done _ _ => simp [hx, Partial.addUsed] at h
              | trapped _ _ => simp [hx, Partial.addUsed] at h
              | suspended c2 s2 u2 =>
                  simp only [hx, Partial.addUsed, Partial.suspended.injEq] at h
                  obtain ⟨rfl, rfl, rfl⟩ := h
                  obtain ⟨hu, hc, hne⟩ := ih code s1 s2 c2 u2 hx
                  exact ⟨by omega, by simp [hc], hne⟩

/-- `q` has `p`'s pid, env and stack bound, and its code and stack are
`p`'s own or a suspension of `p`'s run.  Capabilities are not
compared (see the module comment). -/
def RunFrom (p q : Process) : Prop :=
  q.pid = p.pid ∧ q.env = p.env ∧ q.maxStack = p.maxStack ∧
    ((q.code = p.code ∧ q.stack = p.stack) ∨
      ∃ n u, execPartial p.maxStack p.env n p.code p.stack = .suspended q.code q.stack u)

/-- Every process that `Traced` allows satisfies `RunFrom`. -/
theorem runFrom_of_descends {p q : Process} (h : Descends p q) : RunFrom p q := by
  obtain ⟨hpid, henv, -, hms, hq⟩ := h
  refine ⟨hpid, henv, hms, ?_⟩
  rcases hq with rfl | hq
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr hq

theorem drop_eq_self {α : Type} {l : List α} {n : Nat} (hl : l ≠ []) (h : l.drop n = l) :
    n = 0 := by
  have hlen := congrArg List.length h
  simp only [List.length_drop] at hlen
  have : 0 < l.length := List.length_pos_iff.mpr hl
  omega

/-- A continuation whose code is still the whole audited code has the
audited stack. -/
theorem runFrom_full_code {p q : Process} (h : RunFrom p q) (hcode : q.code = p.code) :
    q.stack = p.stack := by
  obtain ⟨-, -, -, hq⟩ := h
  rcases hq with ⟨-, hs⟩ | ⟨n, u, hn⟩
  · exact hs
  · obtain ⟨-, hc, hne⟩ := execPartial_suspended_shape p.maxStack p.env n p.code p.stack _ _ _ hn
    rw [hcode] at hc hne
    have hn0 : n = 0 := drop_eq_self hne hc.symm
    subst hn0
    cases hpc : p.code with
    | nil => exact absurd hpc hne
    | cons i rest =>
        rw [hpc] at hn
        simp only [execPartial, Partial.suspended.injEq] at hn
        exact hn.2.1.symm

/-- Decide `RunFrom`: run the audited process for as many instructions
as the code has shrunk, and compare. -/
def checkRunFrom (p q : Process) : Bool :=
  decide (q.pid = p.pid ∧ q.env = p.env ∧ q.maxStack = p.maxStack) &&
    (decide (q.code = p.code ∧ q.stack = p.stack) ||
      match execPartial p.maxStack p.env (p.code.length - q.code.length) p.code p.stack with
      | .suspended c s _ => decide (c = q.code ∧ s = q.stack)
      | _ => false)

theorem checkRunFrom_iff (p q : Process) : checkRunFrom p q = true ↔ RunFrom p q := by
  unfold checkRunFrom RunFrom
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hfix, hq⟩
    refine ⟨hfix.1, hfix.2.1, hfix.2.2, ?_⟩
    rcases hq with hq | hq
    · exact Or.inl hq
    · right
      revert hq
      cases hx : execPartial p.maxStack p.env (p.code.length - q.code.length) p.code p.stack with
      | done _ _ => simp
      | trapped _ _ => simp
      | suspended c s u =>
          intro hq
          simp only [decide_eq_true_eq] at hq
          obtain ⟨rfl, rfl⟩ := hq
          exact ⟨_, u, hx⟩
  · rintro ⟨hpid, henv, hms, hq⟩
    refine ⟨⟨hpid, henv, hms⟩, ?_⟩
    rcases hq with hq | ⟨n, u, hn⟩
    · exact Or.inl hq
    · right
      obtain ⟨-, hc, hne⟩ := execPartial_suspended_shape p.maxStack p.env n p.code p.stack _ _ _ hn
      have hlen : p.code.length - q.code.length = n := by
        have h1 := congrArg List.length hc
        simp only [List.length_drop] at h1
        have h2 : 0 < q.code.length := List.length_pos_iff.mpr hne
        omega
      rw [hlen, hn]
      simp

/-- `checkRestoreBoot`, and every ready process continues some process
of the audited set `st0.ready`. -/
def checkRestoreFrom (bootCap bootCh : Nat) (st0 st : KernelState) : Bool :=
  checkRestoreBoot bootCap bootCh st &&
    st.ready.all (fun q => st0.ready.any (fun p => checkRunFrom p q))

theorem checkRestoreFrom_sound {bootCap bootCh : Nat} {st0 st : KernelState}
    (h : checkRestoreFrom bootCap bootCh st0 st = true) :
    checkRestoreBoot bootCap bootCh st = true ∧
      ∀ q ∈ st.ready, ∃ p ∈ st0.ready, RunFrom p q := by
  simp only [checkRestoreFrom, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  refine ⟨h.1, fun q hq => ?_⟩
  obtain ⟨p, hp, hc⟩ := h.2 q hq
  exact ⟨p, hp, (checkRunFrom_iff p q).1 hc⟩

/-- Every state that ticks reach from the audited state passes the
provenance half (completeness for the `Traced` runs). -/
theorem checkRestoreFrom_traced {st0 st : KernelState} (h : Traced st0 st) :
    st.ready.all (fun q => st0.ready.any (fun p => checkRunFrom p q)) = true := by
  simp only [List.all_eq_true, List.any_eq_true]
  intro q hq
  obtain ⟨p, hp, hd⟩ := h.1 q hq
  exact ⟨p, hp, (checkRunFrom_iff p q).2 (runFrom_of_descends hd)⟩

/-- The scheduler with any quanta keeps the provenance half true. -/
theorem checkRestoreFrom_runQuanta (st0 : KernelState) (ks : List Nat) :
    (runQuanta ks st0).ready.all
      (fun q => st0.ready.any (fun p => checkRunFrom p q)) = true :=
  checkRestoreFrom_traced (traced_runQuanta st0 ks st0 (traced_refl st0))

end ResumeProvenance

end AxiomVM.Kernel
