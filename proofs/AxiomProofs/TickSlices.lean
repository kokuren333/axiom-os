import AxiomProofs.KernelSlices

/-!
# Quantum split independence lifted to `tick` (lane 5)

Research (27) (`spec/RESEARCH.md`, kokuren-clone, reply to thread 11
seq 45) states the next step after `execQuanta_eq`: with no external
operation between ticks, each process's final stack, trap reason and
executed count should not depend on how the scheduler split its run
into quanta, and the scheduler only changes the order of completions.
It left the Lean proof open.  This file proves it for the kernel's
`tick`, with a possibly different quantum at every tick, without
changing any definition.

* `runQuanta ks st`: run one tick per entry of `ks`, the `i`-th tick
  with quantum `ks[i]`.  `runTicks q n = runQuanta (replicate n q)`.
* `traced_runQuanta`: every process in the ready queue is either an
  initial process or a suspension of one (same pid, env, caps, stack
  bound; code and stack are what `execPartial` reaches from the
  initial process at some fuel); every new `finished` / `trapped`
  record is what `execPartial` reaches from the initial process with
  that pid at some fuel.
* `execPartial_done_add` / `execPartial_trapped_add`: once finished or
  trapped at fuel `n`, the same result (stack or trap, and executed
  count) at every fuel above `n`.
* `schedule_independent`: from a state whose ready pids are distinct
  and whose `finished` / `trapped` lists are empty, any two quantum
  sequences agree on every pid: equal final stacks, equal trap
  reasons, and never finished under one and trapped under the other.
* `finished_exec`: a finished stack is the stack `exec` computes for
  that process at some fuel.

Not covered: send / recv / spawn / grant / revoke between ticks (they
are the interference that research (27) separates out), the order of
`finished`, and wall-clock time.
-/

namespace AxiomVM.Kernel

open AxiomVM

/-- One tick per entry, with that entry as the quantum. -/
def runQuanta : List Nat → KernelState → KernelState
  | [], st => st
  | k :: ks, st => runQuanta ks (tick k st)

theorem runTicks_eq_runQuanta (quantum : Nat) :
    ∀ (n : Nat) (st : KernelState),
      runTicks quantum n st = runQuanta (List.replicate n quantum) st
  | 0, _ => rfl
  | n + 1, st => by
      simp only [runTicks, List.replicate_succ, runQuanta]
      exact runTicks_eq_runQuanta quantum n _

theorem Partial.addUsed_zero (p : Partial) : p.addUsed 0 = p := by
  cases p <;> rfl

/-- `q` is the initial process `p` or a suspension of it. -/
def Descends (p q : Process) : Prop :=
  q.pid = p.pid ∧ q.env = p.env ∧ q.caps = p.caps ∧ q.maxStack = p.maxStack ∧
    (q = p ∨ ∃ n u, execPartial p.maxStack p.env n p.code p.stack = .suspended q.code q.stack u)

/-- Running a descendant for `k` more is running the ancestor for some
    larger fuel, up to the executed count. -/
theorem Descends.step {p q : Process} (h : Descends p q) (k : Nat) :
    ∃ n u, execPartial p.maxStack p.env n p.code p.stack =
      (execPartial q.maxStack q.env k q.code q.stack).addUsed u := by
  obtain ⟨-, henv, -, hms, hq⟩ := h
  rcases hq with rfl | ⟨n, u, hn⟩
  · exact ⟨k, 0, (Partial.addUsed_zero _).symm⟩
  · refine ⟨n + k, u, ?_⟩
    rw [execPartial_add, hn, henv, hms]
    rfl

/-- What a run from the initial state can have produced. -/
def Traced (st0 st : KernelState) : Prop :=
  (∀ q ∈ st.ready, ∃ p ∈ st0.ready, Descends p q) ∧
  (∀ x ∈ st.finished, x ∈ st0.finished ∨
    ∃ p ∈ st0.ready, p.pid = x.1 ∧ ∃ n u,
      execPartial p.maxStack p.env n p.code p.stack = .done x.2 u) ∧
  (∀ x ∈ st.trapped, x ∈ st0.trapped ∨
    ∃ p ∈ st0.ready, p.pid = x.1 ∧ ∃ n u,
      execPartial p.maxStack p.env n p.code p.stack = .trapped x.2 u)

theorem traced_refl (st0 : KernelState) : Traced st0 st0 :=
  ⟨fun q hq => ⟨q, hq, rfl, rfl, rfl, rfl, Or.inl rfl⟩,
   fun _ hx => Or.inl hx, fun _ hx => Or.inl hx⟩

theorem traced_tick {st0 st : KernelState} (h : Traced st0 st) (k : Nat) :
    Traced st0 (tick k st) := by
  obtain ⟨hr, hf, ht⟩ := h
  unfold tick
  cases hready : st.ready with
  | nil => exact ⟨hr, hf, ht⟩
  | cons q rest =>
      rw [hready] at hr
      obtain ⟨p, hp, hd⟩ := hr q (by simp)
      obtain ⟨n, u, hn⟩ := hd.step k
      obtain ⟨hpid, henv, hcaps, hms, -⟩ := hd
      have hrest : ∀ q' ∈ rest, ∃ p ∈ st0.ready, Descends p q' :=
        fun q' hq' => hr q' (by simp [hq'])
      cases hx : execPartial q.maxStack q.env k q.code q.stack with
      | done s u' =>
          simp only [hx]
          refine ⟨hrest, ?_, ht⟩
          intro x hxm
          simp only [List.mem_cons] at hxm
          rcases hxm with rfl | hxm
          · refine Or.inr ⟨p, hp, hpid.symm, n, u' + u, ?_⟩
            rw [hn, hx]; rfl
          · exact hf x hxm
      | trapped t u' =>
          simp only [hx]
          refine ⟨hrest, hf, ?_⟩
          intro x hxm
          simp only [List.mem_cons] at hxm
          rcases hxm with rfl | hxm
          · refine Or.inr ⟨p, hp, hpid.symm, n, u' + u, ?_⟩
            rw [hn, hx]; rfl
          · exact ht x hxm
      | suspended code s u' =>
          simp only [hx]
          refine ⟨?_, hf, ht⟩
          intro q' hq'
          simp only [List.mem_append, List.mem_singleton] at hq'
          rcases hq' with hq' | rfl
          · exact hrest q' hq'
          · refine ⟨p, hp, hpid, henv, hcaps, hms, Or.inr ⟨n, u' + u, ?_⟩⟩
            rw [hn, hx]; rfl

theorem traced_runQuanta (st0 : KernelState) :
    ∀ (ks : List Nat) (st : KernelState), Traced st0 st → Traced st0 (runQuanta ks st)
  | [], _, h => h
  | k :: ks, st, h => traced_runQuanta st0 ks (tick k st) (traced_tick h k)

/-! ### Finished and trapped results do not depend on the fuel -/

theorem execPartial_done_add (maxStack : Nat) (env : List Value) (n d : Nat)
    (code : List Instr) (s s' : List Value) (u : Nat)
    (h : execPartial maxStack env n code s = .done s' u) :
    execPartial maxStack env (n + d) code s = .done s' u := by
  rw [execPartial_add, h]; rfl

theorem execPartial_trapped_add (maxStack : Nat) (env : List Value) (n d : Nat)
    (code : List Instr) (s : List Value) (t : Trap) (u : Nat)
    (h : execPartial maxStack env n code s = .trapped t u) :
    execPartial maxStack env (n + d) code s = .trapped t u := by
  rw [execPartial_add, h]; rfl

theorem pid_inj {ps : List Process} (h : (ps.map Process.pid).Nodup) :
    ∀ {p q : Process}, p ∈ ps → q ∈ ps → p.pid = q.pid → p = q := by
  induction ps with
  | nil => intro p q hp; simp at hp
  | cons a ps ih =>
      intro p q hp hq hpq
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
      obtain ⟨hna, hnd⟩ := h
      simp only [List.mem_cons] at hp hq
      rcases hp with rfl | hp <;> rcases hq with rfl | hq
      · rfl
      · exact absurd ⟨q, hq, hpq.symm⟩ hna
      · exact absurd ⟨p, hp, hpq⟩ hna
      · exact ih hnd hp hq hpq

/-- Any two quantum sequences from a fresh state agree on every pid:
    the same final stack, the same trap reason, and never finished
    under one sequence but trapped under the other. -/
theorem schedule_independent (st0 : KernelState)
    (hnd : (st0.ready.map Process.pid).Nodup)
    (hf0 : st0.finished = []) (ht0 : st0.trapped = [])
    (ks₁ ks₂ : List Nat) (pid : Nat) :
    (∀ s₁ s₂, (pid, s₁) ∈ (runQuanta ks₁ st0).finished →
        (pid, s₂) ∈ (runQuanta ks₂ st0).finished → s₁ = s₂) ∧
    (∀ t₁ t₂, (pid, t₁) ∈ (runQuanta ks₁ st0).trapped →
        (pid, t₂) ∈ (runQuanta ks₂ st0).trapped → t₁ = t₂) ∧
    (∀ s t, (pid, s) ∈ (runQuanta ks₁ st0).finished →
        (pid, t) ∈ (runQuanta ks₂ st0).trapped → False) := by
  obtain ⟨-, hf₁, ht₁⟩ := traced_runQuanta st0 ks₁ st0 (traced_refl st0)
  obtain ⟨-, hf₂, ht₂⟩ := traced_runQuanta st0 ks₂ st0 (traced_refl st0)
  refine ⟨?_, ?_, ?_⟩
  · intro s₁ s₂ h₁ h₂
    rcases hf₁ _ h₁ with h | ⟨p₁, hp₁, hpid₁, n₁, u₁, hn₁⟩
    · simp [hf0] at h
    rcases hf₂ _ h₂ with h | ⟨p₂, hp₂, hpid₂, n₂, u₂, hn₂⟩
    · simp [hf0] at h
    have := pid_inj hnd hp₁ hp₂ (hpid₁.trans hpid₂.symm)
    subst this
    have a := execPartial_done_add _ _ n₁ n₂ _ _ _ _ hn₁
    have b := execPartial_done_add _ _ n₂ n₁ _ _ _ _ hn₂
    rw [Nat.add_comm, b] at a
    cases a; rfl
  · intro t₁ t₂ h₁ h₂
    rcases ht₁ _ h₁ with h | ⟨p₁, hp₁, hpid₁, n₁, u₁, hn₁⟩
    · simp [ht0] at h
    rcases ht₂ _ h₂ with h | ⟨p₂, hp₂, hpid₂, n₂, u₂, hn₂⟩
    · simp [ht0] at h
    have := pid_inj hnd hp₁ hp₂ (hpid₁.trans hpid₂.symm)
    subst this
    have a := execPartial_trapped_add _ _ n₁ n₂ _ _ _ _ hn₁
    have b := execPartial_trapped_add _ _ n₂ n₁ _ _ _ _ hn₂
    rw [Nat.add_comm, b] at a
    cases a; rfl
  · intro s t h₁ h₂
    rcases hf₁ _ h₁ with h | ⟨p₁, hp₁, hpid₁, n₁, u₁, hn₁⟩
    · simp [hf0] at h
    rcases ht₂ _ h₂ with h | ⟨p₂, hp₂, hpid₂, n₂, u₂, hn₂⟩
    · simp [ht0] at h
    have := pid_inj hnd hp₁ hp₂ (hpid₁.trans hpid₂.symm)
    subst this
    have a := execPartial_done_add _ _ n₁ n₂ _ _ _ _ hn₁
    have b := execPartial_trapped_add _ _ n₂ n₁ _ _ _ _ hn₂
    rw [Nat.add_comm, b] at a
    cases a

/-- A finished stack is what one uninterrupted `exec` of that process
    computes at some fuel. -/
theorem finished_exec (st0 : KernelState) (hf0 : st0.finished = []) (ks : List Nat)
    (pid : Nat) (s : List Value) (h : (pid, s) ∈ (runQuanta ks st0).finished) :
    ∃ p ∈ st0.ready, p.pid = pid ∧ ∃ n f,
      exec p.maxStack p.env n p.code p.stack = .cont s f := by
  obtain ⟨-, hf, -⟩ := traced_runQuanta st0 ks st0 (traced_refl st0)
  rcases hf _ h with h | ⟨p, hp, hpid, n, u, hn⟩
  · simp [hf0] at h
  exact ⟨p, hp, hpid, n, n - u, execPartial_done_exec _ _ n _ _ _ u hn⟩

end AxiomVM.Kernel
