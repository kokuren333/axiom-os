import AxiomVM.Kernel

/-!
# Quantum additivity of the kernel's partial execution (lane 5)

`AxiomVM.execPartial` (lane 2, `src/AxiomVM/Kernel.lean`) runs a process
for one scheduler quantum and keeps the remaining code on suspension.
The kernel file proves that a completed partial run agrees with `exec`
(`execPartial_done_exec`).  This file adds the counterpart of thread 13's
`runSlices_eq` for the select VM, without changing any definition:

* `execPartial_add`: a quantum of `a + b` gives the same result as a
  quantum of `a` followed, if suspended, by a quantum of `b` on the
  remaining code; the executed counts add up.
* `execQuanta_eq`: for any list of quanta `q₁, …, qₙ`, resuming after
  every suspension gives the same `Partial` as one quantum of
  `q₁ + ⋯ + qₙ`: final stack, trap reason, remaining code and the total
  executed count do not depend on how the instructions were split into
  quanta.

So for one process, round-robin scheduling with any quantum sizes
computes exactly what one uninterrupted run with the summed fuel
computes.  This file says nothing about `tick` itself, IPC or other
processes.
-/

namespace AxiomVM.Kernel

open AxiomVM

/-- Add `k` to the executed count. -/
def Partial.addUsed (k : Nat) : Partial → Partial
  | .done s u => .done s (u + k)
  | .suspended c s u => .suspended c s (u + k)
  | .trapped t u => .trapped t (u + k)

/-- Give a suspended partial run one more quantum `b`; finished and
trapped runs stay as they are. -/
def Partial.resumeWith (maxStack : Nat) (env : List Value) (b : Nat) : Partial → Partial
  | .done s u => .done s u
  | .suspended c s u => (execPartial maxStack env b c s).addUsed u
  | .trapped t u => .trapped t u

theorem Partial.addUsed_addUsed (p : Partial) (j k : Nat) :
    (p.addUsed j).addUsed k = p.addUsed (j + k) := by
  cases p <;> simp [Partial.addUsed, Nat.add_assoc]

theorem Partial.resumeWith_addUsed (maxStack : Nat) (env : List Value) (b k : Nat)
    (p : Partial) :
    (p.addUsed k).resumeWith maxStack env b = (p.resumeWith maxStack env b).addUsed k := by
  cases p with
  | done s u => rfl
  | trapped t u => rfl
  | suspended c s u =>
      show (execPartial maxStack env b c s).addUsed (u + k) =
        ((execPartial maxStack env b c s).addUsed u).addUsed k
      rw [Partial.addUsed_addUsed]

/-- One step of `execPartial` on a non-empty code, as `addUsed 1`. -/
theorem execPartial_succ_cons (maxStack : Nat) (env : List Value) (f : Nat)
    (i : Instr) (code : List Instr) (s : List Value) :
    execPartial maxStack env (f + 1) (i :: code) s =
      match step maxStack env i s with
      | .error t => .trapped t 1
      | .ok s' => (execPartial maxStack env f code s').addUsed 1 := by
  simp only [execPartial]
  cases step maxStack env i s with
  | error t => rfl
  | ok s' => cases execPartial maxStack env f code s' <;> rfl

theorem execPartial_add (maxStack : Nat) (env : List Value) :
    ∀ (a b : Nat) (code : List Instr) (s : List Value),
      execPartial maxStack env (a + b) code s =
        (execPartial maxStack env a code s).resumeWith maxStack env b := by
  intro a
  induction a with
  | zero =>
      intro b code s
      cases code with
      | nil => simp [execPartial_nil, Partial.resumeWith]
      | cons i code =>
          simp only [Nat.zero_add, execPartial, Partial.resumeWith]
          cases execPartial maxStack env b (i :: code) s <;> rfl
  | succ f ih =>
      intro b code s
      rw [show f + 1 + b = (f + b) + 1 by omega]
      cases code with
      | nil => simp [execPartial_nil, Partial.resumeWith]
      | cons i code =>
          rw [execPartial_succ_cons, execPartial_succ_cons]
          cases step maxStack env i s with
          | error t => rfl
          | ok s' => simp only [ih, Partial.resumeWith_addUsed]

/-- The scheduler's view of one process: first quantum, then one more
quantum after every suspension. -/
def execQuanta (maxStack : Nat) (env : List Value) :
    List Nat → List Instr → List Value → Partial
  | [], code, s => execPartial maxStack env 0 code s
  | q :: qs, code, s => qs.foldl (fun p b => p.resumeWith maxStack env b)
      (execPartial maxStack env q code s)

theorem foldl_resumeWith (maxStack : Nat) (env : List Value) :
    ∀ (qs : List Nat) (a : Nat) (code : List Instr) (s : List Value),
      qs.foldl (fun p b => p.resumeWith maxStack env b) (execPartial maxStack env a code s) =
        execPartial maxStack env (a + qs.sum) code s := by
  intro qs
  induction qs with
  | nil => intro a code s; simp
  | cons q qs ih =>
      intro a code s
      simp only [List.foldl_cons, List.sum_cons]
      rw [← execPartial_add, ih]
      congr 1
      omega

/-- Quantum-splitting invariance for one process. -/
theorem execQuanta_eq (maxStack : Nat) (env : List Value) :
    ∀ (qs : List Nat) (code : List Instr) (s : List Value),
      execQuanta maxStack env qs code s = execPartial maxStack env qs.sum code s
  | [], code, s => by simp [execQuanta]
  | q :: qs, code, s => by
      simp only [execQuanta, List.sum_cons]
      exact foldl_resumeWith maxStack env qs q code s

/-- With quanta summing to at least what `exec` needs, the split run
finishes with `exec`'s stack. -/
theorem execQuanta_done_exec (maxStack : Nat) (env : List Value) (qs : List Nat)
    (code : List Instr) (s s' : List Value) (u : Nat)
    (h : execQuanta maxStack env qs code s = .done s' u) :
    exec maxStack env qs.sum code s = .cont s' (qs.sum - u) := by
  rw [execQuanta_eq] at h
  exact execPartial_done_exec maxStack env _ code s s' u h

end AxiomVM.Kernel
