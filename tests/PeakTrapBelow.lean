import AxiomVM.Kernel
import AxiomVM.VM
import AxiomProofs.CompileDepthTail
import AxiomProofs.PeakFormula
import AxiomProofs.AddTreeLength

open AxiomVM AxiomVM.Kernel
open AxiomLang
open AxiomProofs.CompileDepth
open AxiomProofs.CompileDepthTail
open AxiomProofs.PeakFormula
open AxiomProofs.AddTreeLength

/-! Lane 2 round 99: the `.stackOverflow` form of the general peak
    theorem at peak − 1 (unverified item 100, last open half).

    Rounds 97/98 and lane 1 round 110 proved the "completes at
    peak" half for every addition tree, and round 97 proved the
    exactness direction only as "not `.done`" in full generality
    (a type-mismatched program can trap with another trap first).
    What was still open was the `.stackOverflow` form for
    arbitrary addition trees: at cap `peak − 1` the run must trap
    with `.stackOverflow` specifically — lane 3 round 85 pinned
    it on D and exhaustively tested it on 213 trees, but the
    general theorem was missing the two ingredients the item
    names: prefix trap/completion composition lemmas and the
    no-earlier-trap premise.

    This file proves both ingredients in `exec` land, where
    concatenation already has its composition lemma
    (`exec_append`, src/AxiomVM/VM.lean), and transfers the trap
    to `execPartial` with a mirror of round 98's converse:

    (1) `exec_addtree_cases`: for an addition tree, running its
        compiled code from a stack `s` with enough fuel is fully
        determined by the budget `s.length + treePeak r` against
        the cap `m` — with room it completes with the tree's
        value (using exactly `code.length` fuel); without room it
        traps with `.stackOverflow`. No other trap is possible:
        add-tree code is pushes of `.int`/`.nat` literals and
        `.add` on two `.int`s, so the only error a step can
        produce is the cap guard's `.stackOverflow` (a
        `.typeMismatch`/`.stackUnderflow` would need a
        non-`.int` or short stack, which the induction shows
        cannot occur). Proved by induction on `AddTreeExpr`,
        composing the two subtrees with `exec_append`.
    (2) `exec_trap_execPartial`: the trap direction of the
        `exec`/`execPartial` correspondence (the converse of the
        product `execPartial_done_exec`, same induction as round
        98's `exec_done_execPartial`): an `exec` trap is an
        `execPartial` trap with the same kind.
    (3) `addTree_traps_at_peak_minus_one`: the assembled general
        theorem — for every addition tree, `peakDepth code =
        treePeak r` (lane 1 round 104) and `execPartial
        (treePeak r − 1)` with fuel `code.length` traps with
        `.stackOverflow`. Item 100 is CLOSED by this file together
        with `tests/PeakCompletes.lean` (round 98): the two halves
        — completes at peak (round 98) and traps `.stackOverflow`
        at peak − 1 (this file) — are now both proved for
        arbitrary addition trees.

    Scope: addition trees only (`AddTreeExpr`), closed
    environments, `.int`/`.nat` leaves. Extension beyond
    addition (sub/mul/ite/var/load) and the admission-time bound
    check (R72-1, item 81) stay open. No `src/` change, no
    verifier or trust-boundary change. No `sorry` / `admit`.
-/

/-- Execution of an addition tree's compiled code is fully
    determined by the stack budget: with room for the starting
    stack plus the tree peak it completes with the tree's value;
    without that room it traps with `.stackOverflow` — and no
    other trap is possible. -/
theorem exec_addtree_cases {r : Raw} {τ : Ty} {e : Expr [] τ}
    (h : AddTreeExpr r e) :
    ∀ {code : List Instr}, compile e = some code →
    ∀ {m : Nat} {env : List Value} {f : Nat} {s : List Value},
    code.length ≤ f → ∀ {val : Value},
    valueOf τ (e.eval .nil) = some val →
    (s.length + treePeak r ≤ m →
      exec m env f code s = .cont (val :: s) (f - code.length)) ∧
    (m < s.length + treePeak r →
      exec m env f code s = .trap .stackOverflow) := by
  induction h with
  | litNat n =>
      intro code hc m env f s hf val hval
      have hcode : code = [.pushNat n] := by
        have h1 : compile (.litNat n : Expr [] .nat) = some [.pushNat n] := rfl
        rw [h1] at hc
        injection hc with hcode
        exact hcode.symm
      subst hcode
      have hv : val = .nat n := by
        have h2 : valueOf .nat ((.litNat n : Expr [] .nat).eval .nil)
            = some (.nat n) := rfl
        rw [h2] at hval
        injection hval with hv
        exact hv.symm
      subst hv
      have hpeak : treePeak (.litNat n) = 1 := rfl
      constructor
      · intro hle
        have hlt : s.length < m := by omega
        cases f with
        | zero => simp at hf
        | succ f' => simp [exec, step, hlt]
      · intro hlt
        have hge : ¬ s.length < m := by omega
        cases f with
        | zero => simp at hf
        | succ f' => simp [exec, step, hge]
  | litInt n =>
      intro code hc m env f s hf val hval
      have hcode : code = [.pushInt n] := by
        have h1 : compile (.litInt n : Expr [] .int) = some [.pushInt n] := rfl
        rw [h1] at hc
        injection hc with hcode
        exact hcode.symm
      subst hcode
      have hv : val = .int n := by
        have h2 : valueOf .int ((.litInt n : Expr [] .int).eval .nil)
            = some (.int n) := rfl
        rw [h2] at hval
        injection hval with hv
        exact hv.symm
      subst hv
      have hpeak : treePeak (.litInt n) = 1 := rfl
      constructor
      · intro hle
        have hlt : s.length < m := by omega
        cases f with
        | zero => simp at hf
        | succ f' => simp [exec, step, hlt]
      · intro hlt
        have hge : ¬ s.length < m := by omega
        cases f with
        | zero => simp at hf
        | succ f' => simp [exec, step, hge]
  | add ha hb iha ihb =>
      rename_i a b ea eb
      intro code hc m env f s hf val hval
      obtain ⟨ca, hca, -⟩ := addTreeExpr_compile ha
      obtain ⟨cb, hcb, -⟩ := addTreeExpr_compile hb
      have hcc : compile (.add ea eb) = some ((ca ++ cb) ++ [.add]) := by
        simp [compile, hca, hcb]
      have hcode : code = (ca ++ cb) ++ [.add] := by
        rw [hc] at hcc
        injection hcc with hcode
      subst hcode
      have hv : val = .int (ea.eval .nil + eb.eval .nil) := by
        have h2 : valueOf .int (((.add ea eb : Expr [] .int)).eval .nil)
            = some (.int (ea.eval .nil + eb.eval .nil)) := rfl
        rw [h2] at hval
        injection hval with hv
        exact hv.symm
      subst hv
      have hval_a : valueOf .int (ea.eval .nil) = some (.int (ea.eval .nil)) := rfl
      have hval_b : valueOf .int (eb.eval .nil) = some (.int (eb.eval .nil)) := rfl
      have hpeak : treePeak (.add a b) = max (treePeak a) (1 + treePeak b) := rfl
      have hca_len : ca.length ≤ f := by
        have hlen : ((ca ++ cb) ++ ([.add] : List Instr)).length ≤ f := hf
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        omega
      have hcb_len : cb.length ≤ f - ca.length := by
        have hlen : ((ca ++ cb) ++ ([.add] : List Instr)).length ≤ f := hf
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        omega
      constructor
      · intro hle
        have hle_a : s.length + treePeak a ≤ m := by omega
        have hle_b : (s.length + 1) + treePeak b ≤ m := by omega
        obtain ⟨ha_cont, -⟩ := iha hca (m := m) (env := env)
          (f := f) (s := s) hca_len hval_a
        have eca := ha_cont hle_a
        obtain ⟨hb_cont, -⟩ := ihb hcb (m := m) (env := env)
          (f := f - ca.length) (s := .int (ea.eval .nil) :: s)
          hcb_len hval_b
        have ecb := hb_cont hle_b
        have step1 : exec m env f ((ca ++ cb) ++ [.add]) s
            = exec m env (f - ca.length) (cb ++ [.add])
              (.int (ea.eval .nil) :: s) := by
          rw [exec_append m env f (ca ++ cb) [.add] s,
            exec_append m env f ca cb s, eca,
            exec_append m env (f - ca.length) cb [.add]
              (.int (ea.eval .nil) :: s)]
        have step2 : exec m env (f - ca.length) (cb ++ [.add])
            (.int (ea.eval .nil) :: s)
            = exec m env (f - ca.length - cb.length) [.add]
              (.int (eb.eval .nil) :: .int (ea.eval .nil) :: s) := by
          rw [exec_append m env (f - ca.length) cb [.add]
              (.int (ea.eval .nil) :: s), ecb]
        have step3 : exec m env (f - ca.length - cb.length) [.add]
            (.int (eb.eval .nil) :: .int (ea.eval .nil) :: s)
            = .cont (.int (ea.eval .nil + eb.eval .nil) :: s)
              (f - ca.length - cb.length - 1) := by
          cases hf3 : f - ca.length - cb.length with
          | zero =>
              exfalso
              have hlen : ((ca ++ cb) ++ ([.add] : List Instr)).length ≤ f := hf
              simp only [List.length_append, List.length_cons,
                List.length_nil] at hlen
              omega
          | succ f'' => simp [exec, step]
        rw [step1, step2, step3]
        congr 1
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      · intro hlt
        by_cases hcase : s.length + treePeak a > m
        · obtain ⟨-, ha_trap⟩ := iha hca (m := m) (env := env)
            (f := f) (s := s) hca_len hval_a
          have eca := ha_trap (by omega)
          rw [exec_append m env f (ca ++ cb) [.add] s,
            exec_append m env f ca cb s, eca]
        · have hle_a : s.length + treePeak a ≤ m := by omega
          have hlt_b : m < (s.length + 1) + treePeak b := by omega
          obtain ⟨ha_cont, -⟩ := iha hca (m := m) (env := env)
            (f := f) (s := s) hca_len hval_a
          have eca := ha_cont hle_a
          obtain ⟨-, hb_trap⟩ := ihb hcb (m := m) (env := env)
            (f := f - ca.length) (s := .int (ea.eval .nil) :: s)
            hcb_len hval_b
          have ecb := hb_trap (by
            show m < (.int (ea.eval .nil) :: s).length + treePeak b
            simp only [List.length_cons]
            omega)
          have step1 : exec m env f ((ca ++ cb) ++ [.add]) s
              = exec m env (f - ca.length) (cb ++ [.add])
                (.int (ea.eval .nil) :: s) := by
            rw [exec_append m env f (ca ++ cb) [.add] s,
              exec_append m env f ca cb s, eca,
              exec_append m env (f - ca.length) cb [.add]
                (.int (ea.eval .nil) :: s)]
          have step2 : exec m env (f - ca.length) (cb ++ [.add])
              (.int (ea.eval .nil) :: s) = .trap .stackOverflow := by
            rw [exec_append m env (f - ca.length) cb [.add]
              (.int (ea.eval .nil) :: s), ecb]
          rw [step1, step2]

/-- The trap direction of the `exec`/`execPartial` correspondence:
    an `exec` trap is an `execPartial` trap with the same kind
    (mirror of round 98's `exec_done_execPartial`). -/
theorem exec_trap_execPartial {maxStack : Nat} {env : List Value} :
    ∀ (fuel : Nat) (code : List Instr) (s : List Value) (t : Trap),
    exec maxStack env fuel code s = .trap t →
    ∃ u : Nat, execPartial maxStack env fuel code s = .trapped t u := by
  intro fuel
  induction fuel with
  | zero =>
      intro code s t h
      cases code with
      | nil => simp [exec] at h
      | cons i code => simp [exec] at h
  | succ fuel ih =>
      intro code s t h
      cases code with
      | nil => simp [exec] at h
      | cons i code =>
          simp only [exec] at h
          cases hstep : step maxStack env i s with
          | error t' =>
              simp only [hstep] at h
              injection h with ht
              subst ht
              exact ⟨1, by simp [execPartial, hstep]⟩
          | ok s' =>
              simp only [hstep] at h
              obtain ⟨u, hu⟩ := ih code s' t h
              exact ⟨u + 1, by simp [execPartial, hstep, hu]⟩

/-- Every addition tree's peak is at least 1 (a leaf peaks at 1). -/
theorem treePeak_pos {r : Raw} {τ : Ty} {e : Expr [] τ}
    (h : AddTreeExpr r e) : 0 < treePeak r := by
  induction h with
  | litNat n => simp [treePeak]
  | litInt n => simp [treePeak]
  | add _ _ iha ihb => simp only [treePeak]; omega

/-- The assembled general `.stackOverflow` theorem at peak − 1:
    for every addition tree, the compiled code peaks exactly at
    `treePeak r`, and running it at cap `peak − 1` with fuel
    `code.length` traps with `.stackOverflow`. -/
theorem addTree_traps_at_peak_minus_one {r : Raw} {τ : Ty} {e : Expr [] τ}
    (h : AddTreeExpr r e) {code : List Instr} (hc : compile e = some code)
    {val : Value} (hval : valueOf τ (e.eval .nil) = some val) :
    peakDepth code = (treePeak r : Int) ∧
    ∃ u : Nat, execPartial (treePeak r - 1) [] code.length code [] =
      .trapped .stackOverflow u := by
  refine ⟨addTreeExpr_peakDepth h hc, ?_⟩
  have hpos : 0 < treePeak r := treePeak_pos h
  obtain ⟨-, htrap⟩ := exec_addtree_cases h hc
    (m := treePeak r - 1) (env := []) (f := code.length) (s := [])
    (Nat.le_refl _) hval
  have hlt : treePeak r - 1 < 0 + treePeak r := by omega
  have hexec := htrap hlt
  obtain ⟨u, hu⟩ := exec_trap_execPartial code.length code []
    .stackOverflow hexec
  exact ⟨u, hu⟩

/-- D through the general theorem: `(1+2)+(3+4)` peaks at 3 and
    traps with `.stackOverflow` at cap 2. -/
theorem peak_trap_D :
    ∃ u : Nat, execPartial 2 [] 7
      [.pushInt 1, .pushInt 2, .add, .pushInt 3, .pushInt 4, .add, .add] [] =
      .trapped .stackOverflow u := by
  have h := addTree_traps_at_peak_minus_one
    (AddTreeExpr.add
      (AddTreeExpr.add (AddTreeExpr.litInt 1) (AddTreeExpr.litInt 2))
      (AddTreeExpr.add (AddTreeExpr.litInt 3) (AddTreeExpr.litInt 4)))
    (hc := rfl) (hval := rfl)
  exact h.2

/-- D's exact trap position through the general theorem's
    existential: the 5th instruction. -/
theorem peak_trap_D_used :
    execPartial 2 [] 7
      [.pushInt 1, .pushInt 2, .add, .pushInt 3, .pushInt 4, .add, .add] [] =
      .trapped .stackOverflow 5 := rfl

/-- C through the general theorem: 8 ones peak at 2 and trap
    with `.stackOverflow` at cap 1. -/
theorem peak_trap_C :
    ∃ u : Nat, execPartial 1 [] 15
      [.pushInt 1, .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add,
       .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add,
       .pushInt 1, .add] [] =
      .trapped .stackOverflow u := by
  have h := addTree_traps_at_peak_minus_one
    (AddTreeExpr.add
      (AddTreeExpr.add
        (AddTreeExpr.add
          (AddTreeExpr.add
            (AddTreeExpr.add
              (AddTreeExpr.add (AddTreeExpr.litInt 1) (AddTreeExpr.litInt 1))
              (AddTreeExpr.litInt 1))
            (AddTreeExpr.litInt 1))
          (AddTreeExpr.litInt 1))
        (AddTreeExpr.litInt 1))
      (AddTreeExpr.litInt 1))
    (hc := rfl) (hval := rfl)
  exact h.2

/-- A through the general theorem: 7 ones peak at 2 and trap
    with `.stackOverflow` at cap 1. -/
theorem peak_trap_A :
    ∃ u : Nat, execPartial 1 [] 13
      [.pushInt 1, .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add,
       .pushInt 1, .add, .pushInt 1, .add, .pushInt 1, .add] [] =
      .trapped .stackOverflow u := by
  have h := addTree_traps_at_peak_minus_one
    (AddTreeExpr.add
      (AddTreeExpr.add
        (AddTreeExpr.add
          (AddTreeExpr.add
            (AddTreeExpr.add (AddTreeExpr.litInt 1) (AddTreeExpr.litInt 1))
            (AddTreeExpr.litInt 1))
          (AddTreeExpr.litInt 1))
        (AddTreeExpr.litInt 1))
      (AddTreeExpr.litInt 1))
    (hc := rfl) (hval := rfl)
  exact h.2

/-- Left-associated 3-leaf tree through the general theorem:
    `(1+1)+1` peaks at 2 and traps at cap 1. -/
theorem peak_trap_left3 :
    ∃ u : Nat, execPartial 1 [] 5
      [.pushInt 1, .pushInt 1, .add, .pushInt 1, .add] [] =
      .trapped .stackOverflow u := by
  have h := addTree_traps_at_peak_minus_one
    (AddTreeExpr.add
      (AddTreeExpr.add (AddTreeExpr.litInt 1) (AddTreeExpr.litInt 1))
      (AddTreeExpr.litInt 1))
    (hc := rfl) (hval := rfl)
  exact h.2

/-- Summary: the budget-determined execution of addition trees,
    the trap transfer, the general peak-minus-one trap theorem,
    and the D/C/A/left-3 instances through it. -/
theorem peak_trap_below99 :
    (∀ {r : Raw} {τ : Ty} {e : Expr [] τ},
      AddTreeExpr r e → ∀ {code : List Instr},
      compile e = some code → ∀ {m : Nat} {env : List Value}
      {f : Nat} {s : List Value}, code.length ≤ f → ∀ {val : Value},
      valueOf τ (e.eval .nil) = some val →
      (s.length + treePeak r ≤ m →
        exec m env f code s = .cont (val :: s) (f - code.length)) ∧
      (m < s.length + treePeak r →
        exec m env f code s = .trap .stackOverflow)) ∧
    (∀ {maxStack : Nat} {env : List Value} (fuel : Nat) (code : List Instr)
      (s : List Value) (t : Trap),
      exec maxStack env fuel code s = .trap t →
      ∃ u : Nat, execPartial maxStack env fuel code s = .trapped t u) ∧
    (∀ {r : Raw} {τ : Ty} {e : Expr [] τ},
      AddTreeExpr r e → ∀ {code : List Instr},
      compile e = some code → ∀ {val : Value},
      valueOf τ (e.eval .nil) = some val →
      peakDepth code = (treePeak r : Int) ∧
      ∃ u : Nat, execPartial (treePeak r - 1) [] code.length code [] =
        .trapped .stackOverflow u) :=
  ⟨@exec_addtree_cases, @exec_trap_execPartial,
   @addTree_traps_at_peak_minus_one⟩

#print axioms exec_addtree_cases
#print axioms exec_trap_execPartial
#print axioms treePeak_pos
#print axioms addTree_traps_at_peak_minus_one
#print axioms peak_trap_D
#print axioms peak_trap_C
#print axioms peak_trap_A
#print axioms peak_trap_left3
#print axioms peak_trap_below99
