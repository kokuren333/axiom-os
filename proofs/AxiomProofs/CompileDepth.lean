import AxiomProofs.CompileImage

/-! # Compile depth: stack-depth profile of compiled code (lane 1, round 102)

Answers the split question left open by round 101 (`CompileImage.lean`):
which prefixes of a compiled program admit a split `compile a ++ compile b`?
The answer is a depth argument. Every instruction has a stack effect
(push/load `+1`, binary operator `-1`, `select` `-2`); a compiled
program ends at depth exactly 1 and no non-empty prefix ever dips below
depth 1. Hence a split of a compiled program into two compiled parts is
unique when it exists (`compile_split_unique`), and the `.add` tail on
A (`codeOnes7 ++ [.add]`, the lane-3 round-79/80 operator-tail question)
has no checked source at all: any split would force the second part to
start `[.pushInt 1, .add]`, whose two-instruction prefix already sits at
depth 0 (`no_raw_compiles_A_add`).

No `src/` change, no verifier or trust-boundary change. All theorems
below are inductions on the compiler's definition plus `decide` pins on
the concrete 13-instruction list; no `sorry` / `admit`.

Cross-check: lane3 round 82 (`tests/adversarial/Round82SplitDepthAttack.lean`,
R82-1) proved `compile_no_split` independently from the attack side; this
file is the proof-side counterpart — two independent implementations of the
same depth argument agree. This file additionally proves the stronger
prefix-depth bound and split uniqueness, which the attack-side file does not.
-/

namespace AxiomProofs.CompileDepth

open AxiomLang AxiomVM
open AxiomProofs.CompileImage
open AxiomProofs.ReceiverSourceCompare

/-- Stack effect of one instruction: a push/load adds one value, a
    binary operator consumes two and produces one, `select` consumes
    three and produces one. -/
def instrDelta : Instr → Int
  | .pushNat _ => 1
  | .pushInt _ => 1
  | .pushBool _ => 1
  | .load _ => 1
  | .add => -1
  | .sub => -1
  | .mul => -1
  | .lt => -1
  | .eqNat => -1
  | .select => -2

/-- Running stack depth after a list of instructions, from depth 0. -/
def depthAfter : List Instr → Int
  | [] => 0
  | i :: is => instrDelta i + depthAfter is

theorem depthAfter_append (l₁ l₂ : List Instr) :
    depthAfter (l₁ ++ l₂) = depthAfter l₁ + depthAfter l₂ := by
  induction l₁ with
  | nil => simp [depthAfter]
  | cons i is ih => simp only [List.cons_append, depthAfter, ih]; omega

/-- If `x ++ p` is a prefix of `x ++ y`, then `p` is a prefix of `y`. -/
theorem isPrefix_cancel_left {x p y : List Instr} (h : x ++ p <+: x ++ y) :
    p <+: y := by
  obtain ⟨r, hr⟩ := h
  have hr' : x ++ (p ++ r) = x ++ y := by
    rw [← List.append_assoc]; exact hr
  exact ⟨r, List.append_cancel_left hr'⟩

/-- Peel one prefix off a prefix judgment: if `p <+: code`,
    `code = x ++ rest`, and `x <+: p`, then the remainder of `p` after
    `x` is a prefix of `rest`. -/
theorem isPrefix_append_peel {p x rest code : List Instr}
    (hp : p <+: code) (hcode : code = x ++ rest) (hxp : x <+: p) :
    ∃ m, p = x ++ m ∧ m <+: rest := by
  obtain ⟨m, hm⟩ := hxp
  refine ⟨m, hm.symm, ?_⟩
  rw [← hm, hcode] at hp
  exact isPrefix_cancel_left hp

/-- A left part of an empty append is empty. -/
theorem append_eq_nil_left {l₁ l₂ : List Instr} (h : l₁ ++ l₂ = []) :
    l₁ = [] := by
  have h1 := congrArg List.length h
  simp only [List.length_append, List.length_nil] at h1
  exact List.eq_nil_of_length_eq_zero (by omega)

/-- A non-empty prefix of a singleton instruction list is the
    singleton itself, so its depth is the instruction's delta. -/
theorem prefix_singleton_depth {i : Instr} {p : List Instr}
    (hd : 1 ≤ instrDelta i) (hpne : p ≠ []) (hpre : p <+: [i]) :
    1 ≤ depthAfter p := by
  obtain ⟨r, hr⟩ := hpre
  cases p with
  | nil => exact absurd rfl hpne
  | cons x xs =>
    simp only [List.cons_append, List.cons.injEq] at hr
    obtain ⟨hx, hxr⟩ := hr
    have hxs : xs = [] := append_eq_nil_left hxr
    subst hx; subst hxs
    simpa [depthAfter] using hd

/-- Every compiled program ends at depth exactly 1. -/
theorem compile_depth {Γ : List Ty} {τ : Ty} (e : Expr Γ τ) :
    ∀ {code : List Instr}, compile e = some code → depthAfter code = 1 := by
  induction e with
  | litNat n =>
      intro code h
      simp only [compile, Option.some.injEq] at h
      subst h
      rfl
  | litInt n =>
      intro code h
      simp only [compile, Option.some.injEq] at h
      subst h
      rfl
  | litBool b =>
      intro code h
      simp only [compile, Option.some.injEq] at h
      subst h
      rfl
  | var x =>
      intro code h
      simp only [compile] at h
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        rfl
      · simp at h
  | lam _ => intro code h; simp [compile] at h
  | app _ _ => intro code h; simp [compile] at h
  | ite c t e ihc iht ihe =>
      intro code h
      simp only [compile] at h
      cases hcc : compile c with
      | none => simp [hcc] at h
      | some cc =>
      cases hct : compile t with
      | none => simp [hcc, hct] at h
      | some ct =>
      cases hce : compile e with
      | none => simp [hcc, hct, hce] at h
      | some ce =>
        simp only [hcc, hct, hce, Option.some.injEq] at h
        subst h
        rw [depthAfter_append, depthAfter_append, depthAfter_append,
          ihc hcc, iht hct, ihe hce]
        rfl
  | add a b iha ihb =>
      intro code h
      simp only [compile] at h
      cases hca : compile a with
      | none => simp [hca] at h
      | some ca =>
      cases hcb : compile b with
      | none => simp [hca, hcb] at h
      | some cb =>
        simp only [hca, hcb, Option.some.injEq] at h
        subst h
        rw [depthAfter_append, depthAfter_append, iha hca, ihb hcb]
        rfl
  | sub a b iha ihb =>
      intro code h
      simp only [compile] at h
      cases hca : compile a with
      | none => simp [hca] at h
      | some ca =>
      cases hcb : compile b with
      | none => simp [hca, hcb] at h
      | some cb =>
        simp only [hca, hcb, Option.some.injEq] at h
        subst h
        rw [depthAfter_append, depthAfter_append, iha hca, ihb hcb]
        rfl
  | mul a b iha ihb =>
      intro code h
      simp only [compile] at h
      cases hca : compile a with
      | none => simp [hca] at h
      | some ca =>
      cases hcb : compile b with
      | none => simp [hca, hcb] at h
      | some cb =>
        simp only [hca, hcb, Option.some.injEq] at h
        subst h
        rw [depthAfter_append, depthAfter_append, iha hca, ihb hcb]
        rfl
  | lt a b iha ihb =>
      intro code h
      simp only [compile] at h
      cases hca : compile a with
      | none => simp [hca] at h
      | some ca =>
      cases hcb : compile b with
      | none => simp [hca, hcb] at h
      | some cb =>
        simp only [hca, hcb, Option.some.injEq] at h
        subst h
        rw [depthAfter_append, depthAfter_append, iha hca, ihb hcb]
        rfl
  | eqNat a b iha ihb =>
      intro code h
      simp only [compile] at h
      cases hca : compile a with
      | none => simp [hca] at h
      | some ca =>
      cases hcb : compile b with
      | none => simp [hca, hcb] at h
      | some cb =>
        simp only [hca, hcb, Option.some.injEq] at h
        subst h
        rw [depthAfter_append, depthAfter_append, iha hca, ihb hcb]
        rfl
  | «repeat» _ _ _ => intro code h; simp [compile] at h

/-- A compiled program is never empty. -/
theorem compile_ne_nil {Γ : List Ty} {τ : Ty} {e : Expr Γ τ} {code : List Instr}
    (h : compile e = some code) : code ≠ [] := by
  intro hnil
  have hd := compile_depth e h
  rw [hnil] at hd
  simp [depthAfter] at hd

/-- Prefix-depth for one binary-operator node: if `p` is a non-empty
    prefix of `(ca ++ cb) ++ [op]` with `ca`, `cb` compiled programs
    and `op` a binary operator (delta `-1`), then `1 ≤ depthAfter p`.
    The split point is forced: `p` either lies inside `ca`, or is
    `ca` plus a prefix of `cb`, or is `ca ++ cb`, or is the whole
    program (whose final operator brings the depth back to 1). -/
theorem prefix_depth_binop_code {ca cb : List Instr} {op : Instr}
    (hop : instrDelta op = -1)
    (hca : depthAfter ca = 1) (hcb : depthAfter cb = 1)
    (hcapre : ∀ {p}, p ≠ [] → p <+: ca → 1 ≤ depthAfter p)
    (hcbpre : ∀ {p}, p ≠ [] → p <+: cb → 1 ≤ depthAfter p)
    {p : List Instr} (hpne : p ≠ []) (hpre : p <+: (ca ++ cb) ++ [op]) :
    1 ≤ depthAfter p := by
  have hca_code : ca <+: (ca ++ cb) ++ [op] :=
    ⟨cb ++ [op], by simp [List.append_assoc]⟩
  rcases List.prefix_or_prefix_of_prefix hpre hca_code with hpca | hcap
  · exact hcapre hpne hpca
  · have hcode1 : (ca ++ cb) ++ [op] = ca ++ (cb ++ [op]) :=
      List.append_assoc ca cb [op]
    obtain ⟨m, hm, hmr⟩ := isPrefix_append_peel hpre hcode1 hcap
    rw [hm, depthAfter_append, hca]
    by_cases hm0 : m = []
    · subst hm0; simp only [depthAfter]; omega
    · have hcb_rest : cb <+: cb ++ [op] := ⟨[op], rfl⟩
      rcases List.prefix_or_prefix_of_prefix hmr hcb_rest with hmcb | hcbm
      · have h1 := hcbpre hm0 hmcb; omega
      · obtain ⟨n, hn, hnr⟩ := isPrefix_append_peel hmr rfl hcbm
        rw [hn, depthAfter_append, hcb]
        by_cases hn0 : n = []
        · subst hn0; simp only [depthAfter]; omega
        · have hn_eq : n = [op] := by
            obtain ⟨r, hr⟩ := hnr
            cases n with
            | nil => exact absurd rfl hn0
            | cons x xs =>
              simp only [List.cons_append, List.cons.injEq] at hr
              obtain ⟨hx, hxr⟩ := hr
              have hxs : xs = [] := append_eq_nil_left hxr
              subst hx; subst hxs
              rfl
          rw [hn_eq]
          simp only [depthAfter]
          rw [hop]
          omega

/-- No non-empty prefix of a compiled program ever dips below depth 1:
    compiled code never underflows its own stack. -/
theorem compile_prefix_depth {Γ : List Ty} {τ : Ty} (e : Expr Γ τ) :
    ∀ {code : List Instr}, compile e = some code →
    ∀ {p : List Instr}, p ≠ [] → p <+: code → 1 ≤ depthAfter p := by
  induction e with
  | litNat n =>
      intro code h p hpne hpre
      simp only [compile, Option.some.injEq] at h
      subst h
      exact prefix_singleton_depth (by simp [instrDelta]) hpne hpre
  | litInt n =>
      intro code h p hpne hpre
      simp only [compile, Option.some.injEq] at h
      subst h
      exact prefix_singleton_depth (by simp [instrDelta]) hpne hpre
  | litBool b =>
      intro code h p hpne hpre
      simp only [compile, Option.some.injEq] at h
      subst h
      exact prefix_singleton_depth (by simp [instrDelta]) hpne hpre
  | var x =>
      intro code h p hpne hpre
      simp only [compile] at h
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        exact prefix_singleton_depth (by simp [instrDelta]) hpne hpre
      · simp at h
  | lam _ => intro code h p hpne hpre; simp [compile] at h
  | app _ _ => intro code h p hpne hpre; simp [compile] at h
  | ite c t e ihc iht ihe =>
      intro code h p hpne hpre
      simp only [compile] at h
      cases hcc : compile c with
      | none => simp [hcc] at h
      | some cc =>
      cases hct : compile t with
      | none => simp [hcc, hct] at h
      | some ct =>
      cases hce : compile e with
      | none => simp [hcc, hct, hce] at h
      | some ce =>
        simp only [hcc, hct, hce, Option.some.injEq] at h
        subst h
        have hcc_code : cc <+: ((cc ++ ct) ++ ce) ++ [.select] :=
          ⟨(ct ++ ce) ++ [.select], by simp [List.append_assoc]⟩
        rcases List.prefix_or_prefix_of_prefix hpre hcc_code with hpcc | hccp
        · exact ihc hcc hpne hpcc
        · have hcode1 : ((cc ++ ct) ++ ce) ++ [.select]
              = cc ++ ((ct ++ ce) ++ [.select]) := by simp [List.append_assoc]
          obtain ⟨m, hm, hmr⟩ := isPrefix_append_peel hpre hcode1 hccp
          rw [hm, depthAfter_append, compile_depth c hcc]
          by_cases hm0 : m = []
          · subst hm0; simp only [depthAfter]; omega
          · have hct_rest : ct <+: (ct ++ ce) ++ [.select] :=
              ⟨ce ++ [.select], by simp [List.append_assoc]⟩
            rcases List.prefix_or_prefix_of_prefix hmr hct_rest with hmct | hctm
            · have h1 := iht hct hm0 hmct; omega
            · have hcode2 : (ct ++ ce) ++ [.select]
                  = ct ++ (ce ++ [.select]) := by simp [List.append_assoc]
              obtain ⟨n, hn, hnr⟩ := isPrefix_append_peel hmr hcode2 hctm
              rw [hn, depthAfter_append, compile_depth t hct]
              by_cases hn0 : n = []
              · subst hn0; simp only [depthAfter]; omega
              · have hce_rest : ce <+: ce ++ [.select] := ⟨[.select], rfl⟩
                rcases List.prefix_or_prefix_of_prefix hnr hce_rest with hnce | hcen
                · have h2 := ihe hce hn0 hnce; omega
                · obtain ⟨q, hq, hqr⟩ := isPrefix_append_peel hnr rfl hcen
                  rw [hq, depthAfter_append, compile_depth e hce]
                  by_cases hq0 : q = []
                  · subst hq0; simp only [depthAfter]; omega
                  · have hq_eq : q = [.select] := by
                      obtain ⟨r, hr⟩ := hqr
                      cases q with
                      | nil => exact absurd rfl hq0
                      | cons x xs =>
                        simp only [List.cons_append, List.cons.injEq] at hr
                        obtain ⟨hx, hxr⟩ := hr
                        have hxs : xs = [] := append_eq_nil_left hxr
                        subst hx; subst hxs
                        rfl
                    rw [hq_eq]
                    simp only [depthAfter, instrDelta]
                    omega
  | add a b iha ihb =>
      intro code h p hpne hpre
      simp only [compile] at h
      cases hca : compile a with
      | none => simp [hca] at h
      | some ca =>
      cases hcb : compile b with
      | none => simp [hca, hcb] at h
      | some cb =>
        simp only [hca, hcb, Option.some.injEq] at h
        subst h
        exact prefix_depth_binop_code rfl (compile_depth a hca) (compile_depth b hcb)
          (iha hca) (ihb hcb) hpne hpre
  | sub a b iha ihb =>
      intro code h p hpne hpre
      simp only [compile] at h
      cases hca : compile a with
      | none => simp [hca] at h
      | some ca =>
      cases hcb : compile b with
      | none => simp [hca, hcb] at h
      | some cb =>
        simp only [hca, hcb, Option.some.injEq] at h
        subst h
        exact prefix_depth_binop_code rfl (compile_depth a hca) (compile_depth b hcb)
          (iha hca) (ihb hcb) hpne hpre
  | mul a b iha ihb =>
      intro code h p hpne hpre
      simp only [compile] at h
      cases hca : compile a with
      | none => simp [hca] at h
      | some ca =>
      cases hcb : compile b with
      | none => simp [hca, hcb] at h
      | some cb =>
        simp only [hca, hcb, Option.some.injEq] at h
        subst h
        exact prefix_depth_binop_code rfl (compile_depth a hca) (compile_depth b hcb)
          (iha hca) (ihb hcb) hpne hpre
  | lt a b iha ihb =>
      intro code h p hpne hpre
      simp only [compile] at h
      cases hca : compile a with
      | none => simp [hca] at h
      | some ca =>
      cases hcb : compile b with
      | none => simp [hca, hcb] at h
      | some cb =>
        simp only [hca, hcb, Option.some.injEq] at h
        subst h
        exact prefix_depth_binop_code rfl (compile_depth a hca) (compile_depth b hcb)
          (iha hca) (ihb hcb) hpne hpre
  | eqNat a b iha ihb =>
      intro code h p hpne hpre
      simp only [compile] at h
      cases hca : compile a with
      | none => simp [hca] at h
      | some ca =>
      cases hcb : compile b with
      | none => simp [hca, hcb] at h
      | some cb =>
        simp only [hca, hcb, Option.some.injEq] at h
        subst h
        exact prefix_depth_binop_code rfl (compile_depth a hca) (compile_depth b hcb)
          (iha hca) (ihb hcb) hpne hpre
  | «repeat» _ _ _ => intro code h p hpne hpre; simp [compile] at h

/-- The shorter side of two competing splits cannot exist: if `ca` is
    strictly shorter than `ca'` and both `ca ++ cb` and `ca' ++ cb'`
    are the same list with `ca`, `ca'` compiled, the middle slice `m`
    would have depth 0 as a difference of two depth-1 programs, yet
    depth ≥ 1 as a non-empty prefix of the compiled `cb`. -/
theorem split_unique_aux {ca cb ca' cb' : List Instr}
    (hdca : depthAfter ca = 1) (hdca' : depthAfter ca' = 1)
    (hpre : ∀ {p}, p ≠ [] → p <+: cb → 1 ≤ depthAfter p)
    (hlt : ca.length < ca'.length)
    (h : ca ++ cb = ca' ++ cb') : False := by
  have hca'pre : ca <+: ca' := by
    have h1 : ca <+: ca ++ cb := ⟨cb, rfl⟩
    have h2 : ca' <+: ca ++ cb := ⟨cb', h.symm⟩
    rcases List.prefix_or_prefix_of_prefix h1 h2 with h12 | h21
    · exact h12
    · have hle := h21.length_le
      omega
  obtain ⟨m, hm⟩ := hca'pre
  have hmne : m ≠ [] := by
    intro hm0
    subst hm0
    rw [List.append_nil] at hm
    have hlen : ca'.length = ca.length := by rw [hm]
    omega
  have hmcb : m <+: cb := by
    have h2 : (ca ++ m) ++ cb' = ca ++ cb := by rw [hm]; exact h.symm
    rw [List.append_assoc] at h2
    exact ⟨cb', List.append_cancel_left h2⟩
  have hdm : depthAfter m = 0 := by
    have happ := depthAfter_append ca m
    rw [hm] at happ
    rw [hdca, hdca'] at happ
    omega
  have hge := hpre hmne hmcb
  omega

/-- A split of a program into two compiled parts is unique when it
    exists: this is the general answer to the round-101 split question
    (which prefixes admit a split `compile a ++ compile b`). -/
theorem compile_split_unique {Γ₁ Γ₂ Γ₃ Γ₄ : List Ty} {τ₁ τ₂ τ₃ τ₄ : Ty}
    {a : Expr Γ₁ τ₁} {b : Expr Γ₂ τ₂} {a' : Expr Γ₃ τ₃} {b' : Expr Γ₄ τ₄}
    {ca cb ca' cb' : List Instr}
    (ha : compile a = some ca) (hb : compile b = some cb)
    (ha' : compile a' = some ca') (hb' : compile b' = some cb')
    (h : ca ++ cb = ca' ++ cb') : ca = ca' ∧ cb = cb' := by
  rcases Nat.lt_trichotomy ca.length ca'.length with hlt | heq | hgt
  · exact (split_unique_aux (compile_depth a ha) (compile_depth a' ha')
      (compile_prefix_depth b hb) hlt h).elim
  · exact List.append_inj h heq
  · exact (split_unique_aux (compile_depth a' ha') (compile_depth a ha)
      (compile_prefix_depth b' hb') hgt h.symm).elim

/-- No compiled program splits into two compiled parts: a split would
    have depth 2, but every compiled program has depth exactly 1. Lane3
    round 82 proved the same fact from the attack side
    (`tests/adversarial/Round82SplitDepthAttack.lean`, `compile_no_split`);
    this is the proof-side statement, a direct corollary of `compile_depth`.
    Together with round 101 this answers the split question: no prefix of a
    compiled program admits a split `compile a ++ compile b`. -/
theorem compile_no_split {Γ₁ Γ₂ Γ₃ : List Ty} {τ₁ τ₂ τ₃ : Ty}
    {a : Expr Γ₁ τ₁} {b : Expr Γ₂ τ₂} {c : Expr Γ₃ τ₃}
    {ca cb code : List Instr}
    (ha : compile a = some ca) (hb : compile b = some cb)
    (hc : compile c = some code) (h : code = ca ++ cb) : False := by
  have hd := compile_depth c hc
  rw [h, depthAfter_append, compile_depth a ha, compile_depth b hb] at hd
  omega

/-- Depth profile of A's prefixes, pinned by computation: the depth
    alternates 1, 2, 1, 2, ... (odd lengths sit at 1, even at 2). -/
theorem codeOnes7_depth_take : ∀ k ∈ List.range 14,
    depthAfter (codeOnes7.take k) =
      if k = 0 then 0 else if k % 2 = 1 then 1 else 2 := by decide

/-- Every odd split of A leaves a second part starting
    `[.pushInt 1, .add]`: a push followed immediately by an operator. -/
theorem codeOnes7_drop_odd_take2 : ∀ k ∈ List.range 13, k % 2 = 1 →
    (codeOnes7.drop k).take 2 = [.pushInt 1, .add] := by decide

/-- The `.add` tail on A has no checked source: if `codeOnes7 ++ [.add]`
    were a compile output, its last instruction would force a split
    `codeOnes7 = ca ++ cb` into two compiled parts; the depth profile
    forces `|ca|` odd, so `cb` starts `[.pushInt 1, .add]`, whose
    two-instruction prefix sits at depth 0 — contradicting the
    prefix-depth lemma for `cb`. This closes the lane-3 round-79/80
    operator-tail question for `.add` on A (the `.pushNat` case was
    round 101). -/
theorem no_raw_compiles_A_add {r : Raw} {w : Nat} {τ : Ty} :
    (checkClosedWeighted w τ r).bind compile ≠ some (codeOnes7 ++ [.add]) := by
  intro h
  cases hchk : checkClosedWeighted w τ r with
  | none => simp [hchk] at h
  | some e =>
    simp only [hchk, Option.bind_some] at h
    rcases compile_append_last e h with
      ⟨n, hi, hcode⟩ | ⟨n, hi, hcode⟩ | ⟨b, hi, hcode⟩ | ⟨x, hi, hcode⟩ |
      ⟨c, t, e', hi, cc, ct, ce, hcode, hcc, hct, hce⟩ |
      ⟨a, b, hi, ca, cb, hcode, hca, hcb⟩ |
      ⟨a, b, hi, ca, cb, hcode, hca, hcb⟩ |
      ⟨a, b, hi, ca, cb, hcode, hca, hcb⟩ |
      ⟨a, b, hi, ca, cb, hcode, hca, hcb⟩ |
      ⟨a, b, hi, ca, cb, hcode, hca, hcb⟩
    · simp at hi
    · simp at hi
    · simp at hi
    · simp at hi
    · simp at hi
    · -- the `.add` case: `codeOnes7 = ca ++ cb`, both parts compiled
      have hca_ne : ca ≠ [] := compile_ne_nil hca
      have hcb_ne : cb ≠ [] := compile_ne_nil hcb
      have hlen13 : codeOnes7.length = 13 := by decide
      have hlen : ca.length + cb.length = 13 := by
        have h1 := congrArg List.length hcode
        rw [hlen13, List.length_append] at h1
        omega
      have hcb1 : 1 ≤ cb.length :=
        Nat.pos_of_ne_zero (fun hc => hcb_ne (List.eq_nil_of_length_eq_zero hc))
      have hca_len : ca.length ≤ 12 := by omega
      have hca_take : ca = codeOnes7.take ca.length := by
        rw [hcode]; exact List.take_left.symm
      have hdca := compile_depth a hca
      have hprof := codeOnes7_depth_take ca.length (by rw [List.mem_range]; omega)
      rw [← hca_take] at hprof
      rw [hdca] at hprof
      have hca_odd : ca.length % 2 = 1 := by
        by_cases hz : ca.length = 0
        · exact absurd (List.eq_nil_of_length_eq_zero hz) hca_ne
        · by_cases ho : ca.length % 2 = 1
          · exact ho
          · simp only [hz, ho, ite_false] at hprof
            simp at hprof
      have hcb_drop : cb = codeOnes7.drop ca.length := by
        rw [hcode, List.drop_left]
      have htake2 := codeOnes7_drop_odd_take2 ca.length
        (by rw [List.mem_range]; omega) hca_odd
      rw [← hcb_drop] at htake2
      have hpre2 := compile_prefix_depth b hcb (by simp [htake2])
        (List.take_prefix 2 cb)
      rw [htake2] at hpre2
      simp only [depthAfter, instrDelta] at hpre2
      omega
    · simp at hi
    · simp at hi
    · simp at hi
    · simp at hi

#print axioms compile_depth
#print axioms compile_prefix_depth
#print axioms compile_split_unique
#print axioms compile_no_split
#print axioms no_raw_compiles_A_add

end AxiomProofs.CompileDepth
