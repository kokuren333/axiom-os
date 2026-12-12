import AxiomProofs.CompileImage
import AxiomVM.Encoding
import AxiomProofs.DecoderTailGeneral

/- Lane 3 round 82: compile outputs never split; operator-tail phantoms are wire-only.

Attacks (all executed, Lean 4.36.0):
- R82-1 (NEW): the compile-image split question lane 1 round 101 left
  open ("which prefixes `code` admit a split `compile a ++ compile b`")
  is answered NO, by a stack-depth argument. Every compiled program
  has net stack-depth change exactly 1 (a single value is left on the
  stack), and depth is additive over concatenation, so no compile
  output splits into two non-empty compile outputs. Hence NO checked
  source compiles to `code ++ [.add/.sub/.mul/.lt/.eqNat/.select]`
  when `code` has depth 1 -- in particular when `code` is itself a
  compile output. Together with lane 1 r101 (`.pushNat`) this closes
  the "phantom reachability from Raw" question for EVERY
  single-instruction tail: a wire second reading `code ++ [i]` is
  never a compiler output (for non-empty `code`). The R81-1
  `.pushNat 0` case was only the first instance; the depth argument
  is the general reason. Pinned: `compile_instrDepth_one`,
  `compile_no_split`, `no_raw_compiles_append_add/sub/mul/lt/eqNat/
  select`, plus the concrete `codeOnes7 ++ [.add]` instance.
- R82-2 (NOT BROKEN, strengthening): lane 1 r99 `decodeCode_append`
  re-run exit 0 at HEAD; the 4-bit decodable-tail set is re-pinned
  independently here (`tail4_decodable82`, `decide`) and agrees
  exactly with lane 1's six (.add/.sub/.mul/.lt/.eqNat/.select) and
  with lane 3 round 81's brute-force sweep. Two computational
  instances of `decodeCode_append` are pinned.
- R82-3 (NOT BROKEN): lane 2 r84 `ReceiverAcceptEntry.lean` and
  lane 1 r100 `ReceiverSourceCompare.lean` re-run exit 0 at HEAD
  (axioms as claimed); column (2) still refuses A78 while column (1)
  accepts it (`columns_differ_A78`).

No `sorry` / `admit` / extra axioms. The depth function below is a
test-side model (Int-valued, no saturation, unlike the saturating
`Nat` `stackDepth` of R65-3); every theorem about the product
`compile` is proved from its definition directly.
-/
open AxiomLang AxiomVM
open AxiomProofs.CompileImage
open AxiomProofs.ReceiverSourceCompare

/-! ## R82-1: stack depth of a compiled program is exactly 1 -/

/-- Stack-depth delta of one instruction (Int-valued, no saturation). -/
def depthDelta : Instr → Int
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

/-- Net stack-depth change of an instruction list. -/
def instrDepth (code : List Instr) : Int := (code.map depthDelta).sum

theorem instrDepth_append (l₁ l₂ : List Instr) :
    instrDepth (l₁ ++ l₂) = instrDepth l₁ + instrDepth l₂ := by
  simp [instrDepth, List.map_append, List.sum_append]

theorem instrDepth_append_singleton (l : List Instr) (i : Instr) :
    instrDepth (l ++ [i]) = instrDepth l + depthDelta i := by
  simp [instrDepth, List.map_append, List.sum_append]

/-- Every compiled program leaves exactly one value on the stack:
    its net depth change is 1. Proved by induction on the expression,
    following the compiler's definition clause by clause. -/
theorem compile_instrDepth_one {Γ : List Ty} {τ : Ty} (e : Expr Γ τ) :
    ∀ {code : List Instr}, compile e = some code → instrDepth code = 1 := by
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
  | lam _ => intro _ h; simp [compile] at h
  | app _ _ => intro _ h; simp [compile] at h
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
        have h1 := ihc hcc
        have h2 := iht hct
        have h3 := ihe hce
        have hd : depthDelta Instr.select = -2 := rfl
        rw [instrDepth_append_singleton, instrDepth_append, instrDepth_append, hd]
        omega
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
        have h1 := iha hca
        have h2 := ihb hcb
        have hd : depthDelta Instr.add = -1 := rfl
        rw [instrDepth_append_singleton, instrDepth_append, hd]
        omega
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
        have h1 := iha hca
        have h2 := ihb hcb
        have hd : depthDelta Instr.sub = -1 := rfl
        rw [instrDepth_append_singleton, instrDepth_append, hd]
        omega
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
        have h1 := iha hca
        have h2 := ihb hcb
        have hd : depthDelta Instr.mul = -1 := rfl
        rw [instrDepth_append_singleton, instrDepth_append, hd]
        omega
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
        have h1 := iha hca
        have h2 := ihb hcb
        have hd : depthDelta Instr.lt = -1 := rfl
        rw [instrDepth_append_singleton, instrDepth_append, hd]
        omega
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
        have h1 := iha hca
        have h2 := ihb hcb
        have hd : depthDelta Instr.eqNat = -1 := rfl
        rw [instrDepth_append_singleton, instrDepth_append, hd]
        omega
  | «repeat» _ _ _ => intro _ h; simp [compile] at h

/-- No compile output splits into two compile outputs: a split
    would have depth 2, but every compile output has depth 1. This
    answers lane 1 round 101's open split question in the negative. -/
theorem compile_no_split {Γ₁ : List Ty} {τ₁ : Ty} (e₁ : Expr Γ₁ τ₁)
    {Γ₂ : List Ty} {τ₂ : Ty} (a : Expr Γ₂ τ₂)
    {Γ₃ : List Ty} {τ₃ : Ty} (b : Expr Γ₃ τ₃)
    {ca cb : List Instr}
    (ha : compile a = some ca) (hb : compile b = some cb) :
    compile e₁ ≠ some (ca ++ cb) := by
  intro h
  have h1 := compile_instrDepth_one e₁ h
  have h2 := compile_instrDepth_one a ha
  have h3 := compile_instrDepth_one b hb
  rw [instrDepth_append] at h1
  omega

/-! ## R82-1 (continued): no operator tail is compiler-reachable -/

/-- No checked source compiles to `code ++ [.add]` when `code` has
    depth 1. By lane 1's `compile_append_last`, such a program would
    force `code` to split as `ca ++ cb` -- impossible by depth. -/
theorem no_raw_compiles_append_add {r : Raw} {w : Nat} {τ : Ty}
    {code : List Instr} (hd : instrDepth code = 1) :
    (checkClosedWeighted w τ r).bind compile ≠ some (code ++ [.add]) := by
  intro h
  cases hchk : checkClosedWeighted w τ r with
  | none => simp [hchk] at h
  | some e =>
    simp only [hchk, Option.bind_some] at h
    rcases compile_append_last e h with
      ⟨n, hi, -⟩ | ⟨n, hi, -⟩ | ⟨b, hi, -⟩ | ⟨x, hi, -⟩ |
      ⟨c, t, e', hi, -⟩ | ⟨a, b, hi, ca, cb, hcode, hca, hcb⟩ |
      ⟨a, b, hi, -⟩ | ⟨a, b, hi, -⟩ | ⟨a, b, hi, -⟩ | ⟨a, b, hi, -⟩ <;>
      simp at hi
    have hca' := compile_instrDepth_one a hca
    have hcb' := compile_instrDepth_one b hcb
    have hd2 : instrDepth code = 2 := by
      rw [hcode, instrDepth_append, hca', hcb']; omega
    omega

/-- No checked source compiles to `code ++ [.sub]` (depth-1 `code`). -/
theorem no_raw_compiles_append_sub {r : Raw} {w : Nat} {τ : Ty}
    {code : List Instr} (hd : instrDepth code = 1) :
    (checkClosedWeighted w τ r).bind compile ≠ some (code ++ [.sub]) := by
  intro h
  cases hchk : checkClosedWeighted w τ r with
  | none => simp [hchk] at h
  | some e =>
    simp only [hchk, Option.bind_some] at h
    rcases compile_append_last e h with
      ⟨n, hi, -⟩ | ⟨n, hi, -⟩ | ⟨b, hi, -⟩ | ⟨x, hi, -⟩ |
      ⟨c, t, e', hi, -⟩ | ⟨a, b, hi, -⟩ |
      ⟨a, b, hi, ca, cb, hcode, hca, hcb⟩ |
      ⟨a, b, hi, -⟩ | ⟨a, b, hi, -⟩ | ⟨a, b, hi, -⟩ <;>
      simp at hi
    have hca' := compile_instrDepth_one a hca
    have hcb' := compile_instrDepth_one b hcb
    have hd2 : instrDepth code = 2 := by
      rw [hcode, instrDepth_append, hca', hcb']; omega
    omega

/-- No checked source compiles to `code ++ [.mul]` (depth-1 `code`). -/
theorem no_raw_compiles_append_mul {r : Raw} {w : Nat} {τ : Ty}
    {code : List Instr} (hd : instrDepth code = 1) :
    (checkClosedWeighted w τ r).bind compile ≠ some (code ++ [.mul]) := by
  intro h
  cases hchk : checkClosedWeighted w τ r with
  | none => simp [hchk] at h
  | some e =>
    simp only [hchk, Option.bind_some] at h
    rcases compile_append_last e h with
      ⟨n, hi, -⟩ | ⟨n, hi, -⟩ | ⟨b, hi, -⟩ | ⟨x, hi, -⟩ |
      ⟨c, t, e', hi, -⟩ | ⟨a, b, hi, -⟩ | ⟨a, b, hi, -⟩ |
      ⟨a, b, hi, ca, cb, hcode, hca, hcb⟩ |
      ⟨a, b, hi, -⟩ | ⟨a, b, hi, -⟩ <;>
      simp at hi
    have hca' := compile_instrDepth_one a hca
    have hcb' := compile_instrDepth_one b hcb
    have hd2 : instrDepth code = 2 := by
      rw [hcode, instrDepth_append, hca', hcb']; omega
    omega

/-- No checked source compiles to `code ++ [.lt]` (depth-1 `code`). -/
theorem no_raw_compiles_append_lt {r : Raw} {w : Nat} {τ : Ty}
    {code : List Instr} (hd : instrDepth code = 1) :
    (checkClosedWeighted w τ r).bind compile ≠ some (code ++ [.lt]) := by
  intro h
  cases hchk : checkClosedWeighted w τ r with
  | none => simp [hchk] at h
  | some e =>
    simp only [hchk, Option.bind_some] at h
    rcases compile_append_last e h with
      ⟨n, hi, -⟩ | ⟨n, hi, -⟩ | ⟨b, hi, -⟩ | ⟨x, hi, -⟩ |
      ⟨c, t, e', hi, -⟩ | ⟨a, b, hi, -⟩ | ⟨a, b, hi, -⟩ |
      ⟨a, b, hi, -⟩ |
      ⟨a, b, hi, ca, cb, hcode, hca, hcb⟩ | ⟨a, b, hi, -⟩ <;>
      simp at hi
    have hca' := compile_instrDepth_one a hca
    have hcb' := compile_instrDepth_one b hcb
    have hd2 : instrDepth code = 2 := by
      rw [hcode, instrDepth_append, hca', hcb']; omega
    omega

/-- No checked source compiles to `code ++ [.eqNat]` (depth-1 `code`). -/
theorem no_raw_compiles_append_eqNat {r : Raw} {w : Nat} {τ : Ty}
    {code : List Instr} (hd : instrDepth code = 1) :
    (checkClosedWeighted w τ r).bind compile ≠ some (code ++ [.eqNat]) := by
  intro h
  cases hchk : checkClosedWeighted w τ r with
  | none => simp [hchk] at h
  | some e =>
    simp only [hchk, Option.bind_some] at h
    rcases compile_append_last e h with
      ⟨n, hi, -⟩ | ⟨n, hi, -⟩ | ⟨b, hi, -⟩ | ⟨x, hi, -⟩ |
      ⟨c, t, e', hi, -⟩ | ⟨a, b, hi, -⟩ | ⟨a, b, hi, -⟩ |
      ⟨a, b, hi, -⟩ | ⟨a, b, hi, -⟩ |
      ⟨a, b, hi, ca, cb, hcode, hca, hcb⟩ <;>
      simp at hi
    have hca' := compile_instrDepth_one a hca
    have hcb' := compile_instrDepth_one b hcb
    have hd2 : instrDepth code = 2 := by
      rw [hcode, instrDepth_append, hca', hcb']; omega
    omega

/-- No checked source compiles to `code ++ [.select]` (depth-1
    `code`): the `ite` case would force depth 3. -/
theorem no_raw_compiles_append_select {r : Raw} {w : Nat} {τ : Ty}
    {code : List Instr} (hd : instrDepth code = 1) :
    (checkClosedWeighted w τ r).bind compile ≠ some (code ++ [.select]) := by
  intro h
  cases hchk : checkClosedWeighted w τ r with
  | none => simp [hchk] at h
  | some e =>
    simp only [hchk, Option.bind_some] at h
    rcases compile_append_last e h with
      ⟨n, hi, -⟩ | ⟨n, hi, -⟩ | ⟨b, hi, -⟩ | ⟨x, hi, -⟩ |
      ⟨c, t, e', hi, cc, ct, ce, hcode, hcc, hct, hce⟩ |
      ⟨a, b, hi, -⟩ | ⟨a, b, hi, -⟩ | ⟨a, b, hi, -⟩ |
      ⟨a, b, hi, -⟩ | ⟨a, b, hi, -⟩ <;>
      simp at hi
    have hcc' := compile_instrDepth_one c hcc
    have hct' := compile_instrDepth_one t hct
    have hce' := compile_instrDepth_one e' hce
    have hd3 : instrDepth code = 3 := by
      rw [hcode, instrDepth_append, instrDepth_append, hcc', hct', hce']; omega
    omega

/-! ## R82-1 (instances): the A program's `.add` tail is wire-only -/

/-- `codeOnes7` (A's compiled program) has depth 1. -/
theorem codeOnes7_depth : instrDepth codeOnes7 = 1 := by decide

/-- No `Raw` compiles to `codeOnes7 ++ [.add]`: the R79-1 `.add`-tail
    phantom reading of the A prefix is wire-only, exactly like the
    `.pushNat 0` reading (lane 1 r101). -/
theorem no_raw_compiles_A78_add {r : Raw} {w : Nat} {τ : Ty} :
    (checkClosedWeighted w τ r).bind compile ≠
      some (codeOnes7 ++ [.add]) :=
  no_raw_compiles_append_add codeOnes7_depth

/-! ## R82-2: 4-bit tail cross-check (NOT BROKEN) -/

def allBoolLists : Nat → List (List Bool)
  | 0 => [[]]
  | k+1 => (allBoolLists k).flatMap fun t => [false :: t, true :: t]

/-- 4-bit tails that decode: exactly lane 1 r99's six, re-pinned
    independently here -- agrees with lane 3 round 81's sweep. -/
theorem tail4_decodable82 :
    ((allBoolLists 4).filter (fun t => (decodeCode t).isSome)) =
      [[true, false, false, false], [false, true, false, false],
       [false, true, true, false], [true, false, false, true],
       [false, true, false, true], [false, true, true, true]] := by
  decide

/-- Computational instances of lane 1 r99's `decodeCode_append`:
    an `.add` tail on A decodes exactly as it decodes on its own. -/
theorem decodeCode_append_A_add :
    decodeCode (encodeCode codeOnes7 ++ [false, true, false, false]) =
      (decodeCode [false, true, false, false]).map (codeOnes7 ++ ·) := by
  exact AxiomProofs.DecoderTailGeneral.decodeCode_append codeOnes7
    [false, true, false, false]

theorem decodeCode_append_A_add_value :
    decodeCode (encodeCode codeOnes7 ++ [false, true, false, false]) =
      some (codeOnes7 ++ [.add]) := by
  decide

#print axioms compile_instrDepth_one
#print axioms compile_no_split
#print axioms no_raw_compiles_append_add
#print axioms no_raw_compiles_append_sub
#print axioms no_raw_compiles_append_mul
#print axioms no_raw_compiles_append_lt
#print axioms no_raw_compiles_append_eqNat
#print axioms no_raw_compiles_append_select
#print axioms no_raw_compiles_A78_add
#print axioms tail4_decodable82
