import AxiomLang.Entry
import AxiomVM.Kernel
import AxiomVM.VM
import AxiomVM.Turn

/-! Lane 3 round 62 adversarial: mixed weight evidence, astra
    t11 seq409 (executed with Lean 4.36.0; base 0e894e6).

    Astra seq409: "同じ15命令を出す23と1000の証拠を混ぜても、
    上限20の受け側では再審査なしに実行できないこと。権限の
    ない入力が拒否され、直後の正規入力が動くところまでを記録".

    Result -- path-dependent, and that is the finding:

    (A) The two evidences produce the IDENTICAL artifact: the
        cap-23 inspection and the cap-1000 inspection of
        `ones21 7` both compile to the same 15-instruction list
        `codeSmallCompiled`. The artifact carries no cap label.
    (B) On the `runClosedWeighted` path the receiver refuses:
        gate 20 rejects `ones21 7` (`none`), even with the mixed
        evidence presented -- the receiver re-checks the `Raw`,
        the presented compiled code is irrelevant.
    (C) The refusal is not a lockout: the next legitimate input
        (`ones21 6`, weight 20) is accepted by gate 20 and runs
        to 7 immediately after the refusal.
    (D) NEW -- the bypass: the artifact path executes the
        weight-23 program with NO re-review. The same 15
        instructions, detached from the `Raw`, pass `checkBoot`
        (`maxCode := 0`, code length unbounded) and run under
        `tick` to 8. The weight gate binds to `Raw`, not to the
        artifact; any receiver that accepts compiled artifacts
        (the distribution path, cf. dot's WASM-4 distribution
        work in t24) executes a weight-23 program under a cap-20
        policy without any weight check. This is R21-3's wiring
        gap restated for mixed evidence: mixing cannot create an
        acceptance on the checked path, but the artifact does not
        need the evidence at all on the VM path.

    No `src/` or `proofs/` file is changed by this file.
    -/

open AxiomLang AxiomVM AxiomVM.Kernel

/-- The R21-3 term: a sum of `n + 1` ones (as in
    `tests/R21GateTable.lean`, re-stated so this file stands alone). -/
def ones21m : Nat → Raw
  | 0 => .litInt 1
  | n + 1 => .add (ones21m n) (.litInt 1)

theorem weight_ones21m : ∀ n, Raw.weight (ones21m n) = 3 * n + 2 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [ones21m, Raw.weight, ih]; omega

/-- Exact compile output of the gate inspection of `ones21m 7`
    (the 15-instruction interleaved list, as pinned in
    `tests/R21GateTable.lean`). -/
def codeSmallCompiled62 : List AxiomVM.Instr :=
  [AxiomVM.Instr.pushInt 1, AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add,
   AxiomVM.Instr.pushInt 1, AxiomVM.Instr.add]

-- (A) Cap 23 and cap 1000 produce the identical artifact.
set_option maxRecDepth 10000 in
example : (checkClosedWeighted 23 .int (ones21m 7)).map
    (fun e => compile e) = some (some codeSmallCompiled62) := by decide
set_option maxRecDepth 10000 in
example : (checkClosedWeighted 1000 .int (ones21m 7)).map
    (fun e => compile e) = some (some codeSmallCompiled62) := by decide

/-- (B) The cap-20 receiver refuses the mixed evidence: the gate
    re-checks the `Raw`, and weight 23 > 20. -/
example : checkClosedWeighted 20 .int (ones21m 7) = none := by
  simp [checkClosedWeighted, weight_ones21m]
example : runClosedWeighted 20 .int (ones21m 7) = none := by
  simp [runClosedWeighted, checkClosedWeighted, weight_ones21m]

/-- (C) The refusal is not a lockout: the next legitimate input
    (`ones21m 6`, weight 20) is accepted and runs to 7. -/
example : Raw.weight (ones21m 6) = 20 := by rw [weight_ones21m]
set_option maxRecDepth 10000 in
example : runClosedWeighted 20 .int (ones21m 6) = some 7 := by decide

/-- (D) The bypass: the same 15 instructions, detached from the
    `Raw`, run under `tick` with no weight re-review. -/
def pMix62 : Process :=
  { pid := 1, code := codeSmallCompiled62, env := [], stack := [], caps := [], maxStack := 9 }

def stMix62 : KernelState :=
  { ready := [pMix62], finished := [], trapped := [], boxes := [],
    capacity := 1, maxChannels := 1,
    maxProcesses := 1, maxCode := 0, maxEnv := 0, maxStackLimit := 9, maxCaps := 0 }

example : checkBoot stMix62 = true := by decide
example : (tick 16 stMix62).finished = [(1, [.int 8])] := by decide
