import AxiomProofs.RestoreLimits

/-! Lane 5 tests: lane 3 round 20, R20-1.  The approved restore check
    compares two of the seven boot numbers; the proposed
    `checkRestoreLimits` compares all seven and also requires the
    snapshot to lie within its own limits. -/

open AxiomVM AxiomVM.Kernel AxiomVM.Kernel.RestoreLimits

def rlParent : Process :=
  { pid := 1, code := [], env := [], stack := [], caps := [.spawn], maxStack := 4 }
def rlOther : Process :=
  { pid := 2, code := [], env := [], stack := [], caps := [], maxStack := 4 }
def rlChild : Process :=
  { pid := 3, code := [], env := [], stack := [], caps := [], maxStack := 4 }

/-- The host's boot numbers. -/
def rlBoot : BootLimits := ⟨2, 2, 3, 16, 16, 4, 4⟩

-- R20-1's snapshot: matches capacity / maxChannels, declares the rest as 1000000
def rlGreedy : KernelState :=
  { ready := [rlParent, rlOther], finished := [], trapped := [], boxes := [],
    capacity := 2, maxChannels := 2, maxProcesses := 1000000, maxCode := 1000000,
    maxEnv := 1000000, maxStackLimit := 1000000, maxCaps := 1000000 }
example : checkRestoreBoot 2 2 rlGreedy = true := by decide
example : checkRestoreLimits rlBoot rlGreedy = false := by decide

-- the same snapshot with the host's numbers passes
def rlHonest : KernelState :=
  { rlGreedy with
      maxProcesses := 3, maxCode := 16, maxEnv := 16, maxStackLimit := 4, maxCaps := 4 }
example : checkRestoreLimits rlBoot rlHonest = true := by decide
-- and a spawn then stays within the boot numbers: a third process fits, a fourth does not
example : (spawn rlParent rlChild rlHonest).isSome = true := by decide
example : ((spawn rlParent rlChild rlHonest).bind
    (spawn rlParent { rlChild with pid := 4 })).isSome = false := by decide

-- the honest numbers, but more processes than maxProcesses: the approved check passes
def rlCrowded : KernelState :=
  { rlHonest with ready := [rlParent, rlOther, rlChild, { rlChild with pid := 4 }] }
example : checkRestoreBoot 2 2 rlCrowded = true := by decide
example : checkRestoreLimits rlBoot rlCrowded = false := by decide

-- a ready process whose declared stack bound is over maxStackLimit
def rlDeep : KernelState :=
  { rlHonest with ready := [rlParent, { rlOther with maxStack := 1000000 }] }
example : checkRestoreBoot 2 2 rlDeep = true := by decide
example : checkRestoreLimits rlBoot rlDeep = false := by decide

-- scheduling keeps the extra part
example : checkRestoreLimits rlBoot (tick 3 rlHonest) = true := by decide
