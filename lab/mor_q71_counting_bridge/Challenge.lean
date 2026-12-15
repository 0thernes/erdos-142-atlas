import MORQ71CountingBridge

namespace MORQ71Challenge

open MORQ71

/-- Palomar Target 1: Unconditional Hereditary Lower Bound `2 ^ r_k(N) ≤ I_k(N)`. -/
def TargetHereditaryLower : Prop :=
  ∀ k N : Nat, 2 ≤ k → 2 ^ rothNum k N ≤ countKAPFree k N

/-- Palomar Target 2: Exact Dyadic Defect Telescoping Conservation Identity on `r_k`. -/
def TargetDyadicTelescope : Prop :=
  ∀ k a s : Nat, 2 ≤ k →
    rothNum k (2 ^ (a + s)) + weightedDefectSum (rothNum k) a s = 2 ^ s * rothNum k (2 ^ a)

/-- Palomar Target 3: Multiplicative Bad-Scale Counting Theorem for any dyadically subadditive `f`. -/
def TargetBadScaleBarrier : Prop :=
  ∀ (f : Nat → Nat) (u v a s : Nat),
    (∀ j : Nat, f (2 ^ (j + 1)) ≤ 2 * f (2 ^ j)) →
    (2 * v) ^ badScaleCount f u v a s * f (2 ^ (a + s)) ≤
      (2 * v - u) ^ badScaleCount f u v a s * 2 ^ s * f (2 ^ a)

/-- Palomar Target 4: Every-Scale Stability Eliminates Coarse Container Defect. -/
def TargetScaleStabilityKillsDefect : Prop :=
  ∀ (f : Nat → Nat) (u v a s : Nat),
    u ≤ 2 * v →
    (∀ j : Nat, a ≤ j → j < a + s → (2 * v - u) * f (2 ^ j) ≤ v * f (2 ^ (j + 1))) →
    (2 * v - u) ^ s * (2 ^ s * f (2 ^ a) - f (2 ^ (a + s))) ≤
      ((2 * v) ^ s - (2 * v - u) ^ s) * f (2 ^ (a + s))

/-- Palomar Target 5: Exact Coarse-Scale Container Coupling. -/
def TargetContainerCoupling : Prop :=
  ∀ (k q m E : Nat) (C : List Nat), 2 ≤ k →
    (∀ c ∈ C, popcount (q * m) c ≤ q * rothNum k m + E) →
    (∀ s ∈ freeMasks k (q * m), ∃ c ∈ C, isSubmask (q * m) s c = true) →
    countKAPFree k (q * m) ≤
      C.length * 2 ^ (rothNum k (q * m) + (q * rothNum k m - rothNum k (q * m)) + E)

end MORQ71Challenge
