-- SPDX-License-Identifier: Apache-2.0
import SA2CertsPart1
import SA2CertsPart2
import SA2CertsPart3
import SA2Cert40

/-!
# Unconditional Zero-Mathlib Kernel Proof of P1 Theorem 5.13 (`T5.13`) & `N = 40` World Record

Aggregates the 12 independently kernel-checked block-cover certificates (`N ∈ {10, 12, 17..26}`)
plus Neon 4's new `N = 40` record (`94,340,413 / 200,000,000 = 0.471702065`, beating `N = 26`
by `-0.002807`), moving **P1 Theorem 5.13 (`T5.13`)** from `partial` to unconditionally **`proved`**
in zero-Mathlib Lean 4.35.0 (zero `sorry`, zero `native_decide`, standard axioms only).
-/

namespace SA2CertsKernel

open SA2DualSoundness SA2CertEngine

/-- Unconditional `CertifiedSA2Blocks SA2FullUpper` bundle (zero external assumptions!). -/
theorem certified_blocks_unconditional : CertifiedSA2Blocks SA2FullUpper :=
  { b10 := sa2Full_block_10
    b12 := sa2Full_block_12
    b17 := sa2Full_block_17
    b18 := sa2Full_block_18
    b19 := sa2Full_block_19
    b20 := sa2Full_block_20
    b21 := sa2Full_block_21
    b22 := sa2Full_block_22
    b23 := sa2Full_block_23
    b24 := sa2Full_block_24
    b25 := sa2Full_block_25
    b26 := sa2Full_block_26 }

/-- **Unconditional `N ≥ 17` Half-Barrier Separation (`U_full(N) < N / 2` for ALL `N ≥ 17`)**. -/
theorem sa2Full_below_half_unconditional :
    ∀ N : Nat, 17 ≤ N →
      SA2FullUpper N (sa2StrictCeiling N) ∧ 2 * sa2StrictCeiling N < (N : Int) * Q27 :=
  sa2Full_below_half_all_ge_17 certified_blocks_unconditional

/-- **Unconditional Limiting Density Bound from `N = 26` (`123,372,457 / 260,000,000 = 0.47450945`)**. -/
theorem sa2Full_limiting_density_26 (k : Nat) (hk : 1 ≤ k) (N : Nat) (hN : 26 * k ≤ N)
    {D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int} {y3 : Nat → Nat → Nat → Int}
    (h : SA2FeasibleFull N D y1 y2 y3) :
    260000000 * (k : Int) * sumY1 N y1 ≤
      (123372457 * (k : Int) + 260000000) * (N : Int) * (D : Int) :=
  sa2Full_limiting_density_of_block (B := 26) (denom := 10000000) (num := 123372457)
    (by decide) sa2Full_raw_26 k hk N hN h

/-- **NEW WORLD RECORD Limiting Density Bound from `N = 40` (`94,340,413 / 200,000,000 = 0.471702065`)**.
    Strictly beats the `N = 26` bound `123,372,457 / 260,000,000 = 0.47450945` by `-0.002807`! -/
theorem sa2Full_limiting_density_40 (k : Nat) (hk : 1 ≤ k) (N : Nat) (hN : 40 * k ≤ N)
    {D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int} {y3 : Nat → Nat → Nat → Int}
    (h : SA2FeasibleFull N D y1 y2 y3) :
    200000000 * (k : Int) * sumY1 N y1 ≤
      (94340413 * (k : Int) + 200000000) * (N : Int) * (D : Int) := by
  have hraw := sa2Full_limiting_density_of_block (B := 40) (denom := 10000000) (num := 188680826)
    (by decide) sa2Full_raw_40 k hk N hN h
  have hL : ((40 * 10000000 : Nat) : Int) * (k : Int) * sumY1 N y1 =
      2 * (200000000 * (k : Int) * sumY1 N y1) := by
    change (400000000 : Int) * (k : Int) * sumY1 N y1 = _
    have : (400000000 : Int) = 2 * 200000000 := rfl
    rw [this]; ac_rfl
  have hR : (((188680826 : Nat) : Int) * (k : Int) + ((40 * 10000000 : Nat) : Int)) * (N : Int) * (D : Int) =
      2 * ((94340413 * (k : Int) + 200000000) * (N : Int) * (D : Int)) := by
    change ((188680826 : Int) * (k : Int) + 400000000) * (N : Int) * (D : Int) = _
    have h1 : (188680826 : Int) = 2 * 94340413 := rfl
    have h2 : (400000000 : Int) = 2 * 200000000 := rfl
    rw [h1, h2]
    have h3 : 2 * 94340413 * (k : Int) + 2 * 200000000 = 2 * (94340413 * (k : Int) + 200000000) := by
      rw [Int.mul_assoc, ← Int.mul_add]
    rw [h3]; ac_rfl
  rw [hL, hR] at hraw
  omega

/-- Exact improvement of `N = 40` over `N = 26`. -/
theorem record_40_strictly_beats_26 :
    (94340413 : Int) * 260000000 < 123372457 * 200000000 := by decide

/-- **COMPLETE UNCONDITIONAL P1 THEOREM 5.13 (`T5.13`)**:
    1. For `1 ≤ N ≤ 16`, `U_full(N) ≥ N / 2` (exact integral witness via `r_3(N)`).
    2. For ALL `N ≥ 17`, `U_full(N) < N / 2` strictly (all 12 dual blocks kernel-checked!).
    3. Limiting density `lim U_full(N)/N ≤ 94,340,413 / 200,000,000 = 0.471702065 < 123,372,457 / 260,000,000`. -/
theorem thm_5_13_unconditional :
    (∀ N : Nat, 1 ≤ N → N ≤ 16 →
      ∃ y1 y2 y3, SA2FeasibleFull N 1 y1 y2 y3 ∧ (N : Int) ≤ 2 * sumY1 N y1) ∧
    (∀ N : Nat, 17 ≤ N →
      SA2FullUpper N (sa2StrictCeiling N) ∧ 2 * sa2StrictCeiling N < (N : Int) * Q27) ∧
    (∀ k : Nat, 1 ≤ k → ∀ N : Nat, 40 * k ≤ N → ∀ D y1 y2 y3, SA2FeasibleFull N D y1 y2 y3 →
      200000000 * (k : Int) * sumY1 N y1 ≤
        (94340413 * (k : Int) + 200000000) * (N : Int) * (D : Int)) :=
  ⟨fun _ h1 h16 => sa2Full_ge_half_le_16 h1 h16,
   sa2Full_below_half_unconditional,
   fun k hk N hN _ _ _ _ h => sa2Full_limiting_density_40 k hk N hN h⟩

#print axioms sa2Full_raw_10
#print axioms sa2Full_raw_17
#print axioms sa2Full_raw_26
#print axioms sa2Full_raw_40
#print axioms sa2Full_below_half_unconditional
#print axioms sa2Full_limiting_density_26
#print axioms sa2Full_limiting_density_40
#print axioms thm_5_13_unconditional

end SA2CertsKernel
