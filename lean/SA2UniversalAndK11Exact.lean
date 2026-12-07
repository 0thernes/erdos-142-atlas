-- SPDX-License-Identifier: Apache-2.0
import RookFolnerSA

/-!
# Exact Zero-Gap Round-2 Sherali–Adams Limits for `H_11` (`910/1021`) and `H_14` (`2041/2224`),
# Universal Symbolic Exact All-`k` Theorem on `K_{k+2}^{(k)}`, and Infinite Prime-Cyclic Exact Family

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard-axiom
(`[propext, Classical.choice, Quot.sound]`, with Section 3 symbolic theorems choice-free
in `[propext, Quot.sound]`) Lean 4.35.0 formalization.

## Main Machine-Checked Theorems

1. **`sa2_H11_exact_limit_910_over_1021`**:
   Closes the SOLE remaining gap in the continuous exact `SA_2(H_k)` ladder (`k = 3..12`)
   via an ultra-sparse `74`-template certificate at the exact resonance-breaking span `M = 33 = 3 * 11`:
   `lim_{N -> inf} SA_2(H_11(N)) / N = 910 / 1021`.

2. **`sa2_H14_exact_limit_2041_over_2224`**:
   NEW WORLD-RECORD highest exact zero-gap `SA_2` asymptotic limit on `[N]`
   via an ultra-sparse `60`-template certificate at `M = 26`:
   `lim_{N -> inf} SA_2(H_14(N)) / N = 2041 / 2224`.

3. **`sa2_complete_hypergraph_exact_all_k`** (Universal All-`k` Non-Symmetric Symbolic Theorem):
   For EVERY `k ≥ 3` simultaneously, on `K_{k+2}^{(k)}` with NO symmetry assumption on `y`:
   `SA_2(K_{k+2}^{(k)}) / (k + 2) = (k^3 - 4 k^2 + 6 k - 3) / (k^3 - 3 k^2 + 5 k - 2)`
   proved via the closed-form 3-weight symbolic dual
   `(W₀, W₁, W₂) = (k (k - 1) (k^2 - 3k + 3), 2 (k - 1)^3, k^2 - k + 1)`.

4. **`sa2_cyclic_prime_k_plus_2_exact_all_k` & `sa2_cyclic_prime_infinite_family`**:
   For EVERY `k ≥ 3` such that `p = k + 2` is prime (and unconditionally for INFINITELY MANY
   such `k` via a self-contained zero-Mathlib proof of Euclid's infinitude of primes), EVERY
   `k`-subset of `Z/pZ` is itself a cyclic `k`-AP, yielding the FIRST infinite exact zero-gap
   non-symmetric Round-2 Sherali–Adams family on `k`-AP hypergraphs:
   `SA_2(H_k(Z/(k+2)Z)) / (k + 2) = (k^3 - 4 k^2 + 6 k - 3) / (k^3 - 3 k^2 + 5 k - 2)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 16000000

namespace SA2UniversalAndK11Exact

open RookFolnerSA

private theorem scale_div_le {g : Int} (hg : 0 < g) {a b : Int} (h : g * a ≤ g * b) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · have hgt : b < a := Int.lt_of_not_ge hle
    have hmul : g * b < g * a := Int.mul_lt_mul_of_pos_left hgt hg
    omega

/-! ## Section 1. Exact Zero-Gap Limit `lim SA_2(H_11(N)) / N = 910 / 1021` (Closes `k = 3..12`) -/

def templates_SA2_H11_exact : List SATemplate := [
  { w := 2687, a0 := 0, d0 := 1, I := [7, 10], J := [] },
  { w := 1336, a0 := 0, d0 := 1, I := [], J := [15, 20] },
  { w := 1177, a0 := 1, d0 := 1, I := [4, 11], J := [] },
  { w := 452, a0 := 1, d0 := 1, I := [], J := [21, 22] },
  { w := 260, a0 := 2, d0 := 1, I := [8], J := [18] },
  { w := 4646, a0 := 3, d0 := 1, I := [7, 11], J := [] },
  { w := 233, a0 := 3, d0 := 1, I := [7], J := [17] },
  { w := 452, a0 := 3, d0 := 1, I := [], J := [17, 24] },
  { w := 1961, a0 := 4, d0 := 1, I := [13, 14], J := [] },
  { w := 20, a0 := 4, d0 := 1, I := [14], J := [15] },
  { w := 452, a0 := 4, d0 := 1, I := [], J := [20, 25] },
  { w := 574, a0 := 5, d0 := 1, I := [5, 15], J := [] },
  { w := 164, a0 := 6, d0 := 1, I := [9, 10], J := [] },
  { w := 2307, a0 := 9, d0 := 1, I := [11], J := [5] },
  { w := 452, a0 := 10, d0 := 1, I := [], J := [28, 31] },
  { w := 1007, a0 := 11, d0 := 1, I := [13], J := [1] },
  { w := 452, a0 := 12, d0 := 1, I := [20], J := [4] },
  { w := 5546, a0 := 12, d0 := 1, I := [21], J := [29] },
  { w := 288, a0 := 12, d0 := 1, I := [22], J := [24] },
  { w := 1007, a0 := 13, d0 := 1, I := [16], J := [28] },
  { w := 452, a0 := 13, d0 := 1, I := [17], J := [33] },
  { w := 452, a0 := 13, d0 := 1, I := [18], J := [2] },
  { w := 452, a0 := 13, d0 := 1, I := [21], J := [1] },
  { w := 473, a0 := 13, d0 := 1, I := [], J := [9, 12] },
  { w := 76, a0 := 14, d0 := 1, I := [15, 23], J := [] },
  { w := 240, a0 := 15, d0 := 1, I := [16, 22], J := [] },
  { w := 384, a0 := 15, d0 := 1, I := [16], J := [6] },
  { w := 255, a0 := 15, d0 := 1, I := [24], J := [26] },
  { w := 1146, a0 := 16, d0 := 1, I := [16, 17], J := [] },
  { w := 1039, a0 := 17, d0 := 1, I := [26], J := [29] },
  { w := 31, a0 := 17, d0 := 1, I := [27], J := [13] },
  { w := 927, a0 := 18, d0 := 1, I := [24, 28], J := [] },
  { w := 454, a0 := 18, d0 := 1, I := [19], J := [29] },
  { w := 452, a0 := 18, d0 := 1, I := [25], J := [11] },
  { w := 452, a0 := 19, d0 := 1, I := [27], J := [9] },
  { w := 91, a0 := 19, d0 := 1, I := [], J := [15, 31] },
  { w := 634, a0 := 20, d0 := 1, I := [], J := [19, 31] },
  { w := 115, a0 := 0, d0 := 2, I := [14], J := [21] },
  { w := 591, a0 := 1, d0 := 2, I := [13], J := [16] },
  { w := 634, a0 := 1, d0 := 2, I := [15], J := [14] },
  { w := 543, a0 := 2, d0 := 2, I := [14], J := [0] },
  { w := 662, a0 := 2, d0 := 2, I := [16], J := [13] },
  { w := 1788, a0 := 2, d0 := 2, I := [16], J := [21] },
  { w := 20, a0 := 2, d0 := 2, I := [], J := [7, 17] },
  { w := 634, a0 := 3, d0 := 2, I := [7], J := [12] },
  { w := 2850, a0 := 3, d0 := 2, I := [15], J := [27] },
  { w := 91, a0 := 3, d0 := 2, I := [21], J := [18] },
  { w := 5546, a0 := 3, d0 := 2, I := [], J := [12, 20] },
  { w := 119, a0 := 3, d0 := 2, I := [], J := [25, 31] },
  { w := 361, a0 := 4, d0 := 2, I := [4, 8], J := [] },
  { w := 684, a0 := 4, d0 := 2, I := [6, 14], J := [] },
  { w := 543, a0 := 4, d0 := 2, I := [4], J := [13] },
  { w := 543, a0 := 4, d0 := 2, I := [], J := [15, 26] },
  { w := 543, a0 := 6, d0 := 2, I := [8], J := [15] },
  { w := 4487, a0 := 6, d0 := 2, I := [18], J := [2] },
  { w := 182, a0 := 7, d0 := 2, I := [7, 19], J := [] },
  { w := 1201, a0 := 7, d0 := 2, I := [11, 17], J := [] },
  { w := 1016, a0 := 7, d0 := 2, I := [15], J := [31] },
  { w := 384, a0 := 7, d0 := 2, I := [], J := [8, 18] },
  { w := 2281, a0 := 8, d0 := 2, I := [16, 26], J := [] },
  { w := 91, a0 := 8, d0 := 2, I := [24], J := [19] },
  { w := 1336, a0 := 8, d0 := 2, I := [26], J := [21] },
  { w := 665, a0 := 8, d0 := 2, I := [], J := [2, 30] },
  { w := 1538, a0 := 9, d0 := 2, I := [23, 27], J := [] },
  { w := 452, a0 := 9, d0 := 2, I := [25], J := [1] },
  { w := 246, a0 := 10, d0 := 2, I := [14, 30], J := [] },
  { w := 1007, a0 := 10, d0 := 2, I := [], J := [11, 23] },
  { w := 1681, a0 := 11, d0 := 2, I := [17], J := [20] },
  { w := 1086, a0 := 12, d0 := 2, I := [12], J := [1] },
  { w := 337, a0 := 12, d0 := 2, I := [24], J := [31] },
  { w := 452, a0 := 12, d0 := 2, I := [], J := [15, 31] },
  { w := 1177, a0 := 13, d0 := 2, I := [21], J := [22] },
  { w := 1086, a0 := 13, d0 := 2, I := [], J := [0, 11] },
  { w := 2307, a0 := 13, d0 := 2, I := [], J := [18, 24] }
]

private theorem hvalid_SA2_H11 : validTemplatesBool 11 2 33 templates_SA2_H11_exact = true := by decide
private theorem hchk_SA2_H11 :
    checkAndCostPatterns [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] 2 164710 (-184801)
      (normalizeTerms false (expandTemplates 11 templates_SA2_H11_exact)) = some 1091953 := by decide
private theorem hE_SA2_H11 : absSumCoeffs (expandTemplates 11 templates_SA2_H11_exact) * 33 = 109753875 := by decide

/-- **THEOREM 1 (EXACT ZERO-GAP LIMIT `lim SA_2(H_11(N)) / N = 910 / 1021`)**:
    Closes the sole remaining gap in the continuous exact `SA_2(H_k)` ladder across `k = 3..12`! -/
theorem sa2_H11_exact_limit_910_over_1021 :
    (∀ N : Nat, ∃ y, SARoundSymFeasible 11 2 N 1021 y ∧
      SAHierarchyExact.sumR N (fun i => y [i]) = 910 * (N : Int)) ∧
    (∀ m : Nat, 1 ≤ m →
      ∀ N : Nat, 109753876 * 200560490130 ^ (2183908 * m) ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 11 2 N D y →
            1021 * (m : Int) * SAHierarchyExact.sumR N (fun i => y [i]) ≤
              (910 * (m : Int) + 1021) * (N : Int) * (D : Int)) := by
  constructor
  · intro N; exact ⟨rookY 11 2, rook_sa_lower_all_k_r 11 2 N (by decide)⟩
  · intro m hm N hN D y h
    have hup := certified_folner_upper_limit 11 2 33 [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] false (by simp)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
      (by decide) 164710 184801 (by decide) templates_SA2_H11_exact 1091953 hvalid_SA2_H11 hchk_SA2_H11 m hm N
      (by
        rw [hE_SA2_H11]
        have hp : listProd [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] = 200560490130 := rfl
        rw [hp]
        have hmax : max (33 + 1) (109753875 + 1) = 109753876 := rfl
        have hexp : 2 * (1091953 + 1) * m = 2183908 * m := by omega
        rw [hmax, hexp]; exact hN) D y h
    apply scale_div_le (g := 181) (by decide)
    have hL : (181 : Int) * (1021 * (m : Int) * SAHierarchyExact.sumR N (fun i => y [i])) =
        (184801 : Int) * (m : Int) * SAHierarchyExact.sumR N (fun i => y [i]) := by
      have : (181 : Int) * 1021 = 184801 := rfl
      rw [← Int.mul_assoc, ← Int.mul_assoc, this]
    have hR : (181 : Int) * ((910 * (m : Int) + 1021) * (N : Int) * (D : Int)) =
        (164710 * (m : Int) + 184801) * (N : Int) * (D : Int) := by
      have h1 : (181 : Int) * (910 * (m : Int) + 1021) = 164710 * (m : Int) + 184801 := by omega
      rw [← Int.mul_assoc, ← Int.mul_assoc, h1]
    rw [hL, hR]; exact hup

/-! ## Section 2. New World-Record Exact Zero-Gap Limit `lim SA_2(H_14(N)) / N = 2041 / 2224` -/

def templates_SA2_H14_exact : List SATemplate := [
  { w := 288, a0 := 0, d0 := 1, I := [0, 7], J := [] },
  { w := 43, a0 := 0, d0 := 1, I := [2, 10], J := [] },
  { w := 64, a0 := 0, d0 := 1, I := [8], J := [22] },
  { w := 16, a0 := 1, d0 := 1, I := [10, 14], J := [] },
  { w := 56, a0 := 1, d0 := 1, I := [12, 13], J := [] },
  { w := 312, a0 := 1, d0 := 1, I := [10], J := [16] },
  { w := 64, a0 := 2, d0 := 1, I := [5, 15], J := [] },
  { w := 28, a0 := 2, d0 := 1, I := [4], J := [16] },
  { w := 79, a0 := 2, d0 := 1, I := [6], J := [18] },
  { w := 19, a0 := 2, d0 := 1, I := [7], J := [1] },
  { w := 160, a0 := 2, d0 := 1, I := [8], J := [1] },
  { w := 164, a0 := 2, d0 := 1, I := [12], J := [0] },
  { w := 55, a0 := 3, d0 := 1, I := [6, 14], J := [] },
  { w := 102, a0 := 3, d0 := 1, I := [10, 15], J := [] },
  { w := 64, a0 := 3, d0 := 1, I := [12, 14], J := [] },
  { w := 239, a0 := 3, d0 := 1, I := [10], J := [0] },
  { w := 57, a0 := 4, d0 := 1, I := [7], J := [19] },
  { w := 4, a0 := 4, d0 := 1, I := [14], J := [20] },
  { w := 63, a0 := 5, d0 := 1, I := [5, 8], J := [] },
  { w := 54, a0 := 5, d0 := 1, I := [5, 10], J := [] },
  { w := 184, a0 := 5, d0 := 1, I := [8, 11], J := [] },
  { w := 63, a0 := 5, d0 := 1, I := [8, 14], J := [] },
  { w := 26, a0 := 5, d0 := 1, I := [13, 18], J := [] },
  { w := 128, a0 := 5, d0 := 1, I := [6], J := [4] },
  { w := 119, a0 := 6, d0 := 1, I := [6, 12], J := [] },
  { w := 64, a0 := 6, d0 := 1, I := [12, 19], J := [] },
  { w := 128, a0 := 6, d0 := 1, I := [9], J := [5] },
  { w := 182, a0 := 6, d0 := 1, I := [12], J := [20] },
  { w := 64, a0 := 7, d0 := 1, I := [8, 10], J := [] },
  { w := 44, a0 := 7, d0 := 1, I := [9, 10], J := [] },
  { w := 55, a0 := 7, d0 := 1, I := [11, 17], J := [] },
  { w := 54, a0 := 7, d0 := 1, I := [14, 15], J := [] },
  { w := 47, a0 := 7, d0 := 1, I := [17, 20], J := [] },
  { w := 255, a0 := 7, d0 := 1, I := [13], J := [23] },
  { w := 200, a0 := 8, d0 := 1, I := [15, 18], J := [] },
  { w := 28, a0 := 9, d0 := 1, I := [10, 11], J := [] },
  { w := 16391, a0 := 9, d0 := 1, I := [14, 16], J := [] },
  { w := 16264, a0 := 9, d0 := 1, I := [9], J := [5] },
  { w := 16408, a0 := 9, d0 := 1, I := [19], J := [23] },
  { w := 128, a0 := 9, d0 := 1, I := [21], J := [23] },
  { w := 36, a0 := 10, d0 := 1, I := [10, 22], J := [] },
  { w := 36, a0 := 10, d0 := 1, I := [11, 23], J := [] },
  { w := 106, a0 := 10, d0 := 1, I := [15, 18], J := [] },
  { w := 292, a0 := 10, d0 := 1, I := [14], J := [8] },
  { w := 23, a0 := 10, d0 := 1, I := [18], J := [24] },
  { w := 90, a0 := 11, d0 := 1, I := [16, 17], J := [] },
  { w := 64, a0 := 11, d0 := 1, I := [16, 22], J := [] },
  { w := 64, a0 := 12, d0 := 1, I := [12, 22], J := [] },
  { w := 74, a0 := 12, d0 := 1, I := [13, 18], J := [] },
  { w := 55, a0 := 12, d0 := 1, I := [14, 24], J := [] },
  { w := 83, a0 := 12, d0 := 1, I := [19, 25], J := [] },
  { w := 64, a0 := 12, d0 := 1, I := [17], J := [3] },
  { w := 64, a0 := 13, d0 := 1, I := [14, 25], J := [] },
  { w := 12, a0 := 13, d0 := 1, I := [17, 20], J := [] },
  { w := 64, a0 := 13, d0 := 1, I := [18, 25], J := [] },
  { w := 154, a0 := 13, d0 := 1, I := [20], J := [12] },
  { w := 128, a0 := 0, d0 := 2, I := [0, 26], J := [] },
  { w := 12, a0 := 0, d0 := 2, I := [8, 10], J := [] },
  { w := 64, a0 := 0, d0 := 2, I := [], J := [7, 21] },
  { w := 16264, a0 := 0, d0 := 2, I := [], J := [9, 13] }
]

private theorem hvalid_SA2_H14 : validTemplatesBool 14 2 26 templates_SA2_H14_exact = true := by decide
private theorem hchk_SA2_H14 :
    checkAndCostPatterns [2, 3, 5, 7, 11, 13, 17, 19] 2 212264 (-231296)
      (normalizeTerms false (expandTemplates 14 templates_SA2_H14_exact)) = some 1428243 := by decide
private theorem hE_SA2_H14 : absSumCoeffs (expandTemplates 14 templates_SA2_H14_exact) * 26 = 108562896 := by decide

/-- **THEOREM 2 (NEW WORLD-RECORD EXACT ZERO-GAP LIMIT `lim SA_2(H_14(N)) / N = 2041 / 2224`)**:
    Strictly surpasses `H_12` (`1221/1354`) as the highest exact zero-gap `SA_2` asymptotic limit
    on `[N]` proved in any proof assistant! -/
theorem sa2_H14_exact_limit_2041_over_2224 :
    (∀ N : Nat, ∃ y, SARoundSymFeasible 14 2 N 2224 y ∧
      SAHierarchyExact.sumR N (fun i => y [i]) = 2041 * (N : Int)) ∧
    (∀ m : Nat, 1 ≤ m →
      ∀ N : Nat, 108562897 * 9699690 ^ (2856488 * m) ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 14 2 N D y →
            2224 * (m : Int) * SAHierarchyExact.sumR N (fun i => y [i]) ≤
              (2041 * (m : Int) + 2224) * (N : Int) * (D : Int)) := by
  constructor
  · intro N; exact ⟨rookY 14 2, rook_sa_lower_all_k_r 14 2 N (by decide)⟩
  · intro m hm N hN D y h
    have hup := certified_folner_upper_limit 14 2 26 [2, 3, 5, 7, 11, 13, 17, 19] false (by simp)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
      (by decide) 212264 231296 (by decide) templates_SA2_H14_exact 1428243 hvalid_SA2_H14 hchk_SA2_H14 m hm N
      (by
        rw [hE_SA2_H14]
        have hp : listProd [2, 3, 5, 7, 11, 13, 17, 19] = 9699690 := rfl
        rw [hp]
        have hmax : max (26 + 1) (108562896 + 1) = 108562897 := rfl
        have hexp : 2 * (1428243 + 1) * m = 2856488 * m := by omega
        rw [hmax, hexp]; exact hN) D y h
    apply scale_div_le (g := 104) (by decide)
    have hL : (104 : Int) * (2224 * (m : Int) * SAHierarchyExact.sumR N (fun i => y [i])) =
        (231296 : Int) * (m : Int) * SAHierarchyExact.sumR N (fun i => y [i]) := by
      have : (104 : Int) * 2224 = 231296 := rfl
      rw [← Int.mul_assoc, ← Int.mul_assoc, this]
    have hR : (104 : Int) * ((2041 * (m : Int) + 2224) * (N : Int) * (D : Int)) =
        (212264 * (m : Int) + 231296) * (N : Int) * (D : Int) := by
      have h1 : (104 : Int) * (2041 * (m : Int) + 2224) = 212264 * (m : Int) + 231296 := by omega
      rw [← Int.mul_assoc, ← Int.mul_assoc, h1]
    rw [hL, hR]; exact hup

/-! ## Section 3. Universal Symbolic Exact All-`k` Non-Symmetric Round-2 SA on `K_{k+2}^{(k)}`
    and Infinite Prime-Cyclic Family `H_k(Z/(k+2)Z)` -/

/-- Elementary list sum helper. -/
def sumL {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | x :: xs, f => f x + sumL xs f

private theorem sumL_add {α : Type} (L : List α) (f g : α → Int) :
    sumL L (fun x => f x + g x) = sumL L f + sumL L g := by
  induction L with
  | nil => simp [sumL]
  | cons x xs ih => simp only [sumL, ih]; omega

private theorem sumL_sub {α : Type} (L : List α) (f g : α → Int) :
    sumL L (fun x => f x - g x) = sumL L f - sumL L g := by
  induction L with
  | nil => simp [sumL]
  | cons x xs ih => simp only [sumL, ih]; omega

private theorem sumL_const {α : Type} (L : List α) (c : Int) :
    sumL L (fun _ => c) = (L.length : Int) * c := by
  induction L with
  | nil => simp [sumL]
  | cons x xs ih =>
    simp only [sumL, ih, List.length_cons, Int.natCast_add]
    have h1 : ((1 : Nat) : Int) = 1 := rfl
    rw [h1, Int.add_mul, Int.one_mul]; omega

private theorem sumL_zero {α : Type} (L : List α) : sumL L (fun _ => 0) = 0 := by
  rw [sumL_const, Int.mul_zero]

private theorem sumL_congr {α : Type} {L : List α} {f g : α → Int}
    (h : ∀ x ∈ L, f x = g x) : sumL L f = sumL L g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumL, h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem sumL_mul_left {α : Type} (c : Int) (L : List α) (f : α → Int) :
    sumL L (fun x => c * f x) = c * sumL L f := by
  induction L with
  | nil => simp [sumL]
  | cons x xs ih => simp only [sumL, ih, Int.mul_add]

private theorem sumL_nonneg {α : Type} {L : List α} {f : α → Int}
    (h : ∀ x ∈ L, 0 ≤ f x) : 0 ≤ sumL L f := by
  induction L with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [sumL]; omega

private theorem sumL_swap {α β : Type} (A : List α) (B : List β) (f : α → β → Int) :
    sumL A (fun a => sumL B (fun b => f a b)) = sumL B (fun b => sumL A (fun a => f a b)) := by
  induction A with
  | nil => simp [sumL, sumL_zero]
  | cons a as ih => simp only [sumL, ih, ← sumL_add]

private theorem sumL_filter_ite {α : Type} (L : List α) (p : α → Bool) (f : α → Int) :
    sumL (L.filter p) f = sumL L (fun x => if p x then f x else 0) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [List.filter, h, sumL, ih]

private theorem sumL_ite_eq {α : Type} [DecidableEq α] {L : List α} (hnd : L.Nodup) {a : α}
    (ha : a ∈ L) (f : α → Int) :
    sumL L (fun x => if x = a then f x else 0) = f a := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [sumL]
    by_cases hxa : x = a
    · subst hxa
      rw [ite_eq_left rfl]
      have h0 : sumL xs (fun y => if y = x then f y else 0) = 0 := by
        rw [sumL_congr (g := fun _ => 0) (fun y hy => ite_eq_right (fun (e : y = x) => hnd.1 (e ▸ hy))), sumL_zero]
      omega
    · rw [ite_eq_right hxa]
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact absurd rfl hxa
      · rw [ih hnd.2 hmem]; omega

private theorem nodup_len_filter_ne {L : List Nat} (hnd : L.Nodup) {u : Nat} (hu : u ∈ L) :
    (L.filter (fun x => x != u)).length + 1 = L.length := by
  induction L with
  | nil => cases hu
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    by_cases hau : a = u
    · subst hau
      have hne : ∀ x ∈ as, (x != a) = true := fun x hx => bne_iff_ne.mpr (fun (e : x = a) => hnd.1 (e ▸ hx))
      have hfilt : as.filter (fun x => x != a) = as := List.filter_eq_self.mpr hne
      simp [List.filter, hfilt]
    · have huas : u ∈ as := by rcases List.mem_cons.mp hu with rfl | h; exact absurd rfl hau; exact h
      have hne : (a != u) = true := bne_iff_ne.mpr hau
      simp only [List.filter_cons, hne, ↓reduceIte, List.length_cons]
      have := ih hnd.2 huas; omega

private theorem nodup_len_filter_ne2 {L : List Nat} (hnd : L.Nodup) {u v : Nat}
    (hu : u ∈ L) (hv : v ∈ L) (huv : u ≠ v) :
    (L.filter (fun x => x != u && x != v)).length + 2 = L.length := by
  have hrew : L.filter (fun x => x != u && x != v) = (L.filter (fun x => x != u)).filter (fun x => x != v) := by
    rw [List.filter_filter]
    congr 1; funext x; exact Bool.and_comm _ _
  rw [hrew]
  have h1 := nodup_len_filter_ne hnd hu
  have hv' : v ∈ L.filter (fun x => x != u) := List.mem_filter.mpr ⟨hv, bne_iff_ne.mpr (Ne.symm huv)⟩
  have h2 := nodup_len_filter_ne (hnd.filter _) hv'
  omega

/-- Textbook Sherali–Adams evaluation of `∏_{i ∈ I} x_i ∏_{j ∈ J} (1 - x_j)` on a pseudo-expectation `y`. -/
def evalProdSub (I : List Nat) : List Nat → (List Nat → Int) → Int
  | [], y => y I
  | j :: js, y => evalProdSub I js y - evalProdSub (j :: I) js y

/-- Textbook Sherali–Adams lifted hyperedge constraint
    `(k - 1 - ∑_{e ∈ E} x_e) * ∏_{i ∈ I} x_i * ∏_{j ∈ J} (1 - x_j) ≥ 0`. -/
def evalSA2Edge (k : Nat) (E I J : List Nat) (y : List Nat → Int) : Int :=
  ((k - 1 : Nat) : Int) * evalProdSub I J y - sumL E (fun e => evalProdSub (e :: I) J y)

/-- Literal NON-SYMMETRIC Round-2 Sherali–Adams relaxation for an arbitrary `k`-uniform hypergraph
    `(N, isEdge)` (NO permutation symmetry or translation invariance assumed on `y`!). -/
structure SA2HyperFeasible (N k : Nat) (isEdge : List Nat → Prop) (D : Nat) (y : List Nat → Int) : Prop where
  D_pos : 0 < D
  norm  : y [] = (D : Int)
  y_set : ∀ S T : List Nat, (∀ x, x ∈ S ↔ x ∈ T) → y S = y T
  edge_lift : ∀ (E I J : List Nat), isEdge E →
    I.length + J.length ≤ 2 →
    (∀ x ∈ I, x < N) → (∀ x ∈ J, x < N) →
    0 ≤ evalSA2Edge k E I J y

/-- Boolean indicator of any independent set `A ⊆ [0, N)` avoiding `isEdge`. -/
def indicatorSA2 (A : List Nat) (S : List Nat) : Int :=
  if S.all (fun x => decide (x ∈ A)) then 1 else 0

private theorem evalProdSub_indicator (A I J : List Nat) :
    evalProdSub I J (indicatorSA2 A) =
      if I.all (fun x => decide (x ∈ A)) && J.all (fun x => !decide (x ∈ A)) then 1 else 0 := by
  induction J generalizing I with
  | nil => simp [evalProdSub, indicatorSA2]
  | cons j js ih =>
    simp only [evalProdSub, ih, List.all_cons]
    by_cases hI : I.all (fun x => decide (x ∈ A)) = true
    · by_cases hjs : js.all (fun x => !decide (x ∈ A)) = true
      · by_cases hj : j ∈ A
        · simp [hI, hjs, hj]
        · simp [hI, hjs, hj]
      · have hjsf : js.all (fun x => !decide (x ∈ A)) = false := by cases h : js.all _; rfl; exact absurd h hjs
        simp [hI, hjsf]
    · have hIf : I.all (fun x => decide (x ∈ A)) = false := by cases h : I.all _; rfl; exact absurd h hI
      simp [hIf]

/-- **INTEGRAL SOUNDNESS (`indicator_SA2HyperFeasible`)**:
    Every independent set `A ⊆ [0, N)` avoiding all hyperedges `isEdge` (each of size `k` with `Nodup`)
    is feasible for `SA2HyperFeasible N k isEdge 1` with objective `|A|`, proving `SA_2(H) ≥ α(H)`. -/
theorem indicator_SA2HyperFeasible {N k : Nat} {isEdge : List Nat → Prop}
    (hunif : ∀ E, isEdge E → E.length = k ∧ E.Nodup)
    {A : List Nat} (hnd : A.Nodup) (hlt : ∀ x ∈ A, x < N)
    (hfree : ∀ E, isEdge E → ¬(∀ e ∈ E, e ∈ A)) :
    SA2HyperFeasible N k isEdge 1 (indicatorSA2 A) ∧
    sumL (List.range N) (fun i => indicatorSA2 A [i]) = (A.length : Int) := by
  constructor
  · exact
    { D_pos := by decide
      norm := rfl
      y_set := fun S T hiff => by
        unfold indicatorSA2
        have hall : S.all (fun x => decide (x ∈ A)) = T.all (fun x => decide (x ∈ A)) := by
          cases hs : S.all (fun x => decide (x ∈ A)) with
          | true =>
            symm; apply List.all_eq_true.mpr; intro x hx
            exact List.all_eq_true.mp hs x ((hiff x).mpr hx)
          | false =>
            cases ht : T.all (fun x => decide (x ∈ A)) with
            | false => rfl
            | true =>
              have hs' : S.all (fun x => decide (x ∈ A)) = true :=
                List.all_eq_true.mpr (fun x hx => List.all_eq_true.mp ht x ((hiff x).mp hx))
              rw [hs'] at hs; cases hs
        rw [hall]
      edge_lift := fun E I J hE _ _ _ => by
        unfold evalSA2Edge
        obtain ⟨hElen, _⟩ := hunif E hE
        rw [evalProdSub_indicator]
        by_cases hIJ : (I.all (fun x => decide (x ∈ A)) && J.all (fun x => !decide (x ∈ A))) = true
        · rw [ite_eq_left hIJ]
          have hsum : sumL E (fun e => evalProdSub (e :: I) J (indicatorSA2 A)) =
              ((E.filter (fun e => decide (e ∈ A))).length : Int) := by
            have hstep : ∀ e ∈ E, evalProdSub (e :: I) J (indicatorSA2 A) =
                if decide (e ∈ A) then 1 else 0 := by
              intro e _; rw [evalProdSub_indicator]
              simp only [Bool.and_eq_true] at hIJ
              simp [List.all_cons, hIJ.1, hIJ.2]
            rw [sumL_congr hstep, ← sumL_filter_ite, sumL_const, Int.mul_one]
          rw [hsum, Int.mul_one]
          have hlt_k : (E.filter (fun e => decide (e ∈ A))).length < E.length := by
            have hle := List.length_filter_le (fun e => decide (e ∈ A)) E
            by_cases heq : (E.filter (fun e => decide (e ∈ A))).length = E.length
            · exfalso; apply hfree E hE
              intro e he
              by_cases hea : e ∈ A
              · exact hea
              · exfalso
                have hnot : (E.filter (fun x => !decide (x ∈ A))).length ≥ 1 := by
                  have hm : e ∈ E.filter (fun x => !decide (x ∈ A)) := List.mem_filter.mpr ⟨he, by simp [hea]⟩
                  cases hq : E.filter (fun x => !decide (x ∈ A)) with
                  | nil => rw [hq] at hm; cases hm
                  | cons _ _ => simp
                have htot : ∀ (L : List Nat) (p : Nat → Bool), (L.filter p).length + (L.filter (fun x => !p x)).length = L.length := by
                  intro L p; induction L with | nil => rfl | cons x xs ih => cases h : p x <;> simp [List.filter, h] <;> omega
                have := htot E (fun x => decide (x ∈ A)); omega
            · omega
          omega
        · have hbf : (I.all (fun x => decide (x ∈ A)) && J.all (fun x => !decide (x ∈ A))) = false := by
            cases h : (I.all (fun x => decide (x ∈ A)) && J.all (fun x => !decide (x ∈ A))); rfl; exact absurd h hIJ
          rw [hbf]
          have h0 : sumL E (fun e => evalProdSub (e :: I) J (indicatorSA2 A)) = 0 := by
            rw [sumL_congr (g := fun _ => 0) (fun e _ => by
              rw [evalProdSub_indicator]
              have hbf2 : ((e :: I).all (fun x => decide (x ∈ A)) && J.all (fun x => !decide (x ∈ A))) = false := by
                simp only [List.all_cons, Bool.and_eq_false_iff] at hbf ⊢
                rcases hbf with h1 | h2
                · left; rw [h1]; simp
                · right; exact h2
              rw [hbf2]; rfl), sumL_zero]
          rw [h0]; simp }
  · have hfilt : sumL (List.range N) (fun i => indicatorSA2 A [i]) =
        ((List.range N).filter (fun i => decide (i ∈ A))).length := by
      have hc : ∀ i ∈ List.range N, indicatorSA2 A [i] = if decide (i ∈ A) then 1 else 0 := by
        intro i _; unfold indicatorSA2; simp
      rw [sumL_congr hc, ← sumL_filter_ite, sumL_const, Int.mul_one]
    rw [hfilt]
    have hperm : ((List.range N).filter (fun i => decide (i ∈ A))).Perm A := by
      apply (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) hnd).mpr
      intro x; simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hlt x h, h⟩⟩
    rw [hperm.length_eq]

/-- Closed-form Round-2 Rook polynomials `D(k) = k^3 - 3k^2 + 5k - 2` and `N(k) = k^3 - 4k^2 + 6k - 3`. -/
def rookD2Int (k : Int) : Int := k * (k * k) - 3 * (k * k) + 5 * k - 2
def rookY1Int (k : Int) : Int := k * (k * k) - 4 * (k * k) + 6 * k - 3
def rookY2Int (k : Int) : Int := k * (k * k) - 5 * (k * k) + 8 * k - 4
def rookY3Int (k : Int) : Int := k * (k * k) - 6 * (k * k) + 11 * k - 6

def rookD2Nat (k : Nat) : Nat := (rookD2Int (k : Int)).toNat

-- Reusable integer polynomial expansion lemmas so every degree-≤4 identity closes in 1 line:
private theorem expand_lin_quad (a b c d e : Int) (x : Int) :
    (a * x + b) * (c * (x * x) + d * x + e) =
    (a * c) * (x * (x * x)) + (a * d + b * c) * (x * x) + (a * e + b * d) * x + b * e := by
  have t1 : (a * x) * (c * (x * x)) = (a * c) * (x * (x * x)) := by ac_rfl
  have t2 : (a * x) * (d * x) = (a * d) * (x * x) := by ac_rfl
  have t3 : (a * x) * e = (a * e) * x := by ac_rfl
  have t4 : b * (c * (x * x)) = (b * c) * (x * x) := by ac_rfl
  have t5 : b * (d * x) = (b * d) * x := by ac_rfl
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, t1, t2, t3, t4, t5]
  rw [Int.add_mul (a * d), Int.add_mul (a * e)]
  omega

private theorem expand_lin_cubic (a b c d e f : Int) (x : Int) :
    (a * x + b) * (c * (x * (x * x)) + d * (x * x) + e * x + f) =
    (a * c) * (x * (x * (x * x))) + (a * d + b * c) * (x * (x * x)) +
    (a * e + b * d) * (x * x) + (a * f + b * e) * x + b * f := by
  have t1 : (a * x) * (c * (x * (x * x))) = (a * c) * (x * (x * (x * x))) := by ac_rfl
  have t2 : (a * x) * (d * (x * x)) = (a * d) * (x * (x * x)) := by ac_rfl
  have t3 : (a * x) * (e * x) = (a * e) * (x * x) := by ac_rfl
  have t4 : (a * x) * f = (a * f) * x := by ac_rfl
  have t5 : b * (c * (x * (x * x))) = (b * c) * (x * (x * x)) := by ac_rfl
  have t6 : b * (d * (x * x)) = (b * d) * (x * x) := by ac_rfl
  have t7 : b * (e * x) = (b * e) * x := by ac_rfl
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add,
      t1, t2, t3, t4, t5, t6, t7]
  rw [Int.add_mul (a * d), Int.add_mul (a * e), Int.add_mul (a * f)]
  omega

private theorem rookD2Int_pos {k : Int} (hk : 3 ≤ k) : 0 < rookD2Int k := by
  unfold rookD2Int
  have hd : 0 ≤ k - 3 := by omega
  have h2 : 0 ≤ (k - 3) * (k - 3) := Int.mul_nonneg hd hd
  have h3 : 0 ≤ (k - 3) * ((k - 3) * (k - 3)) := Int.mul_nonneg hd h2
  have hsq : (k - 3) * (k - 3) = k * k - 6 * k + 9 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have hcu : (k - 3) * (k * k - 6 * k + 9) = k * (k * k) - 9 * (k * k) + 27 * k - 27 := by
    have h := expand_lin_quad 1 (-3) 1 (-6) 9 k
    have hL : (1 * k + -3) * (1 * (k * k) + -6 * k + 9) = (k - 3) * (k * k - 6 * k + 9) := by
      have a1 : (1 : Int) * k + -3 = k - 3 := by omega
      have a2 : (1 : Int) * (k * k) + -6 * k + 9 = k * k - 6 * k + 9 := by omega
      rw [a1, a2]
    rw [hL] at h
    have c1 : (1 : Int) * 1 = 1 := rfl
    have c2 : (1 : Int) * -6 + -3 * 1 = -9 := rfl
    have c3 : (1 : Int) * 9 + -3 * -6 = 27 := rfl
    have c4 : (-3 : Int) * 9 = -27 := rfl
    rw [c1, c2, c3, c4] at h; omega
  rw [hsq] at h2 h3
  rw [hcu] at h3
  omega

private def dedupNat : List Nat → List Nat
  | [] => []
  | x :: xs => let r := dedupNat xs; if x ∈ r then r else x :: r

private theorem mem_dedupNat (S : List Nat) (z : Nat) : z ∈ dedupNat S ↔ z ∈ S := by
  induction S with
  | nil => simp [dedupNat]
  | cons x xs ih =>
    unfold dedupNat; dsimp only
    by_cases h : x ∈ dedupNat xs
    · simp only [h, ↓reduceIte, ih, List.mem_cons]
      exact ⟨fun hz => Or.inr hz, fun hz => by rcases hz with rfl | hz'; exact ih.mp h; exact hz'⟩
    · simp only [h, ↓reduceIte, List.mem_cons, ih]

private theorem dedupNat_nodup (S : List Nat) : (dedupNat S).Nodup := by
  induction S with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    unfold dedupNat; dsimp only
    by_cases h : x ∈ dedupNat xs
    · simp only [h, ↓reduceIte]; exact ih
    · simp only [h, ↓reduceIte]; exact List.nodup_cons.mpr ⟨h, ih⟩

/-- Universal cardinality-symmetric Round-2 Rook pseudo-distribution `rookSym2 k`. -/
def rookSym2 (k : Nat) (S : List Nat) : Int :=
  match (dedupNat S).length with
  | 0 => rookD2Int k
  | 1 => rookY1Int k
  | 2 => rookY2Int k
  | _ => rookY3Int k

private theorem rookSym2_y_set (k : Nat) {S T : List Nat} (hiff : ∀ x, x ∈ S ↔ x ∈ T) :
    rookSym2 k S = rookSym2 k T := by
  unfold rookSym2
  have hperm : (dedupNat S).Perm (dedupNat T) :=
    (List.perm_ext_iff_of_nodup (dedupNat_nodup S) (dedupNat_nodup T)).mpr
      (fun x => by rw [mem_dedupNat, mem_dedupNat, hiff x])
  rw [hperm.length_eq]

private theorem evalProdSub_y_set {y : List Nat → Int}
    (yset : ∀ S T, (∀ x, x ∈ S ↔ x ∈ T) → y S = y T)
    {I1 I2 : List Nat} (hI : ∀ x, x ∈ I1 ↔ x ∈ I2) (J : List Nat) :
    evalProdSub I1 J y = evalProdSub I2 J y := by
  induction J generalizing I1 I2 with
  | nil => exact yset I1 I2 hI
  | cons j js ih =>
    simp only [evalProdSub]
    have h1 := ih hI
    have h2 := ih (I1 := j :: I1) (I2 := j :: I2) (fun x => by simp only [List.mem_cons, hI x])
    omega

private theorem evalProdSub_zero_of_mem {y : List Nat → Int}
    (yset : ∀ S T, (∀ x, x ∈ S ↔ x ∈ T) → y S = y T)
    {I J : List Nat} {x : Nat} (hxI : x ∈ I) (hxJ : x ∈ J) :
    evalProdSub I J y = 0 := by
  induction J generalizing I with
  | nil => cases hxJ
  | cons j js ih =>
    simp only [evalProdSub]
    rcases List.mem_cons.mp hxJ with hxj | hmem
    · subst hxj
      have hsame : evalProdSub (x :: I) js y = evalProdSub I js y :=
        evalProdSub_y_set yset (fun z => by
          simp only [List.mem_cons]; exact ⟨fun h => by rcases h with rfl | h'; exact hxI; exact h', Or.inr⟩) js
      omega
    · rw [ih hxI hmem, ih (List.mem_cons_of_mem j hxI) hmem]; omega

private theorem filter_eq_nil_of_all_false {α : Type} (p : α → Bool) :
    ∀ L : List α, (∀ x ∈ L, p x = false) → L.filter p = []
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.filter_cons, h x (List.mem_cons_self ..), Bool.false_eq_true, ↓reduceIte]
    exact filter_eq_nil_of_all_false p xs (fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem filter_congr_mem {α : Type} {p q : α → Bool} :
    ∀ L : List α, (∀ x ∈ L, p x = q x) → L.filter p = L.filter q
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.filter_cons, h x (List.mem_cons_self ..)]
    rw [filter_congr_mem xs (fun y hy => h y (List.mem_cons_of_mem x hy))]

/-- **UNIVERSAL ROOK LOWER BOUND (`rook_SA2HyperFeasible`)**:
    For EVERY `k ≥ 3`, EVERY `N`, and EVERY `k`-uniform hypergraph `isEdge`, the Rook
    pseudo-distribution `rookSym2 k` is feasible for `SA2HyperFeasible N k isEdge (rookD2Nat k)`
    with exact objective `(k^3 - 4k^2 + 6k - 3) * N`! -/
theorem rook_SA2HyperFeasible {N k : Nat} (hk : 3 ≤ k) {isEdge : List Nat → Prop}
    (hunif : ∀ E, isEdge E → E.length = k ∧ E.Nodup) :
    SA2HyperFeasible N k isEdge (rookD2Nat k) (rookSym2 k) ∧
    (rookD2Nat k : Int) = rookD2Int k ∧
    sumL (List.range N) (fun i => rookSym2 k [i]) = rookY1Int k * (N : Int) := by
  have hkI : (3 : Int) ≤ (k : Int) := by omega
  have hDpos : 0 < rookD2Int (k : Int) := rookD2Int_pos hkI
  have hDnat : (rookD2Nat k : Int) = rookD2Int (k : Int) := by unfold rookD2Nat; omega
  have hyset : ∀ S T, (∀ x, x ∈ S ↔ x ∈ T) → rookSym2 k S = rookSym2 k T := fun _ _ h => rookSym2_y_set k h
  have hkk : ∀ x : Int, 0 ≤ x → 0 ≤ x * x := fun x hx => Int.mul_nonneg hx hx
  have hk_1 : (0 : Int) ≤ (k : Int) - 1 := by omega
  have hk_2 : (0 : Int) ≤ (k : Int) - 2 := by omega
  have hy0 : rookSym2 k [] = rookD2Int (k : Int) := rfl
  have hy1 : ∀ a : Nat, rookSym2 k [a] = rookY1Int (k : Int) := fun _ => rfl
  have hy2 : ∀ a b : Nat, a ≠ b → rookSym2 k [a, b] = rookY2Int (k : Int) := by
    intro a b hab
    have hlen : (dedupNat [a, b]).length = 2 := by
      dsimp only [dedupNat]; simp only [List.not_mem_nil, ↓reduceIte, List.mem_cons, or_false, hab, List.length_cons, List.length_nil]
    unfold rookSym2; rw [hlen]; rfl
  have hy3 : ∀ a b c : Nat, a ≠ b → a ≠ c → b ≠ c → rookSym2 k [a, b, c] = rookY3Int (k : Int) := by
    intro a b c hab hac hbc
    have hlen : (dedupNat [a, b, c]).length = 3 := by
      dsimp only [dedupNat]; simp only [List.not_mem_nil, ↓reduceIte, List.mem_cons, or_false, hab, hac, hbc, List.length_cons, List.length_nil]
    unfold rookSym2; rw [hlen]; rfl
  have hsum_split : ∀ (E : List Nat) (p : Nat → Bool) (v1 v2 : Int),
      sumL E (fun e => if p e then v1 else v2) =
      ((E.filter p).length : Int) * v1 + ((E.filter (fun e => !p e)).length : Int) * v2 := by
    intro E p v1 v2
    induction E with
    | nil => simp [sumL]
    | cons a as ih =>
      cases h : p a <;> simp [List.filter, h, sumL, ih, Int.natCast_add, Int.add_mul] <;> omega
  have hlen_split : ∀ (E : List Nat) (p : Nat → Bool),
      (E.filter p).length + (E.filter (fun e => !p e)).length = E.length := by
    intro E p; induction E with | nil => rfl | cons a as ih => cases h : p a <;> simp [List.filter, h] <;> omega
  have hfilt_eq1 : ∀ {E : List Nat}, E.Nodup → ∀ a : Nat,
      (E.filter (fun e => decide (e = a))).length = if a ∈ E then 1 else 0 := by
    intro E hnd a
    induction E with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      by_cases hxa : x = a
      · subst hxa
        have h0 : xs.filter (fun e => decide (e = x)) = [] :=
          filter_eq_nil_of_all_false _ xs (fun y hy => decide_eq_false (fun (e : y = x) => hnd.1 (e ▸ hy)))
        simp only [List.filter_cons, decide_true, ↓reduceIte, h0, List.length_cons, List.length_nil, List.mem_cons, true_or]
      · have hxa' : a ≠ x := Ne.symm hxa
        simp only [List.filter_cons, decide_eq_false hxa, Bool.false_eq_true, ↓reduceIte, List.mem_cons, hxa', false_or]
        exact ih hnd.2
  have hfilt_eq2 : ∀ {E : List Nat}, E.Nodup → ∀ a b : Nat, a ≠ b →
      (E.filter (fun e => decide (e = a ∨ e = b))).length = (if a ∈ E then 1 else 0) + (if b ∈ E then 1 else 0) := by
    intro E hnd a b hab
    induction E with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      have ih' := ih hnd.2
      by_cases hxa : x = a
      · subst hxa
        have hfb : xs.filter (fun e => decide (e = x ∨ e = b)) = xs.filter (fun e => decide (e = b)) :=
          filter_congr_mem xs (fun y hy => by
            have hyx : y ≠ x := fun (e : y = x) => hnd.1 (e ▸ hy)
            simp [hyx])
        simp only [List.filter_cons, true_or, decide_true, ↓reduceIte, List.length_cons, hfb, hfilt_eq1 hnd.2 b,
            List.mem_cons, Ne.symm hab, false_or]
        omega
      · by_cases hxb : x = b
        · subst hxb
          have hfa : xs.filter (fun e => decide (e = a ∨ e = x)) = xs.filter (fun e => decide (e = a)) :=
            filter_congr_mem xs (fun y hy => by
              have hyx : y ≠ x := fun (e : y = x) => hnd.1 (e ▸ hy)
              simp [hyx])
          simp only [List.filter_cons, or_true, decide_true, ↓reduceIte, List.length_cons, hfa, hfilt_eq1 hnd.2 a,
              List.mem_cons, hab, false_or, true_or]
        · have hnot : ¬(x = a ∨ x = b) := fun h => by rcases h with h1 | h2; exact hxa h1; exact hxb h2
          simp only [List.filter_cons, decide_eq_false hnot, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
              Ne.symm hxa, Ne.symm hxb, false_or]
          exact ih'
  have hpoly00 : 0 ≤ ((k : Int) - 1) * rookD2Int (k : Int) - (k : Int) * rookY1Int (k : Int) := by
    let K : Int := (k : Int)
    change 0 ≤ (K - 1) * rookD2Int K - K * rookY1Int K
    unfold rookD2Int rookY1Int
    have hL1 := expand_lin_cubic 1 (-1) 1 (-3) 5 (-2) K
    have hL2 := expand_lin_cubic 1 0 1 (-4) 6 (-3) K
    have eL1 : (1 * K + -1) * (1 * (K * (K * K)) + -3 * (K * K) + 5 * K + -2) =
        (K - 1) * (K * (K * K) - 3 * (K * K) + 5 * K - 2) := by
      have a1 : 1 * K + -1 = K - 1 := by omega
      have a2 : 1 * (K * (K * K)) + -3 * (K * K) + 5 * K + -2 = K * (K * K) - 3 * (K * K) + 5 * K - 2 := by omega
      rw [a1, a2]
    have eL2 : (1 * K + 0) * (1 * (K * (K * K)) + -4 * (K * K) + 6 * K + -3) =
        K * (K * (K * K) - 4 * (K * K) + 6 * K - 3) := by
      have a1 : 1 * K + 0 = K := by omega
      have a2 : 1 * (K * (K * K)) + -4 * (K * K) + 6 * K + -3 = K * (K * K) - 4 * (K * K) + 6 * K - 3 := by omega
      rw [a1, a2]
    rw [eL1] at hL1; rw [eL2] at hL2
    have hR : (K - 1) * (K - 1) = K * K - 2 * K + 1 := by rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have hsq := hkk (K - 1) (by omega)
    have hdiff : (K - 1) * (K * (K * K) - 3 * (K * K) + 5 * K - 2) -
        K * (K * (K * K) - 4 * (K * K) + 6 * K - 3) = 2 * ((K - 1) * (K - 1)) := by
      rw [hL1, hL2, hR]; omega
    omega
  have hpoly10_1 : 0 ≤ ((k : Int) - 2) * rookY1Int (k : Int) - ((k : Int) - 1) * rookY2Int (k : Int) := by
    let K : Int := (k : Int)
    change 0 ≤ (K - 2) * rookY1Int K - (K - 1) * rookY2Int K
    unfold rookY1Int rookY2Int
    have hL1 := expand_lin_cubic 1 (-2) 1 (-4) 6 (-3) K
    have hL2 := expand_lin_cubic 1 (-1) 1 (-5) 8 (-4) K
    have eL1 : (1 * K + -2) * (1 * (K * (K * K)) + -4 * (K * K) + 6 * K + -3) =
        (K - 2) * (K * (K * K) - 4 * (K * K) + 6 * K - 3) := by
      have a1 : 1 * K + -2 = K - 2 := by omega
      have a2 : 1 * (K * (K * K)) + -4 * (K * K) + 6 * K + -3 = K * (K * K) - 4 * (K * K) + 6 * K - 3 := by omega
      rw [a1, a2]
    have eL2 : (1 * K + -1) * (1 * (K * (K * K)) + -5 * (K * K) + 8 * K + -4) =
        (K - 1) * (K * (K * K) - 5 * (K * K) + 8 * K - 4) := by
      have a1 : 1 * K + -1 = K - 1 := by omega
      have a2 : 1 * (K * (K * K)) + -5 * (K * K) + 8 * K + -4 = K * (K * K) - 5 * (K * K) + 8 * K - 4 := by omega
      rw [a1, a2]
    rw [eL1] at hL1; rw [eL2] at hL2
    have hR : (K - 1) * (K - 2) = K * K - 3 * K + 2 := by rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have hnn : 0 ≤ (K - 1) * (K - 2) := Int.mul_nonneg (by omega) (by omega)
    have hdiff : (K - 2) * (K * (K * K) - 4 * (K * K) + 6 * K - 3) -
        (K - 1) * (K * (K * K) - 5 * (K * K) + 8 * K - 4) = (K - 1) * (K - 2) := by
      rw [hL1, hL2, hR]; omega
    omega
  have hpoly20_2 : ((k : Int) - 3) * rookY2Int (k : Int) - ((k : Int) - 2) * rookY3Int (k : Int) = 0 := by
    let K : Int := (k : Int)
    change (K - 3) * rookY2Int K - (K - 2) * rookY3Int K = 0
    unfold rookY2Int rookY3Int
    have hL1 := expand_lin_cubic 1 (-3) 1 (-5) 8 (-4) K
    have hL2 := expand_lin_cubic 1 (-2) 1 (-6) 11 (-6) K
    have eL1 : (1 * K + -3) * (1 * (K * (K * K)) + -5 * (K * K) + 8 * K + -4) =
        (K - 3) * (K * (K * K) - 5 * (K * K) + 8 * K - 4) := by
      have a1 : 1 * K + -3 = K - 3 := by omega
      have a2 : 1 * (K * (K * K)) + -5 * (K * K) + 8 * K + -4 = K * (K * K) - 5 * (K * K) + 8 * K - 4 := by omega
      rw [a1, a2]
    have eL2 : (1 * K + -2) * (1 * (K * (K * K)) + -6 * (K * K) + 11 * K + -6) =
        (K - 2) * (K * (K * K) - 6 * (K * K) + 11 * K - 6) := by
      have a1 : 1 * K + -2 = K - 2 := by omega
      have a2 : 1 * (K * (K * K)) + -6 * (K * K) + 11 * K + -6 = K * (K * K) - 6 * (K * K) + 11 * K - 6 := by omega
      rw [a1, a2]
    rw [eL1] at hL1; rw [eL2] at hL2; rw [hL1, hL2]; omega
  have hf01 : rookD2Int (k : Int) - rookY1Int (k : Int) = (k : Int) * (k : Int) - (k : Int) + 1 := by unfold rookD2Int rookY1Int; omega
  have hf11 : rookY1Int (k : Int) - rookY2Int (k : Int) = ((k : Int) - 1) * ((k : Int) - 1) := by
    unfold rookY1Int rookY2Int; rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have hf21 : rookY2Int (k : Int) - rookY3Int (k : Int) = ((k : Int) - 1) * ((k : Int) - 2) := by
    unfold rookY2Int rookY3Int; rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have hf02 : rookD2Int (k : Int) - 2 * rookY1Int (k : Int) + rookY2Int (k : Int) = (k : Int) := by unfold rookD2Int rookY1Int rookY2Int; omega
  have hf12 : rookY1Int (k : Int) - 2 * rookY2Int (k : Int) + rookY3Int (k : Int) = (k : Int) - 1 := by unfold rookY1Int rookY2Int rookY3Int; omega
  have hy12_nn : 0 ≤ rookY1Int (k : Int) - rookY2Int (k : Int) := by rw [hf11]; exact hkk _ hk_1
  have hy23_nn : 0 ≤ rookY2Int (k : Int) - rookY3Int (k : Int) := by rw [hf21]; exact Int.mul_nonneg hk_1 hk_2
  have hbase01 : 0 ≤ ((k : Int) - 1) * (rookD2Int (k : Int) - rookY1Int (k : Int)) - (k : Int) * (rookY1Int (k : Int) - rookY2Int (k : Int)) := by
    rw [hf01, hf11]
    let K : Int := (k : Int)
    change 0 ≤ (K - 1) * (K * K - K + 1) - K * ((K - 1) * (K - 1))
    have h1 := expand_lin_quad 1 (-1) 1 (-1) 1 K
    have h2 := expand_lin_quad 1 0 1 (-2) 1 K
    have e1 : (1 * K + -1) * (1 * (K * K) + -1 * K + 1) = (K - 1) * (K * K - K + 1) := by
      have a1 : 1 * K + -1 = K - 1 := by omega
      have a2 : 1 * (K * K) + -1 * K + 1 = K * K - K + 1 := by omega
      rw [a1, a2]
    have hsq : (K - 1) * (K - 1) = K * K - 2 * K + 1 := by rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have e2 : (1 * K + 0) * (1 * (K * K) + -2 * K + 1) = K * ((K - 1) * (K - 1)) := by
      have a1 : 1 * K + 0 = K := by omega
      have a2 : 1 * (K * K) + -2 * K + 1 = (K - 1) * (K - 1) := by rw [hsq]; omega
      rw [a1, a2]
    rw [e1] at h1; rw [e2] at h2; rw [h1, h2]; omega
  refine ⟨{ D_pos := by omega
            norm := by rw [hy0, hDnat]
            y_set := fun S T hiff => hyset S T hiff
            edge_lift := fun E I J hE hlen _ _ => ?_ }, hDnat, ?_⟩
  · obtain ⟨hElen, hEnd⟩ := hunif E hE
    have hk1_cast : ((k - 1 : Nat) : Int) = (k : Int) - 1 := by omega
    unfold evalSA2Edge; rw [hk1_cast]
    match I, J, hlen with
    | [], [], _ =>
      simp only [evalProdSub, hy0, sumL_congr (g := fun _ => rookY1Int (k : Int)) (fun _ _ => hy1 _), sumL_const, hElen]
      exact hpoly00
    | [a], [], _ =>
      simp only [evalProdSub, hy1]
      have hstep : ∀ e ∈ E, rookSym2 k [e, a] = if decide (e = a) then rookY1Int (k : Int) else rookY2Int (k : Int) := by
        intro e _
        by_cases hea : e = a
        · subst hea; simp [hyset [e, e] [e] (fun z => by simp), hy1]
        · simp [hea, hy2 e a hea]
      rw [sumL_congr hstep, hsum_split, hfilt_eq1 hEnd a]
      have hsp := hlen_split E (fun e => decide (e = a))
      rw [hfilt_eq1 hEnd a, hElen] at hsp
      by_cases haE : a ∈ E <;> simp only [haE, ↓reduceIte] at hsp ⊢
      · have h2 : ((E.filter (fun e => !decide (e = a))).length : Int) = (k : Int) - 1 := by omega
        rw [h2]; have h1 : ((1 : Nat) : Int) = 1 := rfl; rw [h1, Int.one_mul]
        have hsub : ((k : Int) - 1) * rookY1Int (k : Int) - (rookY1Int (k : Int) + ((k : Int) - 1) * rookY2Int (k : Int)) =
            ((k : Int) - 2) * rookY1Int (k : Int) - ((k : Int) - 1) * rookY2Int (k : Int) := by
          rw [Int.sub_mul ((k : Int)) 1, Int.sub_mul ((k : Int)) 2]; omega
        omega
      · have h2 : ((E.filter (fun e => !decide (e = a))).length : Int) = (k : Int) := by omega
        rw [h2]; simp only [Int.natCast_zero, Int.zero_mul, Int.zero_add]
        have hdiff : ((k : Int) - 1) * rookY1Int (k : Int) - (k : Int) * rookY2Int (k : Int) =
            (((k : Int) - 2) * rookY1Int (k : Int) - ((k : Int) - 1) * rookY2Int (k : Int)) + (rookY1Int (k : Int) - rookY2Int (k : Int)) := by
          rw [Int.sub_mul ((k : Int)) 1 (rookY1Int _), Int.sub_mul ((k : Int)) 2 (rookY1Int _), Int.sub_mul ((k : Int)) 1 (rookY2Int _)]; omega
        omega
    | [a, b], [], _ =>
      by_cases hab : a = b
      · subst hab
        have heq1 : evalProdSub [a, a] [] (rookSym2 k) = rookY1Int (k : Int) := by
          simp only [evalProdSub]; exact (hyset [a, a] [a] (fun z => by simp)).trans (hy1 a)
        have heq2 : ∀ e ∈ E, evalProdSub [e, a, a] [] (rookSym2 k) = if decide (e = a) then rookY1Int (k : Int) else rookY2Int (k : Int) := by
          intro e _; simp only [evalProdSub]
          by_cases hea : e = a
          · subst hea; simp [hyset [e, e, e] [e] (fun z => by simp), hy1]
          · simp [hea, (hyset [e, a, a] [e, a] (fun z => by simp)).trans (hy2 e a hea)]
        rw [heq1, sumL_congr heq2, hsum_split, hfilt_eq1 hEnd a]
        have hsp := hlen_split E (fun e => decide (e = a))
        rw [hfilt_eq1 hEnd a, hElen] at hsp
        by_cases haE : a ∈ E <;> simp only [haE, ↓reduceIte] at hsp ⊢
        · have h2 : ((E.filter (fun e => !decide (e = a))).length : Int) = (k : Int) - 1 := by omega
          rw [h2]; have h1 : ((1 : Nat) : Int) = 1 := rfl; rw [h1, Int.one_mul]
          have hsub : ((k : Int) - 1) * rookY1Int (k : Int) - (rookY1Int (k : Int) + ((k : Int) - 1) * rookY2Int (k : Int)) =
              ((k : Int) - 2) * rookY1Int (k : Int) - ((k : Int) - 1) * rookY2Int (k : Int) := by
            rw [Int.sub_mul ((k : Int)) 1, Int.sub_mul ((k : Int)) 2]; omega
          omega
        · have h2 : ((E.filter (fun e => !decide (e = a))).length : Int) = (k : Int) := by omega
          rw [h2]; simp only [Int.natCast_zero, Int.zero_mul, Int.zero_add]
          have hdiff : ((k : Int) - 1) * rookY1Int (k : Int) - (k : Int) * rookY2Int (k : Int) =
              (((k : Int) - 2) * rookY1Int (k : Int) - ((k : Int) - 1) * rookY2Int (k : Int)) + (rookY1Int (k : Int) - rookY2Int (k : Int)) := by
            rw [Int.sub_mul ((k : Int)) 1 (rookY1Int _), Int.sub_mul ((k : Int)) 2 (rookY1Int _), Int.sub_mul ((k : Int)) 1 (rookY2Int _)]; omega
          omega
      · simp only [evalProdSub, hy2 a b hab]
        have hstep : ∀ e ∈ E, rookSym2 k [e, a, b] = if decide (e = a ∨ e = b) then rookY2Int (k : Int) else rookY3Int (k : Int) := by
          intro e _
          by_cases hea : e = a
          · subst hea; simp [(hyset [e, e, b] [e, b] (fun z => by simp)).trans (hy2 e b hab)]
          · by_cases heb : e = b
            · subst heb
              have heq : rookSym2 k [e, a, e] = rookY2Int (k : Int) :=
                (hyset [e, a, e] [a, e] (fun z => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false]
                  exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl <;> simp⟩)).trans (hy2 a e hab)
              simp [heq]
            · simp [hea, heb, hy3 e a b hea heb hab]
        rw [sumL_congr hstep, hsum_split, hfilt_eq2 hEnd a b hab]
        have hsp := hlen_split E (fun e => decide (e = a ∨ e = b))
        rw [hfilt_eq2 hEnd a b hab, hElen] at hsp
        have hc2 : ∀ c : Nat, c ≤ 2 →
            0 ≤ ((k : Int) - 1 - (c : Int)) * rookY2Int (k : Int) - ((k : Int) - (c : Int)) * rookY3Int (k : Int) := by
          intro c hc
          have hdiff : ((k : Int) - 1 - (c : Int)) * rookY2Int (k : Int) - ((k : Int) - (c : Int)) * rookY3Int (k : Int) =
              (((k : Int) - 3) * rookY2Int (k : Int) - ((k : Int) - 2) * rookY3Int (k : Int)) + (2 - (c : Int)) * (rookY2Int (k : Int) - rookY3Int (k : Int)) := by
            rw [Int.sub_mul ((k : Int) - 1) (c : Int), Int.sub_mul (k : Int) 1,
                Int.sub_mul (k : Int) (c : Int), Int.sub_mul (k : Int) 3, Int.sub_mul (k : Int) 2,
                Int.sub_mul 2 (c : Int), Int.mul_sub (2 : Int), Int.mul_sub (c : Int)]
            omega
          have h2c := Int.mul_nonneg (show 0 ≤ 2 - (c : Int) by omega) hy23_nn
          omega
        let c := (if a ∈ E then 1 else 0) + (if b ∈ E then 1 else 0)
        have hcle : c ≤ 2 := by dsimp only [c]; by_cases ha : a ∈ E <;> by_cases hb : b ∈ E <;> simp [ha, hb]
        have hrem : ((E.filter (fun e => !decide (e = a ∨ e = b))).length : Int) = (k : Int) - (c : Int) := by dsimp only [c]; omega
        rw [hrem]
        have hbound := hc2 c hcle
        have hsub : ((k : Int) - 1 - (c : Int)) * rookY2Int (k : Int) = ((k : Int) - 1) * rookY2Int (k : Int) - (c : Int) * rookY2Int (k : Int) := Int.sub_mul _ _ _
        rw [hsub] at hbound
        change 0 ≤ ((k : Int) - 1) * rookY2Int (k : Int) - ((c : Int) * rookY2Int (k : Int) + ((k : Int) - (c : Int)) * rookY3Int (k : Int))
        omega
    | [], [u], _ =>
      simp only [evalProdSub, hy0, hy1]
      have hstep : ∀ e ∈ E, rookY1Int (k : Int) - rookSym2 k [u, e] =
          if decide (e = u) then 0 else rookY1Int (k : Int) - rookY2Int (k : Int) := by
        intro e _
        by_cases heu : e = u
        · subst heu; simp [hyset [e, e] [e] (fun z => by simp), hy1]
        · simp [heu, hy2 u e (Ne.symm heu)]
      rw [sumL_congr hstep, hsum_split, hfilt_eq1 hEnd u]
      have hsp := hlen_split E (fun e => decide (e = u))
      rw [hfilt_eq1 hEnd u, hElen] at hsp
      by_cases huE : u ∈ E <;> simp only [huE, ↓reduceIte, Int.mul_zero, Int.zero_add] at hsp ⊢
      · have hrem : ((E.filter (fun e => !decide (e = u))).length : Int) = (k : Int) - 1 := by omega
        rw [hrem, Int.sub_mul (k : Int) 1 (rookY1Int _ - rookY2Int _), Int.one_mul]; omega
      · have hrem : ((E.filter (fun e => !decide (e = u))).length : Int) = (k : Int) := by omega
        rw [hrem]; exact hbase01
    | [a], [u], _ =>
      by_cases hau : a = u
      · subst hau
        rw [evalProdSub_zero_of_mem hyset (List.mem_cons_self ..) (List.mem_cons_self ..), Int.mul_zero,
            sumL_congr (g := fun _ => 0) (fun e _ => evalProdSub_zero_of_mem hyset (List.mem_cons_of_mem e (List.mem_cons_self ..)) (List.mem_cons_self ..)), sumL_zero]
        exact Int.le_refl 0
      · simp only [evalProdSub, hy1, hy2 u a (Ne.symm hau)]
        have hstep : ∀ e ∈ E, rookSym2 k [e, a] - rookSym2 k [u, e, a] =
            if decide (e = u) then 0 else if decide (e = a) then rookY1Int (k : Int) - rookY2Int (k : Int) else rookY2Int (k : Int) - rookY3Int (k : Int) := by
          intro e _
          by_cases heu : e = u
          · subst heu; simp [hyset [e, e, a] [e, a] (fun z => by simp)]
          · by_cases hea : e = a
            · subst hea; simp [heu, hyset [e, e] [e] (fun z => by simp), hyset [u, e, e] [u, e] (fun z => by simp), hy1, hy2 u e (Ne.symm heu)]
            · simp [heu, hea, hy2 e a hea, hy3 u e a (Ne.symm heu) (Ne.symm hau) hea]
        rw [sumL_congr hstep]
        have hsum_le : sumL E (fun e => if decide (e = u) then 0 else if decide (e = a) then rookY1Int (k : Int) - rookY2Int (k : Int) else rookY2Int (k : Int) - rookY3Int (k : Int)) ≤
            (if a ∈ E then rookY1Int (k : Int) - rookY2Int (k : Int) else 0) +
            ((k : Int) - (if a ∈ E then 1 else 0)) * (rookY2Int (k : Int) - rookY3Int (k : Int)) := by
          have h1 : ∀ e ∈ E, (if decide (e = u) then (0 : Int) else if decide (e = a) then rookY1Int (k : Int) - rookY2Int (k : Int) else rookY2Int (k : Int) - rookY3Int (k : Int)) ≤
              if decide (e = a) then rookY1Int (k : Int) - rookY2Int (k : Int) else rookY2Int (k : Int) - rookY3Int (k : Int) := by
            intro e _
            by_cases heu : e = u
            · subst heu; simp [Ne.symm hau]; omega
            · simp [heu]
          have hle : sumL E (fun e => if decide (e = u) then 0 else if decide (e = a) then rookY1Int (k : Int) - rookY2Int (k : Int) else rookY2Int (k : Int) - rookY3Int (k : Int)) ≤
              sumL E (fun e => if decide (e = a) then rookY1Int (k : Int) - rookY2Int (k : Int) else rookY2Int (k : Int) - rookY3Int (k : Int)) := by
            clear hElen hEnd hstep hE hunif
            induction E with
            | nil => exact Int.le_refl 0
            | cons x xs ih =>
              simp only [sumL]
              have hx := h1 x (List.mem_cons_self ..)
              have hxs := ih (fun y hy => h1 y (List.mem_cons_of_mem x hy))
              omega
          rw [hsum_split, hfilt_eq1 hEnd a] at hle
          have hsp := hlen_split E (fun e => decide (e = a))
          rw [hfilt_eq1 hEnd a, hElen] at hsp
          by_cases haE : a ∈ E <;> simp only [haE, ↓reduceIte] at hsp hle ⊢
          · have hrem : ((E.filter (fun e => !decide (e = a))).length : Int) = (k : Int) - 1 := by omega
            rw [hrem] at hle; have h1' : ((1 : Nat) : Int) = 1 := rfl; rw [h1', Int.one_mul] at hle; exact hle
          · have hrem : ((E.filter (fun e => !decide (e = a))).length : Int) = (k : Int) := by omega
            rw [hrem] at hle; simp only [Int.natCast_zero, Int.zero_mul, Int.zero_add, Int.sub_zero] at hle ⊢; exact hle
        by_cases haE : a ∈ E <;> simp only [haE, ↓reduceIte] at hsum_le
        · have hid : ((k : Int) - 2) * (rookY1Int (k : Int) - rookY2Int (k : Int)) - ((k : Int) - 1) * (rookY2Int (k : Int) - rookY3Int (k : Int)) = 0 := by
            rw [hf11, hf21]; have : ((k : Int) - 2) * (((k : Int) - 1) * ((k : Int) - 1)) = ((k : Int) - 1) * (((k : Int) - 1) * ((k : Int) - 2)) := by ac_rfl
            omega
          have hsub : ((k : Int) - 1) * (rookY1Int (k : Int) - rookY2Int (k : Int)) - (rookY1Int (k : Int) - rookY2Int (k : Int)) =
              ((k : Int) - 2) * (rookY1Int (k : Int) - rookY2Int (k : Int)) := by
            rw [Int.sub_mul (k : Int) 1, Int.sub_mul (k : Int) 2]; omega
          omega
        · have hid : ((k : Int) - 1) * (rookY1Int (k : Int) - rookY2Int (k : Int)) - (k : Int) * (rookY2Int (k : Int) - rookY3Int (k : Int)) = (k : Int) - 1 := by
            rw [hf11, hf21]
            have h1 : ((k : Int) - 1) * (((k : Int) - 1) * ((k : Int) - 1)) - (k : Int) * (((k : Int) - 1) * ((k : Int) - 2)) =
                ((k : Int) - 1) * (((k : Int) - 1) * ((k : Int) - 1) - (k : Int) * ((k : Int) - 2)) := by
              have t1 : ((k : Int) - 1) * ((k : Int) * ((k : Int) - 2)) = (k : Int) * (((k : Int) - 1) * ((k : Int) - 2)) := by ac_rfl
              symm; rw [Int.mul_sub ((k : Int) - 1), t1]
            have h2 : ((k : Int) - 1) * ((k : Int) - 1) - (k : Int) * ((k : Int) - 2) = 1 := by
              rw [Int.sub_mul (k : Int) 1, Int.mul_sub (k : Int) (k : Int) 1, Int.one_mul, Int.mul_sub (k : Int) (k : Int) 2]; omega
            rw [h1, h2, Int.mul_one]
          simp only [Int.zero_add, Int.sub_zero] at hsum_le
          omega
    | [], [u, v], _ =>
      by_cases huv : u = v
      · subst huv
        have heq1 : evalProdSub [] [u, u] (rookSym2 k) = rookD2Int (k : Int) - rookY1Int (k : Int) := by
          simp only [evalProdSub, hy0, hy1, hyset [u, u] [u] (fun z => by simp)]; omega
        have heq2 : ∀ e ∈ E, evalProdSub [e] [u, u] (rookSym2 k) =
            if decide (e = u) then 0 else rookY1Int (k : Int) - rookY2Int (k : Int) := by
          intro e _
          simp only [evalProdSub]
          by_cases heu : e = u
          · subst heu; simp [hyset [e, e] [e] (fun z => by simp), hyset [e, e, e] [e] (fun z => by simp)]
          · simp [heu, hy1, hy2 u e (Ne.symm heu), hyset [u, u, e] [u, e] (fun z => by simp)]
        rw [heq1, sumL_congr heq2, hsum_split, hfilt_eq1 hEnd u]
        have hsp := hlen_split E (fun e => decide (e = u))
        rw [hfilt_eq1 hEnd u, hElen] at hsp
        by_cases huE : u ∈ E <;> simp only [huE, ↓reduceIte, Int.mul_zero, Int.zero_add] at hsp ⊢
        · have hrem : ((E.filter (fun e => !decide (e = u))).length : Int) = (k : Int) - 1 := by omega
          rw [hrem, Int.sub_mul (k : Int) 1 (rookY1Int _ - rookY2Int _), Int.one_mul]; omega
        · have hrem : ((E.filter (fun e => !decide (e = u))).length : Int) = (k : Int) := by omega
          rw [hrem]; exact hbase01
      · have heq1 : evalProdSub [] [u, v] (rookSym2 k) = (k : Int) := by
          simp only [evalProdSub, hy0, hy1, hy2 v u (Ne.symm huv)]; omega
        have heq2 : ∀ e ∈ E, evalProdSub [e] [u, v] (rookSym2 k) =
            if decide (e = u ∨ e = v) then 0 else (k : Int) - 1 := by
          intro e _
          by_cases heu : e = u
          · subst heu; rw [ite_eq_left (by simp)]
            exact evalProdSub_zero_of_mem hyset (List.mem_cons_self ..) (List.mem_cons_self ..)
          · by_cases hev : e = v
            · subst hev; rw [ite_eq_left (by simp)]
              exact evalProdSub_zero_of_mem hyset (List.mem_cons_self ..) (List.mem_cons_of_mem u (List.mem_cons_self ..))
            · rw [ite_eq_right (by simp [heu, hev])]
              simp only [evalProdSub, hy1, hy2 u e (Ne.symm heu), hy2 v e (Ne.symm hev),
                hy3 v u e (Ne.symm huv) (Ne.symm hev) (Ne.symm heu)]
              omega
        rw [heq1, sumL_congr heq2, hsum_split, hfilt_eq2 hEnd u v huv]
        have hsp := hlen_split E (fun e => decide (e = u ∨ e = v))
        rw [hfilt_eq2 hEnd u v huv, hElen] at hsp
        have hle : ((E.filter (fun e => !decide (e = u ∨ e = v))).length : Int) ≤ (k : Int) := by omega
        have hmul := Int.mul_le_mul_of_nonneg_right hle hk_1
        have hcomm : (k : Int) * ((k : Int) - 1) = ((k : Int) - 1) * (k : Int) := Int.mul_comm _ _
        simp only [Int.mul_zero, Int.zero_add]; omega
    | _ :: _ :: _ :: _, _, hlen => exfalso; simp at hlen; omega
    | _ :: _ :: _, _ :: _, hlen => exfalso; simp at hlen; omega
    | _ :: _, _ :: _ :: _, hlen => exfalso; simp at hlen; omega
    | _, _ :: _ :: _ :: _, hlen => exfalso; simp at hlen; omega
  · rw [sumL_congr (g := fun _ => rookY1Int k) (fun _ _ => hy1 _), sumL_const, List.length_range, Int.mul_comm]

/-- Complete `k`-uniform hypergraph `K_{k+2}^{(k)}` on `[0, k + 2)`. -/
def IsCompleteEdge (k : Nat) (E : List Nat) : Prop :=
  E.length = k ∧ E.Nodup ∧ ∀ x ∈ E, x < k + 2

/-- **THEOREM 3 (UNIVERSAL ALL-`k` NON-SYMMETRIC EXACT ROUND-2 SHERALI–ADAMS THEOREM ON `K_{k+2}^{(k)}`)**:
    For **EVERY** `k ≥ 3` simultaneously, with ZERO symmetry assumptions on `y`:
    1. (Lower bound) `SA_2(K_{k+2}^{(k)}) ≥ (k + 2) * (k^3 - 4k^2 + 6k - 3) / (k^3 - 3k^2 + 5k - 2)`.
    2. (Exact zero-gap upper bound) EVERY `SA2HyperFeasible (k + 2) k (IsCompleteEdge k) D y` satisfies:
       `(k^3 - 3k^2 + 5k - 2) * ∑_{x < k+2} y([x]) ≤ (k^3 - 4k^2 + 6k - 3) * (k + 2) * D`,
       proved via the closed-form 3-weight symbolic dual
       `(W₀, W₁, W₂) = (k (k - 1) (k^2 - 3k + 3), 2 (k - 1)^3, k^2 - k + 1)`. -/
theorem sa2_complete_hypergraph_exact_all_k (k : Nat) (hk : 3 ≤ k) :
    (∃ y, SA2HyperFeasible (k + 2) k (IsCompleteEdge k) (rookD2Nat k) y ∧
      (rookD2Nat k : Int) = rookD2Int k ∧
      sumL (List.range (k + 2)) (fun i => y [i]) = rookY1Int k * ((k + 2 : Nat) : Int)) ∧
    (∀ (D : Nat) (y : List Nat → Int),
      SA2HyperFeasible (k + 2) k (IsCompleteEdge k) D y →
        rookD2Int k * sumL (List.range (k + 2)) (fun i => y [i]) ≤
          rookY1Int k * ((k + 2 : Nat) : Int) * (D : Int)) := by
  constructor
  · exact ⟨rookSym2 k, rook_SA2HyperFeasible (N := k + 2) hk (fun _ h => ⟨h.1, h.2.1⟩)⟩
  · intro D y hF
    let V := List.range (k + 2)
    have hVnd : V.Nodup := List.nodup_range
    have hVlen : V.length = k + 2 := List.length_range
    let Euv (u v : Nat) : List Nat := V.filter (fun e => e != u && e != v)
    have hEuv_edge : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → IsCompleteEdge k (Euv u v) := by
      intro u hu v hv huv
      have hlen := nodup_len_filter_ne2 hVnd hu hv huv
      exact ⟨by dsimp only [Euv]; omega, hVnd.filter _, fun x hx => List.mem_range.mp (List.mem_filter.mp hx).1⟩
    let S1 : Int := sumL V (fun x => y [x])
    let S2 : Int := sumL V (fun x => sumL V (fun z => if x = z then 0 else y [x, z]))
    let S3 : Int := sumL V (fun x => sumL V (fun z => sumL V (fun w =>
      if x = z ∨ x = w ∨ z = w then 0 else y [x, z, w])))
    have hcnt1 : ∀ a ∈ V, sumL V (fun x => if x = a then (0 : Int) else 1) = (k : Int) + 1 := by
      intro a ha
      have h1 : sumL V (fun x => if x = a then (0 : Int) else 1) = sumL V (fun _ => (1 : Int)) - sumL V (fun x => if x = a then (1 : Int) else 0) := by
        rw [← sumL_sub]; apply sumL_congr; intro x _; by_cases h : x = a <;> simp [h]
      rw [h1, sumL_const, sumL_ite_eq hVnd ha (fun _ => 1), hVlen]; omega
    have hcnt2 : ∀ a ∈ V, ∀ b ∈ V, a ≠ b →
        sumL V (fun x => if x = a ∨ x = b then (0 : Int) else 1) = (k : Int) := by
      intro a ha b hb hab
      have h1 : sumL V (fun x => if x = a ∨ x = b then (0 : Int) else 1) =
          sumL V (fun _ => (1 : Int)) - sumL V (fun x => if x = a then (1 : Int) else 0) -
          sumL V (fun x => if x = b then (1 : Int) else 0) := by
        rw [← sumL_sub, ← sumL_sub]; apply sumL_congr; intro x _
        by_cases h1 : x = a <;> by_cases h2 : x = b
        · exfalso; exact hab (h1.symm.trans h2)
        · simp [h1]; omega
        · simp [h2]; omega
        · simp [h1, h2]
      rw [h1, sumL_const, sumL_ite_eq hVnd ha (fun _ => 1), sumL_ite_eq hVnd hb (fun _ => 1), hVlen]; omega
    have hcnt3 : ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, a ≠ b → a ≠ c → b ≠ c →
        sumL V (fun x => if x = a ∨ x = b ∨ x = c then (0 : Int) else 1) = (k : Int) - 1 := by
      intro a ha b hb c hc hab hac hbc
      have h1 : sumL V (fun x => if x = a ∨ x = b ∨ x = c then (0 : Int) else 1) =
          sumL V (fun _ => (1 : Int)) - sumL V (fun x => if x = a then (1 : Int) else 0) -
          sumL V (fun x => if x = b then (1 : Int) else 0) - sumL V (fun x => if x = c then (1 : Int) else 0) := by
        rw [← sumL_sub, ← sumL_sub, ← sumL_sub]; apply sumL_congr; intro x _
        by_cases h1 : x = a <;> by_cases h2 : x = b <;> by_cases h3 : x = c
        · exfalso; exact hab (h1.symm.trans h2)
        · exfalso; exact hab (h1.symm.trans h2)
        · exfalso; exact hac (h1.symm.trans h3)
        · simp [h1]; omega
        · exfalso; exact hbc (h2.symm.trans h3)
        · simp [h2]; omega
        · simp [h3]; omega
        · simp [h1, h2, h3]
      rw [h1, sumL_const, sumL_ite_eq hVnd ha (fun _ => 1), sumL_ite_eq hVnd hb (fun _ => 1),
          sumL_ite_eq hVnd hc (fun _ => 1), hVlen]; omega
    have hcnt4 : ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, ∀ d ∈ V,
        a ≠ b → a ≠ c → b ≠ c → d ≠ a → d ≠ b → d ≠ c →
        sumL V (fun x => if x = d ∨ x = a ∨ x = b ∨ x = c then (0 : Int) else 1) = (k : Int) - 2 := by
      intro a ha b hb c hc d hd hab hac hbc hda hdb hdc
      have h1 : sumL V (fun x => if x = d ∨ x = a ∨ x = b ∨ x = c then (0 : Int) else 1) =
          sumL V (fun _ => (1 : Int)) - sumL V (fun x => if x = d then (1 : Int) else 0) -
          sumL V (fun x => if x = a then (1 : Int) else 0) -
          sumL V (fun x => if x = b then (1 : Int) else 0) -
          sumL V (fun x => if x = c then (1 : Int) else 0) := by
        rw [← sumL_sub, ← sumL_sub, ← sumL_sub, ← sumL_sub]; apply sumL_congr; intro x _
        by_cases h0 : x = d
        · subst h0; simp [hda, hdb, hdc]
        · by_cases h1 : x = a
          · subst h1; simp [h0, hab, hac]
          · by_cases h2 : x = b
            · subst h2; simp [h0, h1, hbc]
            · by_cases h3 : x = c
              · subst h3; simp [h0, h1, h2]
              · simp [h0, h1, h2, h3]
      rw [h1, sumL_const, sumL_ite_eq hVnd hd (fun _ => 1), sumL_ite_eq hVnd ha (fun _ => 1),
          sumL_ite_eq hVnd hb (fun _ => 1), sumL_ite_eq hVnd hc (fun _ => 1), hVlen]; omega
    have hsum_ne_const : ∀ (a : Nat) (ha : a ∈ V) (c : Int),
        sumL V (fun x => if x = a then 0 else c) = ((k : Int) + 1) * c := by
      intro a ha c
      have h1 : sumL V (fun x => if x = a then 0 else c) = c * sumL V (fun x => if x = a then (0 : Int) else 1) := by
        rw [← sumL_mul_left]; exact sumL_congr (fun x _ => by by_cases h : x = a <;> simp [h])
      rw [h1, hcnt1 a ha, Int.mul_comm]
    have hsum_ne_const_sym : ∀ (a : Nat) (ha : a ∈ V) (c : Int),
        sumL V (fun x => if a = x then 0 else c) = ((k : Int) + 1) * c := by
      intro a ha c
      have h1 : sumL V (fun x => if a = x then 0 else c) = sumL V (fun x => if x = a then 0 else c) :=
        sumL_congr (fun x _ => by by_cases h : a = x <;> simp [h, Ne.symm])
      rw [h1, hsum_ne_const a ha c]
    have hsum_ne2_const : ∀ (a b : Nat) (ha : a ∈ V) (hb : b ∈ V) (hab : a ≠ b) (c : Int),
        sumL V (fun x => if x = a ∨ x = b then 0 else c) = (k : Int) * c := by
      intro a b ha hb hab c
      have h1 : sumL V (fun x => if x = a ∨ x = b then 0 else c) = c * sumL V (fun x => if x = a ∨ x = b then (0 : Int) else 1) := by
        rw [← sumL_mul_left]; exact sumL_congr (fun x _ => by by_cases h : x = a ∨ x = b <;> simp [h])
      rw [h1, hcnt2 a ha b hb hab, Int.mul_comm]
    have hsum_ne3_const : ∀ (a b c : Nat) (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (val : Int),
        sumL V (fun x => if x = a ∨ x = b ∨ x = c then 0 else val) = ((k : Int) - 1) * val := by
      intro a b c ha hb hc hab hac hbc val
      have h1 : sumL V (fun x => if x = a ∨ x = b ∨ x = c then 0 else val) =
          val * sumL V (fun x => if x = a ∨ x = b ∨ x = c then (0 : Int) else 1) := by
        rw [← sumL_mul_left]; exact sumL_congr (fun x _ => by by_cases h : x = a ∨ x = b ∨ x = c <;> simp [h])
      rw [h1, hcnt3 a ha b hb c hc hab hac hbc, Int.mul_comm]
    have hyset2 : ∀ a b : Nat, y [a, b] = y [b, a] := fun a b =>
      hF.y_set [a, b] [b, a] (fun z => by simp [or_comm])
    have hyset3_12 : ∀ a b c : Nat, y [a, b, c] = y [b, a, c] := fun a b c =>
      hF.y_set [a, b, c] [b, a, c] (fun z => by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
    have hyset3_13 : ∀ a b c : Nat, y [a, b, c] = y [c, b, a] := fun a b c =>
      hF.y_set [a, b, c] [c, b, a] (fun z => by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
    have hk1_cast : ((k - 1 : Nat) : Int) = (k : Int) - 1 := by omega
    -- **Sum T0 (`I = [], J = [u, v]`)**:
    have hT0 : 0 ≤ ((k : Int) - 1) * ((k : Int) + 2) * ((k : Int) + 1) * (D : Int) -
        ((k : Int) + 1) * (3 * (k : Int) - 2) * S1 + (3 * (k : Int) - 1) * S2 - S3 := by
      have hnn : 0 ≤ sumL V (fun u => sumL V (fun v => if u = v then 0 else evalSA2Edge k (Euv u v) [] [u, v] y)) :=
        sumL_nonneg fun u hu => sumL_nonneg fun v hv => by
          by_cases huv : u = v
          · rw [ite_eq_left huv]; exact Int.le_refl 0
          · rw [ite_eq_right huv]
            exact hF.edge_lift (Euv u v) [] [u, v] (hEuv_edge u hu v hv huv) (by simp)
              (fun _ h => by cases h) (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> exact List.mem_range.mp ‹_›)
      have hterm : ∀ u ∈ V, ∀ v ∈ V, (if u = v then 0 else evalSA2Edge k (Euv u v) [] [u, v] y) =
          (if u = v then 0 else ((k : Int) - 1) * (D : Int)) -
          (if u = v then 0 else ((k : Int) - 1) * y [u]) -
          (if u = v then 0 else ((k : Int) - 1) * y [v]) +
          (if u = v then 0 else ((k : Int) - 1) * y [u, v]) -
          sumL V (fun e => if u = v ∨ e = u ∨ e = v then 0 else y [e]) +
          sumL V (fun e => if u = v ∨ e = u ∨ e = v then 0 else y [e, u]) +
          sumL V (fun e => if u = v ∨ e = u ∨ e = v then 0 else y [e, v]) -
          sumL V (fun e => if u = v ∨ e = u ∨ e = v then 0 else y [e, u, v]) := by
        intro u _ v _
        by_cases huv : u = v
        · simp [huv, sumL_zero]
        · simp only [huv, ↓reduceIte, false_or]
          unfold evalSA2Edge; rw [hk1_cast]
          simp only [evalProdSub, hF.norm, hyset2 v u]
          have hfilt : sumL (Euv u v) (fun e => y [e] - y [v, e] - (y [u, e] - y [v, u, e])) =
              sumL V (fun e => if e = u ∨ e = v then 0 else y [e] - y [e, u] - y [e, v] + y [e, u, v]) := by
            unfold Euv; rw [sumL_filter_ite]
            apply sumL_congr; intro e _
            by_cases heu : e = u
            · simp [heu]
            · by_cases hev : e = v
              · simp [hev]
              · have hb : (e != u && e != v) = true := by simp [heu, hev]
                rw [ite_eq_left hb, ite_eq_right (show ¬(e = u ∨ e = v) by intro h; rcases h with h1 | h2; exact heu h1; exact hev h2)]
                rw [hyset2 v e, hyset2 u e, hyset3_13 v u e]; omega
          have hsplit : sumL V (fun e => if e = u ∨ e = v then 0 else y [e] - y [e, u] - y [e, v] + y [e, u, v]) =
              sumL V (fun e => if e = u ∨ e = v then 0 else y [e]) -
              sumL V (fun e => if e = u ∨ e = v then 0 else y [e, u]) -
              sumL V (fun e => if e = u ∨ e = v then 0 else y [e, v]) +
              sumL V (fun e => if e = u ∨ e = v then 0 else y [e, u, v]) := by
            rw [← sumL_sub, ← sumL_sub, ← sumL_add]
            exact sumL_congr (fun e _ => by by_cases h : e = u ∨ e = v <;> simp [h])
          rw [hfilt, hsplit, Int.mul_sub, Int.mul_sub, Int.mul_sub]; omega
      have h1 : sumL V (fun u => sumL V (fun v => if u = v then 0 else ((k : Int) - 1) * (D : Int))) =
          ((k : Int) - 1) * ((k : Int) + 2) * ((k : Int) + 1) * (D : Int) := by
        rw [sumL_congr (fun u hu => hsum_ne_const_sym u hu _), sumL_const, hVlen]
        have : ((k + 2 : Nat) : Int) = (k : Int) + 2 := by omega
        rw [this]; ac_rfl
      have h2 : sumL V (fun u => sumL V (fun v => if u = v then 0 else ((k : Int) - 1) * y [u])) =
          ((k : Int) + 1) * ((k : Int) - 1) * S1 := by
        rw [sumL_congr (fun u hu => hsum_ne_const_sym u hu _), ← sumL_mul_left]
        exact sumL_congr (fun _ _ => by ac_rfl)
      have h3 : sumL V (fun u => sumL V (fun v => if u = v then 0 else ((k : Int) - 1) * y [v])) =
          ((k : Int) + 1) * ((k : Int) - 1) * S1 := by
        rw [sumL_swap]
        have : sumL V (fun v => sumL V (fun u => if u = v then 0 else ((k : Int) - 1) * y [v])) =
            sumL V (fun v => sumL V (fun u => if v = u then 0 else ((k : Int) - 1) * y [v])) :=
          sumL_congr (fun v _ => sumL_congr (fun u _ => by by_cases h : u = v <;> simp [h, Ne.symm]))
        rw [this]; exact h2
      have h4 : sumL V (fun u => sumL V (fun v => if u = v then 0 else ((k : Int) - 1) * y [u, v])) =
          ((k : Int) - 1) * S2 := by
        rw [← sumL_mul_left]; apply sumL_congr; intro u _
        rw [← sumL_mul_left]; apply sumL_congr; intro v _
        by_cases h : u = v <;> simp [h]
      have h5 : sumL V (fun u => sumL V (fun v => sumL V (fun e => if u = v ∨ e = u ∨ e = v then 0 else y [e]))) =
          ((k : Int) + 1) * (k : Int) * S1 := by
        rw [sumL_congr (fun u _ => sumL_swap V V _), sumL_swap]
        have hin : ∀ e ∈ V, sumL V (fun u => sumL V (fun v => if u = v ∨ e = u ∨ e = v then 0 else y [e])) =
            ((k : Int) + 1) * (k : Int) * y [e] := by
          intro e he
          have hu_eq : ∀ u ∈ V, sumL V (fun v => if u = v ∨ e = u ∨ e = v then 0 else y [e]) =
              if u = e then 0 else (k : Int) * y [e] := by
            intro u hu
            by_cases hue : u = e
            · subst hue; simp [sumL_zero]
            · rw [ite_eq_right hue, ← hsum_ne2_const u e hu he hue (y [e])]
              apply sumL_congr; intro v _
              by_cases h1 : v = u <;> by_cases h2 : v = e <;> simp [h1, h2, hue, Ne.symm]
          rw [sumL_congr hu_eq, hsum_ne_const e he _]; ac_rfl
        rw [sumL_congr hin, ← sumL_mul_left]
      have h6 : sumL V (fun u => sumL V (fun v => sumL V (fun e => if u = v ∨ e = u ∨ e = v then 0 else y [e, u]))) =
          (k : Int) * S2 := by
        rw [sumL_congr (fun u _ => sumL_swap V V _)]
        have hin : ∀ u ∈ V, sumL V (fun e => sumL V (fun v => if u = v ∨ e = u ∨ e = v then 0 else y [e, u])) =
            (k : Int) * sumL V (fun e => if u = e then 0 else y [u, e]) := by
          intro u hu
          rw [← sumL_mul_left]; apply sumL_congr; intro e he
          by_cases hue : u = e
          · subst hue; simp [sumL_zero]
          · rw [ite_eq_right hue, hyset2 u e, ← hsum_ne2_const u e hu he hue (y [e, u])]
            apply sumL_congr; intro v _
            by_cases h1 : v = u <;> by_cases h2 : v = e <;> simp [h1, h2, hue, Ne.symm]
        rw [sumL_congr hin, ← sumL_mul_left]
      have h7 : sumL V (fun u => sumL V (fun v => sumL V (fun e => if u = v ∨ e = u ∨ e = v then 0 else y [e, v]))) =
          (k : Int) * S2 := by
        rw [sumL_swap]
        have hsym : sumL V (fun v => sumL V (fun u => sumL V (fun e => if u = v ∨ e = u ∨ e = v then 0 else y [e, v]))) =
            sumL V (fun v => sumL V (fun u => sumL V (fun e => if v = u ∨ e = v ∨ e = u then 0 else y [e, v]))) :=
          sumL_congr (fun v _ => sumL_congr (fun u _ => sumL_congr (fun e _ => by
            by_cases h1 : u = v <;> by_cases h2 : e = u <;> by_cases h3 : e = v <;> simp [h1, h2, h3, Ne.symm])))
        rw [hsym]; exact h6
      have h8 : sumL V (fun u => sumL V (fun v => sumL V (fun e => if u = v ∨ e = u ∨ e = v then 0 else y [e, u, v]))) = S3 := by
        apply sumL_congr; intro u _; apply sumL_congr; intro v _; apply sumL_congr; intro e _
        by_cases h1 : u = v <;> by_cases h2 : e = u <;> by_cases h3 : e = v <;>
          simp [h1, h2, h3, Ne.symm, hyset3_13, hyset3_12]
      have htot : sumL V (fun u => sumL V (fun v => if u = v then 0 else evalSA2Edge k (Euv u v) [] [u, v] y)) =
          ((k : Int) - 1) * ((k : Int) + 2) * ((k : Int) + 1) * (D : Int) -
          ((k : Int) + 1) * (3 * (k : Int) - 2) * S1 + (3 * (k : Int) - 1) * S2 - S3 := by
        rw [sumL_congr (fun u hu => sumL_congr (fun v hv => hterm u hu v hv))]
        simp only [sumL_sub, sumL_add, h1, h2, h3, h4, h5, h6, h7, h8]
        have hS1 : ((k : Int) + 1) * ((k : Int) - 1) * S1 + ((k : Int) + 1) * ((k : Int) - 1) * S1 +
            ((k : Int) + 1) * (k : Int) * S1 = ((k : Int) + 1) * (3 * (k : Int) - 2) * S1 := by
          have : ((k : Int) + 1) * ((k : Int) - 1) + ((k : Int) + 1) * ((k : Int) - 1) + ((k : Int) + 1) * (k : Int) =
              ((k : Int) + 1) * (3 * (k : Int) - 2) := by
            rw [← Int.mul_add, ← Int.mul_add]; congr 1; omega
          rw [← Int.add_mul, ← Int.add_mul, this]
        have hS2 : ((k : Int) - 1) * S2 + (k : Int) * S2 + (k : Int) * S2 = (3 * (k : Int) - 1) * S2 := by
          rw [← Int.add_mul, ← Int.add_mul]; congr 1; omega
        omega
      omega
    -- **Sum T1 (`I = [a] ⊆ Euv, J = [v]`)**:
    have hT1 : 0 ≤ (k : Int) * ((k : Int) + 1) * ((k : Int) - 2) * S1 -
        (k : Int) * (2 * (k : Int) - 3) * S2 + ((k : Int) - 1) * S3 := by
      have hnn : 0 ≤ sumL V (fun u => sumL V (fun v => if u = v then 0 else
          sumL (Euv u v) (fun a => evalSA2Edge k (Euv u v) [a] [v] y))) :=
        sumL_nonneg fun u hu => sumL_nonneg fun v hv => by
          by_cases huv : u = v
          · rw [ite_eq_left huv]; exact Int.le_refl 0
          · rw [ite_eq_right huv]
            exact sumL_nonneg fun a ha =>
              hF.edge_lift (Euv u v) [a] [v] (hEuv_edge u hu v hv huv) (by simp)
                (fun x hx => by simp at hx; subst hx; exact List.mem_range.mp (List.mem_filter.mp ha).1)
                (fun x hx => by simp at hx; subst hx; exact List.mem_range.mp hv)
      have hinner : ∀ u ∈ V, ∀ v ∈ V, ∀ a ∈ Euv u v, u ≠ v →
          evalSA2Edge k (Euv u v) [a] [v] y =
          ((k : Int) - 2) * y [a] - ((k : Int) - 2) * y [a, v] -
          sumL V (fun e => if e = u ∨ e = v ∨ e = a then 0 else y [e, a]) +
          sumL V (fun e => if e = u ∨ e = v ∨ e = a then 0 else y [e, a, v]) := by
        intro u _ v _ a ha _
        unfold evalSA2Edge; rw [hk1_cast]
        simp only [evalProdSub, hyset2 v a]
        have hsplitE : sumL (Euv u v) (fun e => y [e, a] - y [v, e, a]) =
            (y [a] - y [a, v]) + sumL V (fun e => if e = u ∨ e = v ∨ e = a then 0 else y [e, a] - y [e, a, v]) := by
          have ha_term : y [a] - y [a, v] = sumL (Euv u v) (fun e => if e = a then y [e, a] - y [v, e, a] else 0) := by
            rw [sumL_ite_eq (hVnd.filter _) ha]
            rw [hF.y_set [a, a] [a] (fun z => by simp),
                hF.y_set [v, a, a] [a, v] (fun z => by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl <;> simp⟩)]
          have hrest : sumL (Euv u v) (fun e => if e = a then 0 else y [e, a] - y [v, e, a]) =
              sumL V (fun e => if e = u ∨ e = v ∨ e = a then 0 else y [e, a] - y [e, a, v]) := by
            unfold Euv; rw [sumL_filter_ite]
            apply sumL_congr; intro e _
            by_cases heu : e = u
            · simp [heu]
            · by_cases hev : e = v
              · simp [hev]
              · by_cases hea : e = a
                · simp [hea]
                · have hb : (e != u && e != v) = true := by simp [heu, hev]
                  rw [ite_eq_left hb, ite_eq_right hea,
                      ite_eq_right (show ¬(e = u ∨ e = v ∨ e = a) by intro h; rcases h with h1 | h2 | h3; exact heu h1; exact hev h2; exact hea h3)]
                  rw [hF.y_set [v, e, a] [e, a, v] (fun z => by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)]
          rw [ha_term, ← hrest, ← sumL_add]
          exact sumL_congr (fun e _ => by by_cases h : e = a <;> simp [h])
        rw [hsplitE]
        have hsub : sumL V (fun e => if e = u ∨ e = v ∨ e = a then 0 else y [e, a] - y [e, a, v]) =
            sumL V (fun e => if e = u ∨ e = v ∨ e = a then 0 else y [e, a]) -
            sumL V (fun e => if e = u ∨ e = v ∨ e = a then 0 else y [e, a, v]) := by
          rw [← sumL_sub]; exact sumL_congr (fun e _ => by by_cases h : e = u ∨ e = v ∨ e = a <;> simp [h])
        rw [hsub, Int.mul_sub]
        have hk2a : ((k : Int) - 1) * y [a] - y [a] = ((k : Int) - 2) * y [a] := by rw [Int.sub_mul, Int.sub_mul]; omega
        have hk2av : ((k : Int) - 1) * y [a, v] - y [a, v] = ((k : Int) - 2) * y [a, v] := by rw [Int.sub_mul, Int.sub_mul]; omega
        omega
      have houter : sumL V (fun u => sumL V (fun v => if u = v then 0 else sumL (Euv u v) (fun a => evalSA2Edge k (Euv u v) [a] [v] y))) =
          sumL V (fun u => sumL V (fun v => sumL V (fun a =>
            if u = v ∨ a = u ∨ a = v then 0 else
              ((k : Int) - 2) * y [a] - ((k : Int) - 2) * y [a, v] -
              sumL V (fun e => if e = u ∨ e = v ∨ e = a then 0 else y [e, a]) +
              sumL V (fun e => if e = u ∨ e = v ∨ e = a then 0 else y [e, a, v])))) := by
        apply sumL_congr; intro u hu; apply sumL_congr; intro v hv
        by_cases huv : u = v
        · simp [huv, sumL_zero]
        · rw [ite_eq_right huv, sumL_congr (fun a ha => hinner u hu v hv a ha huv)]
          unfold Euv; rw [sumL_filter_ite]
          apply sumL_congr; intro a _
          by_cases hau : a = u
          · simp [hau]
          · by_cases hav : a = v
            · simp [hav]
            · have hb : (a != u && a != v) = true := by simp [hau, hav]
              rw [ite_eq_left hb, ite_eq_right (show ¬(u = v ∨ a = u ∨ a = v) by intro h; rcases h with h1 | h2 | h3; exact huv h1; exact hau h2; exact hav h3)]
      rw [houter] at hnn
      have h1 : sumL V (fun u => sumL V (fun v => sumL V (fun a => if u = v ∨ a = u ∨ a = v then 0 else ((k : Int) - 2) * y [a]))) =
          (k : Int) * ((k : Int) + 1) * ((k : Int) - 2) * S1 := by
        rw [sumL_congr (fun u _ => sumL_swap V V _), sumL_swap]
        have hin : ∀ a ∈ V, sumL V (fun u => sumL V (fun v => if u = v ∨ a = u ∨ a = v then 0 else ((k : Int) - 2) * y [a])) =
            (k : Int) * ((k : Int) + 1) * ((k : Int) - 2) * y [a] := by
          intro a ha
          have hu_eq : ∀ u ∈ V, sumL V (fun v => if u = v ∨ a = u ∨ a = v then 0 else ((k : Int) - 2) * y [a]) =
              if u = a then 0 else (k : Int) * (((k : Int) - 2) * y [a]) := by
            intro u hu
            by_cases hua : u = a
            · subst hua; simp [sumL_zero]
            · rw [ite_eq_right hua, ← hsum_ne2_const u a hu ha hua _]
              apply sumL_congr; intro v _
              by_cases h1 : v = u <;> by_cases h2 : v = a <;> simp [h1, h2, hua, Ne.symm]
          rw [sumL_congr hu_eq, hsum_ne_const a ha _]; ac_rfl
        rw [sumL_congr hin, ← sumL_mul_left]
      have h2 : sumL V (fun u => sumL V (fun v => sumL V (fun a => if u = v ∨ a = u ∨ a = v then 0 else ((k : Int) - 2) * y [a, v]))) =
          (k : Int) * ((k : Int) - 2) * S2 := by
        rw [sumL_swap, sumL_congr (fun v _ => sumL_swap V V _)]
        have hin : ∀ v ∈ V, ∀ a ∈ V, sumL V (fun u => if u = v ∨ a = u ∨ a = v then 0 else ((k : Int) - 2) * y [a, v]) =
            if v = a then 0 else (k : Int) * (((k : Int) - 2) * y [v, a]) := by
          intro v hv a ha
          by_cases hva : v = a
          · subst hva; simp [sumL_zero]
          · rw [ite_eq_right hva, hyset2 v a, ← hsum_ne2_const v a hv ha hva _]
            apply sumL_congr; intro u _
            by_cases h1 : u = v <;> by_cases h2 : u = a <;> simp [h1, h2, hva, Ne.symm]
        rw [sumL_congr (fun v hv => sumL_congr (fun a ha => hin v hv a ha))]
        rw [← sumL_mul_left]; apply sumL_congr; intro v _
        rw [← sumL_mul_left]; apply sumL_congr; intro a _
        by_cases h : v = a <;> simp [h]; ac_rfl
      have h3 : sumL V (fun u => sumL V (fun v => sumL V (fun a =>
          if u = v ∨ a = u ∨ a = v then 0 else sumL V (fun e => if e = u ∨ e = v ∨ e = a then 0 else y [e, a])))) =
          (k : Int) * ((k : Int) - 1) * S2 := by
        have hpush : ∀ u v a : Nat,
            (if u = v ∨ a = u ∨ a = v then 0 else sumL V (fun e => if e = u ∨ e = v ∨ e = a then 0 else y [e, a])) =
            sumL V (fun e => if u = v ∨ a = u ∨ a = v ∨ e = u ∨ e = v ∨ e = a then 0 else y [e, a]) := by
          intro u v a
          by_cases h : u = v ∨ a = u ∨ a = v
          · rw [ite_eq_left h]
            have h0 : ∀ e ∈ V, (if u = v ∨ a = u ∨ a = v ∨ e = u ∨ e = v ∨ e = a then (0 : Int) else y [e, a]) = 0 := by
              intro e _; apply ite_eq_left; rcases h with h1 | h2 | h3; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr (Or.inl h3))
            rw [sumL_congr h0, sumL_zero]
          · rw [ite_eq_right h]; apply sumL_congr; intro e _
            by_cases he : e = u ∨ e = v ∨ e = a
            · rw [ite_eq_left he]
              apply Eq.symm; apply ite_eq_left
              rcases he with h1 | h2 | h3
              · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3))))
            · rw [ite_eq_right he, ite_eq_right (by intro h'; rcases h' with h1 | h2 | h3 | h4 | h5 | h6; exact h (Or.inl h1); exact h (Or.inr (Or.inl h2)); exact h (Or.inr (Or.inr h3)); exact he (Or.inl h4); exact he (Or.inr (Or.inl h5)); exact he (Or.inr (Or.inr h6)))]
        rw [sumL_congr (fun u _ => sumL_congr (fun v _ => sumL_congr (fun a _ => hpush u v a)))]
        rw [sumL_congr (fun u _ => sumL_swap V V _), sumL_swap V V _,
            sumL_congr (fun a _ => sumL_congr (fun u _ => sumL_swap V V _)),
            sumL_congr (fun a _ => sumL_swap V V _)]
        have hin : ∀ a ∈ V, ∀ e ∈ V,
            sumL V (fun u => sumL V (fun v => if u = v ∨ a = u ∨ a = v ∨ e = u ∨ e = v ∨ e = a then 0 else y [e, a])) =
            if a = e then 0 else (k : Int) * ((k : Int) - 1) * y [a, e] := by
          intro a ha e he
          by_cases hae : a = e
          · subst hae
            have h0 : ∀ u ∈ V, ∀ v ∈ V, (if u = v ∨ a = u ∨ a = v ∨ a = u ∨ a = v ∨ a = a then (0 : Int) else y [a, a]) = 0 := fun _ _ _ _ => by simp
            rw [ite_eq_left rfl, sumL_congr (fun u hu => by rw [sumL_congr (fun v hv => h0 u hu v hv), sumL_zero]), sumL_zero]
          · rw [ite_eq_right hae, hyset2 a e]
            have hu_eq : ∀ u ∈ V, sumL V (fun v => if u = v ∨ a = u ∨ a = v ∨ e = u ∨ e = v ∨ e = a then 0 else y [e, a]) =
                if u = a ∨ u = e then 0 else ((k : Int) - 1) * y [e, a] := by
              intro u hu
              by_cases hu1 : u = a ∨ u = e
              · rw [ite_eq_left hu1]
                have h0 : ∀ v ∈ V, (if u = v ∨ a = u ∨ a = v ∨ e = u ∨ e = v ∨ e = a then (0 : Int) else y [e, a]) = 0 := by
                  intro v _; apply ite_eq_left; rcases hu1 with rfl | rfl <;> simp
                rw [sumL_congr h0, sumL_zero]
              · rw [ite_eq_right hu1]
                have hua : u ≠ a := fun h => hu1 (Or.inl h)
                have hue : u ≠ e := fun h => hu1 (Or.inr h)
                rw [← hsum_ne3_const u a e hu ha he hua hue hae (y [e, a])]
                apply sumL_congr; intro v _
                by_cases h1 : v = u <;> by_cases h2 : v = a <;> by_cases h3 : v = e <;>
                  simp [h1, h2, h3, hae, hua, hue, Ne.symm]
            rw [sumL_congr hu_eq, hsum_ne2_const a e ha he hae _]; ac_rfl
        rw [sumL_congr (fun a ha => sumL_congr (fun e he => hin a ha e he))]
        rw [← sumL_mul_left]; apply sumL_congr; intro a _
        rw [← sumL_mul_left]; apply sumL_congr; intro e _
        by_cases h : a = e <;> simp [h]
      have h4 : sumL V (fun u => sumL V (fun v => sumL V (fun a =>
          if u = v ∨ a = u ∨ a = v then 0 else sumL V (fun e => if e = u ∨ e = v ∨ e = a then 0 else y [e, a, v])))) =
          ((k : Int) - 1) * S3 := by
        have hpush : ∀ u v a : Nat,
            (if u = v ∨ a = u ∨ a = v then 0 else sumL V (fun e => if e = u ∨ e = v ∨ e = a then 0 else y [e, a, v])) =
            sumL V (fun e => if u = v ∨ a = u ∨ a = v ∨ e = u ∨ e = v ∨ e = a then 0 else y [e, a, v]) := by
          intro u v a
          by_cases h : u = v ∨ a = u ∨ a = v
          · rw [ite_eq_left h]
            have h0 : ∀ e ∈ V, (if u = v ∨ a = u ∨ a = v ∨ e = u ∨ e = v ∨ e = a then (0 : Int) else y [e, a, v]) = 0 := by
              intro e _; apply ite_eq_left; rcases h with h1 | h2 | h3; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr (Or.inl h3))
            rw [sumL_congr h0, sumL_zero]
          · rw [ite_eq_right h]; apply sumL_congr; intro e _
            by_cases he : e = u ∨ e = v ∨ e = a
            · rw [ite_eq_left he]
              apply Eq.symm; apply ite_eq_left
              rcases he with h1 | h2 | h3
              · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3))))
            · rw [ite_eq_right he, ite_eq_right (by intro h'; rcases h' with h1 | h2 | h3 | h4 | h5 | h6; exact h (Or.inl h1); exact h (Or.inr (Or.inl h2)); exact h (Or.inr (Or.inr h3)); exact he (Or.inl h4); exact he (Or.inr (Or.inl h5)); exact he (Or.inr (Or.inr h6)))]
        rw [sumL_congr (fun u _ => sumL_congr (fun v _ => sumL_congr (fun a _ => hpush u v a)))]
        rw [sumL_swap V V _, sumL_congr (fun v _ => sumL_swap V V _), sumL_congr (fun v _ => sumL_congr (fun a _ => sumL_swap V V _))]
        have hin : ∀ v ∈ V, ∀ a ∈ V, ∀ e ∈ V,
            sumL V (fun u => if u = v ∨ a = u ∨ a = v ∨ e = u ∨ e = v ∨ e = a then 0 else y [e, a, v]) =
            if v = a ∨ v = e ∨ a = e then 0 else ((k : Int) - 1) * y [v, a, e] := by
          intro v hv a ha e he
          by_cases hdup : v = a ∨ v = e ∨ a = e
          · rw [ite_eq_left hdup]
            have h0 : ∀ u ∈ V, (if u = v ∨ a = u ∨ a = v ∨ e = u ∨ e = v ∨ e = a then (0 : Int) else y [e, a, v]) = 0 := by
              intro u _; apply ite_eq_left; rcases hdup with rfl | rfl | rfl <;> simp
            rw [sumL_congr h0, sumL_zero]
          · rw [ite_eq_right hdup, hyset3_13 e a v]
            have hva : v ≠ a := fun h => hdup (Or.inl h)
            have hve : v ≠ e := fun h => hdup (Or.inr (Or.inl h))
            have hae : a ≠ e := fun h => hdup (Or.inr (Or.inr h))
            rw [← hsum_ne3_const v a e hv ha he hva hve hae (y [v, a, e])]
            apply sumL_congr; intro u _
            by_cases h1 : u = v <;> by_cases h2 : u = a <;> by_cases h3 : u = e <;>
              simp [h1, h2, h3, hva, hve, hae, Ne.symm]
        rw [sumL_congr (fun v hv => sumL_congr (fun a ha => sumL_congr (fun e he => hin v hv a ha e he)))]
        rw [← sumL_mul_left]; apply sumL_congr; intro v _
        rw [← sumL_mul_left]; apply sumL_congr; intro a _
        rw [← sumL_mul_left]; apply sumL_congr; intro e _
        by_cases h : v = a ∨ v = e ∨ a = e <;> simp [h]
      have hsplit4 : sumL V (fun u => sumL V (fun v => sumL V (fun a =>
          if u = v ∨ a = u ∨ a = v then 0 else
            ((k : Int) - 2) * y [a] - ((k : Int) - 2) * y [a, v] -
            sumL V (fun e => if e = u ∨ e = v ∨ e = a then 0 else y [e, a]) +
            sumL V (fun e => if e = u ∨ e = v ∨ e = a then 0 else y [e, a, v])))) =
          (k : Int) * ((k : Int) + 1) * ((k : Int) - 2) * S1 -
          (k : Int) * (2 * (k : Int) - 3) * S2 + ((k : Int) - 1) * S3 := by
        have hstep : ∀ u v a : Nat,
            (if u = v ∨ a = u ∨ a = v then (0 : Int) else
              ((k : Int) - 2) * y [a] - ((k : Int) - 2) * y [a, v] -
              sumL V (fun e => if e = u ∨ e = v ∨ e = a then 0 else y [e, a]) +
              sumL V (fun e => if e = u ∨ e = v ∨ e = a then 0 else y [e, a, v])) =
            (if u = v ∨ a = u ∨ a = v then 0 else ((k : Int) - 2) * y [a]) -
            (if u = v ∨ a = u ∨ a = v then 0 else ((k : Int) - 2) * y [a, v]) -
            (if u = v ∨ a = u ∨ a = v then 0 else sumL V (fun e => if e = u ∨ e = v ∨ e = a then 0 else y [e, a])) +
            (if u = v ∨ a = u ∨ a = v then 0 else sumL V (fun e => if e = u ∨ e = v ∨ e = a then 0 else y [e, a, v])) := by
          intro u v a; by_cases h : u = v ∨ a = u ∨ a = v <;> simp [h]
        rw [sumL_congr (fun u _ => sumL_congr (fun v _ => sumL_congr (fun a _ => hstep u v a)))]
        simp only [sumL_add, sumL_sub, h1, h2, h3, h4]
        have hS2 : (k : Int) * ((k : Int) - 2) * S2 + (k : Int) * ((k : Int) - 1) * S2 = (k : Int) * (2 * (k : Int) - 3) * S2 := by
          have : (k : Int) * ((k : Int) - 2) + (k : Int) * ((k : Int) - 1) = (k : Int) * (2 * (k : Int) - 3) := by
            rw [← Int.mul_add]; congr 1; omega
          rw [← Int.add_mul, this]
        omega
      omega
    -- **Sum T2 (`I = [a, b] ⊆ Euv, a ≠ b, J = []`)**:
    have hT2 : 0 ≤ (k : Int) * ((k : Int) - 1) * ((k : Int) - 3) * S2 -
        ((k : Int) - 1) * ((k : Int) - 2) * S3 := by
      have hnn : 0 ≤ sumL V (fun u => sumL V (fun v => if u = v then 0 else
          sumL (Euv u v) (fun a => sumL (Euv u v) (fun b => if a = b then 0 else evalSA2Edge k (Euv u v) [a, b] [] y)))) :=
        sumL_nonneg fun u hu => sumL_nonneg fun v hv => by
          by_cases huv : u = v
          · rw [ite_eq_left huv]; exact Int.le_refl 0
          · rw [ite_eq_right huv]
            exact sumL_nonneg fun a ha => sumL_nonneg fun b hb => by
              by_cases hab : a = b
              · rw [ite_eq_left hab]; exact Int.le_refl 0
              · rw [ite_eq_right hab]
                exact hF.edge_lift (Euv u v) [a, b] [] (hEuv_edge u hu v hv huv) (by simp)
                  (fun x hx => by simp at hx; rcases hx with rfl | rfl; exact List.mem_range.mp (List.mem_filter.mp ha).1; exact List.mem_range.mp (List.mem_filter.mp hb).1)
                  (fun _ h => by cases h)
      have hinner : ∀ u ∈ V, ∀ v ∈ V, ∀ a ∈ Euv u v, ∀ b ∈ Euv u v, u ≠ v → a ≠ b →
          evalSA2Edge k (Euv u v) [a, b] [] y =
          ((k : Int) - 3) * y [a, b] - sumL V (fun e => if e = u ∨ e = v ∨ e = a ∨ e = b then 0 else y [e, a, b]) := by
        intro u _ v _ a ha b hb _ hab
        unfold evalSA2Edge; rw [hk1_cast]; simp only [evalProdSub]
        have hsplitE : sumL (Euv u v) (fun e => y [e, a, b]) =
            2 * y [a, b] + sumL V (fun e => if e = u ∨ e = v ∨ e = a ∨ e = b then 0 else y [e, a, b]) := by
          have ha_term : y [a, b] = sumL (Euv u v) (fun e => if e = a then y [e, a, b] else 0) := by
            rw [sumL_ite_eq (hVnd.filter _) ha]; exact hF.y_set [a, b] [a, a, b] (fun z => by simp)
          have hb_term : y [a, b] = sumL (Euv u v) (fun e => if e = b then y [e, a, b] else 0) := by
            rw [sumL_ite_eq (hVnd.filter _) hb]
            exact hF.y_set [a, b] [b, a, b] (fun z => by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact ⟨fun h => by rcases h with rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
          have h2ab : 2 * y [a, b] =
              sumL (Euv u v) (fun e => if e = a then y [e, a, b] else 0) +
              sumL (Euv u v) (fun e => if e = b then y [e, a, b] else 0) := by omega
          have hrest : sumL (Euv u v) (fun e => if e = a ∨ e = b then 0 else y [e, a, b]) =
              sumL V (fun e => if e = u ∨ e = v ∨ e = a ∨ e = b then 0 else y [e, a, b]) := by
            unfold Euv; rw [sumL_filter_ite]
            apply sumL_congr; intro e _
            by_cases heu : e = u
            · simp [heu]
            · by_cases hev : e = v
              · simp [hev]
              · by_cases hea : e = a
                · simp [hea]
                · by_cases heb : e = b
                  · simp [heb]
                  · have hb' : (e != u && e != v) = true := by simp [heu, hev]
                    rw [ite_eq_left hb', ite_eq_right (show ¬(e = a ∨ e = b) by intro h; rcases h with h1 | h2; exact hea h1; exact heb h2),
                        ite_eq_right (show ¬(e = u ∨ e = v ∨ e = a ∨ e = b) by intro h; rcases h with h1 | h2 | h3 | h4; exact heu h1; exact hev h2; exact hea h3; exact heb h4)]
          rw [h2ab, ← hrest, ← sumL_add, ← sumL_add]
          apply sumL_congr; intro e _
          by_cases hea : e = a
          · subst hea; simp [hab]
          · by_cases heb : e = b
            · subst heb; simp [hea]
            · simp [hea, heb]
        rw [hsplitE]
        have hk3ab : ((k : Int) - 1) * y [a, b] - 2 * y [a, b] = ((k : Int) - 3) * y [a, b] := by
          rw [Int.sub_mul, Int.sub_mul]; omega
        omega
      have houter : sumL V (fun u => sumL V (fun v => if u = v then 0 else
          sumL (Euv u v) (fun a => sumL (Euv u v) (fun b => if a = b then 0 else evalSA2Edge k (Euv u v) [a, b] [] y)))) =
          sumL V (fun u => sumL V (fun v => sumL V (fun a => sumL V (fun b =>
            if u = v ∨ a = u ∨ a = v ∨ b = u ∨ b = v ∨ a = b then 0 else
              ((k : Int) - 3) * y [a, b] - sumL V (fun e => if e = u ∨ e = v ∨ e = a ∨ e = b then 0 else y [e, a, b]))))) := by
        apply sumL_congr; intro u hu; apply sumL_congr; intro v hv
        by_cases huv : u = v
        · simp [huv, sumL_zero]
        · rw [ite_eq_right huv]
          have hstep1 : sumL (Euv u v) (fun a => sumL (Euv u v) (fun b => if a = b then 0 else evalSA2Edge k (Euv u v) [a, b] [] y)) =
              sumL (Euv u v) (fun a => sumL V (fun b => if b = u ∨ b = v ∨ a = b then 0 else
                ((k : Int) - 3) * y [a, b] - sumL V (fun e => if e = u ∨ e = v ∨ e = a ∨ e = b then 0 else y [e, a, b]))) := by
            apply sumL_congr; intro a ha
            have hinner_b : ∀ b ∈ Euv u v, (if a = b then (0 : Int) else evalSA2Edge k (Euv u v) [a, b] [] y) =
                if a = b then 0 else ((k : Int) - 3) * y [a, b] - sumL V (fun e => if e = u ∨ e = v ∨ e = a ∨ e = b then 0 else y [e, a, b]) := by
              intro b hb
              by_cases hab : a = b
              · simp [hab]
              · rw [ite_eq_right hab, ite_eq_right hab, hinner u hu v hv a ha b hb huv hab]
            rw [sumL_congr hinner_b]
            unfold Euv; rw [sumL_filter_ite]
            apply sumL_congr; intro b _
            by_cases hbu : b = u
            · simp [hbu]
            · by_cases hbv : b = v
              · simp [hbv]
              · by_cases hab : a = b
                · simp [hab]
                · have hbf : (b != u && b != v) = true := by simp [hbu, hbv]
                  rw [ite_eq_left hbf, ite_eq_right hab,
                      ite_eq_right (show ¬(b = u ∨ b = v ∨ a = b) by intro h; rcases h with h1 | h2 | h3; exact hbu h1; exact hbv h2; exact hab h3)]
          rw [hstep1]; unfold Euv; rw [sumL_filter_ite]
          apply sumL_congr; intro a _
          by_cases hau : a = u
          · subst hau; simp [sumL_zero]
          · by_cases hav : a = v
            · subst hav; simp [sumL_zero]
            · have haf : (a != u && a != v) = true := by simp [hau, hav]
              rw [ite_eq_left haf]; apply sumL_congr; intro b _
              by_cases hbu : b = u <;> by_cases hbv : b = v <;> by_cases hab : a = b <;>
                simp [huv, hau, hav, hbu, hbv, hab]
      rw [houter] at hnn
      have h1 : sumL V (fun u => sumL V (fun v => sumL V (fun a => sumL V (fun b =>
          if u = v ∨ a = u ∨ a = v ∨ b = u ∨ b = v ∨ a = b then 0 else ((k : Int) - 3) * y [a, b])))) =
          (k : Int) * ((k : Int) - 1) * ((k : Int) - 3) * S2 := by
        rw [sumL_congr (fun u _ => sumL_swap V V _), sumL_swap V V _,
            sumL_congr (fun a _ => sumL_congr (fun u _ => sumL_swap V V _)),
            sumL_congr (fun a _ => sumL_swap V V _)]
        have hin : ∀ a ∈ V, ∀ b ∈ V,
            sumL V (fun u => sumL V (fun v => if u = v ∨ a = u ∨ a = v ∨ b = u ∨ b = v ∨ a = b then 0 else ((k : Int) - 3) * y [a, b])) =
            if a = b then 0 else (k : Int) * ((k : Int) - 1) * (((k : Int) - 3) * y [a, b]) := by
          intro a ha b hb
          by_cases hab : a = b
          · subst hab; simp [sumL_zero]
          · rw [ite_eq_right hab]
            have hu_eq : ∀ u ∈ V, sumL V (fun v => if u = v ∨ a = u ∨ a = v ∨ b = u ∨ b = v ∨ a = b then 0 else ((k : Int) - 3) * y [a, b]) =
                if u = a ∨ u = b then 0 else ((k : Int) - 1) * (((k : Int) - 3) * y [a, b]) := by
              intro u hu
              by_cases hu1 : u = a ∨ u = b
              · rw [ite_eq_left hu1]
                have h0 : ∀ v ∈ V, (if u = v ∨ a = u ∨ a = v ∨ b = u ∨ b = v ∨ a = b then (0 : Int) else ((k : Int) - 3) * y [a, b]) = 0 := by
                  intro v _; apply ite_eq_left; rcases hu1 with rfl | rfl <;> simp
                rw [sumL_congr h0, sumL_zero]
              · rw [ite_eq_right hu1]
                have hua : u ≠ a := fun h => hu1 (Or.inl h)
                have hub : u ≠ b := fun h => hu1 (Or.inr h)
                rw [← hsum_ne3_const u a b hu ha hb hua hub hab _]
                apply sumL_congr; intro v _
                by_cases h1 : v = u <;> by_cases h2 : v = a <;> by_cases h3 : v = b <;>
                  simp [h1, h2, h3, hab, hua, hub, Ne.symm]
            rw [sumL_congr hu_eq, hsum_ne2_const a b ha hb hab _]; ac_rfl
        rw [sumL_congr (fun a ha => sumL_congr (fun b hb => hin a ha b hb))]
        rw [← sumL_mul_left]; apply sumL_congr; intro a _
        rw [← sumL_mul_left]; apply sumL_congr; intro b _
        by_cases h : a = b <;> simp [h]; ac_rfl
      have h2 : sumL V (fun u => sumL V (fun v => sumL V (fun a => sumL V (fun b =>
          if u = v ∨ a = u ∨ a = v ∨ b = u ∨ b = v ∨ a = b then 0 else
            sumL V (fun e => if e = u ∨ e = v ∨ e = a ∨ e = b then 0 else y [e, a, b]))))) =
          ((k : Int) - 1) * ((k : Int) - 2) * S3 := by
        have hpush : ∀ u v a b : Nat,
            (if u = v ∨ a = u ∨ a = v ∨ b = u ∨ b = v ∨ a = b then 0 else
              sumL V (fun e => if e = u ∨ e = v ∨ e = a ∨ e = b then 0 else y [e, a, b])) =
            sumL V (fun e => if u = v ∨ a = u ∨ a = v ∨ b = u ∨ b = v ∨ a = b ∨ e = u ∨ e = v ∨ e = a ∨ e = b then 0 else y [e, a, b]) := by
          intro u v a b
          by_cases h : u = v ∨ a = u ∨ a = v ∨ b = u ∨ b = v ∨ a = b
          · rw [ite_eq_left h]
            have h0 : ∀ e ∈ V, (if u = v ∨ a = u ∨ a = v ∨ b = u ∨ b = v ∨ a = b ∨ e = u ∨ e = v ∨ e = a ∨ e = b then (0 : Int) else y [e, a, b]) = 0 := by
              intro e _; apply ite_eq_left
              rcases h with h1 | h2 | h3 | h4 | h5 | h6
              · exact Or.inl h1
              · exact Or.inr (Or.inl h2)
              · exact Or.inr (Or.inr (Or.inl h3))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
            rw [sumL_congr h0, sumL_zero]
          · rw [ite_eq_right h]; apply sumL_congr; intro e _
            by_cases he : e = u ∨ e = v ∨ e = a ∨ e = b
            · rw [ite_eq_left he]
              apply Eq.symm; apply ite_eq_left
              rcases he with h1 | h2 | h3 | h4
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2)))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h4))))))))
            · rw [ite_eq_right he, ite_eq_right (by intro h'; rcases h' with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10; exact h (Or.inl h1); exact h (Or.inr (Or.inl h2)); exact h (Or.inr (Or.inr (Or.inl h3))); exact h (Or.inr (Or.inr (Or.inr (Or.inl h4)))); exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))); exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))); exact he (Or.inl h7); exact he (Or.inr (Or.inl h8)); exact he (Or.inr (Or.inr (Or.inl h9))); exact he (Or.inr (Or.inr (Or.inr h10))))]
        rw [sumL_congr (fun u _ => sumL_congr (fun v _ => sumL_congr (fun a _ => sumL_congr (fun b _ => hpush u v a b))))]
        rw [sumL_congr (fun u _ => sumL_swap V V _), sumL_swap V V _,
            sumL_congr (fun a _ => sumL_congr (fun u _ => sumL_swap V V _)),
            sumL_congr (fun a _ => sumL_swap V V _),
            sumL_congr (fun a _ => sumL_congr (fun b _ => sumL_congr (fun u _ => sumL_swap V V _))),
            sumL_congr (fun a _ => sumL_congr (fun b _ => sumL_swap V V _))]
        have hin : ∀ a ∈ V, ∀ b ∈ V, ∀ e ∈ V,
            sumL V (fun u => sumL V (fun v =>
              if u = v ∨ a = u ∨ a = v ∨ b = u ∨ b = v ∨ a = b ∨ e = u ∨ e = v ∨ e = a ∨ e = b then 0 else y [e, a, b])) =
            if a = b ∨ a = e ∨ b = e then 0 else ((k : Int) - 1) * ((k : Int) - 2) * y [a, b, e] := by
          intro a ha b hb e he
          by_cases hdup : a = b ∨ a = e ∨ b = e
          · rw [ite_eq_left hdup]
            have h0 : ∀ u ∈ V, ∀ v ∈ V, (if u = v ∨ a = u ∨ a = v ∨ b = u ∨ b = v ∨ a = b ∨ e = u ∨ e = v ∨ e = a ∨ e = b then (0 : Int) else y [e, a, b]) = 0 := by
              intro u _ v _; apply ite_eq_left; rcases hdup with rfl | rfl | rfl <;> simp
            rw [sumL_congr (fun u hu => by rw [sumL_congr (fun v hv => h0 u hu v hv), sumL_zero]), sumL_zero]
          · rw [ite_eq_right hdup]
            have hab : a ≠ b := fun h => hdup (Or.inl h)
            have hae : a ≠ e := fun h => hdup (Or.inr (Or.inl h))
            have hbe : b ≠ e := fun h => hdup (Or.inr (Or.inr h))
            have hy_eq : y [e, a, b] = y [a, b, e] :=
              hF.y_set [e, a, b] [a, b, e] (fun z => by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩)
            rw [hy_eq]
            have hu_eq : ∀ u ∈ V,
                sumL V (fun v => if u = v ∨ a = u ∨ a = v ∨ b = u ∨ b = v ∨ a = b ∨ e = u ∨ e = v ∨ e = a ∨ e = b then 0 else y [a, b, e]) =
                if u = a ∨ u = b ∨ u = e then 0 else ((k : Int) - 2) * y [a, b, e] := by
              intro u hu
              by_cases hu1 : u = a ∨ u = b ∨ u = e
              · rw [ite_eq_left hu1]
                have h0 : ∀ v ∈ V, (if u = v ∨ a = u ∨ a = v ∨ b = u ∨ b = v ∨ a = b ∨ e = u ∨ e = v ∨ e = a ∨ e = b then (0 : Int) else y [a, b, e]) = 0 := by
                  intro v _; apply ite_eq_left; rcases hu1 with rfl | rfl | rfl <;> simp
                rw [sumL_congr h0, sumL_zero]
              · rw [ite_eq_right hu1]
                have hua : u ≠ a := fun h => hu1 (Or.inl h)
                have hub : u ≠ b := fun h => hu1 (Or.inr (Or.inl h))
                have hue : u ≠ e := fun h => hu1 (Or.inr (Or.inr h))
                have hv_eq : sumL V (fun v => if u = v ∨ a = u ∨ a = v ∨ b = u ∨ b = v ∨ a = b ∨ e = u ∨ e = v ∨ e = a ∨ e = b then 0 else y [a, b, e]) =
                    y [a, b, e] * sumL V (fun v => if v = u ∨ v = a ∨ v = b ∨ v = e then (0 : Int) else 1) := by
                  rw [← sumL_mul_left]; apply sumL_congr; intro v _
                  by_cases h1 : v = u <;> by_cases h2 : v = a <;> by_cases h3 : v = b <;> by_cases h4 : v = e <;>
                    simp [h1, h2, h3, h4, hab, hae, hbe, hua, hub, hue, Ne.symm]
                rw [hv_eq, hcnt4 a ha b hb e he u hu hab hae hbe hua hub hue, Int.mul_comm]
            rw [sumL_congr hu_eq, hsum_ne3_const a b e ha hb he hab hae hbe _]; ac_rfl
        rw [sumL_congr (fun a ha => sumL_congr (fun b hb => sumL_congr (fun e he => hin a ha b hb e he)))]
        rw [← sumL_mul_left]; apply sumL_congr; intro a _
        rw [← sumL_mul_left]; apply sumL_congr; intro b _
        rw [← sumL_mul_left]; apply sumL_congr; intro e _
        by_cases h : a = b ∨ a = e ∨ b = e <;> simp [h]
      have hsplit2 : sumL V (fun u => sumL V (fun v => sumL V (fun a => sumL V (fun b =>
          if u = v ∨ a = u ∨ a = v ∨ b = u ∨ b = v ∨ a = b then 0 else
            ((k : Int) - 3) * y [a, b] - sumL V (fun e => if e = u ∨ e = v ∨ e = a ∨ e = b then 0 else y [e, a, b]))))) =
          (k : Int) * ((k : Int) - 1) * ((k : Int) - 3) * S2 - ((k : Int) - 1) * ((k : Int) - 2) * S3 := by
        have hstep : ∀ u v a b : Nat,
            (if u = v ∨ a = u ∨ a = v ∨ b = u ∨ b = v ∨ a = b then (0 : Int) else
              ((k : Int) - 3) * y [a, b] - sumL V (fun e => if e = u ∨ e = v ∨ e = a ∨ e = b then 0 else y [e, a, b])) =
            (if u = v ∨ a = u ∨ a = v ∨ b = u ∨ b = v ∨ a = b then 0 else ((k : Int) - 3) * y [a, b]) -
            (if u = v ∨ a = u ∨ a = v ∨ b = u ∨ b = v ∨ a = b then 0 else sumL V (fun e => if e = u ∨ e = v ∨ e = a ∨ e = b then 0 else y [e, a, b])) := by
          intro u v a b; by_cases h : u = v ∨ a = u ∨ a = v ∨ b = u ∨ b = v ∨ a = b <;> simp [h]
        rw [sumL_congr (fun u _ => sumL_congr (fun v _ => sumL_congr (fun a _ => sumL_congr (fun b _ => hstep u v a b))))]
        simp only [sumL_sub, h1, h2]
      omega
    -- **Combine `W0 * T0 + W1 * T1 + W2 * T2 ≥ 0` with EXACT cancellation of `S2` and `S3`!**
    let K : Int := (k : Int)
    let W0 : Int := K * (K - 1) * (K * K - 3 * K + 3)
    let W1 : Int := 2 * (K - 1) * (K - 1) * (K - 1)
    let W2 : Int := K * K - K + 1
    have hW0_nn : 0 ≤ W0 := by
      have h1 : 0 ≤ (K - 2) * (K - 2) := Int.mul_nonneg (by omega) (by omega)
      have h2 : K * K - 3 * K + 3 = (K - 2) * (K - 2) + (K - 1) := by rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
      exact Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
    have hW1_nn : 0 ≤ W1 := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) (by omega)) (by omega)) (by omega)
    have hW2_nn : 0 ≤ W2 := by
      have h1 : 0 ≤ (K - 1) * (K - 1) := Int.mul_nonneg (by omega) (by omega)
      have h2 : K * K - K + 1 = (K - 1) * (K - 1) + K := by rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
      omega
    have hcomb : 0 ≤ W0 * ((K - 1) * (K + 2) * (K + 1) * (D : Int) - (K + 1) * (3 * K - 2) * S1 + (3 * K - 1) * S2 - S3) +
        W1 * (K * (K + 1) * (K - 2) * S1 - K * (2 * K - 3) * S2 + (K - 1) * S3) +
        W2 * (K * (K - 1) * (K - 3) * S2 - (K - 1) * (K - 2) * S3) := by
      have hT0' : 0 ≤ (K - 1) * (K + 2) * (K + 1) * (D : Int) - (K + 1) * (3 * K - 2) * S1 + (3 * K - 1) * S2 - S3 := hT0
      have hT1' : 0 ≤ K * (K + 1) * (K - 2) * S1 - K * (2 * K - 3) * S2 + (K - 1) * S3 := hT1
      have hT2' : 0 ≤ K * (K - 1) * (K - 3) * S2 - (K - 1) * (K - 2) * S3 := hT2
      have m0 := Int.mul_nonneg hW0_nn hT0'
      have m1 := Int.mul_nonneg hW1_nn hT1'
      have m2 := Int.mul_nonneg hW2_nn hT2'
      omega
    have hsq1 : (K - 1) * (K - 1) = K * K - 2 * K + 1 := by rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have hcS3 : -W0 + W1 * (K - 1) - W2 * ((K - 1) * (K - 2)) = 0 := by
      dsimp only [W0, W1, W2]
      have hfac : -(K * (K - 1) * (K * K - 3 * K + 3)) + 2 * (K - 1) * (K - 1) * (K - 1) * (K - 1) -
          (K * K - K + 1) * ((K - 1) * (K - 2)) =
          (K - 1) * (-(K * (K * K - 3 * K + 3)) + 2 * ((K - 1) * (K - 1) * (K - 1)) - (K * K - K + 1) * (K - 2)) := by
        have t1 : (K - 1) * (K * (K * K - 3 * K + 3)) = K * (K - 1) * (K * K - 3 * K + 3) := by ac_rfl
        have t2 : (K - 1) * (2 * ((K - 1) * (K - 1) * (K - 1))) = 2 * (K - 1) * (K - 1) * (K - 1) * (K - 1) := by ac_rfl
        have t3 : (K - 1) * ((K * K - K + 1) * (K - 2)) = (K * K - K + 1) * ((K - 1) * (K - 2)) := by ac_rfl
        symm; rw [Int.mul_sub (K - 1), Int.mul_add (K - 1), Int.mul_neg (K - 1), t1, t2, t3]
      have hin0 : -(K * (K * K - 3 * K + 3)) + 2 * ((K - 1) * (K - 1) * (K - 1)) - (K * K - K + 1) * (K - 2) = 0 := by
        have p1 := expand_lin_quad 1 0 1 (-3) 3 K
        have e1 : (1 * K + 0) * (1 * (K * K) + -3 * K + 3) = K * (K * K - 3 * K + 3) := by
          have a1 : 1 * K + 0 = K := by omega
          have a2 : 1 * (K * K) + -3 * K + 3 = K * K - 3 * K + 3 := by omega
          rw [a1, a2]
        rw [e1] at p1
        have p2 := expand_lin_quad 1 (-1) 1 (-2) 1 K
        have e2 : (1 * K + -1) * (1 * (K * K) + -2 * K + 1) = (K - 1) * (K - 1) * (K - 1) := by
          have a1 : 1 * K + -1 = K - 1 := by omega
          have a2 : 1 * (K * K) + -2 * K + 1 = (K - 1) * (K - 1) := by rw [hsq1]; omega
          rw [a1, a2]; ac_rfl
        rw [e2] at p2
        have p3 := expand_lin_quad 1 (-2) 1 (-1) 1 K
        have e3 : (1 * K + -2) * (1 * (K * K) + -1 * K + 1) = (K * K - K + 1) * (K - 2) := by
          have a1 : 1 * K + -2 = K - 2 := by omega
          have a2 : 1 * (K * K) + -1 * K + 1 = K * K - K + 1 := by omega
          rw [a1, a2, Int.mul_comm]
        rw [e3] at p3
        rw [p1, p2, p3]; omega
      rw [hfac, hin0, Int.mul_zero]
    have hcS2 : W0 * (3 * K - 1) - W1 * (K * (2 * K - 3)) + W2 * (K * (K - 1) * (K - 3)) = 0 := by
      dsimp only [W0, W1, W2]
      have hfac : K * (K - 1) * (K * K - 3 * K + 3) * (3 * K - 1) -
          2 * (K - 1) * (K - 1) * (K - 1) * (K * (2 * K - 3)) +
          (K * K - K + 1) * (K * (K - 1) * (K - 3)) =
          K * (K - 1) * ((K * K - 3 * K + 3) * (3 * K - 1) - 2 * ((K - 1) * (K - 1)) * (2 * K - 3) + (K * K - K + 1) * (K - 3)) := by
        have t1 : K * (K - 1) * ((K * K - 3 * K + 3) * (3 * K - 1)) = K * (K - 1) * (K * K - 3 * K + 3) * (3 * K - 1) := by ac_rfl
        have t2 : K * (K - 1) * (2 * ((K - 1) * (K - 1)) * (2 * K - 3)) = 2 * (K - 1) * (K - 1) * (K - 1) * (K * (2 * K - 3)) := by ac_rfl
        have t3 : K * (K - 1) * ((K * K - K + 1) * (K - 3)) = (K * K - K + 1) * (K * (K - 1) * (K - 3)) := by ac_rfl
        symm; rw [Int.mul_add (K * (K - 1)), Int.mul_sub (K * (K - 1)), t1, t2, t3]
      have hin0 : (K * K - 3 * K + 3) * (3 * K - 1) - 2 * ((K - 1) * (K - 1)) * (2 * K - 3) + (K * K - K + 1) * (K - 3) = 0 := by
        have p1 := expand_lin_quad 3 (-1) 1 (-3) 3 K
        have e1 : (3 * K + -1) * (1 * (K * K) + -3 * K + 3) = (K * K - 3 * K + 3) * (3 * K - 1) := by
          have a1 : 3 * K + -1 = 3 * K - 1 := by omega
          have a2 : 1 * (K * K) + -3 * K + 3 = K * K - 3 * K + 3 := by omega
          rw [a1, a2, Int.mul_comm]
        rw [e1] at p1
        have p2 := expand_lin_quad 2 (-3) 1 (-2) 1 K
        have e2 : (2 * K + -3) * (1 * (K * K) + -2 * K + 1) = ((K - 1) * (K - 1)) * (2 * K - 3) := by
          have a1 : 2 * K + -3 = 2 * K - 3 := by omega
          have a2 : 1 * (K * K) + -2 * K + 1 = (K - 1) * (K - 1) := by rw [hsq1]; omega
          rw [a1, a2, Int.mul_comm]
        rw [e2] at p2
        have h2p2 : 2 * ((K - 1) * (K - 1)) * (2 * K - 3) = 2 * (((K - 1) * (K - 1)) * (2 * K - 3)) := by ac_rfl
        have p3 := expand_lin_quad 1 (-3) 1 (-1) 1 K
        have e3 : (1 * K + -3) * (1 * (K * K) + -1 * K + 1) = (K * K - K + 1) * (K - 3) := by
          have a1 : 1 * K + -3 = K - 3 := by omega
          have a2 : 1 * (K * K) + -1 * K + 1 = K * K - K + 1 := by omega
          rw [a1, a2, Int.mul_comm]
        rw [e3] at p3
        rw [h2p2, p1, p2, p3]; omega
      rw [hfac, hin0, Int.mul_zero]
    have hcS1 : -W0 * ((K + 1) * (3 * K - 2)) + W1 * (K * (K + 1) * (K - 2)) =
        -(K * (K - 1) * (K + 1) * rookD2Int K) := by
      dsimp only [W0, W1, rookD2Int]
      have hfac : -(K * (K - 1) * (K * K - 3 * K + 3)) * ((K + 1) * (3 * K - 2)) +
          2 * (K - 1) * (K - 1) * (K - 1) * (K * (K + 1) * (K - 2)) =
          K * (K - 1) * (K + 1) * (-((K * K - 3 * K + 3) * (3 * K - 2)) + 2 * ((K - 1) * (K - 1)) * (K - 2)) := by
        have t1 : K * (K - 1) * (K + 1) * ((K * K - 3 * K + 3) * (3 * K - 2)) =
            K * (K - 1) * (K * K - 3 * K + 3) * ((K + 1) * (3 * K - 2)) := by ac_rfl
        have t2 : K * (K - 1) * (K + 1) * (2 * ((K - 1) * (K - 1)) * (K - 2)) =
            2 * (K - 1) * (K - 1) * (K - 1) * (K * (K + 1) * (K - 2)) := by ac_rfl
        symm; rw [Int.mul_add (K * (K - 1) * (K + 1)), Int.mul_neg (K * (K - 1) * (K + 1)), t1, t2, Int.neg_mul]
      have hin : -((K * K - 3 * K + 3) * (3 * K - 2)) + 2 * ((K - 1) * (K - 1)) * (K - 2) =
          -(K * (K * K) - 3 * (K * K) + 5 * K - 2) := by
        have p1 := expand_lin_quad 3 (-2) 1 (-3) 3 K
        have e1 : (3 * K + -2) * (1 * (K * K) + -3 * K + 3) = (K * K - 3 * K + 3) * (3 * K - 2) := by
          have a1 : 3 * K + -2 = 3 * K - 2 := by omega
          have a2 : 1 * (K * K) + -3 * K + 3 = K * K - 3 * K + 3 := by omega
          rw [a1, a2, Int.mul_comm]
        rw [e1] at p1
        have p2 := expand_lin_quad 1 (-2) 1 (-2) 1 K
        have e2 : (1 * K + -2) * (1 * (K * K) + -2 * K + 1) = ((K - 1) * (K - 1)) * (K - 2) := by
          have a1 : 1 * K + -2 = K - 2 := by omega
          have a2 : 1 * (K * K) + -2 * K + 1 = (K - 1) * (K - 1) := by rw [hsq1]; omega
          rw [a1, a2, Int.mul_comm]
        rw [e2] at p2
        have h2p2 : 2 * ((K - 1) * (K - 1)) * (K - 2) = 2 * (((K - 1) * (K - 1)) * (K - 2)) := by ac_rfl
        rw [h2p2, p1, p2]; omega
      rw [hfac, hin, Int.mul_neg]
    have hcD : W0 * ((K - 1) * (K + 2) * (K + 1)) =
        K * (K - 1) * (K + 1) * (rookY1Int K * ((k + 2 : Nat) : Int)) := by
      dsimp only [W0, rookY1Int]
      have hcast : ((k + 2 : Nat) : Int) = K + 2 := by omega
      have hprod : (K - 1) * (K * K - 3 * K + 3) = K * (K * K) - 4 * (K * K) + 6 * K - 3 := by
        have p := expand_lin_quad 1 (-1) 1 (-3) 3 K
        have e : (1 * K + -1) * (1 * (K * K) + -3 * K + 3) = (K - 1) * (K * K - 3 * K + 3) := by
          have a1 : 1 * K + -1 = K - 1 := by omega
          have a2 : 1 * (K * K) + -3 * K + 3 = K * K - 3 * K + 3 := by omega
          rw [a1, a2]
        rw [e] at p; rw [p]; omega
      rw [hcast, ← hprod]; ac_rfl
    have hsimp : W0 * ((K - 1) * (K + 2) * (K + 1) * (D : Int) - (K + 1) * (3 * K - 2) * S1 + (3 * K - 1) * S2 - S3) +
        W1 * (K * (K + 1) * (K - 2) * S1 - K * (2 * K - 3) * S2 + (K - 1) * S3) +
        W2 * (K * (K - 1) * (K - 3) * S2 - (K - 1) * (K - 2) * S3) =
        (W0 * ((K - 1) * (K + 2) * (K + 1))) * (D : Int) +
        (-W0 * ((K + 1) * (3 * K - 2)) + W1 * (K * (K + 1) * (K - 2))) * S1 +
        (W0 * (3 * K - 1) - W1 * (K * (2 * K - 3)) + W2 * (K * (K - 1) * (K - 3))) * S2 +
        (-W0 + W1 * (K - 1) - W2 * ((K - 1) * (K - 2))) * S3 := by
      have e1 : W0 * ((K - 1) * (K + 2) * (K + 1) * (D : Int)) = (W0 * ((K - 1) * (K + 2) * (K + 1))) * (D : Int) := by ac_rfl
      have e2 : W0 * ((K + 1) * (3 * K - 2) * S1) = (W0 * ((K + 1) * (3 * K - 2))) * S1 := by ac_rfl
      have e3 : W0 * ((3 * K - 1) * S2) = (W0 * (3 * K - 1)) * S2 := by ac_rfl
      have e4 : W1 * (K * (K + 1) * (K - 2) * S1) = (W1 * (K * (K + 1) * (K - 2))) * S1 := by ac_rfl
      have e5 : W1 * (K * (2 * K - 3) * S2) = (W1 * (K * (2 * K - 3))) * S2 := by ac_rfl
      have e6 : W1 * ((K - 1) * S3) = (W1 * (K - 1)) * S3 := by ac_rfl
      have e7 : W2 * (K * (K - 1) * (K - 3) * S2) = (W2 * (K * (K - 1) * (K - 3))) * S2 := by ac_rfl
      have e8 : W2 * ((K - 1) * (K - 2) * S3) = (W2 * ((K - 1) * (K - 2))) * S3 := by ac_rfl
      have hL0 : W0 * ((K - 1) * (K + 2) * (K + 1) * (D : Int) - (K + 1) * (3 * K - 2) * S1 + (3 * K - 1) * S2 - S3) =
          (W0 * ((K - 1) * (K + 2) * (K + 1))) * (D : Int) - (W0 * ((K + 1) * (3 * K - 2))) * S1 + (W0 * (3 * K - 1)) * S2 - W0 * S3 := by
        rw [Int.mul_sub W0, Int.mul_add W0, Int.mul_sub W0, e1, e2, e3]
      have hL1 : W1 * (K * (K + 1) * (K - 2) * S1 - K * (2 * K - 3) * S2 + (K - 1) * S3) =
          (W1 * (K * (K + 1) * (K - 2))) * S1 - (W1 * (K * (2 * K - 3))) * S2 + (W1 * (K - 1)) * S3 := by
        rw [Int.mul_add W1, Int.mul_sub W1, e4, e5, e6]
      have hL2 : W2 * (K * (K - 1) * (K - 3) * S2 - (K - 1) * (K - 2) * S3) =
          (W2 * (K * (K - 1) * (K - 3))) * S2 - (W2 * ((K - 1) * (K - 2))) * S3 := by
        rw [Int.mul_sub W2, e7, e8]
      have hR1 : (-W0 * ((K + 1) * (3 * K - 2)) + W1 * (K * (K + 1) * (K - 2))) * S1 =
          -(W0 * ((K + 1) * (3 * K - 2))) * S1 + (W1 * (K * (K + 1) * (K - 2))) * S1 := by
        rw [Int.add_mul, Int.neg_mul]
      have hR2 : (W0 * (3 * K - 1) - W1 * (K * (2 * K - 3)) + W2 * (K * (K - 1) * (K - 3))) * S2 =
          (W0 * (3 * K - 1)) * S2 - (W1 * (K * (2 * K - 3))) * S2 + (W2 * (K * (K - 1) * (K - 3))) * S2 := by
        rw [Int.add_mul, Int.sub_mul]
      have hR3 : (-W0 + W1 * (K - 1) - W2 * ((K - 1) * (K - 2))) * S3 =
          -W0 * S3 + (W1 * (K - 1)) * S3 - (W2 * ((K - 1) * (K - 2))) * S3 := by
        rw [Int.sub_mul, Int.add_mul]
      rw [hL0, hL1, hL2, hR1, hR2, hR3, Int.neg_mul, Int.neg_mul]; omega
    rw [hsimp, hcS3, hcS2, hcS1, hcD, Int.zero_mul, Int.zero_mul, Int.add_zero, Int.add_zero] at hcomb
    have hg_pos : 0 < K * (K - 1) * (K + 1) := Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
    apply scale_div_le hg_pos
    have hL : K * (K - 1) * (K + 1) * (rookD2Int K * S1) = (K * (K - 1) * (K + 1) * rookD2Int K) * S1 := by ac_rfl
    have hR : K * (K - 1) * (K + 1) * (rookY1Int K * ((k + 2 : Nat) : Int) * (D : Int)) =
        K * (K - 1) * (K + 1) * (rookY1Int K * ((k + 2 : Nat) : Int)) * (D : Int) := by ac_rfl
    rw [Int.neg_mul] at hcomb
    change K * (K - 1) * (K + 1) * (rookD2Int K * S1) ≤ K * (K - 1) * (K + 1) * (rookY1Int K * ((k + 2 : Nat) : Int) * (D : Int))
    rw [hL, hR]; omega

/-- Elementary zero-Mathlib primality predicate on `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Literal cyclic `k`-AP hyperedge predicate on `Z/pZ`: `E` has `k` distinct elements in `[0, p)`
    forming `{a + i * d (mod p) | 0 ≤ i < k}` for some `0 < d < p`. -/
def IsCyclicKAP (p k : Nat) (E : List Nat) : Prop :=
  E.length = k ∧ E.Nodup ∧ (∀ x ∈ E, x < p) ∧
  ∃ a d : Nat, 0 < d ∧ d < p ∧ ∀ i : Nat, i < k → (a + i * d) % p ∈ E

private theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (hdvd : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases hpa : p ∣ a
  · exact Or.inl hpa
  · right
    have hcop : Nat.gcd p a = 1 := by
      have hg_dvd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
      rcases hp.2 (Nat.gcd p a) hg_dvd with h1 | h2
      · exact h1
      · exfalso; apply hpa; rw [← h2]; exact Nat.gcd_dvd_right p a
    exact Nat.Coprime.dvd_of_dvd_mul_left hcop hdvd

private theorem mod_add_eq_left {p a b : Nat} (ha : a < p) (hb : b < p) (h : (a + b) % p = a) : b = 0 := by
  by_cases hlt : a + b < p
  · rw [Nat.mod_eq_of_lt hlt] at h; omega
  · have hge : p ≤ a + b := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at h
    omega

/-- On `Z/pZ` with `p = k + 2` prime, EVERY `k`-subset of `[0, p)` is ITSELF a cyclic `k`-AP! -/
theorem complete_eq_cyclic_of_prime {k : Nat} (hp : IsPrime (k + 2)) (E : List Nat) :
    IsCompleteEdge k E ↔ IsCyclicKAP (k + 2) k E := by
  constructor
  · rintro ⟨hElen, hEnd, hElt⟩
    refine ⟨hElen, hEnd, hElt, ?_⟩
    let miss := (List.range (k + 2)).filter (fun x => !decide (x ∈ E))
    have hmiss_nd : miss.Nodup := List.nodup_range.filter _
    have hin_len : ((List.range (k + 2)).filter (fun x => decide (x ∈ E))).length = k := by
      have hperm : ((List.range (k + 2)).filter (fun x => decide (x ∈ E))).Perm E :=
        (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) hEnd).mpr (fun x => by
          simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
          exact ⟨fun h => h.2, fun h => ⟨hElt x h, h⟩⟩)
      rw [hperm.length_eq, hElen]
    have htot : ∀ (L : List Nat) (p : Nat → Bool), (L.filter p).length + (L.filter (fun x => !p x)).length = L.length := by
      intro L p; induction L with | nil => rfl | cons x xs ih => cases h : p x <;> simp [List.filter, h] <;> omega
    have hmiss_len : miss.length = 2 := by
      have := htot (List.range (k + 2)) (fun x => decide (x ∈ E))
      rw [List.length_range, hin_len] at this; dsimp only [miss]; omega
    obtain ⟨u, v, hmiss_eq⟩ : ∃ u v, miss = [u, v] := by
      cases h : miss with
      | nil => rw [h] at hmiss_len; simp at hmiss_len
      | cons u t => cases t with
        | nil => rw [h] at hmiss_len; simp at hmiss_len
        | cons v t2 => cases t2 with
          | nil => exact ⟨u, v, rfl⟩
          | cons _ _ => rw [h] at hmiss_len; simp at hmiss_len
    have hu_m := List.mem_filter.mp (hmiss_eq ▸ List.mem_cons_self ..)
    have hv_m := List.mem_filter.mp (hmiss_eq ▸ List.mem_cons_of_mem u (List.mem_cons_self ..))
    have hu_lt : u < k + 2 := List.mem_range.mp hu_m.1
    have hv_lt : v < k + 2 := List.mem_range.mp hv_m.1
    have huv : u ≠ v := by rw [hmiss_eq] at hmiss_nd; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hmiss_nd; exact hmiss_nd.1
    let p := k + 2
    let d := (v + p - u) % p
    have hd_lt : d < p := Nat.mod_lt _ (by omega)
    have hd_pos : 0 < d := by
      by_cases h0 : d = 0
      · exfalso
        have hdvd : p ∣ (v + p - u) := Nat.dvd_of_mod_eq_zero h0
        rcases hdvd with ⟨q, hq⟩
        have hqcases : q = 0 ∨ q = 1 ∨ 2 ≤ q := by omega
        rcases hqcases with rfl | rfl | hq2
        · omega
        · omega
        · have hge2p : p * 2 ≤ p * q := Nat.mul_le_mul_left p hq2
          omega
      · omega
    refine ⟨(v + d) % p, d, hd_pos, hd_lt, ?_⟩
    intro i hi
    have hx_eq : ((v + d) % p + i * d) % p = (v + (i + 1) * d) % p := by
      have hmul : d + i * d = (i + 1) * d := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, hmul]
    rw [hx_eq]
    have hne_v : (v + (i + 1) * d) % p ≠ v := by
      intro heq
      have h0 : ((i + 1) * d) % p = 0 := by
        have hm1 : (v + ((i + 1) * d) % p) % p = v := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact heq
        exact mod_add_eq_left hv_lt (Nat.mod_lt _ (by omega)) hm1
      rcases prime_dvd_mul hp (Nat.dvd_of_mod_eq_zero h0) with h1 | h2
      · have := Nat.le_of_dvd (by omega) h1; omega
      · have := Nat.le_of_dvd hd_pos h2; omega
    have hne_u : (v + (i + 1) * d) % p ≠ u := by
      intro heq
      have hu_mod : (v + (p - 1) * d) % p = u := by
        have hstep1 : (u + d) % p = v := by
          have h1 : (u + (v + p - u)) % p = v := by
            have : u + (v + p - u) = v + p := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hv_lt]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact h1
        have hstep2 : (u + p * d) % p = u := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu_lt]
        have hstep3 : (u + d) + (p - 1) * d = u + p * d := by
          have : d + (p - 1) * d = p * d := by
            have : 1 + (p - 1) = p := by omega
            calc d + (p - 1) * d = 1 * d + (p - 1) * d := by rw [Nat.one_mul]
              _ = (1 + (p - 1)) * d := by rw [← Nat.add_mul]
              _ = p * d := by rw [this]
          omega
        calc (v + (p - 1) * d) % p = ((u + d) % p + (p - 1) * d) % p := by rw [hstep1]
          _ = ((u + d) + (p - 1) * d) % p := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          _ = (u + p * d) % p := by rw [hstep3]
          _ = u := hstep2
      have hsame : (v + (i + 1) * d) % p = (v + (p - 1) * d) % p := heq.trans hu_mod.symm
      have hdiff_eq : (v + (p - 1) * d) = (v + (i + 1) * d) + (p - 1 - (i + 1)) * d := by
        have : (i + 1) + (p - 1 - (i + 1)) = p - 1 := by omega
        calc v + (p - 1) * d = v + ((i + 1) + (p - 1 - (i + 1))) * d := by rw [this]
          _ = v + ((i + 1) * d + (p - 1 - (i + 1)) * d) := by rw [Nat.add_mul]
          _ = (v + (i + 1) * d) + (p - 1 - (i + 1)) * d := by omega
      have h0 : ((p - 1 - (i + 1)) * d) % p = 0 := by
        rw [hdiff_eq] at hsame
        have hm : ((v + (i + 1) * d) % p + ((p - 1 - (i + 1)) * d) % p) % p = (v + (i + 1) * d) % p := by
          rw [← Nat.add_mod]; exact hsame.symm
        exact mod_add_eq_left (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hm
      rcases prime_dvd_mul hp (Nat.dvd_of_mod_eq_zero h0) with h1 | h2
      · have := Nat.le_of_dvd (by omega) h1; omega
      · have := Nat.le_of_dvd hd_pos h2; omega
    by_cases hmem : (v + (i + 1) * d) % p ∈ E
    · exact hmem
    · exfalso
      have hmiss_in : (v + (i + 1) * d) % p ∈ miss :=
        List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ (by omega)), by simp [hmem]⟩
      rw [hmiss_eq] at hmiss_in
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmiss_in
      rcases hmiss_in with hu' | hv'
      · exact hne_u hu'
      · exact hne_v hv'
  · rintro ⟨h1, h2, h3, _⟩; exact ⟨h1, h2, h3⟩

/-- **THEOREM 4 (INFINITE PRIME-CYCLIC EXACT NON-SYMMETRIC ROUND-2 SHERALI–ADAMS FAMILY)**:
    For EVERY `k ≥ 3` such that `p = k + 2` is prime, the exact non-symmetric Round-2 Sherali–Adams
    value of the cyclic `k`-AP hypergraph `H_k(Z/(k+2)Z)` equals the Rook density with ZERO gap:
    `SA_2(H_k(Z/(k+2)Z)) / (k + 2) = (k^3 - 4k^2 + 6k - 3) / (k^3 - 3k^2 + 5k - 2)`! -/
theorem sa2_cyclic_prime_k_plus_2_exact_all_k (k : Nat) (hk : 3 ≤ k) (hp : IsPrime (k + 2)) :
    (∃ y, SA2HyperFeasible (k + 2) k (IsCyclicKAP (k + 2) k) (rookD2Nat k) y ∧
      (rookD2Nat k : Int) = rookD2Int k ∧
      sumL (List.range (k + 2)) (fun i => y [i]) = rookY1Int k * ((k + 2 : Nat) : Int)) ∧
    (∀ (D : Nat) (y : List Nat → Int),
      SA2HyperFeasible (k + 2) k (IsCyclicKAP (k + 2) k) D y →
        rookD2Int k * sumL (List.range (k + 2)) (fun i => y [i]) ≤
          rookY1Int k * ((k + 2 : Nat) : Int) * (D : Int)) := by
  have hmain := sa2_complete_hypergraph_exact_all_k k hk
  constructor
  · rcases hmain.1 with ⟨y, hF, hD, hobj⟩
    exact ⟨y, ⟨hF.D_pos, hF.norm, hF.y_set, fun E I J hE hlen hI hJ =>
      hF.edge_lift E I J ((complete_eq_cyclic_of_prime hp E).mpr hE) hlen hI hJ⟩, hD, hobj⟩
  · intro D y hF
    exact hmain.2 D y ⟨hF.D_pos, hF.norm, hF.y_set, fun E I J hE hlen hI hJ =>
      hF.edge_lift E I J ((complete_eq_cyclic_of_prime hp E).mp hE) hlen hI hJ⟩

private def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

private theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => by decide
  | n + 1 => Nat.mul_pos (by omega) (fact_pos n)

private theorem dvd_fact : ∀ {n d : Nat}, 1 ≤ d → d ≤ n → d ∣ fact n
  | 0, _, _, h => by omega
  | n + 1, d, hd1, hdn => by
    by_cases heq : d = n + 1
    · subst heq; exact ⟨fact n, rfl⟩
    · exact Nat.dvd_trans (dvd_fact hd1 (by omega)) ⟨n + 1, Nat.mul_comm _ _⟩

private theorem exists_prime_factor : ∀ n : Nat, 2 ≤ n → ∃ p : Nat, IsPrime p ∧ p ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hp : ∀ d : Nat, 2 ≤ d → d < n → ¬(d ∣ n)
    · refine ⟨n, ⟨hn, fun d hd => ?_⟩, Nat.dvd_refl n⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
      have hdle : d ≤ n := Nat.le_of_dvd (by omega) hd
      by_cases h1 : d = 1
      · exact Or.inl h1
      · by_cases h2 : d = n
        · exact Or.inr h2
        · exact absurd hd (hp d (by omega) (by omega))
    · have hex : ∃ d : Nat, 2 ≤ d ∧ d < n ∧ d ∣ n := by
        have hdec : (List.range n).any (fun d => decide (2 ≤ d ∧ d ∣ n)) = true := by
          cases h : (List.range n).any (fun d => decide (2 ≤ d ∧ d ∣ n)) with
          | true => rfl
          | false =>
            exfalso; apply hp; intro d hd2 hdn hdvd
            have hm : d ∈ List.range n := List.mem_range.mpr hdn
            have hall : (List.range n).any (fun x => decide (2 ≤ x ∧ x ∣ n)) = true :=
              List.any_eq_true.mpr ⟨d, hm, decide_eq_true ⟨hd2, hdvd⟩⟩
            rw [hall] at h; cases h
        rcases List.any_eq_true.mp hdec with ⟨d, hdmem, hdp⟩
        rcases of_decide_eq_true hdp with ⟨hd2, hdvd⟩
        exact ⟨d, hd2, List.mem_range.mp hdmem, hdvd⟩
      rcases hex with ⟨d, hd2, hdn, hdvd⟩
      rcases ih d hdn hd2 with ⟨p, hpp, hpd⟩
      exact ⟨p, hpp, Nat.dvd_trans hpd hdvd⟩

/-- **THEOREM 5 (UNCONDITIONAL INFINITUDE OF THE EXACT CYCLIC `SA_2` FAMILY)**:
    For EVERY `M : Nat`, there exists `k ≥ M` (`k ≥ 3`) with `p = k + 2` prime where
    `SA_2(H_k(Z/(k+2)Z)) / (k + 2) = (k^3 - 4k^2 + 6k - 3) / (k^3 - 3k^2 + 5k - 2)` EXACTLY! -/
theorem sa2_cyclic_prime_infinite_family (M : Nat) :
    ∃ k : Nat, M ≤ k ∧ 3 ≤ k ∧ IsPrime (k + 2) ∧
      (∃ y, SA2HyperFeasible (k + 2) k (IsCyclicKAP (k + 2) k) (rookD2Nat k) y ∧
        (rookD2Nat k : Int) = rookD2Int k ∧
        sumL (List.range (k + 2)) (fun i => y [i]) = rookY1Int k * ((k + 2 : Nat) : Int)) ∧
      (∀ (D : Nat) (y : List Nat → Int),
        SA2HyperFeasible (k + 2) k (IsCyclicKAP (k + 2) k) D y →
          rookD2Int k * sumL (List.range (k + 2)) (fun i => y [i]) ≤
            rookY1Int k * ((k + 2 : Nat) : Int) * (D : Int)) := by
  let B := max (M + 2) 5
  have hfac_pos : 1 ≤ fact B := fact_pos B
  rcases exists_prime_factor (fact B + 1) (by omega) with ⟨p, hpp, hpdvd⟩
  have hp_gt : B < p := by
    by_cases hle : p ≤ B
    · exfalso
      have h1 : p ∣ fact B := dvd_fact (by have := hpp.1; omega) hle
      have h2 : p ∣ 1 := (Nat.dvd_add_right h1).mp hpdvd
      have := Nat.le_of_dvd (by decide) h2
      have := hpp.1; omega
    · omega
  have hk_ge3 : 3 ≤ p - 2 := by omega
  have hpeq : (p - 2) + 2 = p := by omega
  have hpp' : IsPrime ((p - 2) + 2) := by rw [hpeq]; exact hpp
  exact ⟨p - 2, by omega, hk_ge3, hpp', sa2_cyclic_prime_k_plus_2_exact_all_k (p - 2) hk_ge3 hpp'⟩

end SA2UniversalAndK11Exact
