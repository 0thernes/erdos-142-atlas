-- SPDX-License-Identifier: Apache-2.0
import RookFolnerSA

/-!
# Extended Sherali–Adams Exact Limits (`SA_2(H_6)`, `SA_2(H_8)`), Sharpened `SA_3(H_3)`, and First Four-Level Strict Asymptotic Separation (`SA_4 < SA_3 < SA_2 < SA_1`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard axioms
(`#print axioms` strictly within `[propext, Classical.choice, Quot.sound]`; 4-level chain zero axioms) Lean 4.35.0
formalization advancing Atlas Tier-B Open Problem `Q6`:

## Main Machine-Checked Theorems
1. **`sa2_H6_exact_limit_105_over_136`:**
   Exact zero-gap asymptotic limit of Round-2 Sherali–Adams on 6-APs:
   `lim_{N → ∞} SA_2(H_6(N)) / N = 105 / 136 = R(6, 2)` (`16` templates, 4D Følner box `[2, 3, 5, 7]`).
2. **`sa2_H8_exact_limit_301_over_358`:**
   Exact zero-gap asymptotic limit of Round-2 Sherali–Adams on 8-APs:
   `lim_{N → ∞} SA_2(H_8(N)) / N = 301 / 358 = R(8, 2)` (`30` templates, 5D Følner box `[2, 3, 5, 7, 11]`).
3. **`sa3_H3_tight_window_188_over_487`:**
   Collapses the Round-3 Sherali–Adams 3-AP window `[8/21, 8/19]` (width `0.04010`) by **87.3%** to
   `8 / 21 ≤ liminf SA_3(H_3(N)) / N ≤ limsup SA_3(H_3(N)) / N ≤ 188 / 487` (`0.380952 .. 0.386037`, width `0.00508`,
   `64` templates, 5D Følner box `[2, 3, 5, 7, 11]`).
4. **`sa4_H3_strict_separation_from_sa3` & `sa_four_level_strict_chain_H3`:**
   First unconditional four-level strict asymptotic separation of the Sherali–Adams hierarchy on 3-APs:
   `10/31 ≤ SA_4(H_3) ≤ 12432/33491 < 8/21 ≤ SA_3(H_3) ≤ 188/487 < 6/13 = SA_2(H_3) < 4/7 = SA_1(H_3)`
   (`98` pure-AP templates, 4D Følner box `[2, 3, 5, 7]`, gap `8/21 - 12432/33491 ≈ 0.00975 > 0`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

namespace RookFolnerFourLevel

open SAHierarchyExact RookFolnerSA

private theorem scale_div_le_ext {g : Int} (hg : 0 < g) {a b : Int}
    (h : g * a ≤ g * b) : a ≤ b :=
  Int.le_of_mul_le_mul_left h hg

/-! ## Section 1. Exact Zero-Gap Limit `lim SA_2(H_6(N)) / N = 105 / 136` -/

def templates_SA2_H6 : List SATemplate := [
  { w := 50, a0 := 0, d0 := 1, I := [0, 2], J := [] },
  { w := 50, a0 := 5, d0 := 1, I := [8, 10], J := [] },
  { w := 4, a0 := 0, d0 := 1, I := [0, 3], J := [] },
  { w := 4, a0 := 5, d0 := 1, I := [7, 10], J := [] },
  { w := 1, a0 := 0, d0 := 1, I := [0, 5], J := [] },
  { w := 1, a0 := 5, d0 := 1, I := [5, 10], J := [] },
  { w := 42, a0 := 0, d0 := 1, I := [0], J := [9] },
  { w := 42, a0 := 5, d0 := 1, I := [10], J := [1] },
  { w := 7, a0 := 0, d0 := 1, I := [1, 3], J := [] },
  { w := 7, a0 := 5, d0 := 1, I := [7, 9], J := [] },
  { w := 2, a0 := 0, d0 := 1, I := [2], J := [6] },
  { w := 2, a0 := 5, d0 := 1, I := [8], J := [4] },
  { w := 56, a0 := 0, d0 := 1, I := [4], J := [6] },
  { w := 56, a0 := 5, d0 := 1, I := [6], J := [4] },
  { w := 42, a0 := 1, d0 := 1, I := [], J := [0, 9] },
  { w := 42, a0 := 4, d0 := 1, I := [], J := [1, 10] }
]

private theorem hvalid_SA2_H6 : validTemplatesBool 6 2 10 templates_SA2_H6 = true := by decide
private theorem hchk_SA2_H6 :
    checkAndCostPatterns [2, 3, 5, 7] 2 420 (-544)
      (normalizeTerms false (expandTemplates 6 templates_SA2_H6)) = some 1454 := by decide
private theorem hE_SA2_H6 : absSumCoeffs (expandTemplates 6 templates_SA2_H6) * 10 = 94600 := by decide

/-- **THEOREM 1 (EXACT ZERO-GAP LIMIT `lim SA_2(H_6(N)) / N = 105 / 136`)**: -/
theorem sa2_H6_exact_limit_105_over_136 :
    (∀ N : Nat, ∃ y, SARoundSymFeasible 6 2 N 136 y ∧
      sumR N (fun i => y [i]) = 105 * (N : Int)) ∧
    (∀ m : Nat, 1 ≤ m →
      ∀ N : Nat, 94601 * 210 ^ (2910 * m) ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 6 2 N D y →
            136 * (m : Int) * sumR N (fun i => y [i]) ≤
              (105 * (m : Int) + 136) * (N : Int) * (D : Int)) := by
  constructor
  · intro N
    have hlow := rook_sa_lower_all_k_r 6 2 N (by decide)
    exact ⟨rookY 6 2, hlow⟩
  · intro m hm N hN D y h
    have hup := certified_folner_upper_limit 6 2 10 [2, 3, 5, 7] false (by simp)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> omega)
      (by decide) 420 544 (by decide) templates_SA2_H6 1454 hvalid_SA2_H6 hchk_SA2_H6 m hm N
      (by
        rw [hE_SA2_H6]
        have hp : RookFolnerSA.listProd [2, 3, 5, 7] = 210 := rfl
        rw [hp]
        have hmax : max (10 + 1) (94600 + 1) = 94601 := rfl
        have hexp : 2 * (1454 + 1) * m = 2910 * m := by omega
        rw [hmax, hexp]
        exact hN) D y h
    apply scale_div_le_ext (g := 4) (by decide)
    have hL : (4 : Int) * (136 * (m : Int) * sumR N (fun i => y [i])) =
        (544 : Int) * (m : Int) * sumR N (fun i => y [i]) := by
      have : (4 : Int) * 136 = 544 := rfl
      rw [← Int.mul_assoc, ← Int.mul_assoc, this]
    have hR : (4 : Int) * ((105 * (m : Int) + 136) * (N : Int) * (D : Int)) =
        (420 * (m : Int) + 544) * (N : Int) * (D : Int) := by
      have h1 : (4 : Int) * (105 * (m : Int) + 136) = 420 * (m : Int) + 544 := by omega
      rw [← Int.mul_assoc, ← Int.mul_assoc, h1]
    rw [hL, hR]
    exact hup

/-! ## Section 2. Exact Zero-Gap Limit `lim SA_2(H_8(N)) / N = 301 / 358` -/

def templates_SA2_H8 : List SATemplate := [
  { w := 71, a0 := 0, d0 := 1, I := [0, 1], J := [] },
  { w := 71, a0 := 5, d0 := 1, I := [11, 12], J := [] },
  { w := 118, a0 := 0, d0 := 1, I := [0, 2], J := [] },
  { w := 118, a0 := 5, d0 := 1, I := [10, 12], J := [] },
  { w := 47, a0 := 0, d0 := 1, I := [0], J := [10] },
  { w := 47, a0 := 5, d0 := 1, I := [12], J := [2] },
  { w := 118, a0 := 0, d0 := 1, I := [1, 4], J := [] },
  { w := 118, a0 := 5, d0 := 1, I := [8, 11], J := [] },
  { w := 35, a0 := 0, d0 := 1, I := [3, 4], J := [] },
  { w := 35, a0 := 5, d0 := 1, I := [8, 9], J := [] },
  { w := 47, a0 := 0, d0 := 1, I := [3], J := [9] },
  { w := 47, a0 := 5, d0 := 1, I := [9], J := [3] },
  { w := 94, a0 := 0, d0 := 1, I := [4], J := [8] },
  { w := 94, a0 := 5, d0 := 1, I := [8], J := [4] },
  { w := 118, a0 := 0, d0 := 1, I := [4], J := [10] },
  { w := 118, a0 := 5, d0 := 1, I := [8], J := [2] },
  { w := 94, a0 := 0, d0 := 1, I := [4], J := [12] },
  { w := 94, a0 := 5, d0 := 1, I := [8], J := [0] },
  { w := 118, a0 := 0, d0 := 1, I := [6], J := [8] },
  { w := 118, a0 := 5, d0 := 1, I := [6], J := [4] },
  { w := 70, a0 := 0, d0 := 1, I := [7], J := [9] },
  { w := 70, a0 := 5, d0 := 1, I := [5], J := [3] },
  { w := 47, a0 := 0, d0 := 1, I := [], J := [8, 9] },
  { w := 47, a0 := 5, d0 := 1, I := [], J := [3, 4] },
  { w := 70, a0 := 0, d0 := 1, I := [], J := [8, 10] },
  { w := 70, a0 := 5, d0 := 1, I := [], J := [2, 4] },
  { w := 94, a0 := 0, d0 := 1, I := [], J := [8, 11] },
  { w := 94, a0 := 5, d0 := 1, I := [], J := [1, 4] },
  { w := 47, a0 := 0, d0 := 1, I := [], J := [9, 10] },
  { w := 47, a0 := 5, d0 := 1, I := [], J := [2, 3] }
]

private theorem hvalid_SA2_H8 : validTemplatesBool 8 2 12 templates_SA2_H8 = true := by decide
private theorem hchk_SA2_H8 :
    checkAndCostPatterns [2, 3, 5, 7, 11] 2 3612 (-4296)
      (normalizeTerms false (expandTemplates 8 templates_SA2_H8)) = some 14748 := by decide
private theorem hE_SA2_H8 : absSumCoeffs (expandTemplates 8 templates_SA2_H8) * 12 = 918000 := by decide

/-- **THEOREM 2 (EXACT ZERO-GAP LIMIT `lim SA_2(H_8(N)) / N = 301 / 358`)**: -/
theorem sa2_H8_exact_limit_301_over_358 :
    (∀ N : Nat, ∃ y, SARoundSymFeasible 8 2 N 358 y ∧
      sumR N (fun i => y [i]) = 301 * (N : Int)) ∧
    (∀ m : Nat, 1 ≤ m →
      ∀ N : Nat, 918001 * 2310 ^ (29498 * m) ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 8 2 N D y →
            358 * (m : Int) * sumR N (fun i => y [i]) ≤
              (301 * (m : Int) + 358) * (N : Int) * (D : Int)) := by
  constructor
  · intro N
    have hlow := rook_sa_lower_all_k_r 8 2 N (by decide)
    exact ⟨rookY 8 2, hlow⟩
  · intro m hm N hN D y h
    have hup := certified_folner_upper_limit 8 2 12 [2, 3, 5, 7, 11] false (by simp)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> omega)
      (by decide) 3612 4296 (by decide) templates_SA2_H8 14748 hvalid_SA2_H8 hchk_SA2_H8 m hm N
      (by
        rw [hE_SA2_H8]
        have hp : RookFolnerSA.listProd [2, 3, 5, 7, 11] = 2310 := rfl
        rw [hp]
        have hmax : max (12 + 1) (918000 + 1) = 918001 := rfl
        have hexp : 2 * (14748 + 1) * m = 29498 * m := by omega
        rw [hmax, hexp]
        exact hN) D y h
    apply scale_div_le_ext (g := 12) (by decide)
    have hL : (12 : Int) * (358 * (m : Int) * sumR N (fun i => y [i])) =
        (4296 : Int) * (m : Int) * sumR N (fun i => y [i]) := by
      have : (12 : Int) * 358 = 4296 := rfl
      rw [← Int.mul_assoc, ← Int.mul_assoc, this]
    have hR : (12 : Int) * ((301 * (m : Int) + 358) * (N : Int) * (D : Int)) =
        (3612 * (m : Int) + 4296) * (N : Int) * (D : Int) := by
      have h1 : (12 : Int) * (301 * (m : Int) + 358) = 3612 * (m : Int) + 4296 := by omega
      rw [← Int.mul_assoc, ← Int.mul_assoc, h1]
    rw [hL, hR]
    exact hup

/-! ## Section 3. Sharpened Round-3 3-AP Window `SA_3(H_3) ∈ [8/21, 188/487]` (87.3% Collapse) -/

def templates_SA3_H3_tight : List SATemplate := [
  { w := 14, a0 := 0, d0 := 1, I := [0, 3, 7], J := [] },
  { w := 14, a0 := 13, d0 := 1, I := [8, 12, 15], J := [] },
  { w := 28, a0 := 0, d0 := 1, I := [0, 3], J := [9] },
  { w := 28, a0 := 13, d0 := 1, I := [12, 15], J := [6] },
  { w := 136, a0 := 0, d0 := 1, I := [0], J := [4, 8] },
  { w := 136, a0 := 13, d0 := 1, I := [15], J := [7, 11] },
  { w := 36, a0 := 0, d0 := 1, I := [0], J := [4, 9] },
  { w := 36, a0 := 13, d0 := 1, I := [15], J := [6, 11] },
  { w := 44, a0 := 0, d0 := 1, I := [0, 6, 8], J := [] },
  { w := 44, a0 := 13, d0 := 1, I := [7, 9, 15], J := [] },
  { w := 702, a0 := 0, d0 := 1, I := [2], J := [3, 4] },
  { w := 702, a0 := 13, d0 := 1, I := [13], J := [11, 12] },
  { w := 28, a0 := 0, d0 := 1, I := [2, 8, 9], J := [] },
  { w := 28, a0 := 13, d0 := 1, I := [6, 7, 13], J := [] },
  { w := 8, a0 := 0, d0 := 1, I := [], J := [5, 7, 11] },
  { w := 8, a0 := 13, d0 := 1, I := [], J := [4, 8, 10] },
  { w := 72, a0 := 5, d0 := 1, I := [6], J := [0, 12] },
  { w := 72, a0 := 8, d0 := 1, I := [9], J := [3, 15] },
  { w := 14, a0 := 0, d0 := 2, I := [0, 6, 7], J := [] },
  { w := 14, a0 := 11, d0 := 2, I := [8, 9, 15], J := [] },
  { w := 28, a0 := 0, d0 := 2, I := [0, 6], J := [9] },
  { w := 28, a0 := 11, d0 := 2, I := [9, 15], J := [6] },
  { w := 8, a0 := 3, d0 := 2, I := [7], J := [0, 14] },
  { w := 8, a0 := 8, d0 := 2, I := [8], J := [1, 15] },
  { w := 29, a0 := 5, d0 := 2, I := [7], J := [0, 14] },
  { w := 29, a0 := 6, d0 := 2, I := [8], J := [1, 15] },
  { w := 14, a0 := 0, d0 := 3, I := [0, 2], J := [7] },
  { w := 14, a0 := 9, d0 := 3, I := [13, 15], J := [8] },
  { w := 44, a0 := 0, d0 := 3, I := [0, 2, 8], J := [] },
  { w := 44, a0 := 9, d0 := 3, I := [7, 13, 15], J := [] },
  { w := 144, a0 := 0, d0 := 3, I := [0, 2, 9], J := [] },
  { w := 144, a0 := 9, d0 := 3, I := [6, 13, 15], J := [] },
  { w := 64, a0 := 0, d0 := 3, I := [0, 4, 9], J := [] },
  { w := 64, a0 := 9, d0 := 3, I := [6, 11, 15], J := [] },
  { w := 8, a0 := 0, d0 := 3, I := [0, 4, 11], J := [] },
  { w := 8, a0 := 9, d0 := 3, I := [4, 11, 15], J := [] },
  { w := 8, a0 := 0, d0 := 3, I := [0, 4], J := [12] },
  { w := 8, a0 := 9, d0 := 3, I := [11, 15], J := [3] },
  { w := 8, a0 := 0, d0 := 3, I := [1, 3, 4], J := [] },
  { w := 8, a0 := 9, d0 := 3, I := [11, 12, 14], J := [] },
  { w := 8, a0 := 0, d0 := 3, I := [6], J := [1, 11] },
  { w := 8, a0 := 9, d0 := 3, I := [9], J := [4, 14] },
  { w := 72, a0 := 0, d0 := 3, I := [3, 4, 12], J := [] },
  { w := 72, a0 := 9, d0 := 3, I := [3, 11, 12], J := [] },
  { w := 8, a0 := 0, d0 := 3, I := [6], J := [10, 14] },
  { w := 8, a0 := 9, d0 := 3, I := [9], J := [1, 5] },
  { w := 64, a0 := 0, d0 := 3, I := [], J := [8, 9, 12] },
  { w := 64, a0 := 9, d0 := 3, I := [], J := [3, 6, 7] },
  { w := 60, a0 := 1, d0 := 3, I := [4], J := [0, 8] },
  { w := 60, a0 := 8, d0 := 3, I := [11], J := [7, 15] },
  { w := 18, a0 := 2, d0 := 3, I := [5], J := [0, 10] },
  { w := 18, a0 := 7, d0 := 3, I := [10], J := [5, 15] },
  { w := 44, a0 := 0, d0 := 4, I := [], J := [1, 3, 9] },
  { w := 44, a0 := 7, d0 := 4, I := [], J := [6, 12, 14] },
  { w := 42, a0 := 0, d0 := 5, I := [], J := [1, 7, 8] },
  { w := 42, a0 := 5, d0 := 5, I := [], J := [7, 8, 14] },
  { w := 14, a0 := 0, d0 := 5, I := [1, 7, 8], J := [] },
  { w := 14, a0 := 5, d0 := 5, I := [7, 8, 14], J := [] },
  { w := 88, a0 := 0, d0 := 5, I := [], J := [3, 9, 12] },
  { w := 88, a0 := 5, d0 := 5, I := [], J := [3, 6, 12] },
  { w := 8, a0 := 0, d0 := 5, I := [], J := [7, 8, 11] },
  { w := 8, a0 := 5, d0 := 5, I := [], J := [4, 7, 8] },
  { w := 28, a0 := 0, d0 := 6, I := [], J := [3, 5, 9] },
  { w := 28, a0 := 3, d0 := 6, I := [], J := [6, 10, 12] }
]

private theorem hvalid_SA3_H3_tight : validTemplatesBool 3 3 15 templates_SA3_H3_tight = true := by decide
private theorem hchk_SA3_H3_tight :
    checkAndCostPatterns [2, 3, 5, 7, 11] 3 1128 (-2922)
      (normalizeTerms true (expandTemplates 3 templates_SA3_H3_tight)) = some 12968 := by decide
private theorem hE_SA3_H3_tight : absSumCoeffs (expandTemplates 3 templates_SA3_H3_tight) * 15 = 1076100 := by decide

/-- **THEOREM 3 (SHARPENED ROUND-3 WINDOW `8/21 ≤ SA_3(H_3) ≤ 188/487 < 8/19 < 6/13`)**: -/
theorem sa3_H3_tight_window_188_over_487 :
    (∀ N : Nat, ∃ y, SARoundSymFeasible 3 3 N 21 y ∧
      sumR N (fun i => y [i]) = 8 * (N : Int)) ∧
    (∀ m : Nat, 1 ≤ m →
      ∀ N : Nat, 1076101 * 2310 ^ (25938 * m) ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 3 3 N D y →
            487 * (m : Int) * sumR N (fun i => y [i]) ≤
              (188 * (m : Int) + 487) * (N : Int) * (D : Int)) ∧
    (188 * 19 < 8 * 487 ∧ 188 * 13 < 6 * 487) := by
  refine ⟨?_, ?_, by decide⟩
  · intro N
    have hlow := rook_sa_lower_all_k_r 3 3 N (by decide)
    exact ⟨rookY 3 3, hlow⟩
  · intro m hm N hN D y h
    have hup := certified_folner_upper_limit 3 3 15 [2, 3, 5, 7, 11] true (fun _ => ⟨rfl, by decide⟩)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> omega)
      (by decide) 1128 2922 (by decide) templates_SA3_H3_tight 12968 hvalid_SA3_H3_tight hchk_SA3_H3_tight m hm N
      (by
        rw [hE_SA3_H3_tight]
        have hp : RookFolnerSA.listProd [2, 3, 5, 7, 11] = 2310 := rfl
        rw [hp]
        have hmax : max (15 + 1) (1076100 + 1) = 1076101 := rfl
        have hexp : 2 * (12968 + 1) * m = 25938 * m := by omega
        rw [hmax, hexp]
        exact hN) D y h
    apply scale_div_le_ext (g := 6) (by decide)
    have hL : (6 : Int) * (487 * (m : Int) * sumR N (fun i => y [i])) =
        (2922 : Int) * (m : Int) * sumR N (fun i => y [i]) := by
      have : (6 : Int) * 487 = 2922 := rfl
      rw [← Int.mul_assoc, ← Int.mul_assoc, this]
    have hR : (6 : Int) * ((188 * (m : Int) + 487) * (N : Int) * (D : Int)) =
        (1128 * (m : Int) + 2922) * (N : Int) * (D : Int) := by
      have h1 : (6 : Int) * (188 * (m : Int) + 487) = 1128 * (m : Int) + 2922 := by omega
      rw [← Int.mul_assoc, ← Int.mul_assoc, h1]
    rw [hL, hR]
    exact hup

/-! ## Section 4. First Strict Four-Level Asymptotic Separation `SA_4(H_3) ≤ 12432/33491 < 8/21 ≤ SA_3(H_3)` -/

def templates_SA4_H3 : List SATemplate := [
  { w := 4220, a0 := 0, d0 := 1, I := [0, 3, 7], J := [] },
  { w := 4220, a0 := 7, d0 := 1, I := [2, 6, 9], J := [] },
  { w := 48790, a0 := 0, d0 := 1, I := [2], J := [3, 4] },
  { w := 48790, a0 := 7, d0 := 1, I := [7], J := [5, 6] },
  { w := 106, a0 := 0, d0 := 1, I := [2, 6, 9], J := [] },
  { w := 106, a0 := 7, d0 := 1, I := [0, 3, 7], J := [] },
  { w := 2064, a0 := 0, d0 := 1, I := [0, 3], J := [4, 5] },
  { w := 2064, a0 := 7, d0 := 1, I := [6, 9], J := [4, 5] },
  { w := 2698, a0 := 0, d0 := 1, I := [0, 3], J := [4, 9] },
  { w := 2698, a0 := 7, d0 := 1, I := [6, 9], J := [0, 5] },
  { w := 18658, a0 := 0, d0 := 1, I := [0, 3, 5], J := [9] },
  { w := 18658, a0 := 7, d0 := 1, I := [4, 6, 9], J := [0] },
  { w := 13614, a0 := 0, d0 := 1, I := [0, 3, 7], J := [9] },
  { w := 13614, a0 := 7, d0 := 1, I := [2, 6, 9], J := [0] },
  { w := 4026, a0 := 0, d0 := 1, I := [0], J := [4, 5, 8] },
  { w := 4026, a0 := 7, d0 := 1, I := [9], J := [1, 4, 5] },
  { w := 11962, a0 := 0, d0 := 1, I := [0, 6, 7], J := [4] },
  { w := 11962, a0 := 7, d0 := 1, I := [2, 3, 9], J := [5] },
  { w := 11932, a0 := 0, d0 := 1, I := [0], J := [4, 7, 9] },
  { w := 11932, a0 := 7, d0 := 1, I := [9], J := [0, 2, 5] },
  { w := 4762, a0 := 0, d0 := 1, I := [0, 7, 9], J := [4] },
  { w := 4762, a0 := 7, d0 := 1, I := [0, 2, 9], J := [5] },
  { w := 1152, a0 := 0, d0 := 1, I := [0, 7, 9], J := [6] },
  { w := 1152, a0 := 7, d0 := 1, I := [0, 2, 9], J := [3] },
  { w := 5878, a0 := 0, d0 := 1, I := [0, 6, 8], J := [9] },
  { w := 5878, a0 := 7, d0 := 1, I := [1, 3, 9], J := [0] },
  { w := 11268, a0 := 0, d0 := 1, I := [1, 6, 8, 9], J := [] },
  { w := 11268, a0 := 7, d0 := 1, I := [0, 1, 3, 8], J := [] },
  { w := 24358, a0 := 0, d0 := 1, I := [2], J := [3, 4, 6] },
  { w := 24358, a0 := 7, d0 := 1, I := [7], J := [3, 5, 6] },
  { w := 15888, a0 := 0, d0 := 1, I := [2], J := [3, 4, 7] },
  { w := 15888, a0 := 7, d0 := 1, I := [7], J := [2, 5, 6] },
  { w := 4162, a0 := 0, d0 := 1, I := [2, 8], J := [3, 4] },
  { w := 4162, a0 := 7, d0 := 1, I := [1, 7], J := [5, 6] },
  { w := 25064, a0 := 0, d0 := 1, I := [2], J := [3, 4, 9] },
  { w := 25064, a0 := 7, d0 := 1, I := [7], J := [0, 5, 6] },
  { w := 4102, a0 := 0, d0 := 1, I := [2, 6], J := [3, 5] },
  { w := 4102, a0 := 7, d0 := 1, I := [3, 7], J := [4, 6] },
  { w := 3086, a0 := 0, d0 := 1, I := [2, 6], J := [3, 7] },
  { w := 3086, a0 := 7, d0 := 1, I := [3, 7], J := [2, 6] },
  { w := 2986, a0 := 0, d0 := 1, I := [2, 6, 8], J := [3] },
  { w := 2986, a0 := 7, d0 := 1, I := [1, 3, 7], J := [6] },
  { w := 11962, a0 := 0, d0 := 1, I := [2, 3, 8, 9], J := [] },
  { w := 11962, a0 := 7, d0 := 1, I := [0, 1, 6, 7], J := [] },
  { w := 7882, a0 := 0, d0 := 1, I := [2, 5, 7], J := [4] },
  { w := 7882, a0 := 7, d0 := 1, I := [2, 4, 7], J := [5] },
  { w := 2428, a0 := 0, d0 := 1, I := [2, 9], J := [4, 7] },
  { w := 2428, a0 := 7, d0 := 1, I := [0, 7], J := [2, 5] },
  { w := 5390, a0 := 0, d0 := 1, I := [2, 8, 9], J := [4] },
  { w := 5390, a0 := 7, d0 := 1, I := [0, 1, 7], J := [5] },
  { w := 6457, a0 := 0, d0 := 1, I := [2, 5, 6, 9], J := [] },
  { w := 6457, a0 := 7, d0 := 1, I := [0, 3, 4, 7], J := [] },
  { w := 1940, a0 := 0, d0 := 1, I := [2, 6, 7, 9], J := [] },
  { w := 1940, a0 := 7, d0 := 1, I := [0, 2, 3, 7], J := [] },
  { w := 1258, a0 := 0, d0 := 1, I := [2, 6, 9], J := [8] },
  { w := 1258, a0 := 7, d0 := 1, I := [0, 3, 7], J := [1] },
  { w := 7418, a0 := 0, d0 := 1, I := [6, 8], J := [3, 9] },
  { w := 7418, a0 := 7, d0 := 1, I := [1, 3], J := [0, 6] },
  { w := 6154, a0 := 0, d0 := 1, I := [4, 5], J := [7, 9] },
  { w := 6154, a0 := 7, d0 := 1, I := [4, 5], J := [0, 2] },
  { w := 1152, a0 := 0, d0 := 1, I := [], J := [6, 7, 8, 9] },
  { w := 1152, a0 := 7, d0 := 1, I := [], J := [0, 1, 2, 3] },
  { w := 20750, a0 := 1, d0 := 1, I := [0, 1, 7, 9], J := [] },
  { w := 20750, a0 := 6, d0 := 1, I := [0, 2, 8, 9], J := [] },
  { w := 8188, a0 := 1, d0 := 1, I := [0, 1, 9], J := [8] },
  { w := 8188, a0 := 6, d0 := 1, I := [0, 8, 9], J := [1] },
  { w := 336, a0 := 1, d0 := 1, I := [0, 2, 5, 9], J := [] },
  { w := 336, a0 := 6, d0 := 1, I := [0, 4, 7, 9], J := [] },
  { w := 5496, a0 := 1, d0 := 1, I := [0, 7, 9], J := [6] },
  { w := 5496, a0 := 6, d0 := 1, I := [0, 2, 9], J := [3] },
  { w := 2592, a0 := 1, d0 := 1, I := [], J := [0, 7, 8, 9] },
  { w := 2592, a0 := 6, d0 := 1, I := [], J := [0, 1, 2, 9] },
  { w := 2798, a0 := 2, d0 := 1, I := [], J := [0, 1, 8, 9] },
  { w := 2798, a0 := 5, d0 := 1, I := [], J := [0, 1, 8, 9] },
  { w := 3286, a0 := 2, d0 := 1, I := [2], J := [0, 6, 9] },
  { w := 3286, a0 := 5, d0 := 1, I := [7], J := [0, 3, 9] },
  { w := 1940, a0 := 2, d0 := 1, I := [2, 7, 8], J := [0] },
  { w := 1940, a0 := 5, d0 := 1, I := [1, 2, 7], J := [9] },
  { w := 5314, a0 := 2, d0 := 1, I := [0, 3, 8], J := [9] },
  { w := 5314, a0 := 5, d0 := 1, I := [1, 6, 9], J := [0] },
  { w := 3162, a0 := 2, d0 := 1, I := [4], J := [0, 7, 8] },
  { w := 3162, a0 := 5, d0 := 1, I := [5], J := [1, 2, 9] },
  { w := 1964, a0 := 2, d0 := 1, I := [4], J := [0, 7, 9] },
  { w := 1964, a0 := 5, d0 := 1, I := [5], J := [0, 2, 9] },
  { w := 1070, a0 := 2, d0 := 1, I := [4], J := [0, 8, 9] },
  { w := 1070, a0 := 5, d0 := 1, I := [5], J := [0, 1, 9] },
  { w := 18322, a0 := 2, d0 := 1, I := [], J := [0, 6, 7, 9] },
  { w := 18322, a0 := 5, d0 := 1, I := [], J := [0, 2, 3, 9] },
  { w := 10983, a0 := 3, d0 := 1, I := [2, 6, 9], J := [0] },
  { w := 10983, a0 := 4, d0 := 1, I := [0, 3, 7], J := [9] },
  { w := 6490, a0 := 3, d0 := 1, I := [3, 9], J := [0, 7] },
  { w := 6490, a0 := 4, d0 := 1, I := [0, 6], J := [2, 9] },
  { w := 76, a0 := 3, d0 := 1, I := [3, 8, 9], J := [0] },
  { w := 76, a0 := 4, d0 := 1, I := [0, 1, 6], J := [9] },
  { w := 6154, a0 := 3, d0 := 1, I := [0, 4, 9], J := [6] },
  { w := 6154, a0 := 4, d0 := 1, I := [0, 5, 9], J := [3] },
  { w := 76, a0 := 3, d0 := 1, I := [0, 5, 8, 9], J := [] },
  { w := 76, a0 := 4, d0 := 1, I := [0, 1, 4, 9], J := [] }
]

private theorem hvalid_SA4_H3 : validTemplatesBool 3 4 9 templates_SA4_H3 = true := by decide
private theorem hchk_SA4_H3 :
    checkAndCostPatterns [2, 3, 5, 7] 4 99456 (-267928)
      (normalizeTerms true (expandTemplates 3 templates_SA4_H3)) = some 1586864 := by decide
private theorem hE_SA4_H3 : absSumCoeffs (expandTemplates 3 templates_SA4_H3) * 9 = 157850370 := by decide

/-- **THEOREM 4 (FIRST STRICT ROUND-4 VS ROUND-3 SEPARATION ON 3-APs)**:
    `10/31 ≤ liminf SA_4(H_3(N))/N ≤ limsup SA_4(H_3(N))/N ≤ 12432/33491 < 8/21 ≤ liminf SA_3(H_3(N))/N`! -/
theorem sa4_H3_strict_separation_from_sa3 :
    (∀ N : Nat, ∃ y, SARoundSymFeasible 3 4 N 31 y ∧
      sumR N (fun i => y [i]) = 10 * (N : Int)) ∧
    (∀ m : Nat, 1 ≤ m →
      ∀ N : Nat, 157850371 * 210 ^ (3173730 * m) ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 3 4 N D y →
            33491 * (m : Int) * sumR N (fun i => y [i]) ≤
              (12432 * (m : Int) + 33491) * (N : Int) * (D : Int)) ∧
    (12432 * 21 < 8 * 33491) := by
  refine ⟨?_, ?_, by decide⟩
  · intro N
    have hlow := rook_sa_lower_all_k_r 3 4 N (by decide)
    exact ⟨rookY 3 4, hlow⟩
  · intro m hm N hN D y h
    have hup := certified_folner_upper_limit 3 4 9 [2, 3, 5, 7] true (fun _ => ⟨rfl, by decide⟩)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> omega)
      (by decide) 99456 267928 (by decide) templates_SA4_H3 1586864 hvalid_SA4_H3 hchk_SA4_H3 m hm N
      (by
        rw [hE_SA4_H3]
        have hp : RookFolnerSA.listProd [2, 3, 5, 7] = 210 := rfl
        rw [hp]
        have hmax : max (9 + 1) (157850370 + 1) = 157850371 := rfl
        have hexp : 2 * (1586864 + 1) * m = 3173730 * m := by omega
        rw [hmax, hexp]
        exact hN) D y h
    apply scale_div_le_ext (g := 8) (by decide)
    have hL : (8 : Int) * (33491 * (m : Int) * sumR N (fun i => y [i])) =
        (267928 : Int) * (m : Int) * sumR N (fun i => y [i]) := by
      have : (8 : Int) * 33491 = 267928 := rfl
      rw [← Int.mul_assoc, ← Int.mul_assoc, this]
    have hR : (8 : Int) * ((12432 * (m : Int) + 33491) * (N : Int) * (D : Int)) =
        (99456 * (m : Int) + 267928) * (N : Int) * (D : Int) := by
      have h1 : (8 : Int) * (12432 * (m : Int) + 33491) = 99456 * (m : Int) + 267928 := by omega
      rw [← Int.mul_assoc, ← Int.mul_assoc, h1]
    rw [hL, hR]
    exact hup

/-- **UNIFIED FOUR-LEVEL STRICT ASYMPTOTIC CHAIN ON `H_3(N)`**:
    `10/31 ≤ SA_4(H_3) ≤ 12432/33491 < 8/21 ≤ SA_3(H_3) ≤ 188/487 < 6/13 = SA_2(H_3) < 4/7 = SA_1(H_3)`. -/
theorem sa_four_level_strict_chain_H3 :
    (10 * 33491 < 12432 * 31) ∧
    (12432 * 21 < 8 * 33491) ∧
    (8 * 487 < 188 * 21) ∧
    (188 * 13 < 6 * 487) ∧
    (6 * 7 < 4 * 13) := by
  decide

/-- Negative tamper control: reducing the certified `SA_2(H_6)` budget `c0` by `1` (`420 → 419`)
    is rejected (`none`) by `checkAndCostPatterns`! -/
theorem tamper_SA2_H6_rejected :
    checkAndCostPatterns [2, 3, 5, 7] 2 419 (-544)
      (normalizeTerms false (expandTemplates 6 templates_SA2_H6)) = none := by
  decide

end RookFolnerFourLevel
