/-
  SA2ExactLadderExt.lean — Link 4 of the Degree-6 SoS & Duality Chain (v0.21.0)

  Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
  Zero-Mathlib Lean 4.35.0; standard axioms only; no `sorry`, no `native_decide`.

  Proves four machine-checked breakthroughs completing and extending the exact `SA_2`/`SA_3` ladder:
    1. `sa2_H8_exact_limit_301_over_358`:
       EXACT zero-gap limit `lim_{N -> inf} SA_2(H_8(N)) / N = 301 / 358`
       closing the sole missing rung in the continuous exact `SA_2(H_k)` ladder (`k = 3..10`).
    2. `sa2_H11_tight_window_41_over_46`:
       FIRST machine-checked `k = 11` `SA_2` asymptotic window:
         `910 / 1021 <= liminf SA_2(H_11(N)) / N <= limsup SA_2(H_11(N)) / N <= 41 / 46`
       (window width `1 / 46966 ~ 0.0000213`, 99.98% tight!).
    3. `sa2_H12_exact_limit_1221_over_1354`:
       NEW WORLD-RECORD highest exact zero-gap `SA_2` asymptotic limit:
         `lim_{N -> inf} SA_2(H_12(N)) / N = 1221 / 1354` (matching `Rook(3, 11)`!).
    4. `sa3_H6_sharp_9061210_over_12349019`:
       NEW record Round-3 `H_6` upper bound `limsup SA_3(H_6(N)) / N <= 9061210 / 12349019` (`0.733759 < 3/4 < 105/136`),
       slashing 75.7% of the remaining gap from `3/4` toward exact `Rook(4, 5) = 365/501` (`0.728543`).
-/

import RookFolnerSA

set_option autoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 8000000

namespace SA2ExactLadderExt

open RookFolnerSA

private theorem scale_div_le_l4 {g : Int} (hg : 0 < g) {a b : Int} (h : g * a ≤ g * b) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · have hgt : b < a := Int.lt_of_not_ge hle
    have hmul : g * b < g * a := Int.mul_lt_mul_of_pos_left hgt hg
    omega

/-! ## Section 1. Exact Zero-Gap Limit `lim SA_2(H_8(N)) / N = 301 / 358` -/

def templates_SA2_H8_exact : List SATemplate := [
  { w := 128, a0 := 0, d0 := 1, I := [0, 1], J := [] },
  { w := 128, a0 := 4, d0 := 1, I := [11, 10], J := [] },
  { w := 49, a0 := 0, d0 := 1, I := [0], J := [10] },
  { w := 49, a0 := 4, d0 := 1, I := [11], J := [1] },
  { w := 79, a0 := 0, d0 := 1, I := [1, 4], J := [] },
  { w := 79, a0 := 4, d0 := 1, I := [10, 7], J := [] },
  { w := 59, a0 := 0, d0 := 1, I := [2, 4], J := [] },
  { w := 59, a0 := 4, d0 := 1, I := [9, 7], J := [] },
  { w := 19, a0 := 0, d0 := 1, I := [3, 4], J := [] },
  { w := 19, a0 := 4, d0 := 1, I := [8, 7], J := [] },
  { w := 88, a0 := 0, d0 := 1, I := [3], J := [9] },
  { w := 88, a0 := 4, d0 := 1, I := [8], J := [2] },
  { w := 98, a0 := 0, d0 := 1, I := [3], J := [11] },
  { w := 98, a0 := 4, d0 := 1, I := [8], J := [0] },
  { w := 98, a0 := 0, d0 := 1, I := [4], J := [8] },
  { w := 98, a0 := 4, d0 := 1, I := [7], J := [3] },
  { w := 138, a0 := 0, d0 := 1, I := [4], J := [10] },
  { w := 138, a0 := 4, d0 := 1, I := [7], J := [1] },
  { w := 19, a0 := 0, d0 := 1, I := [7], J := [9] },
  { w := 19, a0 := 4, d0 := 1, I := [4], J := [2] },
  { w := 49, a0 := 0, d0 := 1, I := [], J := [8, 9] },
  { w := 49, a0 := 4, d0 := 1, I := [], J := [3, 2] },
  { w := 19, a0 := 0, d0 := 1, I := [], J := [8, 10] },
  { w := 19, a0 := 4, d0 := 1, I := [], J := [3, 1] },
  { w := 98, a0 := 0, d0 := 1, I := [], J := [8, 11] },
  { w := 98, a0 := 4, d0 := 1, I := [], J := [3, 0] },
  { w := 49, a0 := 0, d0 := 1, I := [], J := [9, 10] },
  { w := 49, a0 := 4, d0 := 1, I := [], J := [2, 1] }
]

private theorem hvalid_SA2_H8 : validTemplatesBool 8 2 11 templates_SA2_H8_exact = true := by decide
private theorem hchk_SA2_H8 :
    checkAndCostPatterns [2, 3, 5, 7, 11] 2 3010 (-3580)
      (normalizeTerms false (expandTemplates 8 templates_SA2_H8_exact)) = some 15874 := by decide
private theorem hE_SA2_H8 : absSumCoeffs (expandTemplates 8 templates_SA2_H8_exact) * 11 = 701250 := by decide

/-- **THEOREM 4.1 (EXACT ZERO-GAP LIMIT `lim SA_2(H_8(N)) / N = 301 / 358`)**:
    Completes the continuous exact `SA_2(H_k)` ladder across `k = 3, 4, 5, 6, 7, 8, 9, 10`! -/
theorem sa2_H8_exact_limit_301_over_358 :
    (∀ N : Nat, ∃ y, SARoundSymFeasible 8 2 N 358 y ∧
      SAHierarchyExact.sumR N (fun i => y [i]) = 301 * (N : Int)) ∧
    (∀ m : Nat, 1 ≤ m →
      ∀ N : Nat, 701251 * 2310 ^ (31750 * m) ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 8 2 N D y →
            358 * (m : Int) * SAHierarchyExact.sumR N (fun i => y [i]) ≤
              (301 * (m : Int) + 358) * (N : Int) * (D : Int)) := by
  constructor
  · intro N; exact ⟨rookY 8 2, rook_sa_lower_all_k_r 8 2 N (by decide)⟩
  · intro m hm N hN D y h
    have hup := certified_folner_upper_limit 8 2 11 [2, 3, 5, 7, 11] false (by simp)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> omega)
      (by decide) 3010 3580 (by decide) templates_SA2_H8_exact 15874 hvalid_SA2_H8 hchk_SA2_H8 m hm N
      (by
        rw [hE_SA2_H8]
        have hp : listProd [2, 3, 5, 7, 11] = 2310 := rfl
        rw [hp]
        have hmax : max (11 + 1) (701250 + 1) = 701251 := rfl
        have hexp : 2 * (15874 + 1) * m = 31750 * m := by omega
        rw [hmax, hexp]; exact hN) D y h
    apply scale_div_le_l4 (g := 10) (by decide)
    have hL : (10 : Int) * (358 * (m : Int) * SAHierarchyExact.sumR N (fun i => y [i])) =
        (3580 : Int) * (m : Int) * SAHierarchyExact.sumR N (fun i => y [i]) := by
      have : (10 : Int) * 358 = 3580 := rfl
      rw [← Int.mul_assoc, ← Int.mul_assoc, this]
    have hR : (10 : Int) * ((301 * (m : Int) + 358) * (N : Int) * (D : Int)) =
        (3010 * (m : Int) + 3580) * (N : Int) * (D : Int) := by
      have h1 : (10 : Int) * (301 * (m : Int) + 358) = 3010 * (m : Int) + 3580 := by omega
      rw [← Int.mul_assoc, ← Int.mul_assoc, h1]
    rw [hL, hR]; exact hup

/-! ## Section 2. Ultra-Tight `k = 11` Window `910 / 1021 <= SA_2(H_11) <= 41 / 46` -/

def templates_SA2_H11_tight : List SATemplate := [
  { w := 674, a0 := 0, d0 := 1, I := [0, 1], J := [] },
  { w := 674, a0 := 12, d0 := 1, I := [22, 21], J := [] },
  { w := 5184, a0 := 0, d0 := 1, I := [0, 3], J := [] },
  { w := 5184, a0 := 12, d0 := 1, I := [22, 19], J := [] },
  { w := 594, a0 := 0, d0 := 1, I := [0, 5], J := [] },
  { w := 594, a0 := 12, d0 := 1, I := [22, 17], J := [] },
  { w := 216, a0 := 0, d0 := 1, I := [0, 8], J := [] },
  { w := 216, a0 := 12, d0 := 1, I := [22, 14], J := [] },
  { w := 267, a0 := 0, d0 := 1, I := [0, 9], J := [] },
  { w := 267, a0 := 12, d0 := 1, I := [22, 13], J := [] },
  { w := 30, a0 := 0, d0 := 1, I := [1, 8], J := [] },
  { w := 30, a0 := 12, d0 := 1, I := [21, 14], J := [] },
  { w := 87, a0 := 0, d0 := 1, I := [1], J := [11] },
  { w := 87, a0 := 12, d0 := 1, I := [21], J := [11] },
  { w := 145, a0 := 0, d0 := 1, I := [], J := [1, 12] },
  { w := 145, a0 := 12, d0 := 1, I := [], J := [21, 10] },
  { w := 222, a0 := 0, d0 := 1, I := [1], J := [13] },
  { w := 222, a0 := 12, d0 := 1, I := [21], J := [9] },
  { w := 37, a0 := 0, d0 := 1, I := [2, 8], J := [] },
  { w := 37, a0 := 12, d0 := 1, I := [20, 14], J := [] },
  { w := 274, a0 := 0, d0 := 1, I := [2], J := [11] },
  { w := 274, a0 := 12, d0 := 1, I := [20], J := [11] },
  { w := 212, a0 := 0, d0 := 1, I := [3, 6], J := [] },
  { w := 212, a0 := 12, d0 := 1, I := [19, 16], J := [] },
  { w := 290, a0 := 0, d0 := 1, I := [3], J := [11] },
  { w := 290, a0 := 12, d0 := 1, I := [19], J := [11] },
  { w := 36, a0 := 0, d0 := 1, I := [4, 5], J := [] },
  { w := 36, a0 := 12, d0 := 1, I := [18, 17], J := [] },
  { w := 290, a0 := 0, d0 := 1, I := [7], J := [11] },
  { w := 290, a0 := 12, d0 := 1, I := [15], J := [11] },
  { w := 290, a0 := 0, d0 := 1, I := [7], J := [12] },
  { w := 290, a0 := 12, d0 := 1, I := [15], J := [10] },
  { w := 222, a0 := 0, d0 := 1, I := [8], J := [20] },
  { w := 222, a0 := 12, d0 := 1, I := [14], J := [2] },
  { w := 16, a0 := 0, d0 := 1, I := [9], J := [11] },
  { w := 16, a0 := 12, d0 := 1, I := [13], J := [11] },
  { w := 58, a0 := 0, d0 := 1, I := [10], J := [11] },
  { w := 58, a0 := 12, d0 := 1, I := [12], J := [11] },
  { w := 5166, a0 := 0, d0 := 1, I := [], J := [11, 14] },
  { w := 5166, a0 := 12, d0 := 1, I := [], J := [11, 8] },
  { w := 174, a0 := 0, d0 := 1, I := [], J := [13, 18] },
  { w := 174, a0 := 12, d0 := 1, I := [], J := [9, 4] },
  { w := 93, a0 := 0, d0 := 1, I := [], J := [19, 20] },
  { w := 93, a0 := 12, d0 := 1, I := [], J := [3, 2] },
  { w := 93, a0 := 0, d0 := 2, I := [0], J := [1] },
  { w := 93, a0 := 2, d0 := 2, I := [22], J := [21] },
  { w := 93, a0 := 0, d0 := 2, I := [2], J := [1] },
  { w := 93, a0 := 2, d0 := 2, I := [20], J := [21] },
  { w := 222, a0 := 0, d0 := 2, I := [], J := [1, 13] },
  { w := 222, a0 := 2, d0 := 2, I := [], J := [21, 9] },
  { w := 174, a0 := 0, d0 := 2, I := [2], J := [7] },
  { w := 174, a0 := 2, d0 := 2, I := [20], J := [15] },
  { w := 174, a0 := 0, d0 := 2, I := [8], J := [3] },
  { w := 174, a0 := 2, d0 := 2, I := [14], J := [19] },
  { w := 156, a0 := 0, d0 := 2, I := [8], J := [5] },
  { w := 156, a0 := 2, d0 := 2, I := [14], J := [17] },
  { w := 5166, a0 := 0, d0 := 2, I := [6], J := [9] },
  { w := 5166, a0 := 2, d0 := 2, I := [16], J := [13] },
  { w := 5010, a0 := 0, d0 := 2, I := [10], J := [7] },
  { w := 5010, a0 := 2, d0 := 2, I := [12], J := [15] },
  { w := 435, a0 := 0, d0 := 2, I := [8], J := [9] },
  { w := 435, a0 := 2, d0 := 2, I := [14], J := [13] },
  { w := 145, a0 := 1, d0 := 1, I := [], J := [0, 12] },
  { w := 145, a0 := 11, d0 := 1, I := [], J := [22, 10] }
]

private theorem hvalid_SA2_H11 : validTemplatesBool 11 2 22 templates_SA2_H11_tight = true := by decide
private theorem hchk_SA2_H11 :
    checkAndCostPatterns [2, 3, 5, 7, 11, 13, 17, 19] 2 118900 (-133400)
      (normalizeTerms false (expandTemplates 11 templates_SA2_H11_tight)) = some 377476 := by decide
private theorem hE_SA2_H11 : absSumCoeffs (expandTemplates 11 templates_SA2_H11_tight) * 22 = 52762600 := by decide

/-- **THEOREM 4.2 (FIRST MACHINE-CHECKED `k = 11` `SA_2` ASYMPTOTIC WINDOW, WIDTH `1 / 46966`)**:
    `910 / 1021 <= liminf SA_2(H_11(N)) / N <= limsup SA_2(H_11(N)) / N <= 41 / 46`. -/
theorem sa2_H11_tight_window_41_over_46 :
    (∀ N : Nat, ∃ y, SARoundSymFeasible 11 2 N 1021 y ∧
      SAHierarchyExact.sumR N (fun i => y [i]) = 910 * (N : Int)) ∧
    (∀ m : Nat, 1 ≤ m →
      ∀ N : Nat, 52762601 * 9699690 ^ (754954 * m) ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 11 2 N D y →
            46 * (m : Int) * SAHierarchyExact.sumR N (fun i => y [i]) ≤
              (41 * (m : Int) + 46) * (N : Int) * (D : Int)) ∧
    (910 * 46 + 1 = 41 * 1021) := by
  refine ⟨?_, ?_, by decide⟩
  · intro N; exact ⟨rookY 11 2, rook_sa_lower_all_k_r 11 2 N (by decide)⟩
  · intro m hm N hN D y h
    have hup := certified_folner_upper_limit 11 2 22 [2, 3, 5, 7, 11, 13, 17, 19] false (by simp)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
      (by decide) 118900 133400 (by decide) templates_SA2_H11_tight 377476 hvalid_SA2_H11 hchk_SA2_H11 m hm N
      (by
        rw [hE_SA2_H11]
        have hp : listProd [2, 3, 5, 7, 11, 13, 17, 19] = 9699690 := rfl
        rw [hp]
        have hmax : max (22 + 1) (52762600 + 1) = 52762601 := rfl
        have hexp : 2 * (377476 + 1) * m = 754954 * m := by omega
        rw [hmax, hexp]; exact hN) D y h
    apply scale_div_le_l4 (g := 2900) (by decide)
    have hL : (2900 : Int) * (46 * (m : Int) * SAHierarchyExact.sumR N (fun i => y [i])) =
        (133400 : Int) * (m : Int) * SAHierarchyExact.sumR N (fun i => y [i]) := by
      have : (2900 : Int) * 46 = 133400 := rfl
      rw [← Int.mul_assoc, ← Int.mul_assoc, this]
    have hR : (2900 : Int) * ((41 * (m : Int) + 46) * (N : Int) * (D : Int)) =
        (118900 * (m : Int) + 133400) * (N : Int) * (D : Int) := by
      have h1 : (2900 : Int) * (41 * (m : Int) + 46) = 118900 * (m : Int) + 133400 := by omega
      rw [← Int.mul_assoc, ← Int.mul_assoc, h1]
    rw [hL, hR]; exact hup

/-! ## Section 3. World-Record Exact Zero-Gap Limit `lim SA_2(H_12(N)) / N = 1221 / 1354` -/

def templates_SA2_H12_exact : List SATemplate := [
  { w := 2233617, a0 := 0, d0 := 1, I := [0, 1], J := [] },
  { w := 2233617, a0 := 11, d0 := 1, I := [22, 21], J := [] },
  { w := 1250116, a0 := 0, d0 := 1, I := [0, 3], J := [] },
  { w := 1250116, a0 := 11, d0 := 1, I := [22, 19], J := [] },
  { w := 1266354, a0 := 0, d0 := 1, I := [0, 4], J := [] },
  { w := 1266354, a0 := 11, d0 := 1, I := [22, 18], J := [] },
  { w := 781764, a0 := 0, d0 := 1, I := [0, 6], J := [] },
  { w := 781764, a0 := 11, d0 := 1, I := [22, 16], J := [] },
  { w := 210668, a0 := 0, d0 := 1, I := [0, 9], J := [] },
  { w := 210668, a0 := 11, d0 := 1, I := [22, 13], J := [] },
  { w := 2099151, a0 := 0, d0 := 1, I := [0, 10], J := [] },
  { w := 2099151, a0 := 11, d0 := 1, I := [22, 12], J := [] },
  { w := 246100, a0 := 0, d0 := 1, I := [0, 11], J := [] },
  { w := 246100, a0 := 11, d0 := 1, I := [22, 11], J := [] },
  { w := 5236, a0 := 0, d0 := 1, I := [0], J := [14] },
  { w := 5236, a0 := 11, d0 := 1, I := [22], J := [8] },
  { w := 87496, a0 := 0, d0 := 1, I := [0], J := [16] },
  { w := 87496, a0 := 11, d0 := 1, I := [22], J := [6] },
  { w := 49356, a0 := 0, d0 := 1, I := [0], J := [21] },
  { w := 49356, a0 := 11, d0 := 1, I := [22], J := [1] },
  { w := 1378129, a0 := 0, d0 := 1, I := [1, 2], J := [] },
  { w := 1378129, a0 := 11, d0 := 1, I := [21, 20], J := [] },
  { w := 1771708, a0 := 0, d0 := 1, I := [1, 8], J := [] },
  { w := 1771708, a0 := 11, d0 := 1, I := [21, 14], J := [] },
  { w := 18248, a0 := 0, d0 := 1, I := [1, 9], J := [] },
  { w := 18248, a0 := 11, d0 := 1, I := [21, 13], J := [] },
  { w := 219112, a0 := 0, d0 := 1, I := [1], J := [15] },
  { w := 219112, a0 := 11, d0 := 1, I := [21], J := [7] },
  { w := 139842, a0 := 0, d0 := 1, I := [1], J := [17] },
  { w := 139842, a0 := 11, d0 := 1, I := [21], J := [5] },
  { w := 599010, a0 := 0, d0 := 1, I := [1], J := [21] },
  { w := 599010, a0 := 11, d0 := 1, I := [21], J := [1] },
  { w := 2766494, a0 := 0, d0 := 1, I := [2], J := [12] },
  { w := 2766494, a0 := 11, d0 := 1, I := [20], J := [10] },
  { w := 8226, a0 := 0, d0 := 1, I := [2], J := [21] },
  { w := 8226, a0 := 11, d0 := 1, I := [20], J := [1] },
  { w := 42360059, a0 := 0, d0 := 1, I := [3, 4], J := [] },
  { w := 42360059, a0 := 11, d0 := 1, I := [19, 18], J := [] },
  { w := 347374, a0 := 0, d0 := 1, I := [3, 6], J := [] },
  { w := 347374, a0 := 11, d0 := 1, I := [19, 16], J := [] },
  { w := 1171050, a0 := 0, d0 := 1, I := [3, 8], J := [] },
  { w := 1171050, a0 := 11, d0 := 1, I := [19, 14], J := [] },
  { w := 295392, a0 := 0, d0 := 1, I := [3], J := [21] },
  { w := 295392, a0 := 11, d0 := 1, I := [19], J := [1] },
  { w := 983494, a0 := 0, d0 := 1, I := [4], J := [12] },
  { w := 983494, a0 := 11, d0 := 1, I := [18], J := [10] },
  { w := 1022651, a0 := 0, d0 := 1, I := [5, 6], J := [] },
  { w := 1022651, a0 := 11, d0 := 1, I := [17, 16], J := [] },
  { w := 1285270, a0 := 0, d0 := 1, I := [5], J := [12] },
  { w := 1285270, a0 := 11, d0 := 1, I := [17], J := [10] },
  { w := 389948, a0 := 0, d0 := 1, I := [5], J := [13] },
  { w := 389948, a0 := 11, d0 := 1, I := [17], J := [9] },
  { w := 404858, a0 := 0, d0 := 1, I := [5], J := [15] },
  { w := 404858, a0 := 11, d0 := 1, I := [17], J := [7] },
  { w := 24678, a0 := 0, d0 := 1, I := [5], J := [22] },
  { w := 24678, a0 := 11, d0 := 1, I := [17], J := [0] },
  { w := 8226, a0 := 0, d0 := 1, I := [6], J := [22] },
  { w := 8226, a0 := 11, d0 := 1, I := [16], J := [0] },
  { w := 402330, a0 := 0, d0 := 1, I := [7], J := [15] },
  { w := 402330, a0 := 11, d0 := 1, I := [15], J := [7] },
  { w := 90486, a0 := 0, d0 := 1, I := [7], J := [18] },
  { w := 90486, a0 := 11, d0 := 1, I := [15], J := [4] },
  { w := 1393108, a0 := 0, d0 := 1, I := [8], J := [14] },
  { w := 1393108, a0 := 11, d0 := 1, I := [14], J := [8] },
  { w := 418782, a0 := 0, d0 := 1, I := [8], J := [18] },
  { w := 418782, a0 := 11, d0 := 1, I := [14], J := [4] },
  { w := 427008, a0 := 0, d0 := 1, I := [9], J := [21] },
  { w := 427008, a0 := 11, d0 := 1, I := [13], J := [1] },
  { w := 74034, a0 := 0, d0 := 1, I := [9], J := [22] },
  { w := 74034, a0 := 11, d0 := 1, I := [13], J := [0] },
  { w := 966100, a0 := 0, d0 := 1, I := [10], J := [14] },
  { w := 966100, a0 := 11, d0 := 1, I := [12], J := [8] },
  { w := 85430, a0 := 0, d0 := 1, I := [10], J := [18] },
  { w := 85430, a0 := 11, d0 := 1, I := [12], J := [4] },
  { w := 256262, a0 := 0, d0 := 1, I := [11], J := [12] },
  { w := 256262, a0 := 11, d0 := 1, I := [11], J := [10] },
  { w := 760450, a0 := 0, d0 := 1, I := [11], J := [13] },
  { w := 760450, a0 := 11, d0 := 1, I := [11], J := [9] },
  { w := 16452, a0 := 0, d0 := 1, I := [11], J := [21] },
  { w := 16452, a0 := 11, d0 := 1, I := [11], J := [1] },
  { w := 8226, a0 := 0, d0 := 1, I := [], J := [13, 21] },
  { w := 8226, a0 := 11, d0 := 1, I := [], J := [9, 1] },
  { w := 24678, a0 := 0, d0 := 1, I := [], J := [13, 22] },
  { w := 24678, a0 := 11, d0 := 1, I := [], J := [9, 0] },
  { w := 369426, a0 := 0, d0 := 1, I := [], J := [14, 19] },
  { w := 369426, a0 := 11, d0 := 1, I := [], J := [8, 3] },
  { w := 435234, a0 := 0, d0 := 1, I := [], J := [14, 21] },
  { w := 435234, a0 := 11, d0 := 1, I := [], J := [8, 1] },
  { w := 82260, a0 := 0, d0 := 1, I := [], J := [16, 22] },
  { w := 82260, a0 := 11, d0 := 1, I := [], J := [6, 0] },
  { w := 32904, a0 := 0, d0 := 1, I := [], J := [17, 19] },
  { w := 32904, a0 := 11, d0 := 1, I := [], J := [5, 3] },
  { w := 336522, a0 := 0, d0 := 1, I := [], J := [17, 20] },
  { w := 336522, a0 := 11, d0 := 1, I := [], J := [5, 2] },
  { w := 16452, a0 := 0, d0 := 1, I := [], J := [18, 22] },
  { w := 16452, a0 := 11, d0 := 1, I := [], J := [4, 0] },
  { w := 43325177, a0 := 0, d0 := 1, I := [], J := [19, 20] },
  { w := 43325177, a0 := 11, d0 := 1, I := [], J := [3, 2] },
  { w := 914818, a0 := 0, d0 := 1, I := [], J := [20, 21] },
  { w := 914818, a0 := 11, d0 := 1, I := [], J := [2, 1] },
  { w := 49356, a0 := 0, d0 := 2, I := [0], J := [7] },
  { w := 49356, a0 := 0, d0 := 2, I := [22], J := [15] },
  { w := 266452, a0 := 0, d0 := 2, I := [2], J := [1] },
  { w := 266452, a0 := 0, d0 := 2, I := [20], J := [21] },
  { w := 27296, a0 := 0, d0 := 2, I := [], J := [1, 15] },
  { w := 27296, a0 := 0, d0 := 2, I := [], J := [21, 7] },
  { w := 8226, a0 := 0, d0 := 2, I := [16], J := [1] },
  { w := 8226, a0 := 0, d0 := 2, I := [6], J := [21] },
  { w := 43919925, a0 := 0, d0 := 2, I := [2], J := [3] },
  { w := 43919925, a0 := 0, d0 := 2, I := [20], J := [19] },
  { w := 43669925, a0 := 0, d0 := 2, I := [4], J := [3] },
  { w := 43669925, a0 := 0, d0 := 2, I := [18], J := [19] },
  { w := 320070, a0 := 0, d0 := 2, I := [6], J := [3] },
  { w := 320070, a0 := 0, d0 := 2, I := [16], J := [19] },
  { w := 388496, a0 := 0, d0 := 2, I := [8], J := [3] },
  { w := 388496, a0 := 0, d0 := 2, I := [14], J := [19] },
  { w := 130872, a0 := 0, d0 := 2, I := [6], J := [5] },
  { w := 130872, a0 := 0, d0 := 2, I := [16], J := [17] },
  { w := 19070, a0 := 0, d0 := 2, I := [8], J := [5] },
  { w := 19070, a0 := 0, d0 := 2, I := [14], J := [17] },
  { w := 82260, a0 := 0, d0 := 2, I := [], J := [5, 9] },
  { w := 82260, a0 := 0, d0 := 2, I := [], J := [17, 13] },
  { w := 59210, a0 := 0, d0 := 2, I := [10], J := [5] },
  { w := 59210, a0 := 0, d0 := 2, I := [12], J := [17] },
  { w := 32904, a0 := 0, d0 := 2, I := [], J := [5, 11] },
  { w := 32904, a0 := 0, d0 := 2, I := [], J := [17, 11] },
  { w := 52526, a0 := 0, d0 := 2, I := [], J := [5, 13] },
  { w := 52526, a0 := 0, d0 := 2, I := [], J := [17, 9] },
  { w := 264983, a0 := 0, d0 := 2, I := [], J := [5, 17] },
  { w := 264983, a0 := 0, d0 := 2, I := [], J := [17, 5] },
  { w := 76280, a0 := 0, d0 := 2, I := [6], J := [7] },
  { w := 76280, a0 := 0, d0 := 2, I := [16], J := [15] },
  { w := 71044, a0 := 0, d0 := 2, I := [6], J := [9] },
  { w := 71044, a0 := 0, d0 := 2, I := [16], J := [13] },
  { w := 49356, a0 := 0, d0 := 2, I := [], J := [7, 9] },
  { w := 49356, a0 := 0, d0 := 2, I := [], J := [15, 13] },
  { w := 1044380, a0 := 0, d0 := 2, I := [10], J := [9] },
  { w := 1044380, a0 := 0, d0 := 2, I := [12], J := [13] },
  { w := 421355, a0 := 1, d0 := 1, I := [], J := [0, 13] },
  { w := 421355, a0 := 10, d0 := 1, I := [], J := [22, 9] },
  { w := 287166, a0 := 1, d0 := 1, I := [], J := [0, 20] },
  { w := 287166, a0 := 10, d0 := 1, I := [], J := [22, 2] },
  { w := 22060, a0 := 2, d0 := 1, I := [], J := [0, 16] },
  { w := 22060, a0 := 9, d0 := 1, I := [], J := [22, 6] },
  { w := 57582, a0 := 2, d0 := 1, I := [], J := [0, 21] },
  { w := 57582, a0 := 9, d0 := 1, I := [], J := [22, 1] },
  { w := 24678, a0 := 4, d0 := 1, I := [], J := [0, 22] },
  { w := 24678, a0 := 7, d0 := 1, I := [], J := [22, 0] }
]

private theorem hvalid_SA2_H12 : validTemplatesBool 12 2 22 templates_SA2_H12_exact = true := by decide
private theorem hchk_SA2_H12 :
    checkAndCostPatterns [2, 3, 5, 7, 11, 13, 17, 19] 2 1031092986 (-1143406964)
      (normalizeTerms false (expandTemplates 12 templates_SA2_H12_exact)) = some 3522526532 := by decide
private theorem hE_SA2_H12 : absSumCoeffs (expandTemplates 12 templates_SA2_H12_exact) * 22 = 453365083556 := by decide

/-- **THEOREM 4.3 (NEW WORLD-RECORD EXACT ZERO-GAP LIMIT `lim SA_2(H_12(N)) / N = 1221 / 1354`)**:
    Matches `Rook(3, 11) = 1221 / 1354` with ZERO gap! -/
theorem sa2_H12_exact_limit_1221_over_1354 :
    (∀ N : Nat, ∃ y, SARoundSymFeasible 12 2 N 1354 y ∧
      SAHierarchyExact.sumR N (fun i => y [i]) = 1221 * (N : Int)) ∧
    (∀ m : Nat, 1 ≤ m →
      ∀ N : Nat, 453365083557 * 9699690 ^ (7045053066 * m) ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 12 2 N D y →
            1354 * (m : Int) * SAHierarchyExact.sumR N (fun i => y [i]) ≤
              (1221 * (m : Int) + 1354) * (N : Int) * (D : Int)) := by
  constructor
  · intro N; exact ⟨rookY 12 2, rook_sa_lower_all_k_r 12 2 N (by decide)⟩
  · intro m hm N hN D y h
    have hup := certified_folner_upper_limit 12 2 22 [2, 3, 5, 7, 11, 13, 17, 19] false (by simp)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
      (by decide) 1031092986 1143406964 (by decide) templates_SA2_H12_exact 3522526532 hvalid_SA2_H12 hchk_SA2_H12 m hm N
      (by
        rw [hE_SA2_H12]
        have hp : listProd [2, 3, 5, 7, 11, 13, 17, 19] = 9699690 := rfl
        rw [hp]
        have hmax : max (22 + 1) (453365083556 + 1) = 453365083557 := rfl
        have hexp : 2 * (3522526532 + 1) * m = 7045053066 * m := by omega
        rw [hmax, hexp]; exact hN) D y h
    apply scale_div_le_l4 (g := 844466) (by decide)
    have hL : (844466 : Int) * (1354 * (m : Int) * SAHierarchyExact.sumR N (fun i => y [i])) =
        (1143406964 : Int) * (m : Int) * SAHierarchyExact.sumR N (fun i => y [i]) := by
      have : (844466 : Int) * 1354 = 1143406964 := rfl
      rw [← Int.mul_assoc, ← Int.mul_assoc, this]
    have hR : (844466 : Int) * ((1221 * (m : Int) + 1354) * (N : Int) * (D : Int)) =
        (1031092986 * (m : Int) + 1143406964) * (N : Int) * (D : Int) := by
      have h1 : (844466 : Int) * (1221 * (m : Int) + 1354) = 1031092986 * (m : Int) + 1143406964 := by omega
      rw [← Int.mul_assoc, ← Int.mul_assoc, h1]
    rw [hL, hR]; exact hup

/-! ## Section 4. New Record Round-3 `H_6` Upper Bound `9061210 / 12349019 < 3 / 4 < 105 / 136` -/

def templates_SA3_H6_sharp : List SATemplate := [
  { w := 6500014, a0 := 0, d0 := 1, I := [0, 1, 2], J := [] },
  { w := 6500014, a0 := 3, d0 := 1, I := [8, 7, 6], J := [] },
  { w := 873028, a0 := 0, d0 := 1, I := [0, 1, 5], J := [] },
  { w := 873028, a0 := 3, d0 := 1, I := [8, 7, 3], J := [] },
  { w := 3187892, a0 := 0, d0 := 1, I := [], J := [0, 1, 6] },
  { w := 3187892, a0 := 3, d0 := 1, I := [], J := [8, 7, 2] },
  { w := 25206542, a0 := 0, d0 := 1, I := [0, 2, 4], J := [] },
  { w := 25206542, a0 := 3, d0 := 1, I := [8, 6, 4], J := [] },
  { w := 13387636, a0 := 0, d0 := 1, I := [0, 2, 5], J := [] },
  { w := 13387636, a0 := 3, d0 := 1, I := [8, 6, 3], J := [] },
  { w := 25349196, a0 := 0, d0 := 1, I := [0, 2], J := [8] },
  { w := 25349196, a0 := 3, d0 := 1, I := [8, 6], J := [0] },
  { w := 9519603, a0 := 0, d0 := 1, I := [3], J := [0, 6] },
  { w := 9519603, a0 := 3, d0 := 1, I := [5], J := [8, 2] },
  { w := 7907212, a0 := 0, d0 := 1, I := [0, 3], J := [7] },
  { w := 7907212, a0 := 3, d0 := 1, I := [8, 5], J := [1] },
  { w := 936716, a0 := 0, d0 := 1, I := [0, 3], J := [8] },
  { w := 936716, a0 := 3, d0 := 1, I := [8, 5], J := [0] },
  { w := 2642268, a0 := 0, d0 := 1, I := [], J := [0, 4, 7] },
  { w := 2642268, a0 := 3, d0 := 1, I := [], J := [8, 4, 1] },
  { w := 7967476, a0 := 0, d0 := 1, I := [0, 4], J := [7] },
  { w := 7967476, a0 := 3, d0 := 1, I := [8, 4], J := [1] },
  { w := 4430632, a0 := 0, d0 := 1, I := [0, 5], J := [8] },
  { w := 4430632, a0 := 3, d0 := 1, I := [8, 3], J := [0] },
  { w := 3768600, a0 := 0, d0 := 1, I := [], J := [0, 6, 7] },
  { w := 3768600, a0 := 3, d0 := 1, I := [], J := [8, 2, 1] },
  { w := 1964796, a0 := 0, d0 := 1, I := [], J := [0, 6, 8] },
  { w := 1964796, a0 := 3, d0 := 1, I := [], J := [8, 2, 0] },
  { w := 6637724, a0 := 0, d0 := 1, I := [1, 2, 3], J := [] },
  { w := 6637724, a0 := 3, d0 := 1, I := [7, 6, 5], J := [] },
  { w := 8320840, a0 := 0, d0 := 1, I := [], J := [1, 3, 6] },
  { w := 8320840, a0 := 3, d0 := 1, I := [], J := [7, 5, 2] },
  { w := 1964796, a0 := 0, d0 := 1, I := [1, 4], J := [8] },
  { w := 1964796, a0 := 3, d0 := 1, I := [7, 4], J := [0] },
  { w := 2320804, a0 := 0, d0 := 1, I := [1, 5], J := [8] },
  { w := 2320804, a0 := 3, d0 := 1, I := [7, 3], J := [0] },
  { w := 3768600, a0 := 0, d0 := 1, I := [1], J := [6, 7] },
  { w := 3768600, a0 := 3, d0 := 1, I := [7], J := [2, 1] },
  { w := 24319030, a0 := 0, d0 := 1, I := [2, 3], J := [6] },
  { w := 24319030, a0 := 3, d0 := 1, I := [6, 5], J := [2] },
  { w := 6250396, a0 := 0, d0 := 1, I := [2, 3], J := [8] },
  { w := 6250396, a0 := 3, d0 := 1, I := [6, 5], J := [0] },
  { w := 28866624, a0 := 0, d0 := 1, I := [2, 4], J := [6] },
  { w := 28866624, a0 := 3, d0 := 1, I := [6, 4], J := [2] },
  { w := 1924364, a0 := 0, d0 := 1, I := [], J := [2, 4, 7] },
  { w := 1924364, a0 := 3, d0 := 1, I := [], J := [6, 4, 1] },
  { w := 2030460, a0 := 0, d0 := 1, I := [2, 4], J := [8] },
  { w := 2030460, a0 := 3, d0 := 1, I := [6, 4], J := [0] },
  { w := 292320, a0 := 0, d0 := 1, I := [2, 5], J := [6] },
  { w := 292320, a0 := 3, d0 := 1, I := [6, 3], J := [2] },
  { w := 1026124, a0 := 0, d0 := 1, I := [2, 5], J := [7] },
  { w := 1026124, a0 := 3, d0 := 1, I := [6, 3], J := [1] },
  { w := 2030460, a0 := 0, d0 := 1, I := [2], J := [6, 8] },
  { w := 2030460, a0 := 3, d0 := 1, I := [6], J := [2, 0] },
  { w := 2287340, a0 := 0, d0 := 1, I := [3, 4], J := [6] },
  { w := 2287340, a0 := 3, d0 := 1, I := [5, 4], J := [2] },
  { w := 6103408, a0 := 0, d0 := 1, I := [3], J := [4, 7] },
  { w := 6103408, a0 := 3, d0 := 1, I := [5], J := [4, 1] },
  { w := 2096234, a0 := 0, d0 := 1, I := [3, 5], J := [6] },
  { w := 2096234, a0 := 3, d0 := 1, I := [5, 3], J := [2] },
  { w := 1292724, a0 := 0, d0 := 1, I := [], J := [3, 6, 8] },
  { w := 1292724, a0 := 3, d0 := 1, I := [], J := [5, 2, 0] },
  { w := 580708, a0 := 0, d0 := 1, I := [], J := [3, 7, 8] },
  { w := 580708, a0 := 3, d0 := 1, I := [], J := [5, 1, 0] },
  { w := 3744128, a0 := 0, d0 := 1, I := [4], J := [6, 8] },
  { w := 3744128, a0 := 3, d0 := 1, I := [4], J := [2, 0] },
  { w := 11985748, a0 := 0, d0 := 1, I := [5], J := [6, 7] },
  { w := 11985748, a0 := 3, d0 := 1, I := [3], J := [2, 1] },
  { w := 1463756, a0 := 0, d0 := 1, I := [5], J := [6, 8] },
  { w := 1463756, a0 := 3, d0 := 1, I := [3], J := [2, 0] },
  { w := 1028080, a0 := 0, d0 := 1, I := [], J := [5, 7, 8] },
  { w := 1028080, a0 := 3, d0 := 1, I := [], J := [3, 1, 0] },
  { w := 4285600, a0 := 0, d0 := 1, I := [], J := [6, 7, 8] },
  { w := 4285600, a0 := 3, d0 := 1, I := [], J := [2, 1, 0] },
  { w := 1964796, a0 := 1, d0 := 1, I := [1], J := [0, 8] },
  { w := 1964796, a0 := 2, d0 := 1, I := [7], J := [8, 0] },
  { w := 2318848, a0 := 1, d0 := 1, I := [2], J := [0, 7] },
  { w := 2318848, a0 := 2, d0 := 1, I := [6], J := [8, 1] },
  { w := 27670000, a0 := 1, d0 := 1, I := [2], J := [0, 8] },
  { w := 27670000, a0 := 2, d0 := 1, I := [6], J := [8, 0] },
  { w := 16699148, a0 := 1, d0 := 1, I := [3], J := [0, 7] },
  { w := 16699148, a0 := 2, d0 := 1, I := [5], J := [8, 1] },
  { w := 5367348, a0 := 1, d0 := 1, I := [5], J := [0, 8] },
  { w := 5367348, a0 := 2, d0 := 1, I := [3], J := [8, 0] }
]

private theorem hvalid_SA3_H6 : validTemplatesBool 6 3 8 templates_SA3_H6_sharp = true := by decide
private theorem hchk_SA3_H6 :
    checkAndCostPatterns [2, 3, 5, 7] 3 289958720 (-395168608)
      (normalizeTerms false (expandTemplates 6 templates_SA3_H6_sharp)) = some 1561228460 := by decide
private theorem hE_SA3_H6 : absSumCoeffs (expandTemplates 6 templates_SA3_H6_sharp) * 8 = 150631824000 := by decide

/-- **THEOREM 4.4 (NEW RECORD ROUND-3 `H_6` UPPER BOUND `9061210 / 12349019 < 3 / 4 < 105 / 136`)**:
    1. Exact Rook lower bound for every `N : Nat`: `SA_3(H_6(N)) >= (365 / 501) * N`.
    2. Sharp Følner upper convergence: `limsup SA_3(H_6(N)) / N <= 9061210 / 12349019` (`0.733759`),
       slashing 75.7% of the remaining gap from `3/4` toward `365/501`!
    3. Strict chain `365/501 < 9061210/12349019 < 3/4 < 105/136`. -/
theorem sa3_H6_sharp_9061210_over_12349019 :
    (∀ N : Nat, ∃ y, SARoundSymFeasible 6 3 N 501 y ∧
      SAHierarchyExact.sumR N (fun i => y [i]) = 365 * (N : Int)) ∧
    (∀ m : Nat, 1 ≤ m →
      ∀ N : Nat, 150631824001 * 210 ^ (3122456922 * m) ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 6 3 N D y →
            12349019 * (m : Int) * SAHierarchyExact.sumR N (fun i => y [i]) ≤
              (9061210 * (m : Int) + 12349019) * (N : Int) * (D : Int)) ∧
    (365 * 12349019 < 9061210 * 501 ∧ 9061210 * 4 < 3 * 12349019 ∧ 3 * 136 < 105 * 4) := by
  refine ⟨?_, ?_, by decide⟩
  · intro N; exact ⟨rookY 6 3, rook_sa_lower_all_k_r 6 3 N (by decide)⟩
  · intro m hm N hN D y h
    have hup := certified_folner_upper_limit 6 3 8 [2, 3, 5, 7] false (by simp)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> omega)
      (by decide) 289958720 395168608 (by decide) templates_SA3_H6_sharp 1561228460 hvalid_SA3_H6 hchk_SA3_H6 m hm N
      (by
        rw [hE_SA3_H6]
        have hp : listProd [2, 3, 5, 7] = 210 := rfl
        rw [hp]
        have hmax : max (8 + 1) (150631824000 + 1) = 150631824001 := rfl
        have hexp : 2 * (1561228460 + 1) * m = 3122456922 * m := by omega
        rw [hmax, hexp]; exact hN) D y h
    apply scale_div_le_l4 (g := 32) (by decide)
    have hL : (32 : Int) * (12349019 * (m : Int) * SAHierarchyExact.sumR N (fun i => y [i])) =
        (395168608 : Int) * (m : Int) * SAHierarchyExact.sumR N (fun i => y [i]) := by
      have : (32 : Int) * 12349019 = 395168608 := rfl
      rw [← Int.mul_assoc, ← Int.mul_assoc, this]
    have hR : (32 : Int) * ((9061210 * (m : Int) + 12349019) * (N : Int) * (D : Int)) =
        (289958720 * (m : Int) + 395168608) * (N : Int) * (D : Int) := by
      have h1 : (32 : Int) * (9061210 * (m : Int) + 12349019) = 289958720 * (m : Int) + 395168608 := by omega
      rw [← Int.mul_assoc, ← Int.mul_assoc, h1]
    rw [hL, hR]; exact hup

end SA2ExactLadderExt
