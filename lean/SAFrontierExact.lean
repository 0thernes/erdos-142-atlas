import RookFolnerSA

/-!
# Exact Zero-Gap Round-2 Limits `k = 7, 9, 10` & Strict Round-3 vs Round-2 Separations on `H_5` and `H_6` (`v0.21.0`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard Lean 4.35.0
axioms (`[propext, Quot.sound]` / `[propext, Classical.choice, Quot.sound]`) formalization
extending `RookFolnerSA` (`k = 4, 5`) and `RookFolnerSAExt` (`k = 6, 8`, `SA_3(H_4) < 21/34`)
with five strictly new frontier theorems (zero duplication):

1. **Exact Zero-Gap `SA_2(H_7)` (`sa2_H7_exact_limit_186_over_229`):**
   `lim_{N → ∞} SA_2(H_7(N)) / N = 186 / 229` (closes the `13/16` multi-step resonance gap via `d0 ∈ {1,2,3,5}`).
2. **Exact Zero-Gap `SA_2(H_9)` (`sa2_H9_exact_limit_456_over_529`):**
   `lim_{N → ∞} SA_2(H_9(N)) / N = 456 / 529`.
3. **Exact Zero-Gap `SA_2(H_10)` (`sa2_H10_exact_limit_657_over_748`):**
   `lim_{N → ∞} SA_2(H_10(N)) / N = 657 / 748`.
   Combined with `k = 3, 4, 5, 6, 8`, this completes the **unbroken 8-progression exact Round-2 Rook-Placement Law**
   `lim SA_2(H_k(N))/N = R(k, 2)` for ALL consecutive `k = 3, 4, 5, 6, 7, 8, 9, 10` with zero gap.
4. **First Unconditional Strict Round-3 vs Round-2 Separation on 5-APs (`sa3_H5_strict_separation_from_sa2`):**
   `136 / 209 ≤ liminf SA_3(H_5(N)) / N ≤ limsup SA_3(H_5(N)) / N ≤ 7 / 10 < 52 / 73 = lim SA_2(H_5(N)) / N`
   (23-template certificate, `M = 7`, `[2, 3, 5, 7]`, `max_w = 46`, `cost = 1054`).
5. **First Unconditional Strict Round-3 vs Round-2 Separation on 6-APs (`sa3_H6_strict_separation_from_sa2`):**
   `365 / 501 ≤ liminf SA_3(H_6(N)) / N ≤ limsup SA_3(H_6(N)) / N ≤ 3 / 4 < 105 / 136 = lim SA_2(H_6(N)) / N`
   (24-template certificate, `M = 8`, `[2, 3, 5, 7]`, `max_w = 16`, `cost = 384`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 16000000

namespace SAFrontierExact

open SAHierarchyExact RookFolnerSA

private theorem scale_div_le {g : Int} (hg : 0 < g) {a b : Int}
    (h : g * a ≤ g * b) : a ≤ b :=
  Int.le_of_mul_le_mul_left h hg

/-! ## Exact Zero-Gap Limit `lim SA_2(H_7(N)) / N = 186 / 229` -/

def templates_SA2_H7 : List SATemplate := [
  { w := 1179, a0 := 0, d0 := 1, I := [0], J := [10] },
  { w := 3727, a0 := 0, d0 := 1, I := [1], J := [7] },
  { w := 3409, a0 := 0, d0 := 1, I := [4], J := [7] },
  { w := 2785, a0 := 0, d0 := 1, I := [4], J := [8] },
  { w := 682, a0 := 0, d0 := 1, I := [4], J := [10] },
  { w := 4356, a0 := 0, d0 := 1, I := [6], J := [7] },
  { w := 809, a0 := 0, d0 := 1, I := [6], J := [8] },
  { w := 2604, a0 := 0, d0 := 1, I := [0, 1], J := [] },
  { w := 646, a0 := 0, d0 := 1, I := [0, 2], J := [] },
  { w := 48, a0 := 0, d0 := 1, I := [0, 3], J := [] },
  { w := 4838, a0 := 0, d0 := 1, I := [0, 4], J := [] },
  { w := 4894, a0 := 0, d0 := 1, I := [0, 5], J := [] },
  { w := 6313, a0 := 0, d0 := 1, I := [0, 6], J := [] },
  { w := 1742, a0 := 0, d0 := 1, I := [2, 3], J := [] },
  { w := 3253, a0 := 0, d0 := 1, I := [2, 5], J := [] },
  { w := 288, a0 := 0, d0 := 2, I := [], J := [1, 3] },
  { w := 1819, a0 := 0, d0 := 2, I := [], J := [1, 7] },
  { w := 1313, a0 := 0, d0 := 2, I := [], J := [1, 9] },
  { w := 438, a0 := 0, d0 := 2, I := [], J := [3, 7] },
  { w := 1601, a0 := 0, d0 := 2, I := [], J := [3, 13] },
  { w := 694, a0 := 0, d0 := 2, I := [], J := [5, 9] },
  { w := 1254, a0 := 0, d0 := 2, I := [], J := [5, 11] },
  { w := 1065, a0 := 0, d0 := 2, I := [], J := [7, 14] },
  { w := 150, a0 := 0, d0 := 2, I := [], J := [11, 14] },
  { w := 521, a0 := 0, d0 := 2, I := [0], J := [5] },
  { w := 619, a0 := 0, d0 := 2, I := [2], J := [1] },
  { w := 158, a0 := 0, d0 := 2, I := [2], J := [5] },
  { w := 710, a0 := 0, d0 := 2, I := [2], J := [13] },
  { w := 4568, a0 := 0, d0 := 2, I := [4], J := [5] },
  { w := 3503, a0 := 0, d0 := 2, I := [8], J := [7] },
  { w := 619, a0 := 0, d0 := 2, I := [8], J := [9] },
  { w := 181, a0 := 0, d0 := 2, I := [8], J := [11] },
  { w := 710, a0 := 0, d0 := 2, I := [12], J := [1] },
  { w := 544, a0 := 0, d0 := 2, I := [12], J := [7] },
  { w := 958, a0 := 0, d0 := 2, I := [12], J := [9] },
  { w := 272, a0 := 0, d0 := 3, I := [], J := [2, 17] },
  { w := 166, a0 := 0, d0 := 3, I := [], J := [4, 7] },
  { w := 544, a0 := 0, d0 := 3, I := [], J := [5, 17] },
  { w := 710, a0 := 0, d0 := 3, I := [], J := [10, 11] },
  { w := 288, a0 := 0, d0 := 3, I := [], J := [10, 16] },
  { w := 150, a0 := 0, d0 := 3, I := [], J := [11, 17] },
  { w := 422, a0 := 0, d0 := 3, I := [], J := [13, 16] },
  { w := 438, a0 := 0, d0 := 3, I := [0], J := [1] },
  { w := 438, a0 := 0, d0 := 3, I := [0], J := [11] },
  { w := 710, a0 := 0, d0 := 3, I := [0], J := [16] },
  { w := 272, a0 := 0, d0 := 3, I := [3], J := [4] },
  { w := 1329, a0 := 0, d0 := 3, I := [3], J := [13] },
  { w := 272, a0 := 0, d0 := 3, I := [3], J := [16] },
  { w := 1346, a0 := 0, d0 := 3, I := [6], J := [4] },
  { w := 166, a0 := 0, d0 := 3, I := [6], J := [17] },
  { w := 288, a0 := 0, d0 := 3, I := [9], J := [2] },
  { w := 166, a0 := 0, d0 := 3, I := [9], J := [11] },
  { w := 150, a0 := 0, d0 := 3, I := [12], J := [1] },
  { w := 710, a0 := 0, d0 := 3, I := [12], J := [10] },
  { w := 272, a0 := 0, d0 := 3, I := [12], J := [13] },
  { w := 166, a0 := 0, d0 := 3, I := [12], J := [16] },
  { w := 422, a0 := 0, d0 := 3, I := [15], J := [5] },
  { w := 272, a0 := 0, d0 := 3, I := [15], J := [7] },
  { w := 422, a0 := 0, d0 := 3, I := [15], J := [14] },
  { w := 422, a0 := 0, d0 := 3, I := [18], J := [2] },
  { w := 438, a0 := 0, d0 := 5, I := [10], J := [6] },
  { w := 272, a0 := 0, d0 := 5, I := [10], J := [8] },
  { w := 272, a0 := 0, d0 := 5, I := [10], J := [14] },
  { w := 544, a0 := 0, d0 := 5, I := [10], J := [22] },
  { w := 422, a0 := 0, d0 := 5, I := [15], J := [19] },
  { w := 505, a0 := 0, d0 := 5, I := [20], J := [14] },
  { w := 166, a0 := 0, d0 := 5, I := [], J := [3, 9] },
  { w := 272, a0 := 0, d0 := 5, I := [], J := [4, 16] },
  { w := 438, a0 := 0, d0 := 5, I := [], J := [4, 22] },
  { w := 422, a0 := 0, d0 := 5, I := [], J := [6, 21] },
  { w := 982, a0 := 0, d0 := 5, I := [], J := [9, 12] },
  { w := 710, a0 := 0, d0 := 5, I := [], J := [9, 16] },
  { w := 754, a0 := 0, d0 := 5, I := [], J := [9, 21] },
  { w := 438, a0 := 0, d0 := 5, I := [], J := [9, 24] },
  { w := 710, a0 := 0, d0 := 5, I := [], J := [12, 14] },
  { w := 1480, a0 := 0, d0 := 5, I := [], J := [14, 16] }
]

private theorem hvalid_SA2_H7 : validTemplatesBool 7 2 30 templates_SA2_H7 = true := by decide
private theorem hchk_SA2_H7 :
    checkAndCostPatterns [2, 3, 5, 7, 11, 13, 17, 19] 2 105276 (-129614)
      (normalizeTerms false (expandTemplates 7 templates_SA2_H7)) = some 326577 := by decide
private theorem hE_SA2_H7 : absSumCoeffs (expandTemplates 7 templates_SA2_H7) * 30 = 68650140 := by decide

theorem sa2_H7_exact_limit_186_over_229 :
    (∀ N : Nat, ∃ y, SARoundSymFeasible 7 2 N 229 y ∧
      sumR N (fun i => y [i]) = 186 * (N : Int)) ∧
    (∀ m : Nat, 1 ≤ m →
      ∀ N : Nat, 68650141 * 9699690 ^ (653156 * m) ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 7 2 N D y →
            229 * (m : Int) * sumR N (fun i => y [i]) ≤
              (186 * (m : Int) + 229) * (N : Int) * (D : Int)) := by
  constructor
  · intro N
    have hlow := rook_sa_lower_all_k_r 7 2 N (by decide)
    exact ⟨rookY 7 2, hlow⟩
  · intro m hm N hN D y h
    have hup := certified_folner_upper_limit 7 2 30 [2, 3, 5, 7, 11, 13, 17, 19] false (by simp)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
      (by decide) 105276 129614 (by decide) templates_SA2_H7 326577 hvalid_SA2_H7 hchk_SA2_H7 m hm N
      (by
        rw [hE_SA2_H7]
        have hp : RookFolnerSA.listProd [2, 3, 5, 7, 11, 13, 17, 19] = 9699690 := rfl
        rw [hp]
        have hmax : max (30 + 1) (68650140 + 1) = 68650141 := rfl
        have hexp : 2 * (326577 + 1) * m = 653156 * m := by omega
        rw [hmax, hexp]
        exact hN) D y h
    apply scale_div_le (g := 566) (by decide)
    have hL : (566 : Int) * (229 * (m : Int) * sumR N (fun i => y [i])) =
        (129614 : Int) * (m : Int) * sumR N (fun i => y [i]) := by
      have : (566 : Int) * 229 = 129614 := rfl
      rw [← Int.mul_assoc, ← Int.mul_assoc, this]
    have hR : (566 : Int) * ((186 * (m : Int) + 229) * (N : Int) * (D : Int)) =
        (105276 * (m : Int) + 129614) * (N : Int) * (D : Int) := by
      have h1 : (566 : Int) * (186 * (m : Int) + 229) = 105276 * (m : Int) + 129614 := by omega
      rw [← Int.mul_assoc, ← Int.mul_assoc, h1]
    rw [hL, hR]; exact hup

/-! ## Exact Zero-Gap Limit `lim SA_2(H_9(N)) / N = 456 / 529` -/

def templates_SA2_H9 : List SATemplate := [
  { w := 473, a0 := 0, d0 := 2, I := [0, 6], J := [] },
  { w := 331, a0 := 0, d0 := 2, I := [0, 14], J := [] },
  { w := 1280, a0 := 0, d0 := 2, I := [2, 8], J := [] },
  { w := 1652, a0 := 0, d0 := 2, I := [2, 10], J := [] },
  { w := 993, a0 := 0, d0 := 2, I := [2, 12], J := [] },
  { w := 4256, a0 := 0, d0 := 2, I := [2, 14], J := [] },
  { w := 1064, a0 := 0, d0 := 2, I := [2, 16], J := [] },
  { w := 733, a0 := 0, d0 := 2, I := [4, 6], J := [] },
  { w := 3709, a0 := 0, d0 := 2, I := [4, 10], J := [] },
  { w := 1881, a0 := 0, d0 := 2, I := [4, 12], J := [] },
  { w := 993, a0 := 0, d0 := 2, I := [4, 14], J := [] },
  { w := 733, a0 := 0, d0 := 2, I := [4, 16], J := [] },
  { w := 2520, a0 := 0, d0 := 2, I := [6, 14], J := [] },
  { w := 2013, a0 := 0, d0 := 2, I := [8, 14], J := [] },
  { w := 716, a0 := 0, d0 := 2, I := [8, 16], J := [] },
  { w := 1324, a0 := 0, d0 := 2, I := [10, 16], J := [] },
  { w := 733, a0 := 0, d0 := 2, I := [14, 16], J := [] },
  { w := 260, a0 := 0, d0 := 2, I := [2], J := [1] },
  { w := 260, a0 := 0, d0 := 2, I := [2], J := [5] },
  { w := 260, a0 := 0, d0 := 2, I := [2], J := [7] },
  { w := 260, a0 := 0, d0 := 2, I := [2], J := [15] },
  { w := 1236, a0 := 0, d0 := 2, I := [4], J := [1] },
  { w := 520, a0 := 0, d0 := 2, I := [4], J := [5] },
  { w := 2729, a0 := 0, d0 := 2, I := [4], J := [7] },
  { w := 260, a0 := 0, d0 := 2, I := [4], J := [9] },
  { w := 260, a0 := 0, d0 := 2, I := [4], J := [11] },
  { w := 260, a0 := 0, d0 := 2, I := [4], J := [13] },
  { w := 851, a0 := 0, d0 := 2, I := [6], J := [1] },
  { w := 3280, a0 := 0, d0 := 2, I := [6], J := [3] },
  { w := 4516, a0 := 0, d0 := 2, I := [6], J := [5] },
  { w := 3996, a0 := 0, d0 := 2, I := [6], J := [7] },
  { w := 203, a0 := 0, d0 := 2, I := [6], J := [9] },
  { w := 1324, a0 := 0, d0 := 2, I := [6], J := [13] },
  { w := 1537, a0 := 0, d0 := 2, I := [8], J := [3] },
  { w := 520, a0 := 0, d0 := 2, I := [8], J := [5] },
  { w := 520, a0 := 0, d0 := 2, I := [8], J := [11] },
  { w := 2128, a0 := 0, d0 := 2, I := [8], J := [13] },
  { w := 260, a0 := 0, d0 := 2, I := [10], J := [1] },
  { w := 1584, a0 := 0, d0 := 2, I := [10], J := [3] },
  { w := 2047, a0 := 0, d0 := 2, I := [10], J := [7] },
  { w := 3996, a0 := 0, d0 := 2, I := [10], J := [9] },
  { w := 4516, a0 := 0, d0 := 2, I := [10], J := [11] },
  { w := 4516, a0 := 0, d0 := 2, I := [10], J := [13] },
  { w := 885, a0 := 0, d0 := 2, I := [12], J := [9] },
  { w := 520, a0 := 0, d0 := 2, I := [12], J := [11] },
  { w := 260, a0 := 0, d0 := 2, I := [14], J := [1] },
  { w := 260, a0 := 0, d0 := 2, I := [14], J := [9] },
  { w := 260, a0 := 0, d0 := 2, I := [14], J := [11] },
  { w := 260, a0 := 0, d0 := 2, I := [14], J := [15] },
  { w := 260, a0 := 0, d0 := 2, I := [], J := [1, 3] },
  { w := 260, a0 := 0, d0 := 2, I := [], J := [1, 15] },
  { w := 520, a0 := 0, d0 := 2, I := [], J := [3, 7] },
  { w := 1584, a0 := 0, d0 := 2, I := [], J := [3, 9] },
  { w := 2388, a0 := 0, d0 := 2, I := [], J := [3, 11] },
  { w := 4776, a0 := 0, d0 := 2, I := [], J := [3, 13] },
  { w := 520, a0 := 0, d0 := 2, I := [], J := [3, 15] },
  { w := 1064, a0 := 0, d0 := 2, I := [], J := [5, 9] },
  { w := 544, a0 := 0, d0 := 2, I := [], J := [5, 11] },
  { w := 2648, a0 := 0, d0 := 2, I := [], J := [5, 13] },
  { w := 1584, a0 := 0, d0 := 2, I := [], J := [7, 9] },
  { w := 1064, a0 := 0, d0 := 2, I := [], J := [7, 11] },
  { w := 520, a0 := 0, d0 := 2, I := [], J := [9, 13] },
  { w := 1844, a0 := 0, d0 := 2, I := [], J := [9, 15] },
  { w := 260, a0 := 0, d0 := 2, I := [], J := [13, 15] }
]

private theorem hvalid_SA2_H9 : validTemplatesBool 9 2 16 templates_SA2_H9 = true := by decide
private theorem hchk_SA2_H9 :
    checkAndCostPatterns [2, 3, 5, 7, 11, 13] 2 158688 (-184092)
      (normalizeTerms false (expandTemplates 9 templates_SA2_H9)) = some 865406 := by decide
private theorem hE_SA2_H9 : absSumCoeffs (expandTemplates 9 templates_SA2_H9) * 16 = 52723392 := by decide

theorem sa2_H9_exact_limit_456_over_529 :
    (∀ N : Nat, ∃ y, SARoundSymFeasible 9 2 N 529 y ∧
      sumR N (fun i => y [i]) = 456 * (N : Int)) ∧
    (∀ m : Nat, 1 ≤ m →
      ∀ N : Nat, 52723393 * 30030 ^ (1730814 * m) ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 9 2 N D y →
            529 * (m : Int) * sumR N (fun i => y [i]) ≤
              (456 * (m : Int) + 529) * (N : Int) * (D : Int)) := by
  constructor
  · intro N
    have hlow := rook_sa_lower_all_k_r 9 2 N (by decide)
    exact ⟨rookY 9 2, hlow⟩
  · intro m hm N hN D y h
    have hup := certified_folner_upper_limit 9 2 16 [2, 3, 5, 7, 11, 13] false (by simp)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
      (by decide) 158688 184092 (by decide) templates_SA2_H9 865406 hvalid_SA2_H9 hchk_SA2_H9 m hm N
      (by
        rw [hE_SA2_H9]
        have hp : RookFolnerSA.listProd [2, 3, 5, 7, 11, 13] = 30030 := rfl
        rw [hp]
        have hmax : max (16 + 1) (52723392 + 1) = 52723393 := rfl
        have hexp : 2 * (865406 + 1) * m = 1730814 * m := by omega
        rw [hmax, hexp]
        exact hN) D y h
    apply scale_div_le (g := 348) (by decide)
    have hL : (348 : Int) * (529 * (m : Int) * sumR N (fun i => y [i])) =
        (184092 : Int) * (m : Int) * sumR N (fun i => y [i]) := by
      have : (348 : Int) * 529 = 184092 := rfl
      rw [← Int.mul_assoc, ← Int.mul_assoc, this]
    have hR : (348 : Int) * ((456 * (m : Int) + 529) * (N : Int) * (D : Int)) =
        (158688 * (m : Int) + 184092) * (N : Int) * (D : Int) := by
      have h1 : (348 : Int) * (456 * (m : Int) + 529) = 158688 * (m : Int) + 184092 := by omega
      rw [← Int.mul_assoc, ← Int.mul_assoc, h1]
    rw [hL, hR]; exact hup

/-! ## Exact Zero-Gap Limit `lim SA_2(H_10(N)) / N = 657 / 748` -/

def templates_SA2_H10 : List SATemplate := [
  { w := 3116, a0 := 0, d0 := 2, I := [0, 2], J := [] },
  { w := 2258, a0 := 0, d0 := 2, I := [0, 14], J := [] },
  { w := 10234, a0 := 0, d0 := 2, I := [0, 16], J := [] },
  { w := 6839, a0 := 0, d0 := 2, I := [0, 18], J := [] },
  { w := 6689, a0 := 0, d0 := 2, I := [2, 8], J := [] },
  { w := 14315, a0 := 0, d0 := 2, I := [2, 12], J := [] },
  { w := 6656, a0 := 0, d0 := 2, I := [2, 14], J := [] },
  { w := 10234, a0 := 0, d0 := 2, I := [2, 18], J := [] },
  { w := 13361, a0 := 0, d0 := 2, I := [4, 8], J := [] },
  { w := 8143, a0 := 0, d0 := 2, I := [4, 12], J := [] },
  { w := 2758, a0 := 0, d0 := 2, I := [4, 14], J := [] },
  { w := 13328, a0 := 0, d0 := 2, I := [4, 16], J := [] },
  { w := 8930, a0 := 0, d0 := 2, I := [4, 18], J := [] },
  { w := 21476, a0 := 0, d0 := 2, I := [6, 14], J := [] },
  { w := 954, a0 := 0, d0 := 2, I := [6, 16], J := [] },
  { w := 26694, a0 := 0, d0 := 2, I := [8, 14], J := [] },
  { w := 6672, a0 := 0, d0 := 2, I := [8, 18], J := [] },
  { w := 9788, a0 := 0, d0 := 2, I := [16, 18], J := [] },
  { w := 3444, a0 := 0, d0 := 2, I := [2], J := [1] },
  { w := 3444, a0 := 0, d0 := 2, I := [2], J := [3] },
  { w := 2361, a0 := 0, d0 := 2, I := [2], J := [5] },
  { w := 3444, a0 := 0, d0 := 2, I := [2], J := [7] },
  { w := 1083, a0 := 0, d0 := 2, I := [2], J := [15] },
  { w := 5065, a0 := 0, d0 := 2, I := [4], J := [3] },
  { w := 3982, a0 := 0, d0 := 2, I := [4], J := [5] },
  { w := 6148, a0 := 0, d0 := 2, I := [4], J := [7] },
  { w := 538, a0 := 0, d0 := 2, I := [4], J := [9] },
  { w := 2166, a0 := 0, d0 := 2, I := [6], J := [7] },
  { w := 11092, a0 := 0, d0 := 2, I := [6], J := [9] },
  { w := 2166, a0 := 0, d0 := 2, I := [6], J := [11] },
  { w := 7863, a0 := 0, d0 := 2, I := [6], J := [15] },
  { w := 8878, a0 := 0, d0 := 2, I := [8], J := [3] },
  { w := 30951, a0 := 0, d0 := 2, I := [8], J := [5] },
  { w := 23525, a0 := 0, d0 := 2, I := [8], J := [7] },
  { w := 17915, a0 := 0, d0 := 2, I := [8], J := [9] },
  { w := 15769, a0 := 0, d0 := 2, I := [8], J := [15] },
  { w := 8989, a0 := 0, d0 := 2, I := [10], J := [3] },
  { w := 5221, a0 := 0, d0 := 2, I := [10], J := [5] },
  { w := 14579, a0 := 0, d0 := 2, I := [10], J := [9] },
  { w := 23525, a0 := 0, d0 := 2, I := [10], J := [11] },
  { w := 22442, a0 := 0, d0 := 2, I := [10], J := [13] },
  { w := 12370, a0 := 0, d0 := 2, I := [10], J := [15] },
  { w := 1083, a0 := 0, d0 := 2, I := [12], J := [7] },
  { w := 7756, a0 := 0, d0 := 2, I := [12], J := [9] },
  { w := 2166, a0 := 0, d0 := 2, I := [12], J := [11] },
  { w := 8509, a0 := 0, d0 := 2, I := [12], J := [17] },
  { w := 1083, a0 := 0, d0 := 2, I := [14], J := [5] },
  { w := 5065, a0 := 0, d0 := 2, I := [14], J := [9] },
  { w := 6148, a0 := 0, d0 := 2, I := [14], J := [11] },
  { w := 3982, a0 := 0, d0 := 2, I := [14], J := [13] },
  { w := 5065, a0 := 0, d0 := 2, I := [14], J := [15] },
  { w := 8509, a0 := 0, d0 := 2, I := [14], J := [17] },
  { w := 1083, a0 := 0, d0 := 2, I := [16], J := [3] },
  { w := 3444, a0 := 0, d0 := 2, I := [16], J := [9] },
  { w := 3444, a0 := 0, d0 := 2, I := [16], J := [11] },
  { w := 2361, a0 := 0, d0 := 2, I := [16], J := [13] },
  { w := 3444, a0 := 0, d0 := 2, I := [16], J := [15] },
  { w := 3444, a0 := 0, d0 := 2, I := [16], J := [17] },
  { w := 3444, a0 := 0, d0 := 2, I := [18], J := [9] },
  { w := 8509, a0 := 0, d0 := 2, I := [], J := [1, 13] },
  { w := 8509, a0 := 0, d0 := 2, I := [], J := [1, 15] },
  { w := 3444, a0 := 0, d0 := 2, I := [], J := [1, 17] },
  { w := 1083, a0 := 0, d0 := 2, I := [], J := [3, 5] },
  { w := 11742, a0 := 0, d0 := 2, I := [], J := [3, 9] },
  { w := 15769, a0 := 0, d0 := 2, I := [], J := [3, 11] },
  { w := 32034, a0 := 0, d0 := 2, I := [], J := [3, 13] },
  { w := 1083, a0 := 0, d0 := 2, I := [], J := [3, 15] },
  { w := 8946, a0 := 0, d0 := 2, I := [], J := [5, 9] },
  { w := 5110, a0 := 0, d0 := 2, I := [], J := [5, 11] },
  { w := 6193, a0 := 0, d0 := 2, I := [], J := [5, 13] },
  { w := 6780, a0 := 0, d0 := 2, I := [], J := [7, 9] },
  { w := 6823, a0 := 0, d0 := 2, I := [], J := [7, 11] },
  { w := 6193, a0 := 0, d0 := 2, I := [], J := [7, 13] },
  { w := 8989, a0 := 0, d0 := 2, I := [], J := [7, 15] },
  { w := 2166, a0 := 0, d0 := 2, I := [], J := [9, 13] },
  { w := 3879, a0 := 0, d0 := 2, I := [], J := [9, 15] },
  { w := 1083, a0 := 0, d0 := 2, I := [], J := [13, 15] }
]

private theorem hvalid_SA2_H10 : validTemplatesBool 10 2 18 templates_SA2_H10 = true := by decide
private theorem hchk_SA2_H10 :
    checkAndCostPatterns [2, 3, 5, 7, 11, 13, 17] 2 1245015 (-1417460)
      (normalizeTerms false (expandTemplates 10 templates_SA2_H10)) = some 6091641 := by decide
private theorem hE_SA2_H10 : absSumCoeffs (expandTemplates 10 templates_SA2_H10) * 18 = 458199630 := by decide

theorem sa2_H10_exact_limit_657_over_748 :
    (∀ N : Nat, ∃ y, SARoundSymFeasible 10 2 N 748 y ∧
      sumR N (fun i => y [i]) = 657 * (N : Int)) ∧
    (∀ m : Nat, 1 ≤ m →
      ∀ N : Nat, 458199631 * 510510 ^ (12183284 * m) ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 10 2 N D y →
            748 * (m : Int) * sumR N (fun i => y [i]) ≤
              (657 * (m : Int) + 748) * (N : Int) * (D : Int)) := by
  constructor
  · intro N
    have hlow := rook_sa_lower_all_k_r 10 2 N (by decide)
    exact ⟨rookY 10 2, hlow⟩
  · intro m hm N hN D y h
    have hup := certified_folner_upper_limit 10 2 18 [2, 3, 5, 7, 11, 13, 17] false (by simp)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
      (by decide) 1245015 1417460 (by decide) templates_SA2_H10 6091641 hvalid_SA2_H10 hchk_SA2_H10 m hm N
      (by
        rw [hE_SA2_H10]
        have hp : RookFolnerSA.listProd [2, 3, 5, 7, 11, 13, 17] = 510510 := rfl
        rw [hp]
        have hmax : max (18 + 1) (458199630 + 1) = 458199631 := rfl
        have hexp : 2 * (6091641 + 1) * m = 12183284 * m := by omega
        rw [hmax, hexp]
        exact hN) D y h
    apply scale_div_le (g := 1895) (by decide)
    have hL : (1895 : Int) * (748 * (m : Int) * sumR N (fun i => y [i])) =
        (1417460 : Int) * (m : Int) * sumR N (fun i => y [i]) := by
      have : (1895 : Int) * 748 = 1417460 := rfl
      rw [← Int.mul_assoc, ← Int.mul_assoc, this]
    have hR : (1895 : Int) * ((657 * (m : Int) + 748) * (N : Int) * (D : Int)) =
        (1245015 * (m : Int) + 1417460) * (N : Int) * (D : Int) := by
      have h1 : (1895 : Int) * (657 * (m : Int) + 748) = 1245015 * (m : Int) + 1417460 := by omega
      rw [← Int.mul_assoc, ← Int.mul_assoc, h1]
    rw [hL, hR]; exact hup

/-! ## Certified Upper Bound `limsup SA_3(H_5(N)) / N ≤ 7 / 10` (`M = 7`) -/

def templates_SA3_H5 : List SATemplate := [
  { w := 10, a0 := 0, d0 := 1, I := [], J := [6, 7] },
  { w := 46, a0 := 0, d0 := 1, I := [0], J := [6] },
  { w := 42, a0 := 0, d0 := 1, I := [2], J := [6] },
  { w := 10, a0 := 0, d0 := 1, I := [4], J := [6] },
  { w := 16, a0 := 0, d0 := 1, I := [0, 5], J := [] },
  { w := 5, a0 := 0, d0 := 1, I := [2, 4], J := [5] },
  { w := 14, a0 := 0, d0 := 1, I := [0, 1, 2], J := [] },
  { w := 16, a0 := 0, d0 := 1, I := [0, 1, 3], J := [] },
  { w := 15, a0 := 0, d0 := 1, I := [0, 1, 4], J := [] },
  { w := 10, a0 := 0, d0 := 1, I := [0, 1, 5], J := [] },
  { w := 7, a0 := 0, d0 := 1, I := [0, 2, 5], J := [] },
  { w := 3, a0 := 0, d0 := 1, I := [0, 3, 5], J := [] },
  { w := 15, a0 := 0, d0 := 1, I := [2, 3, 4], J := [] },
  { w := 26, a0 := 1, d0 := 1, I := [4], J := [0] },
  { w := 17, a0 := 1, d0 := 1, I := [1, 2], J := [0] },
  { w := 13, a0 := 1, d0 := 1, I := [1, 3], J := [0] },
  { w := 10, a0 := 1, d0 := 1, I := [1, 4], J := [0] },
  { w := 10, a0 := 1, d0 := 1, I := [2, 3], J := [0] },
  { w := 2, a0 := 1, d0 := 1, I := [2, 4], J := [0] },
  { w := 3, a0 := 1, d0 := 1, I := [3, 4], J := [0] },
  { w := 46, a0 := 2, d0 := 1, I := [], J := [0, 1] },
  { w := 2, a0 := 2, d0 := 1, I := [2], J := [0] },
  { w := 10, a0 := 3, d0 := 1, I := [6], J := [0] }
]

private theorem hvalid_SA3_H5 : validTemplatesBool 5 3 7 templates_SA3_H5 = true := by decide
private theorem hchk_SA3_H5 :
    checkAndCostPatterns [2, 3, 5, 7] 3 224 (-320)
      (normalizeTerms false (expandTemplates 5 templates_SA3_H5)) = some 1054 := by decide
private theorem hE_SA3_H5 : absSumCoeffs (expandTemplates 5 templates_SA3_H5) * 7 = 44856 := by decide

theorem sa3_H5_upper_7_over_10 :
    ∀ m : Nat, 1 ≤ m →
      ∀ N : Nat, 44857 * 210 ^ (2110 * m) ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 5 3 N D y →
            10 * (m : Int) * sumR N (fun i => y [i]) ≤
              (7 * (m : Int) + 10) * (N : Int) * (D : Int) := by
  intro m hm N hN D y h
  have hup := certified_folner_upper_limit 5 3 7 [2, 3, 5, 7] false (by simp)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> omega)
    (by decide) 224 320 (by decide) templates_SA3_H5 1054 hvalid_SA3_H5 hchk_SA3_H5 m hm N
    (by
      rw [hE_SA3_H5]
      have hp : RookFolnerSA.listProd [2, 3, 5, 7] = 210 := rfl
      rw [hp]
      have hmax : max (7 + 1) (44856 + 1) = 44857 := rfl
      have hexp : 2 * (1054 + 1) * m = 2110 * m := by omega
      rw [hmax, hexp]
      exact hN) D y h
  apply scale_div_le (g := 32) (by decide)
  have hL : (32 : Int) * (10 * (m : Int) * sumR N (fun i => y [i])) =
      (320 : Int) * (m : Int) * sumR N (fun i => y [i]) := by
    have : (32 : Int) * 10 = 320 := rfl
    rw [← Int.mul_assoc, ← Int.mul_assoc, this]
  have hR : (32 : Int) * ((7 * (m : Int) + 10) * (N : Int) * (D : Int)) =
      (224 * (m : Int) + 320) * (N : Int) * (D : Int) := by
    have h1 : (32 : Int) * (7 * (m : Int) + 10) = 224 * (m : Int) + 320 := by omega
    rw [← Int.mul_assoc, ← Int.mul_assoc, h1]
  rw [hL, hR]; exact hup

/-! ## Certified Upper Bound `limsup SA_3(H_6(N)) / N ≤ 3 / 4` (`M = 8`) -/

def templates_SA3_H6 : List SATemplate := [
  { w := 16, a0 := 0, d0 := 1, I := [], J := [6] },
  { w := 14, a0 := 0, d0 := 1, I := [], J := [6, 7] },
  { w := 2, a0 := 0, d0 := 1, I := [2], J := [6] },
  { w := 10, a0 := 0, d0 := 1, I := [4], J := [6] },
  { w := 2, a0 := 0, d0 := 1, I := [0, 5], J := [] },
  { w := 6, a0 := 0, d0 := 1, I := [2, 3], J := [6] },
  { w := 3, a0 := 0, d0 := 1, I := [2, 4], J := [6] },
  { w := 2, a0 := 0, d0 := 1, I := [3, 5], J := [6] },
  { w := 6, a0 := 0, d0 := 1, I := [0, 1, 2], J := [] },
  { w := 10, a0 := 0, d0 := 1, I := [0, 1, 3], J := [] },
  { w := 15, a0 := 0, d0 := 1, I := [0, 2, 4], J := [] },
  { w := 3, a0 := 0, d0 := 1, I := [0, 3, 5], J := [] },
  { w := 6, a0 := 0, d0 := 1, I := [0, 3, 6], J := [] },
  { w := 1, a0 := 0, d0 := 1, I := [2, 3, 5], J := [] },
  { w := 7, a0 := 0, d0 := 1, I := [3, 4, 5], J := [] },
  { w := 8, a0 := 1, d0 := 1, I := [2], J := [0] },
  { w := 16, a0 := 1, d0 := 1, I := [4], J := [0] },
  { w := 6, a0 := 1, d0 := 1, I := [1, 3], J := [0] },
  { w := 13, a0 := 1, d0 := 1, I := [2, 4], J := [0] },
  { w := 6, a0 := 1, d0 := 1, I := [3, 4], J := [0] },
  { w := 4, a0 := 1, d0 := 1, I := [3, 5], J := [0] },
  { w := 10, a0 := 2, d0 := 1, I := [6], J := [0, 8] },
  { w := 4, a0 := 3, d0 := 1, I := [6], J := [0] },
  { w := 10, a0 := 3, d0 := 1, I := [6, 8], J := [0] }
]

private theorem hvalid_SA3_H6 : validTemplatesBool 6 3 8 templates_SA3_H6 = true := by decide
private theorem hchk_SA3_H6 :
    checkAndCostPatterns [2, 3, 5, 7] 3 150 (-200)
      (normalizeTerms false (expandTemplates 6 templates_SA3_H6)) = some 384 := by decide
private theorem hE_SA3_H6 : absSumCoeffs (expandTemplates 6 templates_SA3_H6) * 8 = 31504 := by decide

theorem sa3_H6_upper_3_over_4 :
    ∀ m : Nat, 1 ≤ m →
      ∀ N : Nat, 31505 * 210 ^ (770 * m) ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 6 3 N D y →
            4 * (m : Int) * sumR N (fun i => y [i]) ≤
              (3 * (m : Int) + 4) * (N : Int) * (D : Int) := by
  intro m hm N hN D y h
  have hup := certified_folner_upper_limit 6 3 8 [2, 3, 5, 7] false (by simp)
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> omega)
    (by decide) 150 200 (by decide) templates_SA3_H6 384 hvalid_SA3_H6 hchk_SA3_H6 m hm N
    (by
      rw [hE_SA3_H6]
      have hp : RookFolnerSA.listProd [2, 3, 5, 7] = 210 := rfl
      rw [hp]
      have hmax : max (8 + 1) (31504 + 1) = 31505 := rfl
      have hexp : 2 * (384 + 1) * m = 770 * m := by omega
      rw [hmax, hexp]
      exact hN) D y h
  apply scale_div_le (g := 50) (by decide)
  have hL : (50 : Int) * (4 * (m : Int) * sumR N (fun i => y [i])) =
      (200 : Int) * (m : Int) * sumR N (fun i => y [i]) := by
    have : (50 : Int) * 4 = 200 := rfl
    rw [← Int.mul_assoc, ← Int.mul_assoc, this]
  have hR : (50 : Int) * ((3 * (m : Int) + 4) * (N : Int) * (D : Int)) =
      (150 * (m : Int) + 200) * (N : Int) * (D : Int) := by
    have h1 : (50 : Int) * (3 * (m : Int) + 4) = 150 * (m : Int) + 200 := by omega
    rw [← Int.mul_assoc, ← Int.mul_assoc, h1]
  rw [hL, hR]; exact hup

/-- **First Unconditional Strict Round-3 vs Round-2 Separation on 5-APs (`H_5(N)`)**:
    `136 / 209 ≤ liminf SA_3(H_5(N)) / N ≤ limsup SA_3(H_5(N)) / N ≤ 7 / 10 < 52 / 73 = lim SA_2(H_5(N)) / N`. -/
theorem sa3_H5_strict_separation_from_sa2 :
    (∀ N : Nat, ∃ y, SARoundSymFeasible 5 3 N 209 y ∧
      sumR N (fun i => y [i]) = 136 * (N : Int)) ∧
    (∀ m : Nat, 1 ≤ m →
      ∀ N : Nat, 44857 * 210 ^ (2110 * m) ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 5 3 N D y →
            10 * (m : Int) * sumR N (fun i => y [i]) ≤
              (7 * (m : Int) + 10) * (N : Int) * (D : Int)) ∧
    (136 * 10 < 7 * 209 ∧ 7 * 73 < 52 * 10) :=
  ⟨fun N => ⟨rookY 5 3, rook_sa_lower_all_k_r 5 3 N (by decide)⟩,
   sa3_H5_upper_7_over_10,
   by decide⟩

/-- **First Unconditional Strict Round-3 vs Round-2 Separation on 6-APs (`H_6(N)`)**:
    `365 / 501 ≤ liminf SA_3(H_6(N)) / N ≤ limsup SA_3(H_6(N)) / N ≤ 3 / 4 < 105 / 136 = lim SA_2(H_6(N)) / N`. -/
theorem sa3_H6_strict_separation_from_sa2 :
    (∀ N : Nat, ∃ y, SARoundSymFeasible 6 3 N 501 y ∧
      sumR N (fun i => y [i]) = 365 * (N : Int)) ∧
    (∀ m : Nat, 1 ≤ m →
      ∀ N : Nat, 31505 * 210 ^ (770 * m) ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 6 3 N D y →
            4 * (m : Int) * sumR N (fun i => y [i]) ≤
              (3 * (m : Int) + 4) * (N : Int) * (D : Int)) ∧
    (365 * 4 < 3 * 501 ∧ 3 * 136 < 105 * 4) :=
  ⟨fun N => ⟨rookY 6 3, rook_sa_lower_all_k_r 6 3 N (by decide)⟩,
   sa3_H6_upper_3_over_4,
   by decide⟩

end SAFrontierExact
