-- SPDX-License-Identifier: Apache-2.0
import RookFolnerSA

/-! Third-round interval bound. No hypotheses of affine or shape symmetry
are imposed on the input. The symmetric pairs of templates implement
reflection before applying the existing interval averaging theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000
namespace Angle14
open RookFolnerSA SAHierarchyExact

def rows : List SATemplate := [
  { w := 438, a0 := 0, d0 := 3, I := [2, 5, 6], J := [] },
  { w := 486, a0 := 0, d0 := 5, I := [], J := [2, 3, 9] },
  { w := 486, a0 := 0, d0 := 5, I := [2, 3, 9], J := [] },
  { w := 34, a0 := 0, d0 := 6, I := [], J := [3, 7, 9] },
  { w := 108, a0 := 0, d0 := 7, I := [7, 8, 12], J := [] },
  { w := 408, a0 := 0, d0 := 9, I := [10, 12, 18], J := [] },
  { w := 408, a0 := 0, d0 := 9, I := [12, 18], J := [16] },
  { w := 108, a0 := 0, d0 := 10, I := [], J := [11, 14, 16] },
  { w := 108, a0 := 0, d0 := 11, I := [], J := [6, 10, 18] },
  { w := 54, a0 := 0, d0 := 12, I := [1, 3, 24], J := [] },
  { w := 54, a0 := 0, d0 := 15, I := [], J := [6, 7, 9] },
  { w := 280, a0 := 0, d0 := 15, I := [], J := [12, 14, 18] },
  { w := 280, a0 := 0, d0 := 15, I := [], J := [12, 16, 18] },
  { w := 54, a0 := 0, d0 := 15, I := [], J := [21, 23, 24] },
  { w := 837, a0 := 1, d0 := 3, I := [4], J := [0, 8] },
  { w := 574, a0 := 1, d0 := 4, I := [], J := [0, 6, 8] },
  { w := 9523, a0 := 2, d0 := 1, I := [2], J := [0, 1] },
  { w := 330, a0 := 2, d0 := 2, I := [0, 6], J := [1] },
  { w := 574, a0 := 2, d0 := 3, I := [0, 6, 8], J := [] },
  { w := 179, a0 := 2, d0 := 3, I := [5], J := [0, 10] },
  { w := 1478, a0 := 2, d0 := 5, I := [], J := [0, 3, 9] },
  { w := 108, a0 := 2, d0 := 6, I := [14], J := [0, 7] },
  { w := 1920, a0 := 3, d0 := 3, I := [0, 2, 9], J := [] },
  { w := 250, a0 := 3, d0 := 3, I := [0, 4, 9], J := [] },
  { w := 108, a0 := 4, d0 := 7, I := [], J := [0, 12, 14] },
  { w := 1095, a0 := 5, d0 := 1, I := [6], J := [0, 12] },
  { w := 341, a0 := 5, d0 := 2, I := [7], J := [0, 14] },
  { w := 574, a0 := 6, d0 := 1, I := [0, 2, 8], J := [] },
  { w := 54, a0 := 6, d0 := 1, I := [6], J := [18, 30] },
  { w := 1816, a0 := 6, d0 := 1, I := [8], J := [0, 4] },
  { w := 658, a0 := 6, d0 := 3, I := [], J := [0, 3, 4] },
  { w := 908, a0 := 6, d0 := 3, I := [0, 8, 9], J := [] },
  { w := 250, a0 := 6, d0 := 3, I := [8, 12], J := [0] },
  { w := 108, a0 := 6, d0 := 5, I := [16], J := [0, 8] },
  { w := 54, a0 := 6, d0 := 12, I := [6, 27, 29], J := [] },
  { w := 108, a0 := 8, d0 := 3, I := [14], J := [0, 7] },
  { w := 108, a0 := 8, d0 := 11, I := [], J := [12, 20, 24] },
  { w := 108, a0 := 10, d0 := 10, I := [], J := [14, 16, 19] },
  { w := 108, a0 := 12, d0 := 2, I := [0, 11, 14], J := [] },
  { w := 658, a0 := 12, d0 := 2, I := [12], J := [21, 30] },
  { w := 108, a0 := 12, d0 := 7, I := [], J := [16, 18, 30] },
  { w := 408, a0 := 12, d0 := 9, I := [12, 18], J := [14] },
  { w := 408, a0 := 12, d0 := 9, I := [12, 18, 20], J := [] },
  { w := 108, a0 := 14, d0 := 2, I := [16, 19, 30], J := [] },
  { w := 658, a0 := 14, d0 := 2, I := [18], J := [0, 9] },
  { w := 108, a0 := 14, d0 := 5, I := [14], J := [22, 30] },
  { w := 108, a0 := 16, d0 := 3, I := [16], J := [23, 30] },
  { w := 108, a0 := 16, d0 := 6, I := [16], J := [23, 30] },
  { w := 108, a0 := 16, d0 := 7, I := [18, 22, 23], J := [] },
  { w := 658, a0 := 18, d0 := 3, I := [], J := [26, 27, 30] },
  { w := 250, a0 := 18, d0 := 3, I := [18, 22], J := [30] },
  { w := 908, a0 := 18, d0 := 3, I := [21, 22, 30], J := [] },
  { w := 1478, a0 := 18, d0 := 5, I := [], J := [21, 27, 30] },
  { w := 34, a0 := 18, d0 := 6, I := [], J := [21, 23, 27] },
  { w := 486, a0 := 20, d0 := 5, I := [], J := [21, 27, 28] },
  { w := 486, a0 := 20, d0 := 5, I := [21, 27, 28], J := [] },
  { w := 341, a0 := 21, d0 := 2, I := [23], J := [16, 30] },
  { w := 250, a0 := 21, d0 := 3, I := [21, 26, 30], J := [] },
  { w := 1920, a0 := 21, d0 := 3, I := [21, 28, 30], J := [] },
  { w := 574, a0 := 21, d0 := 4, I := [], J := [22, 24, 30] },
  { w := 1816, a0 := 22, d0 := 1, I := [22], J := [26, 30] },
  { w := 574, a0 := 22, d0 := 1, I := [22, 28, 30], J := [] },
  { w := 54, a0 := 22, d0 := 1, I := [24], J := [0, 12] },
  { w := 574, a0 := 22, d0 := 3, I := [22, 24, 30], J := [] },
  { w := 179, a0 := 22, d0 := 3, I := [25], J := [20, 30] },
  { w := 1095, a0 := 23, d0 := 1, I := [24], J := [18, 30] },
  { w := 837, a0 := 23, d0 := 3, I := [26], J := [22, 30] },
  { w := 330, a0 := 24, d0 := 2, I := [24, 30], J := [29] },
  { w := 438, a0 := 24, d0 := 3, I := [24, 25, 28], J := [] },
  { w := 9523, a0 := 26, d0 := 1, I := [28], J := [29, 30] }
]

private theorem valid : validTemplatesBool 3 3 30 rows = true := by decide
private theorem checked :
    checkAndCostPatterns [2, 3, 5, 7, 11, 23] 3 15552 (-40330)
      (normalizeTerms true (expandTemplates 3 rows)) = some 199668 := by decide
private theorem size : absSumCoeffs (expandTemplates 3 rows) * 30 = 29464800 := by decide

/-- For fixed m, every sufficiently long interval has normalized value at most
7776/20165 + 1/m. The displayed threshold is only for the proof of convergence. -/
theorem interval_upper (m : Nat) (hm : 1 ≤ m) (N : Nat)
    (hN : 29464801 * 53130 ^ (399338 * m) ≤ N)
    (D : Nat) (y : List Nat → Int) (hy : SARoundSymFeasible 3 3 N D y) :
    20165 * (m : Int) * sumR N (fun i => y [i]) ≤
      (7776 * (m : Int) + 20165) * (N : Int) * (D : Int) := by
  have hu := certified_folner_upper_limit 3 3 30 [2, 3, 5, 7, 11, 23] true
    (fun _ => ⟨rfl, by decide⟩)
    (by intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
    (by decide) 15552 40330 (by decide) rows 199668 valid checked m hm N
    (by rw [size]; exact hN) D y hy
  apply Int.le_of_mul_le_mul_left _ (show (0 : Int) < 2 by decide)
  have h₁ : (2 : Int) * 20165 = 40330 := rfl
  have h₂ : (2 : Int) * (7776 * (m : Int) + 20165) = 15552 * (m : Int) + 40330 := by omega
  have hL : (2 : Int) * (20165 * (m : Int) * sumR N (fun i => y [i])) =
      (40330 : Int) * (m : Int) * sumR N (fun i => y [i]) := by
    rw [← Int.mul_assoc, ← Int.mul_assoc, h₁]
  have hR : (2 : Int) * ((7776 * (m : Int) + 20165) * (N : Int) * (D : Int)) =
      (15552 * (m : Int) + 40330) * (N : Int) * (D : Int) := by
    rw [← Int.mul_assoc, ← Int.mul_assoc, h₂]
  rw [hL, hR]
  exact hu

theorem strict_improvement :
    8 * 13 < 5 * 21 ∧ 53 * 13 < 5 * 138 ∧
    5 * 2475 < 952 * 13 ∧ 19040 * 2475 = 952 * 49500 ∧
    952 * 20165 < 7776 * 2475 ∧ 7776 * 487 < 188 * 20165 := by decide

#print axioms interval_upper
#print axioms strict_improvement
end Angle14
