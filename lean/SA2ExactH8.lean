import RookFolnerSA

/-!
# Exact Zero-Gap Round-2 Sherali-Adams Limit on 8-APs: `lim SA_2(H_8(N)) / N = 301 / 358` (`v0.21.0`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard Lean 4.35.0
axioms (`[propext, Classical.choice, Quot.sound]`).

Closes `k = 8` (`301 / 358`) via 30 compact templates over the 6-dimensional multiplicative Følner
box `[2, 3, 5, 7, 11, 13]` (`M = 14`, `max_w = 98`, `cost = 10552`, `E = 714000`), completing
the unbroken 8-progression exact Round-2 staircase `k = 3, 4, 5, 6, 7, 8, 9, 10`
(`6/13, 21/34, 52/73, 105/136, 186/229, 301/358, 456/529, 657/748`) matching
`R(k, 2) = (k - 1)(k^2 - 3k + 3) / (k^3 - 3k^2 + 5k - 2)` with zero gap.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

namespace SA2ExactH8

open SAHierarchyExact RookFolnerSA

private theorem scale_div_le {g : Int} (hg : 0 < g) {a b : Int}
    (h : g * a ≤ g * b) : a ≤ b :=
  Int.le_of_mul_le_mul_left h hg

def templates_SA2_H8 : List SATemplate := [
  { w := 9, a0 := 0, d0 := 2, I := [0, 2], J := [] },
  { w := 59, a0 := 0, d0 := 2, I := [0, 10], J := [] },
  { w := 26, a0 := 0, d0 := 2, I := [0, 14], J := [] },
  { w := 52, a0 := 0, d0 := 2, I := [2, 4], J := [] },
  { w := 6, a0 := 0, d0 := 2, I := [2, 6], J := [] },
  { w := 72, a0 := 0, d0 := 2, I := [2, 8], J := [] },
  { w := 17, a0 := 0, d0 := 2, I := [4, 6], J := [] },
  { w := 59, a0 := 0, d0 := 2, I := [4, 14], J := [] },
  { w := 72, a0 := 0, d0 := 2, I := [6, 12], J := [] },
  { w := 17, a0 := 0, d0 := 2, I := [8, 10], J := [] },
  { w := 6, a0 := 0, d0 := 2, I := [8, 12], J := [] },
  { w := 52, a0 := 0, d0 := 2, I := [10, 12], J := [] },
  { w := 9, a0 := 0, d0 := 2, I := [12, 14], J := [] },
  { w := 13, a0 := 0, d0 := 2, I := [6], J := [1] },
  { w := 13, a0 := 0, d0 := 2, I := [6], J := [3] },
  { w := 98, a0 := 0, d0 := 2, I := [6], J := [5] },
  { w := 98, a0 := 0, d0 := 2, I := [6], J := [7] },
  { w := 26, a0 := 0, d0 := 2, I := [6], J := [9] },
  { w := 63, a0 := 0, d0 := 2, I := [8], J := [3] },
  { w := 98, a0 := 0, d0 := 2, I := [8], J := [5] },
  { w := 98, a0 := 0, d0 := 2, I := [8], J := [7] },
  { w := 98, a0 := 0, d0 := 2, I := [8], J := [9] },
  { w := 85, a0 := 0, d0 := 2, I := [8], J := [11] },
  { w := 85, a0 := 0, d0 := 2, I := [8], J := [13] },
  { w := 9, a0 := 0, d0 := 2, I := [10], J := [5] },
  { w := 85, a0 := 0, d0 := 2, I := [], J := [1, 9] },
  { w := 85, a0 := 0, d0 := 2, I := [], J := [3, 9] },
  { w := 85, a0 := 0, d0 := 2, I := [], J := [5, 9] },
  { w := 76, a0 := 0, d0 := 2, I := [], J := [5, 11] },
  { w := 13, a0 := 0, d0 := 2, I := [], J := [5, 13] }
]

private theorem hvalid_SA2_H8 : validTemplatesBool 8 2 14 templates_SA2_H8 = true := by decide
private theorem hchk_SA2_H8 :
    checkAndCostPatterns [2, 3, 5, 7, 11, 13] 2 2408 (-2864)
      (normalizeTerms false (expandTemplates 8 templates_SA2_H8)) = some 10552 := by decide
private theorem hE_SA2_H8 : absSumCoeffs (expandTemplates 8 templates_SA2_H8) * 14 = 714000 := by decide

/-- **EXACT ZERO-GAP LIMIT `lim_{N → ∞} SA_2(H_8(N)) / N = 301 / 358`:**
    Matches `R(8, 2) = 7 * B(6, 2) / B(7, 3) = 301 / 358` identically. -/
theorem sa2_H8_exact_limit_301_over_358 :
    (∀ N : Nat, ∃ y, SARoundSymFeasible 8 2 N 358 y ∧
      sumR N (fun i => y [i]) = 301 * (N : Int)) ∧
    (∀ m : Nat, 1 ≤ m →
      ∀ N : Nat, 714001 * 30030 ^ (21106 * m) ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 8 2 N D y →
            358 * (m : Int) * sumR N (fun i => y [i]) ≤
              (301 * (m : Int) + 358) * (N : Int) * (D : Int)) := by
  constructor
  · intro N
    have hlow := rook_sa_lower_all_k_r 8 2 N (by decide)
    exact ⟨rookY 8 2, hlow⟩
  · intro m hm N hN D y hy
    have hup := certified_folner_upper_limit 8 2 14 [2, 3, 5, 7, 11, 13] false (by simp)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
      (by decide) 2408 2864 (by decide) templates_SA2_H8 10552 hvalid_SA2_H8 hchk_SA2_H8 m hm N
      (by
        rw [hE_SA2_H8]
        have hp : RookFolnerSA.listProd [2, 3, 5, 7, 11, 13] = 30030 := rfl
        rw [hp]
        have hmax : max (14 + 1) (714000 + 1) = 714001 := rfl
        have hexp : 2 * (10552 + 1) * m = 21106 * m := by omega
        rw [hmax, hexp]
        exact hN) D y hy
    apply scale_div_le (g := 8) (by decide)
    have hL : (8 : Int) * (358 * (m : Int) * sumR N (fun i => y [i])) =
        (2864 : Int) * (m : Int) * sumR N (fun i => y [i]) := by
      have : (8 : Int) * 358 = 2864 := rfl
      rw [← Int.mul_assoc, ← Int.mul_assoc, this]
    have hR : (8 : Int) * ((301 * (m : Int) + 358) * (N : Int) * (D : Int)) =
        (2408 * (m : Int) + 2864) * (N : Int) * (D : Int) := by
      have h1 : (8 : Int) * (301 * (m : Int) + 358) = 2408 * (m : Int) + 2864 := by omega
      rw [← Int.mul_assoc, ← Int.mul_assoc, h1]
    rw [hL, hR]; exact hup

end SA2ExactH8
