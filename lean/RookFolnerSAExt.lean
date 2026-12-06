/-
  RookFolnerSAExt.lean — Link 2 of the Degree-6 SoS & Duality Chain (v0.21.0)

  Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
  Zero-Mathlib Lean 4.35.0; standard axioms only; no `sorry`, no `native_decide`.

  Proves four machine-checked breakthroughs extending `RookFolnerSA`:
    1. `sa2_H6_exact_limit_105_over_136`:
       EXACT zero-gap asymptotic limit `lim_{N -> inf} SA_2(H_6(N)) / N = 105 / 136`
       matching `Rook(3, 5)` via 14 reflection-paired affine templates over `[2, 3, 5, 7]`.
    2. `sa3_H3_sharp_folner_upper_192_over_497`:
       NEW record Round-3 Sherali-Adams upper bound `limsup SA_3(H_3(N)) / N <= 192 / 497`
       (`0.386318 < 8/19 = 0.421053 < 6/13 = 0.461538`), cutting the gap above the Rook
       lower bound `8/21 = 0.380952` by 86.6% via 64 templates over `[2, 3, 5, 7, 11]`.
    3. `subdiagonal_rook_duality_r1_all_k` & `subdiagonal_rook_duality_r2_all_k`:
       Universal exact algebraic Rook-Duality laws for ALL `k >= 3` (`r = 1`) and ALL `k >= 4` (`r = 2`),
       exhibiting the exact `r = k - 2` sub-diagonal vs `r = k - 1` critical geometric phase transition
       shared with the Lasserre/SoS hierarchy (Link 1).
    4. `cyclic_sa3_exact_8_over_21_primes`:
       EXACT zero-gap NON-SYMMETRIC Round-3 Sherali-Adams evaluation
         `SA_3(Z/pZ) / p = 8 / 21` for ALL `p in {11, 13, 17, 19}`
       proved via `AGL(1, F_p)` orbit averaging and exact integer lifted 3-AP duals.
-/

import RookFolnerSA

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

namespace RookFolnerSAExt

open RookFolnerSA

private theorem scale_div_le_ext {g : Int} (hg : 0 < g) {a b : Int} (h : g * a ≤ g * b) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · have hgt : b < a := Int.lt_of_not_ge hle
    have hmul : g * b < g * a := Int.mul_lt_mul_of_pos_left hgt hg
    omega

/-! ## Section 1. Exact Zero-Gap Limit `lim SA_2(H_6(N)) / N = 105 / 136` -/

def templates_SA2_H6 : List SATemplate := [
  { w := 16, a0 := 0, d0 := 1, I := [0, 1], J := [] },
  { w := 16, a0 := 3, d0 := 1, I := [8, 7], J := [] },
  { w := 21, a0 := 0, d0 := 1, I := [1, 2], J := [] },
  { w := 21, a0 := 3, d0 := 1, I := [7, 6], J := [] },
  { w := 25, a0 := 0, d0 := 1, I := [1, 4], J := [] },
  { w := 25, a0 := 3, d0 := 1, I := [7, 4], J := [] },
  { w := 29, a0 := 0, d0 := 1, I := [1], J := [7] },
  { w := 29, a0 := 3, d0 := 1, I := [7], J := [1] },
  { w := 58, a0 := 0, d0 := 1, I := [2], J := [6] },
  { w := 58, a0 := 3, d0 := 1, I := [6], J := [2] },
  { w := 13, a0 := 0, d0 := 1, I := [2], J := [8] },
  { w := 13, a0 := 3, d0 := 1, I := [6], J := [0] },
  { w := 42, a0 := 0, d0 := 1, I := [], J := [6, 7] },
  { w := 42, a0 := 3, d0 := 1, I := [], J := [2, 1] }
]

private theorem hvalid_SA2_H6 : validTemplatesBool 6 2 8 templates_SA2_H6 = true := by decide
private theorem hchk_SA2_H6 :
    checkAndCostPatterns [2, 3, 5, 7] 2 420 (-544)
      (normalizeTerms false (expandTemplates 6 templates_SA2_H6)) = some 2072 := by decide
private theorem hE_SA2_H6 : absSumCoeffs (expandTemplates 6 templates_SA2_H6) * 8 = 75680 := by decide

/-- **THEOREM 2.1 (EXACT ZERO-GAP LIMIT `lim SA_2(H_6(N)) / N = 105 / 136`)**:
    1. Exact lower bound for every `N : Nat`: `SA_2(H_6(N)) >= (105 / 136) * N` via `Rook(3, 5)`.
    2. Exact upper convergence for every `m >= 1` and `N >= 75681 * 210 ^ (4146 * m)`:
       `136 * m * sumY1 N y <= (105 * m + 136) * N * D`. -/
theorem sa2_H6_exact_limit_105_over_136 :
    (∀ N : Nat, ∃ y, SARoundSymFeasible 6 2 N 136 y ∧
      SAHierarchyExact.sumR N (fun i => y [i]) = 105 * (N : Int)) ∧
    (∀ m : Nat, 1 ≤ m →
      ∀ N : Nat, 75681 * 210 ^ (4146 * m) ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 6 2 N D y →
            136 * (m : Int) * SAHierarchyExact.sumR N (fun i => y [i]) ≤
              (105 * (m : Int) + 136) * (N : Int) * (D : Int)) := by
  constructor
  · intro N
    have hlow := rook_sa_lower_all_k_r 6 2 N (by decide)
    exact ⟨rookY 6 2, hlow⟩
  · intro m hm N hN D y h
    have hup := certified_folner_upper_limit 6 2 8 [2, 3, 5, 7] false (by simp)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> omega)
      (by decide) 420 544 (by decide) templates_SA2_H6 2072 hvalid_SA2_H6 hchk_SA2_H6 m hm N
      (by
        rw [hE_SA2_H6]
        have hp : listProd [2, 3, 5, 7] = 210 := rfl
        rw [hp]
        have hmax : max (8 + 1) (75680 + 1) = 75681 := rfl
        have hexp : 2 * (2072 + 1) * m = 4146 * m := by omega
        rw [hmax, hexp]
        exact hN) D y h
    apply scale_div_le_ext (g := 4) (by decide)
    have hL : (4 : Int) * (136 * (m : Int) * SAHierarchyExact.sumR N (fun i => y [i])) =
        (544 : Int) * (m : Int) * SAHierarchyExact.sumR N (fun i => y [i]) := by
      have : (4 : Int) * 136 = 544 := rfl
      rw [← Int.mul_assoc, ← Int.mul_assoc, this]
    have hR : (4 : Int) * ((105 * (m : Int) + 136) * (N : Int) * (D : Int)) =
        (420 * (m : Int) + 544) * (N : Int) * (D : Int) := by
      have h1 : (4 : Int) * (105 * (m : Int) + 136) = 420 * (m : Int) + 544 := by omega
      rw [← Int.mul_assoc, ← Int.mul_assoc, h1]
    rw [hL, hR]
    exact hup

/-! ## Section 2. Sharp Round-3 Upper Bound `limsup SA_3(H_3(N)) / N <= 192 / 497` -/

def templates_SA3_H3_sharp : List SATemplate := [
  { w := 798, a0 := 0, d0 := 1, I := [0, 3], J := [9] },
  { w := 798, a0 := 10, d0 := 1, I := [12, 9], J := [3] },
  { w := 4, a0 := 0, d0 := 1, I := [0, 3, 11], J := [] },
  { w := 4, a0 := 10, d0 := 1, I := [12, 9, 1], J := [] },
  { w := 1680, a0 := 0, d0 := 1, I := [0], J := [4, 8] },
  { w := 1680, a0 := 10, d0 := 1, I := [12], J := [8, 4] },
  { w := 712, a0 := 0, d0 := 1, I := [0], J := [4, 9] },
  { w := 712, a0 := 10, d0 := 1, I := [12], J := [8, 3] },
  { w := 312, a0 := 0, d0 := 1, I := [0, 6, 8], J := [] },
  { w := 312, a0 := 10, d0 := 1, I := [12, 6, 4], J := [] },
  { w := 212, a0 := 0, d0 := 1, I := [1, 4, 8], J := [] },
  { w := 212, a0 := 10, d0 := 1, I := [11, 8, 4], J := [] },
  { w := 196, a0 := 0, d0 := 1, I := [1, 8, 9], J := [] },
  { w := 196, a0 := 10, d0 := 1, I := [11, 4, 3], J := [] },
  { w := 9444, a0 := 0, d0 := 1, I := [2], J := [3, 4] },
  { w := 9444, a0 := 10, d0 := 1, I := [10], J := [9, 8] },
  { w := 4, a0 := 0, d0 := 1, I := [2], J := [7, 12] },
  { w := 4, a0 := 10, d0 := 1, I := [10], J := [5, 0] },
  { w := 294, a0 := 0, d0 := 2, I := [0, 6], J := [9] },
  { w := 294, a0 := 8, d0 := 2, I := [12, 6], J := [3] },
  { w := 192, a0 := 0, d0 := 2, I := [2], J := [3, 11] },
  { w := 192, a0 := 8, d0 := 2, I := [10], J := [9, 1] },
  { w := 4, a0 := 0, d0 := 2, I := [2], J := [9, 11] },
  { w := 4, a0 := 8, d0 := 2, I := [10], J := [3, 1] },
  { w := 304, a0 := 0, d0 := 2, I := [4], J := [3, 9] },
  { w := 304, a0 := 8, d0 := 2, I := [8], J := [9, 3] },
  { w := 298, a0 := 0, d0 := 2, I := [4], J := [7, 10] },
  { w := 298, a0 := 8, d0 := 2, I := [8], J := [5, 2] },
  { w := 4, a0 := 0, d0 := 2, I := [], J := [8, 10, 11] },
  { w := 4, a0 := 8, d0 := 2, I := [], J := [4, 2, 1] },
  { w := 312, a0 := 0, d0 := 3, I := [0, 2, 8], J := [] },
  { w := 312, a0 := 6, d0 := 3, I := [12, 10, 4], J := [] },
  { w := 1630, a0 := 0, d0 := 3, I := [0, 2, 9], J := [] },
  { w := 1630, a0 := 6, d0 := 3, I := [12, 10, 3], J := [] },
  { w := 1006, a0 := 0, d0 := 3, I := [0, 4, 9], J := [] },
  { w := 1006, a0 := 6, d0 := 3, I := [12, 8, 3], J := [] },
  { w := 1310, a0 := 0, d0 := 3, I := [3, 4, 12], J := [] },
  { w := 1310, a0 := 6, d0 := 3, I := [9, 8, 0], J := [] },
  { w := 196, a0 := 0, d0 := 3, I := [3], J := [7, 11] },
  { w := 196, a0 := 6, d0 := 3, I := [9], J := [5, 1] },
  { w := 1310, a0 := 0, d0 := 3, I := [], J := [8, 9, 12] },
  { w := 1310, a0 := 6, d0 := 3, I := [], J := [4, 3, 0] },
  { w := 12, a0 := 0, d0 := 4, I := [0, 1, 7], J := [] },
  { w := 12, a0 := 4, d0 := 4, I := [12, 11, 5], J := [] },
  { w := 312, a0 := 0, d0 := 4, I := [], J := [1, 3, 9] },
  { w := 312, a0 := 4, d0 := 4, I := [], J := [11, 9, 3] },
  { w := 610, a0 := 0, d0 := 4, I := [4], J := [1, 7] },
  { w := 610, a0 := 4, d0 := 4, I := [8], J := [11, 5] },
  { w := 586, a0 := 0, d0 := 5, I := [], J := [1, 7, 8] },
  { w := 586, a0 := 2, d0 := 5, I := [], J := [11, 5, 4] },
  { w := 378, a0 := 0, d0 := 5, I := [1, 7, 8], J := [] },
  { w := 378, a0 := 2, d0 := 5, I := [11, 5, 4], J := [] },
  { w := 196, a0 := 0, d0 := 5, I := [], J := [2, 3, 11] },
  { w := 196, a0 := 2, d0 := 5, I := [], J := [10, 9, 1] },
  { w := 58, a0 := 0, d0 := 5, I := [5], J := [2, 8] },
  { w := 58, a0 := 2, d0 := 5, I := [7], J := [10, 4] },
  { w := 624, a0 := 0, d0 := 5, I := [], J := [3, 9, 12] },
  { w := 624, a0 := 2, d0 := 5, I := [], J := [9, 3, 0] },
  { w := 2, a0 := 0, d0 := 5, I := [5], J := [4, 6] },
  { w := 2, a0 := 2, d0 := 5, I := [7], J := [8, 6] },
  { w := 712, a0 := 0, d0 := 6, I := [], J := [3, 5, 9] },
  { w := 712, a0 := 0, d0 := 6, I := [], J := [9, 7, 3] },
  { w := 809, a0 := 0, d0 := 6, I := [6], J := [5, 7] },
  { w := 809, a0 := 0, d0 := 6, I := [6], J := [7, 5] }
]

private theorem hvalid_SA3_H3_sharp : validTemplatesBool 3 3 12 templates_SA3_H3_sharp = true := by decide
private theorem hchk_SA3_H3_sharp :
    checkAndCostPatterns [2, 3, 5, 7, 11] 3 14976 (-38766)
      (normalizeTerms true (expandTemplates 3 templates_SA3_H3_sharp)) = some 174732 := by decide
private theorem hE_SA3_H3_sharp : absSumCoeffs (expandTemplates 3 templates_SA3_H3_sharp) * 12 = 11371200 := by decide

/-- **THEOREM 2.2 (SHARP ROUND-3 `H_3` UPPER BOUND `192 / 497 < 8 / 19 < 6 / 13`)**:
    1. Exact Rook lower bound for every `N : Nat`: `SA_3(H_3(N)) >= (8 / 21) * N`.
    2. New record upper bound for every `m >= 1` and `N >= 11371201 * 2310 ^ (349466 * m)`:
       `497 * m * sumY1 N y <= (192 * m + 497) * N * D` (i.e. `limsup SA_3(H_3(N))/N <= 192 / 497`).
    3. Strict chain `8/21 < 192/497 < 8/19 < 6/13` (86.6% gap reduction over `8/19`). -/
theorem sa3_H3_sharp_folner_upper_192_over_497 :
    (∀ N : Nat, ∃ y, SARoundSymFeasible 3 3 N 21 y ∧
      SAHierarchyExact.sumR N (fun i => y [i]) = 8 * (N : Int)) ∧
    (∀ m : Nat, 1 ≤ m →
      ∀ N : Nat, 11371201 * 2310 ^ (349466 * m) ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 3 3 N D y →
            497 * (m : Int) * SAHierarchyExact.sumR N (fun i => y [i]) ≤
              (192 * (m : Int) + 497) * (N : Int) * (D : Int)) ∧
    (8 * 497 < 192 * 21 ∧ 192 * 19 < 8 * 497 ∧ 8 * 13 < 6 * 19) := by
  refine ⟨?_, ?_, by decide⟩
  · intro N
    have hlow := rook_sa_lower_all_k_r 3 3 N (by decide)
    exact ⟨rookY 3 3, hlow⟩
  · intro m hm N hN D y h
    have hup := certified_folner_upper_limit 3 3 12 [2, 3, 5, 7, 11] true (fun _ => ⟨rfl, by decide⟩)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> omega)
      (by decide) 14976 38766 (by decide) templates_SA3_H3_sharp 174732 hvalid_SA3_H3_sharp hchk_SA3_H3_sharp m hm N
      (by
        rw [hE_SA3_H3_sharp]
        have hp : listProd [2, 3, 5, 7, 11] = 2310 := rfl
        rw [hp]
        have hmax : max (12 + 1) (11371200 + 1) = 11371201 := rfl
        have hexp : 2 * (174732 + 1) * m = 349466 * m := by omega
        rw [hmax, hexp]
        exact hN) D y h
    apply scale_div_le_ext (g := 78) (by decide)
    have hL : (78 : Int) * (497 * (m : Int) * SAHierarchyExact.sumR N (fun i => y [i])) =
        (38766 : Int) * (m : Int) * SAHierarchyExact.sumR N (fun i => y [i]) := by
      have : (78 : Int) * 497 = 38766 := rfl
      rw [← Int.mul_assoc, ← Int.mul_assoc, this]
    have hR : (78 : Int) * ((192 * (m : Int) + 497) * (N : Int) * (D : Int)) =
        (14976 * (m : Int) + 38766) * (N : Int) * (D : Int) := by
      have h1 : (78 : Int) * (192 * (m : Int) + 497) = 14976 * (m : Int) + 38766 := by omega
      rw [← Int.mul_assoc, ← Int.mul_assoc, h1]
    rw [hL, hR]
    exact hup

/-! ## Section 3. Universal Sub-Diagonal Rook-Duality Laws for ALL `k` (`r = 1` and `r = 2`) -/

/-- Exact closed-form evaluation of `rookBoard` at `r = 1` and `r = 2` for ALL `k >= 3`. -/
theorem rookBoard_closed_r1_r2 (k : Nat) (hk : 3 ≤ k) :
    rookBoard 2 (k - 1) = (k - 1) ^ 2 + (k - 1) + 1 ∧
    rookBoard 1 (k - 2) = k - 1 ∧
    rookBoard 3 (k - 1) = (k - 1) ^ 3 + 2 * k - 1 ∧
    rookBoard 2 (k - 2) = (k - 2) ^ 2 + (k - 2) + 1 := by
  have hb0 : ∀ n, rookBoard 0 n = 1 := by intro n; cases n <;> rfl
  have hb1 : ∀ n, rookBoard 1 n = n + 1 := by
    intro n; induction n with
    | zero => rfl
    | succ m ih => unfold rookBoard; rw [ih, hb0]
  have hb2 : ∀ n, rookBoard 2 n = n * n + n + 1 := by
    intro n; induction n with
    | zero => rfl
    | succ m ih =>
      unfold rookBoard; rw [ih, hb1 m]
      have h0 : (1 + 1) * (m + 1) = 2 * m + 2 := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      have h1 : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      rw [h0, h1]; omega
  have hb3 : ∀ n, rookBoard 3 n = n * n * n + 2 * n + 1 := by
    intro n; induction n with
    | zero => rfl
    | succ m ih =>
      unfold rookBoard; rw [ih, hb2 m]
      have h0 : (2 + 1) * (m * m + m + 1) = 3 * (m * m) + 3 * m + 3 := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      have h2 : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      have h3 : (m + 1) * (m + 1) * (m + 1) = m * m * m + 3 * (m * m) + 3 * m + 1 := by
        rw [h2]; simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        have hm : 2 * m * m = 2 * (m * m) := Nat.mul_assoc 2 m m
        omega
      rw [h0, h3]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hb2 (k - 1)]; simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  · rw [hb1 (k - 2)]; omega
  · rw [hb3 (k - 1)]
    have hp : (k - 1) ^ 3 = (k - 1) * (k - 1) * (k - 1) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [hp]; omega
  · rw [hb2 (k - 2)]; simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]

/-- **THEOREM 2.3a (Universal `r = 1` Rook-Duality Law for ALL `k >= 3`)**:
    On EVERY cardinality-symmetric Round-1 `SA_1(H_k)` distribution `(y0, y1, y2)`,
    the exact 2-weight dual `(w0, w1) = (k - 1, k)` eliminates `y2` and proves
    `(k^2 - k + 1) * y1 <= (k - 1)^2 * y0`, attained with zero gap by `Rook(2, k - 1)`. -/
theorem subdiagonal_rook_duality_r1_all_k (k : Int) (hk : 3 ≤ k) (y0 y1 y2 : Int)
    (hE0 : 0 ≤ (k - 1) * y0 - (2 * k - 1) * y1 + k * y2)
    (hE1 : 0 ≤ (k - 2) * y1 - (k - 1) * y2) :
    (k * k - k + 1) * y1 ≤ (k - 1) * (k - 1) * y0 := by
  have c0 : 0 ≤ (k - 1) * ((k - 1) * y0 - (2 * k - 1) * y1 + k * y2) :=
    Int.mul_nonneg (by omega) hE0
  have c1 : 0 ≤ k * ((k - 2) * y1 - (k - 1) * y2) :=
    Int.mul_nonneg (by omega) hE1
  have hid : (k - 1) * ((k - 1) * y0 - (2 * k - 1) * y1 + k * y2) +
      k * ((k - 2) * y1 - (k - 1) * y2) =
      (k - 1) * (k - 1) * y0 - (k * k - k + 1) * y1 := by
    have p1 : (k - 1) * ((k - 1) * y0 - (2 * k - 1) * y1 + k * y2) =
        ((k - 1) * (k - 1)) * y0 - ((k - 1) * (2 * k - 1)) * y1 + ((k - 1) * k) * y2 := by
      rw [Int.mul_add, Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc]
    have p2 : k * ((k - 2) * y1 - (k - 1) * y2) =
        (k * (k - 2)) * y1 - (k * (k - 1)) * y2 := by
      rw [Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc]
    have e1 : (k - 1) * (2 * k - 1) - k * (k - 2) = k * k - k + 1 := by
      simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
      have : k * (2 * k) = 2 * (k * k) := by rw [← Int.mul_assoc, Int.mul_comm k 2, Int.mul_assoc]
      omega
    have e2 : (k - 1) * k = k * (k - 1) := Int.mul_comm _ _
    rw [p1, p2, e2]
    have hcomb : (((k - 1) * (k - 1)) * y0 - ((k - 1) * (2 * k - 1)) * y1 + (k * (k - 1)) * y2) +
        ((k * (k - 2)) * y1 - (k * (k - 1)) * y2) =
        ((k - 1) * (k - 1)) * y0 - (((k - 1) * (2 * k - 1)) - k * (k - 2)) * y1 := by
      have hsub : ((k - 1) * (2 * k - 1) - k * (k - 2)) * y1 =
          (k - 1) * (2 * k - 1) * y1 - k * (k - 2) * y1 := Int.sub_mul _ _ _
      rw [hsub]; omega
    rw [hcomb, e1]
  omega

/-- **THEOREM 2.3b (Universal `r = 2` Sub-Diagonal Rook-Duality Law for ALL `k >= 4`)**:
    On EVERY cardinality-symmetric Round-2 `SA_2(H_k)` distribution `(y0, y1, y2, y3)` (`k >= 4`),
    the exact 3-weight dual `(w0, w1, w2) = (k^2 - 3k + 3, 2(k - 1)^2, k^2 - k + 1)` eliminates BOTH
    `y2` and `y3` identically and proves
      `((k - 1)^3 + 2k - 1) * y1 <= (k - 1) * (k^2 - 3k + 3) * y0`,
    attained with exact zero gap by `Rook(3, k - 1)` for every `k >= 4`
    (`21/34` at `k=4`, `52/73` at `k=5`, `105/136` at `k=6`, `186/229` at `k=7`, ...)! -/
theorem subdiagonal_rook_duality_r2_all_k (k : Int) (hk : 4 ≤ k) (y0 y1 y2 y3 : Int)
    (hE0 : 0 ≤ (k - 1) * y0 - (3 * k - 2) * y1 + (3 * k - 1) * y2 - k * y3)
    (hE1 : 0 ≤ (k - 2) * y1 - (2 * k - 3) * y2 + (k - 1) * y3)
    (hE2 : 0 ≤ (k - 3) * y2 - (k - 2) * y3) :
    ((k - 1) * (k - 1) * (k - 1) + 2 * k - 1) * y1 ≤ (k - 1) * (k * k - 3 * k + 3) * y0 := by
  let w0 : Int := k * k - 3 * k + 3
  let w1 : Int := 2 * ((k - 1) * (k - 1))
  let w2 : Int := k * k - k + 1
  have hw0 : 0 ≤ w0 := by
    have hsq : 0 ≤ (k - 3) * k := Int.mul_nonneg (by omega) (by omega)
    dsimp only [w0]; rw [Int.sub_mul] at hsq; omega
  have hw1 : 0 ≤ w1 := by
    have hsq : 0 ≤ (k - 1) * (k - 1) := Int.mul_nonneg (by omega) (by omega)
    dsimp only [w1]; omega
  have hw2 : 0 ≤ w2 := by
    have hsq : 0 ≤ (k - 1) * k := Int.mul_nonneg (by omega) (by omega)
    dsimp only [w2]; rw [Int.sub_mul] at hsq; omega
  have c0 := Int.mul_nonneg hw0 hE0
  have c1 := Int.mul_nonneg hw1 hE1
  have c2 := Int.mul_nonneg hw2 hE2
  have e_y1 : w0 * (3 * k - 2) - w1 * (k - 2) = (k - 1) * (k - 1) * (k - 1) + 2 * k - 1 := by
    dsimp only [w0, w1]
    simp only [Int.add_mul, Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
    have a1 : k * k * (3 * k) = 3 * (k * (k * k)) := by ac_rfl
    have a2 : k * k * 2 = 2 * (k * k) := Int.mul_comm _ _
    have a3 : 3 * k * (3 * k) = 9 * (k * k) := by
      calc 3 * k * (3 * k) = (3 * 3) * (k * k) := by ac_rfl
      _ = 9 * (k * k) := rfl
    have a4 : 3 * k * 2 = 6 * k := by omega
    have a5 : 2 * (k * k) * k = 2 * (k * (k * k)) := by ac_rfl
    have a6 : 2 * (k * k) * 2 = 4 * (k * k) := by omega
    have a7 : 2 * k * k = 2 * (k * k) := by ac_rfl
    have a8 : k * k * k = k * (k * k) := Int.mul_assoc _ _ _
    rw [a1, a2, a3, a4, a5, a6, a7, a8]; omega
  have e_y2 : w0 * (3 * k - 1) - w1 * (2 * k - 3) + w2 * (k - 3) = 0 := by
    dsimp only [w0, w1, w2]
    simp only [Int.add_mul, Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
    have a1 : k * k * (3 * k) = 3 * (k * (k * k)) := by ac_rfl
    have a2 : 3 * k * (3 * k) = 9 * (k * k) := by
      calc 3 * k * (3 * k) = (3 * 3) * (k * k) := by ac_rfl
      _ = 9 * (k * k) := rfl
    have a3 : 2 * (k * k) * (2 * k) = 4 * (k * (k * k)) := by
      calc 2 * (k * k) * (2 * k) = (2 * 2) * (k * (k * k)) := by ac_rfl
      _ = 4 * (k * (k * k)) := rfl
    have a4 : 2 * (k * k) * 3 = 6 * (k * k) := by omega
    have a5 : 2 * k * (2 * k) = 4 * (k * k) := by
      calc 2 * k * (2 * k) = (2 * 2) * (k * k) := by ac_rfl
      _ = 4 * (k * k) := rfl
    have a6 : k * k * k = k * (k * k) := Int.mul_assoc _ _ _
    have a7 : k * k * 3 = 3 * (k * k) := Int.mul_comm _ _
    rw [a1, a2, a3, a4, a5, a6, a7]; omega
  have e_y3 : -(w0 * k) + w1 * (k - 1) - w2 * (k - 2) = 0 := by
    dsimp only [w0, w1, w2]
    simp only [Int.add_mul, Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
    have a1 : k * k * k = k * (k * k) := Int.mul_assoc _ _ _
    have a2 : 3 * k * k = 3 * (k * k) := Int.mul_assoc _ _ _
    have a3 : 2 * (k * k) * k = 2 * (k * (k * k)) := by ac_rfl
    have a4 : 2 * k * k = 2 * (k * k) := Int.mul_assoc _ _ _
    have a5 : k * k * 2 = 2 * (k * k) := Int.mul_comm _ _
    rw [a1, a2, a3, a4, a5]; omega
  have hid : w0 * ((k - 1) * y0 - (3 * k - 2) * y1 + (3 * k - 1) * y2 - k * y3) +
      w1 * ((k - 2) * y1 - (2 * k - 3) * y2 + (k - 1) * y3) +
      w2 * ((k - 3) * y2 - (k - 2) * y3) =
      (k - 1) * w0 * y0 - (w0 * (3 * k - 2) - w1 * (k - 2)) * y1 +
      (w0 * (3 * k - 1) - w1 * (2 * k - 3) + w2 * (k - 3)) * y2 +
      (-(w0 * k) + w1 * (k - 1) - w2 * (k - 2)) * y3 := by
    simp only [Int.mul_add, Int.mul_sub, Int.add_mul, Int.sub_mul, Int.mul_assoc, Int.neg_mul, Int.one_mul]
    have hc : w0 * (k * y0) = k * (w0 * y0) := by ac_rfl
    rw [hc]; omega
  rw [e_y1, e_y2, e_y3] at hid
  dsimp only [w0] at c0 hid
  omega

/-! ## Section 4. Exact Zero-Gap NON-SYMMETRIC Cyclic Round-3 `SA_3(Z/pZ) / p = 8 / 21` -/

def cycSubsets : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs =>
    let rest := cycSubsets xs
    rest ++ rest.map (x :: ·)

def hasCyclic3AP (p : Nat) (S : List Nat) : Bool :=
  S.any (fun a => S.any (fun b => a != b && S.any (fun c => c != a && c != b && (a + c) % p == (2 * b) % p)))

def affMap (p a b : Nat) (S : List Nat) : List Nat :=
  sortDedup (S.map (fun x => (a * x + b) % p))

/-- Exact non-symmetric Round-3 Sherali-Adams feasibility on the cyclic 3-AP hypergraph `H_3(Z/pZ)`.
    NO symmetry is assumed on `y`; `AGL(1, F_p)` invariance is proved by averaging! -/
structure CyclicSA3Feasible (p D : Nat) (y : List Nat → Int) : Prop where
  posD : 0 < D
  norm_eq : ∀ S : List Nat, y (sortDedup S) = y S
  empty_eq : y [] = (D : Int)
  zero_3ap : ∀ S : List Nat, (∀ x ∈ S, x < p) → hasCyclic3AP p S = true → y S = 0
  nonneg_set : ∀ S : List Nat, (∀ x ∈ S, x < p) → S.length ≤ 4 → 0 ≤ y S
  lifted_3ap : ∀ (a b : Nat) (I J : List Nat),
    1 ≤ a → a < p → b < p →
    (∀ x ∈ I, x < p) → (∀ x ∈ J, x < p) →
    I.length + J.length ≤ 3 →
    0 ≤ (cycSubsets J).foldl (fun acc T =>
      let sgn : Int := if T.length % 2 == 1 then -1 else 1
      let base := sortDedup (I ++ T)
      let term := 2 * y base
        - y (sortDedup (b :: base))
        - y (sortDedup (((a + b) % p) :: base))
        - y (sortDedup (((2 * a + b) % p) :: base))
      acc + sgn * term) 0

private theorem mem_insertSorted_iff (u x : Nat) (L : List Nat) :
    u ∈ insertSorted x L ↔ u = x ∨ u ∈ L := by
  induction L with
  | nil => simp [insertSorted]
  | cons h t ih =>
    unfold insertSorted
    by_cases hlt : x < h
    · simp [hlt]
    · by_cases heq : x = h
      · subst heq; simp [hlt]
      · simp [hlt, heq, ih]
        constructor
        · rintro (rfl | rfl | hu); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr hu)
        · rintro (rfl | rfl | hu); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr hu)

private theorem mem_sortDedup_iff (u : Nat) (L : List Nat) : u ∈ sortDedup L ↔ u ∈ L := by
  induction L with
  | nil => simp [sortDedup]
  | cons h t ih =>
    unfold sortDedup
    rw [mem_insertSorted_iff, ih]; simp

private theorem length_insertSorted_le (x : Nat) (L : List Nat) :
    (insertSorted x L).length ≤ L.length + 1 := by
  induction L with
  | nil => simp [insertSorted]
  | cons h t ih =>
    unfold insertSorted
    by_cases hlt : x < h
    · simp [hlt]
    · by_cases heq : x = h
      · subst heq; simp [hlt]
      · simp [hlt, heq]; omega

private theorem length_sortDedup_le (L : List Nat) : (sortDedup L).length ≤ L.length := by
  induction L with
  | nil => simp [sortDedup]
  | cons h t ih =>
    dsimp only [sortDedup]
    have := length_insertSorted_le h (sortDedup t)
    simp only [List.length_cons]; omega

private def isSS : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => a < b ∧ isSS (b :: t)

private theorem isSS_hd_lt {a : Nat} {M : List Nat} (h : isSS (a :: M)) {u : Nat} (hu : u ∈ M) : a < u := by
  induction M generalizing a with
  | nil => cases hu
  | cons x xs ih =>
    simp only [List.mem_cons] at hu
    rcases hu with rfl | hu'
    · exact h.1
    · exact Nat.lt_trans h.1 (ih h.2 hu')

private theorem isSS_insertSorted (x : Nat) {M : List Nat} (h : isSS M) : isSS (insertSorted x M) := by
  induction M with
  | nil => trivial
  | cons a t ih =>
    unfold insertSorted
    by_cases hlt : x < a
    · simp [hlt]; exact ⟨hlt, h⟩
    · by_cases heq : x = a
      · subst heq; simp [hlt]; exact h
      · simp [hlt, heq]
        cases t with
        | nil => simp [insertSorted]; exact ⟨by omega, trivial⟩
        | cons b t2 =>
          have ih' := ih h.2
          unfold insertSorted at ih' ⊢
          by_cases hlt2 : x < b
          · simp [hlt2] at ih' ⊢; exact ⟨by omega, hlt2, h.2⟩
          · by_cases heq2 : x = b
            · subst heq2; simp [hlt2] at ih' ⊢; exact h
            · simp [hlt2, heq2] at ih' ⊢; exact ⟨h.1, ih'⟩

private theorem isSS_sortDedup (L : List Nat) : isSS (sortDedup L) := by
  induction L with
  | nil => trivial
  | cons h t ih => exact isSS_insertSorted h ih

private theorem sortDedup_of_isSS {M : List Nat} (h : isSS M) : sortDedup M = M := by
  induction M with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t2 =>
      change insertSorted a (sortDedup (b :: t2)) = a :: b :: t2
      rw [ih h.2]; unfold insertSorted; simp [h.1]

private theorem sortDedup_idemp (L : List Nat) : sortDedup (sortDedup L) = sortDedup L :=
  sortDedup_of_isSS (isSS_sortDedup L)

private theorem isSS_ext {M1 M2 : List Nat} (h1 : isSS M1) (h2 : isSS M2)
    (hiff : ∀ u, u ∈ M1 ↔ u ∈ M2) : M1 = M2 := by
  induction M1 generalizing M2 with
  | nil =>
    cases M2 with
    | nil => rfl
    | cons x _ => exact absurd ((hiff x).mpr (List.Mem.head _)) (by simp)
  | cons x xs ih =>
    cases M2 with
    | nil => exact absurd ((hiff x).mp (List.Mem.head _)) (by simp)
    | cons y ys =>
      have hx : x = y ∨ x ∈ ys := by simpa using (hiff x).mp (List.Mem.head _)
      have hy : y = x ∨ y ∈ xs := by simpa using (hiff y).mpr (List.Mem.head _)
      have hxy : x = y := by
        rcases hx with rfl | hx'; rfl
        rcases hy with rfl | hy'; rfl
        have := isSS_hd_lt h2 hx'; have := isSS_hd_lt h1 hy'; omega
      subst hxy
      congr 1
      have h1' : isSS xs := by cases xs with | nil => trivial | cons _ _ => exact h1.2
      have h2' : isSS ys := by cases ys with | nil => trivial | cons _ _ => exact h2.2
      apply ih h1' h2'
      intro u
      constructor
      · intro hu
        have hlt := isSS_hd_lt h1 hu
        have := (hiff u).mp (List.Mem.tail _ hu)
        simp only [List.mem_cons] at this
        rcases this with rfl | h'; omega; exact h'
      · intro hu
        have hlt := isSS_hd_lt h2 hu
        have := (hiff u).mpr (List.Mem.tail _ hu)
        simp only [List.mem_cons] at this
        rcases this with rfl | h'; omega; exact h'

private theorem sortDedup_eq_of_mem_iff {A B : List Nat}
    (h : ∀ u, u ∈ A ↔ u ∈ B) : sortDedup A = sortDedup B :=
  isSS_ext (isSS_sortDedup A) (isSS_sortDedup B) (fun u => by rw [mem_sortDedup_iff, mem_sortDedup_iff, h u])

private theorem affMap_comp (p a1 b1 a2 b2 : Nat) (S : List Nat) :
    affMap p a1 b1 (affMap p a2 b2 S) = affMap p ((a1 * a2) % p) ((a1 * b2 + b1) % p) S := by
  unfold affMap
  apply sortDedup_eq_of_mem_iff
  intro u
  simp only [List.mem_map, mem_sortDedup_iff]
  constructor
  · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨x, hx, ?_⟩
    have e1 : (a1 * ((a2 * x + b2) % p) + b1) % p = (a1 * (a2 * x + b2) + b1) % p := by
      rw [Nat.add_mod, Nat.mul_mod a1, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    have e2 : (((a1 * a2) % p) * x + (a1 * b2 + b1) % p) % p = (a1 * (a2 * x + b2) + b1) % p := by
      rw [Nat.add_mod, Nat.mul_mod ((a1 * a2) % p), Nat.mod_mod, ← Nat.mul_mod, Nat.mod_mod, ← Nat.add_mod]
      have : a1 * a2 * x + (a1 * b2 + b1) = a1 * (a2 * x + b2) + b1 := by
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]
      rw [this]
    rw [e1, e2]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(a2 * x + b2) % p, ⟨x, hx, rfl⟩, ?_⟩
    have e1 : (a1 * ((a2 * x + b2) % p) + b1) % p = (a1 * (a2 * x + b2) + b1) % p := by
      rw [Nat.add_mod, Nat.mul_mod a1, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    have e2 : (((a1 * a2) % p) * x + (a1 * b2 + b1) % p) % p = (a1 * (a2 * x + b2) + b1) % p := by
      rw [Nat.add_mod, Nat.mul_mod ((a1 * a2) % p), Nat.mod_mod, ← Nat.mul_mod, Nat.mod_mod, ← Nat.add_mod]
      have : a1 * a2 * x + (a1 * b2 + b1) = a1 * (a2 * x + b2) + b1 := by
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]
      rw [this]
    rw [e1, e2]

/-- Integral soundness: every cyclic 3-AP-free subset `A ⊆ Z/pZ` satisfies `CyclicSA3Feasible p 1`. -/
def cycIndicator (inA : Nat → Bool) (S : List Nat) : Int :=
  if S.all inA then 1 else 0

private theorem all_sortDedup_eq (inA : Nat → Bool) (S : List Nat) :
    (sortDedup S).all inA = S.all inA := by
  cases h1 : (sortDedup S).all inA <;> cases h2 : S.all inA
  · rfl
  · exfalso
    rw [List.all_eq_false] at h1; obtain ⟨x, hx, hfx⟩ := h1
    exact hfx (List.all_eq_true.mp h2 x ((mem_sortDedup_iff x S).mp hx))
  · exfalso
    rw [List.all_eq_false] at h2; obtain ⟨x, hx, hfx⟩ := h2
    exact hfx (List.all_eq_true.mp h1 x ((mem_sortDedup_iff x S).mpr hx))
  · rfl

private theorem foldl_add_init (L : List (List Nat)) (init : Int) (g : List Nat → Int) :
    L.foldl (fun acc T => acc + g T) init = init + L.foldl (fun acc T => acc + g T) 0 := by
  induction L generalizing init with
  | nil => simp
  | cons h t ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (init + g h), ih (g h)]; omega

private theorem cycIndicator_prod_subsets (inA : Nat → Bool) (J : List Nat) (f : List Nat → Int)
    (hf : ∀ T, f T = (if T.all inA then 1 else 0) * f []) :
    (cycSubsets J).foldl (fun acc T => acc + (if T.length % 2 == 1 then (-1 : Int) else 1) * f T) 0 =
    (if J.any inA then 0 else 1) * f [] := by
  have hfold_app : ∀ (L1 L2 : List (List Nat)) (g : List Nat → Int),
      (L1 ++ L2).foldl (fun acc T => acc + g T) 0 =
      L1.foldl (fun acc T => acc + g T) 0 + L2.foldl (fun acc T => acc + g T) 0 := by
    intro L1 L2 g; rw [List.foldl_append, foldl_add_init]
  have hfold_map : ∀ (L : List (List Nat)) (u : Nat) (g : List Nat → Int),
      (L.map (fun T => u :: T)).foldl (fun acc T => acc + g T) 0 =
      L.foldl (fun acc T => acc + g (u :: T)) 0 := by
    intro L u g; induction L with
    | nil => rfl
    | cons h t ih =>
      simp only [List.map_cons, List.foldl_cons, Int.zero_add]
      rw [foldl_add_init, foldl_add_init t (g (u :: h)), ih]
  have hmul_fold : ∀ (L : List (List Nat)) (c : Int) (g : List Nat → Int),
      L.foldl (fun acc T => acc + c * g T) 0 = c * L.foldl (fun acc T => acc + g T) 0 := by
    intro L c g; induction L with
    | nil => simp
    | cons h t iht =>
      simp only [List.foldl_cons, Int.zero_add]
      rw [foldl_add_init, foldl_add_init t (g h), iht, Int.mul_add]
  induction J with
  | nil => simp [cycSubsets]
  | cons u us ih =>
    simp only [cycSubsets]
    rw [hfold_app, hfold_map]
    have hstep : ∀ T,
        (if (u :: T).length % 2 == 1 then (-1 : Int) else 1) * f (u :: T) =
        -(if inA u then 1 else 0) * ((if T.length % 2 == 1 then (-1 : Int) else 1) * f T) := by
      intro T; rw [hf (u :: T), hf T]
      simp only [List.length_cons, List.all_cons]
      have hpar : ((T.length + 1) % 2 == 1) = !(T.length % 2 == 1) := by
        have : T.length % 2 = 0 ∨ T.length % 2 = 1 := by omega
        rcases this with h | h <;> simp [Nat.add_mod, h]
      simp only [hpar]
      have hb : ∀ (a b c : Bool) (v : Int),
          (if (!c) = true then (-1 : Int) else 1) * ((if (a && b) = true then 1 else 0) * v) =
          -(if a = true then 1 else 0) * ((if c = true then -1 else 1) * ((if b = true then 1 else 0) * v)) := by
        intro a b c v; cases a <;> cases b <;> cases c <;> simp
      exact hb (inA u) (T.all inA) (T.length % 2 == 1) (f [])
    have heq2 : (cycSubsets us).foldl (fun acc T => acc + (if (u :: T).length % 2 == 1 then (-1 : Int) else 1) * f (u :: T)) 0 =
        -(if inA u then (1 : Int) else 0) * (cycSubsets us).foldl (fun acc T => acc + (if T.length % 2 == 1 then (-1 : Int) else 1) * f T) 0 := by
      rw [← hmul_fold]; congr 1; funext acc T; rw [hstep T]
    rw [heq2, ih]
    cases hu : inA u <;> cases hus : us.any inA <;> simp [hu, hus]
    omega

theorem cyclic_indicator_feasible (p : Nat) (hp : 3 ≤ p) (inA : Nat → Bool)
    (hfree : ∀ a d : Nat, a < p → 1 ≤ d → d < p →
      ¬ (inA a = true ∧ inA ((a + d) % p) = true ∧ inA ((a + 2 * d) % p) = true)) :
    CyclicSA3Feasible p 1 (cycIndicator inA) := by
  refine ⟨by decide, ?_, rfl, ?_, ?_, ?_⟩
  · intro S; unfold cycIndicator; rw [all_sortDedup_eq]
  · intro S hlt h3
    by_cases hall : S.all inA = true
    · exfalso
      rw [List.all_eq_true] at hall
      unfold hasCyclic3AP at h3
      rw [List.any_eq_true] at h3; obtain ⟨x, hx, h3⟩ := h3
      rw [List.any_eq_true] at h3; obtain ⟨y, hy, h3⟩ := h3
      simp only [Bool.and_eq_true, bne_iff_ne] at h3
      obtain ⟨hxy, h3⟩ := h3
      rw [List.any_eq_true] at h3; obtain ⟨z, hz, h3⟩ := h3
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h3
      obtain ⟨⟨_, _⟩, hap⟩ := h3
      have hxp := hlt x hx; have hyp := hlt y hy; have hzp := hlt z hz
      let d := (y + p - x) % p
      have hd_pos : 1 ≤ d := by
        dsimp only [d]
        by_cases hle : x ≤ y
        · have : y + p - x = (y - x) + p := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hd_lt : d < p := Nat.mod_lt _ (by omega)
      have hxd : (x + d) % p = y := by
        dsimp only [d]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : x + (y + p - x) = y + p := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hyp]
      have hx2d : (x + 2 * d) % p = z := by
        dsimp only [d]
        have e1 : (x + 2 * ((y + p - x) % p)) % p = (x + 2 * (y + p - x)) % p := by
          rw [Nat.add_mod, Nat.mul_mod 2, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
        have e2 : x + 2 * (y + p - x) = 2 * y + (2 * p - x) := by omega
        have e3 : (2 * y + (2 * p - x)) % p = ((x + z) + (2 * p - x)) % p := by
          rw [Nat.add_mod, ← hap, ← Nat.add_mod]
        have e4 : (x + z) + (2 * p - x) = z + 2 * p := by omega
        rw [e1, e2, e3, e4, show z + 2 * p = z + p * 2 from by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hzp]
      have hax := hall x hx; have hay := hall y hy; have haz := hall z hz
      rw [← hxd] at hay; rw [← hx2d] at haz
      exact hfree x d hxp hd_pos hd_lt ⟨hax, hay, haz⟩
    · unfold cycIndicator; rw [Bool.eq_false_iff.mpr hall]; rfl
  · intro S _ _; unfold cycIndicator; cases S.all inA <;> decide
  · intro a b I J ha hap hb _ _ _
    let baseTerm (T : List Nat) : Int :=
      2 * cycIndicator inA (sortDedup (I ++ T))
        - cycIndicator inA (sortDedup (b :: sortDedup (I ++ T)))
        - cycIndicator inA (sortDedup (((a + b) % p) :: sortDedup (I ++ T)))
        - cycIndicator inA (sortDedup (((2 * a + b) % p) :: sortDedup (I ++ T)))
    have hfac : ∀ T, baseTerm T = (if T.all inA then 1 else 0) * baseTerm [] := by
      intro T; dsimp only [baseTerm]; unfold cycIndicator
      simp only [all_sortDedup_eq, List.all_cons, List.all_append, List.all_nil, Bool.and_true]
      cases I.all inA <;> cases T.all inA <;>
      cases inA b <;> cases inA ((a + b) % p) <;> cases inA ((2 * a + b) % p) <;> rfl
    have hred := cycIndicator_prod_subsets inA J baseTerm hfac
    change 0 ≤ (cycSubsets J).foldl (fun acc T => acc + (if T.length % 2 == 1 then (-1 : Int) else 1) * baseTerm T) 0
    rw [hred]
    have hnn : 0 ≤ baseTerm [] := by
      dsimp only [baseTerm]; unfold cycIndicator
      simp only [all_sortDedup_eq, List.all_cons, List.all_append, List.all_nil, Bool.and_true]
      cases h0 : inA b <;> cases h1 : inA ((a + b) % p) <;> cases h2 : inA ((2 * a + b) % p)
      · cases I.all inA <;> decide
      · cases I.all inA <;> decide
      · cases I.all inA <;> decide
      · cases I.all inA <;> decide
      · cases I.all inA <;> decide
      · cases I.all inA <;> decide
      · cases I.all inA <;> decide
      · exfalso
        have h1' : (b + a) % p = (a + b) % p := by rw [Nat.add_comm]
        have h2' : (b + 2 * a) % p = (2 * a + b) % p := by rw [Nat.add_comm]
        rw [← h1'] at h1; rw [← h2'] at h2
        exact hfree b a hb ha hap ⟨h0, h1, h2⟩
    cases J.any inA <;> simp [hnn]

/-- Uniform Rook(3, 3) pseudo-distribution on `Z/pZ`: achieves exact value `(8 / 21) * p` for ALL odd `p >= 3`! -/
def cycRook3 (S : List Nat) : Int :=
  match (sortDedup S).length with
  | 0 => 21
  | 1 => 8
  | 2 => 2
  | _ => 0

private theorem length_insertSorted_of_isSS (x : Nat) {M : List Nat} (h : isSS M) :
    (insertSorted x M).length = if x ∈ M then M.length else M.length + 1 := by
  induction M with
  | nil => simp [insertSorted]
  | cons a t ih =>
    unfold insertSorted
    by_cases hlt : x < a
    · have hnotin : x ∉ a :: t := by
        intro hm; simp only [List.mem_cons] at hm
        rcases hm with rfl | hm'; omega
        have := isSS_hd_lt h hm'; omega
      simp [hlt, hnotin]
    · by_cases heq : x = a
      · subst heq; simp [hlt]
      · have ht : isSS t := by cases t with | nil => trivial | cons _ _ => exact h.2
        have iht := ih ht
        by_cases hmt : x ∈ t
        · have hma : x ∈ a :: t := List.Mem.tail _ hmt
          simp [hlt, heq, hma, hmt] at iht ⊢; omega
        · have hma : x ∉ a :: t := by intro hm; simp only [List.mem_cons] at hm; rcases hm with rfl | hm'; exact heq rfl; exact hmt hm'
          simp [hlt, heq, hma, hmt] at iht ⊢; omega

private theorem length_sortDedup_ge_3_of_3_distinct {L : List Nat} {x y z : Nat}
    (hx : x ∈ L) (hy : y ∈ L) (hz : z ∈ L) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    3 ≤ (sortDedup L).length := by
  have hx' : x ∈ sortDedup L := (mem_sortDedup_iff x L).mpr hx
  have hy' : y ∈ sortDedup L := (mem_sortDedup_iff y L).mpr hy
  have hz' : z ∈ sortDedup L := (mem_sortDedup_iff z L).mpr hz
  match hM : sortDedup L with
  | [] => rw [hM] at hx'; cases hx'
  | [a] =>
    rw [hM] at hx' hy'; simp at hx' hy'; omega
  | [a, b] =>
    rw [hM] at hx' hy' hz'; simp at hx' hy' hz'; omega
  | _ :: _ :: _ :: _ => simp

private theorem cycRook3_eval_step (e0 e1 e2 : Nat) (h01 : e0 ≠ e1) (h02 : e0 ≠ e2) (h12 : e1 ≠ e2)
    (I J : List Nat) (hlen : I.length + J.length ≤ 3) :
    0 ≤ (cycSubsets J).foldl (fun acc T =>
      let sgn : Int := if T.length % 2 == 1 then -1 else 1
      let base := sortDedup (I ++ T)
      let term := 2 * cycRook3 base
        - cycRook3 (sortDedup (e0 :: base))
        - cycRook3 (sortDedup (e1 :: base))
        - cycRook3 (sortDedup (e2 :: base))
      acc + sgn * term) 0 := by
  -- Evaluate term(base) purely as a function of (|base|, b0, b1, b2) where bi = (ei ∈ base)!
  have hterm : ∀ base : List Nat, isSS base →
      (2 : Int) * cycRook3 base - cycRook3 (sortDedup (e0 :: base))
        - cycRook3 (sortDedup (e1 :: base)) - cycRook3 (sortDedup (e2 :: base)) =
      let k := base.length
      let hit := (if e0 ∈ base then 1 else 0) + (if e1 ∈ base then 1 else 0) + (if e2 ∈ base then 1 else 0)
      let f : Nat → Int := fun n => match n with | 0 => 21 | 1 => 8 | 2 => 2 | _ => 0
      (2 - (hit : Int)) * f k - (3 - (hit : Int)) * f (k + 1) := by
    intro base hss
    have hsd : sortDedup base = base := sortDedup_of_isSS hss
    have l0 : (sortDedup (e0 :: base)).length = if e0 ∈ base then base.length else base.length + 1 := by
      change (insertSorted e0 (sortDedup base)).length = _; rw [hsd]; exact length_insertSorted_of_isSS e0 hss
    have l1 : (sortDedup (e1 :: base)).length = if e1 ∈ base then base.length else base.length + 1 := by
      change (insertSorted e1 (sortDedup base)).length = _; rw [hsd]; exact length_insertSorted_of_isSS e1 hss
    have l2 : (sortDedup (e2 :: base)).length = if e2 ∈ base then base.length else base.length + 1 := by
      change (insertSorted e2 (sortDedup base)).length = _; rw [hsd]; exact length_insertSorted_of_isSS e2 hss
    unfold cycRook3
    rw [sortDedup_idemp (e0 :: base), sortDedup_idemp (e1 :: base), sortDedup_idemp (e2 :: base), hsd, l0, l1, l2]
    by_cases c0 : e0 ∈ base <;> by_cases c1 : e1 ∈ base <;> by_cases c2 : e2 ∈ base <;>
    simp only [c0, c1, c2, ite_true, ite_false] <;>
    (cases base.length with | zero => decide | succ n => cases n with | zero => decide | succ n2 => cases n2 with | zero => decide | succ _ => simp)
  -- Express base = sortDedup (I ++ T) using explicit case split on J.length ≤ 3!
  have hstep_ge : ∀ (S : List Nat),
      let b0 := if e0 ∈ S then 1 else 0
      let b1 := if e1 ∈ S then 1 else 0
      let b2 := if e2 ∈ S then 1 else 0
      b0 + b1 + b2 ≤ (sortDedup S).length := by
    intro S
    by_cases c0 : e0 ∈ S <;> by_cases c1 : e1 ∈ S <;> by_cases c2 : e2 ∈ S
    · have := length_sortDedup_ge_3_of_3_distinct c0 c1 c2 h01 h02 h12; simp [c0, c1, c2]; omega
    · simp only [c0, c1, c2, ite_true, ite_false]
      have h0' := (mem_sortDedup_iff e0 S).mpr c0
      have h1' := (mem_sortDedup_iff e1 S).mpr c1
      match hM : sortDedup S with
      | [] => rw [hM] at h0'; cases h0'
      | [a] => rw [hM] at h0' h1'; simp at h0' h1'; omega
      | _ :: _ :: _ => simp
    · simp only [c0, c1, c2, ite_true, ite_false]
      have h0' := (mem_sortDedup_iff e0 S).mpr c0
      have h2' := (mem_sortDedup_iff e2 S).mpr c2
      match hM : sortDedup S with
      | [] => rw [hM] at h0'; cases h0'
      | [a] => rw [hM] at h0' h2'; simp at h0' h2'; omega
      | _ :: _ :: _ => simp
    · simp only [c0, c1, c2, ite_true, ite_false]
      have h0' := (mem_sortDedup_iff e0 S).mpr c0
      cases hM : sortDedup S with
      | nil => rw [hM] at h0'; cases h0'
      | cons _ _ => simp
    · simp only [c0, c1, c2, ite_true, ite_false]
      have h1' := (mem_sortDedup_iff e1 S).mpr c1
      have h2' := (mem_sortDedup_iff e2 S).mpr c2
      match hM : sortDedup S with
      | [] => rw [hM] at h1'; cases h1'
      | [a] => rw [hM] at h1' h2'; simp at h1' h2'; omega
      | _ :: _ :: _ => simp
    · simp only [c0, c1, c2, ite_true, ite_false]
      have h1' := (mem_sortDedup_iff e1 S).mpr c1
      cases hM : sortDedup S with
      | nil => rw [hM] at h1'; cases h1'
      | cons _ _ => simp
    · simp only [c0, c1, c2, ite_true, ite_false]
      have h2' := (mem_sortDedup_iff e2 S).mpr c2
      cases hM : sortDedup S with
      | nil => rw [hM] at h2'; cases h2'
      | cons _ _ => simp
    · simp [c0, c1, c2]
  let F (S : List Nat) : Int :=
    2 * cycRook3 (sortDedup S) - cycRook3 (sortDedup (e0 :: sortDedup S))
      - cycRook3 (sortDedup (e1 :: sortDedup S)) - cycRook3 (sortDedup (e2 :: sortDedup S))
  have hF_eq : ∀ S, F S =
      let k := (sortDedup S).length
      let hit := (if e0 ∈ S then 1 else 0) + (if e1 ∈ S then 1 else 0) + (if e2 ∈ S then 1 else 0)
      let f : Nat → Int := fun n => match n with | 0 => 21 | 1 => 8 | 2 => 2 | _ => 0
      (2 - (hit : Int)) * f k - (3 - (hit : Int)) * f (k + 1) := by
    intro S; dsimp only [F]
    rw [hterm (sortDedup S) (isSS_sortDedup S)]
    simp only [mem_sortDedup_iff]
  -- Now evaluate the 4 cases of J = [], [j0], [j0, j1], [j0, j1, j2] cleanly!
  -- Notice: if J contains an element already in I, or two equal elements, the alternating sum over cycSubsets J is 0!
  have hdup_zero : ∀ (I' J' : List Nat) (u : Nat), u ∈ I' →
      (cycSubsets (u :: J')).foldl (fun acc T => acc + (if T.length % 2 == 1 then (-1 : Int) else 1) * F (I' ++ T)) 0 = 0 := by
    intro I' J' u hu
    have hfold_app : ∀ (L1 L2 : List (List Nat)) (g : List Nat → Int),
        (L1 ++ L2).foldl (fun acc T => acc + g T) 0 =
        L1.foldl (fun acc T => acc + g T) 0 + L2.foldl (fun acc T => acc + g T) 0 := by
      intro L1 L2 g; rw [List.foldl_append, foldl_add_init]
    have hfold_map : ∀ (L : List (List Nat)) (g : List Nat → Int),
        (L.map (fun T => u :: T)).foldl (fun acc T => acc + g T) 0 =
        L.foldl (fun acc T => acc + g (u :: T)) 0 := by
      intro L g; induction L with
      | nil => rfl
      | cons h t ih => simp only [List.map_cons, List.foldl_cons, Int.zero_add]; rw [foldl_add_init, foldl_add_init t (g (u :: h)), ih]
    simp only [cycSubsets]; rw [hfold_app, hfold_map]
    have hneg : ∀ T, (if (u :: T).length % 2 == 1 then (-1 : Int) else 1) * F (I' ++ (u :: T)) =
        -((if T.length % 2 == 1 then (-1 : Int) else 1) * F (I' ++ T)) := by
      intro T
      have hFe : F (I' ++ (u :: T)) = F (I' ++ T) := by
        dsimp only [F]
        have heq : sortDedup (I' ++ u :: T) = sortDedup (I' ++ T) :=
          sortDedup_eq_of_mem_iff (fun w => by
            simp only [List.mem_append, List.mem_cons]
            constructor
            · rintro (h | rfl | h); exact Or.inl h; exact Or.inl hu; exact Or.inr h
            · rintro (h | h); exact Or.inl h; exact Or.inr (Or.inr h))
        rw [heq]
      have hpar : ((u :: T).length % 2 == 1) = !(T.length % 2 == 1) := by
        simp only [List.length_cons]
        have : T.length % 2 = 0 ∨ T.length % 2 = 1 := by omega
        rcases this with h | h <;> simp [Nat.add_mod, h]
      rw [hFe, hpar]; cases T.length % 2 == 1 <;> simp
    have hsum_neg : ∀ (L : List (List Nat)) (g : List Nat → Int),
        L.foldl (fun acc T => acc + -(g T)) 0 = -(L.foldl (fun acc T => acc + g T) 0) := by
      intro L g; induction L with
      | nil => rfl
      | cons h t ih => simp only [List.foldl_cons, Int.zero_add]; rw [foldl_add_init, foldl_add_init t (g h), ih]; omega
    have hrew : (cycSubsets J').foldl (fun acc T => acc + (if (u :: T).length % 2 == 1 then (-1 : Int) else 1) * F (I' ++ (u :: T))) 0 =
        (cycSubsets J').foldl (fun acc T => acc + -((if T.length % 2 == 1 then (-1 : Int) else 1) * F (I' ++ T))) 0 := by
      congr 1; funext acc T; rw [hneg T]
    rw [hrew, hsum_neg]; omega
  -- Helper: check the finite lookup table on (|I|, |J|, a = |I ∩ E|, c = |J ∩ E|)!
  -- Because F(I ++ T) depends ONLY on |sortDedup(I ++ T)| and |E ∩ (I ++ T)|, once J has distinct elements not in I:
  -- |sortDedup(I ++ T)| = |sortDedup I| + |T| and |E ∩ (I ++ T)| = |E ∩ I| + |E ∩ T|!
  let tblVal (k hit : Nat) : Int :=
    let f : Nat → Int := fun n => match n with | 0 => 21 | 1 => 8 | 2 => 2 | _ => 0
    (2 - (hit : Int)) * f k - (3 - (hit : Int)) * f (k + 1)
  have htbl0 : ∀ k hit : Nat, hit ≤ k → hit ≤ 3 → 0 ≤ tblVal k hit := by
    intro k hit hk h3
    dsimp only [tblVal]
    cases k with
    | zero =>
      have hh : hit = 0 := by omega
      rw [hh]; decide
    | succ k1 => cases k1 with
      | zero =>
        cases hit with
        | zero => decide
        | succ h1 => cases h1 with | zero => decide | succ _ => omega
      | succ k2 => cases k2 with
        | zero =>
          cases hit with
          | zero => decide
          | succ h1 => cases h1 with | zero => decide | succ h2 => cases h2 with | zero => decide | succ _ => omega
        | succ _ => simp
  have htbl1 : ∀ k hit d0 : Nat, hit ≤ k → d0 ≤ 1 → hit + d0 ≤ 3 →
      0 ≤ tblVal k hit - tblVal (k + 1) (hit + d0) := by
    intro k hit d0 hk hd h3
    dsimp only [tblVal]
    cases k with
    | zero =>
      have hh : hit = 0 := by omega
      rw [hh]
      cases d0 with | zero => decide | succ d0' => cases d0' with | zero => decide | succ _ => omega
    | succ k1 => cases k1 with
      | zero =>
        cases hit with
        | zero => cases d0 with | zero => decide | succ d0' => cases d0' with | zero => decide | succ _ => omega
        | succ h1 => cases h1 with
          | zero => cases d0 with | zero => decide | succ d0' => cases d0' with | zero => decide | succ _ => omega
          | succ _ => omega
      | succ k2 => cases k2 with
        | zero =>
          cases hit with
          | zero => cases d0 with | zero => decide | succ d0' => cases d0' with | zero => decide | succ _ => omega
          | succ h1 => cases h1 with
            | zero => cases d0 with | zero => decide | succ d0' => cases d0' with | zero => decide | succ _ => omega
            | succ h2 => cases h2 with
              | zero => cases d0 with | zero => decide | succ d0' => cases d0' with | zero => decide | succ _ => omega
              | succ _ => omega
        | succ _ => simp
  have htbl2 : ∀ k hit d0 d1 : Nat, hit ≤ k → d0 ≤ 1 → d1 ≤ 1 → hit + d0 + d1 ≤ 3 →
      0 ≤ tblVal k hit - tblVal (k + 1) (hit + d0) - tblVal (k + 1) (hit + d1) + tblVal (k + 2) (hit + d0 + d1) := by
    intro k hit d0 d1 hk h0 h1 h3
    dsimp only [tblVal]
    cases d0 with
    | zero => cases d1 with
      | zero =>
        cases k with
        | zero =>
          have hh : hit = 0 := by omega
          rw [hh]; decide
        | succ k1 => cases k1 with
          | zero => cases hit with | zero => decide | succ h1' => cases h1' with | zero => decide | succ _ => omega
          | succ k2 => cases k2 with
            | zero => cases hit with | zero => decide | succ h1' => cases h1' with | zero => decide | succ h2' => cases h2' with | zero => decide | succ _ => omega
            | succ _ => simp
      | succ d1' => cases d1' with
        | zero =>
          cases k with
          | zero =>
            have hh : hit = 0 := by omega
            rw [hh]; decide
          | succ k1 => cases k1 with
            | zero => cases hit with | zero => decide | succ h1' => cases h1' with | zero => decide | succ _ => omega
            | succ k2 => cases k2 with
              | zero => cases hit with | zero => decide | succ h1' => cases h1' with | zero => decide | succ h2' => cases h2' with | zero => decide | succ _ => omega
              | succ _ => simp
        | succ _ => omega
    | succ d0' => cases d0' with
      | zero => cases d1 with
        | zero =>
          cases k with
          | zero =>
            have hh : hit = 0 := by omega
            rw [hh]; decide
          | succ k1 => cases k1 with
            | zero => cases hit with | zero => decide | succ h1' => cases h1' with | zero => decide | succ _ => omega
            | succ k2 => cases k2 with
              | zero => cases hit with | zero => decide | succ h1' => cases h1' with | zero => decide | succ h2' => cases h2' with | zero => decide | succ _ => omega
              | succ _ => simp
        | succ d1' => cases d1' with
          | zero =>
            cases k with
            | zero =>
              have hh : hit = 0 := by omega
              rw [hh]; decide
            | succ k1 => cases k1 with
              | zero => cases hit with | zero => decide | succ h1' => cases h1' with | zero => decide | succ _ => omega
              | succ k2 => cases k2 with
                | zero => cases hit with | zero => decide | succ h1' => cases h1' with | zero => decide | succ _ => omega
                | succ _ => simp
          | succ _ => omega
      | succ _ => omega
  have htbl3 : ∀ d0 d1 d2 : Nat, d0 ≤ 1 → d1 ≤ 1 → d2 ≤ 1 → d0 + d1 + d2 ≤ 3 →
      0 ≤ tblVal 0 0 - tblVal 1 d0 - tblVal 1 d1 - tblVal 1 d2
        + tblVal 2 (d0 + d1) + tblVal 2 (d0 + d2) + tblVal 2 (d1 + d2)
        - tblVal 3 (d0 + d1 + d2) := by
    intro d0 d1 d2 h0 h1 h2 _
    dsimp only [tblVal]
    cases d0 with
    | zero => cases d1 with
      | zero => cases d2 with | zero => decide | succ d2' => cases d2' with | zero => decide | succ _ => omega
      | succ d1' => cases d1' with | zero => (cases d2 with | zero => decide | succ d2' => cases d2' with | zero => decide | succ _ => omega) | succ _ => omega
    | succ d0' => cases d0' with
      | zero => cases d1 with
        | zero => cases d2 with | zero => decide | succ d2' => cases d2' with | zero => decide | succ _ => omega
        | succ d1' => cases d1' with | zero => (cases d2 with | zero => decide | succ d2' => cases d2' with | zero => decide | succ _ => omega) | succ _ => omega
      | succ _ => omega
  -- Helper: hit(I ++ T) for disjoint distinct elements!
  let hitE (S : List Nat) : Nat := (if e0 ∈ S then 1 else 0) + (if e1 ∈ S then 1 else 0) + (if e2 ∈ S then 1 else 0)
  let inE (u : Nat) : Nat := if u = e0 ∨ u = e1 ∨ u = e2 then 1 else 0
  have hF_tbl : ∀ S, F S = tblVal (sortDedup S).length (hitE S) := fun S => hF_eq S
  have hhit_add : ∀ (S : List Nat) (u : Nat), u ∉ S → hitE (S ++ [u]) = hitE S + inE u := by
    intro S u hu; dsimp only [hitE, inE]
    by_cases c0 : u = e0
    · subst c0
      have n1 : u ≠ e1 := h01; have n2 : u ≠ e2 := h02
      simp [hu, n1, n2, n1.symm, n2.symm]; omega
    · by_cases c1 : u = e1
      · subst c1
        have n0 : u ≠ e0 := h01.symm; have n2 : u ≠ e2 := h12
        simp [hu, n0, n2, n0.symm, n2.symm]; omega
      · by_cases c2 : u = e2
        · subst c2
          have n0 : u ≠ e0 := h02.symm; have n1 : u ≠ e1 := h12.symm
          simp [hu, n0, n1, n0.symm, n1.symm]
        · simp [c0, c1, c2, Ne.symm c0, Ne.symm c1, Ne.symm c2]
  have hlen_add : ∀ (S : List Nat) (u : Nat), u ∉ S → (sortDedup (S ++ [u])).length = (sortDedup S).length + 1 := by
    intro S u hu
    have heq : sortDedup (S ++ [u]) = sortDedup (u :: sortDedup S) :=
      sortDedup_eq_of_mem_iff (fun w => by simp [mem_sortDedup_iff, Or.comm])
    rw [heq]; change (insertSorted u (sortDedup (sortDedup S))).length = (sortDedup S).length + 1
    rw [sortDedup_idemp, length_insertSorted_of_isSS u (isSS_sortDedup S)]
    have hu' : u ∉ sortDedup S := fun hm => hu ((mem_sortDedup_iff u S).mp hm)
    rw [ite_eq_right hu']
  have hhit_le3 : ∀ S, hitE S ≤ 3 := by
    intro S; dsimp only [hitE]
    by_cases c0 : e0 ∈ S <;> by_cases c1 : e1 ∈ S <;> by_cases c2 : e2 ∈ S <;> simp [c0, c1, c2]
  have hinE_le1 : ∀ u, inE u ≤ 1 := by intro u; dsimp only [inE]; split <;> omega
  have hmod0 : ((0 : Nat) % 2 == 1) = false := rfl
  have hmod1 : ((0 + 1 : Nat) % 2 == 1) = true := rfl
  have hmk1 : ∀ u, F [u] = tblVal 1 (inE u) := by
    intro u
    have h1 : [u] = [] ++ [u] := rfl
    rw [h1, hF_tbl, hlen_add [] u (by simp), hhit_add [] u (by simp)]
    simp only [show (sortDedup []).length = 0 from rfl, show hitE [] = 0 from rfl, Nat.zero_add]
  have hmk2 : ∀ u v, u ≠ v → F [u, v] = tblVal 2 (inE u + inE v) := by
    intro u v huv
    have h1 : [u, v] = ([] ++ [u]) ++ [v] := rfl
    have h2 : v ∉ [] ++ [u] := by simp [Ne.symm huv]
    rw [h1, hF_tbl, hlen_add _ v h2, hlen_add [] u (by simp), hhit_add _ v h2, hhit_add [] u (by simp)]
    simp only [show (sortDedup []).length = 0 from rfl, show hitE [] = 0 from rfl, Nat.zero_add]
  have hcs2 : ∀ a b : Nat, cycSubsets [a, b] = [[], [b], [a], [a, b]] := fun _ _ => rfl
  have hcs3 : ∀ a b c : Nat, cycSubsets [a, b, c] = [[], [c], [b], [b, c], [a], [a, c], [a, b], [a, b, c]] := fun _ _ _ => rfl
  change 0 ≤ (cycSubsets J).foldl (fun acc T => acc + (if T.length % 2 == 1 then (-1 : Int) else 1) * F (I ++ T)) 0
  match J with
  | [] =>
    simp only [cycSubsets, List.foldl_cons, List.foldl_nil, List.length_nil, List.append_nil, Int.zero_add,
               hmod0, Bool.false_eq_true, ite_false, Int.one_mul]
    rw [hF_tbl]
    exact htbl0 (sortDedup I).length (hitE I) (hstep_ge I) (hhit_le3 I)
  | [j0] =>
    by_cases hj0 : j0 ∈ I
    · rw [hdup_zero I [] j0 hj0]; exact Int.le_refl 0
    · simp only [cycSubsets, List.map_cons, List.map_nil, List.cons_append, List.append_nil, List.nil_append,
                 List.foldl_cons, List.foldl_nil, List.length_nil, List.length_cons, Int.zero_add,
                 hmod0, hmod1, Bool.false_eq_true, ite_false, ite_true, Int.one_mul, Int.neg_mul]
      have h0 : F I = tblVal (sortDedup I).length (hitE I) := hF_tbl I
      have h1 : F (I ++ [j0]) = tblVal ((sortDedup I).length + 1) (hitE I + inE j0) := by
        rw [hF_tbl, hlen_add I j0 hj0, hhit_add I j0 hj0]
      have h3 : hitE I + inE j0 ≤ 3 := by rw [← hhit_add I j0 hj0]; exact hhit_le3 _
      have hb := htbl1 (sortDedup I).length (hitE I) (inE j0) (hstep_ge I) (hinE_le1 j0) h3
      rw [h0, h1]; omega
  | [j0, j1] =>
    by_cases hj0 : j0 ∈ I
    · rw [hdup_zero I [j1] j0 hj0]; exact Int.le_refl 0
    · by_cases hj1 : j1 ∈ I
      · have hcomm : (cycSubsets [j0, j1]).foldl (fun acc T => acc + (if T.length % 2 == 1 then (-1 : Int) else 1) * F (I ++ T)) 0 =
            (cycSubsets [j1, j0]).foldl (fun acc T => acc + (if T.length % 2 == 1 then (-1 : Int) else 1) * F (I ++ T)) 0 := by
          rw [hcs2, hcs2]
          simp only [List.foldl_cons, List.foldl_nil, List.length_nil, List.length_cons, List.append_nil, Int.zero_add,
                     hmod0, hmod1, Bool.false_eq_true, ite_false, ite_true, Int.one_mul, Int.neg_mul]
          have h2 : F (I ++ [j0, j1]) = F (I ++ [j1, j0]) := by
            dsimp only [F]
            have hs : sortDedup (I ++ [j0, j1]) = sortDedup (I ++ [j1, j0]) :=
              sortDedup_eq_of_mem_iff (fun w => by
                simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
                constructor <;> (rintro (h | h | h) <;> simp [h]))
            rw [hs]
          rw [h2]; omega
        rw [hcomm, hdup_zero I [j0] j1 hj1]; exact Int.le_refl 0
      · by_cases heq01 : j0 = j1
        · subst heq01
          rw [hcs2]
          simp only [List.foldl_cons, List.foldl_nil, List.length_nil, List.length_cons, List.append_nil, Int.zero_add,
                     hmod0, hmod1, Bool.false_eq_true, ite_false, ite_true, Int.one_mul, Int.neg_mul]
          have h2 : F (I ++ [j0, j0]) = F (I ++ [j0]) := by
            dsimp only [F]
            have hs : sortDedup (I ++ [j0, j0]) = sortDedup (I ++ [j0]) :=
              sortDedup_eq_of_mem_iff (fun w => by simp)
            rw [hs]
          rw [h2]
          have h0 : F I = tblVal (sortDedup I).length (hitE I) := hF_tbl I
          have h1 : F (I ++ [j0]) = tblVal ((sortDedup I).length + 1) (hitE I + inE j0) := by
            rw [hF_tbl, hlen_add I j0 hj0, hhit_add I j0 hj0]
          have h3 : hitE I + inE j0 ≤ 3 := by rw [← hhit_add I j0 hj0]; exact hhit_le3 _
          have hb := htbl1 (sortDedup I).length (hitE I) (inE j0) (hstep_ge I) (hinE_le1 j0) h3
          rw [h0, h1]; omega
        · rw [hcs2]
          simp only [List.foldl_cons, List.foldl_nil, List.length_nil, List.length_cons, List.append_nil, Int.zero_add,
                     hmod0, hmod1, Bool.false_eq_true, ite_false, ite_true, Int.one_mul, Int.neg_mul]
          have hj1' : j1 ∉ I ++ [j0] := by simp [hj1, Ne.symm heq01]
          have h0 : F I = tblVal (sortDedup I).length (hitE I) := hF_tbl I
          have h1a : F (I ++ [j0]) = tblVal ((sortDedup I).length + 1) (hitE I + inE j0) := by
            rw [hF_tbl, hlen_add I j0 hj0, hhit_add I j0 hj0]
          have h1b : F (I ++ [j1]) = tblVal ((sortDedup I).length + 1) (hitE I + inE j1) := by
            rw [hF_tbl, hlen_add I j1 hj1, hhit_add I j1 hj1]
          have h2 : F (I ++ [j0, j1]) = tblVal ((sortDedup I).length + 2) (hitE I + inE j0 + inE j1) := by
            have : I ++ [j0, j1] = (I ++ [j0]) ++ [j1] := by simp
            rw [this, hF_tbl, hlen_add _ j1 hj1', hlen_add I j0 hj0, hhit_add _ j1 hj1', hhit_add I j0 hj0]
          have h3 : hitE I + inE j0 + inE j1 ≤ 3 := by
            rw [← hhit_add I j0 hj0, ← hhit_add _ j1 hj1']; exact hhit_le3 _
          have hb := htbl2 (sortDedup I).length (hitE I) (inE j0) (inE j1) (hstep_ge I) (hinE_le1 j0) (hinE_le1 j1) h3
          rw [h0, h1a, h1b, h2]; omega
  | [j0, j1, j2] =>
    have hI : I = [] := by cases I with | nil => rfl | cons _ _ => simp at hlen
    subst hI
    have h0 : F [] = tblVal 0 0 := by rw [hF_tbl]; rfl
    rw [hcs3]
    simp only [List.foldl_cons, List.foldl_nil, List.length_nil, List.length_cons, List.nil_append, Int.zero_add,
               hmod0, hmod1, Bool.false_eq_true, ite_false, ite_true, Int.one_mul, Int.neg_mul]
    by_cases e01 : j0 = j1
    · subst e01
      have ea : F [j0, j0] = F [j0] := by dsimp only [F]; have h : sortDedup [j0, j0] = sortDedup [j0] := sortDedup_eq_of_mem_iff (fun w => by simp); rw [h]
      have eb : F [j0, j0, j2] = F [j0, j2] := by dsimp only [F]; have h : sortDedup [j0, j0, j2] = sortDedup [j0, j2] := sortDedup_eq_of_mem_iff (fun w => by simp); rw [h]
      rw [ea, eb]
      by_cases e02 : j0 = j2
      · subst e02
        rw [ea, h0, hmk1 j0]
        have h0' := hinE_le1 j0
        have hle := htbl1 0 0 (inE j0) (by omega) h0' (by omega)
        simp only [Nat.zero_add] at hle; omega
      · rw [h0, hmk1 j0, hmk1 j2, hmk2 j0 j2 e02]
        have h0' := hinE_le1 j0; have h2' := hinE_le1 j2
        have hle := htbl2 0 0 (inE j0) (inE j2) (by omega) h0' h2' (by omega)
        simp only [Nat.zero_add] at hle; omega
    · by_cases e02 : j0 = j2
      · subst e02
        have ea : F [j0, j0] = F [j0] := by dsimp only [F]; have h : sortDedup [j0, j0] = sortDedup [j0] := sortDedup_eq_of_mem_iff (fun w => by simp); rw [h]
        have eb : F [j0, j1, j0] = F [j0, j1] := by
          dsimp only [F]
          have h : sortDedup [j0, j1, j0] = sortDedup [j0, j1] :=
            sortDedup_eq_of_mem_iff (fun w => by
              simp only [List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · rintro (rfl | rfl | rfl) <;> simp
              · rintro (rfl | rfl) <;> simp)
          rw [h]
        have ec : F [j1, j0] = F [j0, j1] := by
          dsimp only [F]
          have h : sortDedup [j1, j0] = sortDedup [j0, j1] :=
            sortDedup_eq_of_mem_iff (fun w => by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact Or.comm)
          rw [h]
        rw [ea, eb, ec, h0, hmk1 j0, hmk1 j1, hmk2 j0 j1 e01]
        have h0' := hinE_le1 j0; have h1' := hinE_le1 j1
        have hle := htbl2 0 0 (inE j0) (inE j1) (by omega) h0' h1' (by omega)
        simp only [Nat.zero_add] at hle; omega
      · by_cases e12 : j1 = j2
        · subst e12
          have ea : F [j1, j1] = F [j1] := by dsimp only [F]; have h : sortDedup [j1, j1] = sortDedup [j1] := sortDedup_eq_of_mem_iff (fun w => by simp); rw [h]
          have eb : F [j0, j1, j1] = F [j0, j1] := by dsimp only [F]; have h : sortDedup [j0, j1, j1] = sortDedup [j0, j1] := sortDedup_eq_of_mem_iff (fun w => by simp); rw [h]
          rw [ea, eb, h0, hmk1 j0, hmk1 j1, hmk2 j0 j1 e01]
          have h0' := hinE_le1 j0; have h1' := hinE_le1 j1
          have hle := htbl2 0 0 (inE j0) (inE j1) (by omega) h0' h1' (by omega)
          simp only [Nat.zero_add] at hle; omega
        · have h3abc : F [j0, j1, j2] = tblVal 3 (inE j0 + inE j1 + inE j2) := by
            have h1 : [j0, j1, j2] = (([] ++ [j0]) ++ [j1]) ++ [j2] := rfl
            have h2a : j2 ∉ ([] ++ [j0]) ++ [j1] := by simp [Ne.symm e02, Ne.symm e12]
            have h2b : j1 ∉ [] ++ [j0] := by simp [Ne.symm e01]
            rw [h1, hF_tbl, hlen_add _ j2 h2a, hlen_add _ j1 h2b, hlen_add [] j0 (by simp),
                hhit_add _ j2 h2a, hhit_add _ j1 h2b, hhit_add [] j0 (by simp)]
            simp only [show (sortDedup []).length = 0 from rfl, show hitE [] = 0 from rfl, Nat.zero_add]
          rw [h0, hmk1 j0, hmk1 j1, hmk1 j2, hmk2 j0 j1 e01, hmk2 j0 j2 e02, hmk2 j1 j2 e12, h3abc]
          have h0' := hinE_le1 j0; have h1' := hinE_le1 j1; have h2' := hinE_le1 j2
          have hle := htbl3 (inE j0) (inE j1) (inE j2) h0' h1' h2' (by omega)
          omega
  | _ :: _ :: _ :: _ :: _ => simp at hlen; omega

theorem cyclic_rook3_feasible (p : Nat) (hp : 3 ≤ p) (hodd : p % 2 = 1) :
    CyclicSA3Feasible p 21 cycRook3 ∧
    SAHierarchyExact.sumR p (fun i => cycRook3 [i]) = 8 * (p : Int) := by
  refine ⟨⟨by decide, ?_, rfl, ?_, ?_, ?_⟩, ?_⟩
  · intro S; unfold cycRook3; rw [sortDedup_idemp]
  · intro S _ h3
    unfold hasCyclic3AP at h3
    rw [List.any_eq_true] at h3; obtain ⟨x, hx, h3⟩ := h3
    rw [List.any_eq_true] at h3; obtain ⟨y, hy, h3⟩ := h3
    simp only [Bool.and_eq_true, bne_iff_ne] at h3; obtain ⟨hxy, h3⟩ := h3
    rw [List.any_eq_true] at h3; obtain ⟨z, hz, h3⟩ := h3
    simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h3; obtain ⟨⟨hzx, hzy⟩, _⟩ := h3
    have hge := length_sortDedup_ge_3_of_3_distinct hx hy hz hxy hzx.symm hzy.symm
    unfold cycRook3
    cases h : (sortDedup S).length with
    | zero => omega
    | succ n1 => cases n1 with | zero => omega | succ n2 => cases n2 with | zero => omega | succ _ => rfl
  · intro S _ _; unfold cycRook3
    cases (sortDedup S).length with | zero => decide | succ n1 => cases n1 with | zero => decide | succ n2 => cases n2 with | zero => decide | succ _ => exact Int.le_refl 0
  · intro a b I J ha hap hb _ _ hlen
    have hsub_mod : ∀ u, p ≤ u → u < 2 * p → u % p = u - p := by
      intro u hge hlt
      have h := Nat.add_mod_right (u - p) p
      have hlt' : u - p < p := by omega
      rw [show u - p + p = u from by omega, Nat.mod_eq_of_lt hlt'] at h; exact h
    have h01 : b ≠ (a + b) % p := by
      intro e
      by_cases hlt : a + b < p
      · rw [Nat.mod_eq_of_lt hlt] at e; omega
      · rw [hsub_mod (a + b) (by omega) (by omega)] at e; omega
    have h12 : (a + b) % p ≠ (2 * a + b) % p := by
      intro e
      have hsub : (2 * a + b) % p = (a + (a + b) % p) % p := by
        rw [Nat.add_mod a, Nat.mod_mod, ← Nat.add_mod, show a + (a + b) = 2 * a + b from by omega]
      rw [← e] at hsub
      have hm : (a + b) % p < p := Nat.mod_lt _ (by omega)
      by_cases hlt : a + (a + b) % p < p
      · rw [Nat.mod_eq_of_lt hlt] at hsub; omega
      · rw [hsub_mod (a + (a + b) % p) (by omega) (by omega)] at hsub; omega
    have h02 : b ≠ (2 * a + b) % p := by
      intro e
      have h2a : (2 * a) % p ≠ 0 := by
        intro h0
        by_cases hlt1 : 2 * a < p
        · rw [Nat.mod_eq_of_lt hlt1] at h0; omega
        · rw [hsub_mod (2 * a) (by omega) (by omega)] at h0; omega
      have he : (2 * a + b) % p = ((2 * a) % p + b) % p :=
        (show ((2 * a) % p + b) % p = (2 * a + b) % p by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]).symm
      rw [← e] at he
      have hm2 : (2 * a) % p < p := Nat.mod_lt _ (by omega)
      by_cases hlt : (2 * a) % p + b < p
      · rw [Nat.mod_eq_of_lt hlt] at he; omega
      · rw [hsub_mod ((2 * a) % p + b) (by omega) (by omega)] at he; omega
    exact cycRook3_eval_step b ((a + b) % p) ((2 * a + b) % p) h01 h02 h12 I J hlen
  · have hconst : ∀ n, SAHierarchyExact.sumR n (fun i => cycRook3 [i]) = 8 * (n : Int) := by
      intro n; induction n with
      | zero => rfl
      | succ m ih =>
        unfold SAHierarchyExact.sumR; dsimp only; rw [ih]
        have : cycRook3 [m] = 8 := rfl
        rw [this]; omega
    exact hconst p

/-! ### `AGL(1, F_p)` Orbit Averaging & Exact Integer Dual Checker -/

private theorem sumR_congr_ext {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    SAHierarchyExact.sumR n f = SAHierarchyExact.sumR n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold SAHierarchyExact.sumR
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]

private theorem sumR_add_ext (n : Nat) (f g : Nat → Int) :
    SAHierarchyExact.sumR n (fun i => f i + g i) = SAHierarchyExact.sumR n f + SAHierarchyExact.sumR n g := by
  induction n with
  | zero => rfl
  | succ m ih => unfold SAHierarchyExact.sumR; dsimp only; rw [ih]; omega

private theorem sumR_mul_ext (n : Nat) (c : Int) (f : Nat → Int) :
    SAHierarchyExact.sumR n (fun i => c * f i) = c * SAHierarchyExact.sumR n f := by
  induction n with
  | zero => simp [SAHierarchyExact.sumR]
  | succ m ih => unfold SAHierarchyExact.sumR; dsimp only; rw [ih, Int.mul_add]

private theorem sumR_nonneg_ext {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ SAHierarchyExact.sumR n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    unfold SAHierarchyExact.sumR
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h m (by omega)
    omega

private theorem sumR_swap_ext (n m : Nat) (f : Nat → Nat → Int) :
    SAHierarchyExact.sumR n (fun i => SAHierarchyExact.sumR m (fun j => f i j)) =
    SAHierarchyExact.sumR m (fun j => SAHierarchyExact.sumR n (fun i => f i j)) := by
  induction n with
  | zero =>
    have hz : ∀ k, SAHierarchyExact.sumR k (fun _ => (0 : Int)) = 0 := by
      intro k; induction k with | zero => rfl | succ k' ih => unfold SAHierarchyExact.sumR; rw [ih]; rfl
    exact (hz m).symm
  | succ n' ih =>
    change SAHierarchyExact.sumR n' (fun i => SAHierarchyExact.sumR m (fun j => f i j)) +
        SAHierarchyExact.sumR m (fun j => f n' j) =
      SAHierarchyExact.sumR m (fun j => SAHierarchyExact.sumR n' (fun i => f i j) + f n' j)
    rw [ih, ← sumR_add_ext]

private theorem sumR_delta_ext (n k : Nat) (hk : k < n) (v : Int) :
    SAHierarchyExact.sumR n (fun i => if i = k then v else 0) = v := by
  induction n with
  | zero => omega
  | succ m ih =>
    unfold SAHierarchyExact.sumR; dsimp only
    by_cases hkm : k = m
    · subst hkm
      have hz : SAHierarchyExact.sumR k (fun i => if i = k then v else 0) = 0 := by
        have h0 : SAHierarchyExact.sumR k (fun i => if i = k then v else 0) = SAHierarchyExact.sumR k (fun _ => 0) :=
          sumR_congr_ext (fun i hi => ite_eq_right (by omega))
        rw [h0]; clear ih hk h0; induction k with | zero => rfl | succ t iht => unfold SAHierarchyExact.sumR; rw [iht]; rfl
      rw [hz, ite_eq_left rfl]; omega
    · rw [ih (by omega), ite_eq_right (Ne.symm hkm)]; omega

/-- Universal finite-sum bijection invariance (via double-sum indicator trick!). -/
private theorem sumR_bijection (n : Nat) (f g : Nat → Nat) (h : Nat → Int)
    (hf : ∀ i, i < n → f i < n ∧ g (f i) = i)
    (hg : ∀ j, j < n → g j < n ∧ f (g j) = j) :
    SAHierarchyExact.sumR n (fun i => h (f i)) = SAHierarchyExact.sumR n h := by
  have h1 : SAHierarchyExact.sumR n (fun i => h (f i)) =
      SAHierarchyExact.sumR n (fun i => SAHierarchyExact.sumR n (fun j => if j = f i then h j else 0)) := by
    apply sumR_congr_ext; intro i hi
    have hd : SAHierarchyExact.sumR n (fun j => if j = f i then h j else 0) =
        SAHierarchyExact.sumR n (fun j => if j = f i then h (f i) else 0) :=
      sumR_congr_ext (fun j _ => by
        by_cases e : j = f i
        · subst e; rfl
        · rw [ite_eq_right e, ite_eq_right e])
    rw [hd, sumR_delta_ext n (f i) (hf i hi).1 (h (f i))]
  rw [h1, sumR_swap_ext]
  apply sumR_congr_ext; intro j hj
  have h2 : SAHierarchyExact.sumR n (fun i => if j = f i then h j else 0) =
      SAHierarchyExact.sumR n (fun i => if i = g j then h j else 0) := by
    apply sumR_congr_ext; intro i hi
    by_cases heq : i = g j
    · subst heq; rw [ite_eq_left (hg j hj).2.symm, ite_eq_left rfl]
    · have hne : j ≠ f i := fun e => heq (by rw [e, (hf i hi).2])
      rw [ite_eq_right hne, ite_eq_right heq]
  rw [h2, sumR_delta_ext n (g j) (hg j hj).1 (h j)]

/-- `AGL(1, F_p)`-averaged moment function `ybar p y S`. -/
def ybar (p : Nat) (y : List Nat → Int) (S : List Nat) : Int :=
  SAHierarchyExact.sumR (p - 1) (fun a0 =>
    SAHierarchyExact.sumR p (fun b => y (affMap p (a0 + 1) b S)))

private theorem ybar_empty (p D : Nat) (y : List Nat → Int) (he : y [] = (D : Int)) :
    ybar p y [] = ((p - 1 : Nat) : Int) * (p : Int) * (D : Int) := by
  unfold ybar
  have hconst : ∀ n (c : Int), SAHierarchyExact.sumR n (fun _ => c) = (n : Int) * c := by
    intro n c; induction n with
    | zero => simp [SAHierarchyExact.sumR]
    | succ m ih => unfold SAHierarchyExact.sumR; rw [ih]; simp only [Int.natCast_add, Int.add_mul]; omega
  have hin : ∀ a0, SAHierarchyExact.sumR p (fun b => y (affMap p (a0 + 1) b [])) = (p : Int) * (D : Int) := by
    intro a0
    have : SAHierarchyExact.sumR p (fun b => y (affMap p (a0 + 1) b [])) = SAHierarchyExact.sumR p (fun _ => (D : Int)) :=
      sumR_congr_ext (fun _ _ => by unfold affMap; simp [sortDedup, he])
    rw [this, hconst]
  have hout : SAHierarchyExact.sumR (p - 1) (fun a0 => SAHierarchyExact.sumR p (fun b => y (affMap p (a0 + 1) b []))) =
      SAHierarchyExact.sumR (p - 1) (fun _ => (p : Int) * (D : Int)) :=
    sumR_congr_ext (fun a0 _ => hin a0)
  rw [hout, hconst, Int.mul_assoc]

private theorem ybar_singleton (p : Nat) (y : List Nat → Int) :
    ybar p y [0] = ((p - 1 : Nat) : Int) * SAHierarchyExact.sumR p (fun x => y [x]) := by
  unfold ybar
  have hconst : ∀ n (c : Int), SAHierarchyExact.sumR n (fun _ => c) = (n : Int) * c := by
    intro n c; induction n with
    | zero => simp [SAHierarchyExact.sumR]
    | succ m ih => unfold SAHierarchyExact.sumR; rw [ih]; simp only [Int.natCast_add, Int.add_mul]; omega
  have hin : ∀ a0, SAHierarchyExact.sumR p (fun b => y (affMap p (a0 + 1) b [0])) =
      SAHierarchyExact.sumR p (fun x => y [x]) := by
    intro a0
    apply sumR_congr_ext; intro b hb
    unfold affMap; simp [sortDedup, insertSorted, Nat.mod_eq_of_lt hb]
  have hout : SAHierarchyExact.sumR (p - 1) (fun a0 => SAHierarchyExact.sumR p (fun b => y (affMap p (a0 + 1) b [0]))) =
      SAHierarchyExact.sumR (p - 1) (fun _ => SAHierarchyExact.sumR p (fun x => y [x])) :=
    sumR_congr_ext (fun a0 _ => hin a0)
  rw [hout, hconst]

private def hasModInvs (p : Nat) : Bool :=
  (List.range (p - 1)).all (fun a0 =>
    let a := a0 + 1
    (List.range (p - 1)).any (fun i0 => (a * (i0 + 1)) % p == 1))

private theorem exists_mod_inv {p : Nat} (hp : 2 ≤ p) (hinv : hasModInvs p = true) {a : Nat} (ha1 : 1 ≤ a) (hap : a < p) :
    ∃ inv : Nat, 1 ≤ inv ∧ inv < p ∧ (a * inv) % p = 1 := by
  unfold hasModInvs at hinv
  rw [List.all_eq_true] at hinv
  have hmem : a - 1 ∈ List.range (p - 1) := List.mem_range.mpr (by omega)
  have h1 := hinv (a - 1) hmem
  rw [List.any_eq_true] at h1
  obtain ⟨i0, hi0, heq⟩ := h1
  rw [List.mem_range] at hi0
  simp only [beq_iff_eq] at heq
  refine ⟨i0 + 1, by omega, by omega, ?_⟩
  have : a - 1 + 1 = a := by omega
  rwa [this] at heq

/-- **Exact `AGL(1, F_p)` Invariance of `ybar`**: for prime `p`, `ybar p y (affMap p a b S) = ybar p y S`! -/
private theorem ybar_affMap_eq {p : Nat} (hp : 2 ≤ p) (hinv : hasModInvs p = true)
    (y : List Nat → Int) {a b : Nat} (ha1 : 1 ≤ a) (hap : a < p) (_hb : b < p) (S : List Nat) :
    ybar p y (affMap p a b S) = ybar p y S := by
  obtain ⟨inv, hinv1, hinvp, hainv⟩ := exists_mod_inv hp hinv ha1 hap
  unfold ybar
  -- Step 1: Compose affMap inside the double sum, then shift b' by a' * b mod p!
  have hshift : ∀ a0, a0 < p - 1 →
      SAHierarchyExact.sumR p (fun b' => y (affMap p (a0 + 1) b' (affMap p a b S))) =
      SAHierarchyExact.sumR p (fun b'' => y (affMap p (((a0 + 1) * a) % p) b'' S)) := by
    intro a0 _
    have hc : SAHierarchyExact.sumR p (fun b' => y (affMap p (a0 + 1) b' (affMap p a b S))) =
        SAHierarchyExact.sumR p (fun b' => y (affMap p (((a0 + 1) * a) % p) (((a0 + 1) * b + b') % p) S)) :=
      sumR_congr_ext (fun b' _ => by rw [affMap_comp])
    rw [hc]
    let shift := ((a0 + 1) * b) % p
    have hsh : shift < p := Nat.mod_lt _ (by omega)
    have hrew : SAHierarchyExact.sumR p (fun b' => y (affMap p (((a0 + 1) * a) % p) (((a0 + 1) * b + b') % p) S)) =
        SAHierarchyExact.sumR p (fun b' => y (affMap p (((a0 + 1) * a) % p) ((shift + b') % p) S)) := by
      apply sumR_congr_ext; intro b' _
      have : ((a0 + 1) * b + b') % p = (shift + b') % p :=
        (show (shift + b') % p = ((a0 + 1) * b + b') % p by dsimp only [shift]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]).symm
      rw [this]
    rw [hrew]
    apply sumR_bijection p (fun b' => (shift + b') % p) (fun b'' => (b'' + (p - shift)) % p)
      (fun b'' => y (affMap p (((a0 + 1) * a) % p) b'' S))
    · intro i hi; refine ⟨Nat.mod_lt _ (by omega), ?_⟩
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : shift + i + (p - shift) = i + p := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · intro j hj; refine ⟨Nat.mod_lt _ (by omega), ?_⟩
      have hmodR : (shift + (j + (p - shift)) % p) % p = (shift + (j + (p - shift))) % p := by
        rw [Nat.add_mod shift, Nat.mod_mod (j + (p - shift)) p, ← Nat.add_mod]
      have hsum : shift + (j + (p - shift)) = j + p := by omega
      rw [hmodR, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  rw [sumR_congr_ext hshift]
  -- Step 2: Biject a0 in [0, p-1) via a0 |-> ((a0 + 1) * a) % p - 1 with inverse a1 |-> ((a1 + 1) * inv) % p - 1!
  have hnz : ∀ x, 1 ≤ x → x < p → ∀ c, 1 ≤ c → c < p → (∃ ci, (c * ci) % p = 1) → 1 ≤ (x * c) % p := by
    intro x hx1 hxp c _ _ ⟨ci, hci⟩
    by_cases hz : (x * c) % p = 0
    · exfalso
      have h1 : (x * (c * ci)) % p = x % p := by
        rw [Nat.mul_mod, hci, Nat.mul_one, Nat.mod_mod]
      have h2 : (x * (c * ci)) % p = ((x * c) % p * ci) % p :=
        (show ((x * c) % p * ci) % p = (x * (c * ci)) % p by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]).symm
      rw [hz, Nat.zero_mul, Nat.zero_mod] at h2
      rw [h2, Nat.mod_eq_of_lt hxp] at h1; omega
    · omega
  have hfa : ∀ a0, a0 < p - 1 →
      (((a0 + 1) * a) % p - 1) + 1 = ((a0 + 1) * a) % p := by
    intro a0 ha0
    have hpos := hnz (a0 + 1) (by omega) (by omega) a ha1 hap ⟨inv, hainv⟩
    omega
  have hrew2 : SAHierarchyExact.sumR (p - 1) (fun a0 => SAHierarchyExact.sumR p (fun b'' => y (affMap p (((a0 + 1) * a) % p) b'' S))) =
      SAHierarchyExact.sumR (p - 1) (fun a0 => SAHierarchyExact.sumR p (fun b'' => y (affMap p ((((a0 + 1) * a) % p - 1) + 1) b'' S))) :=
    sumR_congr_ext (fun a0 ha0 => by rw [hfa a0 ha0])
  rw [hrew2]
  apply sumR_bijection (p - 1)
    (fun a0 => ((a0 + 1) * a) % p - 1)
    (fun a1 => ((a1 + 1) * inv) % p - 1)
    (fun k => SAHierarchyExact.sumR p (fun b'' => y (affMap p (k + 1) b'' S)))
  · intro i hi
    have hpos := hnz (i + 1) (by omega) (by omega) a ha1 hap ⟨inv, hainv⟩
    have hlt : ((i + 1) * a) % p < p := Nat.mod_lt _ (by omega)
    refine ⟨by omega, ?_⟩
    have e1 : (((i + 1) * a) % p - 1) + 1 = ((i + 1) * a) % p := by omega
    have h1 : (((i + 1) * a) % p * inv) % p = i + 1 := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc, Nat.mul_mod (i + 1), hainv, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    rw [e1, h1]; omega
  · intro j hj
    have hinv_a : (inv * a) % p = 1 := by rw [Nat.mul_comm]; exact hainv
    have hpos := hnz (j + 1) (by omega) (by omega) inv hinv1 hinvp ⟨a, hinv_a⟩
    have hlt : ((j + 1) * inv) % p < p := Nat.mod_lt _ (by omega)
    refine ⟨by omega, ?_⟩
    have e1 : (((j + 1) * inv) % p - 1) + 1 = ((j + 1) * inv) % p := by omega
    have h1 : (((j + 1) * inv) % p * a) % p = j + 1 := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc, Nat.mul_mod (j + 1), hinv_a, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    rw [e1, h1]; omega

private theorem mod_mul_inj {p a b inv : Nat} (hp : 2 ≤ p) (hainv : (a * inv) % p = 1)
    {x y : Nat} (hx : x < p) (hy : y < p) (heq : (a * x + b) % p = (a * y + b) % p) : x = y := by
  -- Use ((a*x+b) + (p - b%p)) % p = (a*x) % p!
  have hcancel_b : ∀ u, ((a * u + b) % p + (p - b % p)) % p = (a * u) % p := by
    intro u
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hb0 : b % p < p := Nat.mod_lt _ (by omega)
    have hstep : (a * u + b + (p - b % p)) % p = (a * u + (b % p + (p - b % p))) % p := by
      have h1 : (b + (p - b % p)) % p = (b % p + (p - b % p)) % p :=
        (show (b % p + (p - b % p)) % p = (b + (p - b % p)) % p by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]).symm
      rw [Nat.add_assoc (a * u), Nat.add_mod (a * u), h1, ← Nat.add_mod]
    rw [hstep, show b % p + (p - b % p) = p from by omega, Nat.add_mod_right]
  have hax : (a * x) % p = (a * y) % p := by
    rw [← hcancel_b x, ← hcancel_b y, heq]
  have hmul : (inv * ((a * x) % p)) % p = (inv * ((a * y) % p)) % p := by rw [hax]
  have hred : ∀ u, u < p → (inv * ((a * u) % p)) % p = u := by
    intro u hu
    rw [Nat.mul_mod inv, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_comm inv a,
        Nat.mul_mod (a * inv), hainv, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hu]
  rw [hred x hx, hred y hy] at hmul
  exact hmul

private theorem hasCyclic3AP_affMap {p a b : Nat} (hp : 2 ≤ p) (hinv : hasModInvs p = true)
    (ha1 : 1 ≤ a) (hap : a < p) {S : List Nat} (hlt : ∀ x ∈ S, x < p)
    (h3 : hasCyclic3AP p S = true) : hasCyclic3AP p (affMap p a b S) = true := by
  obtain ⟨inv, _, _, hainv⟩ := exists_mod_inv hp hinv ha1 hap
  unfold hasCyclic3AP at h3 ⊢
  rw [List.any_eq_true] at h3; obtain ⟨x, hx, h3⟩ := h3
  rw [List.any_eq_true] at h3; obtain ⟨y, hy, h3⟩ := h3
  simp only [Bool.and_eq_true, bne_iff_ne] at h3; obtain ⟨hxy, h3⟩ := h3
  rw [List.any_eq_true] at h3; obtain ⟨z, hz, h3⟩ := h3
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h3; obtain ⟨⟨hzx, hzy⟩, hap_eq⟩ := h3
  have hmem_aff : ∀ u ∈ S, (a * u + b) % p ∈ affMap p a b S := by
    intro u hu; unfold affMap; rw [mem_sortDedup_iff]; exact List.mem_map.mpr ⟨u, hu, rfl⟩
  rw [List.any_eq_true]; refine ⟨(a * x + b) % p, hmem_aff x hx, ?_⟩
  rw [List.any_eq_true]; refine ⟨(a * y + b) % p, hmem_aff y hy, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne]
  refine ⟨fun e => hxy (mod_mul_inj (b := b) hp hainv (hlt x hx) (hlt y hy) e), ?_⟩
  rw [List.any_eq_true]; refine ⟨(a * z + b) % p, hmem_aff z hz, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  refine ⟨⟨fun e => hzx (mod_mul_inj (b := b) hp hainv (hlt z hz) (hlt x hx) e),
           fun e => hzy (mod_mul_inj (b := b) hp hainv (hlt z hz) (hlt y hy) e)⟩, ?_⟩
  have eL : ((a * x + b) % p + (a * z + b) % p) % p = (a * (x + z) + 2 * b) % p := by
    rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1; rw [Nat.mul_add]; omega
  have eR : (2 * ((a * y + b) % p)) % p = (a * (2 * y) + 2 * b) % p := by
    rw [Nat.mul_mod 2, Nat.mod_mod, ← Nat.mul_mod]
    have h2 : 2 * (a * y) = a * (2 * y) := by ac_rfl
    congr 1; rw [Nat.mul_add, h2]
  rw [eL, eR, Nat.add_mod (a * (x + z)), Nat.mul_mod a (x + z), hap_eq, ← Nat.mul_mod, ← Nat.add_mod]

private theorem ybar_zero_3ap {p D : Nat} (hp : 2 ≤ p) (hinv : hasModInvs p = true)
    {y : List Nat → Int} (hy : CyclicSA3Feasible p D y) {S : List Nat}
    (hlt : ∀ x ∈ S, x < p) (h3 : hasCyclic3AP p S = true) : ybar p y S = 0 := by
  unfold ybar
  have hz : ∀ n, SAHierarchyExact.sumR n (fun _ => (0 : Int)) = 0 := by
    intro n; induction n with | zero => rfl | succ m ih => unfold SAHierarchyExact.sumR; rw [ih]; rfl
  have hin : ∀ a0, a0 < p - 1 →
      SAHierarchyExact.sumR p (fun b => y (affMap p (a0 + 1) b S)) = 0 := by
    intro a0 ha0
    have heq : SAHierarchyExact.sumR p (fun b => y (affMap p (a0 + 1) b S)) = SAHierarchyExact.sumR p (fun _ => 0) := by
      apply sumR_congr_ext; intro b _
      apply hy.zero_3ap
      · intro u hu; unfold affMap at hu; rw [mem_sortDedup_iff, List.mem_map] at hu
        obtain ⟨_, _, rfl⟩ := hu; exact Nat.mod_lt _ (by omega)
      · exact hasCyclic3AP_affMap hp hinv (by omega) (by omega) hlt h3
    rw [heq, hz]
  rw [sumR_congr_ext hin, hz]

private theorem ybar_nonneg {p D : Nat} (hp : 2 ≤ p) {y : List Nat → Int} (hy : CyclicSA3Feasible p D y)
    {S : List Nat} (hlen : S.length ≤ 4) : 0 ≤ ybar p y S := by
  unfold ybar
  apply sumR_nonneg_ext; intro a0 _
  apply sumR_nonneg_ext; intro b _
  apply hy.nonneg_set
  · intro u hu; unfold affMap at hu; rw [mem_sortDedup_iff, List.mem_map] at hu
    obtain ⟨_, _, rfl⟩ := hu; exact Nat.mod_lt _ (by omega)
  · unfold affMap; have := length_sortDedup_le (S.map (fun x => ((a0 + 1) * x + b) % p)); simp at this; omega

/-- A lifted cyclic 3-AP template `(w, I, J)` on `E = {0, 1, 2}` over `Z/pZ`. -/
structure CycTemplate where
  w : Nat
  I : List Nat
  J : List Nat

def evalCycTemplate (y : List Nat → Int) (tpl : CycTemplate) : Int :=
  (tpl.w : Int) * (cycSubsets tpl.J).foldl (fun acc T =>
    let sgn : Int := if T.length % 2 == 1 then -1 else 1
    let base := sortDedup (tpl.I ++ T)
    let term := 2 * y base
      - y (sortDedup (0 :: base))
      - y (sortDedup (1 :: base))
      - y (sortDedup (2 :: base))
    acc + sgn * term) 0

def evalCycTemplates (y : List Nat → Int) : List CycTemplate → Int
  | [] => 0
  | t :: ts => evalCycTemplate y t + evalCycTemplates y ts

private theorem ybar_evalCycTemplate_nonneg {p D : Nat} (hp : 3 ≤ p)
    {y : List Nat → Int} (hy : CyclicSA3Feasible p D y) (tpl : CycTemplate)
    (_hI : ∀ x ∈ tpl.I, x < p) (_hJ : ∀ x ∈ tpl.J, x < p) (hlen : tpl.I.length + tpl.J.length ≤ 3) :
    0 ≤ evalCycTemplate (ybar p y) tpl := by
  unfold evalCycTemplate
  apply Int.mul_nonneg (Int.natCast_nonneg tpl.w)
  -- Swap outer foldl over cycSubsets J with the double sumR in ybar!
  have hswap_fold : ∀ (L : List (List Nat)) (g : List Nat → Nat → Nat → Int),
      L.foldl (fun acc T => acc + SAHierarchyExact.sumR (p - 1) (fun a0 => SAHierarchyExact.sumR p (fun b => g T a0 b))) 0 =
      SAHierarchyExact.sumR (p - 1) (fun a0 => SAHierarchyExact.sumR p (fun b => L.foldl (fun acc T => acc + g T a0 b) 0)) := by
    intro L g; induction L with
    | nil =>
      have hz : ∀ n, SAHierarchyExact.sumR n (fun _ => (0 : Int)) = 0 := by
        intro n; induction n with | zero => rfl | succ m ih => unfold SAHierarchyExact.sumR; rw [ih]; rfl
      simp [hz]
    | cons h t ih =>
      simp only [List.foldl_cons, Int.zero_add]
      rw [foldl_add_init, ih, ← sumR_add_ext]
      apply sumR_congr_ext; intro a0 _
      rw [← sumR_add_ext]
      apply sumR_congr_ext; intro b _
      rw [foldl_add_init t (g h a0 b)]
  -- Rewrite each term inside foldl as double sumR!
  let g (T : List Nat) (a0 b : Nat) : Int :=
    let a := a0 + 1
    let sgn : Int := if T.length % 2 == 1 then -1 else 1
    let base := sortDedup (tpl.I ++ T)
    let fS (S : List Nat) := y (affMap p a b S)
    sgn * (2 * fS base - fS (sortDedup (0 :: base)) - fS (sortDedup (1 :: base)) - fS (sortDedup (2 :: base)))
  have hterm_eq : ∀ T,
      (if T.length % 2 == 1 then (-1 : Int) else 1) *
        (2 * ybar p y (sortDedup (tpl.I ++ T))
         - ybar p y (sortDedup (0 :: sortDedup (tpl.I ++ T)))
         - ybar p y (sortDedup (1 :: sortDedup (tpl.I ++ T)))
         - ybar p y (sortDedup (2 :: sortDedup (tpl.I ++ T)))) =
      SAHierarchyExact.sumR (p - 1) (fun a0 => SAHierarchyExact.sumR p (fun b => g T a0 b)) := by
    intro T; dsimp only [g]; unfold ybar
    have hlin : ∀ (n : Nat) (c : Int) (f0 f1 f2 f3 : Nat → Int),
        c * (2 * SAHierarchyExact.sumR n f0 - SAHierarchyExact.sumR n f1 - SAHierarchyExact.sumR n f2 - SAHierarchyExact.sumR n f3) =
        SAHierarchyExact.sumR n (fun i => c * (2 * f0 i - f1 i - f2 i - f3 i)) := by
      intro n c f0 f1 f2 f3
      induction n with
      | zero => simp [SAHierarchyExact.sumR]
      | succ m ih =>
        unfold SAHierarchyExact.sumR; rw [← ih]
        simp only [Int.mul_add, Int.mul_sub]; omega
    rw [hlin (p - 1)]
    apply sumR_congr_ext; intro a0 _
    rw [hlin p]
  have hrew : (cycSubsets tpl.J).foldl (fun acc T =>
        let sgn : Int := if T.length % 2 == 1 then -1 else 1
        let base := sortDedup (tpl.I ++ T)
        let term := 2 * ybar p y base
          - ybar p y (sortDedup (0 :: base))
          - ybar p y (sortDedup (1 :: base))
          - ybar p y (sortDedup (2 :: base))
        acc + sgn * term) 0 =
      (cycSubsets tpl.J).foldl (fun acc T => acc + SAHierarchyExact.sumR (p - 1) (fun a0 => SAHierarchyExact.sumR p (fun b => g T a0 b))) 0 := by
    congr 1; funext acc T; dsimp only; rw [hterm_eq T]
  rw [hrew, hswap_fold]
  apply sumR_nonneg_ext; intro a0 ha0
  apply sumR_nonneg_ext; intro b hb
  -- For fixed (a = a0 + 1, b), show foldl over cycSubsets tpl.J equals the lifted_3ap inequality on mapped I', J'!
  let a := a0 + 1
  let mapEl (x : Nat) : Nat := (a * x + b) % p
  let I' := tpl.I.map mapEl
  let J' := tpl.J.map mapEl
  have hI' : ∀ x ∈ I', x < p := by intro x hx; rw [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; exact Nat.mod_lt _ (by omega)
  have hJ' : ∀ x ∈ J', x < p := by intro x hx; rw [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; exact Nat.mod_lt _ (by omega)
  have hlen' : I'.length + J'.length ≤ 3 := by simp [I', J']; exact hlen
  have hpos_ab := hy.lifted_3ap a b I' J' (by omega) (by omega) hb hI' hJ' hlen'
  -- Show cycSubsets (J.map mapEl) = (cycSubsets J).map (List.map mapEl)!
  have hsub_map : ∀ L : List Nat, cycSubsets (L.map mapEl) = (cycSubsets L).map (List.map mapEl) := by
    intro L; induction L with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, cycSubsets, ih, List.map_append, List.map_map]
      congr 1
  have hfold_map : ∀ (L : List (List Nat)) (f : List Nat → Int),
      (L.map (List.map mapEl)).foldl (fun acc T => acc + f T) 0 =
      L.foldl (fun acc T => acc + f (List.map mapEl T)) 0 := by
    intro L f; induction L with
    | nil => rfl
    | cons h t ih => simp only [List.map_cons, List.foldl_cons, Int.zero_add]; rw [foldl_add_init, foldl_add_init t (f (List.map mapEl h)), ih]
  rw [hsub_map, hfold_map] at hpos_ab
  have hcongr_g : ∀ T,
      g T a0 b =
      (if (List.map mapEl T).length % 2 == 1 then (-1 : Int) else 1) *
        (2 * y (sortDedup (I' ++ List.map mapEl T))
         - y (sortDedup (b :: sortDedup (I' ++ List.map mapEl T)))
         - y (sortDedup (((a + b) % p) :: sortDedup (I' ++ List.map mapEl T)))
         - y (sortDedup (((2 * a + b) % p) :: sortDedup (I' ++ List.map mapEl T)))) := by
    intro T; dsimp only [g]; rw [List.length_map]
    have hbase : affMap p a b (sortDedup (tpl.I ++ T)) = sortDedup (I' ++ List.map mapEl T) := by
      unfold affMap
      apply sortDedup_eq_of_mem_iff; intro u
      simp only [List.mem_map, mem_sortDedup_iff, List.mem_append, I', mapEl]
      constructor
      · rintro ⟨x, hx | hx, rfl⟩
        · exact Or.inl ⟨x, hx, rfl⟩
        · exact Or.inr ⟨x, hx, rfl⟩
      · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
        · exact ⟨x, Or.inl hx, rfl⟩
        · exact ⟨x, Or.inr hx, rfl⟩
    have hadd : ∀ c : Nat,
        affMap p a b (sortDedup (c :: sortDedup (tpl.I ++ T))) =
        sortDedup (((a * c + b) % p) :: sortDedup (I' ++ List.map mapEl T)) := by
      intro c; unfold affMap
      apply sortDedup_eq_of_mem_iff; intro u
      simp only [List.mem_map, mem_sortDedup_iff, List.mem_cons, List.mem_append, I', mapEl]
      constructor
      · rintro ⟨x, rfl | hx | hx, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨x, hx, rfl⟩)
        · exact Or.inr (Or.inr ⟨x, hx, rfl⟩)
      · rintro (rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
        · exact ⟨c, Or.inl rfl, rfl⟩
        · exact ⟨x, Or.inr (Or.inl hx), rfl⟩
        · exact ⟨x, Or.inr (Or.inr hx), rfl⟩
    have h0 : (a * 0 + b) % p = b := by simp [Nat.mod_eq_of_lt hb]
    have h1 : (a * 1 + b) % p = (a + b) % p := by simp
    have h2 : (a * 2 + b) % p = (2 * a + b) % p := by rw [Nat.mul_comm a 2]
    rw [hbase, hadd 0, hadd 1, hadd 2, h0, h1, h2]
  have heq_f : (cycSubsets tpl.J).foldl (fun acc T => acc + g T a0 b) 0 =
      (cycSubsets tpl.J).foldl (fun acc T =>
        let sgn : Int := if (List.map mapEl T).length % 2 == 1 then -1 else 1
        let base := sortDedup (I' ++ List.map mapEl T)
        let term := 2 * y base
          - y (sortDedup (b :: base))
          - y (sortDedup (((a + b) % p) :: base))
          - y (sortDedup (((2 * a + b) % p) :: base))
        acc + sgn * term) 0 := by
    congr 1; funext acc T; dsimp only; rw [hcongr_g T]
  rw [heq_f]; exact hpos_ab

/-! ### Fast `AGL(1, F_p)` Orbit Witness & Kernel-Checked Dual Reduction -/

def modInvFast (p x : Nat) : Nat :=
  let rec go (k : Nat) : Nat :=
    match k with
    | 0 => 1
    | m + 1 => if (x * (m + 1)) % p == 1 then m + 1 else go m
  go (p - 1)

private theorem modInvFast_bounds (p x : Nat) (hp : 2 ≤ p) :
    1 ≤ modInvFast p x ∧ modInvFast p x < p := by
  unfold modInvFast
  have hgo : ∀ k, k < p → 1 ≤ modInvFast.go p x k ∧ modInvFast.go p x k < p := by
    intro k; induction k with
    | zero => intro _; unfold modInvFast.go; omega
    | succ m ih =>
      intro hm; unfold modInvFast.go
      split
      · omega
      · exact ih (by omega)
  exact hgo (p - 1) (by omega)

def lexLt : List Nat → List Nat → Bool
  | [], _ :: _ => true
  | _ :: _, [] => false
  | [], [] => false
  | x :: xs, y :: ys => if x < y then true else if y < x then false else lexLt xs ys

/-- Computes an explicit witness `(a, b)` with `1 ≤ a < p, b < p` mapping `S` to a canonical
    `AGL(1, F_p)` orbit representative! Only `modInvFast_bounds` is needed for soundness! -/
def aglWitness (p : Nat) (S : List Nat) : Nat × Nat :=
  match S with
  | [] => (1, 0)
  | [x] => (1, (p - x % p) % p)
  | _ =>
    let pairs := S.flatMap (fun u => S.filterMap (fun v =>
      if u == v then none else
        let d := (v + p - u % p) % p
        let inv := modInvFast p d
        let b := (p - (inv * (u % p)) % p) % p
        some (inv, b)))
    let best := pairs.foldl (fun (acc : (Nat × Nat) × List Nat) (ab : Nat × Nat) =>
      let img := affMap p ab.1 ab.2 S
      if lexLt img acc.2 then (ab, img) else acc) ((1, 0), affMap p 1 0 S)
    best.1

private theorem aglWitness_bounds (p : Nat) (hp : 2 ≤ p) (S : List Nat) :
    1 ≤ (aglWitness p S).1 ∧ (aglWitness p S).1 < p ∧ (aglWitness p S).2 < p := by
  unfold aglWitness
  cases S with
  | nil => dsimp; omega
  | cons x xs =>
    cases xs with
    | nil => dsimp; exact ⟨by omega, by omega, Nat.mod_lt _ (by omega)⟩
    | cons y ys =>
      dsimp only
      have hfold : ∀ (L : List (Nat × Nat)) (init : (Nat × Nat) × List Nat),
          (1 ≤ init.1.1 ∧ init.1.1 < p ∧ init.1.2 < p) →
          (∀ ab ∈ L, 1 ≤ ab.1 ∧ ab.1 < p ∧ ab.2 < p) →
          let res := L.foldl (fun (acc : (Nat × Nat) × List Nat) (ab : Nat × Nat) =>
            let img := affMap p ab.1 ab.2 (x :: y :: ys)
            if lexLt img acc.2 then (ab, img) else acc) init
          1 ≤ res.1.1 ∧ res.1.1 < p ∧ res.1.2 < p := by
        intro L; induction L with
        | nil => intro init hinit _; exact hinit
        | cons ab rest ih =>
          intro init hinit hL
          simp only [List.foldl_cons]
          apply ih
          · split
            · exact hL ab (List.Mem.head _)
            · exact hinit
          · intro z hz; exact hL z (List.Mem.tail _ hz)
      apply hfold
      · dsimp; omega
      · intro ab hab
        rw [List.mem_flatMap] at hab; obtain ⟨u, _, hab⟩ := hab
        rw [List.mem_filterMap] at hab; obtain ⟨v, _, hopt⟩ := hab
        by_cases huv : (u == v) = true
        · simp [huv] at hopt
        · simp only [Bool.eq_false_iff.mpr huv, Bool.false_eq_true, ite_false, Option.some.injEq] at hopt
          subst hopt; dsimp only
          have hm := modInvFast_bounds p ((v + p - u % p) % p) hp
          exact ⟨hm.1, hm.2, Nat.mod_lt _ (by omega)⟩

def aglRep (p : Nat) (S : List Nat) : List Nat :=
  let ab := aglWitness p S
  affMap p ab.1 ab.2 S

def expandCycOne (tpl : CycTemplate) : List (List Nat × Int) :=
  (cycSubsets tpl.J).flatMap (fun T =>
    let sgn : Int := if T.length % 2 == 1 then -1 else 1
    let c : Int := (tpl.w : Int) * sgn
    let base := sortDedup (tpl.I ++ T)
    [(base, 2 * c), (sortDedup (0 :: base), -c), (sortDedup (1 :: base), -c), (sortDedup (2 :: base), -c)])

def expandCycTemplates : List CycTemplate → List (List Nat × Int)
  | [] => []
  | t :: ts => expandCycOne t ++ expandCycTemplates ts

def evalCycTerms (f : List Nat → Int) : List (List Nat × Int) → Int
  | [] => 0
  | (S, c) :: rest => c * f S + evalCycTerms f rest

private theorem evalCycTerms_append (f : List Nat → Int) (L1 L2 : List (List Nat × Int)) :
    evalCycTerms f (L1 ++ L2) = evalCycTerms f L1 + evalCycTerms f L2 := by
  induction L1 with
  | nil => simp [evalCycTerms]
  | cons h t ih => rcases h with ⟨S, c⟩; simp only [List.cons_append, evalCycTerms, ih]; omega

private theorem evalCycTemplates_eq_expand (f : List Nat → Int) (ts : List CycTemplate) :
    evalCycTemplates f ts = evalCycTerms f (expandCycTemplates ts) := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    simp only [evalCycTemplates, expandCycTemplates, evalCycTerms_append, ih]
    congr 1
    unfold evalCycTemplate expandCycOne
    have haux : ∀ (L : List (List Nat)) (g : List Nat → Int),
        (t.w : Int) * L.foldl (fun acc T => acc + g T) 0 =
        L.foldl (fun acc T => acc + (t.w : Int) * g T) 0 := by
      intro L g; induction L with
      | nil => simp
      | cons h r ihr =>
        simp only [List.foldl_cons, Int.zero_add]
        rw [foldl_add_init, foldl_add_init r ((t.w : Int) * g h), Int.mul_add, ihr]
    rw [haux]
    have hflat : ∀ (L : List (List Nat)),
        L.foldl (fun acc T =>
          let sgn : Int := if T.length % 2 == 1 then -1 else 1
          let base := sortDedup (t.I ++ T)
          acc + (t.w : Int) * (sgn * (2 * f base - f (sortDedup (0 :: base)) - f (sortDedup (1 :: base)) - f (sortDedup (2 :: base))))) 0 =
        evalCycTerms f (L.flatMap (fun T =>
          let sgn : Int := if T.length % 2 == 1 then -1 else 1
          let c : Int := (t.w : Int) * sgn
          let base := sortDedup (t.I ++ T)
          [(base, 2 * c), (sortDedup (0 :: base), -c), (sortDedup (1 :: base), -c), (sortDedup (2 :: base), -c)])) := by
      intro L; induction L with
      | nil => rfl
      | cons h r ihr =>
        simp only [List.foldl_cons, List.flatMap_cons, Int.zero_add, evalCycTerms_append]
        rw [foldl_add_init, ihr]
        simp only [evalCycTerms, Int.add_zero, Int.mul_sub, Int.neg_mul, Int.mul_assoc]
        have h2 : (t.w : Int) * ((if h.length % 2 == 1 then (-1 : Int) else 1) * (2 * f (sortDedup (t.I ++ h)))) =
            2 * ((t.w : Int) * ((if h.length % 2 == 1 then (-1 : Int) else 1) * f (sortDedup (t.I ++ h)))) := by ac_rfl
        rw [h2]; omega
    exact hflat (cycSubsets t.J)

def aggCyc (p : Nat) : List (List Nat × Int) → List (List Nat × Int) → List (List Nat × Int)
  | [], acc => acc
  | (S, c) :: rest, acc =>
    if hasCyclic3AP p S then aggCyc p rest acc
    else aggCyc p rest (aggAdd (aglRep p S) c acc)

private theorem evalCycTerms_aggAdd (f : List Nat → Int) (S : List Nat) (c : Int) (acc : List (List Nat × Int)) :
    evalCycTerms f (aggAdd S c acc) = c * f S + evalCycTerms f acc := by
  induction acc with
  | nil => simp [aggAdd, evalCycTerms]
  | cons h t ih =>
    rcases h with ⟨S', c'⟩
    unfold aggAdd
    by_cases heq : S == S'
    · have hs : S = S' := beq_iff_eq.mp heq
      subst hs; simp only [beq_self_eq_true, ite_true, evalCycTerms, Int.add_mul]; omega
    · simp only [Bool.eq_false_iff.mpr heq, Bool.false_eq_true, ite_false, evalCycTerms, ih]; omega

private theorem evalCycTerms_aggCyc {p D : Nat} (hp : 2 ≤ p) (hinv : hasModInvs p = true)
    {y : List Nat → Int} (hy : CyclicSA3Feasible p D y)
    (L acc : List (List Nat × Int)) (hL : ∀ sc ∈ L, ∀ x ∈ sc.1, x < p) :
    evalCycTerms (ybar p y) (aggCyc p L acc) = evalCycTerms (ybar p y) L + evalCycTerms (ybar p y) acc := by
  induction L generalizing acc with
  | nil => simp [aggCyc, evalCycTerms]
  | cons sc rest ih =>
    rcases sc with ⟨S, c⟩
    have hS : ∀ x ∈ S, x < p := hL (S, c) (List.Mem.head _)
    have hrest : ∀ sc' ∈ rest, ∀ x ∈ sc'.1, x < p := fun sc' h' => hL sc' (List.Mem.tail _ h')
    unfold aggCyc
    by_cases h3 : hasCyclic3AP p S = true
    · rw [ite_eq_left h3, ih acc hrest]
      simp only [evalCycTerms, ybar_zero_3ap hp hinv hy hS h3, Int.mul_zero, Int.zero_add]
    · rw [ite_eq_right h3, ih (aggAdd (aglRep p S) c acc) hrest, evalCycTerms_aggAdd]
      have hrep : ybar p y (aglRep p S) = ybar p y S := by
        unfold aglRep
        have hb := aglWitness_bounds p hp S
        exact ybar_affMap_eq hp hinv y hb.1 hb.2.1 hb.2.2 S
      simp only [evalCycTerms, hrep]; omega

def checkCycAgg (c0 c1 : Int) : List (List Nat × Int) → Bool
  | [] => false
  | L =>
    let has0 := L.any (fun sc => sc.1 == [] && sc.2 == c0)
    let has1 := L.any (fun sc => sc.1 == [0] && sc.2 == c1)
    let restOk := L.all (fun sc =>
      if sc.1 == [] then sc.2 == c0
      else if sc.1 == [0] then sc.2 == c1
      else sc.1.length ≤ 4 && sc.2 ≤ 0)
    -- Also ensure [] and [0] appear at most once (guaranteed by aggAdd!)
    let cnt0 := L.foldl (fun n sc => if sc.1 == [] then n + 1 else n) 0
    let cnt1 := L.foldl (fun n sc => if sc.1 == [0] then n + 1 else n) 0
    has0 && has1 && restOk && (cnt0 == 1) && (cnt1 == 1)

private theorem evalCycTerms_checkCycAgg_le {p D : Nat} (hp : 2 ≤ p)
    {y : List Nat → Int} (hy : CyclicSA3Feasible p D y) (c0 c1 : Int) (L : List (List Nat × Int))
    (hchk : checkCycAgg c0 c1 L = true) :
    evalCycTerms (ybar p y) L ≤ c0 * ybar p y [] + c1 * ybar p y [0] := by
  have haux : ∀ (M : List (List Nat × Int)) (n0 n1 : Nat),
      M.all (fun sc => if sc.1 == [] then sc.2 == c0 else if sc.1 == [0] then sc.2 == c1 else sc.1.length ≤ 4 && sc.2 ≤ 0) = true →
      evalCycTerms (ybar p y) M ≤
        ((M.foldl (fun n sc => if sc.1 == [] then n + 1 else n) 0 : Nat) : Int) * (c0 * ybar p y []) +
        ((M.foldl (fun n sc => if sc.1 == [0] then n + 1 else n) 0 : Nat) : Int) * (c1 * ybar p y [0]) := by
    intro M; induction M with
    | nil => intro _ _ _; simp [evalCycTerms]
    | cons sc rest ih =>
      intro _ _ hall
      rcases sc with ⟨S, c⟩
      simp only [List.all_cons, Bool.and_eq_true] at hall
      have ih' := ih 0 0 hall.2
      have hcnt : ∀ (P : List Nat × Int → Bool) (init : Nat) (R : List (List Nat × Int)),
          R.foldl (fun n x => if P x then n + 1 else n) init = init + R.foldl (fun n x => if P x then n + 1 else n) 0 := by
        intro P init R; induction R generalizing init with
        | nil => simp
        | cons x xs ihx =>
          simp only [List.foldl_cons]
          by_cases hp' : P x = true
          · rw [ite_eq_left hp', ite_eq_left hp', ihx (init + 1), ihx 1]; omega
          · rw [ite_eq_right hp', ite_eq_right hp', ihx init]
      simp only [evalCycTerms, List.foldl_cons]
      have h1 := hall.1
      by_cases hS0 : S = []
      · subst hS0
        simp only [beq_self_eq_true, ite_true] at h1 ⊢
        have hc : c = c0 := beq_iff_eq.mp h1
        subst hc
        have h01 : (0 + 1 : Nat) = 1 := rfl
        rw [h01, hcnt (fun sc => sc.1 == []) 1 rest]
        have hneq : ([] == [0]) = false := rfl
        rw [hneq]; simp only [Bool.false_eq_true, ite_false]
        have : ((1 + List.foldl (fun n (sc : List Nat × Int) => if (sc.1 == []) = true then n + 1 else n) 0 rest : Nat) : Int) =
            1 + ((List.foldl (fun n (sc : List Nat × Int) => if (sc.1 == []) = true then n + 1 else n) 0 rest : Nat) : Int) := by omega
        rw [this, Int.add_mul, Int.one_mul]; omega
      · have hbeq0 : (S == []) = false := beq_false_of_ne hS0
        simp only [hbeq0, Bool.false_eq_true, ite_false] at h1 ⊢
        by_cases hS1 : S = [0]
        · subst hS1
          simp only [beq_self_eq_true, ite_true] at h1 ⊢
          have hc : c = c1 := beq_iff_eq.mp h1
          subst hc
          have h01 : (0 + 1 : Nat) = 1 := rfl
          rw [h01, hcnt (fun sc => sc.1 == [0]) 1 rest]
          have : ((1 + List.foldl (fun n (sc : List Nat × Int) => if (sc.1 == [0]) = true then n + 1 else n) 0 rest : Nat) : Int) =
              1 + ((List.foldl (fun n (sc : List Nat × Int) => if (sc.1 == [0]) = true then n + 1 else n) 0 rest : Nat) : Int) := by omega
          rw [this, Int.add_mul, Int.one_mul]; omega
        · have hbeq1 : (S == [0]) = false := beq_false_of_ne hS1
          simp only [hbeq1, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at h1 ⊢
          have hnn := ybar_nonneg hp hy h1.1
          have hle0 : c * ybar p y S ≤ 0 := by
            have := Int.mul_nonneg (show 0 ≤ -c by omega) hnn
            rw [Int.neg_mul] at this; omega
          omega
  unfold checkCycAgg at hchk
  cases L with
  | nil => cases hchk
  | cons h t =>
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨⟨_, _⟩, hrest⟩, hc0⟩, hc1⟩ := hchk
    have hc0' : (h :: t).foldl (fun n sc => if sc.1 == [] then n + 1 else n) 0 = 1 := beq_iff_eq.mp hc0
    have hc1' : (h :: t).foldl (fun n sc => if sc.1 == [0] then n + 1 else n) 0 = 1 := beq_iff_eq.mp hc1
    have hle := haux (h :: t) 0 0 hrest
    rw [hc0', hc1'] at hle
    simp only [Int.ofNat_one, Int.one_mul] at hle
    exact hle

def validCycTemplates (p : Nat) (ts : List CycTemplate) : Bool :=
  ts.all (fun tpl => tpl.I.all (· < p) && tpl.J.all (· < p) && (tpl.I.length + tpl.J.length ≤ 3))

private theorem cyclic_sa3_certified_upper (p c0 c1neg g : Nat) (hp : 3 ≤ p)
    (hinv : hasModInvs p = true) (hg : 0 < g)
    (hc0 : c0 = 8 * g) (hc1 : c1neg = 21 * g)
    (ts : List CycTemplate)
    (hval : validCycTemplates p ts = true)
    (hchk : checkCycAgg (c0 : Int) (-(c1neg : Int)) (aggCyc p (expandCycTemplates ts) []) = true)
    {D : Nat} {y : List Nat → Int} (hy : CyclicSA3Feasible p D y) :
    21 * SAHierarchyExact.sumR p (fun i => y [i]) ≤ 8 * (p : Int) * (D : Int) := by
  have hts_nn : 0 ≤ evalCycTemplates (ybar p y) ts := by
    unfold validCycTemplates at hval
    clear hchk
    induction ts with
    | nil => exact Int.le_refl 0
    | cons t rest ih =>
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hval
      obtain ⟨⟨⟨hI, hJ⟩, hlen⟩, hrest⟩ := hval
      rw [List.all_eq_true] at hI hJ
      have h1 := ybar_evalCycTemplate_nonneg hp hy t (fun x hx => of_decide_eq_true (hI x hx)) (fun x hx => of_decide_eq_true (hJ x hx)) hlen
      have h2 := ih hrest
      unfold evalCycTemplates; omega
  have hlt_exp : ∀ sc ∈ expandCycTemplates ts, ∀ x ∈ sc.1, x < p := by
    unfold validCycTemplates at hval
    clear hchk hts_nn
    induction ts with
    | nil => intro _ hm; cases hm
    | cons t rest ih =>
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hval
      obtain ⟨⟨⟨hI, hJ⟩, _⟩, hrest⟩ := hval
      rw [List.all_eq_true] at hI hJ
      intro sc hsc
      simp only [expandCycTemplates, List.mem_append] at hsc
      rcases hsc with h1 | h2
      · unfold expandCycOne at h1
        rw [List.mem_flatMap] at h1; obtain ⟨T, hT, hmem⟩ := h1
        have hTlt : ∀ x ∈ T, x < p := by
          have hsub : ∀ L M, M ∈ cycSubsets L → ∀ x ∈ M, x ∈ L := by
            intro L; induction L with
            | nil => intro M hM x hx; simp [cycSubsets] at hM; subst hM; cases hx
            | cons a as iha =>
              intro M hM x hx; simp only [cycSubsets, List.mem_append, List.mem_map] at hM
              rcases hM with hM' | ⟨M', hM', rfl⟩
              · exact List.Mem.tail _ (iha M hM' x hx)
              · simp only [List.mem_cons] at hx
                rcases hx with rfl | hx'; exact List.Mem.head _; exact List.Mem.tail _ (iha M' hM' x hx')
          intro x hx; exact of_decide_eq_true (hJ x (hsub t.J T hT x hx))
        have hblt : ∀ x ∈ sortDedup (t.I ++ T), x < p := by
          intro x hx; rw [mem_sortDedup_iff, List.mem_append] at hx
          rcases hx with hx | hx
          · exact of_decide_eq_true (hI x hx)
          · exact hTlt x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · exact hblt
        · intro x hx; rw [mem_sortDedup_iff, List.mem_cons] at hx; rcases hx with rfl | hx; omega; exact hblt x hx
        · intro x hx; rw [mem_sortDedup_iff, List.mem_cons] at hx; rcases hx with rfl | hx; omega; exact hblt x hx
        · intro x hx; rw [mem_sortDedup_iff, List.mem_cons] at hx; rcases hx with rfl | hx; omega; exact hblt x hx
      · exact ih hrest sc h2
  rw [evalCycTemplates_eq_expand] at hts_nn
  have hagg := evalCycTerms_aggCyc (by omega) hinv hy (expandCycTemplates ts) [] hlt_exp
  simp only [evalCycTerms, Int.add_zero] at hagg
  have hle := evalCycTerms_checkCycAgg_le (by omega) hy (c0 : Int) (-(c1neg : Int)) _ hchk
  rw [hagg] at hle
  rw [ybar_empty p D y hy.empty_eq, ybar_singleton p y] at hle
  have hlin : (c1neg : Int) * (((p - 1 : Nat) : Int) * SAHierarchyExact.sumR p (fun i => y [i])) ≤
      (c0 : Int) * (((p - 1 : Nat) : Int) * (p : Int) * (D : Int)) := by
    rw [Int.neg_mul] at hle; omega
  have hp1_pos : (0 : Int) < ((p - 1 : Nat) : Int) * (g : Int) :=
    Int.mul_pos (by omega) (by omega)
  apply scale_div_le_ext hp1_pos
  have hL : (((p - 1 : Nat) : Int) * (g : Int)) * (21 * SAHierarchyExact.sumR p (fun i => y [i])) =
      (c1neg : Int) * (((p - 1 : Nat) : Int) * SAHierarchyExact.sumR p (fun i => y [i])) := by
    rw [hc1]; push_cast; ac_rfl
  have hR : (((p - 1 : Nat) : Int) * (g : Int)) * (8 * (p : Int) * (D : Int)) =
      (c0 : Int) * (((p - 1 : Nat) : Int) * (p : Int) * (D : Int)) := by
    rw [hc0]; push_cast; ac_rfl
  rw [hL, hR]; exact hlin

def cycTemplates_11 : List CycTemplate := [
  { w := 2, I := [0, 5, 7], J := [] },
  { w := 15, I := [0], J := [9, 10] },
  { w := 2, I := [], J := [3, 4, 10] },
  { w := 2, I := [], J := [3, 7, 8] }
]
def cycTemplates_13 : List CycTemplate := [
  { w := 2, I := [0], J := [4, 7] },
  { w := 2, I := [0, 9, 10], J := [] },
  { w := 2, I := [0], J := [10, 12] },
  { w := 11, I := [0], J := [11, 12] },
  { w := 2, I := [], J := [3, 4, 11] },
  { w := 2, I := [], J := [3, 7, 9] }
]
def cycTemplates_17 : List CycTemplate := [
  { w := 8, I := [0, 3, 8], J := [] },
  { w := 10, I := [0], J := [4, 8] },
  { w := 2, I := [0], J := [5, 7] },
  { w := 2, I := [0], J := [7, 8] },
  { w := 31, I := [0], J := [15, 16] },
  { w := 10, I := [], J := [4, 6, 14] },
  { w := 2, I := [], J := [5, 10, 13] }
]
def cycTemplates_19 : List CycTemplate := [
  { w := 18, I := [0], J := [4, 8] },
  { w := 1, I := [0, 6, 7], J := [] },
  { w := 1, I := [0, 6, 14], J := [] },
  { w := 27, I := [0], J := [17, 18] },
  { w := 1, I := [], J := [3, 5, 15] },
  { w := 1, I := [], J := [3, 7, 8] },
  { w := 1, I := [], J := [3, 13, 15] },
  { w := 1, I := [], J := [4, 5, 15] },
  { w := 2, I := [5, 7, 15], J := [] },
  { w := 8, I := [], J := [7, 8, 9] }
]

private theorem hinv_11 : hasModInvs 11 = true := by decide
private theorem hval_11 : validCycTemplates 11 cycTemplates_11 = true := by decide
private theorem hchk_11 : checkCycAgg 8 (-21) (aggCyc 11 (expandCycTemplates cycTemplates_11) []) = true := by decide

private theorem hinv_13 : hasModInvs 13 = true := by decide
private theorem hval_13 : validCycTemplates 13 cycTemplates_13 = true := by decide
private theorem hchk_13 : checkCycAgg 8 (-21) (aggCyc 13 (expandCycTemplates cycTemplates_13) []) = true := by decide

private theorem hinv_17 : hasModInvs 17 = true := by decide
private theorem hval_17 : validCycTemplates 17 cycTemplates_17 = true := by decide
private theorem hchk_17 : checkCycAgg 24 (-63) (aggCyc 17 (expandCycTemplates cycTemplates_17) []) = true := by decide

private theorem hinv_19 : hasModInvs 19 = true := by decide
private theorem hval_19 : validCycTemplates 19 cycTemplates_19 = true := by decide
private theorem hchk_19 : checkCycAgg 24 (-63) (aggCyc 19 (expandCycTemplates cycTemplates_19) []) = true := by decide

/-- **THEOREM 2.4 (EXACT ZERO-GAP NON-SYMMETRIC CYCLIC `SA_3(Z/pZ) / p = 8 / 21` FOR `p ∈ {11, 13, 17, 19}`)**:
    For every prime `p ∈ {11, 13, 17, 19}`:
    1. Exact lower bound `SA_3(Z/pZ) >= (8 / 21) * p` via `cycRook3` (`D = 21`).
    2. Exact matching upper bound `21 * ∑ y([i]) <= 8 * p * D` for EVERY (non-symmetric!)
       `CyclicSA3Feasible p D y`, proved via `AGL(1, F_p)` orbit averaging and exact integer duals. -/
theorem cyclic_sa3_exact_8_over_21_primes :
    (∀ p, p ∈ ([11, 13, 17, 19] : List Nat) →
      (∃ y, CyclicSA3Feasible p 21 y ∧ SAHierarchyExact.sumR p (fun i => y [i]) = 8 * (p : Int)) ∧
      (∀ D y, CyclicSA3Feasible p D y →
        21 * SAHierarchyExact.sumR p (fun i => y [i]) ≤ 8 * (p : Int) * (D : Int))) := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨⟨cycRook3, cyclic_rook3_feasible 11 (by decide) (by decide)⟩,
      fun _ _ hy => cyclic_sa3_certified_upper 11 8 21 1 (by decide) hinv_11 (by decide) rfl rfl cycTemplates_11 hval_11 hchk_11 hy⟩
  · exact ⟨⟨cycRook3, cyclic_rook3_feasible 13 (by decide) (by decide)⟩,
      fun _ _ hy => cyclic_sa3_certified_upper 13 8 21 1 (by decide) hinv_13 (by decide) rfl rfl cycTemplates_13 hval_13 hchk_13 hy⟩
  · exact ⟨⟨cycRook3, cyclic_rook3_feasible 17 (by decide) (by decide)⟩,
      fun _ _ hy => cyclic_sa3_certified_upper 17 24 63 3 (by decide) hinv_17 (by decide) rfl rfl cycTemplates_17 hval_17 hchk_17 hy⟩
  · exact ⟨⟨cycRook3, cyclic_rook3_feasible 19 (by decide) (by decide)⟩,
      fun _ _ hy => cyclic_sa3_certified_upper 19 24 63 3 (by decide) hinv_19 (by decide) rfl rfl cycTemplates_19 hval_19 hchk_19 hy⟩

end RookFolnerSAExt
