import RookFolnerSA

/-!
# Link 3: Higher-`k` Exact Rook–Følner Limits (`SA_2(H_6)`, `SA_2(H_8)`), Sharpened `SA_3(H_3)` Window,
# and Exact Zero-Gap Cyclic Prime Group Closures (`SA_3(ℤ_11) = SA_3(ℤ_13) = 8/21`, `SA_2(ℤ_11, k=7) = 186/229`)

Zero-Mathlib, zero-`sorry`, zero-`native_decide` Lean 4.35.0 formalization extending `RookFolnerSA.lean`:
1. **Exact Zero-Gap `lim SA_2(H_6(N)) / N = 105 / 136`** (`sa2_H6_exact_limit_105_over_136`, 8 sym = 16 templates).
2. **Exact Zero-Gap `lim SA_2(H_8(N)) / N = 301 / 358`** (`sa2_H8_exact_limit_301_over_358`, 15 sym = 30 templates).
3. **Sharpened Round-3 Upper Bounds on `H_3(N)`**:
   - `sa3_H3_upper_46_over_117`: breaks `2/5 = 0.400` (`46/117 ≈ 0.393162 < 2/5 < 24/61 < 8/19 < 6/13`).
   - `sa3_H3_upper_848_over_2177`: sharpens to `848/2177 ≈ 0.389527`, cutting `78.6%` of the open `[8/21, 8/19]` gap!
4. **Tightened `SA_2(H_7)` Window `[186/229, 13/16]` on `ℤ`** (`sa2_H7_window_186_229_to_13_16`, gap `< 2.73 × 10⁻⁴`).
5. **Exact Zero-Gap Cyclic Prime Group Closures (via `AGL(1, 𝔽_p)` Orbit Averaging)**:
   - `sa3_cyclic_Z11_exact_8_21`: `SA_3(ℤ_11, k=3) / 11 = 8 / 21` EXACT (3 integer templates)!
   - `sa3_cyclic_Z13_exact_8_21`: `SA_3(ℤ_13, k=3) / 13 = 8 / 21` EXACT (7 integer templates)!
   - `sa2_cyclic_Z11_k7_exact_186_229`: `SA_2(ℤ_11, k=7) / 11 = 186 / 229` EXACT (4 integer templates, higher orbits vanish identically)!
-/

set_option autoImplicit false
set_option maxRecDepth 400000
set_option maxHeartbeats 8000000

namespace RookFolnerExactExt

open SAHierarchyExact RookFolnerSA

/-! ## Part 1. Exact Zero-Gap Limits `SA_2(H_6) = 105/136` and `SA_2(H_8) = 301/358`,
    Sharpened `SA_3(H_3)` Windows, and `SA_2(H_7)` Bracket on `ℤ` -/

def templates_SA2_H6 : List SATemplate := [
  { w := 42, a0 := 2, d0 := 1, I := [], J := [0, 1] },
  { w := 42, a0 := 2, d0 := 1, I := [], J := [8, 9] },
  { w := 16, a0 := 2, d0 := 1, I := [3], J := [1] },
  { w := 16, a0 := 2, d0 := 1, I := [6], J := [8] },
  { w := 42, a0 := 2, d0 := 1, I := [3], J := [9] },
  { w := 42, a0 := 2, d0 := 1, I := [6], J := [0] },
  { w := 42, a0 := 2, d0 := 1, I := [4], J := [8] },
  { w := 42, a0 := 2, d0 := 1, I := [5], J := [1] },
  { w := 16, a0 := 2, d0 := 1, I := [2, 5], J := [] },
  { w := 16, a0 := 2, d0 := 1, I := [4, 7], J := [] },
  { w := 8, a0 := 2, d0 := 1, I := [3, 4], J := [] },
  { w := 8, a0 := 2, d0 := 1, I := [5, 6], J := [] },
  { w := 29, a0 := 2, d0 := 1, I := [3, 5], J := [] },
  { w := 29, a0 := 2, d0 := 1, I := [4, 6], J := [] },
  { w := 9, a0 := 2, d0 := 1, I := [3, 6], J := [] },
  { w := 9, a0 := 2, d0 := 1, I := [3, 6], J := [] }
]

private theorem hvalid_SA2_H6 : validTemplatesBool 6 2 9 templates_SA2_H6 = true := by decide
private theorem hchk_SA2_H6 :
    checkAndCostPatterns [2, 3, 5, 7] 2 420 (-544)
      (normalizeTerms false (expandTemplates 6 templates_SA2_H6)) = some 1770 := by decide
private theorem hE_SA2_H6 : absSumCoeffs (expandTemplates 6 templates_SA2_H6) * 9 = 85140 := by decide

/-- **EXACT ZERO-GAP LIMIT `lim SA_2(H_6(N)) / N = 105 / 136`**: Rook lower bound `105/136` + certified 4D Følner upper limit. -/
theorem sa2_H6_exact_limit_105_over_136 :
    (∀ N : Nat, ∃ y, SARoundSymFeasible 6 2 N 136 y ∧
      sumR N (fun i => y [i]) = 105 * (N : Int)) ∧
    (∀ m : Nat, 1 ≤ m →
      ∀ N : Nat, 85141 * 210 ^ (3542 * m) ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 6 2 N D y →
            136 * (m : Int) * sumR N (fun i => y [i]) ≤
              (105 * (m : Int) + 136) * (N : Int) * (D : Int)) := by
  constructor
  · intro N
    have hlow := rook_sa_lower_all_k_r 6 2 N (by decide)
    exact ⟨rookY 6 2, hlow⟩
  ·
    intro m hm N hN D y h
    have hup := certified_folner_upper_limit 6 2 9 [2, 3, 5, 7] false (by simp)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> omega)
      (by decide) 420 544 (by decide) templates_SA2_H6 1770 hvalid_SA2_H6 hchk_SA2_H6 m hm N
      (by
        rw [hE_SA2_H6]
        have hp : RookFolnerSA.listProd [2, 3, 5, 7] = 210 := rfl
        rw [hp]
        have hmax : max (9 + 1) (85140 + 1) = 85141 := rfl
        have hexp : 2 * (1770 + 1) * m = 3542 * m := by omega
        rw [hmax, hexp]
        exact hN) D y h
    apply scale_div_le (g := 4) (by decide)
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

def templates_SA2_H8 : List SATemplate := [
  { w := 44, a0 := 4, d0 := 1, I := [], J := [0, 3] },
  { w := 44, a0 := 4, d0 := 1, I := [], J := [12, 15] },
  { w := 22, a0 := 4, d0 := 1, I := [], J := [1, 2] },
  { w := 22, a0 := 4, d0 := 1, I := [], J := [13, 14] },
  { w := 41, a0 := 4, d0 := 1, I := [], J := [1, 3] },
  { w := 41, a0 := 4, d0 := 1, I := [], J := [12, 14] },
  { w := 22, a0 := 4, d0 := 1, I := [], J := [2, 3] },
  { w := 22, a0 := 4, d0 := 1, I := [], J := [12, 13] },
  { w := 41, a0 := 4, d0 := 1, I := [4], J := [2] },
  { w := 41, a0 := 4, d0 := 1, I := [11], J := [13] },
  { w := 22, a0 := 4, d0 := 1, I := [4], J := [14] },
  { w := 22, a0 := 4, d0 := 1, I := [11], J := [1] },
  { w := 68, a0 := 4, d0 := 1, I := [5], J := [3] },
  { w := 68, a0 := 4, d0 := 1, I := [10], J := [12] },
  { w := 50, a0 := 4, d0 := 1, I := [7], J := [3] },
  { w := 50, a0 := 4, d0 := 1, I := [8], J := [12] },
  { w := 69, a0 := 4, d0 := 1, I := [7], J := [13] },
  { w := 69, a0 := 4, d0 := 1, I := [8], J := [2] },
  { w := 44, a0 := 4, d0 := 1, I := [7], J := [15] },
  { w := 44, a0 := 4, d0 := 1, I := [8], J := [0] },
  { w := 19, a0 := 4, d0 := 1, I := [4, 5], J := [] },
  { w := 19, a0 := 4, d0 := 1, I := [10, 11], J := [] },
  { w := 56, a0 := 4, d0 := 1, I := [4, 6], J := [] },
  { w := 56, a0 := 4, d0 := 1, I := [9, 11], J := [] },
  { w := 6, a0 := 4, d0 := 1, I := [4, 9], J := [] },
  { w := 6, a0 := 4, d0 := 1, I := [6, 11], J := [] },
  { w := 3, a0 := 4, d0 := 1, I := [4, 11], J := [] },
  { w := 3, a0 := 4, d0 := 1, I := [4, 11], J := [] },
  { w := 87, a0 := 4, d0 := 1, I := [7, 8], J := [] },
  { w := 87, a0 := 4, d0 := 1, I := [7, 8], J := [] }
]

private theorem hvalid_SA2_H8 : validTemplatesBool 8 2 15 templates_SA2_H8 = true := by decide
private theorem hchk_SA2_H8 :
    checkAndCostPatterns [2, 3, 5, 7, 11, 13] 2 1806 (-2148)
      (normalizeTerms false (expandTemplates 8 templates_SA2_H8)) = some 6514 := by decide
private theorem hE_SA2_H8 : absSumCoeffs (expandTemplates 8 templates_SA2_H8) * 15 = 573750 := by decide

/-- **EXACT ZERO-GAP LIMIT `lim SA_2(H_8(N)) / N = 301 / 358`**: Rook lower bound `301/358` + certified 6D Følner upper limit. -/
theorem sa2_H8_exact_limit_301_over_358 :
    (∀ N : Nat, ∃ y, SARoundSymFeasible 8 2 N 358 y ∧
      sumR N (fun i => y [i]) = 301 * (N : Int)) ∧
    (∀ m : Nat, 1 ≤ m →
      ∀ N : Nat, 573751 * 30030 ^ (13030 * m) ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 8 2 N D y →
            358 * (m : Int) * sumR N (fun i => y [i]) ≤
              (301 * (m : Int) + 358) * (N : Int) * (D : Int)) := by
  constructor
  · intro N
    have hlow := rook_sa_lower_all_k_r 8 2 N (by decide)
    exact ⟨rookY 8 2, hlow⟩
  ·
    intro m hm N hN D y h
    have hup := certified_folner_upper_limit 8 2 15 [2, 3, 5, 7, 11, 13] false (by simp)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
      (by decide) 1806 2148 (by decide) templates_SA2_H8 6514 hvalid_SA2_H8 hchk_SA2_H8 m hm N
      (by
        rw [hE_SA2_H8]
        have hp : RookFolnerSA.listProd [2, 3, 5, 7, 11, 13] = 30030 := rfl
        rw [hp]
        have hmax : max (15 + 1) (573750 + 1) = 573751 := rfl
        have hexp : 2 * (6514 + 1) * m = 13030 * m := by omega
        rw [hmax, hexp]
        exact hN) D y h
    apply scale_div_le (g := 6) (by decide)
    have hL : (6 : Int) * (358 * (m : Int) * sumR N (fun i => y [i])) =
        (2148 : Int) * (m : Int) * sumR N (fun i => y [i]) := by
      have : (6 : Int) * 358 = 2148 := rfl
      rw [← Int.mul_assoc, ← Int.mul_assoc, this]
    have hR : (6 : Int) * ((301 * (m : Int) + 358) * (N : Int) * (D : Int)) =
        (1806 * (m : Int) + 2148) * (N : Int) * (D : Int) := by
      have h1 : (6 : Int) * (301 * (m : Int) + 358) = 1806 * (m : Int) + 2148 := by omega
      rw [← Int.mul_assoc, ← Int.mul_assoc, h1]
    rw [hL, hR]
    exact hup

def templates_SA3_H3_M8 : List SATemplate := [
  { w := 66, a0 := 0, d0 := 1, I := [], J := [4, 5, 7] },
  { w := 66, a0 := 6, d0 := 1, I := [], J := [1, 3, 4] },
  { w := 34, a0 := 0, d0 := 1, I := [0], J := [4, 5] },
  { w := 34, a0 := 6, d0 := 1, I := [8], J := [3, 4] },
  { w := 54, a0 := 0, d0 := 1, I := [0], J := [4, 7] },
  { w := 54, a0 := 6, d0 := 1, I := [8], J := [1, 4] },
  { w := 20, a0 := 0, d0 := 1, I := [1], J := [6, 7] },
  { w := 20, a0 := 6, d0 := 1, I := [7], J := [1, 2] },
  { w := 363, a0 := 0, d0 := 1, I := [2], J := [3, 4] },
  { w := 363, a0 := 6, d0 := 1, I := [6], J := [4, 5] },
  { w := 18, a0 := 0, d0 := 1, I := [2], J := [3, 7] },
  { w := 18, a0 := 6, d0 := 1, I := [6], J := [1, 5] },
  { w := 78, a0 := 0, d0 := 1, I := [0, 6], J := [4] },
  { w := 78, a0 := 6, d0 := 1, I := [2, 8], J := [4] },
  { w := 14, a0 := 0, d0 := 1, I := [0, 3, 7], J := [] },
  { w := 14, a0 := 6, d0 := 1, I := [1, 5, 8], J := [] },
  { w := 32, a0 := 0, d0 := 2, I := [0], J := [5, 7] },
  { w := 32, a0 := 4, d0 := 2, I := [8], J := [1, 3] },
  { w := 70, a0 := 0, d0 := 2, I := [0, 6, 7], J := [] },
  { w := 70, a0 := 4, d0 := 2, I := [1, 2, 8], J := [] },
  { w := 12, a0 := 0, d0 := 3, I := [4, 6], J := [7] },
  { w := 12, a0 := 2, d0 := 3, I := [2, 4], J := [1] },
  { w := 12, a0 := 0, d0 := 3, I := [0, 1, 4], J := [] },
  { w := 12, a0 := 2, d0 := 3, I := [4, 7, 8], J := [] },
  { w := 66, a0 := 0, d0 := 3, I := [0, 2, 5], J := [] },
  { w := 66, a0 := 2, d0 := 3, I := [3, 6, 8], J := [] },
  { w := 2, a0 := 0, d0 := 3, I := [0, 2, 7], J := [] },
  { w := 2, a0 := 2, d0 := 3, I := [1, 6, 8], J := [] },
  { w := 19, a0 := 1, d0 := 3, I := [4], J := [0, 8] },
  { w := 19, a0 := 1, d0 := 3, I := [4], J := [0, 8] },
  { w := 72, a0 := 0, d0 := 4, I := [], J := [1, 3, 7] },
  { w := 72, a0 := 0, d0 := 4, I := [], J := [1, 5, 7] }
]

private theorem hvalid_SA3_H3_M8 : validTemplatesBool 3 3 8 templates_SA3_H3_M8 = true := by decide
private theorem hchk_SA3_H3_M8 :
    checkAndCostPatterns [2, 3, 5, 7] 3 552 (-1404)
      (normalizeTerms true (expandTemplates 3 templates_SA3_H3_M8)) = some 4652 := by decide
private theorem hE_SA3_H3_M8 : absSumCoeffs (expandTemplates 3 templates_SA3_H3_M8) * 8 = 288640 := by decide

/-- **SHARPENED ROUND-3 UPPER BOUND `limsup SA_3(H_3(N)) / N ≤ 46 / 117 ≈ 0.393162 < 2/5`**: breaks the `2/5` barrier unconditionally. -/
theorem sa3_H3_upper_46_over_117 :
    ∀ m : Nat, 1 ≤ m →
      ∀ N : Nat, 288641 * 210 ^ (9306 * m) ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 3 3 N D y →
            117 * (m : Int) * sumR N (fun i => y [i]) ≤
              (46 * (m : Int) + 117) * (N : Int) * (D : Int) := by
    intro m hm N hN D y h
    have hup := certified_folner_upper_limit 3 3 8 [2, 3, 5, 7] true (fun _ => ⟨rfl, by decide⟩)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> omega)
      (by decide) 552 1404 (by decide) templates_SA3_H3_M8 4652 hvalid_SA3_H3_M8 hchk_SA3_H3_M8 m hm N
      (by
        rw [hE_SA3_H3_M8]
        have hp : RookFolnerSA.listProd [2, 3, 5, 7] = 210 := rfl
        rw [hp]
        have hmax : max (8 + 1) (288640 + 1) = 288641 := rfl
        have hexp : 2 * (4652 + 1) * m = 9306 * m := by omega
        rw [hmax, hexp]
        exact hN) D y h
    apply scale_div_le (g := 12) (by decide)
    have hL : (12 : Int) * (117 * (m : Int) * sumR N (fun i => y [i])) =
        (1404 : Int) * (m : Int) * sumR N (fun i => y [i]) := by
      have : (12 : Int) * 117 = 1404 := rfl
      rw [← Int.mul_assoc, ← Int.mul_assoc, this]
    have hR : (12 : Int) * ((46 * (m : Int) + 117) * (N : Int) * (D : Int)) =
        (552 * (m : Int) + 1404) * (N : Int) * (D : Int) := by
      have h1 : (12 : Int) * (46 * (m : Int) + 117) = 552 * (m : Int) + 1404 := by omega
      rw [← Int.mul_assoc, ← Int.mul_assoc, h1]
    rw [hL, hR]
    exact hup

def templates_SA3_H3_M10 : List SATemplate := [
  { w := 84, a0 := 0, d0 := 1, I := [], J := [3, 7, 9] },
  { w := 84, a0 := 8, d0 := 1, I := [], J := [1, 3, 7] },
  { w := 18, a0 := 0, d0 := 1, I := [], J := [6, 8, 9] },
  { w := 18, a0 := 8, d0 := 1, I := [], J := [1, 2, 4] },
  { w := 18, a0 := 0, d0 := 1, I := [], J := [7, 8, 10] },
  { w := 18, a0 := 8, d0 := 1, I := [], J := [0, 2, 3] },
  { w := 138, a0 := 0, d0 := 1, I := [0], J := [4, 7] },
  { w := 138, a0 := 8, d0 := 1, I := [10], J := [3, 6] },
  { w := 104, a0 := 0, d0 := 1, I := [0], J := [4, 8] },
  { w := 104, a0 := 8, d0 := 1, I := [10], J := [2, 6] },
  { w := 80, a0 := 0, d0 := 1, I := [0], J := [4, 9] },
  { w := 80, a0 := 8, d0 := 1, I := [10], J := [1, 6] },
  { w := 58, a0 := 0, d0 := 1, I := [1], J := [7, 8] },
  { w := 58, a0 := 8, d0 := 1, I := [9], J := [2, 3] },
  { w := 1038, a0 := 0, d0 := 1, I := [2], J := [3, 4] },
  { w := 1038, a0 := 8, d0 := 1, I := [8], J := [6, 7] },
  { w := 44, a0 := 0, d0 := 1, I := [0, 3], J := [9] },
  { w := 44, a0 := 8, d0 := 1, I := [7, 10], J := [1] },
  { w := 36, a0 := 0, d0 := 1, I := [0, 3, 7], J := [] },
  { w := 36, a0 := 8, d0 := 1, I := [3, 7, 10], J := [] },
  { w := 14, a0 := 0, d0 := 1, I := [1, 7, 8], J := [] },
  { w := 14, a0 := 8, d0 := 1, I := [2, 3, 9], J := [] },
  { w := 96, a0 := 1, d0 := 1, I := [0, 1, 9], J := [] },
  { w := 96, a0 := 7, d0 := 1, I := [1, 9, 10], J := [] },
  { w := 38, a0 := 2, d0 := 1, I := [0, 3], J := [9] },
  { w := 38, a0 := 6, d0 := 1, I := [7, 10], J := [1] },
  { w := 69, a0 := 4, d0 := 1, I := [5], J := [0, 10] },
  { w := 69, a0 := 4, d0 := 1, I := [5], J := [0, 10] },
  { w := 36, a0 := 0, d0 := 2, I := [], J := [6, 7, 9] },
  { w := 36, a0 := 6, d0 := 2, I := [], J := [1, 3, 4] },
  { w := 84, a0 := 0, d0 := 2, I := [0, 6], J := [9] },
  { w := 84, a0 := 6, d0 := 2, I := [4, 10], J := [1] },
  { w := 84, a0 := 0, d0 := 2, I := [0, 6, 7], J := [] },
  { w := 84, a0 := 6, d0 := 2, I := [3, 4, 10], J := [] },
  { w := 6, a0 := 1, d0 := 2, I := [0, 3, 9], J := [] },
  { w := 6, a0 := 5, d0 := 2, I := [1, 7, 10], J := [] },
  { w := 80, a0 := 0, d0 := 3, I := [], J := [5, 8, 9] },
  { w := 80, a0 := 4, d0 := 3, I := [], J := [1, 2, 5] },
  { w := 18, a0 := 0, d0 := 3, I := [0], J := [5, 10] },
  { w := 18, a0 := 4, d0 := 3, I := [10], J := [0, 5] },
  { w := 30, a0 := 0, d0 := 3, I := [4, 6], J := [10] },
  { w := 30, a0 := 4, d0 := 3, I := [4, 6], J := [0] },
  { w := 80, a0 := 0, d0 := 3, I := [0, 1, 4], J := [] },
  { w := 80, a0 := 4, d0 := 3, I := [6, 9, 10], J := [] },
  { w := 38, a0 := 0, d0 := 3, I := [0, 1, 9], J := [] },
  { w := 38, a0 := 4, d0 := 3, I := [1, 9, 10], J := [] },
  { w := 18, a0 := 0, d0 := 3, I := [0, 2, 8], J := [] },
  { w := 18, a0 := 4, d0 := 3, I := [2, 8, 10], J := [] },
  { w := 246, a0 := 0, d0 := 3, I := [0, 2, 9], J := [] },
  { w := 246, a0 := 4, d0 := 3, I := [1, 8, 10], J := [] },
  { w := 116, a0 := 0, d0 := 3, I := [0, 4, 9], J := [] },
  { w := 116, a0 := 4, d0 := 3, I := [1, 6, 10], J := [] },
  { w := 66, a0 := 0, d0 := 3, I := [1, 3, 4], J := [] },
  { w := 66, a0 := 4, d0 := 3, I := [6, 7, 9], J := [] },
  { w := 78, a0 := 1, d0 := 3, I := [], J := [0, 3, 9] },
  { w := 78, a0 := 3, d0 := 3, I := [], J := [1, 7, 10] },
  { w := 38, a0 := 1, d0 := 3, I := [], J := [0, 6, 9] },
  { w := 38, a0 := 3, d0 := 3, I := [], J := [1, 4, 10] },
  { w := 57, a0 := 1, d0 := 3, I := [4], J := [0, 8] },
  { w := 57, a0 := 3, d0 := 3, I := [6], J := [2, 10] },
  { w := 77, a0 := 2, d0 := 3, I := [5], J := [0, 10] },
  { w := 77, a0 := 2, d0 := 3, I := [5], J := [0, 10] },
  { w := 72, a0 := 0, d0 := 5, I := [], J := [1, 7, 8] },
  { w := 72, a0 := 0, d0 := 5, I := [], J := [2, 3, 9] },
  { w := 18, a0 := 0, d0 := 5, I := [0, 7, 8], J := [] },
  { w := 18, a0 := 0, d0 := 5, I := [2, 3, 10], J := [] }
]

private theorem hvalid_SA3_H3_M10 : validTemplatesBool 3 3 10 templates_SA3_H3_M10 = true := by decide
private theorem hchk_SA3_H3_M10 :
    checkAndCostPatterns [2, 3, 5, 7] 3 1696 (-4354)
      (normalizeTerms true (expandTemplates 3 templates_SA3_H3_M10)) = some 16700 := by decide
private theorem hE_SA3_H3_M10 : absSumCoeffs (expandTemplates 3 templates_SA3_H3_M10) * 10 = 1115800 := by decide

/-- **RECORD ROUND-3 UPPER BOUND `limsup SA_3(H_3(N)) / N ≤ 848 / 2177 ≈ 0.389527`**: cuts `78.6%` of the `[8/21, 8/19]` open gap. -/
theorem sa3_H3_upper_848_over_2177 :
    ∀ m : Nat, 1 ≤ m →
      ∀ N : Nat, 1115801 * 210 ^ (33402 * m) ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 3 3 N D y →
            2177 * (m : Int) * sumR N (fun i => y [i]) ≤
              (848 * (m : Int) + 2177) * (N : Int) * (D : Int) := by
    intro m hm N hN D y h
    have hup := certified_folner_upper_limit 3 3 10 [2, 3, 5, 7] true (fun _ => ⟨rfl, by decide⟩)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> omega)
      (by decide) 1696 4354 (by decide) templates_SA3_H3_M10 16700 hvalid_SA3_H3_M10 hchk_SA3_H3_M10 m hm N
      (by
        rw [hE_SA3_H3_M10]
        have hp : RookFolnerSA.listProd [2, 3, 5, 7] = 210 := rfl
        rw [hp]
        have hmax : max (10 + 1) (1115800 + 1) = 1115801 := rfl
        have hexp : 2 * (16700 + 1) * m = 33402 * m := by omega
        rw [hmax, hexp]
        exact hN) D y h
    apply scale_div_le (g := 2) (by decide)
    have hL : (2 : Int) * (2177 * (m : Int) * sumR N (fun i => y [i])) =
        (4354 : Int) * (m : Int) * sumR N (fun i => y [i]) := by
      have : (2 : Int) * 2177 = 4354 := rfl
      rw [← Int.mul_assoc, ← Int.mul_assoc, this]
    have hR : (2 : Int) * ((848 * (m : Int) + 2177) * (N : Int) * (D : Int)) =
        (1696 * (m : Int) + 4354) * (N : Int) * (D : Int) := by
      have h1 : (2 : Int) * (848 * (m : Int) + 2177) = 1696 * (m : Int) + 4354 := by omega
      rw [← Int.mul_assoc, ← Int.mul_assoc, h1]
    rw [hL, hR]
    exact hup

def templates_SA2_H7 : List SATemplate := [
  { w := 103, a0 := 1, d0 := 2, I := [], J := [0, 12] },
  { w := 103, a0 := 1, d0 := 2, I := [], J := [2, 14] },
  { w := 39, a0 := 1, d0 := 2, I := [], J := [1, 8] },
  { w := 39, a0 := 1, d0 := 2, I := [], J := [6, 13] },
  { w := 103, a0 := 1, d0 := 2, I := [], J := [2, 4] },
  { w := 103, a0 := 1, d0 := 2, I := [], J := [10, 12] },
  { w := 152, a0 := 1, d0 := 2, I := [], J := [2, 10] },
  { w := 152, a0 := 1, d0 := 2, I := [], J := [4, 12] },
  { w := 103, a0 := 1, d0 := 2, I := [], J := [2, 12] },
  { w := 103, a0 := 1, d0 := 2, I := [], J := [2, 12] },
  { w := 98, a0 := 1, d0 := 2, I := [], J := [3, 10] },
  { w := 98, a0 := 1, d0 := 2, I := [], J := [4, 11] },
  { w := 938, a0 := 1, d0 := 2, I := [], J := [4, 8] },
  { w := 938, a0 := 1, d0 := 2, I := [], J := [6, 10] },
  { w := 103, a0 := 1, d0 := 2, I := [1], J := [0] },
  { w := 103, a0 := 1, d0 := 2, I := [13], J := [14] },
  { w := 245, a0 := 1, d0 := 2, I := [1], J := [6] },
  { w := 245, a0 := 1, d0 := 2, I := [13], J := [8] },
  { w := 201, a0 := 1, d0 := 2, I := [1], J := [10] },
  { w := 201, a0 := 1, d0 := 2, I := [13], J := [4] },
  { w := 206, a0 := 1, d0 := 2, I := [1], J := [12] },
  { w := 206, a0 := 1, d0 := 2, I := [13], J := [2] },
  { w := 5, a0 := 1, d0 := 2, I := [3], J := [4] },
  { w := 5, a0 := 1, d0 := 2, I := [11], J := [10] },
  { w := 343, a0 := 1, d0 := 2, I := [3], J := [6] },
  { w := 343, a0 := 1, d0 := 2, I := [11], J := [8] },
  { w := 49, a0 := 1, d0 := 2, I := [5], J := [2] },
  { w := 49, a0 := 1, d0 := 2, I := [9], J := [12] },
  { w := 720, a0 := 1, d0 := 2, I := [5], J := [6] },
  { w := 720, a0 := 1, d0 := 2, I := [9], J := [8] },
  { w := 34, a0 := 1, d0 := 2, I := [7], J := [6] },
  { w := 34, a0 := 1, d0 := 2, I := [7], J := [8] },
  { w := 774, a0 := 1, d0 := 2, I := [1, 5], J := [] },
  { w := 774, a0 := 1, d0 := 2, I := [9, 13], J := [] },
  { w := 502, a0 := 1, d0 := 2, I := [1, 13], J := [] },
  { w := 502, a0 := 1, d0 := 2, I := [1, 13], J := [] },
  { w := 1190, a0 := 1, d0 := 2, I := [3, 5], J := [] },
  { w := 1190, a0 := 1, d0 := 2, I := [9, 11], J := [] },
  { w := 103, a0 := 4, d0 := 1, I := [], J := [0, 11] },
  { w := 103, a0 := 4, d0 := 1, I := [], J := [3, 14] },
  { w := 142, a0 := 4, d0 := 1, I := [], J := [3, 11] },
  { w := 142, a0 := 4, d0 := 1, I := [], J := [3, 11] },
  { w := 240, a0 := 4, d0 := 1, I := [4], J := [2] },
  { w := 240, a0 := 4, d0 := 1, I := [10], J := [12] },
  { w := 737, a0 := 4, d0 := 1, I := [5], J := [1] },
  { w := 737, a0 := 4, d0 := 1, I := [9], J := [13] },
  { w := 1227, a0 := 4, d0 := 1, I := [6], J := [2] },
  { w := 1227, a0 := 4, d0 := 1, I := [8], J := [12] }
]

private theorem hvalid_SA2_H7 : validTemplatesBool 7 2 14 templates_SA2_H7 = true := by decide
private theorem hchk_SA2_H7 :
    checkAndCostPatterns [2, 3, 5, 7, 11, 13] 2 21372 (-26304)
      (normalizeTerms false (expandTemplates 7 templates_SA2_H7)) = some 91810 := by decide
private theorem hE_SA2_H7 : absSumCoeffs (expandTemplates 7 templates_SA2_H7) * 14 = 6467496 := by decide

/-- **TIGHTENED `SA_2(H_7)` WINDOW `[186/229, 13/16]` ON `ℤ`**: Rook lower bound `186/229 ≈ 0.812227` + certified upper `13/16 = 0.8125`. -/
theorem sa2_H7_window_186_229_to_13_16 :
    (∀ N : Nat, ∃ y, SARoundSymFeasible 7 2 N 229 y ∧
      sumR N (fun i => y [i]) = 186 * (N : Int)) ∧
    (∀ m : Nat, 1 ≤ m →
      ∀ N : Nat, 6467497 * 30030 ^ (183622 * m) ≤ N →
        ∀ (D : Nat) (y : List Nat → Int),
          SARoundSymFeasible 7 2 N D y →
            16 * (m : Int) * sumR N (fun i => y [i]) ≤
              (13 * (m : Int) + 16) * (N : Int) * (D : Int)) := by
  constructor
  · intro N
    have hlow := rook_sa_lower_all_k_r 7 2 N (by decide)
    exact ⟨rookY 7 2, hlow⟩
  ·
    intro m hm N hN D y h
    have hup := certified_folner_upper_limit 7 2 14 [2, 3, 5, 7, 11, 13] false (by simp)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
      (by decide) 21372 26304 (by decide) templates_SA2_H7 91810 hvalid_SA2_H7 hchk_SA2_H7 m hm N
      (by
        rw [hE_SA2_H7]
        have hp : RookFolnerSA.listProd [2, 3, 5, 7, 11, 13] = 30030 := rfl
        rw [hp]
        have hmax : max (14 + 1) (6467496 + 1) = 6467497 := rfl
        have hexp : 2 * (91810 + 1) * m = 183622 * m := by omega
        rw [hmax, hexp]
        exact hN) D y h
    apply scale_div_le (g := 1644) (by decide)
    have hL : (1644 : Int) * (16 * (m : Int) * sumR N (fun i => y [i])) =
        (26304 : Int) * (m : Int) * sumR N (fun i => y [i]) := by
      have : (1644 : Int) * 16 = 26304 := rfl
      rw [← Int.mul_assoc, ← Int.mul_assoc, this]
    have hR : (1644 : Int) * ((13 * (m : Int) + 16) * (N : Int) * (D : Int)) =
        (21372 * (m : Int) + 26304) * (N : Int) * (D : Int) := by
      have h1 : (1644 : Int) * (13 * (m : Int) + 16) = 21372 * (m : Int) + 26304 := by omega
      rw [← Int.mul_assoc, ← Int.mul_assoc, h1]
    rw [hL, hR]
    exact hup


/-- Strict rational ordering across the exact `SA_2(H_3..H_8)` staircase and tightened `SA_3(H_3)` tower. -/
theorem sa2_and_sa3_strict_rational_orderings :
    6 * 34 < 21 * 13 ∧
    21 * 73 < 52 * 34 ∧
    52 * 136 < 105 * 73 ∧
    105 * 229 < 186 * 136 ∧
    186 * 16 < 13 * 229 ∧
    13 * 358 < 301 * 16 ∧
    8 * 2177 < 848 * 21 ∧
    848 * 117 < 46 * 2177 ∧
    46 * 61 < 24 * 117 ∧
    24 * 5 < 2 * 61 ∧
    2 * 19 < 8 * 5 ∧
    8 * 13 < 6 * 19 := by
  decide

/-! ## Part 2. Exact Zero-Gap Cyclic Prime Group Sherali–Adams Closures (`ℤ_p`, `AGL(1, 𝔽_p)`) -/

/-- Exact Sherali–Adams round-`r` feasibility on the cyclic `k`-AP hypergraph on `ℤ_p`
    (`p` prime, `2 ≤ k ≤ p`), scaled by denominator `D ≥ 1`. -/
structure SACyclicFeasible (p k r D : Nat) (y : List Nat → Int) : Prop where
  hp_pos : 1 ≤ p
  hD_pos : 1 ≤ D
  y_nil : y [] = D
  y_perm : ∀ {L₁ L₂ : List Nat}, (∀ x, x ∈ L₁ ↔ x ∈ L₂) → y L₁ = y L₂
  y_atom_nonneg : ∀ (I J : List Nat),
    I.Nodup → J.Nodup → (∀ x ∈ I, x < p) → (∀ x ∈ J, x < p) →
    (∀ x ∈ I, x ∉ J) → I.length + J.length ≤ r + 1 →
    0 ≤ saAtom y I J
  y_ap_atom_nonneg : ∀ (a b : Nat) (I J : List Nat),
    1 ≤ a → a < p → b < p →
    I.Nodup → J.Nodup → (∀ x ∈ I, x < p) → (∀ x ∈ J, x < p) →
    (∀ x ∈ I, x ∉ J) → I.length + J.length ≤ r →
    0 ≤ ((k - 1 : Nat) : Int) * saAtom y I J -
        sumR k (fun j => saAtom y (((b + j * a) % p) :: I) J)

/-! ### Local Sorted-Dedup & Sum Utilities -/

private def SSorted : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b ∧ SSorted (b :: rest)

private theorem mem_insertSorted_ext (v : Nat) (L : List Nat) (z : Nat) :
    z ∈ insertSorted v L ↔ z = v ∨ z ∈ L := by
  induction L with
  | nil => simp [insertSorted]
  | cons m ms ih =>
    unfold insertSorted
    split
    · simp
    · split
      · rename_i hlt; have heq : v = m := by omega
        subst heq; simp only [List.mem_cons]
        exact ⟨Or.inr, fun h1 => h1.elim Or.inl id⟩
      · simp only [List.mem_cons, ih]
        exact ⟨fun h1 => by rcases h1 with rfl | rfl | hm <;> simp [*],
               fun h1 => by rcases h1 with rfl | rfl | hm <;> simp [*]⟩

private theorem mem_sortDedup_ext (L : List Nat) (z : Nat) : z ∈ sortDedup L ↔ z ∈ L := by
  induction L with
  | nil => simp [sortDedup]
  | cons a as ih => simp only [sortDedup, mem_insertSorted_ext, ih, List.mem_cons]

private theorem ssorted_head_lt {a : Nat} {L : List Nat} (h : SSorted (a :: L)) :
    ∀ x ∈ L, a < x := by
  induction L generalizing a with
  | nil => intro _ hm; cases hm
  | cons b bs ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact Nat.lt_trans h.1 (ih h.2 x hx')

private theorem nodup_of_ssorted : ∀ L : List Nat, SSorted L → L.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => by simp
  | a :: b :: rest, h =>
    List.nodup_cons.mpr ⟨fun hm => by have := ssorted_head_lt h a hm; omega, nodup_of_ssorted (b :: rest) h.2⟩

private theorem ssorted_insertSorted (v : Nat) : ∀ L : List Nat, SSorted L → SSorted (insertSorted v L)
  | [], _ => trivial
  | [m], _ => by
    unfold insertSorted
    split
    · rename_i hlt; exact ⟨hlt, trivial⟩
    · split
      · trivial
      · rename_i h1 h2; exact ⟨by omega, trivial⟩
  | m :: n :: rest, h => by
    unfold insertSorted
    split
    · rename_i hlt; exact ⟨hlt, h⟩
    · split
      · exact h
      · rename_i h1 h2
        have hrec := ssorted_insertSorted v (n :: rest) h.2
        cases h_ins : insertSorted v (n :: rest) with
        | nil =>
          have hm : v ∈ insertSorted v (n :: rest) := (mem_insertSorted_ext v _ v).mpr (Or.inl rfl)
          rw [h_ins] at hm; cases hm
        | cons u us =>
          rw [h_ins] at hrec
          have hu_mem : u ∈ insertSorted v (n :: rest) := by rw [h_ins]; exact List.mem_cons_self
          have hu_lt : m < u := by
            rcases (mem_insertSorted_ext v (n :: rest) u).mp hu_mem with rfl | hmn
            · omega
            · exact ssorted_head_lt h u hmn
          exact ⟨hu_lt, hrec⟩

private theorem ssorted_sortDedup : ∀ L : List Nat, SSorted (sortDedup L)
  | [] => trivial
  | a :: as => ssorted_insertSorted a (sortDedup as) (ssorted_sortDedup as)

private theorem nodup_sortDedup_ext (L : List Nat) : (sortDedup L).Nodup :=
  nodup_of_ssorted (sortDedup L) (ssorted_sortDedup L)

private theorem len_insertSorted_le (v : Nat) : ∀ L : List Nat, (insertSorted v L).length ≤ L.length + 1
  | [] => Nat.le_refl 1
  | m :: ms => by
    unfold insertSorted; split
    · exact Nat.le_refl _
    · split
      · omega
      · have := len_insertSorted_le v ms; simp; omega

private theorem len_sortDedup_le : ∀ L : List Nat, (sortDedup L).length ≤ L.length
  | [] => Nat.le_refl 0
  | a :: as => by
    simp only [sortDedup, List.length_cons]
    exact Nat.le_trans (len_insertSorted_le a (sortDedup as)) (Nat.add_le_add_right (len_sortDedup_le as) 1)

private theorem nodup_len_le_ext : ∀ (L₁ L₂ : List Nat), L₁.Nodup → (∀ x ∈ L₁, x ∈ L₂) → L₁.length ≤ L₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, L₂, hnd, hs => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ L₂ := hs a List.mem_cons_self
    have hL2_pos : 0 < L₂.length := by cases L₂ with | nil => cases ha | cons _ _ => simp
    have hsub2 : ∀ x ∈ as, x ∈ L₂.erase a := fun x hx =>
      (List.mem_erase_of_ne (by intro he; exact hnd.1 (he ▸ hx))).mpr (hs x (List.mem_cons_of_mem a hx))
    have hrec := nodup_len_le_ext as (L₂.erase a) hnd.2 hsub2
    have hlen_er := List.length_erase_of_mem ha
    simp only [List.length_cons]
    omega

private theorem nodup_map_inj_ext {f : Nat → Nat} : ∀ (L : List Nat), L.Nodup →
    (∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) → (L.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: as, hnd, hinj => by
    rw [List.nodup_cons] at hnd
    refine List.nodup_cons.mpr ⟨fun hm => ?_,
      nodup_map_inj_ext as hnd.2 (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
    obtain ⟨b, hb, hba⟩ := List.mem_map.mp hm
    exact hnd.1 ((hinj b (List.mem_cons_of_mem a hb) a List.mem_cons_self hba) ▸ hb)

private theorem nodup_filter_ext (p : Nat → Bool) : ∀ L : List Nat, L.Nodup → (L.filter p).Nodup
  | [], _ => List.nodup_nil
  | a :: as, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.filter_cons]
    cases p a with
    | false => exact nodup_filter_ext p as hnd.2
    | true =>
      exact List.nodup_cons.mpr ⟨fun hm => hnd.1 (List.mem_filter.mp hm).1, nodup_filter_ext p as hnd.2⟩

private theorem len_sortDedup_eq_of_nodup (L : List Nat) (hnd : L.Nodup) : (sortDedup L).length = L.length := by
  have h1 := len_sortDedup_le L
  have h2 := nodup_len_le_ext L (sortDedup L) hnd (fun x hx => (mem_sortDedup_ext L x).mpr hx)
  omega

private theorem sumR_congr_ext {n : Nat} {f g : Nat → Int}
    (h : ∀ i < n, f i = g i) : sumR n f = sumR n g := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumR]; rw [ih (fun i hi => h i (by omega)), h m (by omega)]

private theorem sumR_add_ext (n : Nat) (f g : Nat → Int) :
    sumR n (fun i => f i + g i) = sumR n f + sumR n g := by
  induction n with
  | zero => simp [sumR]
  | succ m ih => simp only [sumR, ih]; omega

private theorem sumR_mul_ext (n : Nat) (c : Int) (f : Nat → Int) :
    sumR n (fun i => c * f i) = c * sumR n f := by
  induction n with
  | zero => simp [sumR]
  | succ m ih => simp only [sumR, ih, Int.mul_add]

private theorem sumR_const_ext (n : Nat) (c : Int) : sumR n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumR]
  | succ m ih =>
    simp only [sumR, ih]
    have : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    rw [this, Int.add_mul, Int.one_mul]

private theorem sumR_nonneg_ext {n : Nat} {f : Nat → Int}
    (h : ∀ i < n, 0 ≤ f i) : 0 ≤ sumR n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    simp only [sumR]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h m (by omega)
    omega

private theorem sumR_bij {n : Nat} (f : Nat → Int) (σ τ : Nat → Nat)
    (hσ : ∀ i < n, σ i < n) (hτ : ∀ i < n, τ i < n)
    (hστ : ∀ i < n, σ (τ i) = i) (hτσ : ∀ i < n, τ (σ i) = i) :
    sumR n (fun i => f (σ i)) = sumR n f := by
  have hsum_fold : ∀ (m : Nat) (g : Nat → Int),
      sumR m g = ((List.range m).map g).foldl (· + ·) 0 := by
    intro m g
    have hfold_snoc : ∀ (L : List Int) (x : Int),
        (L ++ [x]).foldl (· + ·) 0 = L.foldl (· + ·) 0 + x := by
      intro L x; rw [List.foldl_append]; rfl
    induction m with
    | zero => rfl
    | succ k ih =>
      simp only [sumR, List.range_succ, List.map_append, List.map_cons, List.map_nil]
      rw [hfold_snoc, ih]
  rw [hsum_fold, hsum_fold]
  have hfold_add : ∀ (L : List Int) (init : Int),
      L.foldl (· + ·) init = init + L.foldl (· + ·) 0 := by
    intro L; induction L with
    | nil => intro init; simp
    | cons a as ih => intro init; simp only [List.foldl_cons, Int.zero_add]; rw [ih (init + a), ih a]; omega
  have hperm : ∀ (A B : List Nat), A.Nodup → B.Nodup →
      (∀ x, x ∈ A ↔ x ∈ B) → (A.map f).foldl (· + ·) 0 = (B.map f).foldl (· + ·) 0 := by
    intro A; induction A with
    | nil =>
      intro B _ _ heq; cases B with
      | nil => rfl
      | cons b _ => exact absurd ((heq b).mpr List.mem_cons_self) (by simp)
    | cons a as ih =>
      intro B hndA hndB heq
      rw [List.nodup_cons] at hndA
      have haB : a ∈ B := (heq a).mp List.mem_cons_self
      have hndBer : (B.erase a).Nodup := List.Nodup.erase a hndB
      have heq_er : ∀ x, x ∈ as ↔ x ∈ B.erase a := by
        intro x; by_cases hxa : x = a
        · subst hxa
          exact ⟨fun h1 => absurd h1 hndA.1, fun h1 => absurd h1 (List.Nodup.not_mem_erase hndB)⟩
        · rw [List.mem_erase_of_ne hxa]
          exact ⟨fun h1 => (heq x).mp (List.mem_cons_of_mem a h1),
                 fun h1 => (List.mem_cons.mp ((heq x).mpr h1)).elim (fun he => absurd he hxa) id⟩
      have hrec := ih (B.erase a) hndA.2 hndBer heq_er
      have hsplit : ∀ (L : List Nat), a ∈ L → L.Nodup →
          (L.map f).foldl (· + ·) 0 = f a + ((L.erase a).map f).foldl (· + ·) 0 := by
        intro L; induction L with
        | nil => intro hm; cases hm
        | cons x xs ihL =>
          intro hm hndL; rw [List.nodup_cons] at hndL
          by_cases hxa : x = a
          · subst hxa
            simp only [List.erase_cons_head, List.map_cons, List.foldl_cons, Int.zero_add]
            exact hfold_add (xs.map f) (f x)
          · have ha_xs : a ∈ xs := (List.mem_cons.mp hm).elim (fun h1 => absurd h1.symm hxa) id
            have hbeq : (x == a) = false := beq_false_of_ne hxa
            simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.foldl_cons, Int.zero_add]
            rw [hfold_add (xs.map f) (f x), hfold_add ((xs.erase a).map f) (f x), ihL ha_xs hndL.2]
            omega
      simp only [List.map_cons, List.foldl_cons, Int.zero_add]
      rw [hfold_add (as.map f) (f a), hsplit B haB hndB, hrec]
  have hmap_eq : ((List.range n).map (fun i => f (σ i))) = (((List.range n).map σ).map f) := by
    rw [List.map_map]; rfl
  rw [hmap_eq]
  apply hperm ((List.range n).map σ) (List.range n)
  · apply nodup_map_inj_ext (List.range n) List.nodup_range
    intro x hx y hy hxy; rw [List.mem_range] at hx hy
    have := congrArg τ hxy; rwa [hτσ x hx, hτσ y hy] at this
  · exact List.nodup_range
  · intro x; rw [List.mem_map]
    exact ⟨fun ⟨i, hi, heq⟩ => heq ▸ List.mem_range.mpr (hσ i (List.mem_range.mp hi)),
           fun hx => ⟨τ x, List.mem_range.mpr (hτ x (List.mem_range.mp hx)), hστ x (List.mem_range.mp hx)⟩⟩

/-! ### Basic Properties of `SACyclicFeasible` -/

private theorem saCyclic_y_nonneg {p k r D : Nat} {y : List Nat → Int}
    (h : SACyclicFeasible p k r D y) (S : List Nat) (hnd : S.Nodup)
    (hb : ∀ x ∈ S, x < p) (hlen : S.length ≤ r + 1) : 0 ≤ y S := by
  have h1 := h.y_atom_nonneg S [] hnd List.nodup_nil hb (fun _ hm => by simp at hm) (fun _ _ hm => by simp at hm) (by simpa using hlen)
  simpa [saAtom] using h1

private theorem saCyclic_y_cons_le {p k r D : Nat} {y : List Nat → Int}
    (h : SACyclicFeasible p k r D y) {x : Nat} {S : List Nat}
    (hx : x < p) (hnd : S.Nodup) (hb : ∀ z ∈ S, z < p) (hlen : S.length ≤ r) :
    y (x :: S) ≤ y S := by
  by_cases hmem : x ∈ S
  · have heq : y (x :: S) = y S := h.y_perm (fun z => by
      simp only [List.mem_cons]; exact ⟨fun h1 => h1.elim (fun he => he ▸ hmem) id, Or.inr⟩)
    omega
  · have h1 := h.y_atom_nonneg S [x] hnd (by simp) hb (by intro z hz; simp at hz; omega)
      (by intro z hz hz'; simp at hz'; exact hmem (hz' ▸ hz)) (by simp; omega)
    simp only [saAtom] at h1; omega

private theorem saCyclic_y_subset_le {p k r D : Nat} {y : List Nat → Int}
    (h : SACyclicFeasible p k r D y) (A B : List Nat) (hndA : A.Nodup) (hndB : B.Nodup)
    (hbA : ∀ x ∈ A, x < p) (hbB : ∀ x ∈ B, x < p) (hsub : ∀ x ∈ A, x ∈ B) (hlenB : B.length ≤ r + 1) :
    y B ≤ y A := by
  let extra := B.filter (fun x => !(A.elem x))
  have hstep : ∀ (E S : List Nat), E.Nodup → S.Nodup →
      (∀ x ∈ E, x < p) → (∀ x ∈ S, x < p) → (∀ x ∈ E, x ∉ S) →
      E.length + S.length ≤ r + 1 → y (E ++ S) ≤ y S := by
    intro E; induction E with
    | nil => intro S _ _ _ _ _ _; exact Int.le_refl _
    | cons e es ih =>
      intro S hndE hndS hbE hbS hdisj hlen
      rw [List.nodup_cons] at hndE
      have hnd_esS : (es ++ S).Nodup :=
        List.nodup_append.mpr ⟨hndE.2, hndS, fun x hx y hy hxy => hdisj x (List.mem_cons_of_mem e hx) (hxy ▸ hy)⟩
      have hb_esS : ∀ z ∈ es ++ S, z < p := fun z hz =>
        (List.mem_append.mp hz).elim (fun h1 => hbE z (List.mem_cons_of_mem e h1)) (hbS z)
      exact Int.le_trans
        (saCyclic_y_cons_le h (hbE e List.mem_cons_self) hnd_esS hb_esS (by simp at hlen ⊢; omega))
        (ih S hndE.2 hndS (fun z hz => hbE z (List.mem_cons_of_mem e hz)) hbS
          (fun z hz => hdisj z (List.mem_cons_of_mem e hz)) (by simp at hlen; omega))
  have hnd_ex : extra.Nodup := nodup_filter_ext _ B hndB
  have hb_ex : ∀ x ∈ extra, x < p := fun x hx => hbB x (List.mem_filter.mp hx).1
  have hdisj_ex : ∀ x ∈ extra, x ∉ A := by
    intro x hx hm; have h2 := (List.mem_filter.mp hx).2
    rw [List.elem_eq_true_of_mem hm] at h2; simp at h2
  have hequiv : ∀ x, x ∈ extra ++ A ↔ x ∈ B := by
    intro x; rw [List.mem_append]
    constructor
    · intro hx; exact hx.elim (fun h1 => (List.mem_filter.mp h1).1) (hsub x)
    · intro hx; by_cases hm : x ∈ A
      · exact Or.inr hm
      · left; rw [List.mem_filter]; refine ⟨hx, ?_⟩
        cases hel : A.elem x with
        | false => rfl
        | true => exact absurd (List.mem_of_elem_eq_true hel) hm
  have hlen_ex : extra.length + A.length = B.length := by
    have hnd_ea : (extra ++ A).Nodup :=
      List.nodup_append.mpr ⟨hnd_ex, hndA, fun x hx z hz hxz => hdisj_ex x hx (hxz ▸ hz)⟩
    have h1 := nodup_len_le_ext (extra ++ A) B hnd_ea (fun x hx => (hequiv x).mp hx)
    have h2 := nodup_len_le_ext B (extra ++ A) hndB (fun x hx => (hequiv x).mpr hx)
    rw [List.length_append] at h1 h2; omega
  rw [h.y_perm (fun x => (hequiv x).symm)]
  exact hstep extra A hnd_ex hndA hb_ex hbA hdisj_ex (by omega)

private theorem saCyclic_3ap_zero {p r D : Nat} {y : List Nat → Int}
    (h : SACyclicFeasible p 3 r D y) (hr : 2 ≤ r)
    {a b : Nat} (ha : 1 ≤ a) (hap : a < p) (hb : b < p)
    (hnd : [(b + 0 * a) % p, (b + 1 * a) % p, (b + 2 * a) % p].Nodup) :
    y [(b + 0 * a) % p, (b + 1 * a) % p, (b + 2 * a) % p] = 0 := by
  let x0 := (b + 0 * a) % p; let x1 := (b + 1 * a) % p; let x2 := (b + 2 * a) % p
  have hnd01 : [x0, x1].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd ⊢
    exact ⟨fun h0 => hnd.1 (Or.inl h0), by simp⟩
  have hb01 : ∀ z ∈ [x0, x1], z < p := by
    intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> exact Nat.mod_lt _ (by have := h.hp_pos; omega)
  have hapc := h.y_ap_atom_nonneg a b [x0, x1] [] ha hap hb hnd01 List.nodup_nil hb01
    (fun _ hm => by simp at hm) (fun _ _ hm => by simp at hm) (by simp; omega)
  simp only [saAtom, sumR] at hapc
  have heq0 : y (x0 :: [x0, x1]) = y [x0, x1] := h.y_perm (fun z => by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; exact ⟨fun h1 => h1.elim Or.inl id, Or.inr⟩)
  have heq1 : y (x1 :: [x0, x1]) = y [x0, x1] := h.y_perm (fun z => by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; exact ⟨fun h1 => h1.elim (fun he => Or.inr he) id, Or.inr⟩)
  have heq2 : y (x2 :: [x0, x1]) = y [x0, x1, x2] := h.y_perm (fun z => by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨fun h1 => by rcases h1 with rfl | rfl | rfl <;> simp,
           fun h1 => by rcases h1 with rfl | rfl | rfl <;> simp⟩)
  change 0 ≤ (2 : Int) * y [x0, x1] - (0 + y (x0 :: [x0, x1]) + y (x1 :: [x0, x1]) + y (x2 :: [x0, x1])) at hapc
  rw [heq0, heq1, heq2] at hapc
  have hnn : 0 ≤ y [x0, x1, x2] := saCyclic_y_nonneg h [x0, x1, x2] hnd
    (by intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl <;> exact Nat.mod_lt _ (by have := h.hp_pos; omega))
    (by simp; omega)
  dsimp only [x0, x1, x2] at hapc hnn
  omega

def hasCyc3APBool (p : Nat) (S : List Nat) : Bool :=
  S.any (fun x => S.any (fun y => x != y &&
    let z := (2 * y + p - x) % p
    z != x && z != y && S.elem z))

private theorem hasCyc3APBool_sound {p r D : Nat} {y : List Nat → Int}
    (h : SACyclicFeasible p 3 r D y) (hr : 2 ≤ r) (hp3 : 3 ≤ p)
    (S : List Nat) (hnd : S.Nodup) (hb : ∀ z ∈ S, z < p) (hlen : S.length ≤ r + 1)
    (h3 : hasCyc3APBool p S = true) : y S = 0 := by
  unfold hasCyc3APBool at h3; rw [List.any_eq_true] at h3
  obtain ⟨x, hxS, h3⟩ := h3; rw [List.any_eq_true] at h3
  obtain ⟨u, huS, h3⟩ := h3
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc] at h3
  obtain ⟨hxu, hzx, hzu, hzmem⟩ := h3
  have hzS : (2 * u + p - x) % p ∈ S := List.mem_of_elem_eq_true hzmem
  have hxp : x < p := hb x hxS; have hup : u < p := hb u huS
  let a := (u + p - x) % p
  have ha_lt : a < p := Nat.mod_lt _ (by omega)
  have ha_pos : 1 ≤ a := by
    by_cases h0 : a = 0
    · exfalso; dsimp only [a] at h0
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h0
      cases q with
      | zero => omega
      | succ q' => cases q' with
        | zero => omega
        | succ n =>
          have hge2 : 2 * p ≤ p * (n + 1 + 1) := by
            rw [Nat.mul_comm p]; exact Nat.mul_le_mul_right p (by omega)
          omega
    · omega
  have hm0 : (x + 0 * a) % p = x := by simp [Nat.mod_eq_of_lt hxp]
  have hm1 : (x + 1 * a) % p = u := by
    dsimp only [a]; rw [Nat.one_mul, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [show x + (u + p - x) = u + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hup]
  have hm2 : (x + 2 * a) % p = (2 * u + p - x) % p := by
    dsimp only [a]
    have h2 : 2 * ((u + p - x) % p) % p = (2 * (u + p - x)) % p := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [Nat.add_mod, h2, ← Nat.add_mod, show x + 2 * (u + p - x) = (2 * u + p - x) + p by omega, Nat.add_mod_right]
  have hnd3 : [(x + 0 * a) % p, (x + 1 * a) % p, (x + 2 * a) % p].Nodup := by
    rw [hm0, hm1, hm2]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨fun h1 => h1.elim hxu (fun h2 => hzx h2.symm), fun h1 => hzu h1.symm, by simp⟩
  have hzero := saCyclic_3ap_zero h hr ha_pos ha_lt hxp hnd3
  have hle : y S ≤ y [(x + 0 * a) % p, (x + 1 * a) % p, (x + 2 * a) % p] := by
    apply saCyclic_y_subset_le h _ S hnd3 hnd
    · intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;> exact Nat.mod_lt _ (by omega)
    · exact hb
    · intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rw [hm0, hm1, hm2] at hw
      rcases hw with rfl | rfl | rfl; exact hxS; exact huS; exact hzS
    · exact hlen
  have hnn := saCyclic_y_nonneg h S hnd hb hlen
  omega

/-- Cyclic template `(w, I, J)` centered on `[0, 1, ..., k-1]` in `ℤ_p`. -/
structure CycTemplate where
  w : Nat
  I : List Nat
  J : List Nat

def validCycTemplate (p r : Nat) (t : CycTemplate) : Bool :=
  t.I.length + t.J.length ≤ r &&
  listNodupBool t.I && listNodupBool t.J &&
  t.I.all (fun x => x < p) && t.J.all (fun x => x < p) &&
  listDisjointBool t.I t.J

def validCycTemplates (p r : Nat) (ts : List CycTemplate) : Bool :=
  ts.all (validCycTemplate p r)

def cycExpandAtom (I : List Nat) : List Nat → List (List Nat × Int)
  | [] => [(I, 1)]
  | x :: xs => cycExpandAtom I xs ++ (cycExpandAtom (x :: I) xs).map (fun p => (p.1, -p.2))

def expandCycTemplates (k : Nat) : List CycTemplate → List (List Nat × Int)
  | [] => []
  | t :: rest =>
    let atom := cycExpandAtom t.I t.J
    let pos := atom.map (fun p => (p.1, (t.w : Int) * ((k - 1 : Nat) : Int) * p.2))
    let neg := (List.range k).foldr
      (fun j acc => (atom.map (fun p => (j :: p.1, -((t.w : Int) * p.2)))) ++ acc) []
    pos ++ neg ++ expandCycTemplates k rest

def listLexLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if b < a then false else listLexLt as bs

def aglMap (p a b : Nat) (S : List Nat) : List Nat :=
  sortDedup (S.map (fun x => (a * x + b) % p))

def aglCanon (p : Nat) (S : List Nat) : List Nat :=
  let S0 := sortDedup (S.map (fun x => x % p))
  if S0.isEmpty then []
  else
    (List.range (p - 1)).foldl (fun acc a0 =>
      let a := a0 + 1
      (List.range p).foldl (fun acc2 b =>
        let img := aglMap p a b S0
        if acc2.isEmpty || listLexLt img acc2 then img else acc2) acc) []

def hasInvMod (p : Nat) : Bool :=
  (List.range (p - 1)).all (fun a0 =>
    let a := a0 + 1
    (List.range (p - 1)).any (fun b0 => (a * (b0 + 1)) % p == 1))

def normalizeCycTermsGo (p : Nat) (drop3 : Bool) : List (List Nat × Int) → List (List Nat × Int) → List (List Nat × Int)
  | [], acc => acc
  | (S, c) :: rest, acc =>
    let S' := sortDedup (S.map (fun x => x % p))
    if drop3 && hasCyc3APBool p S' then normalizeCycTermsGo p drop3 rest acc
    else normalizeCycTermsGo p drop3 rest (aggAdd (aglCanon p S') c acc)

def normalizeCycTerms (p : Nat) (drop3 : Bool) (L : List (List Nat × Int)) : List (List Nat × Int) :=
  (normalizeCycTermsGo p drop3 L []).filter (fun q => q.2 != 0)

def checkCycPatternsGo (r : Nat) (constC y1C : Int) : List (List Nat × Int) → Int → Int → Bool
  | [], c0, c1 => c0 == constC && c1 == y1C
  | (orb, c) :: rest, c0, c1 =>
    if orb == [] then checkCycPatternsGo r constC y1C rest (c0 + c) c1
    else if orb == [0] then checkCycPatternsGo r constC y1C rest c0 (c1 + c)
    else if orb.length ≤ r + 1 && c ≤ 0 then checkCycPatternsGo r constC y1C rest c0 c1
    else false

def checkCycPatterns (r : Nat) (constC y1C : Int) (P : List (List Nat × Int)) : Bool :=
  checkCycPatternsGo r constC y1C P 0 0

def aglSum (p : Nat) (y : List Nat → Int) (S : List Nat) : Int :=
  sumR (p - 1) (fun a0 => sumR p (fun b => y (S.map (fun x => ((a0 + 1) * x + b) % p))))

private theorem invMod_exists {p : Nat} (hinv : hasInvMod p = true) {a : Nat} (ha1 : 1 ≤ a) (hap : a < p) :
    ∃ c, 1 ≤ c ∧ c < p ∧ (a * c) % p = 1 := by
  unfold hasInvMod at hinv
  have h1 := List.all_eq_true.mp hinv (a - 1) (List.mem_range.mpr (by omega))
  rw [List.any_eq_true] at h1
  obtain ⟨c', hc', hmul⟩ := h1; rw [List.mem_range] at hc'; simp only [beq_iff_eq] at hmul
  rw [show a - 1 + 1 = a by omega] at hmul
  exact ⟨c' + 1, by omega, by omega, hmul⟩

private theorem mod_aff_mod (p a b x : Nat) : (a * (x % p) + b) % p = (a * x + b) % p := by
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]

private theorem agl_inj_mod {p a b : Nat} (hp : 2 ≤ p) (hinv : hasInvMod p = true)
    (ha1 : 1 ≤ a) (hap : a < p) {x y : Nat} (hx : x < p) (hy : y < p)
    (heq : (a * x + b) % p = (a * y + b) % p) : x = y := by
  obtain ⟨c, _, _, hac⟩ := invMod_exists hinv ha1 hap
  have hca : (c * a) % p = 1 := by rw [Nat.mul_comm]; exact hac
  have h1 : (a * x) % p = (a * y) % p := by
    have hadd := congrArg (fun z => (z + (p - b % p)) % p) heq
    have hr : ∀ u, ((u + b) % p + (p - b % p)) % p = u % p := by
      intro u
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hbm : b % p < p := Nat.mod_lt _ (by omega)
      have hsub : (u + b + (p - b % p)) % p = (u + (b % p + (p - b % p))) % p := by
        simp only [Nat.add_assoc, Nat.add_mod, Nat.mod_mod]
      rw [hsub, show b % p + (p - b % p) = p by omega, Nat.add_mod_right]
    rw [hr, hr] at hadd; exact hadd
  have h2 := congrArg (fun z => (c * z) % p) h1
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod, hca, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hx] at h2
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod, hca, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hy] at h2
  exact h2

private theorem aglSum_invariant {p k r D : Nat} {y : List Nat → Int}
    (h : SACyclicFeasible p k r D y) (hinv : hasInvMod p = true)
    (a0 b0 : Nat) (ha0 : 1 ≤ a0) (ha0p : a0 < p) (S : List Nat) :
    aglSum p y (S.map (fun x => (a0 * x + b0) % p)) = aglSum p y S := by
  have hp_pos : 1 ≤ p := h.hp_pos
  obtain ⟨c0, hc0_pos, hc0_lt, hmul1⟩ := invMod_exists hinv ha0 ha0p
  have hmul1' : (c0 * a0) % p = 1 := by rw [Nat.mul_comm]; exact hmul1
  unfold aglSum
  have hrew : ∀ a1 < p - 1, ∀ b < p,
      y ((S.map (fun x => (a0 * x + b0) % p)).map (fun x => ((a1 + 1) * x + b) % p)) =
      y (S.map (fun x => ((((a1 + 1) * a0) % p) * x + ((a1 + 1) * b0 + b) % p) % p)) := by
    intro a1 _ b _
    apply h.y_perm; intro z; rw [List.map_map]; simp only [List.mem_map, Function.comp]
    have hm : ∀ x, ((a1 + 1) * ((a0 * x + b0) % p) + b) % p =
        ((((a1 + 1) * a0) % p) * x + ((a1 + 1) * b0 + b) % p) % p := by
      intro x
      have h1 : ((a1 + 1) * ((a0 * x + b0) % p) + b) % p = ((a1 + 1) * (a0 * x + b0) + b) % p := by
        rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      have h2 : (((a1 + 1) * a0) % p * x + ((a1 + 1) * b0 + b) % p) % p =
          ((a1 + 1) * a0 * x + ((a1 + 1) * b0 + b)) % p := by
        rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1, h2, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
    exact ⟨fun ⟨x, hx, heq⟩ => ⟨x, hx, (hm x).symm.trans heq⟩,
           fun ⟨x, hx, heq⟩ => ⟨x, hx, (hm x).trans heq⟩⟩
  rw [sumR_congr_ext (fun a1 ha1 => sumR_congr_ext (fun b hb => hrew a1 ha1 b hb))]
  have hinner : ∀ a1 < p - 1,
      sumR p (fun b => y (S.map (fun x => (((a1 + 1) * a0) % p * x + ((a1 + 1) * b0 + b) % p) % p))) =
      sumR p (fun b => y (S.map (fun x => (((a1 + 1) * a0) % p * x + b) % p))) := by
    intro a1 _
    let sh := ((a1 + 1) * b0) % p
    have hsh_lt : sh < p := Nat.mod_lt _ (by omega)
    let σ : Nat → Nat := fun b => (sh + b) % p
    let τ : Nat → Nat := fun b => (b + (p - sh)) % p
    have hre : sumR p (fun b => y (S.map (fun x => (((a1 + 1) * a0) % p * x + ((a1 + 1) * b0 + b) % p) % p))) =
        sumR p (fun b => y (S.map (fun x => (((a1 + 1) * a0) % p * x + σ b) % p))) := by
      apply sumR_congr_ext; intro b _
      have heq : ((a1 + 1) * b0 + b) % p = σ b := by
        dsimp only [σ, sh]; simp only [Nat.add_mod, Nat.mod_mod]
      rw [heq]
    rw [hre]
    exact sumR_bij (fun b => y (S.map (fun x => (((a1 + 1) * a0) % p * x + b) % p))) σ τ
      (fun _ _ => Nat.mod_lt _ (by omega)) (fun _ _ => Nat.mod_lt _ (by omega))
      (fun i hi => by
        dsimp only [σ, τ]; generalize sh = s at hsh_lt ⊢
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show s + (i + (p - s)) = i + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi])
      (fun i hi => by
        dsimp only [σ, τ]; generalize sh = s at hsh_lt ⊢
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show s + i + (p - s) = i + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi])
  rw [sumR_congr_ext hinner]
  have hnz : ∀ u, 1 ≤ u → u < p → 1 ≤ (u * a0) % p := by
    intro u hu1 hup; by_cases h0 : (u * a0) % p = 0
    · exfalso
      have h1 : (u * a0 * c0) % p = 0 := by rw [Nat.mul_mod, h0]; simp
      have h2 : (u * a0 * c0) % p = u := by
        rw [Nat.mul_assoc, Nat.mul_mod, hmul1, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hup]
      omega
    · omega
  have hnz_c : ∀ u, 1 ≤ u → u < p → 1 ≤ (u * c0) % p := by
    intro u hu1 hup; by_cases h0 : (u * c0) % p = 0
    · exfalso
      have h1 : (u * c0 * a0) % p = 0 := by rw [Nat.mul_mod, h0]; simp
      have h2 : (u * c0 * a0) % p = u := by
        rw [Nat.mul_assoc, Nat.mul_mod, hmul1', Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hup]
      omega
    · omega
  let σ : Nat → Nat := fun i => ((i + 1) * a0) % p - 1
  let τ : Nat → Nat := fun i => ((i + 1) * c0) % p - 1
  have hre2 : sumR (p - 1) (fun a1 => sumR p (fun b => y (S.map (fun x => (((a1 + 1) * a0) % p * x + b) % p)))) =
      sumR (p - 1) (fun a1 => sumR p (fun b => y (S.map (fun x => ((σ a1 + 1) * x + b) % p)))) := by
    apply sumR_congr_ext; intro a1 ha1
    have hge := hnz (a1 + 1) (by omega) (by omega)
    rw [show σ a1 + 1 = ((a1 + 1) * a0) % p by dsimp only [σ]; omega]
  rw [hre2]
  exact sumR_bij (fun a1 => sumR p (fun b => y (S.map (fun x => ((a1 + 1) * x + b) % p)))) σ τ
    (fun i hi => by dsimp only [σ]; have := Nat.mod_lt ((i + 1) * a0) (by omega : 0 < p); have := hnz (i + 1) (by omega) (by omega); omega)
    (fun i hi => by dsimp only [τ]; have := Nat.mod_lt ((i + 1) * c0) (by omega : 0 < p); have := hnz_c (i + 1) (by omega) (by omega); omega)
    (fun i hi => by
      dsimp only [σ, τ]; have := hnz_c (i + 1) (by omega) (by omega)
      rw [show ((i + 1) * c0) % p - 1 + 1 = ((i + 1) * c0) % p by omega]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc, Nat.mul_mod, hmul1', Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : i + 1 < p)]; omega)
    (fun i hi => by
      dsimp only [σ, τ]; have := hnz (i + 1) (by omega) (by omega)
      rw [show ((i + 1) * a0) % p - 1 + 1 = ((i + 1) * a0) % p by omega]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc, Nat.mul_mod, hmul1, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : i + 1 < p)]; omega)

private theorem aglCanon_in_orbit (p : Nat) (hp : 2 ≤ p) (S : List Nat)
    (hne : (sortDedup (S.map (fun x => x % p))).isEmpty = false) :
    ∃ a0 b0, 1 ≤ a0 ∧ a0 < p ∧ b0 < p ∧ aglCanon p S = aglMap p a0 b0 (sortDedup (S.map (fun x => x % p))) := by
  let S0 := sortDedup (S.map (fun x => x % p))
  have hS0_ne : S0 ≠ [] := by intro h0; dsimp only [S0] at h0; rw [h0] at hne; simp at hne
  have hmap_ne : ∀ a0 b0, aglMap p a0 b0 S0 ≠ [] := by
    intro a0 b0 h0
    cases hS : S0 with
    | nil => exact hS0_ne hS
    | cons x xs =>
      unfold aglMap at h0; rw [hS] at h0
      have hm : (a0 * x + b0) % p ∈ sortDedup (((x :: xs).map (fun z => (a0 * z + b0) % p))) :=
        (mem_sortDedup_ext _ _).mpr List.mem_cons_self
      rw [h0] at hm; cases hm
  have hinner : ∀ (a : Nat) (bs : List Nat) (acc : List Nat),
      (acc = [] ∨ ∃ a0 b0, 1 ≤ a0 ∧ a0 < p ∧ b0 < p ∧ acc = aglMap p a0 b0 S0) →
      1 ≤ a → a < p → (∀ b ∈ bs, b < p) →
      let res := bs.foldl (fun acc2 b =>
        let img := aglMap p a b S0
        if acc2.isEmpty || listLexLt img acc2 then img else acc2) acc
      (res = [] ∧ acc = [] ∧ bs = []) ∨ ∃ a0 b0, 1 ≤ a0 ∧ a0 < p ∧ b0 < p ∧ res = aglMap p a0 b0 S0 := by
    intro a bs; induction bs with
    | nil => intro acc hacc _ _ _; exact hacc.elim (fun h0 => Or.inl ⟨h0, h0, rfl⟩) Or.inr
    | cons b bs' ih =>
      intro acc hacc ha1 hap hbs; simp only [List.foldl_cons]
      have hb_lt : b < p := hbs b List.mem_cons_self
      let next := if acc.isEmpty || listLexLt (aglMap p a b S0) acc then aglMap p a b S0 else acc
      have hnext : ∃ a0 b0, 1 ≤ a0 ∧ a0 < p ∧ b0 < p ∧ next = aglMap p a0 b0 S0 := by
        dsimp only [next]; split
        · exact ⟨a, b, ha1, hap, hb_lt, rfl⟩
        · rename_i hf; rcases hacc with rfl | h2; simp at hf; exact h2
      rcases ih next (Or.inr hnext) ha1 hap (fun x hx => hbs x (List.mem_cons_of_mem b hx)) with ⟨_, hnn, _⟩ | h2
      · obtain ⟨a0, b0, _, _, _, heq⟩ := hnext; exact absurd (heq.symm.trans hnn) (hmap_ne a0 b0)
      · exact Or.inr h2
  have houter : ∀ (as : List Nat) (acc : List Nat),
      (acc = [] ∨ ∃ a0 b0, 1 ≤ a0 ∧ a0 < p ∧ b0 < p ∧ acc = aglMap p a0 b0 S0) →
      (∀ a0 ∈ as, a0 < p - 1) →
      let res := as.foldl (fun acc a0 =>
        let a := a0 + 1
        (List.range p).foldl (fun acc2 b =>
          let img := aglMap p a b S0
          if acc2.isEmpty || listLexLt img acc2 then img else acc2) acc) acc
      (res = [] ∧ acc = [] ∧ as = []) ∨ ∃ a0 b0, 1 ≤ a0 ∧ a0 < p ∧ b0 < p ∧ res = aglMap p a0 b0 S0 := by
    intro as; induction as with
    | nil => intro acc hacc _; exact hacc.elim (fun h0 => Or.inl ⟨h0, h0, rfl⟩) Or.inr
    | cons a0 as' ih =>
      intro acc hacc has; simp only [List.foldl_cons]
      have ha0 : a0 < p - 1 := has a0 List.mem_cons_self
      have hne_rng : List.range p ≠ [] := by
        intro h0; have : (List.range p).length = 0 := by rw [h0]; rfl
        rw [List.length_range] at this; omega
      have h1 := hinner (a0 + 1) (List.range p) acc hacc (by omega) (by omega) (fun b hb => List.mem_range.mp hb)
      have hnext : ∃ a1 b1, 1 ≤ a1 ∧ a1 < p ∧ b1 < p ∧ _ = aglMap p a1 b1 S0 :=
        h1.elim (fun ⟨_, _, hr0⟩ => absurd hr0 hne_rng) id
      rcases ih _ (Or.inr hnext) (fun x hx => has x (List.mem_cons_of_mem a0 hx)) with ⟨_, hnn, _⟩ | h2
      · obtain ⟨a1, b1, _, _, _, heq⟩ := hnext; exact absurd (heq.symm.trans hnn) (hmap_ne a1 b1)
      · exact Or.inr h2
  unfold aglCanon; simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have hne_r : List.range (p - 1) ≠ [] := by
    intro h0; have : (List.range (p - 1)).length = 0 := by rw [h0]; rfl
    rw [List.length_range] at this; omega
  exact (houter (List.range (p - 1)) [] (Or.inl rfl) (fun x hx => List.mem_range.mp hx)).elim
    (fun ⟨_, _, hr0⟩ => absurd hr0 hne_r) id

private theorem aglSum_eq_aglCanon {p k r D : Nat} {y : List Nat → Int}
    (h : SACyclicFeasible p k r D y) (hp : 2 ≤ p) (hinv : hasInvMod p = true) (S : List Nat) :
    aglSum p y S = aglSum p y (aglCanon p S) := by
  let S0 := sortDedup (S.map (fun x => x % p))
  have heq0 : aglSum p y S = aglSum p y S0 := by
    unfold aglSum; apply sumR_congr_ext; intro a0 _; apply sumR_congr_ext; intro b _
    apply h.y_perm; intro z; simp only [List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x % p, (mem_sortDedup_ext _ _).mpr (List.mem_map.mpr ⟨x, hx, rfl⟩), mod_aff_mod p (a0 + 1) b x⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ((mem_sortDedup_ext _ _).mp hu)
      exact ⟨x, hx, (mod_aff_mod p (a0 + 1) b x).symm⟩
  cases hne : S0.isEmpty with
  | true =>
    have hnil : S0 = [] := by cases hS0 : S0 with | nil => rfl | cons _ _ => rw [hS0] at hne; simp at hne
    have hc : aglCanon p S = [] := by unfold aglCanon; change (if S0.isEmpty then [] else _) = []; rw [hne]; rfl
    rw [heq0, hnil, hc]
  | false =>
    obtain ⟨a0, b0, ha1, hap, _, hcan⟩ := aglCanon_in_orbit p hp S hne
    rw [heq0, hcan]
    have hmap : aglSum p y (aglMap p a0 b0 S0) = aglSum p y (S0.map (fun x => (a0 * x + b0) % p)) := by
      unfold aglSum aglMap; apply sumR_congr_ext; intro a1 _; apply sumR_congr_ext; intro b _
      apply h.y_perm; intro z; simp only [List.mem_map, mem_sortDedup_ext]
    rw [hmap, aglSum_invariant h hinv a0 b0 ha1 hap S0]

private theorem evalCycAtom_eq (p a b : Nat) (y : List Nat → Int) :
    ∀ (I J : List Nat),
      saAtom y (I.map (fun x => (a * x + b) % p)) (J.map (fun x => (a * x + b) % p)) =
      (cycExpandAtom I J).foldr (fun t acc => t.2 * y (t.1.map (fun x => (a * x + b) % p)) + acc) 0 := by
  intro I J; induction J generalizing I with
  | nil => simp [saAtom, cycExpandAtom]
  | cons x xs ih =>
    simp only [List.map_cons, saAtom, cycExpandAtom]
    have hfold_app : ∀ (L₁ L₂ : List (List Nat × Int)) (f : List Nat × Int → Int),
        (L₁ ++ L₂).foldr (fun t acc => f t + acc) 0 =
        L₁.foldr (fun t acc => f t + acc) 0 + L₂.foldr (fun t acc => f t + acc) 0 := by
      intro L₁ L₂ f; induction L₁ with | nil => simp | cons u us ih1 => simp [ih1]; omega
    have hfold_neg : ∀ (L : List (List Nat × Int)),
        (L.map (fun t => (t.1, -t.2))).foldr (fun t acc => t.2 * y (t.1.map (fun z => (a * z + b) % p)) + acc) 0 =
        -(L.foldr (fun t acc => t.2 * y (t.1.map (fun z => (a * z + b) % p)) + acc) 0) := by
      intro L; induction L with | nil => simp | cons u us ih1 => simp [ih1, Int.neg_mul]; omega
    rw [hfold_app, hfold_neg, ← ih I, ← ih (x :: I)]; simp only [List.map_cons]; omega

/-- **Universal Certified Cyclic `AGL(1, 𝔽_p)` Upper Bound Theorem**:
    For ANY finite cyclic template list `ts` passing `validCycTemplates`, `hasInvMod p`,
    and `checkCycPatterns r num (-den)`, proves unconditionally for EVERY `SACyclicFeasible p k r D y`:
    `den * (∑_{x=0}^{p-1} y [x]) ≤ num * p * D`! -/
theorem certified_cyclic_upper_bound
    (p k r : Nat) (drop3 : Bool)
    (hdrop : drop3 = true → k = 3 ∧ 2 ≤ r ∧ 3 ≤ p)
    (hp : 2 ≤ p) (hinv : hasInvMod p = true)
    (num den : Nat) (ts : List CycTemplate)
    (hvalid : validCycTemplates p r ts = true)
    (hchk : checkCycPatterns r (num : Int) (-(den : Int))
      (normalizeCycTerms p drop3 (expandCycTemplates k ts)) = true)
    (D : Nat) (y : List Nat → Int) (h : SACyclicFeasible p k r D y) :
    (den : Int) * sumR p (fun i => y [i]) ≤ (num : Int) * (p : Int) * (D : Int) := by
  let L := expandCycTemplates k ts
  have hlen_atom : ∀ (I J : List Nat), ∀ u ∈ cycExpandAtom I J, u.1.length ≤ I.length + J.length := by
    intro I J; induction J generalizing I with
    | nil => intro u hu; simp [cycExpandAtom] at hu; rw [hu]; simp
    | cons x xs ih =>
      intro u hu; simp only [cycExpandAtom, List.mem_append, List.mem_map] at hu
      rcases hu with h1 | ⟨v, hv, rfl⟩
      · have := ih I u h1; simp at this ⊢; omega
      · have := ih (x :: I) v hv; simp at this ⊢; omega
  have hlen_L : ∀ (ts' : List CycTemplate), validCycTemplates p r ts' = true →
      ∀ u ∈ expandCycTemplates k ts', u.1.length ≤ r + 1 := by
    intro ts'; induction ts' with
    | nil => intro _ _ hm; cases hm
    | cons t rest iht =>
      intro hv u hu
      unfold validCycTemplates at hv; simp only [List.all_cons, Bool.and_eq_true] at hv
      have ht := hv.1; unfold validCycTemplate at ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      have hIJ : t.I.length + t.J.length ≤ r := ht.1.1.1.1.1
      unfold expandCycTemplates at hu
      simp only [List.mem_append, List.mem_map] at hu
      rcases hu with (⟨v, hv', rfl⟩ | hneg) | hrest
      · have := hlen_atom t.I t.J v hv'; dsimp only; omega
      · have hfr : ∀ (R : List Nat) (acc : List (List Nat × Int)),
            (∀ w ∈ acc, w.1.length ≤ r + 1) →
            ∀ w ∈ R.foldr (fun j a => ((cycExpandAtom t.I t.J).map (fun q => (j :: q.1, -((t.w : Int) * q.2)))) ++ a) acc,
            w.1.length ≤ r + 1 := by
          intro R; induction R with
          | nil => intro acc hacc; exact hacc
          | cons j js ihj =>
            intro acc hacc w hw; simp only [List.foldr_cons, List.mem_append, List.mem_map] at hw
            rcases hw with ⟨v, hv', rfl⟩ | h2
            · have := hlen_atom t.I t.J v hv'; simp; omega
            · exact ihj acc hacc w h2
        exact hfr (List.range k) [] (fun _ hm => by cases hm) u hneg
      · exact iht hv.2 u hrest
  have hL_len : ∀ u ∈ L, u.1.length ≤ r + 1 := hlen_L ts hvalid
  have hfold_nn : 0 ≤ L.foldr (fun t acc => t.2 * aglSum p y t.1 + acc) 0 := by
    have hnodup_map : ∀ (a b : Nat), 1 ≤ a → a < p → ∀ (S : List Nat),
        S.Nodup → (∀ x ∈ S, x < p) → (S.map (fun x => (a * x + b) % p)).Nodup := by
      intro a b ha hap S hnd hb
      apply nodup_map_inj_ext S hnd
      intro x hx y' hy' hxy; exact agl_inj_mod hp hinv ha hap (hb x hx) (hb y' hy') hxy
    have hdisj_map : ∀ (a b : Nat), 1 ≤ a → a < p → ∀ (I J : List Nat),
        (∀ x ∈ I, x < p) → (∀ x ∈ J, x < p) → (∀ x ∈ I, x ∉ J) →
        ∀ x ∈ I.map (fun z => (a * z + b) % p), x ∉ J.map (fun z => (a * z + b) % p) := by
      intro a b ha hap I J hbI hbJ hdisj x hxI hxJ
      obtain ⟨u, huI, rfl⟩ := List.mem_map.mp hxI
      obtain ⟨v, hvJ, huv⟩ := List.mem_map.mp hxJ
      have := agl_inj_mod hp hinv ha hap (hbI u huI) (hbJ v hvJ) huv.symm
      exact hdisj u huI (this ▸ hvJ)
    have hfold_comm : ∀ (M : List (List Nat × Int)),
        M.foldr (fun t acc => t.2 * aglSum p y t.1 + acc) 0 =
        sumR (p - 1) (fun a0 => sumR p (fun b =>
          M.foldr (fun t acc => t.2 * y (t.1.map (fun x => ((a0 + 1) * x + b) % p)) + acc) 0)) := by
      intro M; induction M with
      | nil => simp [sumR_const_ext]
      | cons t rest ih =>
        simp only [List.foldr_cons]
        rw [ih]
        unfold aglSum
        rw [← sumR_mul_ext]
        have h1 : sumR (p - 1) (fun a0 => t.2 * sumR p (fun b => y (t.1.map (fun x => ((a0 + 1) * x + b) % p)))) =
            sumR (p - 1) (fun a0 => sumR p (fun b => t.2 * y (t.1.map (fun x => ((a0 + 1) * x + b) % p)))) :=
          sumR_congr_ext (fun _ _ => (sumR_mul_ext p t.2 _).symm)
        rw [h1, ← sumR_add_ext]
        exact sumR_congr_ext (fun _ _ => (sumR_add_ext p _ _).symm)
    rw [hfold_comm]
    apply sumR_nonneg_ext; intro a0 ha0
    apply sumR_nonneg_ext; intro b hb
    have hpt : ∀ (ts' : List CycTemplate), validCycTemplates p r ts' = true →
        0 ≤ (expandCycTemplates k ts').foldr (fun t acc => t.2 * y (t.1.map (fun x => ((a0 + 1) * x + b) % p)) + acc) 0 := by
      intro ts'; induction ts' with
      | nil => intro _; exact Int.le_refl 0
      | cons t rest iht =>
        intro hv
        unfold validCycTemplates at hv; simp only [List.all_cons, Bool.and_eq_true] at hv
        have hrec := iht hv.2
        have ht := hv.1; unfold validCycTemplate at ht
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ht
        obtain ⟨⟨⟨⟨⟨hlen, hndI_b⟩, hndJ_b⟩, hbI⟩, hbJ⟩, hdisj_b⟩ := ht
        have hnd_aux : ∀ M : List Nat, listNodupBool M = true → M.Nodup := by
          intro M; induction M with
          | nil => intro _; exact List.nodup_nil
          | cons u us ihL =>
            intro hl; unfold listNodupBool at hl; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hl
            exact List.nodup_cons.mpr ⟨fun hm => by rw [List.elem_eq_true_of_mem hm] at hl; simp at hl, ihL hl.2⟩
        have hndI : t.I.Nodup := hnd_aux t.I hndI_b
        have hndJ : t.J.Nodup := hnd_aux t.J hndJ_b
        have hdisj : ∀ x ∈ t.I, x ∉ t.J := by
          intro x hxI hxJ; unfold listDisjointBool at hdisj_b
          have h1 := List.all_eq_true.mp hdisj_b x hxI
          rw [List.elem_eq_true_of_mem hxJ] at h1; simp at h1
        let a := a0 + 1
        have hfold_app : ∀ (L₁ L₂ : List (List Nat × Int)),
            (L₁ ++ L₂).foldr (fun u acc => u.2 * y (u.1.map (fun x => (a * x + b) % p)) + acc) 0 =
            L₁.foldr (fun u acc => u.2 * y (u.1.map (fun x => (a * x + b) % p)) + acc) 0 +
            L₂.foldr (fun u acc => u.2 * y (u.1.map (fun x => (a * x + b) % p)) + acc) 0 := by
          intro L₁ L₂; induction L₁ with | nil => simp | cons u us ih1 => simp [ih1]; omega
        unfold expandCycTemplates
        change ((cycExpandAtom t.I t.J).map (fun q => (q.1, (t.w : Int) * ((k - 1 : Nat) : Int) * q.2)) ++
          (List.range k).foldr (fun j acc => ((cycExpandAtom t.I t.J).map (fun q => (j :: q.1, -((t.w : Int) * q.2)))) ++ acc) [] ++
          expandCycTemplates k rest).foldr (fun u acc => u.2 * y (u.1.map (fun x => (a * x + b) % p)) + acc) 0 ≥ 0
        rw [hfold_app, hfold_app]
        let Im := t.I.map (fun x => (a * x + b) % p)
        let Jm := t.J.map (fun x => (a * x + b) % p)
        have hpos_eq : ((cycExpandAtom t.I t.J).map (fun q => (q.1, (t.w : Int) * ((k - 1 : Nat) : Int) * q.2))).foldr
            (fun u acc => u.2 * y (u.1.map (fun x => (a * x + b) % p)) + acc) 0 =
            (t.w : Int) * (((k - 1 : Nat) : Int) * saAtom y Im Jm) := by
          rw [evalCycAtom_eq p a b y t.I t.J]
          have hsc : ∀ (c : Int) (M : List (List Nat × Int)),
              (M.map (fun q => (q.1, c * q.2))).foldr (fun u acc => u.2 * y (u.1.map (fun x => (a * x + b) % p)) + acc) 0 =
              c * M.foldr (fun u acc => u.2 * y (u.1.map (fun x => (a * x + b) % p)) + acc) 0 := by
            intro c M; induction M with | nil => simp | cons u us ih1 => simp only [List.map_cons, List.foldr_cons, ih1, Int.mul_add, Int.mul_assoc]
          rw [hsc, Int.mul_assoc]
        have hneg_eq : ((List.range k).foldr
            (fun j acc => ((cycExpandAtom t.I t.J).map (fun q => (j :: q.1, -((t.w : Int) * q.2)))) ++ acc) []).foldr
            (fun u acc => u.2 * y (u.1.map (fun x => (a * x + b) % p)) + acc) 0 =
            -((t.w : Int) * sumR k (fun j => saAtom y (((b + j * a) % p) :: Im) Jm)) := by
          have hrng : ∀ m : Nat, ((List.range m).foldr
              (fun j acc => ((cycExpandAtom t.I t.J).map (fun q => (j :: q.1, -((t.w : Int) * q.2)))) ++ acc) []).foldr
              (fun u acc => u.2 * y (u.1.map (fun x => (a * x + b) % p)) + acc) 0 =
              -((t.w : Int) * sumR m (fun j => saAtom y (((b + j * a) % p) :: Im) Jm)) := by
            intro m; induction m with
            | zero => simp [sumR]
            | succ m' ihm =>
              rw [List.range_succ, List.foldr_append]
              simp only [List.foldr_cons, List.foldr_nil, List.append_nil, sumR]
              have hfold_snoc : ∀ (R : List Nat) (tail : List (List Nat × Int)),
                  (R.foldr (fun j acc => ((cycExpandAtom t.I t.J).map (fun q => (j :: q.1, -((t.w : Int) * q.2)))) ++ acc) tail).foldr
                  (fun u acc => u.2 * y (u.1.map (fun x => (a * x + b) % p)) + acc) 0 =
                  (R.foldr (fun j acc => ((cycExpandAtom t.I t.J).map (fun q => (j :: q.1, -((t.w : Int) * q.2)))) ++ acc) []).foldr
                  (fun u acc => u.2 * y (u.1.map (fun x => (a * x + b) % p)) + acc) 0 +
                  tail.foldr (fun u acc => u.2 * y (u.1.map (fun x => (a * x + b) % p)) + acc) 0 := by
                intro R tail; induction R with | nil => simp | cons r0 rs ihr => simp only [List.foldr_cons, hfold_app, ihr]; omega
              rw [hfold_snoc, ihm]
              have h1 : ((cycExpandAtom t.I t.J).map (fun q => (m' :: q.1, -((t.w : Int) * q.2)))).foldr
                  (fun u acc => u.2 * y (u.1.map (fun x => (a * x + b) % p)) + acc) 0 =
                  -((t.w : Int) * saAtom y (((b + m' * a) % p) :: Im) Jm) := by
                have heqm : (a * m' + b) % p = (b + m' * a) % p := by congr 1; rw [Nat.mul_comm, Nat.add_comm]
                have hsc : ∀ (M : List (List Nat × Int)),
                    (M.map (fun q => (m' :: q.1, -((t.w : Int) * q.2)))).foldr
                    (fun u acc => u.2 * y (u.1.map (fun x => (a * x + b) % p)) + acc) 0 =
                    -((t.w : Int) * M.foldr (fun u acc => u.2 * y (((b + m' * a) % p) :: u.1.map (fun x => (a * x + b) % p)) + acc) 0) := by
                  intro M; induction M with
                  | nil => simp
                  | cons u us ih1 => simp only [List.map_cons, List.foldr_cons, ih1, heqm, Int.neg_mul, Int.mul_add, Int.mul_assoc]; omega
                rw [hsc]
                have hat := evalCycAtom_eq p a b y (m' :: t.I) t.J
                simp only [List.map_cons, heqm] at hat
                have heqA : ∀ (I' J' : List Nat),
                    (cycExpandAtom (m' :: I') J').foldr (fun u acc => u.2 * y (u.1.map (fun x => (a * x + b) % p)) + acc) 0 =
                    (cycExpandAtom I' J').foldr (fun u acc => u.2 * y (((b + m' * a) % p) :: u.1.map (fun x => (a * x + b) % p)) + acc) 0 := by
                  intro I' J'; induction J' generalizing I' with
                  | nil => simp [cycExpandAtom, heqm]
                  | cons v vs ihv =>
                    have hfold_app2 : ∀ (L₁ L₂ : List (List Nat × Int)),
                        (L₁ ++ L₂).foldr (fun u acc => u.2 * y (((b + m' * a) % p) :: u.1.map (fun x => (a * x + b) % p)) + acc) 0 =
                        L₁.foldr (fun u acc => u.2 * y (((b + m' * a) % p) :: u.1.map (fun x => (a * x + b) % p)) + acc) 0 +
                        L₂.foldr (fun u acc => u.2 * y (((b + m' * a) % p) :: u.1.map (fun x => (a * x + b) % p)) + acc) 0 := by
                      intro L₁ L₂; induction L₁ with | nil => simp | cons u us ih1 => simp [ih1]; omega
                    simp only [cycExpandAtom]
                    rw [hfold_app, hfold_app2]
                    have hneg1 : ∀ (M : List (List Nat × Int)),
                        (M.map (fun q => (q.1, -q.2))).foldr (fun u acc => u.2 * y (u.1.map (fun x => (a * x + b) % p)) + acc) 0 =
                        -(M.foldr (fun u acc => u.2 * y (u.1.map (fun x => (a * x + b) % p)) + acc) 0) := by
                      intro M; induction M with | nil => simp | cons u us ih1 => simp [ih1, Int.neg_mul]; omega
                    have hneg2 : ∀ (M : List (List Nat × Int)),
                        (M.map (fun q => (q.1, -q.2))).foldr (fun u acc => u.2 * y (((b + m' * a) % p) :: u.1.map (fun x => (a * x + b) % p)) + acc) 0 =
                        -(M.foldr (fun u acc => u.2 * y (((b + m' * a) % p) :: u.1.map (fun x => (a * x + b) % p)) + acc) 0) := by
                      intro M; induction M with | nil => simp | cons u us ih1 => simp [ih1, Int.neg_mul]; omega
                    rw [hneg1, hneg2, ihv I']
                    have hswap : (cycExpandAtom (v :: m' :: I') vs).foldr (fun u acc => u.2 * y (u.1.map (fun x => (a * x + b) % p)) + acc) 0 =
                        (cycExpandAtom (m' :: v :: I') vs).foldr (fun u acc => u.2 * y (u.1.map (fun x => (a * x + b) % p)) + acc) 0 := by
                      rw [← evalCycAtom_eq, ← evalCycAtom_eq]
                      have hpermA : ∀ (A B C : List Nat), (∀ z, z ∈ A ↔ z ∈ B) → saAtom y A C = saAtom y B C := by
                        intro A B C; induction C generalizing A B with
                        | nil => intro heq; exact h.y_perm heq
                        | cons c cs ihc => intro heq; simp only [saAtom]; rw [ihc A B heq, ihc (c :: A) (c :: B) (fun z => by simp [heq])]
                      exact hpermA _ _ _ (fun z => by
                        simp only [List.map_cons, List.mem_cons]
                        exact ⟨fun h1 => by rcases h1 with rfl | rfl | hm <;> simp [*],
                               fun h1 => by rcases h1 with rfl | rfl | hm <;> simp [*]⟩)
                    rw [hswap, ihv (v :: I')]
                rw [← heqA t.I t.J, ← hat]
              rw [h1, Int.mul_add]; omega
          exact hrng k
        rw [hpos_eq, hneg_eq]
        have hapc := h.y_ap_atom_nonneg a b Im Jm (by omega) (by omega) hb
          (hnodup_map a b (by omega) (by omega) t.I hndI hbI)
          (hnodup_map a b (by omega) (by omega) t.J hndJ hbJ)
          (fun z hz => by obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz; exact Nat.mod_lt _ (by omega))
          (fun z hz => by obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz; exact Nat.mod_lt _ (by omega))
          (hdisj_map a b (by omega) (by omega) t.I t.J hbI hbJ hdisj)
          (by simp [Im, Jm]; omega)
        have hmul := Int.mul_nonneg (Int.natCast_nonneg t.w) hapc
        rw [Int.mul_sub] at hmul
        change 0 ≤ (expandCycTemplates k rest).foldr (fun u acc => u.2 * y (u.1.map (fun x => (a * x + b) % p)) + acc) 0 at hrec
        omega
    exact hpt ts hvalid
  -- Step 2: Normalize L into P preserving exact aglSum total
  have hnorm_eq : ∀ (rem acc : List (List Nat × Int)),
      (∀ u ∈ rem, u.1.length ≤ r + 1) →
      rem.foldr (fun t acc0 => t.2 * aglSum p y t.1 + acc0) 0 +
      acc.foldr (fun t acc0 => t.2 * aglSum p y t.1 + acc0) 0 =
      (normalizeCycTermsGo p drop3 rem acc).foldr (fun t acc0 => t.2 * aglSum p y t.1 + acc0) 0 := by
    have hagg : ∀ (orb : List Nat) (c : Int) (A : List (List Nat × Int)),
        (aggAdd orb c A).foldr (fun t acc0 => t.2 * aglSum p y t.1 + acc0) 0 =
        c * aglSum p y orb + A.foldr (fun t acc0 => t.2 * aglSum p y t.1 + acc0) 0 := by
      intro orb c A; induction A with
      | nil => simp [aggAdd]
      | cons u us ihA =>
        unfold aggAdd; split
        · rename_i heq; have h1 : orb = u.1 := beq_iff_eq.mp heq
          subst h1; simp only [List.foldr_cons, Int.add_mul]; omega
        · simp only [List.foldr_cons, ihA]; omega
    intro rem; induction rem with
    | nil => intro acc _; simp [normalizeCycTermsGo]
    | cons u rest ihr =>
      intro acc hrem
      simp only [List.foldr_cons, normalizeCycTermsGo]
      split
      · rename_i hdrop3
        simp only [Bool.and_eq_true] at hdrop3
        obtain ⟨hk3, hr2, hp3⟩ := hdrop hdrop3.1
        subst hk3
        have hS'_zero : aglSum p y u.1 = 0 := by
          let S' := sortDedup (u.1.map (fun x => x % p))
          have hS'_hb : ∀ z ∈ S', z < p := fun z hz => by
            obtain ⟨w, _, rfl⟩ := List.mem_map.mp ((mem_sortDedup_ext _ _).mp hz)
            exact Nat.mod_lt _ (by omega)
          have hS'_len : S'.length ≤ r + 1 := Nat.le_trans (len_sortDedup_le _) (by simpa using hrem u List.mem_cons_self)
          have hS'_3ap : hasCyc3APBool p S' = true := hdrop3.2
          unfold aglSum
          have hzero_term : ∀ a0 < p - 1, ∀ b < p,
              y (u.1.map (fun x => ((a0 + 1) * x + b) % p)) = 0 := by
            intro a0 ha0 b hb
            let a := a0 + 1
            let S'' := sortDedup (S'.map (fun x => (a * x + b) % p))
            have hperm_eq : y (u.1.map (fun x => (a * x + b) % p)) = y S'' := by
              apply h.y_perm; intro z; rw [mem_sortDedup_ext]; simp only [List.mem_map]
              constructor
              · rintro ⟨w, hw, rfl⟩
                exact ⟨w % p, (mem_sortDedup_ext _ _).mpr (List.mem_map.mpr ⟨w, hw, rfl⟩), mod_aff_mod p a b w⟩
              · rintro ⟨v, hv, rfl⟩
                obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ((mem_sortDedup_ext _ _).mp hv)
                exact ⟨w, hw, (mod_aff_mod p a b w).symm⟩
            rw [hperm_eq]
            apply hasCyc3APBool_sound h hr2 hp3 S'' (nodup_sortDedup_ext _)
            · intro z hz; obtain ⟨v, _, rfl⟩ := List.mem_map.mp ((mem_sortDedup_ext _ _).mp hz)
              exact Nat.mod_lt _ (by omega)
            · exact Nat.le_trans (len_sortDedup_le _) (by simp [hS'_len])
            · -- Show affine image preserves cyclic 3-AP
              unfold hasCyc3APBool at hS'_3ap ⊢
              rw [List.any_eq_true] at hS'_3ap ⊢
              obtain ⟨x, hx, h1⟩ := hS'_3ap; rw [List.any_eq_true] at h1
              obtain ⟨v, hv, h2⟩ := h1
              simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc] at h2
              obtain ⟨hxv, hzx, hzv, hzmem⟩ := h2
              have hzS : (2 * v + p - x) % p ∈ S' := List.mem_of_elem_eq_true hzmem
              let x' := (a * x + b) % p
              let v' := (a * v + b) % p
              let z' := (a * ((2 * v + p - x) % p) + b) % p
              have hx' : x' ∈ S'' := (mem_sortDedup_ext _ _).mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
              have hv' : v' ∈ S'' := (mem_sortDedup_ext _ _).mpr (List.mem_map.mpr ⟨v, hv, rfl⟩)
              have hz' : z' ∈ S'' := (mem_sortDedup_ext _ _).mpr (List.mem_map.mpr ⟨_, hzS, rfl⟩)
              have hxp := hS'_hb x hx; have hvp := hS'_hb v hv
              have hzp : (2 * v + p - x) % p < p := Nat.mod_lt _ (by omega)
              have hxv' : x' ≠ v' := fun heq => hxv (agl_inj_mod hp hinv (by omega) (by omega) hxp hvp heq)
              have hzx' : z' ≠ x' := fun heq => hzx (agl_inj_mod hp hinv (by omega) (by omega) hzp hxp heq)
              have hzv' : z' ≠ v' := fun heq => hzv (agl_inj_mod hp hinv (by omega) (by omega) hzp hvp heq)
              have hz_eq : (2 * v' + p - x') % p = z' := by
                have hxp' : x' < p := Nat.mod_lt _ (by omega)
                have hvp' : v' < p := Nat.mod_lt _ (by omega)
                have hadd_eq : ((2 * v' + p - x') + x') % p = (z' + x') % p := by
                  rw [show (2 * v' + p - x') + x' = 2 * v' + p by omega, Nat.add_mod_right]
                  have hL : (2 * v') % p = (2 * (a * v + b)) % p := by
                    dsimp only [v']; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
                  have hR : (z' + x') % p = (a * (2 * v + p - x) + b + (a * x + b)) % p := by
                    have hz_m : z' = (a * (2 * v + p - x) + b) % p := mod_aff_mod p a b (2 * v + p - x)
                    rw [hz_m]; dsimp only [x']; rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
                  rw [hL, hR]
                  have halg : a * (2 * v + p - x) + b + (a * x + b) = 2 * (a * v + b) + a * p := by
                    have h1 : a * (2 * v + p - x) + a * x = a * (2 * v + p) := by
                      rw [← Nat.mul_add, show 2 * v + p - x + x = 2 * v + p by omega]
                    have h2 : a * (2 * v + p) = 2 * (a * v) + a * p := by
                      rw [Nat.mul_add]; congr 1; ac_rfl
                    omega
                  rw [halg, Nat.mul_comm a p, Nat.add_mul_mod_self_left]
                have hmod_add : ∀ u w, u < p → w < p → (u + x') % p = (w + x') % p → u = w := by
                  intro u w hu hw hmod
                  have hsub := congrArg (fun t => (t + (p - x')) % p) hmod
                  have hc : ∀ q, q < p → ((q + x') % p + (p - x')) % p = q := by
                    intro q hq; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show q + x' + (p - x') = q + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hq]
                  rw [hc u hu, hc w hw] at hsub; exact hsub
                apply hmod_add ((2 * v' + p - x') % p) z' (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hadd_eq
              refine ⟨x', hx', List.any_eq_true.mpr ⟨v', hv', ?_⟩⟩
              rw [hz_eq]
              simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, and_assoc]
              exact ⟨hxv', hzx', hzv', List.elem_eq_true_of_mem hz'⟩
          rw [sumR_congr_ext (g := fun _ => (0 : Int)) (fun a0 ha0 => by
            rw [sumR_congr_ext (g := fun _ => (0 : Int)) (fun b hb => hzero_term a0 ha0 b hb), sumR_const_ext, Int.mul_zero]),
            sumR_const_ext, Int.mul_zero]
        rw [hS'_zero, Int.mul_zero, Int.zero_add]
        exact ihr acc (fun w hw => hrem w (List.mem_cons_of_mem u hw))
      · let S' := sortDedup (u.1.map (fun x => x % p))
        have hS'_eq : aglSum p y u.1 = aglSum p y S' := by
          unfold aglSum; apply sumR_congr_ext; intro a0 _; apply sumR_congr_ext; intro b _
          apply h.y_perm; intro z; simp only [List.mem_map]
          constructor
          · rintro ⟨w, hw, rfl⟩
            exact ⟨w % p, (mem_sortDedup_ext _ _).mpr (List.mem_map.mpr ⟨w, hw, rfl⟩), mod_aff_mod p (a0 + 1) b w⟩
          · rintro ⟨v, hv, rfl⟩
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ((mem_sortDedup_ext _ _).mp hv)
            exact ⟨w, hw, (mod_aff_mod p (a0 + 1) b w).symm⟩
        rw [← ihr (aggAdd (aglCanon p S') u.2 acc) (fun w hw => hrem w (List.mem_cons_of_mem u hw)),
            hagg, hS'_eq, aglSum_eq_aglCanon h hp hinv S']
        omega
  have hfilt : ∀ (M : List (List Nat × Int)),
      (M.filter (fun q => q.2 != 0)).foldr (fun t acc0 => t.2 * aglSum p y t.1 + acc0) 0 =
      M.foldr (fun t acc0 => t.2 * aglSum p y t.1 + acc0) 0 := by
    intro M; induction M with
    | nil => rfl
    | cons u us ih =>
      simp only [List.filter_cons]
      cases hc : (u.2 != 0) with
      | true => simp [ih]
      | false =>
        have hu0 : u.2 = 0 := by
          cases hdec : (u.2 == 0) with
          | true => exact beq_iff_eq.mp hdec
          | false => simp [bne, hdec] at hc
        simp [hu0, ih]
  let P := normalizeCycTerms p drop3 L
  have hP_nn : 0 ≤ P.foldr (fun t acc0 => t.2 * aglSum p y t.1 + acc0) 0 := by
    unfold P normalizeCycTerms
    rw [hfilt, ← hnorm_eq L [] hL_len]
    simpa using hfold_nn
  -- Step 3: Bound P via checkCycPatternsGo
  have hagl_nn : ∀ (orb : List Nat), orb.length ≤ r + 1 → 0 ≤ aglSum p y orb := by
    intro orb horb
    unfold aglSum
    apply sumR_nonneg_ext; intro a0 _; apply sumR_nonneg_ext; intro b _
    let M := sortDedup (orb.map (fun x => ((a0 + 1) * x + b) % p))
    rw [h.y_perm (fun z => (mem_sortDedup_ext _ z).symm)]
    exact saCyclic_y_nonneg h M (nodup_sortDedup_ext _)
      (fun z hz => by obtain ⟨w, _, rfl⟩ := List.mem_map.mp ((mem_sortDedup_ext _ _).mp hz); exact Nat.mod_lt _ (by omega))
      (Nat.le_trans (len_sortDedup_le _) (by simpa using horb))
  have hchk_le : ∀ (rem : List (List Nat × Int)) (c0 c1 : Int),
      checkCycPatternsGo r (num : Int) (-(den : Int)) rem c0 c1 = true →
      rem.foldr (fun t acc0 => t.2 * aglSum p y t.1 + acc0) 0 + c0 * aglSum p y [] + c1 * aglSum p y [0] ≤
      (num : Int) * aglSum p y [] + (-(den : Int)) * aglSum p y [0] := by
    intro rem; induction rem with
    | nil =>
      intro c0 c1 hgo; unfold checkCycPatternsGo at hgo
      simp only [Bool.and_eq_true, beq_iff_eq] at hgo
      rw [hgo.1, hgo.2]; simp
    | cons u rest ih =>
      intro c0 c1 hgo; unfold checkCycPatternsGo at hgo
      simp only [List.foldr_cons]
      split at hgo
      · rename_i hnil; have hu1 : u.1 = [] := beq_iff_eq.mp hnil
        rw [hu1]; have hrec := ih (c0 + u.2) c1 hgo; rw [Int.add_mul] at hrec; omega
      · split at hgo
        · rename_i h0; have hu1 : u.1 = [0] := beq_iff_eq.mp h0
          rw [hu1]; have hrec := ih c0 (c1 + u.2) hgo; rw [Int.add_mul] at hrec; omega
        · split at hgo
          · rename_i hok; simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
            have hrec := ih c0 c1 hgo
            have hnn := hagl_nn u.1 hok.1
            have hneg : u.2 * aglSum p y u.1 ≤ 0 := by
              have := Int.mul_nonneg (by omega : 0 ≤ -u.2) hnn
              rw [Int.neg_mul] at this; omega
            omega
          · exact Bool.noConfusion hgo
  have hbound := hchk_le P 0 0 hchk
  simp only [Int.zero_mul, Int.add_zero] at hbound
  have hagl_nil : aglSum p y [] = ((p - 1 : Nat) : Int) * ((p : Int) * (D : Int)) := by
    unfold aglSum
    have h1 : ∀ a0 < p - 1, sumR p (fun b => y ([].map (fun x => ((a0 + 1) * x + b) % p))) = (p : Int) * (D : Int) := by
      intro a0 _; simp only [List.map_nil]
      rw [sumR_congr_ext (g := fun _ => (D : Int)) (fun _ _ => h.y_nil), sumR_const_ext]
    rw [sumR_congr_ext h1, sumR_const_ext]
  have hagl_one : aglSum p y [0] = ((p - 1 : Nat) : Int) * sumR p (fun i => y [i]) := by
    unfold aglSum
    have h1 : ∀ a0 < p - 1, sumR p (fun b => y ([0].map (fun x => ((a0 + 1) * x + b) % p))) = sumR p (fun i => y [i]) := by
      intro a0 _; apply sumR_congr_ext; intro b hb
      simp only [List.map_cons, List.map_nil, Nat.mul_zero, Nat.zero_add, Nat.mod_eq_of_lt hb]
    rw [sumR_congr_ext h1, sumR_const_ext]
  rw [hagl_nil, hagl_one] at hbound
  have hmain : ((p - 1 : Nat) : Int) * ((den : Int) * sumR p (fun i => y [i])) ≤
      ((p - 1 : Nat) : Int) * ((num : Int) * (p : Int) * (D : Int)) := by
    have e1 : (num : Int) * (((p - 1 : Nat) : Int) * ((p : Int) * (D : Int))) =
        ((p - 1 : Nat) : Int) * ((num : Int) * (p : Int) * (D : Int)) := by ac_rfl
    have e2 : (-(den : Int)) * (((p - 1 : Nat) : Int) * sumR p (fun i => y [i])) =
        -(((p - 1 : Nat) : Int) * ((den : Int) * sumR p (fun i => y [i]))) := by
      rw [Int.neg_mul]; congr 1; ac_rfl
    rw [e1, e2] at hbound; omega
  exact Int.le_of_mul_le_mul_left hmain (by omega)

/-- Cardinality-symmetric set-invariant Rook moment function on `ℤ_p`. -/
def rookYCyc (k r : Nat) (S : List Nat) : Int :=
  rookMoment k r (sortDedup S).length

/-- Universal Rook-Placement lower bound on cyclic prime groups `ℤ_p` (`p ≥ k ≥ 3`, `hasInvMod p = true`):
    `rookYCyc k r` is `SACyclicFeasible p k r (rookD k r)` with `∑_{i=0}^{p-1} y [i] = rookNum k r * p`! -/
theorem rook_sa_cyclic_lower (p k r : Nat) (hk : 3 ≤ k) (hkp : k ≤ p) (hinv : hasInvMod p = true) :
    SACyclicFeasible p k r (rookD k r) (rookYCyc k r) ∧
    sumR p (fun i => rookYCyc k r [i]) = (rookNum k r : Int) * (p : Int) := by
  have hp2 : 2 ≤ p := by omega
  have hperm_rc : ∀ {L₁ L₂ : List Nat}, (∀ x, x ∈ L₁ ↔ x ∈ L₂) → rookYCyc k r L₁ = rookYCyc k r L₂ := by
    intro L₁ L₂ heq; unfold rookYCyc; congr 1
    have h1 := nodup_len_le_ext (sortDedup L₁) (sortDedup L₂) (nodup_sortDedup_ext _) (fun x hx => (mem_sortDedup_ext _ _).mpr ((heq x).mp ((mem_sortDedup_ext _ _).mp hx)))
    have h2 := nodup_len_le_ext (sortDedup L₂) (sortDedup L₁) (nodup_sortDedup_ext _) (fun x hx => (mem_sortDedup_ext _ _).mpr ((heq x).mpr ((mem_sortDedup_ext _ _).mp hx)))
    omega
  have hatom_eq_rookY : ∀ (I J : List Nat), I.Nodup → J.Nodup → (∀ x ∈ I, x ∉ J) →
      saAtom (rookYCyc k r) I J = saAtom (rookY k r) I J := by
    intro I J; induction J generalizing I with
    | nil =>
      intro hndI _ _
      simp only [saAtom, rookYCyc, rookY, len_sortDedup_eq_of_nodup I hndI]
    | cons j js ih =>
      intro hndI hndJ hdisj; rw [List.nodup_cons] at hndJ
      have hjI : j ∉ I := fun hm => hdisj j hm List.mem_cons_self
      simp only [saAtom]
      rw [ih I hndI hndJ.2 (fun x hx hm => hdisj x hx (List.mem_cons_of_mem j hm)),
          ih (j :: I) (List.nodup_cons.mpr ⟨hjI, hndI⟩) hndJ.2 (fun x hx hm => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hndJ.1 hm
            · exact hdisj x hx' (List.mem_cons_of_mem j hm))]
  have hlowZ := (rook_sa_lower_all_k_r k r p hk).1
  constructor
  · refine {
      hp_pos := by omega
      hD_pos := rookBoard_pos (k - 1) (r + 1)
      y_nil := by
        simp only [rookYCyc, sortDedup, List.length_nil, rookMoment, Nat.zero_le, and_self, ↓reduceIte,
          fallingFact, Nat.one_mul, Nat.sub_zero, rookD]
      y_perm := hperm_rc
      y_atom_nonneg := fun I J hndI hndJ hbI hbJ hdisj hlen => by
        rw [hatom_eq_rookY I J hndI hndJ hdisj]
        exact hlowZ.atom_nonneg I J hndI hndJ hbI hbJ hdisj hlen
      y_ap_atom_nonneg := fun a b I J ha1 hap hb hndI hndJ hbI hbJ hdisj hlen => by
        -- Compare directly with rook_sa_lower_all_k_r by replacing cyclic AP with a linear AP having same hit count on I and J!
        -- Even simpler: since rookY depends ONLY on |I| and |J|, we directly relate each term j < k!
        have hterm : ∀ j < k,
            saAtom (rookYCyc k r) (((b + j * a) % p) :: I) J =
            if ((b + j * a) % p) ∈ I then saAtom (rookY k r) I J
            else if ((b + j * a) % p) ∈ J then 0
            else saAtom (rookY k r) (((b + j * a) % p) :: I) J := by
          intro j _
          let x := (b + j * a) % p
          change saAtom (rookYCyc k r) (x :: I) J =
            if x ∈ I then saAtom (rookY k r) I J else if x ∈ J then 0 else saAtom (rookY k r) (x :: I) J
          by_cases hxI : x ∈ I
          · simp only [hxI, ↓reduceIte]
            have hpa : ∀ (A B C : List Nat), (∀ z, z ∈ A ↔ z ∈ B) → saAtom (rookYCyc k r) A C = saAtom (rookYCyc k r) B C := by
              intro A B C; induction C generalizing A B with
              | nil => exact hperm_rc
              | cons c cs ihc => intro heq; simp only [saAtom]; rw [ihc A B heq, ihc (c :: A) (c :: B) (fun z => by simp [heq])]
            rw [hpa (x :: I) I J (fun z => by simp only [List.mem_cons]; exact ⟨fun h1 => h1.elim (fun he => he ▸ hxI) id, Or.inr⟩)]
            exact hatom_eq_rookY I J hndI hndJ hdisj
          · simp only [hxI, ↓reduceIte]
            by_cases hxJ : x ∈ J
            · simp only [hxJ, ↓reduceIte]
              have hzeroJ : ∀ (A C : List Nat), x ∈ C → saAtom (rookYCyc k r) (x :: A) C = 0 := by
                intro A C; induction C generalizing A with
                | nil => intro hm; cases hm
                | cons c cs ihc =>
                  intro hm; simp only [saAtom]
                  rcases List.mem_cons.mp hm with rfl | hm'
                  · have hpa : ∀ (U V W : List Nat), (∀ z, z ∈ U ↔ z ∈ V) → saAtom (rookYCyc k r) U W = saAtom (rookYCyc k r) V W := by
                      intro U V W; induction W generalizing U V with
                      | nil => exact hperm_rc
                      | cons w ws ihw => intro heq; simp only [saAtom]; rw [ihw U V heq, ihw (w :: U) (w :: V) (fun z => by simp [heq])]
                    rw [hpa (x :: x :: A) (x :: A) cs (fun z => by simp)]
                    omega
                  · have hpa : ∀ (U V W : List Nat), (∀ z, z ∈ U ↔ z ∈ V) → saAtom (rookYCyc k r) U W = saAtom (rookYCyc k r) V W := by
                      intro U V W; induction W generalizing U V with
                      | nil => exact hperm_rc
                      | cons w ws ihw => intro heq; simp only [saAtom]; rw [ihw U V heq, ihw (w :: U) (w :: V) (fun z => by simp [heq])]
                    rw [hpa (c :: x :: A) (x :: c :: A) cs (fun z => by
                      simp only [List.mem_cons]
                      exact ⟨fun h1 => by rcases h1 with rfl | rfl | hm <;> simp [*],
                             fun h1 => by rcases h1 with rfl | rfl | hm <;> simp [*]⟩),
                        ihc A hm', ihc (c :: A) hm']
                    omega
              exact hzeroJ I J hxJ
            · simp only [hxJ, ↓reduceIte]
              exact hatom_eq_rookY (x :: I) J (List.nodup_cons.mpr ⟨hxI, hndI⟩) hndJ
                (fun z hz hm => (List.mem_cons.mp hz).elim (fun he => hxJ (he ▸ hm)) (fun hz' => hdisj z hz' hm))
        rw [hatom_eq_rookY I J hndI hndJ hdisj, sumR_congr_ext hterm]
        -- Now prove: (k - 1) * A0 ≥ cI * A0 + (k - cI - cJ) * A1 where cI + cJ ≤ k and A0 ≥ A1 ≥ 0!
        -- Wait: we can map cyclic AP directly onto a disjoint linear AP on [0..k + |I| + |J| - 1]
        -- and invoke hlowZ.ap_lift_nonneg! Let Nbig := p + k!
        let cI_fn : Nat → Int := fun j => if (b + j * a) % p ∈ I then 1 else 0
        let cJ_fn : Nat → Int := fun j => if (b + j * a) % p ∈ J then 1 else 0
        have hap_inj : ∀ j1 < k, ∀ j2 < k, (b + j1 * a) % p = (b + j2 * a) % p → j1 = j2 := by
          intro j1 hj1 j2 hj2 heq
          have heq' : (a * j1 + b) % p = (a * j2 + b) % p := by
            rwa [Nat.mul_comm a j1, Nat.add_comm (j1 * a) b, Nat.mul_comm a j2, Nat.add_comm (j2 * a) b]
          exact agl_inj_mod hp2 hinv ha1 hap (by omega) (by omega) heq'
        -- Count hits in I is ≤ I.length
        have hcount_le : ∀ (L : List Nat), sumR k (fun j => if (b + j * a) % p ∈ L then (1 : Int) else 0) ≤ (L.length : Int) := by
          intro L; induction L with
          | nil => rw [sumR_congr_ext (g := fun _ => (0 : Int)) (fun _ _ => by simp), sumR_const_ext, Int.mul_zero]; exact Int.le_refl 0
          | cons u us ih =>
            have hle : sumR k (fun j => if (b + j * a) % p ∈ u :: us then (1 : Int) else 0) ≤
                sumR k (fun j => (if (b + j * a) % p = u then (1 : Int) else 0) +
                                 (if (b + j * a) % p ∈ us then (1 : Int) else 0)) := by
              have hstep : ∀ n, (∀ i < n, (if (b + i * a) % p ∈ u :: us then (1 : Int) else 0) ≤
                  (if (b + i * a) % p = u then (1 : Int) else 0) + (if (b + i * a) % p ∈ us then (1 : Int) else 0)) →
                  sumR n (fun j => if (b + j * a) % p ∈ u :: us then (1 : Int) else 0) ≤
                  sumR n (fun j => (if (b + j * a) % p = u then (1 : Int) else 0) + (if (b + j * a) % p ∈ us then (1 : Int) else 0)) := by
                intro n; induction n with
                | zero => intro _; exact Int.le_refl 0
                | succ m ihm =>
                  intro hall; simp only [sumR]
                  have h1 := ihm (fun i hi => hall i (by omega))
                  have h2 := hall m (by omega); omega
              apply hstep; intro i _; simp only [List.mem_cons]
              by_cases hu : (b + i * a) % p = u
              · simp only [hu, true_or, ↓reduceIte]; split <;> omega
              · by_cases hus : (b + i * a) % p ∈ us <;> simp [hu, hus]
            rw [sumR_add_ext] at hle
            have hu1 : sumR k (fun j => if (b + j * a) % p = u then (1 : Int) else 0) ≤ 1 := by
              have hgen : ∀ m ≤ k, sumR m (fun j => if (b + j * a) % p = u then (1 : Int) else 0) ≤ 1 := by
                intro m; induction m with
                | zero => intro _; simp [sumR]
                | succ m' ihm =>
                  intro hmk; simp only [sumR]
                  by_cases hm : (b + m' * a) % p = u
                  · simp only [hm, ↓reduceIte]
                    have hz : sumR m' (fun j => if (b + j * a) % p = u then (1 : Int) else 0) = 0 := by
                      rw [sumR_congr_ext (g := fun _ => (0 : Int)) (fun j hj => by
                        have hne : (b + j * a) % p ≠ u := fun h0 => by have := hap_inj j (by omega) m' (by omega) (h0.trans hm.symm); omega
                        simp [hne]), sumR_const_ext, Int.mul_zero]
                    omega
                  · simp only [hm, ↓reduceIte]; have := ihm (by omega); omega
              exact hgen k (Nat.le_refl k)
            simp only [List.length_cons, Int.natCast_add]; omega
        -- Use rook_sa_lower_all_k_r on a synthetic linear AP of length k inside [0..M) whose overlap with I' matches cI!
        -- Even cleaner: build I' and J' of sizes I.length and J.length inside [0..Nbig) hitting the EXACT same indices j ∈ 0..k-1!
        let cI_nat := ((List.range k).filter (fun j => I.elem ((b + j * a) % p))).length
        let cJ_nat := ((List.range k).filter (fun j => !(I.elem ((b + j * a) % p)) && J.elem ((b + j * a) % p))).length
        -- Actually, let's just pick I' = (List.range cI_nat) ++ (List.range (I.length - cI_nat)).map (· + k)
        -- and J' = (List.range cJ_nat).map (· + cI_nat) ++ (List.range (J.length - cJ_nat)).map (· + k + I.length)!
        -- Then on linear AP [0, 1, ..., k-1], saAtom (rookY k r) depends ONLY on |I| and |J|,
        -- so the linear AP sum equals our cyclic AP sum TERM-BY-TERM up to permutation!
        have hcI_le_I : cI_nat ≤ I.length := by
          have hsum_filt : ∀ (n : Nat) (q : Nat → Bool),
              (((List.range n).filter q).length : Int) = sumR n (fun j => if q j then (1 : Int) else 0) := by
            intro n q; induction n with
            | zero => simp [sumR]
            | succ m ihm =>
              rw [List.range_succ, List.filter_append, List.length_append, Int.natCast_add, ihm]
              simp only [sumR, List.filter_cons, List.filter_nil]
              cases q m <;> simp
          have h1 := hsum_filt k (fun j => I.elem ((b + j * a) % p))
          have h2 : sumR k (fun j => if I.elem ((b + j * a) % p) = true then (1 : Int) else 0) =
              sumR k (fun j => if (b + j * a) % p ∈ I then (1 : Int) else 0) := by
            apply sumR_congr_ext; intro j _
            by_cases hm : (b + j * a) % p ∈ I
            · simp [hm]
            · simp [hm]
          have h3 := hcount_le I; omega
        have hcJ_le_J : cJ_nat ≤ J.length := by
          have hsum_filt : ∀ (n : Nat) (q : Nat → Bool),
              (((List.range n).filter q).length : Int) = sumR n (fun j => if q j then (1 : Int) else 0) := by
            intro n q; induction n with
            | zero => simp [sumR]
            | succ m ihm =>
              rw [List.range_succ, List.filter_append, List.length_append, Int.natCast_add, ihm]
              simp only [sumR, List.filter_cons, List.filter_nil]; cases q m <;> simp
          have h1 := hsum_filt k (fun j => !(I.elem ((b + j * a) % p)) && J.elem ((b + j * a) % p))
          have hle : sumR k (fun j => if (!(I.elem ((b + j * a) % p)) && J.elem ((b + j * a) % p)) = true then (1 : Int) else 0) ≤
              sumR k (fun j => if (b + j * a) % p ∈ J then (1 : Int) else 0) := by
            have hstep : ∀ n, (∀ j < n, (if (!(I.elem ((b + j * a) % p)) && J.elem ((b + j * a) % p)) = true then (1 : Int) else 0) ≤
                (if (b + j * a) % p ∈ J then (1 : Int) else 0)) →
                sumR n (fun j => if (!(I.elem ((b + j * a) % p)) && J.elem ((b + j * a) % p)) = true then (1 : Int) else 0) ≤
                sumR n (fun j => if (b + j * a) % p ∈ J then (1 : Int) else 0) := by
              intro n; induction n with
              | zero => intro _; exact Int.le_refl 0
              | succ m ihm => intro hall; simp only [sumR]; have := ihm (fun i hi => hall i (by omega)); have := hall m (by omega); omega
            apply hstep; intro j _
            by_cases hm : (b + j * a) % p ∈ J
            · simp only [hm, ↓reduceIte]; split <;> omega
            · simp [hm]
          have h3 := hcount_le J; omega
        have hcIJ_le_k : cI_nat + cJ_nat ≤ k := by
          have haux : ∀ (L : List Nat) (p1 p2 : Nat → Bool), (∀ x, !(p1 x && p2 x)) →
              (L.filter p1).length + (L.filter p2).length ≤ L.length := by
            intro L p1 p2 hdisjP; induction L with
            | nil => simp
            | cons x xs ih =>
              simp only [List.filter_cons, List.length_cons]
              have hd := hdisjP x
              cases h1 : p1 x <;> cases h2 : p2 x <;> simp [h1, h2] at hd ⊢ <;> omega
          have h := haux (List.range k) (fun j => I.elem ((b + j * a) % p))
            (fun j => !(I.elem ((b + j * a) % p)) && J.elem ((b + j * a) % p))
            (fun j => by cases I.elem ((b + j * a) % p) <;> simp)
          rw [List.length_range] at h; exact h
        -- Evaluate cyclic sum directly in terms of A0 = saAtom (rookY k r) I J and A1 = saAtom (rookY k r) (0 :: I) J
        let A0 := saAtom (rookY k r) I J
        let A1 := saAtom (rookY k r) (0 :: I) J
        have hrook_len_only : ∀ (U V W : List Nat), U.length = V.length →
            saAtom (rookY k r) U W = saAtom (rookY k r) V W := by
          intro U V W; induction W generalizing U V with
          | nil => intro heq; simp only [saAtom, rookY, heq]
          | cons w ws ihw =>
            intro heq; simp only [saAtom]
            rw [ihw U V heq, ihw (w :: U) (w :: V) (by simp [heq])]
        have hrook_len_J : ∀ (U W₁ W₂ : List Nat), W₁.length = W₂.length →
            saAtom (rookY k r) U W₁ = saAtom (rookY k r) U W₂ := by
          intro U W₁ W₂; induction W₁ generalizing U W₂ with
          | nil => intro heq; cases W₂ with | nil => rfl | cons _ _ => simp at heq
          | cons w1 ws1 ihw =>
            intro heq; cases W₂ with
            | nil => simp at heq
            | cons w2 ws2 =>
              simp only [List.length_cons] at heq; simp only [saAtom]
              rw [ihw U ws2 (by omega), ihw (w1 :: U) ws2 (by omega),
                  hrook_len_only (w1 :: U) (w2 :: U) ws2 rfl]
        have hsum_cyc : sumR k (fun j =>
            if (b + j * a) % p ∈ I then A0 else if (b + j * a) % p ∈ J then 0 else saAtom (rookY k r) (((b + j * a) % p) :: I) J) =
            (cI_nat : Int) * A0 + ((k - cI_nat - cJ_nat : Nat) : Int) * A1 := by
          have h1 : sumR k (fun j =>
              if (b + j * a) % p ∈ I then A0 else if (b + j * a) % p ∈ J then 0 else saAtom (rookY k r) (((b + j * a) % p) :: I) J) =
              sumR k (fun j =>
                (if I.elem ((b + j * a) % p) then (1 : Int) else 0) * A0 +
                (if !(I.elem ((b + j * a) % p)) && !(J.elem ((b + j * a) % p)) then (1 : Int) else 0) * A1) := by
            apply sumR_congr_ext; intro j _
            rw [hrook_len_only (((b + j * a) % p) :: I) (0 :: I) J rfl]
            by_cases hmI : (b + j * a) % p ∈ I
            · simp [hmI]
            · by_cases hmJ : (b + j * a) % p ∈ J
              · simp [hmI, hmJ]
              · simp [hmI, hmJ]; rfl
          rw [h1, sumR_add_ext]
          have hmulR : ∀ (n : Nat) (f : Nat → Int) (c : Int), sumR n (fun j => f j * c) = sumR n f * c := by
            intro n f c; induction n with | zero => simp [sumR] | succ m ih => simp only [sumR, ih, Int.add_mul]
          rw [hmulR, hmulR]
          have hsum_filt : ∀ (n : Nat) (q : Nat → Bool),
              sumR n (fun j => if q j then (1 : Int) else 0) = (((List.range n).filter q).length : Int) := by
            intro n q; induction n with
            | zero => simp [sumR]
            | succ m ihm =>
              rw [List.range_succ, List.filter_append, List.length_append, Int.natCast_add, ← ihm]
              simp only [sumR, List.filter_cons, List.filter_nil]; cases q m <;> simp
          rw [hsum_filt, hsum_filt]
          have hpart : ∀ (L : List Nat) (p1 p2 : Nat → Bool),
              (L.filter p1).length + (L.filter (fun j => !(p1 j) && p2 j)).length +
              (L.filter (fun j => !(p1 j) && !(p2 j))).length = L.length := by
            intro L p1 p2; induction L with
            | nil => simp
            | cons x xs ih =>
              simp only [List.filter_cons, List.length_cons]
              cases p1 x <;> cases p2 x <;> simp <;> omega
          have hp3 := hpart (List.range k) (fun j => I.elem ((b + j * a) % p)) (fun j => J.elem ((b + j * a) % p))
          rw [List.length_range] at hp3
          have hrem : ((List.range k).filter (fun j => !(I.elem ((b + j * a) % p)) && !(J.elem ((b + j * a) % p)))).length =
              k - cI_nat - cJ_nat := by omega
          rw [hrem]
        rw [hsum_cyc]
        -- Now invoke rook_sa_lower_all_k_r on linear AP [0..k-1] with I', J' having exact overlap (cI_nat, cJ_nat)!
        let Nbig := k + I.length + J.length + 1
        let I' := (List.range cI_nat) ++ (List.range (I.length - cI_nat)).map (fun t => k + t)
        let J' := (List.range cJ_nat).map (fun t => cI_nat + t) ++ (List.range (J.length - cJ_nat)).map (fun t => k + I.length + t)
        have hlenI' : I'.length = I.length := by simp [I']; omega
        have hlenJ' : J'.length = J.length := by simp [J']; omega
        have hndI' : I'.Nodup := by
          rw [List.nodup_append]
          refine ⟨List.nodup_range, nodup_map_inj_ext _ List.nodup_range (fun _ _ _ _ h => by omega), ?_⟩
          intro x hx y hy hxy; rw [List.mem_range] at hx; obtain ⟨t, _, rfl⟩ := List.mem_map.mp hy; omega
        have hndJ' : J'.Nodup := by
          rw [List.nodup_append]
          refine ⟨nodup_map_inj_ext _ List.nodup_range (fun _ _ _ _ h => by omega),
                  nodup_map_inj_ext _ List.nodup_range (fun _ _ _ _ h => by omega), ?_⟩
          intro x hx y hy hxy
          obtain ⟨t1, ht1, rfl⟩ := List.mem_map.mp hx; obtain ⟨t2, _, rfl⟩ := List.mem_map.mp hy
          rw [List.mem_range] at ht1; omega
        have hbI' : ∀ x ∈ I', x < Nbig := by
          intro x hx; rcases List.mem_append.mp hx with h1 | h2
          · rw [List.mem_range] at h1; omega
          · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h2; rw [List.mem_range] at ht; omega
        have hbJ' : ∀ x ∈ J', x < Nbig := by
          intro x hx; rcases List.mem_append.mp hx with h1 | h2
          · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h1; rw [List.mem_range] at ht; omega
          · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h2; rw [List.mem_range] at ht; omega
        have hdisj' : ∀ x ∈ I', x ∉ J' := by
          intro x hxI hxJ
          rcases List.mem_append.mp hxI with h1 | h2 <;> rcases List.mem_append.mp hxJ with h3 | h4
          · rw [List.mem_range] at h1; obtain ⟨t, _, heq⟩ := List.mem_map.mp h3; omega
          · rw [List.mem_range] at h1; obtain ⟨t, _, heq⟩ := List.mem_map.mp h4; omega
          · obtain ⟨t1, _, rfl⟩ := List.mem_map.mp h2; obtain ⟨t2, ht2, heq⟩ := List.mem_map.mp h3
            rw [List.mem_range] at ht2; omega
          · obtain ⟨t1, ht1, rfl⟩ := List.mem_map.mp h2; obtain ⟨t2, _, heq⟩ := List.mem_map.mp h4
            rw [List.mem_range] at ht1; omega
        have hZ := (rook_sa_lower_all_k_r k r Nbig hk).1.ap_lift_nonneg 0 1 I' J' (by decide) (by omega)
          hndI' hndJ' hbI' hbJ' hdisj' (by omega)
        have hA0' : saAtom (rookY k r) I' J' = A0 := by
          rw [hrook_len_only I' I J' hlenI', hrook_len_J I J' J hlenJ']
        have hA1' : ∀ j, saAtom (rookY k r) (j :: I') J' = A1 := fun j => by
          rw [hrook_len_only (j :: I') (0 :: I) J' (by simp [hlenI']), hrook_len_J (0 :: I) J' J hlenJ']
        have hsum_Z : sumR k (fun j => saAtomMulX (rookY k r) I' J' (0 + j * 1)) =
            (cI_nat : Int) * A0 + ((k - cI_nat - cJ_nat : Nat) : Int) * A1 := by
          have hmemI' : ∀ j < k, (j ∈ I') ↔ j < cI_nat := by
            intro j hj; simp only [I', List.mem_append, List.mem_range, List.mem_map]
            exact ⟨fun h1 => h1.elim id (fun ⟨t, _, heq⟩ => by omega), Or.inl⟩
          have hmemJ' : ∀ j < k, (j ∈ J') ↔ (cI_nat ≤ j ∧ j < cI_nat + cJ_nat) := by
            intro j hj; simp only [J', List.mem_append, List.mem_map, List.mem_range]
            constructor
            · rintro (⟨t, ht, heq⟩ | ⟨t, _, heq⟩); omega; omega
            · rintro ⟨h1, h2⟩; left; exact ⟨j - cI_nat, by omega, by omega⟩
          have heval : sumR k (fun j => saAtomMulX (rookY k r) I' J' (0 + j * 1)) =
              sumR k (fun j => if j < cI_nat then A0 else if j < cI_nat + cJ_nat then 0 else A1) := by
            apply sumR_congr_ext; intro j hj
            simp only [Nat.zero_add, Nat.mul_one, saAtomMulX]
            by_cases h1 : j < cI_nat
            · have hi : j ∈ I' := (hmemI' j hj).mpr h1
              simp only [h1, hi, ↓reduceIte, hA0']
            · have hni : j ∉ I' := fun hm => h1 ((hmemI' j hj).mp hm)
              by_cases h2 : j < cI_nat + cJ_nat
              · have hj' : j ∈ J' := (hmemJ' j hj).mpr ⟨by omega, h2⟩
                simp only [h1, hni, h2, hj', ↓reduceIte]
              · have hnj : j ∉ J' := fun hm => h2 ((hmemJ' j hj).mp hm).2
                simp only [h1, hni, h2, hnj, ↓reduceIte, hA1' j]
          rw [heval]
          have hsplit3 : ∀ n, n ≤ k →
              sumR n (fun j => if j < cI_nat then A0 else if j < cI_nat + cJ_nat then 0 else A1) =
              ((min n cI_nat : Nat) : Int) * A0 + ((n - min n (cI_nat + cJ_nat) : Nat) : Int) * A1 := by
            intro n; induction n with
            | zero => intro _; simp [sumR]
            | succ m ihm =>
              intro hmk; simp only [sumR, ihm (by omega)]
              by_cases h1 : m < cI_nat
              · have e1 : min (m + 1) cI_nat = m + 1 := by omega
                have e2 : min m cI_nat = m := by omega
                have e3 : m + 1 - min (m + 1) (cI_nat + cJ_nat) = 0 := by omega
                have e4 : m - min m (cI_nat + cJ_nat) = 0 := by omega
                simp only [h1, ↓reduceIte, e1, e2, e3, e4, Int.natCast_add, Int.add_mul]; omega
              · by_cases h2 : m < cI_nat + cJ_nat
                · have e1 : min (m + 1) cI_nat = cI_nat := by omega
                  have e2 : min m cI_nat = cI_nat := by omega
                  have e3 : m + 1 - min (m + 1) (cI_nat + cJ_nat) = 0 := by omega
                  have e4 : m - min m (cI_nat + cJ_nat) = 0 := by omega
                  simp only [h1, h2, ↓reduceIte, e1, e2, e3, e4]; omega
                · have e1 : min (m + 1) cI_nat = cI_nat := by omega
                  have e2 : min m cI_nat = cI_nat := by omega
                  have e3 : m + 1 - min (m + 1) (cI_nat + cJ_nat) = (m - min m (cI_nat + cJ_nat)) + 1 := by omega
                  simp only [h1, h2, ↓reduceIte, e1, e2, e3, Int.natCast_add, Int.add_mul]; omega
          rw [hsplit3 k (Nat.le_refl k)]
          rw [show min k cI_nat = cI_nat by omega, show k - min k (cI_nat + cJ_nat) = k - cI_nat - cJ_nat by omega]
        rw [hA0', hsum_Z] at hZ
        exact hZ
    }
  · have h1 : ∀ i < p, rookYCyc k r [i] = (rookNum k r : Int) := by
      intro i _
      unfold rookYCyc rookMoment rookNum
      simp only [sortDedup, insertSorted, List.length_cons, List.length_nil]
      have hcond : 1 ≤ k - 1 ∧ 1 ≤ r + 1 := by omega
      simp only [hcond, and_self, ↓reduceIte, fallingFact, Nat.one_mul, Nat.sub_zero]
      have heq : k - 1 - 1 = k - 2 := by omega
      rw [heq]; rfl
    rw [sumR_congr_ext h1, sumR_const_ext, Int.mul_comm]

/-! ### Exact Zero-Gap Cyclic Certificates: `SA_3(ℤ_11) = 8/21`, `SA_3(ℤ_13) = 8/21`, `SA_2(ℤ_11, k=7) = 186/229` -/

def cycTemplates_SA3_Z11 : List CycTemplate := [
  { w := 4, I := [], J := [3, 4, 10] },
  { w := 2, I := [0], J := [5, 7] },
  { w := 13, I := [0], J := [9, 10] }
]

private theorem hinv_11 : hasInvMod 11 = true := by decide
private theorem hvalid_cyc_Z11 : validCycTemplates 11 3 cycTemplates_SA3_Z11 = true := by decide
private theorem hchk_cyc_Z11 :
    checkCycPatterns 3 8 (-21)
      (normalizeCycTerms 11 true (expandCycTemplates 3 cycTemplates_SA3_Z11)) = true := by decide

/-- **EXACT ZERO-GAP CYCLIC CLOSURE `SA_3(ℤ_11, k=3) / 11 = 8 / 21`** (3 integer `AGL(1, 𝔽_11)` templates!):
    1. Exact lower bound `21 * sumY1 = 8 * 11 * 21` via `rookYCyc 3 3`.
    2. Exact matching upper bound `21 * sumY1 ≤ 8 * 11 * D` for EVERY `SACyclicFeasible 11 3 3 D y`. -/
theorem sa3_cyclic_Z11_exact_8_21 :
    (∃ y, SACyclicFeasible 11 3 3 21 y ∧ sumR 11 (fun i => y [i]) = 8 * 11) ∧
    (∀ (D : Nat) (y : List Nat → Int), SACyclicFeasible 11 3 3 D y →
      21 * sumR 11 (fun i => y [i]) ≤ 8 * 11 * (D : Int)) := by
  constructor
  · have hlow := rook_sa_cyclic_lower 11 3 3 (by decide) (by decide) hinv_11
    exact ⟨rookYCyc 3 3, hlow⟩
  · intro D y h
    exact certified_cyclic_upper_bound 11 3 3 true (fun _ => ⟨rfl, by decide, by decide⟩)
      (by decide) hinv_11 8 21 cycTemplates_SA3_Z11 hvalid_cyc_Z11 hchk_cyc_Z11 D y h

def cycTemplates_SA3_Z13 : List CycTemplate := [
  { w := 4, I := [], J := [3, 5, 11] },
  { w := 16, I := [], J := [3, 7, 8] },
  { w := 10, I := [0], J := [4, 7] },
  { w := 8, I := [0], J := [10, 12] },
  { w := 57, I := [0], J := [11, 12] },
  { w := 4, I := [0, 5, 6], J := [] },
  { w := 4, I := [1, 5, 6], J := [] }
]

private theorem hinv_13 : hasInvMod 13 = true := by decide
private theorem hvalid_cyc_Z13 : validCycTemplates 13 3 cycTemplates_SA3_Z13 = true := by decide
private theorem hchk_cyc_Z13 :
    checkCycPatterns 3 40 (-105)
      (normalizeCycTerms 13 true (expandCycTemplates 3 cycTemplates_SA3_Z13)) = true := by decide

/-- **EXACT ZERO-GAP CYCLIC CLOSURE `SA_3(ℤ_13, k=3) / 13 = 8 / 21`** (7 integer `AGL(1, 𝔽_13)` templates!): -/
theorem sa3_cyclic_Z13_exact_8_21 :
    (∃ y, SACyclicFeasible 13 3 3 21 y ∧ sumR 13 (fun i => y [i]) = 8 * 13) ∧
    (∀ (D : Nat) (y : List Nat → Int), SACyclicFeasible 13 3 3 D y →
      21 * sumR 13 (fun i => y [i]) ≤ 8 * 13 * (D : Int)) := by
  constructor
  · have hlow := rook_sa_cyclic_lower 13 3 3 (by decide) (by decide) hinv_13
    exact ⟨rookYCyc 3 3, hlow⟩
  · intro D y h
    have hup := certified_cyclic_upper_bound 13 3 3 true (fun _ => ⟨rfl, by decide, by decide⟩)
      (by decide) hinv_13 40 105 cycTemplates_SA3_Z13 hvalid_cyc_Z13 hchk_cyc_Z13 D y h
    apply scale_div_le (g := 5) (by decide)
    omega

def cycTemplates_SA2_Z11_k7 : List CycTemplate := [
  { w := 62, I := [], J := [7, 8] },
  { w := 119, I := [0], J := [8] },
  { w := 25, I := [0], J := [9] },
  { w := 86, I := [0, 6], J := [] }
]

private theorem hvalid_cyc_Z11_k7 : validCycTemplates 11 2 cycTemplates_SA2_Z11_k7 = true := by decide
private theorem hchk_cyc_Z11_k7 :
    checkCycPatterns 2 372 (-458)
      (normalizeCycTerms 11 false (expandCycTemplates 7 cycTemplates_SA2_Z11_k7)) = true := by decide

/-- **EXACT ZERO-GAP CYCLIC CLOSURE `SA_2(ℤ_11, k=7) / 11 = 186 / 229`** (4 integer `AGL(1, 𝔽_11)` templates,
    where ALL higher-order orbits cancel identically to ZERO!): -/
theorem sa2_cyclic_Z11_k7_exact_186_229 :
    (∃ y, SACyclicFeasible 11 7 2 229 y ∧ sumR 11 (fun i => y [i]) = 186 * 11) ∧
    (∀ (D : Nat) (y : List Nat → Int), SACyclicFeasible 11 7 2 D y →
      229 * sumR 11 (fun i => y [i]) ≤ 186 * 11 * (D : Int)) := by
  constructor
  · have hlow := rook_sa_cyclic_lower 11 7 2 (by decide) (by decide) hinv_11
    exact ⟨rookYCyc 7 2, hlow⟩
  · intro D y h
    have hup := certified_cyclic_upper_bound 11 7 2 false (by simp)
      (by decide) hinv_11 372 458 cycTemplates_SA2_Z11_k7 hvalid_cyc_Z11_k7 hchk_cyc_Z11_k7 D y h
    apply scale_div_le (g := 2) (by decide)
    omega

end RookFolnerExactExt
