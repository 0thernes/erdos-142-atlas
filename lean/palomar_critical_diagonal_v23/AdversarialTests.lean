-- SPDX-License-Identifier: Apache-2.0
import Solution

/-!
# Palomar Adversarial & Sharpness Controls (`lean/palomar_critical_diagonal_v23/AdversarialTests.lean`)

Verifies boundary sharpness controls across the 4-Link `CD26` chain:
  1. `3_-^{1+2}` is strictly non-abelian (witnessing that Link 3 is NOT trivial abelian identity).
  2. `rComplete` forbids cardinalities `{3, 5, 6, 7}` (`rComplete_no_card_3_5_6_7`).
  3. At `N = 6`, `3 * s^2 < 8 * 6` is FALSE for every maximal 3-AP-free set (`s ≥ 4`).
  4. `p = 2` extraspecial products strictly split (`2^{r+d-1} > 0`, refuting naive `p = 2` Baer transfer).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarCriticalDiagonalV23

theorem adversarial_checks :
    (∃ x y : Fin 27,
      BaerNilpotentAndArfProduct.extraspecial3Minus.mul x y ≠
      BaerNilpotentAndArfProduct.extraspecial3Minus.mul y x) ∧
    (∀ R : Nat, ∀ A : List Nat, CsajbokNagySaturation.IsRComplete R A →
      A.length ≠ 3 ∧ A.length ≠ 5 ∧ A.length ≠ 6 ∧ A.length ≠ 7) ∧
    (∀ S : List Nat, IsMaximal3AP 6 S → ¬ (3 * S.length * S.length < 8 * 6)) ∧
    (∀ d r : Nat, 1 ≤ d →
      2 ^ r * (2 ^ (2 * d) + 2 ^ (d - 1)) < 2 ^ r * (2 ^ (2 * d) + 2 ^ d)) := by
  refine ⟨⟨⟨3, by decide⟩, ⟨1, by decide⟩, BaerNilpotentAndArfProduct.extraspecial3Minus_nonabelian⟩,
          SharpIntervalSaturation.rComplete_no_card_3_5_6_7, ?_, ?_⟩
  · intro S hS
    have h4 := solve_link4_global_supremum.2.1 S hS
    have h16 : 16 ≤ S.length * S.length := Nat.mul_le_mul h4 h4
    have h48 : 48 ≤ 3 * (S.length * S.length) := Nat.mul_le_mul_left 3 h16
    rw [← Nat.mul_assoc] at h48
    omega
  · intro d r hd
    have hsp := (solve_link3_arf_witt_splitting d r hd).2.2
    have hpos : 0 < 2 ^ (r + d - 1) := Nat.pow_pos (by decide)
    omega

end PalomarCriticalDiagonalV23
