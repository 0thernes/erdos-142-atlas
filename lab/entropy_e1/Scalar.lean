-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace E1.Scalar

/-- The worst overlap occurs when one of the two exponents equals one. -/
theorem penalty (k s : ℕ) (hs : 0 < s) (hl : s < k) :
    (1 - (1/2 : ℚ)^s) * (1 - (1/2 : ℚ)^k) +
    (1/2 : ℚ)^s * (1 - (1/2 : ℚ)^(k-s))^2 ≤
    (1 - (1/2 : ℚ)^k)^2 *
    (1 - (1/2 : ℚ)^k * (1 - (1/2 : ℚ)^(k-1)) / (2 * (1 - (1/2 : ℚ)^k)^2)) := by
  let z : ℚ := 1/2
  have hz : 0 < z := by norm_num [z]
  have hz' : z < 1 := by norm_num [z]
  have hpow (a : ℕ) (ha : 0 < a) : z^a ≤ z := by
    simpa only [pow_one] using pow_le_pow_of_le_one hz.le hz'.le (show 1 ≤ a from ha)
  have hne : 1 - z^k ≠ 0 := ne_of_gt (sub_pos.mpr ((hpow k (hs.trans hl)).trans_lt hz'))
  have ha : z^(k-1) = 2 * z^k := by
    calc
      _ = 2 * (z^(k-1) * z) := by unfold z; ring
      _ = _ := by rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ k by omega)]
  have hxy : z^k = z^s * z^(k-s) := by rw [← pow_add, Nat.add_sub_of_le hl.le]
  have hx : 0 ≤ 1 - 2 * z^s := by have := hpow s hs; unfold z at *; linarith
  have hy : 0 ≤ 1 - 2 * z^(k-s) := by have := hpow (k-s) (by omega); unfold z at *; linarith
  have hc : (1 - z^k)^2 * (1 - z^k * (1 - z^(k-1)) / (2 * (1-z^k)^2)) =
      (1-z^k)^2 - z^k * (1 - z^(k-1)) / 2 := by
    field_simp
  change (1-z^s)*(1-z^k) + z^s*(1-z^(k-s))^2 ≤ (1-z^k)^2 *
    (1 - z^k * (1 - z^(k-1)) / (2 * (1-z^k)^2))
  rw [hc, ha]
  have gain := mul_nonneg (pow_nonneg hz.le k) (mul_nonneg hx hy)
  rw [hxy] at gain ⊢
  linarith only [gain]

#print axioms penalty
end E1.Scalar
