-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
The rational price paid when a pair of full-size edges overlaps.
The gap identity specializes the earlier E1.Scalar argument. This module
is self-contained apart from its Mathlib imports.
-/

namespace E1.Price

def q (i : ℕ) : ℚ := 1 - (1/2 : ℚ)^i

/-- This closed form works for every k ≥ 3. -/
def general (k : ℕ) : ℚ := q k - (1/2 : ℚ)^k * q (k-1) / (3 * q k)

/-- A sharper rational choice at k = 3. -/
def x (k : ℕ) : ℚ := if k = 3 then (7/8) * (239/250) else general k

private theorem le_half {i : ℕ} (hi : 0 < i) : (1/2 : ℚ)^i ≤ 1/2 := by
  simpa only [pow_one] using pow_le_pow_of_le_one
    (show (0 : ℚ) ≤ 1/2 by norm_num) (show (1/2 : ℚ) ≤ 1 by norm_num)
    (show 1 ≤ i from hi)

private theorem prev {k : ℕ} (hk : 1 ≤ k) :
    (1/2 : ℚ)^(k-1) = 2 * (1/2 : ℚ)^k := by
  calc
    _ = 2 * ((1/2 : ℚ)^(k-1) * (1/2)) := by ring
    _ = _ := by rw [← pow_succ, Nat.sub_add_cancel hk]

/-- At the old price q k the slack is at least the value at s = 1.
    Its excess is 2^(-k-1) (1 - 2^(1-s)) (1 - 2^(1-(k-s))). -/
theorem slack (k s : ℕ) (hs : 0 < s) (hl : s < k) :
    q s * q k + (1/2 : ℚ)^s * q (k-s)^2 ≤
      q k ^ 2 - (1/2 : ℚ)^k * q (k-1) / 2 := by
  have hxy : (1/2 : ℚ)^k = (1/2 : ℚ)^s * (1/2 : ℚ)^(k-s) := by
    rw [← pow_add, Nat.add_sub_of_le hl.le]
  have hx : 0 ≤ 1 - 2 * (1/2 : ℚ)^s := by linarith only [le_half hs]
  have hy : 0 ≤ 1 - 2 * (1/2 : ℚ)^(k-s) := by
    linarith only [le_half (show 0 < k-s by omega)]
  have gain := mul_nonneg (pow_nonneg (show (0 : ℚ) ≤ 1/2 by norm_num) k)
    (mul_nonneg hx hy)
  unfold q
  rw [prev (show 1 ≤ k by omega)]
  rw [hxy] at gain ⊢
  linarith only [gain]

/-- The decrease t = q k - general k costs at most (3/2) q k t,
    since q s ≥ 1/2 and q k ≤ 1. The slack pays this entire cost. -/
theorem general_good (k : ℕ) (hk : 3 ≤ k) :
    0 < general k ∧ general k < q k ∧ q (k-1) ≤ general k ∧
    ∀ s : ℕ, 0 < s → s < k →
      q s * general k + (1/2 : ℚ)^s * q (k-s)^2 ≤ general k ^ 2 := by
  have hk' : 0 < k := by omega
  have hpow : 0 < (1/2 : ℚ)^k := pow_pos (by norm_num) _
  have hq : 1/2 ≤ q k := by unfold q; linarith only [le_half hk']
  have hprev : 1/2 ≤ q (k-1) := by
    unfold q
    linarith only [le_half (show 0 < k-1 by omega)]
  have hdiff : q (k-1) = q k - (1/2 : ℚ)^k := by
    unfold q
    rw [prev hk']
    ring
  have hqtop : q k ≤ 1 := by unfold q; linarith only [hpow]
  have hd : 0 < 3 * q k := by linarith only [hq]
  let t := (1/2 : ℚ)^k * q (k-1) / (3 * q k)
  have ht : 0 < t :=
    div_pos (mul_pos hpow (show 0 < q (k-1) by linarith only [hprev])) hd
  have ht' : t ≤ (1/2 : ℚ)^k := by
    apply (div_le_iff₀ hd).mpr
    exact mul_le_mul_of_nonneg_left (by linarith only [hq, hqtop, hdiff, hpow]) hpow.le
  have hcost : t * (3 * q k) = (1/2 : ℚ)^k * q (k-1) := div_mul_cancel₀ _ hd.ne'
  have hb : q (k-1) ≤ q k - t := by linarith only [hdiff, ht']
  unfold general
  refine ⟨?_, ?_, hb, ?_⟩
  · exact lt_of_lt_of_le (by linarith only [hprev]) hb
  · exact sub_lt_self _ ht
  · intro s hs hl
    have hqs : 1/2 ≤ q s := by unfold q; linarith only [le_half hs]
    have hbound := mul_le_mul_of_nonneg_right
      (show 2 * q k - q s ≤ 3 * q k / 2 by linarith only [hqs, hqtop]) ht.le
    change q s * (q k - t) + (1/2 : ℚ)^s * q (k-s)^2 ≤ (q k - t)^2
    linarith only [slack k s hs hl, hcost, hbound, sq_nonneg t]

theorem x_three : x 3 = 1673/2000 := by norm_num [x]

theorem good (k : ℕ) (hk : 3 ≤ k) :
    0 < x k ∧ x k < q k ∧ q (k-1) ≤ x k ∧
    ∀ s : ℕ, 0 < s → s < k →
      q s * x k + (1/2 : ℚ)^s * q (k-s)^2 ≤ x k ^ 2 := by
  by_cases h : k = 3
  · subst k
    refine ⟨by norm_num [x_three], by norm_num [x_three, q],
      by norm_num [x_three, q], ?_⟩
    intro s hs hl
    rcases (show s = 1 ∨ s = 2 by omega) with rfl | rfl <;> norm_num [x_three, q]
  · simpa only [x, ite_eq_right h] using general_good k hk

#print axioms slack
#print axioms general_good
#print axioms x_three
#print axioms good
end E1.Price
