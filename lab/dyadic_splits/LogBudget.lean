import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Extremal

/-!
# Uniform bounds for sums of relative dyadic losses

The bound is independent of the initial exponent. First telescope the
logarithmic increments. The padded product then removes the starting
length, and the finite Behrend bound controls the remaining factor.
-/
namespace LogBudget

open Extremal Real

variable {k : ℕ}

private theorem pos (hk : 3 ≤ k) (j : ℕ) : 0 < (r k (2^j) : ℝ) := by
  exact_mod_cast Extremal.positive hk (2^j) (by positivity)

private theorem step {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    2 - y / x ≤ 2 * (log 2 + log x - log y) := by
  have ht := mul_pos (by norm_num : (0:ℝ) < 2) hx
  have h := log_le_sub_one_of_pos (div_pos hy ht)
  rw [log_div hy.ne' ht.ne', log_mul (by norm_num) hx.ne'] at h
  have eq : y / x = 2 * (y / (2*x)) := by field_simp
  rw [eq]
  linarith

theorem telescope (hk : 3 ≤ k) (a t : ℕ) :
    ∑ i ∈ Finset.range t, (2 - (r k (2^(a+i+1)) : ℝ) / r k (2^(a+i))) ≤
      2 * (t * log 2 + log (r k (2^a)) - log (r k (2^(a+t)))) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, ← Nat.add_assoc]
    linarith only [ih, step (pos hk (a+t)) (pos hk (a+t+1))]

theorem product_log (hk : 3 ≤ k) (a h : ℕ) :
    log (r k (2^a)) + log (r k (2^h)) ≤ log (r k (2^(a+h+1))) := by
  have hp := Extremal.product k (2^a) (2^h)
  rw [show 2 * 2^a * 2^h = (2:ℕ)^(a+h+1) by rw [pow_succ', pow_add, mul_assoc]] at hp
  rw [← log_mul (pos hk a).ne' (pos hk h).ne']
  apply log_le_log (mul_pos (pos hk a) (pos hk h))
  exact_mod_cast hp

theorem behrend (hk : 3 ≤ k) (h : ℕ) :
    h * log 2 - 4 * sqrt (h * log 2) ≤ log (r k (2^h)) := by
  have lower := (@Behrend.roth_lower_bound (2^h)).trans
    (Nat.cast_le.mpr (Extremal.roth_le hk (2^h)))
  rw [Nat.cast_pow, Nat.cast_ofNat] at lower
  have b := log_le_log (by positivity) lower
  rw [log_mul (by positivity) (exp_pos _).ne', log_exp, log_pow] at b
  linarith only [b]

/-- A bound for every block of h+1 consecutive dyadic losses, including h = 0. -/
theorem bound (hk : 3 ≤ k) (a h : ℕ) :
    ∑ i ∈ Finset.range (h+1), (2 - (Extremal.r k (2^(a+i+1)) : ℝ) / Extremal.r k (2^(a+i))) ≤
      2 * (Real.log 2 + 4 * Real.sqrt (h * Real.log 2)) := by
  have hb := telescope hk a (h+1)
  rw [Nat.cast_add, Nat.cast_one, ← Nat.add_assoc] at hb
  linarith only [hb, product_log hk a h, behrend hk h]

#print axioms bound

end LogBudget
