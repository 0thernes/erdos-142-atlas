import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/- SPDX-License-Identifier: MIT OR Apache-2.0
   Alexander Stephen Donahue. Loss incurred by deleting b candidate sites. -/

namespace Bulk

private theorem one_step (a b i : ℕ) (ha : 0 < a) (hi : i < a-b) :
    ((a-b-i : ℕ) : ℝ) * Real.exp ((b : ℝ) / a) ≤ ((a-i : ℕ) : ℝ) := by
  have hpos : (0 : ℝ) < a := by exact_mod_cast ha
  have hid : (a : ℝ) * ((b : ℝ) / a) = b := by field_simp
  have hnonneg : (0 : ℝ) ≤ (i : ℝ) * ((b : ℝ) / a) := by positivity
  apply (le_div_iff₀ (Real.exp_pos _)).mp
  rw [div_eq_mul_inv, ← Real.exp_neg]
  calc
    _ ≤ ((a-i : ℕ) : ℝ) * (-((b : ℝ) / a) + 1) := by
      rw [Nat.cast_sub (by omega : i ≤ a-b), Nat.cast_sub (by omega : b ≤ a),
        Nat.cast_sub (by omega : i ≤ a)]
      linarith only [hid, hnonneg]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)

/-- Deleting b of a sites costs at least the indicated exponential factor
in the count of m-subsets, even when there are fewer than m sites left. -/
theorem cancellation (a b m : ℕ) (ha : 0 < a) (hm : m ≤ a) :
    ((a-b).choose m : ℝ) * Real.exp ((m : ℝ) / a * b) ≤ (a.choose m : ℝ) := by
  induction m with
  | zero => simp
  | succ i ih =>
    by_cases hi : a-b < i+1
    · rw [Nat.choose_eq_zero_of_lt hi, Nat.cast_zero, zero_mul]
      positivity
    have h := mul_le_mul (ih (by omega)) (one_step a b i ha (by omega))
      (by positivity) (by positivity)
    have cast_choose (n : ℕ) :
        (n.choose (i+1) : ℝ) * ((i+1 : ℕ) : ℝ) = (n.choose i : ℝ) * ((n-i : ℕ) : ℝ) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_succ_right_eq]
    apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < ((i+1 : ℕ) : ℝ))
    rw [mul_right_comm, cast_choose (a-b), cast_choose a]
    rw [show ((i.succ : ℕ) : ℝ) / a * b = (i : ℝ) / a * b + (b : ℝ) / a by
      rw [Nat.cast_succ]; ring, Real.exp_add]
    convert h using 1
    ring

#print axioms cancellation


/-- The individual factors yield the full truncated harmonic exponent. -/
theorem harmonicCancellation (a b m : ℕ) (ha : 0 < a) (hm : m ≤ a) :
    ((a-b).choose m : ℝ) * Real.exp
      ((∑ i ∈ Finset.range m, (1:ℝ)/((a-i:ℕ):ℝ)) * b) ≤ (a.choose m : ℝ) := by
  induction m with
  | zero => simp
  | succ i ih =>
    by_cases hi : a-b < i+1
    · rw [Nat.choose_eq_zero_of_lt hi, Nat.cast_zero, zero_mul]
      positivity
    have denom : 0 < a-i := by
      cases i with
      | zero => exact ha
      | succ i => omega
    have step := one_step (a-i) b 0 denom (by omega)
    rw [Nat.sub_zero, Nat.sub_zero, show a-i-b = a-b-i by omega] at step
    have h := mul_le_mul (ih (by omega)) step (by positivity) (by positivity)
    have cast_choose (n : ℕ) :
        (n.choose (i+1) : ℝ) * ((i+1 : ℕ) : ℝ) = (n.choose i : ℝ) * ((n-i : ℕ) : ℝ) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_succ_right_eq]
    apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < ((i+1 : ℕ) : ℝ))
    rw [mul_right_comm, cast_choose (a-b), cast_choose a, Finset.sum_range_succ,
      add_mul, Real.exp_add, show (1:ℝ) / ((a-i:ℕ) : ℝ) * b = b / ((a-i:ℕ) : ℝ) by ring]
    convert h using 1
    ring

#print axioms harmonicCancellation

end Bulk
