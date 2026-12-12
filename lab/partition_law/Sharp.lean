import Trace

/-!
# The endpoint comparison by reflection

Pair sites in each block of n consecutive lengths. The sum of the two
lengths admits a radix construction with base 2j+1 for the block indexed
by j. This uses only one factor of two over the whole interval.
-/

noncomputable section
namespace APBudget
open Finset

private theorem pair_chunk {k : ℕ} (hk : 3 ≤ k) (j n : ℕ) :
    (n : ℝ) * (actual k n * actual k (j+1)) ≤
      2 * ∑ i ∈ range n, actual k (j*n+1+i) := by
  let f := fun i => actual k (j*n+1+i)
  have hsum : (∑ _i ∈ range n, actual k n * actual k (j+1)) ≤
      ∑ i ∈ range n, (f i + f (n-1-i)) := by
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.mp hi
    have h := rk_radix hk n (j+1) (2*j+1) (by omega)
    have ht : actual k n * actual k (j+1) ≤ actual k (n*(2*j+1)) := by
      unfold actual
      exact_mod_cast h
    refine ht.trans (le_trans ?_ ((actual_profile hk).add (j*n+1+i) (j*n+1+(n-1-i))))
    apply (actual_profile hk).mono
    rw [show n*(2*j+1) = j*n+j*n+n by ring]
    omega
  rw [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, sum_range_reflect] at hsum
  rw [two_mul]
  exact hsum

theorem paired_sums {k : ℕ} (hk : 3 ≤ k) (m n : ℕ) :
    (n : ℝ) * (actual k n * ∑ i ∈ range (m+1), actual k i) ≤
      2 * ∑ i ∈ range (m*n+1), actual k i := by
  induction m with
  | zero => simp [actual]
  | succ j ih =>
    have split : (∑ i ∈ range ((j+1)*n+1), actual k i) =
        (∑ i ∈ range (j*n+1), actual k i) + ∑ i ∈ range n, actual k (j*n+1+i) := by
      rw [show (j+1)*n+1 = j*n+1+n by ring, sum_range_add]
    rw [split, sum_range_succ, mul_add, mul_add (n : ℝ), mul_add (2 : ℝ)]
    exact add_le_add ih (pair_chunk hk j n)

private theorem scale_B {r : ℕ → ℝ} {m : ℕ} (hm : 0 < m) :
    (m : ℝ) * (m+1) * B r m = 2 * ∑ i ∈ range (m+1), r i := by
  unfold B
  exact mul_div_cancel₀ _ (by positivity)

theorem ratio_two {k m n : ℕ} (hk : 3 ≤ k) (hm : 0 < m) (hn : 0 < n) :
    B (actual k) m / B (actual k) (m*n) ≤ 2 * (n : ℝ) / actual k n := by
  have p := actual_profile hk
  have hr := p.pos n hn
  have hmn := Nat.mul_pos hm hn
  have hb : 0 < B (actual k) (m*n) :=
    pos_of_mul_pos_right ((p.pos _ hmn).trans_le (upper p hmn)) (by positivity)
  apply (div_le_div_iff₀ hb hr).mpr
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < (m : ℝ)*n*(m+1) by positivity)
  have hscale : (m : ℝ)*n + 1 ≤ n*(m+1) := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
    linarith only [hn1]
  calc
    (m : ℝ)*n*(m+1) * (B (actual k) m * actual k n) =
        n * (actual k n * ((m : ℝ)*(m+1)*B (actual k) m)) := by ring
    _ = 2 * (n * (actual k n * ∑ i ∈ range (m+1), actual k i)) := by
      rw [scale_B hm]
      ring
    _ ≤ 2 * (2 * ∑ i ∈ range (m*n+1), actual k i) :=
      mul_le_mul_of_nonneg_left (paired_sums hk m n) (by norm_num)
    _ = 2 * ((m : ℝ)*n * ((m : ℝ)*n+1) * B (actual k) (m*n)) := by
      rw [← scale_B hmn, Nat.cast_mul]
    _ ≤ 2 * ((m : ℝ)*n * (n*(m+1)) * B (actual k) (m*n)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale (by positivity)) hb.le)
        (by norm_num)
    _ = (m : ℝ)*n*(m+1) * (2*n * B (actual k) (m*n)) := by ring

theorem bound_two {k : ℕ} (hk : 3 ≤ k) (H J : ℕ) :
    Real.log (b (actual k) J) - Real.log (b (actual k) (J+H)) ≤
      Real.log (2 * (3 : ℝ)^H / actual k (3^H)) := by
  have p := actual_profile hk
  have posB (i : ℕ) : 0 < b (actual k) i := by
    have h : 0 < (3 : ℕ)^i := by positivity
    exact pos_of_mul_pos_right ((p.pos _ h).trans_le (upper p h)) (by positivity)
  rw [← Real.log_div (posB J).ne' (posB (J+H)).ne']
  apply Real.log_le_log (div_pos (posB J) (posB (J+H)))
  unfold b
  rw [pow_add]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using ratio_two hk
    (show 0 < (3 : ℕ)^J by positivity) (show 0 < (3 : ℕ)^H by positivity)

#print axioms paired_sums
#print axioms ratio_two
#print axioms bound_two

end APBudget
