import Mathlib.Combinatorics.Additive.AP.Three.Behrend

set_option autoImplicit false

namespace Adjacent
open Filter Real

/-- Compare the two logarithmic scales. The exponent difference is 1/156.
    Both external estimates remain explicit hypotheses. -/
theorem endpoint (r : ℕ → ℕ → ℕ) (K : ℕ) (c C : ℝ) (hc : 0 < c) (hC : 0 < C)
    (hu : ∀ᶠ n : ℕ in atTop, (r 3 n : ℝ) ≤ (n : ℝ) * Real.exp (-c * (Real.log n) ^ (1/12 : ℝ)))
    (hl : ∀ᶠ n : ℕ in atTop, (n : ℝ) * Real.exp (-C * (Real.log n) ^ (1/13 : ℝ)) ≤ (r K n : ℝ))
    (B : ℕ) : ∀ᶠ n : ℕ in atTop, B * r 3 n ≤ r K n := by
  have hlog : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbig := hlog.eventually (eventually_ge_atTop (1 : ℝ))
  have hscale := (Real.tendsto_log_atTop.comp hlog).eventually
    (eventually_ge_atTop (156 * log ((C + (B : ℝ))/c)))
  filter_upwards [hu, hl, hbig, hscale] with n un ln x y
  change 1 ≤ log n at x
  change 156 * log ((C + (B : ℝ))/c) ≤ log (log n) at y
  have xpos := lt_of_lt_of_le zero_lt_one x
  have scale : C + B ≤ (log n) ^ (1/156 : ℝ) * c := by
    apply (div_le_iff₀ hc).mp
    rw [Real.rpow_def_of_pos xpos, ← Real.log_le_log_iff (by positivity) (Real.exp_pos _),
        Real.log_exp]
    linarith only [y]
  have lower : 1 ≤ (log n) ^ (1/13 : ℝ) :=
    Real.one_le_rpow x (by norm_num)
  have cmp := mul_le_mul_of_nonneg_right scale (le_trans zero_le_one lower)
  have fact : (log n) ^ (1/12 : ℝ) = (log n) ^ (1/156 : ℝ) * (log n) ^ (1/13 : ℝ) := by
    rw [← Real.rpow_add xpos]
    norm_num
  have delta : (B : ℝ) + -c * (log n) ^ (1/12 : ℝ) ≤ -C * (log n) ^ (1/13 : ℝ) := by
    rw [fact]
    nlinarith only [cmp, mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg (α := ℝ) B)]
  have bigB : (B : ℝ) ≤ exp B := by linarith only [Real.add_one_le_exp (B : ℝ)]
  have ans : (B : ℝ) * (r 3 n : ℝ) ≤ (r K n : ℝ) := by
    refine le_trans (mul_le_mul bigB un (Nat.cast_nonneg _) (Real.exp_pos _).le) ?_
    rw [mul_left_comm, ← Real.exp_add]
    exact le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr delta) (Nat.cast_nonneg _)) ln
  exact_mod_cast ans

#print axioms endpoint

end Adjacent
