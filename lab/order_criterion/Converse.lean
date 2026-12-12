import Criterion

open Filter Topology
namespace Order142

/-- An additive error tending to zero preserves divergence of a positive
power of the logarithm with positive leading coefficient. -/
theorem escape (f : ℕ → ℝ) (C t : ℝ) (hc : 0 < C) (ht : 0 < t)
    (h : Tendsto (fun n => f n - C * Real.log (n : ℝ) ^ t) atTop (𝓝 0)) :
    Tendsto f atTop atTop := by
  have growth : Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ t) atTop atTop := by
    have hl : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hlt : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)) * t) atTop atTop := by
      apply tendsto_atTop.2
      intro b
      filter_upwards [(Real.tendsto_log_atTop.comp hl).eventually_gt_atTop (b/t)] with n hn
      exact ((div_lt_iff₀ ht).mp hn).le
    apply (Real.tendsto_exp_atTop.comp hlt).congr'
    filter_upwards [hl.eventually_gt_atTop 0] with n hn
    exact (Real.rpow_def_of_pos hn t).symm
  apply tendsto_atTop.2
  intro b
  filter_upwards [growth.eventually_gt_atTop ((b+1)/C),
    h.eventually (lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num))] with n hn he
  change -1 < f n - C * Real.log (n : ℝ) ^ t at he
  linarith only [he, (div_lt_iff₀ hc).mp hn]

/-- Squaring the dilation ratio incurs only a vanishing additive error
at the next dilation. Divisions are used only on the positive tail. -/
theorem converse (f : ℕ → ℝ) (C t : ℝ) (hc : 0 < C) (ht : 0 < t)
    (h : Tendsto (fun n => f n - C * Real.log (n : ℝ) ^ t) atTop (𝓝 0))
    (p : ℕ) (hp : 2 ≤ p) :
    (∃ c : ℝ, 1 < c ∧ ∀ᶠ n in atTop, c * f n ≤ f (n^p)) ∧
    Tendsto (fun n => f (n^(p^2)) - (f (n^p))^2 / f n) atTop (𝓝 0) := by
  let a := (p : ℝ)^t
  let g (n : ℕ) := f (n^p) - a * f n
  have ha : 1 < a := Real.one_lt_rpow (by exact_mod_cast (show 1 < p by omega)) ht
  have hf := escape f C t hc ht h
  have powlim := tendsto_pow_atTop (α := ℕ) (show p ≠ 0 by omega)
  have hg : Tendsto g atTop (𝓝 0) := by
    have lin := (h.comp powlim).sub (h.const_mul a)
    rw [mul_zero, sub_zero] at lin
    apply lin.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hl : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    simp only [Function.comp_apply, Nat.cast_pow, Real.log_pow,
      Real.mul_rpow (Nat.cast_nonneg _) hl, g, a]
    ring
  have hr : Tendsto (fun n => f (n^p) / f n) atTop (𝓝 a) := by
    have lim := (hg.div_atTop hf).add_const a
    rw [zero_add] at lim
    apply lim.congr'
    filter_upwards [hf.eventually_gt_atTop 0] with n hn
    unfold g
    field_simp
    ring
  constructor
  · obtain ⟨c, hc1, hca⟩ := exists_between ha
    refine ⟨c,hc1,?_⟩
    filter_upwards [hf.eventually_gt_atTop 0, hr.eventually (lt_mem_nhds hca)] with n hn hcn
    exact ((lt_div_iff₀ hn).mp hcn).le
  · have lim := (hg.comp powlim).sub (hr.mul hg)
    rw [mul_zero, sub_zero] at lim
    apply lim.congr'
    filter_upwards [hf.eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply, g, sq p, pow_mul]
    field_simp
    ring

#print axioms escape
#print axioms converse

end Order142
