import Criterion

open Filter Topology
noncomputable section
namespace Defect142

/-- The unshifted exponential residual is a ratio of positive integers. -/
theorem exact_ratio (k : ℕ) (hk : 3 ≤ k) (n : ℕ) (hn : 2 ≤ n) :
    Real.exp (defectOp (G k) n) =
      ((rk k (n^4) : ℝ)^3 * (rk k (n^9) : ℝ)^2) /
        ((n : ℝ)^18 * (rk k n : ℝ)^12) := by
  have nn : 0 < n := by omega
  have a : 0 < (n : ℝ) := by exact_mod_cast nn
  have b : 0 < (rk k n : ℝ) := by exact_mod_cast rk_pos k hk n nn
  have c : 0 < (rk k (n^4) : ℝ) := by exact_mod_cast rk_pos k hk (n^4) (by positivity)
  have d : 0 < (rk k (n^9) : ℝ) := by exact_mod_cast rk_pos k hk (n^9) (by positivity)
  refine Eq.trans (congrArg Real.exp ?_) (Real.exp_log (by positivity))
  unfold defectOp G
  simp only [Nat.cast_pow]
  rw [Real.log_div a.ne' b.ne', Real.log_div (by positivity) c.ne',
    Real.log_div (by positivity) d.ne', Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  norm_num
  ring

/-- Two relative asymptotics with the same shift and offset have the same leading coefficient. -/
theorem coefficient_unique (k : ℕ) (hk : 3 ≤ k) (d L C D : ℝ)
    (hc : Tendsto (fun n => (rk k n : ℝ) / prediction d L C n) atTop (𝓝 1))
    (hd : Tendsto (fun n => (rk k n : ℝ) / prediction d L D n) atTop (𝓝 1)) :
    C = D := by
  have h := ((relative_iff k hk d L D).mp hd).sub ((relative_iff k hk d L C).mp hc)
  have hs : Tendsto scale atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hl : Tendsto (fun _ : ℕ => C - D) atTop (𝓝 0) := by
    apply (h.div_atTop hs).congr'
    filter_upwards [hs.eventually_gt_atTop 0] with n hn
    apply (div_eq_iff hn.ne').mpr
    ring
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hl)

#print axioms exact_ratio
#print axioms coefficient_unique

end Defect142
