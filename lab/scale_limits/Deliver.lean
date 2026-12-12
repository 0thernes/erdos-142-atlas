import Intervals
import PrimeNumberTheoremAnd.Consequences
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-!
# From the Chebyshev prime number theorem to the two-prime hypothesis

The external input is `chebyshev_asymptotic` at the pinned
PrimeNumberTheoremAnd revision. Each use of its limit holds the dilation
parameter fixed. No shrinking relative interval is assumed.
-/
open Filter Topology Asymptotics
open scoped Chebyshev

namespace ScaleGrowth

theorem prime_of_theta_lt {a b : ℕ} (hab : a ≤ b) (h : θ a < θ b) :
    ∃ p : ℕ, IsPrime p ∧ a < p ∧ p ≤ b := by
  by_contra no
  have eq : Nat.primesLE a = Nat.primesLE b := by
    ext p
    rw [Nat.mem_primesLE, Nat.mem_primesLE]
    refine ⟨fun hp => ⟨hp.1.trans hab, hp.2⟩, fun hp => ⟨?_, hp.2⟩⟩
    exact le_of_not_gt fun hgt => no ⟨p, Nat.prime_def.mp hp.2, hgt, hp.1⟩
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log, eq] at h
  exact lt_irrefl _ h

theorem theta_scaled (h : θ ~[atTop] id) (d : ℕ) (hd : 0 < d) :
    Tendsto (fun y : ℕ => θ (↑(d*y) : ℝ) / (y : ℝ)) atTop (𝓝 (d : ℝ)) := by
  have h0 : ∀ᶠ x : ℝ in atTop, id x ≠ 0 :=
    (eventually_gt_atTop (0 : ℝ)).mono fun _ hx => hx.ne'
  have ht : Tendsto (fun y : ℕ => d*y) atTop atTop :=
    tendsto_atTop_mono (fun y => Nat.le_mul_of_pos_left y hd) tendsto_id
  have ht' : Tendsto (fun y : ℕ => (↑(d*y) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ht
  have hl := ((isEquivalent_iff_tendsto_one h0).mp h).comp ht'
  have hreal : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hm := hl.const_mul (d : ℝ)
  rw [mul_one] at hm
  refine hm.congr' (Eventually.of_forall fun y => ?_)
  change (d : ℝ) * (θ (↑(d*y) : ℝ) / (↑(d*y) : ℝ)) = θ (↑(d*y) : ℝ) / (y : ℝ)
  rw [← mul_div_assoc, Nat.cast_mul, mul_div_mul_left _ _ hreal]

theorem intervals_of_theta (h : θ ~[atTop] id) : FixedIntervals := by
  intro d hd
  have ha := theta_scaled h d hd
  have hb := theta_scaled h (d+1) (by omega)
  have hpos : (0 : ℝ) < ↑(d+1) - (d : ℝ) :=
    sub_pos.mpr (Nat.cast_lt.mpr (Nat.lt_succ_self d))
  have he := (hb.sub ha).eventually (Ioi_mem_nhds hpos)
  apply eventually_atTop.mp
  filter_upwards [he, eventually_gt_atTop 0] with y hy hy0
  have hp : 0 < (y : ℝ) := Nat.cast_pos.mpr hy0
  apply prime_of_theta_lt (Nat.mul_le_mul_right y (Nat.le_succ d))
  exact (div_lt_div_iff_of_pos_right hp).mp (sub_pos.mp hy)

/-- Every fixed pair of natural parameters satisfies the two-prime supply
hypothesis in `Mesh.lean`. -/
theorem supply (C t : ℕ) : Supply C t :=
  supply_of_intervals (intervals_of_theta chebyshev_asymptotic) C t

#print axioms chebyshev_asymptotic
#print axioms intervals_of_theta
#print axioms supply

end ScaleGrowth
