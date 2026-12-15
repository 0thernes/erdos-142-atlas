import Mathlib

/-!
The finite numerical part of the midpoint obstruction.
The hypotheses are inequalities for values at named sites. Geometry, existence of
the sites and measure estimates must be supplied separately.
-/
set_option autoImplicit false
namespace RampLower
noncomputable section

/-- c and q are measured relative to the value at p. -/
structure Frame (c q e : ℝ) : Prop where
  chord : 3/16 ≤ 2*c + q
  right : 2*q + 1/4 ≤ 2*e
  left : 2*c + 1/16 ≤ q + 2*e

variable {c q e : ℝ}

theorem frame_cost (h : Frame c q e) : 1/8 ≤ e := by
  linarith only [h.chord, h.right, h.left]

theorem secant_cost (h : Frame c q e) : c ≤ 3*e/2 ∧ q ≤ e := by
  constructor <;> linarith only [h.right, h.left]

/-- The two additional wrapped midpoint comparisons at levels 6 and 7. -/
theorem third_ray {b C T : ℝ} (chord : 0 ≤ 2*C + b)
    (long : 15*T ≤ 3*e/8 - b)
    (short : 2*C ≤ 3*e/8 + b + T) :
    29*T ≤ 9*e/8 := by
  linarith only [chord, long, short]

/-- Folds for the variable inner radius in the adaptive proof. -/
theorem radius_ray {b C T h : ℝ} (chord : 0 ≤ 2*C + b)
    (long : 16*T ≤ h/2 - b)
    (short : 2*C ≤ h + b + T) :
    31*T ≤ 2*h := by
  linarith only [chord, long, short]

/-- g7 and g9 are increments from level 8, and T is the increment in the
displaced column. The two secant hypotheses are in their linear form. -/
theorem contract (h : Frame c q e) {g7 g9 T b C : ℝ}
    (leftSlope : 4*g7 ≤ c)
    (rightSlope : 6*g9 ≤ e + 3*e/4)
    (chord : 0 ≤ 2*C + b)
    (long : 15*T ≤ 3*e/8 - b)
    (short : 2*C ≤ 3*e/8 + b + T) :
    max 0 (max g7 (max g9 T)) ≤ 3*e/8 := by
  obtain ⟨hc,hq⟩ := secant_cost h
  have he := frame_cost h
  have ht := third_ray chord long short
  refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
  all_goals linarith only [hc,hq,he,ht,leftSlope,rightSlope]

/-- Pass from H_{m-1} ≤ 3(H_m/n)/8 to a multiplicative recurrence. -/
theorem rescale {a b n : ℝ} (hn : 0 < n) (h : a ≤ 3*(b/n)/8) :
    a * (8*n/3) ≤ b := by
  field_simp at h ⊢
  linarith

theorem iterate (H : ℕ → ℝ) {n : ℝ} (hn : 0 < n)
    (base : n/8 ≤ H 0) (step : ∀ j, H j ≤ 3*(H (j+1)/n)/8) (k : ℕ) :
    n/8 * (8*n/3)^k ≤ H k := by
  induction k with
  | zero => simpa only [pow_zero, mul_one] using base
  | succ k ih =>
    rw [pow_succ, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ih (by positivity)).trans (rescale hn (step k))

/-- The sum in the diagonal argument after centering and dividing
by the dyadic distance. The last term records the permitted error. -/
theorem telescope (v h err : ℕ → ℝ)
    (step : ∀ i, h i ≤ v (i+1) - v i + err i) (K : ℕ) :
    (∑ i ∈ Finset.range K, h i) ≤
      v K - v 0 + ∑ i ∈ Finset.range K, err i := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith only [ih,step K]

#print axioms frame_cost
#print axioms contract
#print axioms radius_ray
#print axioms iterate
#print axioms telescope
end
end RampLower
