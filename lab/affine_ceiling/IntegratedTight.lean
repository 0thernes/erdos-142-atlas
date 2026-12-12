import Tight
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp

noncomputable section
open MeasureTheory
namespace AffineCap.Tight

lemma ramp_zero (b : ℝ) :
    (∫ t in (0:ℝ)..b, max t 0) = P b / 2 := by
  unfold P
  rcases le_total 0 b with hb|hb
  · have he : (∫ t in (0:ℝ)..b, max t 0) = ∫ t in (0:ℝ)..b, t := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hb]
      exact fun t ht => max_eq_left ht.1
    rw [he, integral_id, max_eq_left hb]
    ring
  · have he : (∫ t in (0:ℝ)..b, max t 0) = ∫ _ in (0:ℝ)..b, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_ge hb]
      exact fun t ht => max_eq_right ht.2
    rw [he, max_eq_right hb]
    simp

lemma ramp_integral (z s : ℝ) (hs : s ≠ 0) :
    (∫ t in (0:ℝ)..1, max (z+s*t) 0) = (P (z+s) - P z) / (2*s) := by
  have hc : Continuous (fun t : ℝ => max t 0) := continuous_id'.max continuous_const
  rw [intervalIntegral.integral_comp_add_mul (fun u : ℝ => max u 0) hs z,
      mul_zero, add_zero, mul_one, smul_eq_mul,
      ← intervalIntegral.integral_interval_sub_left
        (hc.intervalIntegrable 0 (z+s)) (hc.intervalIntegrable 0 z),
      ramp_zero, ramp_zero]
  ring

def score (b s a t : ℝ) : ℝ :=
  max (b-a+s*t) 0 - max (b-a+(-s)*t) 0 +
    h a * max (b-1+s*t) 0 + (1-r a) * max (b-1+(-s)*t) 0 -
    2 * max (b-1-a+s*t) 0

theorem score_integral (b s a : ℝ) (hs : 0 < s) :
    (∫ t in (0:ℝ)..1, score b s a t) = G b s a := by
  have hc (x y : ℝ) : IntervalIntegrable (fun t : ℝ => max (x+y*t) 0) volume 0 1 :=
    ((continuous_const.add (continuous_const.mul continuous_id')).max
      continuous_const).intervalIntegrable _ _
  have h₁ := (hc (b-a) s).sub (hc (b-a) (-s))
  have h₂ := (hc (b-1) s).const_mul (h a)
  have h₃ := (hc (b-1) (-s)).const_mul (1-r a)
  have h₄ := (hc (b-1-a) s).const_mul (2 : ℝ)
  unfold score
  rw [intervalIntegral.integral_sub ((h₁.add h₂).add h₃) h₄,
      intervalIntegral.integral_add (h₁.add h₂) h₃,
      intervalIntegral.integral_add h₁ h₂,
      intervalIntegral.integral_sub (hc (b-a) s) (hc (b-a) (-s)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  simp only [ramp_integral _ s hs.ne', ramp_integral _ (-s) (neg_ne_zero.mpr hs.ne')]
  unfold G numerator J
  rw [show b-1+1-a = b-a by ring, show b-a + -s = b-a-s by ring,
    show b-1 + -s = b-1-s by ring, show b-1-a+s = b-1+s-a by ring]
  ring

#print axioms score_integral
end AffineCap.Tight
