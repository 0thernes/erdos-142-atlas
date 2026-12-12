import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

/-!
# Decreasing high profiles

A decreasing real function allocates at most the proportional share
of its integral to a suffix of the interval. The proof allows jumps
and signed values.
-/

open MeasureTheory
namespace AffineCap

theorem suffix (g : ℝ → ℝ) (hm : AntitoneOn g (Set.Icc (-1:ℝ) 1))
    {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    (∫ t in (-1+z)..1, g t) ≤ (1-z/2)*(∫ t in (-1:ℝ)..1, g t) := by
  have hl : (-1:ℝ) ≤ -1+z := by linarith
  have hr : -1+z ≤ (1:ℝ) := by linarith
  have il : IntervalIntegrable g volume (-1) (-1+z) := by
    apply AntitoneOn.intervalIntegrable
    rw [Set.uIcc_of_le hl]
    exact hm.mono (Set.Icc_subset_Icc le_rfl hr)
  have ir : IntervalIntegrable g volume (-1+z) 1 := by
    apply AntitoneOn.intervalIntegrable
    rw [Set.uIcc_of_le hr]
    exact hm.mono (Set.Icc_subset_Icc hl le_rfl)
  have lo : (∫ _ in (-1:ℝ)..(-1+z), g (-1+z)) ≤ ∫ t in (-1:ℝ)..(-1+z), g t := by
    apply intervalIntegral.integral_mono_on hl intervalIntegrable_const il
    exact fun _ ht => hm ⟨ht.1, ht.2.trans hr⟩ ⟨hl, hr⟩ ht.2
  have hi : (∫ t in (-1+z)..1, g t) ≤ ∫ _ in (-1+z)..1, g (-1+z) := by
    apply intervalIntegral.integral_mono_on hr ir intervalIntegrable_const
    exact fun _ ht => hm ⟨hl, hr⟩ ⟨hl.trans ht.1, ht.2⟩ ht.1
  rw [intervalIntegral.integral_const, smul_eq_mul] at lo hi
  rw [← intervalIntegral.integral_add_adjacent_intervals il ir]
  linarith only [mul_le_mul_of_nonneg_left lo (show 0 ≤ 2-z by linarith),
    mul_le_mul_of_nonneg_left hi h0]

#print axioms suffix
end AffineCap
