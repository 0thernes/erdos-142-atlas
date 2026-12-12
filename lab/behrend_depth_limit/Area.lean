-- SPDX-License-Identifier: MIT
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Integral comparison for a moving affine cut. The two branches are measured
in coordinates [0,1] and [-1,1]. -/
namespace Tower
open MeasureTheory
noncomputable section

def loss (d t : ℝ) := ∫ x in (0:ℝ)..1, |d - t*x|
def gain (d t : ℝ) := ∫ x in (-1:ℝ)..1, max (d - t*x) 0

theorem line (d t a b : ℝ) :
    (∫ x in a..b, d - t*x) = (b-a)*d-t*((b^2-a^2)/2) := by
  rw [intervalIntegral.integral_sub (f := fun _ => d) (g := fun x => t*x)
    (continuous_const.intervalIntegrable _ _)
    ((continuous_const.mul continuous_id').intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul, integral_id]

theorem same {a b : ℝ} {f g : ℝ → ℝ} (h : a ≤ b)
    (e : ∀ x ∈ Set.Icc a b, f x = g x) :
    (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  apply intervalIntegral.integral_congr
  rwa [Set.uIcc_of_le h]

theorem crossing {d t : ℝ} (hd : 0 ≤ d) (ht : 0 < t) (h : d ≤ t) :
    loss d t = (d^2+(t-d)^2)/(2*t) ∧ gain d t = (d+t)^2/(2*t) := by
  have h0 : 0 ≤ d/t := div_nonneg hd ht.le
  have h1 : d/t ≤ 1 := (div_le_iff₀ ht).2 (by linarith)
  have hn : -1 ≤ d/t := by linarith
  have l : ∀ x : ℝ, x ≤ d/t → 0 ≤ d - t*x :=
    fun x hx => by linarith [(le_div_iff₀ ht).1 hx]
  have r : ∀ x : ℝ, d/t ≤ x → d - t*x ≤ 0 :=
    fun x hx => by linarith [(div_le_iff₀ ht).1 hx]
  have c : Continuous fun x : ℝ => d - t*x := continuous_const.sub (continuous_const.mul continuous_id')
  constructor
  · unfold loss
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (c.abs.intervalIntegrable 0 (d/t)) (c.abs.intervalIntegrable (d/t) 1),
      same (f := fun x => |d - t*x|) (g := fun x => d - t*x) h0
        (fun x hx => abs_of_nonneg (l x hx.2)),
      same (f := fun x => |d - t*x|) (g := fun x => -(d - t*x)) h1
        (fun x hx => abs_of_nonpos (r x hx.1)),
      intervalIntegral.integral_neg, line, line]
    field_simp
    ring
  · unfold gain
    have m := c.max (continuous_const (y := (0:ℝ)))
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (m.intervalIntegrable (-1) (d/t)) (m.intervalIntegrable (d/t) 1),
      same (f := fun x => max (d - t*x) 0) (g := fun x => d - t*x) hn
        (fun x hx => max_eq_left (l x hx.2)),
      same (f := fun x => max (d - t*x) 0) (g := fun _ => 0) h1
        (fun x hx => max_eq_right (r x hx.1)),
      line, intervalIntegral.integral_const, smul_eq_mul]
    field_simp
    ring

theorem area {d t : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) :
    gain d t ≤ 5 * loss d t := by
  rcases ht.eq_or_lt with he | ht
  · subst t
    unfold gain loss
    simp only [zero_mul, sub_zero, abs_of_nonneg hd, max_eq_left hd,
      intervalIntegral.integral_const, smul_eq_mul]
    linarith
  rcases le_total d t with h | h
  · obtain ⟨u,v⟩ := crossing hd ht h
    rw [u,v]
    field_simp
    nlinarith [sq_nonneg (3*d-2*t)]
  · unfold gain loss
    have aux : ∀ x : ℝ, x ≤ 1 → 0 ≤ d-t*x := fun x hx => by nlinarith
    rw [same (f := fun x => |d - t*x|) (g := fun x => d - t*x) (by norm_num : (0:ℝ) ≤ 1)
          (fun x hx => abs_of_nonneg (aux x hx.2)),
        same (f := fun x => max (d - t*x) 0) (g := fun x => d - t*x) (by norm_num : (-1:ℝ) ≤ 1)
          (fun x hx => max_eq_left (aux x hx.2)), line, line]
    linarith
end
end Tower
