-- SPDX-License-Identifier: MIT
import Contraction
namespace Tower
open MeasureTheory
noncomputable section

/-- Low indicator and its exact image for β = 1/6 and slope 1/2. -/
def source : Profile where
  lo := fun _ => 1
  hi := fun _ => 0
  L := 1
  cl := continuous_const
  ch := continuous_const
  hl := by intros; norm_num
  hh := by intros; exact le_rfl
  peak := ⟨0, ⟨le_rfl,by norm_num⟩,rfl⟩

def witnessCut : Cut := ⟨1/12,1/8,by norm_num,by norm_num,by norm_num,by norm_num⟩

def imageLow : Profile where
  lo := fun x => 1 - 4*|1/12-1/8*x|
  hi := fun x => 2*max (1/12-1/8*x) 0
  L := 1
  cl := continuous_const.sub
    (continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id')).abs)
  ch := continuous_const.mul
    ((continuous_const.sub (continuous_const.mul continuous_id')).max continuous_const)
  hl := by
    intro x hx
    have : |1/12-1/8*x| ≤ 1/4 := abs_le.mpr ⟨by linarith [hx.2],by linarith [hx.1]⟩
    constructor
    · linarith
    · linarith [abs_nonneg (1/12-1/8*x)]
  hh := fun x _ => mul_nonneg (by norm_num) (le_max_right _ _)
  peak := ⟨2/3, ⟨by norm_num, by norm_num⟩, by norm_num⟩

theorem witnessStep : Step source imageLow witnessCut := by
  have lo : ∀ r : ℝ, 1 - 4*|r| = low source r := by
    intro r
    unfold low
    simp only [source, intervalIntegral.integral_const, smul_eq_mul]
    rcases le_total 0 r with hr|hr
    · rw [max_eq_left (by linarith : -4*r ≤ 0), min_eq_right (by linarith : 1-4*r ≤ 1),
          abs_of_nonneg hr]
      ring
    · rw [max_eq_right (by linarith : 0 ≤ -4*r), min_eq_left (by linarith : 1 ≤ 1-4*r),
          abs_of_nonpos hr]
      ring
  have hi : ∀ r : ℝ, r ≤ 1/4 → 2*max r 0 = high source r := by
    intro r hr
    unfold high
    simp only [source, intervalIntegral.integral_const, smul_eq_mul,
               max_eq_right (by linarith : 0 ≤ 1-4*r)]
    rcases le_total 0 r with h|h
    · rw [max_eq_left h, min_eq_right (by linarith : 1-4*r ≤ 1)]
      ring
    · rw [max_eq_right h, min_eq_left (by linarith : 1 ≤ 1-4*r)]
      ring
  exact ⟨fun x _ => lo (1/12-1/8*x), fun x hx => hi (1/12-1/8*x) (by linarith [hx.1])⟩

theorem witnessAverage : imageLow.A = 31/36 ∧ imageLow.G = 25/144 := by
  obtain ⟨u,v⟩ := crossing (d := 1/12) (t := 1/8) (by norm_num) (by norm_num) (by norm_num)
  unfold loss at u
  unfold gain at v
  constructor
  · change (∫ x in (0:ℝ)..1, (1:ℝ) - 4*|1/12-1/8*x|) = _
    have hl : Continuous fun x : ℝ => 4*|1/12-1/8*x| :=
      continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id')).abs
    rw [intervalIntegral.integral_sub (f := fun _ => (1:ℝ))
          (continuous_const.intervalIntegrable _ _) (hl.intervalIntegrable _ _),
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul, u]
    norm_num
  · change (∫ x in (-1:ℝ)..1, (2:ℝ) * max (1/12-1/8*x) 0)/2 = _
    rw [intervalIntegral.integral_const_mul, v]
    norm_num

theorem excess (c : ℝ) :
    imageLow.W c - source.W c = 5/36*(5/4-c) := by
  unfold Profile.W
  rw [witnessAverage.1,witnessAverage.2]
  simp only [source, Profile.A, Profile.G, imageLow, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Optimal common coefficient, quantified over all actual kernel steps. -/
theorem sharp (c : ℝ) :
    (∀ (p q : Profile) (d : Cut), Step p q d → q.W c ≤ p.W c) ↔ 5/4 ≤ c := by
  constructor
  · intro h
    linarith [h source imageLow witnessCut witnessStep, excess c]
  · intro h p q d s
    have aq : q.A ≤ q.L := by
      simpa [Profile.A] using cap q (a := 0) (b := 1) le_rfl (by norm_num) le_rfl
    have ap : p.A ≤ p.L := by
      simpa [Profile.A] using cap p (a := 0) (b := 1) le_rfl (by norm_num) le_rfl
    have z : q.L + q.A ≤ p.L + p.A := by linarith [s.lowCaps.1]
    have w := mul_le_mul_of_nonneg_left z (sub_nonneg.mpr h)
    have l := s.contract
    unfold Profile.P Profile.W at l
    unfold Profile.W
    linarith
end
end Tower
