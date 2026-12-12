-- SPDX-License-Identifier: MIT
import Contraction
namespace Tower
open MeasureTheory
noncomputable section

/-! Supremum estimates for the doubled homogeneous kernels. A nonnegative
input of supremum at most one has P at most 7/2. The final step converts P
back into bounds on every output value, including the high branch. -/

theorem unitBudget (p : Profile) (hl : p.L ≤ 1)
    (hh : ∀ x ∈ Set.Icc (-1:ℝ) 1, p.hi x ≤ 1) : p.P ≤ 7/2 := by
  have ha : p.A ≤ p.L := by
    simpa [Profile.A] using cap p (a := 0) (b := 1) le_rfl (by norm_num) le_rfl
  have h := intervalIntegral.integral_mono_on (μ := volume)
    (by norm_num : (-1:ℝ) ≤ 1) (p.ch.intervalIntegrable _ _)
    ((continuous_const (y := (1:ℝ))).intervalIntegrable _ _) hh
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  unfold Profile.P Profile.W Profile.G
  linarith

theorem Step.supBound {p q : Profile} {c : Cut} (s : Step p q c) :
    q.L ≤ p.P ∧ ∀ x ∈ Set.Icc (-1:ℝ) 1, q.hi x ≤ p.P := by
  have hg : 0 ≤ p.G := by
    unfold Profile.G
    exact div_nonneg (intervalIntegral.integral_nonneg (by norm_num) p.hh) (by norm_num)
  constructor
  · unfold Profile.P Profile.W
    linarith [s.lowCaps.1, apos p, lpos p]
  · intro x hx
    let r := c.d - c.t*x
    have hr : -(1/4) ≤ r := c.range hx.2
    have hlow := restrictRow p.cl (fun u hu => (p.hl u hu).1)
      (le_min (by norm_num) (le_max_left 0 (1-4*r)) : 0 ≤ min 1 (max 0 (1-4*r)))
      (min_le_left _ _) le_rfl
    have hhigh := restrictRow p.ch p.hh (le_max_left (-1:ℝ) (-1-4*r))
      (max_le (by norm_num) (by linarith) : max (-1:ℝ) (-1-4*r) ≤ 1) le_rfl
    rw [s.hi x hx]
    calc
      high p r ≤ p.G + p.A/2 := by
        unfold high Profile.G Profile.A
        linarith
      _ ≤ p.P := by
        unfold Profile.P Profile.W
        linarith [apos p, lpos p]

theorem Word.supBound {k : ℕ} {p q r : Profile} {c : Cut}
    (w : Word k p q) (s : Step q r c) (hl : p.L ≤ 1)
    (hh : ∀ x ∈ Set.Icc (-1:ℝ) 1, p.hi x ≤ 1) :
    r.L ≤ 7/2 ∧ ∀ x ∈ Set.Icc (-1:ℝ) 1, r.hi x ≤ 7/2 := by
  have h := w.contract.trans (unitBudget p hl hh)
  exact ⟨s.supBound.1.trans h, fun x hx => (s.supBound.2 x hx).trans h⟩

/-- Indicator of the entire high branch. -/
def highOnly : Profile where
  lo := fun _ => 0
  hi := fun _ => 1
  L := 0
  cl := continuous_const
  ch := continuous_const
  hl := fun _ _ => ⟨le_rfl, le_rfl⟩
  hh := fun _ _ => by norm_num
  peak := ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩

def invariantCut : Cut where
  d := 1/8
  t := 1/8
  d0 := by norm_num
  d1 := by norm_num
  t0 := by norm_num
  t1 := by norm_num

theorem fixedHigh : Step highOnly highOnly invariantCut := by
  constructor
  · intro x _
    simp [low, highOnly]
  · intro x hx
    have h : -1 - 4*((1:ℝ)/8-1/8*x) ≤ -1 := by linarith [hx.2]
    change (1:ℝ) = high highOnly (1/8-1/8*x)
    unfold high
    rw [max_eq_left h]
    norm_num [highOnly, intervalIntegral.integral_const, smul_eq_mul]

theorem fixedWord (k : ℕ) : Word k highOnly highOnly := by
  induction k with
  | zero => exact Word.nil _
  | succ _ ih => exact Word.snoc ih fixedHigh

/-- For every length there is a unit input whose output attains one. -/
theorem productLower (k : ℕ) :
    ∃ p : Profile, p.L ≤ 1 ∧ (∀ x ∈ Set.Icc (-1:ℝ) 1, p.hi x ≤ 1) ∧
      Word k p p ∧ p.hi 0 = 1 :=
  ⟨highOnly, by norm_num [highOnly], fun _ _ => le_rfl, fixedWord k, rfl⟩

end
end Tower
