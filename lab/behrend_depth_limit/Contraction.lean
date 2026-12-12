-- SPDX-License-Identifier: MIT
import Rows
namespace Tower
open MeasureTheory
noncomputable section

theorem Step.lowCaps {p q : Profile} {c : Cut} (s : Step p q c) :
    q.L ≤ p.A ∧ q.A ≤ p.L - 4*p.L*loss c.d c.t := by
  have b : ∀ x ∈ Set.Icc (0:ℝ) 1, q.lo x ≤ p.A ∧
      q.lo x ≤ p.L - (4*p.L)*|c.d-c.t*x| := by
    intro x hx
    rw [s.lo x hx]
    exact lowBound p (c.range hx.2) (by nlinarith [c.t0,c.d1,hx.1])
  obtain ⟨z,hz,he⟩ := q.peak
  refine ⟨he ▸ (b z hz).1, ?_⟩
  have hl : Continuous fun x : ℝ => 4*p.L*|c.d-c.t*x| :=
    continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id')).abs
  have h := intervalIntegral.integral_mono_on (μ := volume)
    (g := fun x => p.L - (4*p.L)*|c.d-c.t*x|) (by norm_num : (0:ℝ) ≤ 1)
    (q.cl.intervalIntegrable _ _) ((continuous_const.sub hl).intervalIntegrable _ _)
    (fun x hx => (b x hx).2)
  rw [intervalIntegral.integral_sub (f := fun _ => p.L)
      (continuous_const.intervalIntegrable _ _) (hl.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
      intervalIntegral.integral_const_mul] at h
  exact h

theorem Step.highCap {p q : Profile} {c : Cut} (s : Step p q c) :
    q.G ≤ p.G + p.L*gain c.d c.t := by
  have hl : Continuous fun x : ℝ => 2*p.L*max (c.d-c.t*x) 0 :=
    continuous_const.mul ((continuous_const.sub (continuous_const.mul continuous_id')).max continuous_const)
  have h := intervalIntegral.integral_mono_on (μ := volume)
    (g := fun x => p.G + 2*p.L*max (c.d-c.t*x) 0) (by norm_num : (-1:ℝ) ≤ 1)
    (q.ch.intervalIntegrable _ _) ((continuous_const.add hl).intervalIntegrable _ _)
    (fun x hx => by rw [s.hi x hx]; exact highBound p (c.range hx.2))
  rw [intervalIntegral.integral_add (f := fun _ => p.G)
      (continuous_const.intervalIntegrable _ _) (hl.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul] at h
  unfold gain
  change (∫ x in (-1:ℝ)..1, q.hi x)/2 ≤ _
  linarith

theorem Step.budget {p q : Profile} {c : Cut} (s : Step p q c) :
    q.G + 5/4 * q.A ≤ p.G + 5/4 * p.L := by
  linarith [s.highCap,s.lowCaps.2,mul_le_mul_of_nonneg_left (area c.d0 c.t0) (lpos p)]

theorem Step.contract {p q : Profile} {c : Cut} (s : Step p q c) :
    q.P ≤ p.P := by
  unfold Profile.P Profile.W
  linarith [s.lowCaps.1,s.budget]

theorem Step.terminal {p q : Profile} {c : Cut} (s : Step p q c)
    {n : ℝ} (hn : n ≤ p.A/32) :
    q.A/4 + q.G/2 + 2*n ≤ p.P/2 := by
  unfold Profile.P Profile.W
  linarith [s.budget,apos p,apos q]

inductive Word : ℕ → Profile → Profile → Prop where
  | nil (p : Profile) : Word 0 p p
  | snoc {k : ℕ} {p q r : Profile} {c : Cut} :
    Word k p q → Step q r c → Word (k+1) p r

theorem Word.contract {k : ℕ} {p q : Profile} (h : Word k p q) :
    q.P ≤ p.P := by
  induction h with
  | nil => exact le_rfl
  | snoc _ s ih => exact s.contract.trans ih

theorem suffix {k : ℕ} {p q r : Profile} {c : Cut} (w : Word k p q) (s : Step q r c)
    {n u : ℝ} (hn : n ≤ q.A/32) (hu : 0 ≤ u) (hu' : u ≤ 25/28)
    (hL : p.L ≤ u) (hG : p.G ≤ 625/168) :
    u^(k+1)*(r.A/4 + r.G/2 + 2*n) ≤ (125/42)*(25/28:ℝ)^(k+1) := by
  have a : p.A ≤ p.L := by
    simpa [Profile.A] using cap p (a := 0) (b := 1) le_rfl (by norm_num) le_rfl
  have hp : p.P/2 ≤ 125/42 := by
    unfold Profile.P Profile.W
    linarith
  have loss' : r.A/4 + r.G/2 + 2*n ≤ 125/42 :=
    (s.terminal hn).trans ((div_le_div_of_nonneg_right w.contract (by norm_num : (0:ℝ) ≤ 2)).trans hp)
  rw [mul_comm (125/42:ℝ)]
  exact (mul_le_mul_of_nonneg_left loss' (pow_nonneg hu _)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu hu' _) (by norm_num))

/-- A bracket for the crossing obtained from a decreasing rescaled score. -/
theorem crossingError {a b E : ℝ} (ha : 0 < a) (h : b*b ≤ a*(a+E)) :
    b-a ≤ E/2 := by
  apply le_of_mul_le_mul_left _ ha
  nlinarith [sq_nonneg (b-a)]
end
end Tower
