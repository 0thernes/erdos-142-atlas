-- SPDX-License-Identifier: Apache-2.0
import GreenWolfAsymptotic

/-!
# From exponential block volumes to an interval bound

A single block is chosen after the target C and before the interval length N.
Neither the potential nor its bound has to be uniform in the block dimension.
A positive fixed prefactor in the volume estimate is harmless. The proofs
below do not assume an attained limiting volume rate.
-/

set_option autoImplicit false
open MeasureTheory Filter
namespace GreenWolfMeasure

/-- A block with volume at least m times ρ^d. Its upper bound K may depend on d. -/
def TowerBlock (ρ m : ℝ) (d : ℕ) : Prop :=
  ∃ (A : Set (Torus d)) (p : Torus d → ℝ) (K : ℝ),
    MeasurableSet A ∧ Measurable p ∧ 0 ≤ K ∧
    (∀ x ∈ A, 0 ≤ p x ∧ p x ≤ K) ∧
    (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + z = y + y →
      2 * p y + ‖z - x‖ ^ 2 ≤ p x + p z) ∧
    m * ρ^d ≤ (volume A).toReal ∧ (volume A).toReal < 1

private theorem gap_pos {ρ C : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hC : 2 * Real.sqrt (2 * Real.log (1 / ρ)) < C) :
    0 < C^2 / 8 - Real.log (1 / ρ) := by
  have hL : 0 < Real.log (1 / ρ) := by
    rw [one_div, Real.log_inv]
    exact neg_pos.mpr (Real.log_neg hρ hρ1)
  have hs := Real.sqrt_nonneg (2 * Real.log (1 / ρ))
  have hsq := Real.sq_sqrt (show 0 ≤ 2 * Real.log (1 / ρ) by positivity)
  have hsum : 0 < C + 2 * Real.sqrt (2 * Real.log (1 / ρ)) := by linarith
  nlinarith only [hsq, mul_pos (sub_pos.mpr hC) hsum]

private theorem coefficient_lt {v C : ℝ} (hv : 0 < v) (hv1 : v < 1) (hc : 0 < C)
    (h : Real.log (1 / v) < C^2 / 8) :
    2 * Real.sqrt (2 * Real.log (1 / v)) < C := by
  have hL : 0 < Real.log (1 / v) := by
    rw [one_div, Real.log_inv]
    exact neg_pos.mpr (Real.log_neg hv hv1)
  have hsq := Real.sq_sqrt (show 0 ≤ 2 * Real.log (1 / v) by positivity)
  nlinarith only [hsq, h, hc, Real.sqrt_nonneg (2 * Real.log (1 / v))]

/-- Arbitrarily large dimensions suffice. The threshold for the dimension is
log(1/m) / (C²/8 - log(1/ρ)), independently of the bound on the potential. -/
theorem tower_interval_frequently {ρ m C : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hm : 0 < m) (hblocks : ∃ᶠ d : ℕ in atTop, TowerBlock ρ m d)
    (hC : 2 * Real.sqrt (2 * Real.log (1 / ρ)) < C) :
    ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℕ, S ⊆ Finset.range N ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + z = 2*y → x = z) ∧
      (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log N)) ≤ S.card := by
  let ε := C^2 / 8 - Real.log (1 / ρ)
  have he : 0 < ε := gap_pos hρ hρ1 hC
  have hc : 0 < C := lt_of_le_of_lt (by positivity) hC
  have large : ∀ᶠ d : ℕ in atTop, 0 < d ∧ Real.log (1 / m) / ε < (d : ℝ) :=
    (eventually_gt_atTop 0).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _))
  obtain ⟨d, hblock, hd, hdim⟩ := (hblocks.and_eventually large).exists
  obtain ⟨A,p,K,hA,hp,hK,hbound,hconv,hvol,hv1⟩ := hblock
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hmρ : 0 < m * ρ^d := mul_pos hm (pow_pos hρ _)
  have hv := hmρ.trans_le hvol
  apply asymptotic_interval hA hp hd hK hbound hconv hv hv1
  have hlog : Real.log (1 / (volume A).toReal) ≤
      Real.log (1 / m) + d * Real.log (1 / ρ) := by
    have h := Real.log_le_log hmρ hvol
    rw [Real.log_mul hm.ne' (pow_pos hρ d).ne', Real.log_pow] at h
    simp only [one_div, Real.log_inv]
    linarith only [h]
  have hsmall : 2 * Real.log (1 / (volume A).toReal) / d < C^2 / 4 := by
    have hε := (div_lt_iff₀ he).mp hdim
    unfold ε at hε
    apply (div_lt_iff₀ hd').mpr
    linarith only [hlog, hε]
  have hnonneg : 0 ≤ Real.log (1 / (volume A).toReal) := by
    rw [one_div, Real.log_inv]
    exact (neg_pos.mpr (Real.log_neg hv hv1)).le
  have hsq := Real.sq_sqrt (show 0 ≤ 2 * Real.log (1 / (volume A).toReal) / d by positivity)
  nlinarith only [hsq, hsmall, hc, Real.sqrt_nonneg (2 * Real.log (1 / (volume A).toReal) / d)]

/-- The usual formulation for all sufficiently large dimensions. -/
theorem tower_interval {ρ m C : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hm : 0 < m) (hblocks : ∀ᶠ d : ℕ in atTop, TowerBlock ρ m d)
    (hC : 2 * Real.sqrt (2 * Real.log (1 / ρ)) < C) :
    ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℕ, S ⊆ Finset.range N ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + z = 2*y → x = z) ∧
      (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log N)) ≤ S.card :=
  tower_interval_frequently hρ hρ1 hm hblocks.frequently hC

/-- Even the target rate ρ need not be attained. The prefactor m may depend
on the chosen smaller rate. -/
theorem tower_limit_interval {ρ C : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hblocks : ∀ τ : ℝ, 0 < τ → τ < ρ → ∃ m : ℝ, 0 < m ∧
      ∃ᶠ d : ℕ in atTop, TowerBlock τ m d)
    (hC : 2 * Real.sqrt (2 * Real.log (1 / ρ)) < C) :
    ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℕ, S ⊆ Finset.range N ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + z = 2*y → x = z) ∧
      (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log N)) ≤ S.card := by
  have hc : 0 < C := lt_of_le_of_lt (by positivity) hC
  have hg := gap_pos hρ hρ1 hC
  rw [one_div, Real.log_inv] at hg
  obtain ⟨t, ht, ht'⟩ := exists_between (show -(C^2 / 8) < Real.log ρ by linarith)
  have hτ := Real.exp_pos t
  have hτρ : Real.exp t < ρ := by
    simpa only [Real.exp_log hρ] using Real.exp_lt_exp.mpr ht'
  obtain ⟨m,hm,hb⟩ := hblocks _ hτ hτρ
  have hτ1 := hτρ.trans hρ1
  apply tower_interval_frequently hτ hτ1 hm hb
  apply coefficient_lt hτ hτ1 hc
  rw [one_div, Real.log_inv, Real.log_exp]
  linarith only [ht]

#print axioms tower_interval_frequently
#print axioms tower_interval
#print axioms tower_limit_interval

end GreenWolfMeasure
