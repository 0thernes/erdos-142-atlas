-- SPDX-License-Identifier: Apache-2.0
import GreenWolfProduct
import Asymptotic

/-!
# From a bounded torus potential to an asymptotic interval theorem

The hypotheses mention only a single fixed block, its potential and the
target coefficient. No family of integer constructions is assumed.
-/
set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal

namespace GreenWolfMeasure
noncomputable section

/-- The actual extremum over duplicate-free AP-free lists in [0,N). -/
theorem asymptotic_r3 {d : ℕ} {A : Set (Torus d)}
    (hA : MeasurableSet A) {p : Torus d → ℝ} (hp : Measurable p)
    {K C : ℝ} (hd : 0 < d) (hK : 0 ≤ K)
    (hbound : ∀ x ∈ A, 0 ≤ p x ∧ p x ≤ K)
    (hconv : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x+z = y+y →
      2 * p y + ‖z-x‖ ^ 2 ≤ p x + p z)
    (hv : 0 < (volume A).toReal) (hv1 : (volume A).toReal < 1)
    (hC : 2 * Real.sqrt (2 * Real.log (1 / (volume A).toReal) / d) < C) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log N)) ≤ r3 N := by
  apply Behrend.asymptotic hv hv1 hd hK _ hC
  intro N k hN hk
  obtain ⟨S,hS,hsize⟩ := finite_bound hA hp hd hK hbound hconv N k hN hk
  exact hsize.trans (le_r3 hS)

/-- A conventional set-based form, with no auxiliary extremal function. -/
theorem asymptotic_interval {d : ℕ} {A : Set (Torus d)}
    (hA : MeasurableSet A) {p : Torus d → ℝ} (hp : Measurable p)
    {K C : ℝ} (hd : 0 < d) (hK : 0 ≤ K)
    (hbound : ∀ x ∈ A, 0 ≤ p x ∧ p x ≤ K)
    (hconv : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x+z = y+y →
      2 * p y + ‖z-x‖ ^ 2 ≤ p x + p z)
    (hv : 0 < (volume A).toReal) (hv1 : (volume A).toReal < 1)
    (hC : 2 * Real.sqrt (2 * Real.log (1 / (volume A).toReal) / d) < C) :
    ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℕ, S ⊆ Finset.range N ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + z = 2*y → x = z) ∧
      (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log N)) ≤ S.card := by
  apply (asymptotic_r3 hA hp hd hK hbound hconv hv hv1 hC).mono
  intro N hN
  obtain ⟨T,hT,he⟩ := r3_attained N
  refine ⟨T.toFinset, ?_, ?_, ?_⟩
  · intro x hx
    exact Finset.mem_range.mpr (hT.2.1 x (List.mem_toFinset.mp hx))
  · simp only [List.mem_toFinset]
    intro x hx y hy z hz h
    rcases lt_trichotomy x z with hlt | heq | hgt
    · have hj : x + (y-x) ∈ T := by rwa [show x + (y-x) = y by omega]
      have hk : x + (y-x) + (y-x) ∈ T := by rwa [show x + (y-x) + (y-x) = z by omega]
      exact (hT.2.2 x (y-x) (by omega) hx hj hk).elim
    · exact heq
    · have hj : z + (y-z) ∈ T := by rwa [show z + (y-z) = y by omega]
      have hk : z + (y-z) + (y-z) ∈ T := by rwa [show z + (y-z) + (y-z) = x by omega]
      exact (hT.2.2 z (y-z) (by omega) hz hj hk).elim
  · rw [List.toFinset_card_of_nodup hT.1, ← he]
    exact hN

#print axioms asymptotic_r3
#print axioms asymptotic_interval
end
end GreenWolfMeasure
