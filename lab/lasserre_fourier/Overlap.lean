-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

/-! Exact overlap expansion of the Bernoulli quadratic form at any order. -/
set_option autoImplicit false
open Finset
noncomputable section
namespace FourierAP
variable {V : Type} [DecidableEq V]

def weight (u : V → ℝ) (H : Finset V) : ℝ := ∏ i ∈ H, ((u i)⁻¹ - 1)

def row (u : V → ℝ) (I : Finset V) : ℝ := ∏ i ∈ I, u i

theorem pair_expansion (u : V → ℝ) (hu : ∀ x, u x ≠ 0) (I J : Finset V) :
    row u (I ∪ J) = row u I * row u J *
      (∑ H ∈ (I ∩ J).powerset, weight u H) := by
  unfold row weight
  rw [← prod_one_add, ← prod_union_inter]
  rw [mul_assoc]
  have h : (∏ i ∈ I ∩ J, u i) * ∏ i ∈ I ∩ J, (1 + ((u i)⁻¹ - 1)) = 1 := by
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro i _
    rw [show 1 + ((u i)⁻¹ - 1) = (u i)⁻¹ by ring, mul_inv_cancel₀ (hu i)]
  rw [h, mul_one]

def slice (u : V → ℝ) (I H : Finset V) : ℝ :=
  if H ⊆ I then row u I else 0

theorem gram_entry (u : V → ℝ) (hu : ∀ x, u x ≠ 0) (S I J : Finset V) (hi : I ⊆ S) :
    row u (I ∪ J) = ∑ H ∈ S.powerset, weight u H * slice u I H * slice u J H := by
  rw [pair_expansion u hu, mul_sum]
  have sub : (I ∩ J).powerset ⊆ S.powerset :=
    powerset_mono.mpr (Subset.trans inter_subset_left hi)
  refine Eq.trans ?_ (sum_subset sub ?_)
  · refine sum_congr rfl ?_
    intro H hH
    have hh := subset_inter_iff.mp (mem_powerset.mp hH)
    simp only [slice, ite_eq_left hh.1, ite_eq_left hh.2]
    ring
  · intro H _ hH
    simp only [mem_powerset, subset_inter_iff] at hH
    unfold slice
    by_cases hi : H ⊆ I
    · simp [hi, show ¬ H ⊆ J from fun h => hH ⟨hi, h⟩]
    · simp [hi]

theorem overlap_expansion (u : V → ℝ) (hu : ∀ x, u x ≠ 0)
    (S : Finset V) (R : Finset (Finset V)) (a : Finset V → ℝ)
    (hR : ∀ I ∈ R, I ⊆ S) :
    (∑ I ∈ R, ∑ J ∈ R, a I * a J * row u (I ∪ J)) =
      ∑ H ∈ S.powerset, weight u H * (∑ I ∈ R, a I * slice u I H)^2 := by
  have e : ∀ I ∈ R, ∀ J ∈ R, a I * a J * row u (I ∪ J) =
      ∑ H ∈ S.powerset, weight u H * (a I * slice u I H) * (a J * slice u J H) := by
    intro I hi J _
    rw [gram_entry u hu S I J (hR I hi), mul_sum]
    apply sum_congr rfl
    intro H _
    ring
  calc
    _ = ∑ I ∈ R, ∑ J ∈ R, ∑ H ∈ S.powerset,
          weight u H * (a I * slice u I H) * (a J * slice u J H) :=
      sum_congr rfl fun I hi => sum_congr rfl (e I hi)
    _ = _ := by
      simp_rw [sum_comm (s := R) (t := S.powerset)]
      apply sum_congr rfl
      intro H _
      rw [sq, ← mul_assoc, mul_sum (a := weight u H), sum_mul]
      apply sum_congr rfl
      intro I _
      rw [mul_sum]

#print axioms pair_expansion
#print axioms overlap_expansion
end FourierAP
