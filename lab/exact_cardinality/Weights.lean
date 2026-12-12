-- SPDX-License-Identifier: Apache-2.0
import Kernel
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

set_option autoImplicit false
noncomputable section
namespace ExactLayer
open Finset FourierKernel
variable {V : Type} [Fintype V] [DecidableEq V]

def atom (K m : ℕ) (A S : Finset V) : ℝ :=
  if S ⊆ A then fall m S.card * fall ((A.card : ℝ) - S.card) (K-S.card) else 0

def raw (w : Finset V → ℝ) (K m : ℕ) (S : Finset V) : ℝ :=
  ∑ A, w A * atom K m A S

theorem step (x y : ℝ) (s K : ℕ) (hs : s < K) :
    (x - s) * (fall y (s+1) * fall (x - (↑(s+1 : ℕ) : ℝ)) (K-(s+1))) =
    (y - s) * (fall y s * fall (x - s) (K-s)) := by
  have h := fall_add (x - s) 1 (K-(s+1))
  rw [show 1 + (K-(s+1)) = K-s by omega] at h
  rw [h, show fall y (s+1) = fall y s * (y - s) by rfl]
  simp only [fall, Nat.cast_zero, Nat.cast_one, Nat.cast_add, sub_zero, one_mul]
  rw [show x - ((s : ℝ) + 1) = x - s - 1 by ring]
  ring

theorem atom_sum (K m : ℕ) (A S : Finset V) (hs : S.card < K) :
    (∑ i : V, atom K m A (insert i S)) = (m:ℝ) * atom K m A S := by
  by_cases ha : S ⊆ A
  · let c := fall (m:ℝ) (S.card+1) * fall ((A.card : ℝ) - ↑(S.card+1))
        (K-(S.card+1))
    rw [← sum_subset (subset_univ A) (f := fun i => atom K m A (insert i S))
      (by intro i _ hi; simp [atom, show ¬ insert i S ⊆ A from fun h => hi (h (mem_insert_self i S))])]
    rw [← sum_sdiff ha]
    have h1 : (∑ i ∈ A \ S, atom K m A (insert i S)) = ((A.card:ℝ)-S.card)*c := by
      calc
        _ = ∑ _i ∈ A \ S, c := by
          apply sum_congr rfl
          intro i hi
          obtain ⟨hia, his⟩ := mem_sdiff.mp hi
          have hz : insert i S ⊆ A := by
            intro x hx
            rcases mem_insert.mp hx with he|he
            · exact he ▸ hia
            · exact ha he
          simp [atom, hz, card_insert_of_notMem his, c]
        _ = _ := by rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset ha, Nat.cast_sub (card_le_card ha)]
    have h2 : (∑ i ∈ S, atom K m A (insert i S)) = (S.card:ℝ)*atom K m A S := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun i hi => by rw [insert_eq_of_mem hi]
    rw [h1, h2]
    unfold c
    rw [step _ _ _ _ hs]
    simp only [atom, ite_eq_left ha]
    ring
  · have hn (i : V) : ¬ insert i S ⊆ A := fun h => ha (Subset.trans (subset_insert i S) h)
    simp [atom, hn, ha]

theorem raw_sum (w : Finset V → ℝ) (K m : ℕ) (S : Finset V) (hs : S.card < K) :
    (∑ i : V, raw w K m (insert i S)) = (m:ℝ) * raw w K m S := by
  unfold raw
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro A _
  rw [← mul_sum, atom_sum K m A S hs]
  ring

/-- A weight supported on admissible sets gives zero to every forbidden support. -/
theorem raw_zero (w : Finset V → ℝ) (K m : ℕ) (S : Finset V)
    (hz : ∀ A, S ⊆ A → w A = 0) : raw w K m S = 0 := by
  apply sum_eq_zero
  intro A _
  by_cases h : S ⊆ A
  · rw [hz _ h, zero_mul]
  · simp [atom, h]

theorem raw_positive (w : Finset V → ℝ) (K m : ℕ) (hkm : K ≤ m)
    (ht : ∀ S : Finset V, S.card = K → 0 ≤ ∑ A, if S ⊆ A then w A else 0)
    (S : Finset V) (hs : S.card ≤ K) : 0 ≤ raw w K m S := by
  by_cases he : S.card = K
  · have hv : raw w K m S = (∑ A, if S ⊆ A then w A else 0) * fall m K := by
      unfold raw
      rw [sum_mul]
      apply sum_congr rfl
      intro A _
      by_cases h : S ⊆ A <;> simp [atom, he, h, fall]
    rw [hv]
    exact mul_nonneg (ht _ he) (fall_nat_nonneg m K)
  · have hl : S.card < K := by omega
    have bound : 0 ≤ (∑ i ∈ univ \ S, raw w K m (insert i S)) := by
      apply sum_nonneg
      intro i hi
      have h := (mem_sdiff.mp hi).2
      exact raw_positive w K m hkm ht _ (by rw [card_insert_of_notMem h]; omega)
    have t := raw_sum w K m S hl
    rw [← sum_sdiff (subset_univ S)] at t
    have eq : (∑ i ∈ S, raw w K m (insert i S)) = (S.card:ℝ) * raw w K m S := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun i hi => by rw [insert_eq_of_mem hi]
    rw [eq] at t
    have hp : (S.card:ℝ) < m := Nat.cast_lt.mpr (by omega)
    exact nonneg_of_mul_nonneg_right (show 0 ≤ ((m:ℝ) - S.card) * raw w K m S by
      rw [sub_mul]; linarith) (sub_pos.mpr hp)
termination_by K - S.card
decreasing_by
  rw [card_insert_of_notMem h]
  omega

#print axioms raw_sum
#print axioms raw_zero
#print axioms raw_positive
end ExactLayer
