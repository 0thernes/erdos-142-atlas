-- SPDX-License-Identifier: Apache-2.0
import Weights
import Shift
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

set_option autoImplicit false
noncomputable section
namespace ExactLayer
open Finset FourierKernel
variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem bySize (S : Finset V) (f : ℕ → ℝ) :
    (∑ H ∈ S.powerset, f H.card) =
    ∑ j ∈ range (S.card + 1), (S.card.choose j : ℝ) * f j := by
  rw [powerset_card_disjiUnion]
  erw [sum_disjiUnion]
  apply sum_congr rfl
  intro j _
  calc
    _ = ∑ _H ∈ S.powersetCard j, f j := by
      apply sum_congr rfl
      intro H h
      rw [(mem_powersetCard.mp h).2]
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_powersetCard]

def levels (V : Type) [Fintype V] (r : ℕ) : Finset (Finset V) :=
  univ.filter fun H : Finset V => H.card ≤ r

def flag (H I A : Finset V) : ℝ := if H ⊆ I ∧ I ⊆ A then 1 else 0

theorem entry (m r : ℕ) (I J A : Finset V) (hi : I.card = r) (hj : J.card = r) :
    atom (2*r) m A (I ∪ J) =
      ∑ H ∈ levels V r,
       fall m (2*r-H.card) * fall ((A.card : ℝ)-m) H.card * flag H I A * flag H J A := by
  by_cases ia : I ⊆ A
  · by_cases ja : J ⊆ A
    · have hle : (I ∩ J).card ≤ r := hi ▸ card_le_card inter_subset_left
      have heq : (I ∪ J).card = 2*r - (I ∩ J).card := by
        have t := card_union_add_card_inter I J
        omega
      have sub : (I ∩ J).powerset ⊆ levels V r := by
        intro H h
        exact mem_filter.mpr ⟨mem_univ _, le_trans (card_le_card (mem_powerset.mp h)) hle⟩
      rw [← sum_subset sub (by
        intro H _ h
        have hu : ¬(H ⊆ I ∧ H ⊆ J) := fun e => h (mem_powerset.mpr (subset_inter e.1 e.2))
        by_cases hh : H ⊆ I
        · simp [flag, show ¬H ⊆ J from fun v => hu ⟨hh,v⟩]
        · simp [flag, hh])]
      let f := fun j => fall m (2*r-j) * fall ((A.card : ℝ)-m) j
      have hs : atom (2*r) m A (I ∪ J) = ∑ H ∈ (I ∩ J).powerset, f H.card := by
        unfold atom
        rw [ite_eq_left (union_subset ia ja), heq,
          show 2*r - (2*r - (I ∩ J).card) = (I ∩ J).card by omega,
          overlap _ m (2*r) _ (by omega), bySize]
        apply sum_congr rfl
        intro j _
        dsimp [f]
        ring
      rw [hs]
      apply sum_congr rfl
      intro H hH
      obtain ⟨a,b⟩ := subset_inter_iff.mp (mem_powerset.mp hH)
      simp [flag, f, ia, ja, a, b]
    · have h : ¬ I ∪ J ⊆ A := fun e => ja (Subset.trans subset_union_right e)
      simp [atom, flag, h, ja]
  · have h : ¬ I ∪ J ⊆ A := fun e => ia (Subset.trans subset_union_left e)
    simp [atom, flag, h, ia]

def poly (R : Finset (Finset V)) (a : Finset V → ℝ) (A : Finset V) : ℝ :=
  ∑ I ∈ R, if I ⊆ A then a I else 0

def PowerPSD (w : Finset V → ℝ) (m r : ℕ) : Prop :=
  ∀ R : Finset (Finset V), (∀ I ∈ R, I.card ≤ r) → ∀ a : Finset V → ℝ,
    ∀ k : ℕ, k ≤ 2*r → 0 ≤ ∑ A, w A * ((A.card:ℝ) - m - 2*(r:ℝ))^k * (poly R a A)^2

theorem top (w : Finset V → ℝ) (m r : ℕ) (hp : PowerPSD w m r)
    (R : Finset (Finset V)) (hr : ∀ I ∈ R, I.card = r) (a : Finset V → ℝ) :
    0 ≤ ∑ I ∈ R, ∑ J ∈ R, a I * a J * raw w (2*r) m (I ∪ J) := by
  let b := fun (H I : Finset V) => if H ⊆ I then a I else 0
  let c := fun (H A : Finset V) =>
    fall m (2*r-H.card) * (w A * fall ((A.card:ℝ)-m) H.card)
  have line (H A : Finset V) : poly R (b H) A = ∑ I ∈ R, a I * flag H I A := by
    apply sum_congr rfl
    intro I _
    by_cases h : H ⊆ I <;> by_cases i : I ⊆ A <;> simp [b, h, i, flag]
  have e : (∑ I ∈ R, ∑ J ∈ R, a I * a J * raw w (2*r) m (I ∪ J)) =
      ∑ H ∈ levels V r, ∑ A, c H A * (poly R (b H) A)^2 := by
    have part (I J : Finset V) (hi : I ∈ R) (hj : J ∈ R) :
        a I * a J * raw w (2*r) m (I ∪ J) =
        ∑ H ∈ levels V r, ∑ A, c H A * (a I * flag H I A) * (a J * flag H J A) := by
      unfold raw
      rw [mul_sum, sum_comm (s := levels V r)]
      apply sum_congr rfl
      intro A _
      rw [entry m r I J A (hr I hi) (hr J hj), mul_sum, mul_sum]
      apply sum_congr rfl
      intro H _
      dsimp [c]
      ring
    calc
      _ = ∑ I ∈ R, ∑ J ∈ R, ∑ H ∈ levels V r, ∑ A,
            c H A * (a I * flag H I A) * (a J * flag H J A) :=
        sum_congr rfl fun I hi => sum_congr rfl fun J hj => part I J hi hj
      _ = _ := by
        simp_rw [sum_comm (s := R) (t := levels V r)]
        simp_rw [sum_comm (s := R) (t := univ)]
        apply sum_congr rfl
        intro H _
        apply sum_congr rfl
        intro A _
        rw [line, sq, ← mul_assoc, mul_sum (a := c H A), sum_mul]
        apply sum_congr rfl
        intro I _
        rw [mul_sum]
  rw [e]
  apply sum_nonneg
  intro H h
  have hh : H.card ≤ r := (mem_filter.mp h).2
  simp only [c, mul_assoc]
  rw [← mul_sum]
  refine mul_nonneg (fall_nat_nonneg _ _) ?_
  ·
    have v := shift_fall_nonneg (hp R (fun I hi => (hr I hi).le) (b H)) H.card (by omega)
    simpa only [mul_assoc] using v

#print axioms entry
#print axioms top
end ExactLayer
