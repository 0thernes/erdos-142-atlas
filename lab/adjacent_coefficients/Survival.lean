-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Alexander Stephen Donahue, 2026
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A two-point witness survives on at least a third of the j-subsets.
    All estimates are integral, including the threshold argument. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
namespace Bulk
variable {α β : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem switchCount (A : Finset α) (B : Finset β) (p : α → β → Prop)
    [∀ a b, Decidable (p a b)] :
    (∑ a ∈ A, (B.filter (p a)).card) =
      ∑ b ∈ B, (A.filter (fun a => p a b)).card := by
  simp only [Finset.card_filter]
  exact sum_comm

theorem survivePair {A : Finset α} {k j : ℕ} (hk : 0 < k) (hA : A.card = k)
    (hj : 3 * (k-j) ≤ k) {y z : α} (hy : y ∈ A) (hz : z ∈ A)
    (f : Finset α → Prop) [DecidablePred f]
    (hf : ∀ Y : Finset α, y ∈ Y → z ∈ Y → f Y) :
    k.choose j ≤ 3 * ((A.powersetCard j).filter f).card := by
  let W := A.powersetCard j
  have cover : W.filter (fun Y => ¬ f Y) ⊆
      (A.erase y).powersetCard j ∪ (A.erase z).powersetCard j := by
    intro Y h
    obtain ⟨hY,hn⟩ := mem_filter.mp h
    obtain ⟨sub,len⟩ := mem_powersetCard.mp hY
    apply mem_union.mpr
    by_cases h' : y ∈ Y
    · right
      have no : z ∉ Y := fun hz' => hn (hf Y h' hz')
      exact mem_powersetCard.mpr ⟨fun x hx => mem_erase.mpr
        ⟨fun e => no (e ▸ hx), sub hx⟩, len⟩
    · left
      exact mem_powersetCard.mpr ⟨fun x hx => mem_erase.mpr
        ⟨fun e => h' (e ▸ hx), sub hx⟩, len⟩
  have bound := (card_le_card cover).trans (card_union_le _ _)
  rw [card_powersetCard,card_powersetCard,card_erase_of_mem hy,
    card_erase_of_mem hz,hA] at bound
  have vol : W.card = k.choose j := by simp [W,hA]
  have n : k-1+1=k := by omega
  have h := Nat.choose_mul_succ_eq (k-1) j
  rw [n] at h
  have third : 3 * (k-1).choose j ≤ k.choose j := by
    apply Nat.le_of_mul_le_mul_right _ hk
    rw [Nat.mul_assoc,h,Nat.mul_left_comm]
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_left (k.choose j) hj
  have eq := card_filter_add_card_filter_not (s := W) f
  rw [vol] at eq
  change k.choose j ≤ 3 * (W.filter f).card
  omega

/-- At least a fifth of the j-subsets keep at least b blocked sites,
    whenever 6b distinct sites each have a pair witness. -/
theorem manyMarks {A D : Finset α} {k j b : ℕ} (hk : 0 < k) (hb : 0 < b)
    (hA : A.card = k) (hD : D.card = 6*b) (hj : 3 * (k-j) ≤ k)
    (H : Finset α → Finset α)
    (w : ∀ x ∈ D, ∃ y ∈ A, ∃ z ∈ A, ∀ Y : Finset α,
      Y ⊆ A → y ∈ Y → z ∈ Y → x ∈ H Y) :
    k.choose j ≤ 5 * ((A.powersetCard j).filter fun Y => b ≤ (H Y).card).card := by
  classical
  let W := A.powersetCard j
  let marked (Y : Finset α) := b ≤ (H Y).card
  let degree (Y : Finset α) := (D.filter fun x => x ∈ H Y).card
  have low : D.card * k.choose j ≤ 3 * ∑ Y ∈ W, degree Y := by
    dsimp only [degree]
    rw [switchCount W D (fun Y x => x ∈ H Y), mul_sum]
    calc
      _ = ∑ _x ∈ D, k.choose j := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro x hx
        obtain ⟨y,hy,z,hz,hw⟩ := w x hx
        let f (Y : Finset α) := Y ⊆ A → x ∈ H Y
        have e : W.filter f = W.filter fun Y => x ∈ H Y := by
          apply filter_congr
          exact fun Y hY => ⟨fun h => h (mem_powersetCard.mp hY).1, fun h _ => h⟩
        rw [← e]
        exact survivePair hk hA hj hy hz f (fun Y yy zy sub => hw Y sub yy zy)
  have up : (∑ Y ∈ W, degree Y) ≤ W.card*b + (W.filter marked).card*(5*b) := by
    calc
      _ ≤ ∑ Y ∈ W, (b + (if marked Y then 1 else 0) * (5*b)) := by
        apply sum_le_sum
        intro Y _
        by_cases h : marked Y
        · rw [ite_eq_left h, one_mul]
          exact (card_filter_le _ _).trans (by omega)
        · rw [ite_eq_right h, zero_mul, add_zero]
          have he : D.filter (fun x => x ∈ H Y) ⊆ H Y := fun _ hx => (mem_filter.mp hx).2
          exact (card_le_card he).trans (Nat.le_of_not_ge h)
      _ = _ := by rw [sum_add_distrib, ← sum_mul, sum_boole]; simp
  rw [hD] at low
  have vol : W.card = k.choose j := by simp [W,hA]
  rw [vol] at up
  change k.choose j ≤ 5 * (W.filter marked).card
  apply Nat.le_of_mul_le_mul_right _ hb
  nlinarith only [low,up]

#print axioms survivePair
#print axioms manyMarks
end Bulk
