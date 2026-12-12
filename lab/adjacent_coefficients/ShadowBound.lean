-- SPDX-License-Identifier: Apache-2.0 OR MIT
-- Alexander Stephen Donahue, 2026
import Moment
import Mathlib.Data.Nat.Factorial.Basic

/-! A direct link proof of the upper product inequality for a down-set. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Finset
namespace Bulk
variable {α : Type} [DecidableEq α]

section Links
variable (U : Finset α) (P : Finset α → Prop) [DecidablePred P]

def link (x : α) (A : Finset α) := x ∉ A ∧ P (insert x A)

instance linkDec (x : α) : DecidablePred (link P x) :=
  fun A => inferInstanceAs (Decidable (x ∉ A ∧ P (insert x A)))

omit [DecidablePred P] in
lemma link_down (down : ∀ A B, A ⊆ B → P B → P A) (x : α) :
    ∀ A B, A ⊆ B → link P x B → link P x A := by
  intro A B h hl
  exact ⟨fun hx => hl.1 (h hx), down _ _ (insert_subset_insert x h) hl.2⟩

theorem link_count {x : α} (hx : x ∈ U) (k : ℕ) :
    (level U (link P x) k).card =
      ((level U P (k+1)).filter fun A => x ∈ A).card := by
  refine card_bij' (fun A _ => insert x A) (fun B _ => B.erase x) ?_ ?_ ?_ ?_
  · intro A ha
    obtain ⟨hs,hp⟩ := mem_filter.mp ha
    obtain ⟨hu,hk⟩ := mem_powersetCard.mp hs
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset hx hu, by rw [card_insert_of_notMem hp.1,hk]⟩,hp.2⟩,mem_insert_self _ _⟩
  · intro B hb
    obtain ⟨hs,hxB⟩ := mem_filter.mp hb
    obtain ⟨hw,hp⟩ := mem_filter.mp hs
    obtain ⟨hu,hk⟩ := mem_powersetCard.mp hw
    exact mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨(erase_subset _ _).trans hu,by rw [card_erase_of_mem hxB,hk]; omega⟩,
      ⟨notMem_erase _ _,by rwa [insert_erase hxB]⟩⟩
  · intro A ha
    exact erase_insert (mem_filter.mp ha).2.1
  · intro B hb
    exact insert_erase (mem_filter.mp hb).2

theorem link_sum (k : ℕ) :
    (∑ x ∈ U, (level U (link P x) k).card) = (k+1)*(level U P (k+1)).card := by
  calc
    _ = ∑ x ∈ U, ((level U P (k+1)).filter fun A => x ∈ A).card :=
      sum_congr rfl (fun x hx => link_count U P hx k)
    _ = ∑ A ∈ level U P (k+1), (U.filter fun x => x ∈ A).card :=
      switchCount U (level U P (k+1)) (fun x A => x ∈ A)
    _ = ∑ _A ∈ level U P (k+1), (k+1) := by
      apply sum_congr rfl
      intro A ha
      obtain ⟨hs,hk⟩ := mem_powersetCard.mp (mem_filter.mp ha).1
      have e : U.filter (fun x => x ∈ A) = A := by
        ext x
        exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨hs h,h⟩⟩
      rw [e,hk]
    _ = _ := by simp [Nat.mul_comm]

theorem link_split (down : ∀ A B, A ⊆ B → P B → P A) {x : α} (hx : x ∈ U) (k : ℕ) :
    (level U (link P x) k).card + (level U (link P x) (k+1)).card ≤
      (level U P (k+1)).card := by
  rw [link_count U P hx k]
  have sub : level U (link P x) (k+1) ⊆ (level U P (k+1)).filter (fun A => x ∉ A) := by
    intro A ha
    obtain ⟨hw,hl⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hw,down _ _ (subset_insert _ _) hl.2⟩, hl.1⟩
  exact (Nat.add_le_add_left (card_le_card sub) _).trans
    (card_filter_add_card_filter_not (fun A => x ∈ A)).le

end Links

omit [DecidableEq α] in
lemma select_link (U : Finset α) (f g : α → ℕ) (a : ℝ) (k : ℕ)
    (hs : 0 < ∑ x ∈ U, f x)
    (he : a * ∑ x ∈ U, (f x : ℝ) ≤ (k:ℝ) * ∑ x ∈ U, (g x:ℝ))
    (hz : ∀ x ∈ U, f x = 0 → g x = 0) :
    ∃ x ∈ U, 0 < f x ∧ a * f x ≤ (k:ℝ) * g x := by
  by_contra! bad
  obtain ⟨x,hx,hpos⟩ : ∃ x ∈ U, 0 < f x := by
    by_contra! no
    have h := sum_eq_zero (s:=U) (f:=f) (fun x hx => Nat.eq_zero_of_le_zero (no x hx))
    omega
  rw [mul_sum,mul_sum] at he
  apply (not_lt_of_ge he)
  apply sum_lt_sum _ ⟨x,hx,bad x hx hpos⟩
  intro y hy
  by_cases h : f y = 0
  · simp [h,hz y hy h]
  exact (bad y hy (Nat.pos_of_ne_zero h)).le

/-- The ratio form of the Lovász shadow estimate. The argument repeatedly
    selects a link whose mean extension count is at least the given a. -/
theorem productUpper (U : Finset α) (P : Finset α → Prop) [DecidablePred P]
    (down : ∀ A B, A ⊆ B → P B → P A)
    (k : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (pos : 0 < (level U P k).card)
    (ave : a * (level U P k).card ≤ ((k:ℝ)+1) * (level U P (k+1)).card) :
    (∏ i ∈ range k, (a+(i:ℝ)+1)) ≤ (k.factorial:ℝ) * (level U P k).card := by
  induction k generalizing P with
  | zero =>
    simpa using (show (1:ℝ) ≤ (level U P 0).card by exact_mod_cast pos)
  | succ k ih =>
    let f (x : α) := (level U (link P x) k).card
    let g (x : α) := (level U (link P x) (k+1)).card
    have fp : 0 < ∑ x ∈ U, f x := by
      dsimp only [f]
      rw [link_sum]
      exact Nat.mul_pos (by omega) pos
    have heft : a * ∑ x ∈ U, (f x : ℝ) ≤ ((k+1:ℕ):ℝ) * ∑ x ∈ U, (g x:ℝ) := by
      dsimp only [f,g]
      rw [← Nat.cast_sum, ← Nat.cast_sum, link_sum,link_sum,
        Nat.cast_mul,Nat.cast_mul,Nat.cast_add (k+1) 1,Nat.cast_one]
      rw [mul_left_comm a]
      exact mul_le_mul_of_nonneg_left ave (by positivity)
    have hz : ∀ x ∈ U, f x = 0 → g x = 0 := by
      intro x _ hf
      have empty := card_eq_zero.mp hf
      have h := extensions U (link P x) k (link_down P down x)
      rw [empty, sum_empty] at h
      exact (Nat.mul_eq_zero.mp h.symm).resolve_left (by omega)
    obtain ⟨x,hx,fx,hxg⟩ := select_link U f g a (k+1) fp heft hz
    rw [Nat.cast_add,Nat.cast_one] at hxg
    have recu := ih (link P x) (link_down P down x) fx hxg
    have sp : (f x:ℝ) + g x ≤ (level U P (k+1)).card := by
      exact_mod_cast link_split U P down hx k
    have comb : (f x:ℝ) * (a+k+1) ≤
        ((k:ℝ)+1) * (level U P (k+1)).card := by
      linarith only [hxg,mul_le_mul_of_nonneg_left sp (by positivity : 0 ≤ (k:ℝ)+1)]
    rw [prod_range_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,Nat.cast_one]
    apply (mul_le_mul_of_nonneg_right recu (by positivity : 0 ≤ a+(k:ℝ)+1)).trans
    rw [mul_assoc, mul_comm ((k:ℝ)+1), mul_assoc]
    exact mul_le_mul_of_nonneg_left comb (by positivity)

#print axioms link_sum
#print axioms productUpper
end Bulk
