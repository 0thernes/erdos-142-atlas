import Extension
import Mathlib.Algebra.BigOperators.Ring.Finset

/- SPDX-License-Identifier: MIT OR Apache-2.0
   Alexander Stephen Donahue. The two-extension count and conflict transport. -/

open Finset Bulk

namespace StrideOne
variable {α : Type} [DecidableEq α]
variable (U : Finset α) (P : Finset α → Prop) [DecidablePred P]

/-- Ordered pairs that are individually admissible but fail jointly. -/
def conflict (A : Finset α) : Finset (α × α) :=
  ((addable U P A) ×ˢ (addable U P A)).filter
    (fun z => z.1 ≠ z.2 ∧ ¬ P (insert z.2 (insert z.1 A)))

theorem member {A : Finset α} {x y : α} :
    (x,y) ∈ conflict U P A ↔
      (x ∈ addable U P A ∧ y ∈ addable U P A) ∧
        (x ≠ y ∧ ¬ P (insert y (insert x A))) := by
  simp only [conflict, mem_filter, mem_product]

variable (down : ∀ A B, A ⊆ B → P B → P A)
include down

theorem pool {A : Finset α} {x y : α} :
    y ∈ addable U P (insert x A) ↔
      y ∈ addable U P A ∧ y ≠ x ∧ P (insert y (insert x A)) := by
  simp only [addable, mem_filter, mem_sdiff, mem_insert, not_or]
  constructor
  · rintro ⟨⟨hu, hy, ha⟩, hp⟩
    exact ⟨⟨⟨hu, ha⟩, down _ _ (insert_subset_insert y (subset_insert x A)) hp⟩,hy,hp⟩
  · rintro ⟨⟨⟨hu, ha⟩, -⟩,hy,hp⟩
    exact ⟨⟨hu,hy,ha⟩,hp⟩

/-- All weights on the upper level may be counted by the last point added. -/
theorem transport (k : ℕ) (w : Finset α → ℕ) :
    (∑ A ∈ level U P k, ∑ x ∈ addable U P A, w (insert x A)) =
      (k+1) * ∑ B ∈ level U P (k+1), w B := by
  let S := (level U P k).sigma fun A => addable U P A
  let T := (level U P (k+1)).sigma fun B => B
  have h : (∑ a ∈ S, w (insert a.2 a.1)) = ∑ b ∈ T, w b.1 := by
    refine sum_bij' (fun a _ => ⟨insert a.2 a.1, a.2⟩)
      (fun b _ => ⟨b.1.erase b.2, b.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨A,x⟩ h
      obtain ⟨hA, hx⟩ := mem_sigma.mp h
      obtain ⟨hU,hk⟩ := mem_powersetCard.mp (mem_filter.mp hA).1
      obtain ⟨hx, hP⟩ := mem_filter.mp hx
      obtain ⟨hxu,hxa⟩ := mem_sdiff.mp hx
      exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨insert_subset hxu hU, by rw [card_insert_of_notMem hxa, hk]⟩, hP⟩,
        mem_insert_self _ _⟩
    · rintro ⟨B,x⟩ h
      obtain ⟨hB, hx⟩ := mem_sigma.mp h
      obtain ⟨hB,hP⟩ := mem_filter.mp hB
      obtain ⟨hU,hk⟩ := mem_powersetCard.mp hB
      exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨(erase_subset _ _).trans hU, by rw [card_erase_of_mem hx, hk]; omega⟩,
        down _ B (erase_subset _ _) hP⟩,
        mem_filter.mpr ⟨mem_sdiff.mpr ⟨hU hx, notMem_erase _ _⟩, by rw [insert_erase hx]; exact hP⟩⟩
    · rintro ⟨A,x⟩ h
      have hx : x ∉ A := (mem_sdiff.mp (mem_filter.mp (mem_sigma.mp h).2).1).2
      simp only [erase_insert hx]
    · rintro ⟨B,x⟩ h
      have hx := (mem_sigma.mp h).2
      simp only [insert_erase hx]
    · intros; rfl
  unfold S T at h
  rw [sum_sigma, sum_sigma] at h
  rw [h, mul_sum]
  apply sum_congr rfl
  intro B hB
  change (∑ _ ∈ B, w B) = (k+1)*w B
  rw [sum_const_nat (fun _ _ => rfl : ∀ _x ∈ B, w B = w B), (mem_powersetCard.mp (mem_filter.mp hB).1).2]

theorem split_pairs (A : Finset α) :
    (addable U P A).card ^ 2 = (addable U P A).card +
      (conflict U P A).card + ∑ x ∈ addable U P A, (addable U P (insert x A)).card := by
  let S := addable U P A
  let T := S ×ˢ S
  let E := T.filter (fun z => z.1 = z.2)
  let G := T.filter (fun z => z.1 ≠ z.2 ∧ P (insert z.2 (insert z.1 A)))
  have e : E.card = S.card := by
    refine card_bij' (fun z _ => z.1) (fun x _ => (x,x)) ?_ ?_ ?_ ?_
    · exact fun z hz => (mem_product.mp (mem_filter.mp hz).1).1
    · exact fun x hx => mem_filter.mpr ⟨mem_product.mpr ⟨hx,hx⟩,rfl⟩
    · exact fun z hz => Prod.ext rfl (mem_filter.mp hz).2
    · intros; rfl
  have g : G.card = (S.sigma fun x => addable U P (insert x A)).card := by
    refine card_bij' (fun z _ => ⟨z.1,z.2⟩) (fun z _ => (z.1,z.2)) ?_ ?_ ?_ ?_
    · rintro ⟨x,y⟩ hz
      obtain ⟨ht,hxy,hp⟩ := mem_filter.mp hz
      obtain ⟨hx,hy⟩ := mem_product.mp ht
      exact mem_sigma.mpr ⟨hx,(pool U P down).mpr ⟨hy,Ne.symm hxy,hp⟩⟩
    · rintro ⟨x,y⟩ hz
      obtain ⟨hx,hy⟩ := mem_sigma.mp hz
      obtain ⟨hy,hxy,hp⟩ := (pool U P down).mp hy
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,Ne.symm hxy,hp⟩
    · intros; rfl
    · intros; rfl
  rw [card_sigma] at g
  have eq : T = (E ∪ conflict U P A) ∪ G := by
    ext ⟨x,y⟩
    simp only [E,G,conflict,T,S,mem_union,mem_filter]
    by_cases he : x = y <;> by_cases hp : P (insert y (insert x A)) <;> simp [he,hp]
  have d : Disjoint E (conflict U P A) := by
    exact disjoint_left.mpr fun z hz hc => (mem_filter.mp hc).2.1 (mem_filter.mp hz).2
  have d' : Disjoint (E ∪ conflict U P A) G := by
    refine disjoint_left.mpr ?_
    intro z hz hg
    rcases mem_union.mp hz with h|h
    · exact (mem_filter.mp hg).2.1 (mem_filter.mp h).2
    · exact (mem_filter.mp h).2.2 (mem_filter.mp hg).2.2
  calc
    _ = T.card := by rw [card_product, pow_two]
    _ = _ := by rw [eq, card_union_of_disjoint d', card_union_of_disjoint d,e,g]

theorem second_moment (k : ℕ) :
    (∑ A ∈ level U P k, (addable U P A).card ^ 2) =
      (k+1)*(level U P (k+1)).card + (∑ A ∈ level U P k, (conflict U P A).card) +
      (k+1)*((k+2)*(level U P (k+2)).card) := by
  simp_rw [split_pairs U P down, sum_add_distrib]
  rw [extensions U P k down, transport U P down k (fun A => (addable U P A).card),
    extensions U P (k+1) down]

omit down in
theorem triples (U' : Finset ℕ) (k : ℕ) :
    (∑ A ∈ level U' Free3 k, (addable U' Free3 A).card ^ 2) =
      (k+1)*(level U' Free3 (k+1)).card + (∑ A ∈ level U' Free3 k, (conflict U' Free3 A).card) +
      (k+1)*((k+2)*(level U' Free3 (k+2)).card) :=
  second_moment U' Free3 free3_down k

#print axioms split_pairs
#print axioms second_moment
#print axioms triples
end StrideOne
