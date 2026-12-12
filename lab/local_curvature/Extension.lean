import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/- SPDX-License-Identifier: MIT OR Apache-2.0
   Alexander Stephen Donahue. Finite extension counting. -/

open Finset

namespace Bulk

variable {α : Type} [DecidableEq α]

def level (U : Finset α) (P : Finset α → Prop) [DecidablePred P] (k : ℕ) :=
  (U.powersetCard k).filter P

def addable (U : Finset α) (P : Finset α → Prop) [DecidablePred P] (A : Finset α) :=
  (U \ A).filter fun x => P (insert x A)

theorem extensions (U : Finset α) (P : Finset α → Prop) [DecidablePred P] (k : ℕ)
    (down : ∀ A B, A ⊆ B → P B → P A) :
    (∑ A ∈ level U P k, (addable U P A).card) = (k+1)*(level U P (k+1)).card := by
  let S := (level U P k).sigma fun A => addable U P A
  let T := (level U P (k+1)).sigma fun A => A
  have h : S.card = T.card := by
    refine card_bij' (fun a _ => ⟨insert a.2 a.1, a.2⟩)
      (fun b _ => ⟨b.1.erase b.2, b.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨A,x⟩ h
      obtain ⟨hA, hx⟩ := mem_sigma.mp h
      obtain ⟨⟨hU, hk⟩, -⟩ := (by
        simpa only [level, mem_filter, mem_powersetCard] using hA :
          (A ⊆ U ∧ A.card = k) ∧ P A)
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
      have hx : x ∈ B := (mem_sigma.mp h).2
      simp only [insert_erase hx]
  unfold S T at h
  rw [card_sigma,card_sigma] at h
  rw [h, Nat.mul_comm]
  exact sum_const_nat fun B hB => (mem_powersetCard.mp (mem_filter.mp hB).1).2

/-- Distinct increasing arithmetic triples are forbidden. -/
def Free3 (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a < b → a+c ≠ 2*b

instance : DecidablePred Free3 := fun A => by unfold Free3; infer_instance

theorem free3_iff (A : Finset ℕ) :
    Free3 A ↔ ∀ a d : ℕ, 0 < d → a ∈ A → a+d ∈ A → a+2*d ∈ A → False := by
  constructor
  · intro h a d hd ha hb hc
    exact h a ha (a+d) hb (a+2*d) hc (by omega) (by omega)
  · intro h a ha b hb c hc hab hac
    apply h a (b-a) (by omega) ha
    · rwa [show a + (b-a) = b by omega]
    · rwa [show a + 2*(b-a) = c by omega]

theorem free3_down (A B : Finset ℕ) (h : A ⊆ B) (hB : Free3 B) : Free3 A :=
  fun a ha b hb c hc => hB a (h ha) b (h hb) c (h hc)

theorem extensions3 (U : Finset ℕ) (k : ℕ) :
    (∑ A ∈ level U Free3 k, (addable U Free3 A).card) =
    (k+1)*(level U Free3 (k+1)).card :=
  extensions U Free3 k free3_down

theorem pair_witness {A : Finset ℕ} {x : ℕ}
    (h : Free3 A) (_hx : x ∉ A) (bad : ¬ Free3 (insert x A)) :
    ∃ y ∈ A, ∃ z ∈ A, y ≠ z ∧
      ∀ B : Finset ℕ, y ∈ B → z ∈ B → ¬ Free3 (insert x B) := by
  by_contra no
  apply bad
  intro a ha b hb c hc hab heq
  rcases mem_insert.mp ha with rfl | haA
  · have hb' := (mem_insert.mp hb).resolve_left (by omega)
    have hc' := (mem_insert.mp hc).resolve_left (by omega)
    exact no ⟨b, hb', c, hc', by omega, fun B uy uz good =>
      good _ (mem_insert_self _ _) b (mem_insert_of_mem uy) c (mem_insert_of_mem uz) hab heq⟩
  rcases mem_insert.mp hb with rfl | hbA
  · have hc' := (mem_insert.mp hc).resolve_left (by omega)
    exact no ⟨a, haA, c, hc', by omega, fun B uy uz good =>
      good a (mem_insert_of_mem uy) _ (mem_insert_self _ _) c (mem_insert_of_mem uz) hab heq⟩
  rcases mem_insert.mp hc with rfl | hcA
  · exact no ⟨a, haA, b, hbA, by omega, fun B uy uz good =>
      good a (mem_insert_of_mem uy) b (mem_insert_of_mem uz) _ (mem_insert_self _ _) hab heq⟩
  exact h a haA b hbA c hcA hab heq

#print axioms extensions
#print axioms extensions3
#print axioms free3_iff
#print axioms pair_witness

end Bulk
