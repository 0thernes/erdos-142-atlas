-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

/-! The five-cycle with six nonempty blocks of arbitrary sizes. -/
open Finset
namespace E1.CycleCover

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- Labels 0,1,2 denote the corners A,B,C. Labels 3,4,5 denote the
    horizontal, vertical and diagonal interiors. -/
def blocks (i : Fin 5) : Finset (Fin 6) :=
  match i.val with
  | 0 => {0,3}
  | 1 => {1,3}
  | 2 => {1,4}
  | 3 => {2,4}
  | _ => {0,2,5}

private theorem avoid_two :
    ∀ a b : Fin 6, ∃ i : Fin 5, Disjoint (blocks i) {a,b} := by decide

private theorem clash :
    ∀ a : Fin 6, ∃ i j : Fin 5, i ≠ j ∧ a ∉ blocks i ∧ a ∉ blocks j ∧
      ¬ Disjoint (blocks i) (blocks j) := by decide

private theorem supports :
    ∀ i j l m : Fin 5, i ≠ j → l ≠ m → ¬ Disjoint (blocks i) (blocks j) →
      ¬ Disjoint (blocks l) (blocks m) →
      ¬ Disjoint (blocks i ∪ blocks j) (blocks l ∪ blocks m) := by decide

private theorem separate :
    ∀ i j : Fin 5, i ≠ j → ∃ a : Fin 6, a ∈ blocks i ∧ a ∉ blocks j := by decide

variable {V : Type*} (U : Finset V) (c : V → Fin 6)

def edge (i : Fin 5) : Finset V := U.filter fun x => c x ∈ blocks i

/-- Project a deletion set to the labels of the blocks it meets. -/
theorem project {S : Finset V} (hs : S ⊆ U) (i : Fin 5) :
    Disjoint (edge U c i) S ↔ Disjoint (blocks i) (S.image c) := by
  rw [disjoint_left, disjoint_left]
  constructor
  · intro h a ha hm
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    exact h (mem_filter.mpr ⟨hs hx,ha⟩) hx
  · intro h x hx hsx
    exact h (mem_filter.mp hx).2 (mem_image.mpr ⟨x,hsx,rfl⟩)

variable (full : ∀ a, ∃ x ∈ U, c x = a)
include full

theorem distinct {i j : Fin 5} (hne : i ≠ j) : edge U c i ≠ edge U c j := by
  obtain ⟨a,ha,hn⟩ := separate i j hne
  obtain ⟨x,hx,rfl⟩ := full a
  intro eq
  have h : x ∈ edge U c i := mem_filter.mpr ⟨hx,ha⟩
  rw [eq] at h
  exact hn (mem_filter.mp h).2

theorem overlap (i j : Fin 5) :
    ¬ Disjoint (edge U c i) (edge U c j) ↔ ¬ Disjoint (blocks i) (blocks j) := by
  rw [not_disjoint_iff,not_disjoint_iff]
  constructor
  · rintro ⟨x,hx,hy⟩
    exact ⟨c x,(mem_filter.mp hx).2,(mem_filter.mp hy).2⟩
  · rintro ⟨a,ha,hb⟩
    obtain ⟨x,hx,rfl⟩ := full a
    exact ⟨x,mem_filter.mpr ⟨hx,ha⟩,mem_filter.mpr ⟨hx,hb⟩⟩

def Covers (S : Finset V) := ∀ i, ¬ Disjoint (edge U c i) S

def LeavesMatching (S : Finset V) := ∀ i j, i ≠ j →
  Disjoint (edge U c i) S → Disjoint (edge U c j) S →
  Disjoint (edge U c i) (edge U c j)

def Minimum (P : Finset V → Prop) (n : ℕ) :=
  (∃ S ⊆ U, P S ∧ S.card = n) ∧ ∀ S ⊆ U, P S → n ≤ S.card

omit full in
private theorem tiny {T : Finset (Fin 6)} (h : T.card ≤ 1) :
    ∃ a : Fin 6, T ⊆ {a} := by
  by_cases hz : T.card = 0
  · exact ⟨0, by rw [card_eq_zero.mp hz]; exact empty_subset _⟩
  obtain ⟨a,rfl⟩ := card_eq_one.mp (show T.card = 1 by omega)
  exact ⟨a,Subset.rfl⟩

omit full in
private theorem small {T : Finset (Fin 6)} (h : T.card ≤ 2) :
    ∃ a b : Fin 6, T ⊆ {a,b} := by
  by_cases he : T.card = 2
  · obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp he
    exact ⟨a,b,Subset.rfl⟩
  obtain ⟨a,ha⟩ := tiny (T:=T) (by omega)
  exact ⟨0,a,Subset.trans ha (subset_insert _ _)⟩

theorem transversal : Minimum U (Covers U c) 3 := by
  classical
  have lower : ∀ S ⊆ U, Covers U c S → 3 ≤ S.card := by
    intro S hs h
    by_contra hn
    have le : (S.image c).card ≤ 2 := card_image_le.trans (by omega)
    obtain ⟨a,b,hsub⟩ := small le
    obtain ⟨i,hi⟩ := avoid_two a b
    exact h i ((project U c hs i).mpr (Disjoint.mono_right hsub hi))
  obtain ⟨a,ha,hca⟩ := full 0
  obtain ⟨b,hb,hcb⟩ := full 1
  obtain ⟨d,hd,hcd⟩ := full 2
  have hs : ({a,b,d} : Finset V) ⊆ U :=
    insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hd))
  have cov : Covers U c {a,b,d} := by
    intro i
    rw [project U c hs]
    rw [image_insert,image_insert,image_singleton,hca,hcb,hcd]
    exact (show ∀ j, ¬ Disjoint (blocks j) {0,1,2} by decide) i
  have le : ({a,b,d} : Finset V).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right card_le_two 1)
  exact ⟨⟨_,hs,cov,le.antisymm (lower _ hs cov)⟩,lower⟩

theorem deletion : Minimum U (LeavesMatching U c) 2 := by
  classical
  have lower : ∀ S ⊆ U, LeavesMatching U c S → 2 ≤ S.card := by
    intro S hs h
    by_contra hn
    have le : (S.image c).card ≤ 1 := card_image_le.trans (by omega)
    obtain ⟨a,hsub⟩ := tiny le
    obtain ⟨i,j,ne,hi,hj,cl⟩ := clash a
    have ri := (project U c hs i).mpr
      (Disjoint.mono_right hsub (disjoint_singleton_right.mpr hi))
    have rj := (project U c hs j).mpr
      (Disjoint.mono_right hsub (disjoint_singleton_right.mpr hj))
    exact (overlap U c full i j).mpr cl (h i j ne ri rj)
  obtain ⟨a,ha,hca⟩ := full 0
  obtain ⟨b,hb,hcb⟩ := full 1
  have hs : ({a,b} : Finset V) ⊆ U := insert_subset ha (singleton_subset_iff.mpr hb)
  have mat : LeavesMatching U c {a,b} := by
    intro i j ne hi hj
    rw [project U c hs, image_insert,image_singleton,hca,hcb] at hi hj
    have single : ∀ l, Disjoint (blocks l) {0,1} → l = 3 := by decide
    exact (ne ((single i hi).trans (single j hj).symm)).elim
  exact ⟨⟨_,hs,mat,card_le_two.antisymm (lower _ hs mat)⟩,lower⟩

/-- At least one intersecting pair exists, but no two such pairs
    can have disjoint unions. Thus the packing number is one. -/
theorem packing [DecidableEq V] :
    (∃ i j, i ≠ j ∧ ¬ Disjoint (edge U c i) (edge U c j)) ∧
    ∀ i j l m, i ≠ j → l ≠ m →
      ¬ Disjoint (edge U c i) (edge U c j) →
      ¬ Disjoint (edge U c l) (edge U c m) →
      ¬ Disjoint (edge U c i ∪ edge U c j) (edge U c l ∪ edge U c m) := by
  refine ⟨⟨0,1,by decide,(overlap U c full 0 1).mpr (by decide)⟩,?_⟩
  intro i j l m hi hl h1 h2
  have h := supports i j l m hi hl
    ((overlap U c full i j).mp h1) ((overlap U c full l m).mp h2)
  obtain ⟨t,ht,ht'⟩ := not_disjoint_iff.mp h
  obtain ⟨x,hx,rfl⟩ := full t
  have lift : ∀ a b, c x ∈ blocks a ∪ blocks b → x ∈ edge U c a ∪ edge U c b := by
    intro a b he
    rcases mem_union.mp he with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,h⟩)
  exact not_disjoint_iff.mpr ⟨x,lift i j ht,lift l m ht'⟩

#print axioms project
#print axioms distinct
#print axioms transversal
#print axioms deletion
#print axioms packing
end E1.CycleCover
