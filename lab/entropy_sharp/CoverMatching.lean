/- SPDX-License-Identifier: Apache-2.0
   One deletion per matched pair leaves the exposed triples disjoint.
   One further point per exposed triple suffices for a full cover. -/
import Matching
import HighDegree

open Finset E1.Cover E1.Deletion E1.Sharp
namespace E1.Matching

variable {V : Type*} [DecidableEq V] {U : Finset V} {F : Finset (Finset V)}
  {M : Pairs V} {t m : ℕ}

noncomputable def exposedSet (F : Finset (Finset V)) (M : Pairs V) :
    Finset (Finset V) := by
  classical
  exact F.filter (Free M)

omit [DecidableEq V] in
@[simp] theorem mem_exposedSet {e : Finset V} :
    e ∈ exposedSet F M ↔ Exposed F M e := by
  classical
  exact mem_filter

private theorem select_points {I : Type*} (J : Finset I) (A : I → Finset V)
    (sub : ∀ i ∈ J, A i ⊆ U) (pos : ∀ i ∈ J, (A i).Nonempty) :
    ∃ S ⊆ U, S.card ≤ J.card ∧ ∀ i ∈ J, ∃ x ∈ A i, x ∈ S := by
  let f : ↥J → V := fun i => Classical.choose (pos i.1 i.2)
  have pick (i : ↥J) : f i ∈ A i.1 := Classical.choose_spec (pos i.1 i.2)
  refine ⟨J.attach.image f, ?_, card_image_le.trans card_attach.le, ?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact sub i.1 i.2 (pick i)
  · intro i hi
    exact ⟨f ⟨i,hi⟩, pick ⟨i,hi⟩, mem_image.mpr ⟨⟨i,hi⟩, mem_attach _ _, rfl⟩⟩

theorem Best.bounds (h : Best F M) (full : ∀ e ∈ F, e ⊆ U ∧ e.card = 3)
    (low : ∀ s ∈ covers U F, t ≤ s.card) (far : Far 3 U F m) :
    m ≤ M.card ∧ t ≤ M.card + (exposedSet F M).card := by
  obtain ⟨S,sub,small,hit⟩ := select_points (U := U) M (fun e => e.1 ∩ e.2)
    (fun e he => Subset.trans inter_subset_left (full e.1 (h.good _ he).1).1)
    (fun e he => (h.good _ he).2.2.2)
  have exp (e : Finset V) (he : e ∈ F) (de : Disjoint e S) : Exposed F M e := by
    refine ⟨he,?_⟩
    intro p hp pe
    obtain ⟨x,hx,xs⟩ := hit p hp
    apply disjoint_left.mp de _ xs
    rcases pe with rfl|rfl
    · exact (mem_inter.mp hx).1
    · exact (mem_inter.mp hx).2
  refine ⟨(far S sub (fun e he _ => full e he)
    (fun e he de d hd dd => h.disjoint (exp e he de) (exp d hd dd))).trans small,?_⟩
  obtain ⟨T,tu,ct,touch⟩ := select_points (U := U) (exposedSet F M) id
    (fun e he => (full e (mem_exposedSet.mp he).1).1)
    (fun e he => card_pos.mp (by
      change 0 < e.card
      rw [(full e (mem_exposedSet.mp he).1).2]
      decide))
  refine (low (S ∪ T) (mem_covers.mpr ⟨union_subset sub tu,?_⟩)).trans
    ((card_union_le _ _).trans (Nat.add_le_add small ct))
  intro e he
  by_cases de : Disjoint e S
  · obtain ⟨x,hx,xt⟩ := touch e (mem_exposedSet.mpr (exp e he de))
    exact ⟨x,hx,mem_union_right _ xt⟩
  · obtain ⟨x,hx,xs⟩ := not_disjoint_iff.mp de
    exact ⟨x,hx,mem_union_left _ xs⟩

/-- The remaining probabilistic estimate, with its full hypothesis. -/
def MatchedEstimate (V : Type*) [DecidableEq V] : Prop :=
  ∀ (U : Finset V) (F : Finset (Finset V)) (M : Pairs V),
    (∀ e ∈ F, e ⊆ U ∧ e.card = 3) →
    (∀ x : V, (F.filter fun e => x ∈ e).card ≤ 2) →
    Best F M →
    ((covers U F).card : ℝ) ≤ 2^U.card * (7/8:ℝ)^(exposedSet F M).card *
      (Real.sqrt (19/28))^M.card

theorem of_matched (est : MatchedEstimate V) : LowDegree V (Real.sqrt (304/343)) := by
  intro U F t m full sparse low far
  obtain ⟨M,best⟩ := exists_best F
  obtain ⟨hm,ht⟩ := best.bounds full low far
  have hsq := Real.sq_sqrt (show (0:ℝ) ≤ 304/343 by norm_num)
  have g0 : 0 ≤ Real.sqrt (304/343) := Real.sqrt_nonneg _
  have g1 : Real.sqrt (304/343) ≤ 1 := by nlinarith
  have hprice : Real.sqrt (19/28) = 7/8 * Real.sqrt (304/343) := by
    have hx := Real.sq_sqrt (show (0:ℝ) ≤ 19/28 by norm_num)
    have hx0 : 0 ≤ Real.sqrt (19/28) := Real.sqrt_nonneg _
    nlinarith [sq_nonneg (Real.sqrt (19/28) - 7/8 * Real.sqrt (304/343))]
  have ht' := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 7/8) (by norm_num) ht
  have hm' := pow_le_pow_of_le_one g0 g1 hm
  have aux := est U F M full sparse best
  rw [hprice,mul_pow] at aux
  refine aux.trans ?_
  calc
    _ = 2^U.card * (7/8:ℝ)^(M.card + (exposedSet F M).card) *
        (Real.sqrt (304 / 343))^M.card := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left ht' (by positivity)) hm'
      (by positivity) (by positivity)

/-- A pointwise matched-cover estimate suffices for the full sharp bound. -/
theorem independent_of_matched (est : MatchedEstimate V)
    (U : Finset V) (F : Finset (Finset V)) (t m : ℕ) (inside : ∀ e ∈ F, e ⊆ U)
    (rank : ∀ e ∈ F, e.card ≤ 3) (low : ∀ s ∈ covers U F, t ≤ s.card)
    (far : Far 3 U F m) :
    ((U.powerset.filter (fun s => ∀ e ∈ F, ¬ e ⊆ s)).card : ℝ) ≤
      2^U.card * (7/8:ℝ)^t * (Real.sqrt (304 / 343))^m :=
  E1.Sharp.independent (of_matched est) U F t m inside rank low far

#print axioms Best.bounds
#print axioms of_matched
#print axioms independent_of_matched
end E1.Matching
