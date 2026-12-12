import Weights

/-! Alternating differences on the Boolean cube, including the zero case. -/
set_option autoImplicit false
namespace EdgeTransfer
noncomputable section
open Finset

private def alt (Y : Site) (g : Fn) (S : Site) : ℝ :=
  ∑ U ∈ Y.powerset, (-1 : ℝ)^(Y.card - U.card) * g (S ∪ U)

private theorem alt_top (Y : Site) (g : Fn) (S : Site) :
    alt Y g S = g (S ∪ Y) - ∑ U ∈ proper Y, signAt Y U * g (S ∪ U) := by
  unfold alt proper signAt
  rw [← sum_erase_add _ _ (mem_powerset.mpr (show Y ⊆ Y from Subset.rfl))]
  simp only [Nat.sub_self, pow_zero, one_mul, neg_mul, sum_neg_distrib, sub_neg_eq_add, add_comm]

private theorem alt_insert {i : ℕ} {Y S : Site} (hy : i ∉ Y) (hs : i ∉ S) (g : Fn) :
    alt (insert i Y) g S = alt Y (diff i g) S := by
  have miss (U : Site) (hu : U ∈ Y.powerset) : i ∉ U :=
    fun a => hy (mem_powerset.mp hu a)
  have dis : Disjoint Y.powerset (Y.powerset.image (insert i)) := by
    apply disjoint_left.mpr
    intro U hu hv
    obtain ⟨V, _, rfl⟩ := mem_image.mp hv
    exact miss _ hu (mem_insert_self i V)
  have inj : Set.InjOn (insert i) (↑Y.powerset : Set Site) := by
    intro U hu V hv eq
    have e := congrArg (fun T : Site => T.erase i) eq
    simpa only [erase_insert (miss U hu), erase_insert (miss V hv)] using e
  unfold alt
  rw [powerset_insert, sum_union dis, sum_image inj, ← sum_add_distrib]
  apply sum_congr rfl
  intro U hu
  have le := card_le_card (mem_powerset.mp hu)
  have hmiss : i ∉ S ∪ U := by simp only [mem_union, hs, miss U hu, or_self, not_false_eq_true]
  rw [card_insert_of_notMem hy, card_insert_of_notMem (miss U hu),
    show Y.card + 1 - U.card = Y.card - U.card + 1 by omega,
    show Y.card + 1 - (U.card + 1) = Y.card - U.card by omega,
    pow_succ, union_insert, diff, erase_eq_of_notMem hmiss]
  ring

private theorem alt_degree {E Y : Site} {g : Fn} {d : ℕ}
    (dis : Disjoint E Y) (h : Deg d g) :
    ∃ p : Fn, Deg (d-Y.card) p ∧ ∀ S : Site, S ⊆ E →
      p S = alt Y g S ∧ (d < Y.card → p S = 0) := by
  induction Y using Finset.induction_on generalizing d g with
  | empty => exact ⟨g, by simpa using h, fun _ _ => by simp [alt]⟩
  | @insert i Y hi ih =>
    obtain ⟨p, hp, he⟩ := ih (Disjoint.mono_right (subset_insert _ _) dis) (h.delta i).1
    rw [card_insert_of_notMem hi]
    refine ⟨p, by rwa [show d - (Y.card + 1) = d - 1 - Y.card by omega], ?_⟩
    intro S hs
    have miss : i ∉ S := fun u => disjoint_left.mp dis (hs u) (mem_insert_self _ _)
    rw [alt_insert hi miss]
    refine ⟨(he S hs).1, fun lt => ?_⟩
    by_cases hd : d = 0
    · rw [(he S hs).1]
      simp [alt, (h.delta i).2 hd]
    · exact (he S hs).2 (by omega)

/-- Taking the alternating difference lowers the degree by the number of labels. -/
theorem difference_sum {E Y : Site} {g : Fn} {d : ℕ} (dis : Disjoint E Y) (h : Deg d g) :
    ∃ p : Fn, Deg (d-Y.card) p ∧ ∀ S : Site, S ⊆ E →
      p S = g (S ∪ Y) - ∑ U ∈ proper Y, signAt Y U * g (S ∪ U) := by
  obtain ⟨p, hp, he⟩ := alt_degree dis h
  exact ⟨p, hp, fun S hs => ((he S hs).1).trans (alt_top Y g S)⟩

/-- The signed proper slices reproduce evaluation at the missing vertex. -/
theorem signed_eval {E : Site} {g : Fn} {d : ℕ} (h : Deg d g) (lt : d < E.card) :
    (∑ S ∈ proper E, signAt E S * g S) = g E := by
  obtain ⟨p, _, he⟩ := alt_degree (Y := E) (E := ∅) (by simp) h
  obtain ⟨eq, hz⟩ := he ∅ Subset.rfl
  rw [hz lt, alt_top] at eq
  simpa only [empty_union] using (sub_eq_zero.mp eq.symm).symm

end
end EdgeTransfer

#print axioms EdgeTransfer.difference_sum
#print axioms EdgeTransfer.signed_eval
