-- SPDX-License-Identifier: Apache-2.0
import StrictProduct

/-! An empty projected fibre can carry an entire reducible alphabet. -/
namespace StrictProduct

variable {G H K : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup K]

/-- Remove all the marked points before peeling the remaining set. -/
theorem peel_union {B W : Set G} (hb : Reducible B) (hw : Reducible W)
    (guard : ∀ y ∈ W, ∀ x ∈ B, ∀ z ∈ B ∪ W, x + z ≠ y + y) :
    Reducible (B ∪ W) := by
  intro T ht hn
  by_cases h : (T ∩ W).Nonempty
  · obtain ⟨y, hy, hy'⟩ := hw _ Set.inter_subset_right h
    refine ⟨y,hy.1,?_⟩
    intro x hx z hz eq
    rcases ht hx with xb | xw
    · exact (guard y hy.2 x xb z (ht hz) eq).elim
    rcases ht hz with zb | zw
    · exact (guard y hy.2 z zb x (ht hx) ((add_comm z x).trans eq)).elim
    exact hy' x ⟨hx,xw⟩ z ⟨hz,zw⟩ eq
  · exact hb T (fun x hx => (ht hx).resolve_right (fun hxw => h ⟨x,hx,hxw⟩)) hn

/-- The base S and auxiliary alphabet A may have different dimensions.
The map p is additive and need not be onto. -/
theorem missing_fibre [Fintype G] [Fintype H] [Nontrivial H] [Fintype K]
    (dg : Function.Injective (fun x : G => x + x))
    (dh : Function.Injective (fun x : H => x + x))
    (dk : Function.Injective (fun x : K => x + x))
    {S W : Set G} {A : Set H} (hs : Reducible S) (hw : Reducible W) (ha : Reducible A)
    (p : G → K) (pa : ∀ x z, p (x + z) = p x + p z)
    (t : K) (miss : ∀ x ∈ S, p x ≠ t) (fibre : ∀ w ∈ W, p w = t) :
    ∃ C : Set (G × H × H), Reducible C ∧ C.ncard = S.ncard * A.ncard ^ 2 + W.ncard := by
  classical
  obtain ⟨D, hD, hc, h0, u, hu⟩ := normalize_set dh ha
  obtain ⟨P, Q, ip, iq, rp, rq, sep⟩ := opposite_squares dh hD h0 hu
  let e := Fintype.equivFin K
  let F := fun x : G => if e (p x) < e (t + t - p x) then P else Q
  let B := family S (D ×ˢ D) F
  let j : G → G × H × H := fun w => (w,0,0)
  have hi : ∀ x, Function.Injective (F x) := by
    intro x
    unfold F
    split
    · exact ip
    · exact iq
  have hb : Reducible B := by
    apply family_red dg hs F
    intro x _
    unfold F
    split
    · exact rp
    · exact rq
  have hm : Reducible (j '' W) :=
    hw.image j (fun _ _ _ eq => congrArg Prod.fst eq)
  have hd : Disjoint B (j '' W) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨⟨x,a⟩, h, rfl⟩ ⟨w,hw',he⟩
    have eq : w = x := congrArg Prod.fst he
    subst w
    exact miss x h.1 (fibre x hw')
  refine ⟨B ∪ j '' W, peel_union hb hm ?_, ?_⟩
  · rintro _ ⟨w, hw', rfl⟩ _ ⟨⟨x,a⟩, hxa, rfl⟩ z hz eq
    have base : p x + p z.1 = t + t := by
      rw [← pa, ← fibre w hw', ← pa]
      exact congrArg p (congrArg Prod.fst eq)
    rcases hz with ⟨⟨y,b⟩, hyb, rfl⟩ | ⟨v,hv,rfl⟩
    · change p x + p y = t + t at base
      have tail : F x a + F y b = (0 : H × H) + 0 := congrArg Prod.snd eq
      have ne : e (p x) ≠ e (p y) := by
        intro he
        rw [← e.injective he] at base
        exact miss x hxa.1 (dk base)
      have ax : t + t - p x = p y := by rw [← base, add_sub_cancel_left]
      have ay : t + t - p y = p x := by rw [← base, add_sub_cancel_right]
      simp only [F, ax, ay, add_zero] at tail
      rcases lt_or_gt_of_ne ne with h | h
      · rw [ite_eq_left h, ite_eq_right (not_lt_of_ge h.le)] at tail
        exact sep a hxa.2 b hyb.2 tail
      · rw [ite_eq_right (not_lt_of_ge h.le), ite_eq_left h, add_comm] at tail
        exact sep b hyb.2 a hxa.2 tail
    · change p x + p v = t + t at base
      rw [fibre v hv] at base
      exact miss x hxa.1 (add_right_cancel base)
  · have inj : Function.Injective j := fun _ _ he => congrArg Prod.fst he
    rw [Set.ncard_union_eq hd, Set.ncard_image_of_injective _ inj]
    unfold B
    rw [family_card S (D ×ˢ D) F hi, Set.ncard_prod, hc, pow_two]

#print axioms missing_fibre
end StrictProduct
