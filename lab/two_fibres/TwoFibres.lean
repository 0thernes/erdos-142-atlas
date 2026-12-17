-- SPDX-License-Identifier: Apache-2.0
import MissingFibre
import MatchingPair

/-! Simultaneous bonuses over two arbitrary missing projection values.
A single forced orientation removes the mixed-endpoint obstruction. -/

namespace StrictProduct

variable {G H K : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup K]

/-- Name the two opposite-free squares so that the first avoids zero. -/
theorem oriented_squares (dh : Function.Injective (fun a : H => a + a))
    {D : Set H} (hr : Reducible D)
    (h0 : ∀ x ∈ D, ∀ z ∈ D, x + z = 0 → x = 0) {t : H} (ht : t ∉ D) :
    ∃ P Q : H × H → H × H, Function.Injective P ∧ Function.Injective Q ∧
      Reducible (P '' (D ×ˢ D)) ∧ Reducible (Q '' (D ×ˢ D)) ∧
      (∀ a ∈ D ×ˢ D, P a ≠ 0) ∧
      ∀ a ∈ D ×ˢ D, ∀ b ∈ D ×ˢ D, P a + Q b ≠ 0 := by
  obtain ⟨P,Q,ip,iq,rp,rq,sep⟩ := opposite_squares dh hr h0 ht
  by_cases h : ∃ a ∈ D ×ˢ D, P a = 0
  · obtain ⟨a,ha,e⟩ := h
    refine ⟨Q,P,iq,ip,rq,rp,?_,?_⟩
    · intro b hb he
      exact sep a ha b hb (by rw [e,he,add_zero])
    · intro b hb c hc he
      exact sep c hc b hb ((add_comm _ _).trans he)
  · exact ⟨P,Q,ip,iq,rp,rq,fun a ha e => h ⟨a,ha,e⟩,sep⟩

/-- Reflections in two centres generate a two-colourable relation once loops are deleted. -/
theorem two_reflections [Fintype K] (t u : K) :
    ∃ c : K → Bool, ∀ x y, x ≠ y → (x+y=t+t ∨ x+y=u+u) → c x ≠ c y := by
  let m := fun b : Bool => fun x y : K => x+y = if b then t+t else u+u
  let e := Fintype.equivFin (K × Bool)
  have sym : ∀ b x y, m b x y → m b y x := by
    intro b x y h
    exact (add_comm y x).trans h
  have uniq : ∀ b x y z, m b x y → m b x z → y = z := by
    intro b x y z h k
    exact add_left_cancel (h.trans k.symm)
  obtain ⟨c,h⟩ := MatchingPair.two_matchings m sym uniq (fun v => (e v).val)
    (fun _ _ he => e.injective (Fin.ext he))
  refine ⟨c,?_⟩
  rintro x y ne (a | a)
  · exact h true x y ne a
  · exact h false x y ne a

/-- A card-preserving marking above a missing projection. -/
theorem add_marked [Fintype G] [Fintype H] {B : Set (G × H)} (hb : Reducible B)
    {W : Set G} (hw : Reducible W) (p : G → K) (pa : ∀ x z, p (x+z) = p x + p z)
    (t : K) (miss : ∀ x ∈ B, p x.1 ≠ t) (fibre : ∀ w ∈ W, p w = t)
    (safe : ∀ x ∈ B, ∀ z ∈ B, p x.1 + p z.1 = t+t → x.2 + z.2 ≠ 0) :
    Reducible (B ∪ (fun w => (w, (0 : H))) '' W) ∧
      (B ∪ (fun w => (w, (0 : H))) '' W).ncard = B.ncard + W.ncard := by
  let j := fun w : G => (w,(0 : H))
  have hm : Reducible (j '' W) := hw.image j (fun _ _ _ eq => congrArg Prod.fst eq)
  have hd : Disjoint B (j '' W) := by
    apply Set.disjoint_left.mpr
    rintro _ hx ⟨w,h,rfl⟩
    exact miss _ hx (fibre _ h)
  refine ⟨peel_union hb hm ?_, ?_⟩
  · rintro _ ⟨w,hw',rfl⟩ x hx z hz eq
    have base : p x.1 + p z.1 = t+t := by
      rw [← pa, ← fibre w hw', ← pa]
      exact congrArg p (congrArg Prod.fst eq)
    rcases hz with h | ⟨v,hv,rfl⟩
    · have tail : x.2 + z.2 = (0 : H) + 0 := congrArg Prod.snd eq
      exact safe x hx z h base (tail.trans (add_zero _))
    · change p x.1 + p v = t+t at base
      rw [fibre v hv] at base
      exact miss _ hx (add_right_cancel base)
  · have inj : Function.Injective j := fun _ _ he => congrArg Prod.fst he
    exact (Set.ncard_union_eq hd).trans (congrArg (B.ncard + ·) (Set.ncard_image_of_injective _ inj))

/-- Two simultaneous fibres. No conditions on the occupancy of 2t-u or 2u-t. -/
theorem two_missing_fibres [Fintype G] [Fintype H] [Nontrivial H] [Fintype K]
    (dg : Function.Injective (fun x : G => x+x))
    (dh : Function.Injective (fun x : H => x+x))
    (dk : Function.Injective (fun x : K => x+x))
    {S W V : Set G} {A : Set H}
    (hs : Reducible S) (hw : Reducible W) (hv : Reducible V) (ha : Reducible A)
    (p : G → K) (pa : ∀ x z, p (x+z) = p x + p z)
    (t u : K) (ne : t ≠ u)
    (mt : ∀ x ∈ S, p x ≠ t) (mu : ∀ x ∈ S, p x ≠ u)
    (wt : ∀ w ∈ W, p w = t) (vu : ∀ v ∈ V, p v = u) :
    ∃ C : Set (G × H × H), Reducible C ∧
      C.ncard = S.ncard * A.ncard ^ 2 + W.ncard + V.ncard := by
  classical
  obtain ⟨D,hD,hc,h0,a,ha'⟩ := normalize_set dh ha
  obtain ⟨P,Q,ip,iq,rp,rq,hp,sep⟩ := oriented_squares dh hD h0 ha'
  obtain ⟨c,col⟩ := two_reflections t u
  let α := c (t+t-u)
  let F := fun x : G => if c (p x) = α then P else Q
  let B := family S (D ×ˢ D) F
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
  have proj : ∀ x ∈ B, x.1 ∈ S := by
    rintro _ ⟨⟨_,_⟩,h,rfl⟩
    exact h.1
  have guard : ∀ x ∈ B, ∀ y ∈ B, (p x.1 + p y.1 = t+t ∨ p x.1 + p y.1 = u+u) →
      x.2+y.2 ≠ 0 := by
    rintro _ ⟨⟨x,b⟩,hx,rfl⟩ _ ⟨⟨y,d⟩,hy,rfl⟩ base tail
    change p x + p y = t+t ∨ p x + p y = u+u at base
    change F x b + F y d = 0 at tail
    have n : p x ≠ p y := by
      intro e
      rw [← e] at base
      rcases base with a' | a'
      · exact mt x hx.1 (dk a')
      · exact mu x hx.1 (dk a')
    have diff := col _ _ n base
    unfold F at tail
    by_cases ex : c (p x) = α
    · have ey : c (p y) ≠ α := fun h => diff (ex.trans h.symm)
      rw [ite_eq_left ex,ite_eq_right ey] at tail
      exact sep b hx.2 d hy.2 tail
    · have ey : c (p y) = α := by
        have aux : ∀ b d e : Bool, b ≠ d → b ≠ e → d = e := by decide
        exact aux _ _ _ diff ex
      rw [ite_eq_right ex,ite_eq_left ey,add_comm] at tail
      exact sep d hy.2 b hx.2 tail
  have force : ∀ x ∈ B, p x.1 + u = t+t → x.2 ≠ 0 := by
    rintro _ ⟨⟨x,b⟩,hx,rfl⟩ he
    change p x + u = t+t at he
    have px : p x = t+t-u := by rw [← he,add_sub_cancel_right]
    change F x b ≠ 0
    unfold F α
    rw [px, ite_eq_left rfl]
    exact hp b hx.2
  let j := fun v : G => (v,(0 : H × H))
  let B' := B ∪ j '' V
  obtain ⟨h',card'⟩ := add_marked hb hv p pa u (fun x hx => mu x.1 (proj x hx)) vu
    (fun x hx z hz h => guard x hx z hz (.inr h))
  have miss : ∀ x ∈ B', p x.1 ≠ t := by
    rintro x (hx | ⟨v,hv',rfl⟩)
    · exact mt x.1 (proj x hx)
    · exact fun he => ne (he.symm.trans (vu v hv'))
  have safe : ∀ x ∈ B', ∀ z ∈ B', p x.1 + p z.1 = t+t → x.2 + z.2 ≠ 0 := by
    rintro x (hx | ⟨v,hv',rfl⟩) z (hz | ⟨w,hw',rfl⟩) base tail
    · exact guard x hx z hz (.inl base) tail
    · change p x.1 + p w = t+t at base
      rw [vu w hw'] at base
      exact force x hx base ((add_zero x.2).symm.trans tail)
    · change p v + p z.1 = t+t at base
      rw [vu v hv',add_comm] at base
      exact force z hz base ((zero_add z.2).symm.trans tail)
    · change p v + p w = t+t at base
      rw [vu v hv',vu w hw'] at base
      exact ne (dk base.symm)
  obtain ⟨red,card⟩ := add_marked h' hw p pa t miss wt safe
  refine ⟨_,red,card.trans ?_⟩
  rw [card']
  unfold B
  rw [family_card S (D ×ˢ D) F hi, Set.ncard_prod, hc, pow_two, add_right_comm]

#print axioms two_reflections
#print axioms add_marked
#print axioms two_missing_fibres
end StrictProduct
