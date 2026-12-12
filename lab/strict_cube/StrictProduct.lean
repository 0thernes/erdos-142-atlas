-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.EquivFin
/-!
# Strict growth for finite non-mid-point reducible sets

A cubic construction for the strictness question in Elsholtz and Roth,
arXiv:2611.40206v1, Remark 7.4.  The argument works in every nontrivial
finite abelian group in which doubling is injective.  All subsets are
finite here.  An extreme point may be the midpoint of a repeated pair.
-/

namespace StrictProduct

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- Every nonempty subset has a point that is not the midpoint of distinct endpoints. -/
def Reducible (S : Set G) : Prop :=
  ∀ T : Set G, T ⊆ S → T.Nonempty →
    ∃ y ∈ T, ∀ x ∈ T, ∀ z ∈ T, x + z = y + y → x = z

theorem Reducible.image {S : Set G} (h : Reducible S) (f : G → H)
    (reflect : ∀ x y z, f x + f z = f y + f y → x + z = y + y) :
    Reducible (f '' S) := by
  intro T hT hne
  let U : Set G := {x | x ∈ S ∧ f x ∈ T}
  have hu : U.Nonempty := by
    obtain ⟨v, hv⟩ := hne
    obtain ⟨x, hx, rfl⟩ := hT hv
    exact ⟨x, hx, hv⟩
  obtain ⟨y, hy, he⟩ := h U (fun _ h' => h'.1) hu
  refine ⟨f y, hy.2, ?_⟩
  intro u hu' v hv eq
  obtain ⟨x, hx, rfl⟩ := hT hu'
  obtain ⟨z, hz, rfl⟩ := hT hv
  exact congrArg f (he x ⟨hx, hu'⟩ z ⟨hz, hv⟩ (reflect x y z eq))

/-- The admissible fibre over a base point can depend on the point. -/
theorem fibres (dbl : Function.Injective (fun a : G => a + a)) {S : Set G} (hs : Reducible S) (F : G → Set H)
    (hf : ∀ a ∈ S, Reducible (F a)) :
    Reducible {w : G × H | w.1 ∈ S ∧ w.2 ∈ F w.1} := by
  intro T hT hne
  have img : Prod.fst '' T ⊆ S := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hT hp).1
  obtain ⟨a, ha, he⟩ := hs _ img (hne.image _)
  let V : Set H := {b | (a, b) ∈ T}
  have hv : V.Nonempty := by
    obtain ⟨⟨x, b⟩, hm, eq⟩ := ha
    change x = a at eq
    subst x
    exact ⟨b, hm⟩
  obtain ⟨b, hb, hd⟩ := hf a (img ha) V (fun _ h' => (hT h').2) hv
  refine ⟨(a, b), hb, ?_⟩
  rintro ⟨x, u⟩ hxu ⟨z, v⟩ hzv eq
  have eq₁ : x + z = a + a := congrArg Prod.fst eq
  have eq₂ : u + v = b + b := congrArg Prod.snd eq
  have e := he x ⟨(x,u), hxu, rfl⟩ z ⟨(z,v), hzv, rfl⟩ eq₁
  subst z
  have ex : x = a := by
    exact dbl eq₁
  subst x
  exact congrArg (Prod.mk a) (hd u hxu v hzv eq₂)

/-- A shear of a product with an arbitrary function of the first coordinate. -/
def family (S : Set G) {A : Type*} (D : Set A) (f : G → A → H) : Set (G × H) :=
  (fun p : G × A => (p.1, f p.1 p.2)) '' (S ×ˢ D)

theorem family_red {A : Type*} {S : Set G} {D : Set A}
    (dbl : Function.Injective (fun a : G => a + a)) (hs : Reducible S)
    (f : G → A → H) (hf : ∀ a ∈ S, Reducible (f a '' D)) :
    Reducible (family S D f) := by
  have eq : family S D f = {w : G × H | w.1 ∈ S ∧ w.2 ∈ f w.1 '' D} := by
    ext p
    constructor
    · rintro ⟨⟨a,b⟩, h, rfl⟩
      exact ⟨h.1, b, h.2, rfl⟩
    · rintro ⟨ha, b, hb, e⟩
      exact ⟨(p.1,b), ⟨ha,hb⟩, Prod.ext rfl e⟩
  rw [eq]
  exact fibres dbl hs (fun a => f a '' D) hf

omit [AddCommGroup G] [AddCommGroup H] in
theorem family_card {A : Type*} (S : Set G) (D : Set A)
    (f : G → A → H) (hi : ∀ a, Function.Injective (f a)) :
    (family S D f).ncard = S.ncard * D.ncard := by
  have h : Function.Injective (fun p : G × A => (p.1, f p.1 p.2)) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    have e₁ : a = c := congrArg Prod.fst e
    subst c
    exact Prod.ext rfl (hi a (congrArg Prod.snd e))
  rw [family, Set.ncard_image_of_injective _ h, Set.ncard_prod]

private theorem sub_right_cancel {x y t : G} (h : x - t = y - t) : x = y := by
  rw [sub_eq_add_neg, sub_eq_add_neg] at h
  exact add_right_cancel h

theorem translate {S : Set G} (h : Reducible S) (t : G) :
    Reducible ((fun x => x - t) '' S) := by
  apply h.image
  intro x y z e
  rw [sub_add_sub_comm, sub_add_sub_comm] at e
  exact sub_right_cancel e

/-- Normalization at a removable point.  For the empty set the condition is vacuous. -/
theorem normalize_set [Nontrivial G]
    (dbl : Function.Injective (fun a : G => a + a)) {S : Set G} (h : Reducible S) :
    ∃ D : Set G, Reducible D ∧ D.ncard = S.ncard ∧
      (∀ x ∈ D, ∀ z ∈ D, x + z = 0 → x = 0) ∧ ∃ t, t ∉ D := by
  obtain ⟨b, he⟩ : ∃ b : G, ∀ x ∈ S, ∀ z ∈ S, x + z = b + b → x = z := by
    by_cases hs : S.Nonempty
    · obtain ⟨b, _, he⟩ := h S (fun _ hx => hx) hs
      exact ⟨b, he⟩
    · exact ⟨0, fun x hx => (hs ⟨x, hx⟩).elim⟩
  let D := (fun x : G => x - b) '' S
  have hd : ∀ x ∈ D, ∀ z ∈ D, x + z = 0 → x = 0 := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨z,hz,rfl⟩ e
    rw [sub_add_sub_comm, sub_eq_zero] at e
    have eq := he x hx z hz e
    subst z
    exact sub_eq_zero.mpr (dbl e)
  refine ⟨D, translate h b, Set.ncard_image_of_injective _ (fun _ _ => sub_right_cancel),
    hd, ?_⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : G)
  by_cases hmem : x ∈ D
  · exact ⟨-x, fun hneg => hx (hd x hmem (-x) hneg (add_neg_cancel x))⟩
  · exact ⟨x,hmem⟩

/-- The two square families have no opposite pair. -/
theorem opposite_squares (dbl : Function.Injective (fun a : G => a + a))
    {D : Set G} (hr : Reducible D)
    (h0 : ∀ x ∈ D, ∀ z ∈ D, x + z = 0 → x = 0) {t : G} (ht : t ∉ D) :
    ∃ P Q : G × G → G × G, Function.Injective P ∧ Function.Injective Q ∧
      Reducible (P '' (D ×ˢ D)) ∧ Reducible (Q '' (D ×ˢ D)) ∧
      ∀ u ∈ D ×ˢ D, ∀ v ∈ D ×ˢ D, P u + Q v ≠ 0 := by
  classical
  let f := fun b : G => if b = 0 then t else 0
  let g := fun b : G => if b = 0 then 0 else t
  let P := fun u : G × G => (u.1,u.2 - f u.1)
  let Q := fun u : G × G => (u.2 - g u.1,u.1)
  refine ⟨P,Q,?_,?_,?_,?_,?_⟩
  · rintro ⟨b,a⟩ ⟨d,c⟩ e
    have eq : b = d := congrArg Prod.fst e
    subst d
    have h : a - f b = c - f b := congrArg Prod.snd e
    exact Prod.ext rfl (sub_right_cancel h)
  · rintro ⟨b,a⟩ ⟨d,c⟩ e
    have eq : b = d := congrArg Prod.snd e
    subst d
    have h : a - g b = c - g b := congrArg Prod.fst e
    exact Prod.ext rfl (sub_right_cancel h)
  · exact family_red (D := D) dbl hr (fun b a => a - f b)
      (fun b _ => translate hr (f b))
  · have h := family_red (D := D) dbl hr (fun b a => a - g b)
      (fun b _ => translate hr (g b))
    have he : Q '' (D ×ˢ D) = Prod.swap '' family D D (fun b a => a - g b) := by
      rw [family, Set.image_image]
      rfl
    rw [he]
    apply h.image
    intro x y z e
    exact Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  · rintro ⟨b,a⟩ huv ⟨d,c⟩ hvu e
    have h₁ : b + (c - g d) = 0 := congrArg Prod.fst e
    have h₂ : (a - f b) + d = 0 := congrArg Prod.snd e
    have hb : b ∈ D := huv.1
    have ha : a ∈ D := huv.2
    have hd : d ∈ D := hvu.1
    have hc : c ∈ D := hvu.2
    by_cases hdz : d = 0
    · subst d
      simp only [g, ite_true, sub_zero] at h₁
      have eb := h0 b hb c hc h₁
      subst b
      simp only [f, ite_true, add_zero, sub_eq_zero] at h₂
      exact ht (h₂ ▸ ha)
    · have hbz : b ≠ 0 := by
        intro h
        subst b
        simp only [g, ite_eq_right hdz, zero_add, sub_eq_zero] at h₁
        exact ht (h₁ ▸ hc)
      simp only [f, ite_eq_right hbz, sub_zero] at h₂
      exact hdz (h0 d hd a ha ((add_comm d a).trans h₂))

theorem insert_extreme {S : Set G} (hs : Reducible S) (p : G)
    (he : ∀ x ∈ S, ∀ z ∈ S, x + z ≠ p + p) : Reducible (insert p S) := by
  intro T hT hne
  by_cases hp : p ∈ T
  · refine ⟨p,hp,?_⟩
    intro x hx z hz e
    rcases Set.mem_insert_iff.mp (hT hx) with rfl | hx'
    · exact (add_left_cancel e).symm
    rcases Set.mem_insert_iff.mp (hT hz) with rfl | hz'
    · exact add_right_cancel e
    exact (he x hx' z hz' e).elim
  · apply hs T _ hne
    intro x hx
    exact (Set.mem_insert_iff.mp (hT hx)).resolve_left (fun h => hp (h ▸ hx))

/-- Lift opposite-free fibres along reflection pairs and insert their common missing centre. -/
theorem strict_cube [Fintype G] [Nontrivial G]
    (dbl : Function.Injective (fun x : G => x + x)) {S : Set G} (hr : Reducible S) :
    ∃ B : Set (G × G × G), Reducible B ∧ B.ncard = S.ncard ^ 3 + 1 := by
  classical
  obtain ⟨D, hD, hc, h0, t, ht⟩ := normalize_set dbl hr
  obtain ⟨P, Q, ip, iq, rp, rq, sep⟩ := opposite_squares dbl hD h0 ht
  let e := Fintype.equivFin G
  let F := fun x : G => if e x < e (t + t - x) then P else Q
  let B := family D (D ×ˢ D) F
  have hi : ∀ x, Function.Injective (F x) := by
    intro x
    unfold F
    split
    · exact ip
    · exact iq
  have hb : Reducible B := by
    apply family_red dbl hD F
    intro x _
    unfold F
    split
    · exact rp
    · exact rq
  let p : G × G × G := (t,0,0)
  have hp : p ∉ B := by
    rintro ⟨⟨x,u⟩, h, he⟩
    have eq : x = t := congrArg Prod.fst he
    exact ht (eq ▸ (show x ∈ D from h.1))
  refine ⟨insert p B, insert_extreme hb p ?_, ?_⟩
  · rintro _ ⟨⟨x,u⟩, hxu, rfl⟩ _ ⟨⟨z,v⟩, hzv, rfl⟩ eq
    have h₁ : x + z = t + t := congrArg Prod.fst eq
    have h₂ : F x u + F z v = (0 : G × G) + 0 := congrArg Prod.snd eq
    have ne : e x ≠ e z := by
      intro he
      have exz := e.injective he
      subst z
      exact ht ((show x = t from dbl h₁) ▸ (show x ∈ D from hxu.1))
    have ax : t + t - x = z := by rw [← h₁, add_sub_cancel_left]
    have az : t + t - z = x := by rw [← h₁, add_sub_cancel_right]
    simp only [F, ax, az, add_zero] at h₂
    rcases lt_or_gt_of_ne ne with h | h
    · rw [ite_eq_left h, ite_eq_right (not_lt_of_ge h.le)] at h₂
      exact sep u hxu.2 v hzv.2 h₂
    · rw [ite_eq_right (not_lt_of_ge h.le), ite_eq_left h, add_comm] at h₂
      exact sep v hzv.2 u hxu.2 h₂
  · rw [Set.ncard_insert_of_notMem hp, family_card D (D ×ˢ D) F hi,
      Set.ncard_prod, hc]
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]

#print axioms strict_cube

end StrictProduct
