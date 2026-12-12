-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

namespace R7

open scoped Classical Fin.CommRing

abbrev F := Fin 7
abbrev Pt := F × F

def Free (A : Pt → Prop) (p : Pt) : Prop :=
  ∀ x y, A x → A y → x + y = p + p → x = y

def Reducible (A : Pt → Prop) : Prop :=
  ∀ B : Pt → Prop, (∀ x, B x → A x) → (∃ x, B x) → ∃ p, B p ∧ Free B p

def det (v w : Pt) : F := v.1 * w.2 - v.2 * w.1

def linear (v w x : Pt) : Pt :=
  (v.1 * x.1 + w.1 * x.2, v.2 * x.1 + w.2 * x.2)

def affine (a v w x : Pt) : Pt := a + linear v w x

private theorem no_zero : ∀ x y : F, x ≠ 0 → x * y = 0 → y = 0 := by decide

private theorem cancel₇ {x y z : F} (hx : x ≠ 0) (h : x * y = x * z) : y = z := by
  apply sub_eq_zero.mp
  apply no_zero x _ hx
  rw [mul_sub, h, sub_self]

private theorem det_left (v w x : Pt) :
    det (linear v w x) w = det v w * x.1 := by
  unfold det linear
  dsimp
  ring

private theorem det_right (v w x : Pt) :
    det v (linear v w x) = det v w * x.2 := by
  unfold det linear
  dsimp
  ring

theorem affine_bijective (a v w : Pt) (h : det v w ≠ 0) :
    Function.Bijective (affine a v w) := by
  have hi : Function.Injective (affine a v w) := by
    intro x y he
    have hxy : linear v w x = linear v w y := add_left_cancel he
    apply Prod.ext
    · apply cancel₇ h
      rw [← det_left, ← det_left, hxy]
    · apply cancel₇ h
      rw [← det_right, ← det_right, hxy]
  exact ⟨hi, Finite.surjective_of_injective hi⟩

theorem affine_midpoint (a v w x y p : Pt) (h : x + y = p + p) :
    affine a v w x + affine a v w y = affine a v w p + affine a v w p := by
  have add (x y : Pt) : linear v w (x + y) = linear v w x + linear v w y := by
    apply Prod.ext <;> simp only [linear, Prod.fst_add, Prod.snd_add] <;> ring
  have he := congrArg (linear v w) h
  rw [add, add] at he
  unfold affine
  rw [add_add_add_comm a _ a _, he, add_add_add_comm a a]

private theorem origin (a v w : Pt) : affine a v w (0,0) = a := by
  simp [affine, linear, Prod.ext_iff]

private theorem first (a b w : Pt) : affine a (b - a) w (1,0) = b := by
  have hl : linear (b - a) w (1,0) = b - a := by simp [linear, Prod.ext_iff]
  rw [affine, hl, add_sub_cancel]

private theorem second (a c v : Pt) : affine a v (c - a) (0,1) = c := by
  have hl : linear v (c - a) (0,1) = c - a := by simp [linear, Prod.ext_iff]
  rw [affine, hl, add_sub_cancel]

/-- Choose a basis for the first two anchors. A noncollinear third anchor
can be the second basis point. In the collinear case use a perpendicular
direction, since minus one is not a square modulo seven. -/
theorem frame (a b c : Pt) (hba : b ≠ a) (hca : c ≠ a) (hcb : c ≠ b) :
    ∃ w p : Pt, det (b - a) w ≠ 0 ∧ affine a (b - a) w p = c ∧
      ((det (b - a) (c - a) ≠ 0 ∧ p = (0,1)) ∨
       (det (b - a) (c - a) = 0 ∧ ∃ t : F, t ≠ 0 ∧ t ≠ 1 ∧ p = (t,0))) := by
  by_cases hd : det (b - a) (c - a) = 0
  · let v := b - a
    let w : Pt := (-v.2, v.1)
    have hn : ∀ u : Pt, u ≠ (0,0) → det u (-u.2, u.1) ≠ 0 := by decide
    have hv : v ≠ (0,0) := fun he => hba (sub_eq_zero.mp he)
    have hw : det (b - a) w ≠ 0 := hn v hv
    obtain ⟨p, hp⟩ := (affine_bijective a (b - a) w hw).2 c
    have hlin : linear (b - a) w p = c - a := by
      rw [← hp, affine, add_sub_cancel_left]
    have hy : p.2 = 0 := by
      apply no_zero _ _ hw
      rw [← det_right, hlin, hd]
    have hp' : p = (p.1,0) := Prod.ext rfl hy
    refine ⟨w, p, hw, hp, Or.inr ⟨hd, p.1, ?_, ?_, hp'⟩⟩
    · intro h
      have h0 : p = (0,0) := Prod.ext h hy
      rw [h0, origin] at hp
      exact hca hp.symm
    · intro h
      have h1 : p = (1,0) := Prod.ext h hy
      rw [h1, first] at hp
      exact hcb hp.symm
  · exact ⟨c - a, (0,1), hd, second a c _, Or.inl ⟨hd, rfl⟩⟩


/-- A set of size at least twenty cannot be exhausted by fewer than twenty exclusions. -/
private theorem outside (A : Pt → Prop) (h : 20 ≤ (Finset.univ.filter A).card)
    (s : Finset Pt) (hs : s.card < 20) : ∃ x, A x ∧ x ∉ s := by
  by_contra hnone
  have hsub : Finset.univ.filter A ⊆ s := by
    intro x hx
    by_contra hx'
    exact hnone ⟨x, (Finset.mem_filter.mp hx).2, hx'⟩
  exact (Nat.not_le_of_lt hs) (h.trans (Finset.card_le_card hsub))

/-- Pull membership, the cardinality and the deletion property back along a
bijective affine map. The subset in the definition need not be a full suffix. -/
private theorem pullback (A : Pt → Prop) (hA : Reducible A) (a v w : Pt)
    (hd : det v w ≠ 0) :
    (Finset.univ.filter (fun x => A (affine a v w x))).card =
      (Finset.univ.filter A).card ∧ Reducible (fun x => A (affine a v w x)) := by
  have hf := affine_bijective a v w hd
  constructor
  · refine Finset.card_bij (fun x _ => affine a v w x) ?_ ?_ ?_
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
    · exact fun _ _ _ _ he => hf.1 he
    · intro y hy
      obtain ⟨x, rfl⟩ := hf.2 y
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩, rfl⟩
  · intro C hsub hn
    let D : Pt → Prop := fun t => ∃ x, C x ∧ affine a v w x = t
    have hm : ∀ t, D t → A t := by
      rintro _ ⟨x, hx, rfl⟩
      exact hsub x hx
    obtain ⟨z, hz⟩ := hn
    obtain ⟨_, ⟨p, hp, rfl⟩, hp'⟩ := hA D hm ⟨_, z, hz, rfl⟩
    refine ⟨p, hp, ?_⟩
    intro x y hx hy hxy
    exact hf.1 (hp' _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ (affine_midpoint a v w x y p hxy))

/-- Every putative counterexample has a normalized first deletion triple.
In each step only the preceding points are removed. -/
theorem normalize (A : Pt → Prop) (hA : Reducible A) (h : 20 ≤ (Finset.univ.filter A).card) :
    ∃ B : Pt → Prop, (Finset.univ.filter B).card = (Finset.univ.filter A).card ∧
      Reducible B ∧ B (0,0) ∧ B (1,0) ∧ Free B (0,0) ∧
      Free (fun x => B x ∧ x ≠ (0,0)) (1,0) ∧ ∃ p, B p ∧
      (p = (0,1) ∨ ∃ c : F, c ≠ 0 ∧ c ≠ 1 ∧ p = (c,0)) ∧
      Free (fun x => B x ∧ x ≠ (0,0) ∧ x ≠ (1,0)) p := by
  obtain ⟨x, hx, _⟩ := outside A h ∅ (by simp)
  obtain ⟨a, ha, fa⟩ := hA A (fun _ u => u) ⟨x, hx⟩
  obtain ⟨y, hy, hy'⟩ := outside A h {a} (by simp)
  have hya : y ≠ a := by simpa only [Finset.mem_singleton] using hy'
  obtain ⟨b, ⟨hb, hba⟩, fb⟩ := hA (fun t => A t ∧ t ≠ a)
    (fun _ u => u.1) ⟨y, hy, hya⟩
  have hsmall : ({a,b} : Finset Pt).card < 20 := by
    have hle := Finset.card_insert_le a ({b} : Finset Pt)
    rw [Finset.card_singleton] at hle
    omega
  obtain ⟨z, hz, hz'⟩ := outside A h {a,b} hsmall
  have hza : z ≠ a := fun he => hz' (Finset.mem_insert.mpr (Or.inl he))
  have hzb : z ≠ b := fun he => hz' (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr he)))
  obtain ⟨c, ⟨hc, hca, hcb⟩, fc⟩ := hA (fun t => A t ∧ t ≠ a ∧ t ≠ b)
    (fun _ u => u.1) ⟨z, hz, hza, hzb⟩
  obtain ⟨w, p, hd, hp, ht⟩ := frame a b c hba hca hcb
  let f := affine a (b - a) w
  have hf : Function.Injective f := (affine_bijective a (b - a) w hd).1
  have h0 : f (0,0) = a := origin a _ w
  have h1 : f (1,0) = b := first a b w
  have h2 : f p = c := hp
  have na (t : Pt) (u : t ≠ (0,0)) : f t ≠ a := fun he => u (hf (he.trans h0.symm))
  have nb (t : Pt) (u : t ≠ (1,0)) : f t ≠ b := fun he => u (hf (he.trans h1.symm))
  obtain ⟨heq, hred⟩ := pullback A hA a (b-a) w hd
  refine ⟨fun t => A (f t), heq, hred, (congrArg A h0).mpr ha, (congrArg A h1).mpr hb,
    ?_, ?_, p, (congrArg A h2).mpr hc, ht.imp (fun t => t.2) (fun t => t.2), ?_⟩
  · intro i j hi hj hij
    have hm : f i + f j = f (0,0) + f (0,0) := affine_midpoint a (b-a) w i j _ hij
    rw [h0] at hm
    exact hf (fa _ _ hi hj hm)
  · rintro i j ⟨hi, hi'⟩ ⟨hj, hj'⟩ hij
    have hm : f i + f j = f (1,0) + f (1,0) := affine_midpoint a (b-a) w i j _ hij
    rw [h1] at hm
    exact hf (fb _ _ ⟨hi, na i hi'⟩ ⟨hj, na j hj'⟩ hm)
  · rintro i j ⟨hi, hi', hi''⟩ ⟨hj, hj', hj''⟩ hij
    have hm : f i + f j = f p + f p := affine_midpoint a (b-a) w i j _ hij
    rw [h2] at hm
    exact hf (fc _ _ ⟨hi, na i hi', nb i hi''⟩ ⟨hj, na j hj', nb j hj''⟩ hm)

end R7

#print axioms R7.affine_bijective
#print axioms R7.affine_midpoint
#print axioms R7.frame
#print axioms R7.normalize
