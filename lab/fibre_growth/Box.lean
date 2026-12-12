-- SPDX-License-Identifier: Apache-2.0
import StrictProduct
import Mathlib.Data.Fintype.Pi

/-! Explicit choices for a reducible set in a missing coordinate fibre. -/

namespace StrictProduct

variable {F : Type*} [AddCommGroup F] {a b : ℕ}

/-- A binary box has no midpoint with distinct endpoints, in any additive group. -/
theorem binary_box [Nontrivial F] (b : ℕ) :
    ∃ R : Set (Fin b → F), Reducible R ∧ R.ncard = 2 ^ b := by
  obtain ⟨u, hu⟩ := exists_ne (0 : F)
  let bit : Bool → F := fun v => if v then u else 0
  let f : (Fin b → Bool) → Fin b → F := fun v i => bit (v i)
  have inj : Function.Injective bit := by
    intro x y
    cases x <;> cases y <;> simp [bit, hu, Ne.symm hu]
  have fi : Function.Injective f := fun _ _ h => funext fun i => inj (congrFun h i)
  have mid (x y z : Bool) (e : bit x + bit z = bit y + bit y) : x = z := by
    cases x <;> cases y <;> cases z <;> simp_all only [bit, Bool.false_eq_true,
      ↓reduceIte, zero_add, add_zero, left_eq_add]
  refine ⟨f '' Set.univ, ?_, ?_⟩
  · intro T ht hn
    obtain ⟨y,hy⟩ := hn
    refine ⟨y,hy,?_⟩
    intro x hx z hz eq
    obtain ⟨X,_,rfl⟩ := ht hx
    obtain ⟨Y,_,rfl⟩ := ht hy
    obtain ⟨Z,_,rfl⟩ := ht hz
    exact congrArg f (funext fun i => mid (X i) (Y i) (Z i) (congrFun eq i))
  · rw [Set.ncard_image_of_injective _ fi, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- A projection smaller than the whole first block leaves space for any
reducible alphabet in the second block. -/
theorem projected_fibre [Fintype F] {D : Set ((Fin a → F) × (Fin b → F))}
    (hd : D.ncard < Fintype.card F ^ a)
    {R : Set (Fin b → F)} (hr : Reducible R) :
    ∃ (t : Fin a → F) (W : Set ((Fin a → F) × (Fin b → F))),
      (∀ x ∈ D, x.1 ≠ t) ∧ (∀ w ∈ W, w.1 = t) ∧ Reducible W ∧ W.ncard = R.ncard := by
  have miss : ∃ t : Fin a → F, t ∉ Prod.fst '' D := by
    by_contra hn
    have h : Prod.fst '' D = Set.univ := by
      apply Set.eq_univ_of_forall
      intro t
      exact Classical.byContradiction fun h => hn ⟨t,h⟩
    have hcard : (Prod.fst '' D).ncard ≤ D.ncard := Set.ncard_image_le
    rw [h, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun,
      Fintype.card_fin] at hcard
    exact hd.not_ge hcard
  obtain ⟨t,ht⟩ := miss
  refine ⟨t, Prod.mk t '' R, fun x hx e => ht ⟨x,hx,e⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨w,_,rfl⟩
    rfl
  · exact hr.image (Prod.mk t) (fun _ _ _ e => congrArg Prod.snd e)
  · exact Set.ncard_image_of_injective _ (fun _ _ e => congrArg Prod.snd e)

/-- A missing projection gives exponentially many sites in the free coordinates. -/
theorem binary_fibre [Fintype F] [Nontrivial F] {D : Set ((Fin a → F) × (Fin b → F))}
    (hd : D.ncard < Fintype.card F ^ a) :
    ∃ (t : Fin a → F) (W : Set ((Fin a → F) × (Fin b → F))),
      (∀ x ∈ D, x.1 ≠ t) ∧ (∀ w ∈ W, w.1 = t) ∧ Reducible W ∧ W.ncard = 2 ^ b := by
  obtain ⟨R,hr,eq⟩ := binary_box (F := F) b
  rw [← eq]
  exact projected_fibre hd hr

#print axioms binary_box
#print axioms projected_fibre
#print axioms binary_fibre
end StrictProduct
