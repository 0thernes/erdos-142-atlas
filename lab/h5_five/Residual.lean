-- SPDX-License-Identifier: Apache-2.0
import Sections
import Placement

/-!
Semantics of the residual constraints.  The two fixed masks are A and B.
A transversal t gives the index in each physical plane.  Its representation
and the family of plane lines are parameters, so the result also applies
to a subfamily.  The two fixed masks are assumed to meet all planar lines.
-/
namespace AG35Residual
open AG35Placement AG35Sections

abbrev Line := Nat → Prop
abbrev Transversal := F → Nat
def hit (p : Plane) (l : Line) := ∃ i, l i ∧ p i = true
def hi (m : F) : F := if m = 4 then 3 else 4
def other (m : F) : F := if m = 4 then 4 else 3

theorem shape : ∀ m : F,
    1 ≤ target m 2 ∧ 1 ≤ target m (other m) ∧ 16 ≤ target m (hi m) ∧
    target m 2 + target m (other m) + target m (hi m) = 36 := by decide +kernel

variable (A B : Plane) (x : F → Plane) (L : Line → Prop) (T : Transversal → Prop) (m : F)

def freeHit (t : Transversal) :=
  x 2 (t 2) = true ∨ x 3 (t 3) = true ∨ x 4 (t 4) = true

def planar (p : Plane) := ∀ l, L l → hit p l

def residual :=
  (planar L (x 2) ∧ planar L (x 3) ∧ planar L (x 4)) ∧
  (∀ t, T t → A (t 0) = false → B (t 1) = false → freeHit x t) ∧
  (∀ l, L l → omissionClauses (x (hi m)) l) ∧
  cap (x 2) (target m 2) ∧ cap (x (other m)) (target m (other m)) ∧
  cap (x (hi m)) (target m (hi m)) ∧ cap (holes (x (hi m))) 9

def geometric :=
  (planar L A ∧ planar L B ∧ planar L (x 2) ∧ planar L (x 3) ∧ planar L (x 4)) ∧
  (∀ t, T t → A (t 0) = true ∨ B (t 1) = true ∨ freeHit x t) ∧
  (∀ l, L l → twice (x (hi m)) l) ∧
  size (x 2) ≤ target m 2 ∧ size (x (other m)) ≤ target m (other m) ∧
  size (x (hi m)) ≤ target m (hi m) ∧ 16 ≤ size (x (hi m))

/-- Eliminating the auxiliary variables recovers precisely the stated
    residual geometric requirements. No total-size hypothesis is needed. -/
theorem residual_iff (ha : planar L A) (hb : planar L B)
    (hne : ∀ l, L l → ∃ i, l i) :
    residual A B x L T m ↔ geometric A B x L T m := by
  obtain ⟨h2, ho, hh, _⟩ := shape m
  unfold residual geometric
  rw [four_iff _ _ _ h2 ho (by omega : 1 ≤ target m (hi m))]
  constructor
  · rintro ⟨hp, ht, hd, hc⟩
    refine ⟨⟨ha, hb, hp⟩, ?_, fun l hl => (omit_iff (hne l hl) _).mp (hd l hl), hc⟩
    intro t hm
    cases hx : A (t 0) with
    | true => exact Or.inl rfl
    | false =>
      cases hy : B (t 1) with
      | true => exact Or.inr (Or.inl rfl)
      | false => exact Or.inr (Or.inr (ht t hm hx hy))
  · rintro ⟨⟨_, _, hp⟩, ht, hd, hc⟩
    refine ⟨hp, ?_, fun l hl => (omit_iff (hne l hl) _).mpr (hd l hl), hc⟩
    intro t hm hx hy
    simpa [hx, hy] using ht t hm

#print axioms shape
#print axioms residual_iff
end AG35Residual
