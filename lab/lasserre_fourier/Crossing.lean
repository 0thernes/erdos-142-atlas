-- SPDX-License-Identifier: Apache-2.0
import Std

/-! Crossing triples in the actual interval model.
The two row predicates can include the shared labels and need not be disjoint.
Outer coordinates a,c are interchangeable, while b is the midpoint. -/
set_option autoImplicit false
namespace Crossing

def Free (I : Nat → Prop) : Prop :=
  ∀ a b c, I a → I b → I c → a + c = 2 * b → a = c

/-- A genuine AP in a union of active rows has an exclusive point on each side. -/
theorem exclusive {I J : Nat → Prop} (hi : Free I) (hj : Free J)
    {a b c : Nat} (ha : I a ∨ J a) (hb : I b ∨ J b) (hc : I c ∨ J c)
    (he : a + c = 2 * b) (hne : a ≠ c) :
    ((I a ∧ ¬J a) ∨ (I b ∧ ¬J b) ∨ (I c ∧ ¬J c)) ∧
    ((J a ∧ ¬I a) ∨ (J b ∧ ¬I b) ∨ (J c ∧ ¬I c)) := by
  have one : ∀ U V : Nat → Prop, Free V → (U a ∨ V a) → (U b ∨ V b) → (U c ∨ V c) →
      ((U a ∧ ¬V a) ∨ (U b ∧ ¬V b) ∨ (U c ∧ ¬V c)) := by
    intro U V hv ua ub uc
    by_cases va : V a
    · by_cases vb : V b
      · by_cases vc : V c
        · exact False.elim (hne (hv a b c va vb vc he))
        · exact .inr (.inr ⟨uc.resolve_right vc, vc⟩)
      · exact .inr (.inl ⟨ub.resolve_right vb, vb⟩)
    · exact .inl ⟨ua.resolve_right va, va⟩
  exact ⟨one I J hj ha hb hc, one J I hi ha.symm hb.symm hc.symm⟩

inductive Slot where
  | anchor | left | right
  deriving DecidableEq

def count (k a b c : Slot) : Nat :=
  (if a = k then 1 else 0) + (if b = k then 1 else 0) + (if c = k then 1 else 0)

/-- The anchor slots are counted on neither tail. -/
theorem singleton (a b c : Slot) (hx : 0 < count .left a b c)
    (hy : 0 < count .right a b c) :
    count .left a b c = 1 ∨ count .right a b c = 1 := by
  revert hx hy
  cases a <;> cases b <;> cases c <;> decide

/-- An AP equation detected in slots cannot be a diagonal solution
if at least two labels differ, even when extra cross-row coincidences are allowed. -/
theorem interval_equation {a b c N q : Nat} (ha : a < N) (hb : b < N)
    (hc : c < N) (hq : 2*N < q) (hd : a ≠ b ∨ a ≠ c ∨ b ≠ c) :
    (a + c) % q = (2*b) % q ↔
    (a + c = 2*b ∧ ((a < b ∧ b < c) ∨ (c < b ∧ b < a))) := by
  rw [Nat.mod_eq_of_lt (show a + c < q by omega),
      Nat.mod_eq_of_lt (show 2*b < q by omega)]
  omega

#print axioms exclusive
#print axioms singleton
#print axioms interval_equation
end Crossing
