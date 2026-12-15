-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Basic

namespace Strip

variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

def mix (x a b : K) := (1 - x) * a + x * b

theorem chord (x a b c d e : K) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (h₀ : c + e ≤ a) (h₁ : d + e ≤ b) :
    mix x c d + e ≤ mix x a b := by
  unfold mix
  nlinarith [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hx'),
    mul_le_mul_of_nonneg_left h₁ hx]

/-- A budget at shared boundary nodes may be larger than the budget of this cell. -/
theorem cell (x y L es et a b c d p q r s u v z : K)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (ha : L * a + (es + et) ≤ p) (hb : L * b + (es + et) ≤ q)
    (hc : L * c + (es + et) ≤ r) (hd : L * d + (es + et) ≤ s)
    (hu : mix x p q ≤ u + es) (hv : mix x r s ≤ v + es)
    (hz : mix y u v ≤ z + et) :
    L * mix y (mix x a b) (mix x c d) ≤ z := by
  have one := chord x p q (L*a) (L*b) (es+et) hx hx' ha hb
  have two := chord x r s (L*c) (L*d) (es+et) hx hx' hc hd
  have no₀ : mix x (L*a) (L*b) + et ≤ u := by linarith
  have no₁ : mix x (L*c) (L*d) + et ≤ v := by linarith
  have both := chord y u v _ _ et hy hy' no₀ no₁
  have eq : L * mix y (mix x a b) (mix x c d) =
      mix y (mix x (L*a) (L*b)) (mix x (L*c) (L*d)) := by
    unfold mix
    ring
  rw [eq]
  linarith

/-- Rational comparison of the reported minimum with two lower endpoints.
The minimum itself comes from an external enumeration. -/
theorem endpoint :
    580509644353653 * 9050714426910587097897238528000000 <
      5254027013112349881603836122518981 * 10^15 ∧
    679229575 * 10^15 < 580509644353653 * 1170057365 := by
  decide

end Strip

#print axioms Strip.cell
#print axioms Strip.endpoint
