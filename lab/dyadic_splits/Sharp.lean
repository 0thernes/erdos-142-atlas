import Cuts

/-!
# Sharp constants in the two-cut estimate

The discount d records two units per six and one extra unit when the
remainder is four or five. It is superadditive, so n − d n is subadditive.
At scale four a pair of threes earns both units while each three earns zero.
-/
namespace Sharp

open Cuts

def discount (n : Nat) := n / 6 + (n+2) / 6
def witness (n : Nat) := n - discount n

theorem super (x y : Nat) : discount x + discount y ≤ discount (x+y) := by
  unfold discount
  omega

theorem mono : Mono witness := by
  intro x y h
  unfold witness discount
  omega

theorem sub : Sub witness := by
  intro x y
  have := super x y
  unfold witness
  omega

/-- The coefficient of the accumulated error cannot be reduced below two,
even with monotonicity and a zero current loss. -/
theorem sharp :
    witness 0 = 0 ∧ Mono witness ∧ Sub witness ∧
    3 ≤ 2^2 ∧ error witness 2 = 1 ∧ loss witness 2 = 0 ∧
    witness 3 + witness 3 = witness (3+3) + 2 * error witness 2 + loss witness 2 :=
  ⟨rfl, mono, sub, by decide, rfl, rfl, rfl⟩

/-- The coefficient of the current loss is also attained, independently. -/
theorem sharp_loss :
    2 ≤ 2^1 ∧ error witness 1 = 0 ∧ loss witness 1 = 1 ∧
    witness 2 + witness 2 = witness (2+2) + 2 * error witness 1 + loss witness 1 :=
  ⟨by decide, rfl, rfl, rfl⟩

#print axioms sharp
#print axioms sharp_loss

end Sharp
