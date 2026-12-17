import Std

namespace Geometry

/-- An integer arithmetic progression through five prescribed digit cells. -/
structure Row (q L U H V : Nat) where
  a : Nat
  b : Nat
  ha : a < q
  hb : b < q
  h : Nat → Nat
  lo : ∀ i : Nat, i ≤ 4 →
    q * (h i / 2) + (if h i % 2 = 0 then L else H) ≤ a + i*b
  hi : ∀ i : Nat, i ≤ 4 →
    a + i*b < q * (h i / 2) + (if h i % 2 = 0 then U else V)

/-- Constant first differences on the first five entries. -/
def Affine (f : Nat → Nat) : Prop :=
  ∀ i : Nat, i ≤ 2 → f i + f (i+2) = 2 * f (i+1)

end Geometry
