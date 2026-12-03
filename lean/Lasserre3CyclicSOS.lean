import Lasserre3DualCerts
import Lasserre3PrimalZ13

set_option autoImplicit false

namespace Lasserre3CyclicSOS

/-- **HEADLINE THEOREM A.1 (Unconditional Strict Lasserre Hierarchy Separation `L_3^+ < L_2^+` on `Z_13`):**
    With ZERO symmetry assumptions, ZERO floats, ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`,
    and strictly standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]`:
      `α_3(Z_13) = 4 ≤ L_3^+(Z_13) ≤ 40001/10000 < 40859/10000 ≤ L_2^+(Z_13)`! -/
theorem strict_L3_lt_L2_separation_Z13 :
    (∀ A : Nat, is3APFreeMod 13 A → popcountP 13 A ≤ 4) ∧
    (∀ (D : Int) (μ : Nat → Int), CyclicLasserrePos 13 3 D μ →
      10000 * sumList (List.range 13) (fun x => μ (1 <<< x)) ≤ 40001 * D) ∧
    (∃ μ : Nat → Int, CyclicLasserrePos 13 2 10000 μ ∧
      sumList (List.range 13) (fun x => μ (1 <<< x)) = 40859) ∧
    (40001 < 40859) :=
  ⟨alpha3_Z13_le_4, l3_upper_Z13, l2_lower_Z13, by omega⟩

end Lasserre3CyclicSOS
