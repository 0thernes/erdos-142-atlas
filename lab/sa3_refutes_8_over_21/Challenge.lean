import SA3Refutes8Over21

namespace SA3Challenge

open SA3Lower50_131

/-- Palomar Target 1: Unconditional all-integer degree-4 atom soundness of the `50/131` witness. -/
def TargetAllAtomsNonneg : Prop :=
  ∀ x0 x1 x2 x3 : Int,
    x0 ≠ x1 → x0 ≠ x2 → x0 ≠ x3 → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 →
    ∀ v ∈ atoms16 (triTag x0 x1 x2) (triTag x0 x1 x3) (triTag x0 x2 x3) (triTag x1 x2 x3),
      0 ≤ v

/-- Palomar Target 2: Exact 1-pair 3-AP obstruction ceiling `Φ(u, v; E) ≤ 30` over all `ℤ`. -/
def TargetPair3APObstruction : Prop :=
  ∀ u v a d : Int, u < v → 0 < d →
    u ≠ a → u ≠ a + d → u ≠ a + 2 * d →
    v ≠ a → v ≠ a + d → v ≠ a + 2 * d →
    triW (triTag u v a) + triW (triTag u v (a + d)) + triW (triTag u v (a + 2 * d)) ≤ 30

/-- Palomar Target 3: Exact polynomial specialization non-vanishing for 3D affine arrangements. -/
def TargetCramerSpecialization : Prop :=
  ∀ B c0 c1 c2 c3 : Int, 2 ≤ B →
    (-B < 2 * c0 ∧ 2 * c0 < B) →
    (-B < 2 * c1 ∧ 2 * c1 < B) →
    (-B < 2 * c2 ∧ 2 * c2 < B) →
    (-B < 2 * c3 ∧ 2 * c3 < B) →
    c0 + c1 * B + c2 * (B * B) + c3 * (B * B * B) = 0 →
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0

/-- Palomar Target 4: Strict refutation of `8/21` (`100/262 = 50/131 > 8/21`) with direct literal-interval feasibility. -/
def TargetLiteralRefutes8Over21 : Prop :=
  (W_a * 21 > 8 * W_unit) ∧
  checkIntervalLifts 8 = true

end SA3Challenge
