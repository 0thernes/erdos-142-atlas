import Solution

namespace SA3NonVacuity

open SA3Lower50_131

/-- Non-vacuity witness 1: Realizable `(2, 3, 3)` 1-pair 3-AP attaining the sharp ceiling `Φ = 30`
    (`u = 0, v = 3, E = (-1, 4, 9)` → tags `3, 3, 2`, sum `9 + 9 + 12 = 30`). -/
theorem witness_sharp_phi_30 :
    triTag 0 3 (-1) = 3 ∧ triTag 0 3 4 = 3 ∧ triTag 0 3 9 = 2 ∧
    triW (triTag 0 3 (-1)) + triW (triTag 0 3 4) + triW (triTag 0 3 9) = 30 := by
  decide

/-- Non-vacuity witness 2: Concrete tight zero-slack degree-4 atom (`(0, 1, 2, 4)` has 3-AP face). -/
theorem witness_tight_atom_zero :
    0 ∈ atoms16 (triTag 0 1 2) (triTag 0 1 4) (triTag 0 2 4) (triTag 1 2 4) := by
  decide

end SA3NonVacuity
