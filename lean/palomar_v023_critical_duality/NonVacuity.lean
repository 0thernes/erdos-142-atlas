import Solution

/-!
# Palomar Non-Vacuity & Statement-Fidelity Witnesses (`lean/palomar_v023_critical_duality/NonVacuity.lean`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
License: Apache-2.0
Toolchain: leanprover/lean4:v4.35.0
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarV023CriticalDuality

/-- Concrete non-vacuity checks proving every target predicate is inhabited by genuine,
    non-degenerate finite witnesses (zero vacuous hypotheses!). -/
theorem nonvacuity_checks :
    -- 1. Rook dual weights are strictly positive on concrete (r, k, i) instances (sub-diagonal, critical, super-critical):
    rookDualWeight 2 7 0 > 0 ∧ rookDualWeight 2 7 2 > 0 ∧
    rookDualWeight 4 5 0 > 0 ∧ rookDualWeight 4 5 4 > 0 ∧
    rookDualWeight 5 3 0 > 0 ∧ rookDualWeight 5 3 5 > 0 ∧
    -- 2. Concrete Twin-Completion instance (r = 3, u = 2, v = 14, d = 3, J = [5, 8, 11]):
    (insertSorted 2 [5, 8, 11] = [2, 5, 8, 11] ∧
     insertSorted 14 [5, 8, 11] = [5, 8, 11, 14] ∧
     HasKAP 4 (insertSorted 2 [5, 8, 11]) ∧
     HasKAP 4 (insertSorted 14 [5, 8, 11])) ∧
    -- 3. Concrete Equianharmonic mod-7 triple classification:
    (equiOrb7Prim 0 1 3 = 138 ∧ equiOrb7Prim 0 1 5 = 138 ∧
     equiOrb7Prim 0 1 2 = 136 ∧ equiOrb7Prim 0 1 7 = 137) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          ⟨rfl, rfl, ⟨2, 3, by decide, fun i hi => by
            match i, hi with
            | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide⟩,
           ⟨5, 3, by decide, fun i hi => by
            match i, hi with
            | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide⟩⟩,
          ⟨by decide, by decide, by decide, by decide⟩⟩

end PalomarV023CriticalDuality
