-- SPDX-License-Identifier: Apache-2.0
import Solution

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarCapSetL3

/-- Concrete non-vacuity witnesses:
    1. `[0, 1, 2]` is an affine line in `F_3^2`; `[0, 1, 3]` is not.
    2. The maximal 4-cap `[0, 1, 3, 4]` in `F_3^2` is feasible with objective `4`.
    3. At `n = 28`, `mCap3 28 = 26916` gives a feasible Degree-6 SoS pseudo-distribution
       strictly exceeding `(3^28)^{2/3}`. -/
theorem nonvacuity_concrete :
    HasLineF3 2 [0, 1, 2] ∧
    ¬HasLineF3 2 [0, 1, 3] ∧
    (∃ μ, FeasibleLasserre (HasLineF3 2) 9 3 1 μ ∧ sumObjLasserre 9 μ = 4) ∧
    (∃ D μ, FeasibleLasserre (HasLineF3 28) (3 ^ 28) 3 D μ ∧
      (3 ^ 28 : Int) ^ 2 * D ^ 3 < (sumObjLasserre (3 ^ 28) μ) ^ 3) := by
  refine ⟨⟨0, 1, 2, by simp, by simp, by simp, by decide, by decide, by decide⟩, ?_, ?_, ?_⟩
  · rintro ⟨a, b, c, ha, hb, hc, hab, hbc, ht⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hc
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
      first | omega | (revert ht; decide)
  · obtain ⟨μ, hf, _, hobj⟩ := solve_integral_soundness 2 [0, 1, 3, 4] (by decide)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> decide)
      (by intro a b c ha hb hc hab hbc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hc
          rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
            rcases hc with rfl | rfl | rfl | rfl <;> first | omega | decide)
    exact ⟨μ, hf, hobj⟩
  · obtain ⟨D, μ, hf, _, hgt⟩ := solve_strictly_beats_two_thirds 28 (by decide)
    exact ⟨D, μ, hf, hgt⟩

end PalomarCapSetL3
