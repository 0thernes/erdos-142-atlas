import Solution

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarHigherLasserre

/-- Concrete non-vacuity checks: L_2^+(H_4(100)) >= 200/7 and L_3^+(H_6(100)) >= 200/7. -/
theorem nonvacuity_concrete :
    (∃ μ, FeasibleLasserre (HasKAP 4) 100 2 ((7 : Int) ^ 4) μ ∧ 7 * sumObjLasserre 100 μ = 200 * (7 : Int) ^ 4) ∧
    (∃ μ, FeasibleLasserre (HasKAP 6) 100 3 ((7 : Int) ^ 6) μ ∧ 7 * sumObjLasserre 100 μ = 200 * (7 : Int) ^ 6) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨μ, hf, _, hobj⟩ := solve_critical_two_sevenths 2 4 100 (by decide) (by decide)
    exact ⟨μ, hf, by simpa using hobj⟩
  · obtain ⟨μ, hf, _, hobj⟩ := solve_critical_two_sevenths 3 6 100 (by decide) (by decide)
    exact ⟨μ, hf, by simpa using hobj⟩

end PalomarHigherLasserre
