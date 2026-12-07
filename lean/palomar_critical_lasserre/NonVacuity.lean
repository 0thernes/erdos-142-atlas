import Solution

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarCriticalLasserre

/-- Concrete non-vacuity checks:
    Degree-6 SoS on 4-APs (`L_3^+(H_4(100)) ≥ 100 / diagDenom 3`) and
    Degree-8 SoS on 5-APs (`L_4^+(H_5(100)) ≥ 100 / diagDenom 4`). -/
theorem nonvacuity_concrete :
    (∃ μ, FeasibleLasserre (HasKAP 4) 100 3 (2 * (diagDenom 3 - 1) * (diagDenom 3) ^ 6) μ ∧
      diagDenom 3 * sumObjLasserre 100 μ = 100 * (2 * (diagDenom 3 - 1) * (diagDenom 3) ^ 6)) ∧
    (∃ μ, FeasibleLasserre (HasKAP 5) 100 4 (2 * (diagDenom 4 - 1) * (diagDenom 4) ^ 8) μ ∧
      diagDenom 4 * sumObjLasserre 100 μ = 100 * (2 * (diagDenom 4 - 1) * (diagDenom 4) ^ 8)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨μ, hf, _, hobj⟩ := solve_lasserre3_H4 100
    exact ⟨μ, hf, hobj⟩
  · obtain ⟨μ, hf, _, hobj⟩ := solve_lasserre4_H5 100
    exact ⟨μ, hf, hobj⟩

end PalomarCriticalLasserre
