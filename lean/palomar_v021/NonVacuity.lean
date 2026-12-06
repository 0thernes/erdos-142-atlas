import Solution

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarV021

/-- Concrete non-vacuity witnesses across all four flagship barriers (`N = 8, 31, 5`). -/
theorem nonvacuity_all :
    (∃ μ, FeasibleLasserrePos 3 3 8 ((1 + 3000000) ^ 6) μ) ∧
    (∃ μ, FeasibleLasserrePos 3 6 31 (31 ^ 6) μ ∧ 31 * sumObjLasserre 31 μ = 11 * 31 * ((31 ^ 6 : Nat) : Int)) ∧
    (∃ μ, FeasibleLasserrePos 3 5 5 (5 ^ 6) μ ∧ 5 * sumObjLasserre 5 μ = 5 * ((5 ^ 6 : Nat) : Int)) ∧
    (∃ μ, FeasibleLasserrePos 3 3 8 1 μ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := solve_L3_H3_Omega_N_TwoThirds 8
    have ht : ceilCubeRoot 8 = 2 := by decide
    rw [ht] at h
    exact ⟨h.2.2.2.choose, h.2.2.2.choose_spec.1⟩
  · exact solve_L3_H6_ElevenThirtyFirsts 31
  · exact solve_L3_H5_OneFifth 5
  · obtain ⟨μ, hf, _⟩ := solve_Integral_Soundness 3 3 8 [0, 1, 3, 4] (by decide)
    exact ⟨μ, hf⟩

end PalomarV021
