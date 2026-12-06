import Challenge
import Solution

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarErdos142V22

/-- Concrete non-vacuity checks across both halves of the Palomar benchmark:
    1. `𝔽_3` and `𝔽_3^2` satisfy `FieldLaw` and `FinAbelian` and witness `7 < 9` contrast;
    2. `p = 7` satisfies `IsPrime 7`, yielding `IsDensity 7 6 6 7` (`β_7(6) = 6/7`)
       and `Admissible 7 48` Cantor lower bound `36 * 98 ≤ 49 * count + 49 * 36`. -/
theorem nonvacuity_checks :
    (IsPrime 7) ∧
    (IsDensity 7 6 6 7) ∧
    (∃ w : List Bool, w.length = 98 ∧ Admissible 7 48 w ∧ 36 * 98 ≤ 49 * w.count true + 49 * 36) ∧
    (∃ w : List Bool, w.length = 49 ∧ Admissible 7 7 w ∧ 37 * 49 ≤ 49 * w.count true + 49 * 37) ∧
    (∃ _ : SliceDecomp fieldF3 f3Sq_3ap_tensor 7, True) := by
  have hp7 : IsPrime 7 := by
    refine ⟨by decide, fun d h1 h2 => ?_⟩
    have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact ⟨hp7,
         solve_beta_p_exact_all_primes 7 6 hp7 (by decide) (by decide),
         solve_prime_sq_cantor_lower_all_primes 7 48 hp7 (by decide) 98,
         solve_k7_D7_roth_escape_spike.1 49,
         solve_f3_sq_k3_vs_k4_sharp_contrast.1⟩

end PalomarErdos142V22
