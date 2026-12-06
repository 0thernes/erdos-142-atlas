-- SPDX-License-Identifier: Apache-2.0
import Solution

/-!
# Palomar Non-Vacuity Witnesses (`lean/palomar_tilted_unified/NonVacuity.lean`)

Explicitly instantiates every universally quantified hypothesis in `Challenge.lean` and `Solution.lean`
with concrete witnesses (concrete rational `w = 1/5 ∈ [0, 1/4]`, `w = 1/2 ∈ [1/4, 3/4]`,
concrete sets `word8_D1`, `word7_D6`, `word56`, concrete length `n = 56`) so zero theorems are vacuous.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarTiltedUnified

theorem nonvacuity_checks :
    (0 ≤ (1 / 5 : Rat) ∧ (1 / 5 : Rat) ≤ 1 / 4) ∧
    (1 / 4 ≤ (1 / 2 : Rat) ∧ (1 / 2 : Rat) ≤ 3 / 4) ∧
    countRange FrontierV022Cert.word8_D1 56 = 49 ∧
    countRange FrontierV022Cert.word7_D6 56 = 48 ∧
    countRange (FrontierV022Cert.word56 FrontierV022Cert.mask56_D7) 56 = 44 ∧
    countRange (FrontierV022Cert.word56 FrontierV022Cert.mask56_D89) 56 = 43 ∧
    countRange (FrontierV022Cert.word56 FrontierV022Cert.mask56_D10) 56 = 42 := by
  refine ⟨by grind, by grind, ?_, ?_, ?_, ?_, ?_⟩
  · rw [countRange_eq]; exact FrontierV022Cert.k8_D1_lower_witness.2.1 7
  · rw [countRange_eq]; exact FrontierV022Cert.k8_D2_to_D6_lower_witness.2.1 8
  · rw [countRange_eq]; exact FrontierV022Cert.k8_D7_witness_44_56.2 1
  · rw [countRange_eq]; exact FrontierV022Cert.k8_D8_D9_witness_43_56.2 1
  · rw [countRange_eq]; exact FrontierV022Cert.k8_D10_to_D13_witness_42_56.2 1

end PalomarTiltedUnified
