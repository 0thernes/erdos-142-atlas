import Challenge
import LasserreAllLevelBarrier
import CyclicSaturationSqrt

-- SPDX-License-Identifier: Apache-2.0
/-!
# Palomar Semantic Negative Controls (`palomar_frontier_chain`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Proves that tampered/invalid objects are strictly rejected by the literal challenge definitions.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarFrontierChain.Falsify

theorem tampered_4ap_indicator_rejected :
    ¬ LasserreAllLevelBarrier.FeasibleLt 4 2 4 1 (LasserreAllLevelBarrier.indMoment [0, 1, 2, 3]) := by
  apply LasserreAllLevelBarrier.tamper_k_ap_rejected [0, 1, 2, 3]
  · simp [LasserreAllLevelBarrier.IsStrictlySorted]
  · decide
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  · refine ⟨0, 1, by decide, fun i hi => ?_⟩
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide

theorem incomplete_cyclic_witness_rejected :
    ¬ CyclicSaturationSqrt.IsComplete3APFreeMod 3 [0] :=
  CyclicSaturationSqrt.neg_control_incomplete_rejected

end PalomarFrontierChain.Falsify
