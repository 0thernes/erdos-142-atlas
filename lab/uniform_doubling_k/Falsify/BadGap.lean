-- SPDX-License-Identifier: Apache-2.0
-- NEGATIVE CONTROL (MUST FAIL TO ELABORATE): The N = 1 floor/ceil edge case Lean caught in sep_fcf.
import UniformDoublingK.DualCerts

open UniformDoublingK.DualCerts

theorem false_sep_fcf_N1 : fl 24 4 1 + cl 24 6 1 ≤ fl 24 12 1 := by
  decide
