-- SPDX-License-Identifier: Apache-2.0
-- NEGATIVE CONTROL (MUST FAIL TO ELABORATE): Claims r 4 4 = 4, contradicted by r_lt_self_of_ge.
import PalomarSolution

open UniformDoublingK.Palomar

theorem false_r4_4_eq_4 : r 4 4 = 4 := by
  omega
