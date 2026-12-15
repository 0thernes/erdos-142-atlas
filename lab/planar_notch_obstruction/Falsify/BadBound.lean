-- SPDX-License-Identifier: Apache-2.0
import PalomarSolution

-- NEGATIVE CONTROL: chainLen (1/8) (2^(-14)) = floor(10.24) = 10, NOT >= 11.
-- Must FAIL Lean 4 elaboration!
theorem bad_chain_len_bound :
    11 ≤ PlanarNotch.Palomar.chainLen (1 / 8) ((2 : ℝ) ^ (-(14 : ℤ))) := by
  unfold PlanarNotch.Palomar.chainLen
  apply Nat.le_floor
  norm_num
