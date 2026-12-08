-- SPDX-License-Identifier: Apache-2.0
import LasserreCriticalDiagonalAllR
import SharpIntervalSaturation

/-!
# NegativeTamperCD26.lean — Live Adversarial Kernel-Rejection Control (MUST FAIL `rc != 0`)

NOT included in `lakefile.toml` `defaultTargets`. Deliberately asserts a false mathematical
statement (`ag24` having 19 lines instead of 20) to verify that the Lean 4.35.0 kernel rejects
tampered claims live with a non-zero exit code.
-/

theorem tamper_false_ag24_line_count :
    ((LasserreCriticalDiagonalAllR.subsetsOfSize 16 4).filter
      (LasserreCriticalDiagonalAllR.isLineF4 2)).length = 19 := by
  decide
