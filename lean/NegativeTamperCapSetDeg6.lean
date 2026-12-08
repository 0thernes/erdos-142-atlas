-- SPDX-License-Identifier: Apache-2.0
import Lasserre3CapSetF33Exact
import SA2PrimeResonanceAllOddP

/-!
# NegativeTamperCapSetDeg6.lean — Live Adversarial Kernel-Rejection Control (MUST FAIL `rc != 0`)

NOT included in `lakefile.toml` `defaultTargets`. Deliberately asserts a false mathematical
statement (`cap9_F33` having length 10 instead of 9, violating `alpha_3(F_3^3) = 9`) to verify
that the Lean 4.35.0 kernel rejects tampered claims live with a non-zero exit code.
-/

theorem tamper_false_cap9_F33_len10 :
    Lasserre3CapSetF33Exact.cap9_F33.length = 10 := by
  decide
