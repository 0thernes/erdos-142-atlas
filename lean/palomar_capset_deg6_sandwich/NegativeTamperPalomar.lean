-- SPDX-License-Identifier: Apache-2.0
import Challenge

/-!
# NegativeTamperPalomar.lean — Live Adversarial Kernel-Rejection Control (MUST FAIL `rc != 0`)
NOT listed in `lakefile.toml` `defaultTargets`. Deliberately asserts the FALSE crossover `n = 21`
(`6 * 2756^21 < 3000^21`) to prove live rejection by the Lean 4.35.0 kernel.
-/

theorem tamper_false_exp_gap_n21 :
    6 * (2756 : Nat) ^ 21 < (3000 : Nat) ^ 21 := by
  decide
