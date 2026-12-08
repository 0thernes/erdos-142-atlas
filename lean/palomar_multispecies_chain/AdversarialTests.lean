-- SPDX-License-Identifier: Apache-2.0
import Challenge
import Solution

/-!
# Palomar Adversarial & Negative Sharpness Controls (`lean/palomar_multispecies_chain/AdversarialTests.lean`)

Verifies that false strengthenings and bit-flipped witness tampers are provably refuted:
  1. Naive period-8 `7/8` word fails at `k = 9, D = 2`;
  2. All 5 single-bit `0 → 1` witness tampers (`k = 9 D = 8, 9, 11, 12` and `k = 8 D = 10`) fail;
  3. All-ones constant indicator violates `AvoidsKAP 9 1` (`k9_D1_upper_unconditional` is sharp!).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarMultiSpeciesChain

theorem adv_refutes_k9_period8 :
    ¬ AvoidsKAP 9 2 (fun i => (i % 8) != 0) :=
  FrontierV023Cert.k9_D3_refutes_period8_7_8

theorem adv_five_witness_tampers_fail :
    ¬ FrontierV023Cert.AvoidsKAP 9 8 (FrontierV023Cert.wordModP 27 (FrontierV023Cert.mask27_k9_D78 + 2 ^ 2)) ∧
    ¬ FrontierV023Cert.AvoidsKAP 9 9 (FrontierV023Cert.wordModP 74 (FrontierV023Cert.mask74_k9_D9 + 2 ^ 0)) ∧
    ¬ FrontierV023Cert.AvoidsKAP 9 11 (FrontierV023Cert.wordModP 63 (FrontierV023Cert.mask63_k9_D1011 + 2 ^ 1)) ∧
    ¬ FrontierV023Cert.AvoidsKAP 9 12 (FrontierV023Cert.wordModP 13 (FrontierV023Cert.mask13_k9_D12 + 2 ^ 1)) ∧
    ¬ FrontierV023Cert.AvoidsKAP 8 10 (FrontierV023Cert.wordModP 56 (FrontierV023Cert.mask56_k8_D10 + 2 ^ 1)) :=
  FrontierV023Cert.v023_witness_tamper_controls

theorem adv_all_ones_fails_k9_D1 : ¬ AvoidsKAP 9 1 (fun _ => true) := by
  intro h; rcases h 0 1 (by decide) (by decide) with ⟨_, _, hf⟩; cases hf

theorem adv_prime_square_3_fails : ¬ AvoidsKAP 9 3 (fun i => decide (i % 9 ≠ 0)) :=
  FrontierV023Cert.prime_square_period_fails_at_p (by decide : 2 ≤ 3)

end PalomarMultiSpeciesChain
