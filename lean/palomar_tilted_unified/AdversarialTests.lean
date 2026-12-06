-- SPDX-License-Identifier: Apache-2.0
import Solution

/-!
# Palomar Adversarial & Negative Sharpness Controls (`lean/palomar_tilted_unified/AdversarialTests.lean`)

Kernel-checked negative controls confirming non-vacuity and sharpness of ALL certificates:
  1. Tilted tower FAILS at false growth rate `0.560000` (`tilted_sharpness_control_fails_560000`);
  2. Elsholtz–Roth baseline FAILS at false growth rate `0.556000` (`er_sharpness_control_fails_556000`);
  3. Naive period-15 `13/15` candidate FAILS `k = 8, D = 2` via explicit step-2 8-AP (`k8_D2_refutes_naive_13_15`);
  4. Single-bit flips on ALL THREE period-56 `k = 8` witnesses FAIL (`k8_period56_tamper_controls`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarTiltedUnified

theorem adversarial_checks :
    TiltedReducibleTower.checkFullSpec TiltedReducibleTower.specTilt 560000 1000000 570000 1000000 = false ∧
    TiltedReducibleTower.checkFullSpec TiltedReducibleTower.specER 556000 1000000 570000 1000000 = false ∧
    (¬ AvoidsKAP 8 2 FrontierV022Cert.naiveWord15) ∧
    FrontierV022Cert.avoids8APMod56 (FrontierV022Cert.mask56_D7 + 1) 7 = false ∧
    FrontierV022Cert.avoids8APMod56 (FrontierV022Cert.mask56_D89 + 2) 9 = false ∧
    FrontierV022Cert.avoids8APMod56 (FrontierV022Cert.mask56_D10 + 32) 13 = false :=
  ⟨TiltedReducibleTower.tilted_sharpness_control_fails_560000,
   TiltedReducibleTower.er_sharpness_control_fails_556000,
   FrontierV022Cert.k8_D2_refutes_naive_13_15,
   FrontierV022Cert.k8_period56_tamper_controls.1,
   FrontierV022Cert.k8_period56_tamper_controls.2.1,
   FrontierV022Cert.k8_period56_tamper_controls.2.2⟩

end PalomarTiltedUnified
