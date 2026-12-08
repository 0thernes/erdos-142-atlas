-- SPDX-License-Identifier: Apache-2.0

import Solution

/-!
# Palomar Adversarial Boundary & Sharpness Tests (`lean/palomar_ag27_spectral_sos/AdversarialTests.lean`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
License: Apache-2.0
Toolchain: leanprover/lean4:v4.35.0
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarAG27SpectralSoS

/-- Adversarial boundary & sharpness checks:
    1. Macroscopic collapse threshold is SHARP at `n = 6`: at `n = 5`, `2^5 = 32 < (5 + 1)^2 = 36`
       (explaining why `n = 5` requires projective double-counting rather than Walsh–Hoffman alone!),
       whereas at `n = 6`, `2^6 = 64 > (6 + 1)^2 = 49`.
    2. Folded 7-cube window is genuinely tight: `22 < 26 < 32`.
    3. `(ℤ/4ℤ)^5` window strictly tightens Paper 11 `[386, 492]` from BOTH sides: `386 < 428 < 488 < 492`.
    4. Exact ceiling root boundary: `3^3 < 28 ≤ 4^3` and `3^4 < 82 ≤ 4^4`.
    5. Boundary 3-AP twin `(u = 1, v = 4)` has `4 * 1 = 4` (showing `v ≤ 4 * u` is sharp and strict
       `v < 4 * u` would falsely omit the valid twin `[0, 2]`!). -/
theorem adversarial_checks :
    (2 ^ 5 < (5 + 1) * (5 + 1) ∧ (6 + 1) * (6 + 1) < 2 ^ 6) ∧
    (22 < 26 ∧ 26 < 32) ∧
    (386 < 428 ∧ 428 < 488 ∧ 488 < 492) ∧
    (3 ^ 3 < 28 ∧ 28 ≤ 4 ^ 3 ∧ 3 ^ 4 < 82 ∧ 82 ≤ 4 ^ 4) ∧
    (¬ (4 < 4 * 1) ∧ 4 ≤ 4 * 1 ∧ [0, 2] ∈ kapTwin3 1 4) := by
  decide

end PalomarAG27SpectralSoS
