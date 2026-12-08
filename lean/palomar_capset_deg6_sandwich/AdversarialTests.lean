-- SPDX-License-Identifier: Apache-2.0
import Solution

/-!
# Palomar Adversarial Boundary & Refutation Tests (`lean/palomar_capset_deg6_sandwich/AdversarialTests.lean`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
License: Apache-2.0
Toolchain: leanprover/lean4:v4.35.0
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarCapSetDeg6Sandwich

/-- Adversarial boundary & sharpness checks:
    1. Exponential crossover is SHARP at `n = 22`: `n = 21` FAILS `6 * 2756^21 < 3000^21`.
    2. `cap9_F33` is MAXIMAL in `F_3^3`: adding any point `x ∈ [0, 27) \ cap9_F33` creates an affine line!
    3. `yModK3 k` genuinely FAILS at non-coprime step `d = k` on `I = [], J = [1, 1 + k]`
       with exact negative slack `-3, -5, -15` at `k = 5, 7, 17`!
    4. Even `k = 6, 8` have exact determinant `+2` (NOT `+1`), demonstrating why the
       halving-to-unit-determinant law is specific to odd `k = 2m + 1`. -/
theorem adversarial_checks :
    (¬ (6 * (2756 : Nat) ^ 21 < (3000 : Nat) ^ 21)) ∧
    ((List.range 27).all (fun x => cap9_F33.contains x || HasAffineLine 3 (x :: cap9_F33)) = true) ∧
    ((4 : Int) * saAtom (yModK3 5) [] [1, 6] - sumR 5 (fun j => saAtomMulX (yModK3 5) [] [1, 6] (j * 5)) = -3) ∧
    ((6 : Int) * saAtom (yModK3 7) [] [1, 8] - sumR 7 (fun j => saAtomMulX (yModK3 7) [] [1, 8] (j * 7)) = -5) ∧
    ((16 : Int) * saAtom (yModK3 17) [] [1, 18] - sumR 17 (fun j => saAtomMulX (yModK3 17) [] [1, 18] (j * 17)) = -15) ∧
    (convNum2 6 * rookDen2 6 - convDen2 6 * rookNum2 6 = 2 ∧
     convNum2 8 * rookDen2 8 - convDen2 8 * rookNum2 8 = 2) := by
  decide

end PalomarCapSetDeg6Sandwich
