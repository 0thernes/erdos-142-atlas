import Solution

/-!
# Palomar Adversarial Boundary & Refutation Tests (`lean/palomar_v023_critical_duality/AdversarialTests.lean`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
License: Apache-2.0
Toolchain: leanprover/lean4:v4.35.0
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarV023CriticalDuality

/-- Adversarial boundary and falsifiability checks confirming every threshold is sharp:
    1. Critical-diagonal Rook polynomial DOES NOT degenerate: `R(7,2) < 212/261 < 13/16`.
    2. `yEqui7Prim` genuinely FAILS at `M = 21` (`-2 < 0`) and at `d = 7` (`-8 < 0`).
    3. Twin-completion rigidity FAILS when `(r + 1) ∤ (v - u)`: e.g. `r = 3, u = 0, v = 5` has `(5 - 0) % 4 = 1 ≠ 0`.
    4. Exponent gap `2(s - (r + 1)) + 2 ≤ s` FAILS at `r = 3, k = 3` (`s = 6 → 2*(6-3)+2 = 8 > 6`),
       explaining why the `r = k` wall (`L_3^+(H_3)`) is NOT crossed by the critical-diagonal argument! -/
theorem adversarial_checks :
    (186 * 261 < 212 * 229 ∧ 212 * 16 < 13 * 261) ∧
    ((6 : Int) * saAtom yEqui7Prim [] [7, 21] - sumR 7 (fun t => saAtomMulX yEqui7Prim [] [7, 21] t) < 0) ∧
    ((6 : Int) * saAtom yEqui7Prim [] [1, 3] - sumR 7 (fun t => saAtomMulX yEqui7Prim [] [1, 3] (7 * t)) < 0) ∧
    ((5 - 0) % (3 + 1) ≠ 0) ∧
    (¬ (2 * (6 - 3) + 2 ≤ 6)) := by
  decide

end PalomarV023CriticalDuality
