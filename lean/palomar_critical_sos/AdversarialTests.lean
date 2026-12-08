-- SPDX-License-Identifier: Apache-2.0
import Solution

/-!
# Palomar Adversarial & Negative Sharpness Controls (`lean/palomar_critical_sos/AdversarialTests.lean`)

Kernel-checked negative controls confirming sharpness and non-vacuity across all 4 links:
  1. Link 2: Adding element `2` to `witness_Z23_6 = 1563` creates a cyclic 3-AP `(0, 1, 2)` in `Z/23Z`;
  2. Link 3: Tightening `k = 11` numerator by 1 (`101919/114352 < 910/1021`) is rejected (`none`);
  3. Link 3: Dropping the first template from `k = 15` fails the trie identity check (`none`);
  4. Link 4: Adding `0` to `witnessInt49` (`{0, 1, 2}`) fails `is3APFreeList` (`false`);
  5. Link 4: At `N = 50`, `L_2` strictly exceeds `17` (`17095879565 > 17 * 10^9`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarCriticalSoS

theorem adversarial_checks :
    Lasserre3CyclicPhase.has3APModB 23 (1563 ||| (1 <<< 2)) = true ∧
    RookFolnerFast.checkAndCostPatternsFast SA2UnbrokenLadder15.primes_H11 101919 (-114352) SA2UnbrokenLadder15.patterns_H11 = none ∧
    RookFolnerFast.checkTemplatesMatchPatList 15 28 SA2UnbrokenLadder15.templates_H15.tail SA2UnbrokenLadder15.patterns_H15 = none ∧
    is3APFreeList (0 :: witnessInt49) = false ∧
    ¬ ((17095879565 : Int) < 17 * 1000000000) :=
  ⟨by decide,
   SA2UnbrokenLadder15.tamper_H11_tighter_rejected,
   SA2UnbrokenLadder15.tamper_H15_dropped_tpl_rejected,
   by decide,
   by decide⟩

end PalomarCriticalSoS
