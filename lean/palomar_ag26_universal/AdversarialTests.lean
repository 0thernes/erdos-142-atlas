-- SPDX-License-Identifier: Apache-2.0
import Solution

/-!
# Palomar Adversarial & Negative Tamper Controls (`lean/palomar_ag26_universal/AdversarialTests.lean`)

Verifies that every sharpness boundary, witness break-point, and certificate tamper fails as claimed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarAG26Universal

theorem adv_all_ones_fails_k10_D1 :
    ¬ AvoidsKAP 10 1 (fun _ => true) := by
  intro h
  rcases h 0 1 (by decide) (by decide) with ⟨j, _, hf⟩
  cases hf

theorem adv_k10_period23_breaks_at_D4 :
    avoidsKAPModP 10 23 7331775 4 = false := by decide

theorem adv_k10_period30_breaks_at_D5 :
    avoidsKAPModP 10 30 535820799 5 = false := by decide

theorem adv_cert_tampers_rejected :
    CutoffUniversalCompositeLaws.checkCertTree 10 3 19 22 28 38 3 CutoffUniversalCompositeLaws.cert481K10D3 = false ∧
    CutoffUniversalCompositeLaws.checkCertTree 10 4 6 7 37 26 3 CutoffUniversalCompositeLaws.cert668K10D4 = false :=
  ⟨CutoffUniversalCompositeLaws.tamper_k10_D3_tighter_rejected,
   CutoffUniversalCompositeLaws.tamper_k10_D4_tighter_rejected⟩

theorem adv_interval_sharpness_m2_fails :
    ¬ AllKReducibleTowers.IsCenterReducible 2
      (fun x : AllKReducibleTowers.Torus 1 => AllKReducibleTowers.InUnit (x 0) ∧ x 0 < 3 / 4) :=
  AllKReducibleTowers.interval_gt_m_over_m1_not_reducible (by omega) (by grind) (by grind)

end PalomarAG26Universal
