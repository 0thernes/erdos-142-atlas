-- SPDX-License-Identifier: Apache-2.0
import MultiSpeciesTheory

/-!
# MultiSpeciesShardBHi3 — Sharded 3-Species Bernstein Slice (`B` Hi `[279, 371]`)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MultiSpeciesReducibleTower

open TiltedReducibleTower MultiSpeciesCertData

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem specMS_B_hi_shard_3 :
    checkPairs (checkCoupledHiSubcell specMS_B specMS_B (buildPref specMS_B) msLamLoP msLamQ msLamHiP msLamQ)
      ((specMS_B.ptsHi.drop 279).take 93) = true := by
  decide

end MultiSpeciesReducibleTower
