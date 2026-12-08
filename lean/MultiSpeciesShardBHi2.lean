-- SPDX-License-Identifier: Apache-2.0
import MultiSpeciesTheory

/-!
# MultiSpeciesShardBHi2 — Sharded 3-Species Bernstein Slice (`B` Hi `[186, 279]`)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MultiSpeciesReducibleTower

open TiltedReducibleTower MultiSpeciesCertData

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem specMS_B_hi_shard_2 :
    checkPairs (checkCoupledHiSubcell specMS_B specMS_B (buildPref specMS_B) msLamLoP msLamQ msLamHiP msLamQ)
      ((specMS_B.ptsHi.drop 186).take 94) = true := by
  decide

end MultiSpeciesReducibleTower
