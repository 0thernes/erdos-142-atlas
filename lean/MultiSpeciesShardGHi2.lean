-- SPDX-License-Identifier: Apache-2.0
import MultiSpeciesTheory

/-!
# MultiSpeciesShardGHi2 — Sharded 3-Species Bernstein Slice (`G` Hi `[176, 264]`)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MultiSpeciesReducibleTower

open TiltedReducibleTower MultiSpeciesCertData

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem specMS_G_hi_shard_2 :
    checkPairs (checkCoupledHiSubcell specMS_G_in specMS_G_out (buildPref specMS_G_in) msLamLoP msLamQ msLamHiP msLamQ)
      ((specMS_G_in.ptsHi.drop 176).take 89) = true := by
  decide

end MultiSpeciesReducibleTower
