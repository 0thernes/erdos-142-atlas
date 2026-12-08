-- SPDX-License-Identifier: Apache-2.0
import MultiSpeciesTheory

/-!
# MultiSpeciesShardGHi4 — Sharded 3-Species Bernstein Slice (`G` Hi `[352, 440]`)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MultiSpeciesReducibleTower

open TiltedReducibleTower MultiSpeciesCertData

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem specMS_G_hi_shard_4 :
    checkPairs (checkCoupledHiSubcell specMS_G_in specMS_G_out (buildPref specMS_G_in) msLamLoP msLamQ msLamHiP msLamQ)
      ((specMS_G_in.ptsHi.drop 352).take 89) = true := by
  decide

end MultiSpeciesReducibleTower
