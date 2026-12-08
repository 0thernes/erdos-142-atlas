-- SPDX-License-Identifier: Apache-2.0
import MultiSpeciesTheory

/-!
# MultiSpeciesShardFHi1 — Sharded 3-Species Bernstein Slice (`F` Hi `[104, 208]`)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MultiSpeciesReducibleTower

open TiltedReducibleTower MultiSpeciesCertData

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem specMS_F_hi_shard_1 :
    checkPairs (checkCoupledHiSubcell specMS_F_in specMS_F_out (buildPref specMS_F_in) msLamLoP msLamQ msLamHiP msLamQ)
      ((specMS_F_in.ptsHi.drop 104).take 105) = true := by
  decide

end MultiSpeciesReducibleTower
