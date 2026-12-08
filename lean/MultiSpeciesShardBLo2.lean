-- SPDX-License-Identifier: Apache-2.0
import MultiSpeciesTheory

/-!
# MultiSpeciesShardBLo2 — Sharded 3-Species Bernstein Slice (`B` Lo `[190, 285]`)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MultiSpeciesReducibleTower

open TiltedReducibleTower MultiSpeciesCertData

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem specMS_B_lo_shard_2 :
    checkPairs (checkCoupledLoSubcell specMS_B specMS_B (buildPref specMS_B) msLamLoP msLamQ msLamHiP msLamQ)
      ((specMS_B.ptsLo.drop 190).take 96) = true := by
  decide

end MultiSpeciesReducibleTower
