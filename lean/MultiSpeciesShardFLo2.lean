-- SPDX-License-Identifier: Apache-2.0
import MultiSpeciesTheory

/-!
# MultiSpeciesShardFLo2 — Sharded 3-Species Bernstein Slice (`F` Lo `[160, 240]`)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MultiSpeciesReducibleTower

open TiltedReducibleTower MultiSpeciesCertData

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem specMS_F_lo_shard_2 :
    checkPairs (checkCoupledLoSubcell specMS_F_in specMS_F_out (buildPref specMS_F_in) msLamLoP msLamQ msLamHiP msLamQ)
      ((specMS_F_in.ptsLo.drop 160).take 81) = true := by
  decide

end MultiSpeciesReducibleTower
