-- SPDX-License-Identifier: Apache-2.0
import TiltedTowerTheory

/-!
# TiltedTowerShardLo2 — Sharded Low-Zone Bernstein Certificate Slice (`[198, 297]` of `tiltPtsLo`)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TiltedReducibleTower

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem specTilt_lo_shard_2 :
    checkPairs (checkLoSubcell specTilt (buildPref specTilt) 559323 1000000 559431 1000000)
      ((specTilt.ptsLo.drop 198).take 100) = true := by
  decide

end TiltedReducibleTower
