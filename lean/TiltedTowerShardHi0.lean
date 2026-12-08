-- SPDX-License-Identifier: Apache-2.0
import TiltedTowerTheory

/-!
# TiltedTowerShardHi0 — Sharded High-Zone Bernstein Certificate Slice (`[0, 94]` of `tiltPtsHi`)
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TiltedReducibleTower

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem specTilt_hi_shard_0 :
    checkPairs (checkHiSubcell specTilt (buildPref specTilt) 559323 1000000 559431 1000000)
      ((specTilt.ptsHi.drop 0).take 95) = true := by
  decide

end TiltedReducibleTower
