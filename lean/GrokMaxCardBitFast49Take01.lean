import GrokMaxCardBitFast49Eq

/-!
# Take-0-then-take-1 branch of the `r 3 49` check (own compiler process).
-/

namespace GrokMaxCardBitFast49Take01

open MaxCardBitFast GrokMaxCardBitFast49Eq

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

theorem take01 :
    noExtBit3 49 caps49 half49 mask49 2 47 7 15 availInc1 revInc1 = true := by
  decide

end GrokMaxCardBitFast49Take01
