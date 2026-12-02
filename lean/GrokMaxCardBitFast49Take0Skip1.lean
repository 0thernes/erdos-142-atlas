import GrokMaxCardBitFast49Eq

/-!
# Take-0-then-skip-1 branch of the `r 3 49` check (own compiler process).
-/

namespace GrokMaxCardBitFast49Take0Skip1

open MaxCardBitFast GrokMaxCardBitFast49Eq

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

theorem take0skip1 :
    noExtBit3 49 caps49 half49 mask49 2 47 8 16 availRest1 revInc0 = true := by
  decide

end GrokMaxCardBitFast49Take0Skip1
