import GrokMaxCardBitFast49Eq

/-!
# Skip-0 branch of the `r 3 49` `noExtBit3` check (own compiler process).
-/

namespace GrokMaxCardBitFast49Skip

open MaxCardBitFast GrokMaxCardBitFast49Eq

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

theorem skip0 :
    noExtBit3 49 caps49 half49 mask49 1 48 9 17 availRest0 0 = true := by
  decide

end GrokMaxCardBitFast49Skip
