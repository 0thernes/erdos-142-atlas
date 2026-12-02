import GrokMaxCardBitFast49Eq
import GrokMaxCardBitFast49Take01
import GrokMaxCardBitFast49Take0Skip1

/-!
# Take-0 branch, assembled from the site-1 split (no heavy `decide` here).
-/

namespace GrokMaxCardBitFast49Take

open MaxCardBitFast GrokMaxCardBitFast49Eq

theorem take0 :
    noExtBit3 49 caps49 half49 mask49 1 48 8 16 availRest0 revInc0 = true := by
  rw [take0_eq_branches, Bool.and_eq_true]
  exact ⟨GrokMaxCardBitFast49Take01.take01, GrokMaxCardBitFast49Take0Skip1.take0skip1⟩

end GrokMaxCardBitFast49Take
