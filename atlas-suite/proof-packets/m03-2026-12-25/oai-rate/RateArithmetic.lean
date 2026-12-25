import Init
import Std
namespace M03.OAIRate
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 10000

-- Exact integer certificates for log₂(3) between 19/12 and 8/5.
theorem three_pow12_gt_two_pow19 : 2^19 < 3^12 := by decide
theorem three_pow5_lt_two_pow8 : 3^5 < 2^8 := by decide
theorem three_pow1000_lo : 2^1584 < 3^1000 := by decide
theorem three_pow1000_hi : 3^1000 < 2^1585 := by decide

-- If t=a/b ≥ 19/12, η=1/(8t−1)=b/(8a−b) ≤ 3/35.
-- This is an exact arithmetic ceiling on the formula, not an upper bound on possible proof improvements.
theorem eta_ceiling (a b : Nat) (hb : 0 < b) (h : 19*b ≤ 12*a) :
    0 < 8*a-b ∧ 35*b ≤ 3*(8*a-b) := by omega

-- For t=log₂3 bracketed in [1584/1000,1585/1000],
-- the equivalent eta bracket is 1000/11680 ≤ eta ≤ 1000/11672.
theorem eta_three_bracket (a b : Nat) (hb : 0 < b)
    (hlo : 1584*b ≤ 1000*a) (hhi : 1000*a ≤ 1585*b) :
    0 < 8*a-b ∧ 1000*(8*a-b) ≤ 11680*b ∧
      11672*b ≤ 1000*(8*a-b) := by omega

-- Exact comparison of rational η values when K is a power of two.
theorem eta_pow2_mono (t u : Nat) (ht : 1 ≤ t) (htu : t ≤ u) :
    0 < 8*t-1 ∧ 8*t-1 ≤ 8*u-1 := by omega

#print axioms three_pow12_gt_two_pow19
#print axioms three_pow5_lt_two_pow8
#print axioms three_pow1000_lo
#print axioms three_pow1000_hi
#print axioms eta_ceiling
#print axioms eta_three_bracket
#print axioms eta_pow2_mono
end M03.OAIRate
