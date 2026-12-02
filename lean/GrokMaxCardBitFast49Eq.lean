import MaxCardBitFast

/-!
# One-layer unfolding of `noExtBit3` at the `r 3 49` root

No branch `decide`.  Used to split the 5.22 GiB monolithic kernel check into
independent take/skip slices that can each stay under the 5 GiB CI budget.
Does not edit `MaxCardBitFast.lean`.
-/

namespace GrokMaxCardBitFast49Eq

open MaxCardBitFast

def caps49 : Nat := 1567689145477656328953597017588351823922603692603592712946393257807347287491546946357174336
def half49 : Nat := 25
def mask49 : Nat := (1 <<< 25) - 1
def avail0 : Nat := (1 <<< 49) - 1
def availRest0 : Nat := avail0 ^^^ 1
def revInc0 : Nat := 1 <<< 48
-- Take-0, then branch on site 1.
def availRest1 : Nat := availRest0 ^^^ (1 <<< 1)
def forb1 : Nat := revInc0 >>> (49 - 1 - 2 * 1)
def availInc1 : Nat := availRest1 ^^^ (availRest1 &&& forb1)
def revInc1 : Nat := revInc0 ||| (1 <<< 47)

set_option maxHeartbeats 400000

private theorem need_ne_zero : 17 = 0 → False := by omega

private theorem need16_ne_zero : 16 = 0 → False := by omega

/-- After taking site 0, the remaining `noExtBit3` call splits on site 1. -/
theorem take0_eq_branches :
    noExtBit3 49 caps49 half49 mask49 1 48 8 16 availRest0 revInc0
    = (noExtBit3 49 caps49 half49 mask49 2 47 7 15 availInc1 revInc1 &&
       noExtBit3 49 caps49 half49 mask49 2 47 8 16 availRest1 revInc0) := by
  rw [noExtBit3.eq_3 49 caps49 half49 mask49 1 8 16 availRest0 revInc0 47 need16_ne_zero]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rw [ite_eq_right (by decide)]
  rfl

end GrokMaxCardBitFast49Eq
