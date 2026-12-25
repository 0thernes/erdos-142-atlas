import Lean
namespace TorusBox
-- Cross-multiplied q=3 two visits of width (1-2a/b)/3 exceed 1/2.
theorem third_grid_trim (a b : Int)
    (h : 8*a<b) : 3*b < 4*(b-2*a) := by omega
-- Scalar bound: if 2mu-1>0 and all differences bounded by gap,
-- the finite step estimate cannot include that entire positive measure.
theorem absolute_half_budget (ambient occupied intersection : Int)
    (h : 2*occupied-ambient ≤ intersection) (hi : intersection=0) :
    2*occupied≤ambient := by omega
theorem transfer_deletion (kept bad removed : Nat)
    (h : 2*bad≤kept) (hr : removed≤bad) :
    kept≤2*(kept-removed) := by omega
#print axioms third_grid_trim
#print axioms absolute_half_budget
#print axioms transfer_deletion
end TorusBox
