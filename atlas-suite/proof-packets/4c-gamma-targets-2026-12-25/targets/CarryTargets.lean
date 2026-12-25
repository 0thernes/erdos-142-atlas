import Init
import Std
namespace FourC.Targets
set_option autoImplicit false

def enc3 (b x y z : Int) : Int := x+b*y+b*b*z
def norm3 (x y z : Int) : Int := x*x+y*y+z*z

-- Infinite carry trap: B=2v-1, v>=2. Digits are permutations of 0,1,v.
theorem odd_base_ap (v : Int) :
    enc3 (2*v-1) 1 v 0 + enc3 (2*v-1) 0 v 1 =
      2*enc3 (2*v-1) v 0 1 := by
  unfold enc3
  grind

theorem equal_norm (v : Int) :
    norm3 1 v 0 = norm3 v 0 1 ∧ norm3 v 0 1 = norm3 0 v 1 := by
  unfold norm3
  grind

theorem digit_bounds (v : Int) (hv : 2 ≤ v) : 0 ≤ 0 ∧ 0 ≤ 1 ∧
    0 ≤ v ∧ 0 < 2*v-1 ∧ 1 < 2*v-1 ∧ v < 2*v-1 := by omega

theorem explicit_ap : enc3 3 1 2 0 = 7 ∧ enc3 3 2 0 1 = 11 ∧
    enc3 3 0 2 1 = 15 := by decide
theorem explicit_norm : norm3 1 2 0 = 5 ∧ norm3 2 0 1 = 5 ∧ norm3 0 2 1 = 5 := by decide

-- Distinct tag vectors are not collinear, as their second coordinates sum to 1 mod 3.
theorem odd_base_tag_obstruction (v : Nat) (hv : v % 3 = 2) :
    (v+0+v)%3 = 1 := by omega

-- If a tag map preserves midpoint equations on all consecutive triples,
-- its first differences are fixed (additive version in an arbitrary abelian group
-- represented here in coordinate integers modulo 3).
theorem tag_affine_step (x y z : Nat) (hx : x < 3) (hy : y < 3) (hz : z < 3)
    (h : (x+z)%3 = (2*y)%3) : z = (2*y + 3-x)%3 := by omega

-- Conditional rate comparison: κ=112^(1/6)>3/sqrt(2).
-- It does NOT assert an actual carry transfer.
theorem cap112_sub2_budget : 729 < 8 * 112 := by decide
theorem cap45_sub2_budget : 3^10 < 2^5 * 45^2 := by decide
theorem cap2218_sub2_budget : 9*1000^2 < 2*2218^2 := by decide

-- For binary coefficient C=u/v, normalized loss product must be < u^2/(4v^2).
-- A rational model budget aB = x/y is below target exactly by cross multiplication.
theorem budget_comparison (u v x y : Nat) (hv : 0<v) (hy : 0<y)
    (h : 4*v*v*x < u*u*y) : (2*v)*(2*v)*x < u*u*y := by
  have hh : (2*v)*(2*v) = 4*v*v := by grind
  rw [hh]
  exact h

#print axioms odd_base_ap
#print axioms equal_norm
#print axioms digit_bounds
#print axioms explicit_ap
#print axioms explicit_norm
#print axioms odd_base_tag_obstruction
#print axioms tag_affine_step
#print axioms cap112_sub2_budget
#print axioms cap45_sub2_budget
#print axioms cap2218_sub2_budget
#print axioms budget_comparison
end FourC.Targets
