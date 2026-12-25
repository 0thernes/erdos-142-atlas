import Lean
set_option autoImplicit false
namespace PeriodicComposition

def val (B x y z : Int) : Int := x + B*y + B*B*z

theorem even_template (k a : Int) :
    val (2*k) (a+k+1) (a+1) a + val (2*k) (a+k+1) a (a+1) =
      2*val (2*k) (a+1) (a+k+1) a := by
  unfold val
  grind

theorem odd_template (k a : Int) :
    val (2*k+1) (a+1) (a+k+1) a + val (2*k+1) a (a+k+1) (a+1) =
      2*val (2*k+1) (a+k+1) a (a+1) := by
  unfold val
  grind

theorem even_digits (k a : Int) (_hk : 2 ≤ k) (ha : 0 ≤ a) (ht : a+k+1 < 2*k) :
    0 ≤ a ∧ a < a+1 ∧ a+1 < a+k+1 ∧ a+k+1 < 2*k := by omega

theorem odd_digits (k a : Int) (_hk : 1 ≤ k) (ha : 0 ≤ a) (ht : a+k+1 < 2*k+1) :
    0 ≤ a ∧ a < a+1 ∧ a+1 < a+k+1 ∧ a+k+1 < 2*k+1 := by omega

theorem binary_template : (3 : Nat)+9 = 2*6 := by decide

theorem common_prefix_suffix (x y z p s : Int) (h : x+z=2*y) :
    (p+s*x)+(p+s*z)=2*(p+s*y) := by grind

theorem mirror (x y z top : Int) (h : x+z=2*y) :
    (top-x)+(top-z)=2*(top-y) := by omega

theorem gap_bound (t u k : Nat) (h : 2*t+3*u ≤ k-1) (hk : 1 ≤ k) :
    3*(1+u) ≤ k+2 := by omega

theorem even_support (k s : Nat) (hk : 2 ≤ k) (h : 3*s ≤ 4*k+2) :
    5*s ≤ 8*k := by omega

theorem odd_support (k s : Nat) (hk : 2 ≤ k) (h : 3*s ≤ 4*k+5) :
    5*s ≤ 4*(2*k+1) := by
  by_cases hsmall : k = 2
  · omega
  · omega

#print axioms even_template
#print axioms odd_template
#print axioms even_digits
#print axioms odd_digits
#print axioms binary_template
#print axioms common_prefix_suffix
#print axioms mirror
#print axioms gap_bound
#print axioms even_support
#print axioms odd_support
end PeriodicComposition
