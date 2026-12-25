import Std
namespace OddCyclicModulus

theorem intersection_bound (a q g u i : Nat)
    (hcard : u + i = 2*a) (hu : u ≤ q) (hi : i ≤ g) :
    2*a ≤ q+g := by omega

theorem odd_half_threshold (a q g m : Nat)
    (h : q+g = 2*m) (ha : 2*a ≤ q+g) : a ≤ m := by omega

theorem no_wrap (m x y z : Nat)
    (hx : x ≤ m) (hy : y ≤ m) (hz : z ≤ m)
    (hmod : (x+z) % (2*m+1) = (2*y) % (2*m+1)) :
    x+z = 2*y := by
  have hh1 : x+z < 2*m+1 := by omega
  have hh2 : 2*y < 2*m+1 := by omega
  rw [Nat.mod_eq_of_lt hh1, Nat.mod_eq_of_lt hh2] at hmod
  exact hmod

theorem five_cycle_balance (a b d e f : Int) :
    (f+e-2*a) + (a+d-2*b) + (b+e-2*d) +
    (a+f-2*e) + (d+b-2*f) = 0 := by omega

theorem five_cycle_impossible (a b d e f : Int)
    (h1 : 0 ≤ f+e-2*a) (h2 : 0 < a+d-2*b)
    (h3 : 0 < b+e-2*d) (h4 : 0 ≤ a+f-2*e)
    (h5 : 0 < d+b-2*f) : False := by omega

#print axioms intersection_bound
#print axioms odd_half_threshold
#print axioms no_wrap
#print axioms five_cycle_balance
#print axioms five_cycle_impossible
end OddCyclicModulus
