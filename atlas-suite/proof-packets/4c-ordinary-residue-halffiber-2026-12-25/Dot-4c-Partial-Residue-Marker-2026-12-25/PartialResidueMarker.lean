import Lean
set_option autoImplicit false
namespace PartialResidueMarker

theorem ccc_gate (B x y z c : Int) (_hB : 0 < B)
    (hxlo : B < 4*x) (hxhi : 4*x < 3*B)
    (hylo : B < 4*y) (hyhi : 4*y < 3*B)
    (hzlo : B < 4*z) (hzhi : 4*z < 3*B)
    (hc : x+z-2*y=B*c) (hc0 : -1 ≤ c) (hc1 : c ≤ 1) : c=0 := by
  have hcases : c = -1 ∨ c=0 ∨ c=1 := by omega
  rcases hcases with h | h | h <;> subst c <;> simp at hc <;> omega

theorem local_carry_bound (B x y z c : Int) (_hB : 0 < B)
    (hx : 0 ≤ x ∧ x < B) (hy : 0 ≤ y ∧ y < B)
    (hz : 0 ≤ z ∧ z < B) (hc : -1 ≤ c ∧ c ≤ 1) :
    -2*B < x+z-2*y+c ∧ x+z-2*y+c < 2*B := by omega

theorem residue_gate (B x y z c d : Int) (hB : B%2=0)
    (h : x+z-2*y+c=B*d) : (x+z+c)%2=0 := by
  have hmod := congrArg (fun t : Int => t%2) h
  simp [Int.mul_emod,hB] at hmod
  omega

theorem tail_unwrap (B x y z sx sy sz cx cy cz k : Int)
    (h1 : 2*(x+z-2*y)=2*B*k)
    (h2 : sx+sz-2*sy=2*k)
    (h3 : cx+cz-2*cy= -k) :
    (2*x-B*sx)+(2*z-B*sz)-2*(2*y-B*sy)=0 ∧
    (2*cx+sx)+(2*cz+sz)-2*(2*cy+sy)=0 := by grind

theorem carry_weight (p B dx c e : Int)
    (h : dx=B*e-c) : p*dx=(p*B)*e-p*c := by grind

theorem tail_marker_budget (x y z : Int) (hx : 0 ≤ x ∧ x ≤ 1)
    (hy : 0 ≤ y ∧ y ≤ 1) (hz : 0 ≤ z ∧ z ≤ 1)
    (h : y=1 → x=1 ∧ z=1) : 0 ≤ x+z-2*y := by omega

theorem norm_delta (x y z : Int) (h : x+z=2*y) :
    2*(x*x+z*z-2*y*y)=(x-z)*(x-z) := by grind

#print axioms ccc_gate
#print axioms local_carry_bound
#print axioms residue_gate
#print axioms tail_unwrap
#print axioms carry_weight
#print axioms tail_marker_budget
#print axioms norm_delta
end PartialResidueMarker
