import Lean
set_option autoImplicit false
namespace ZeroDefectRepair

theorem alteration_scaled (a b V H K : Nat)
    (hH : 2*H ≤ V*K) (hp : 3*a*a*K ≤ 2*b*b) :
    3*a*a*a*H + 2*a*b*b*V ≤ 3*a*b*b*V := by
  have h1 := Nat.mul_le_mul_left (3*a*a) hH
  have h2 := Nat.mul_le_mul_right V hp
  have h3 : 2*(3*a*a*H) ≤ 2*(b*b*V) := by
    calc
      2*(3*a*a*H) = (3*a*a)*(2*H) := by ac_rfl
      _ ≤ (3*a*a)*(V*K) := h1
      _ = (3*a*a*K)*V := by ac_rfl
      _ ≤ (2*b*b)*V := h2
      _ = 2*(b*b*V) := by ac_rfl
  have h4 : 3*a*a*H ≤ b*b*V := by omega
  have h5 := Nat.mul_le_mul_left a h4
  have h6 : 3*a*a*a*H ≤ a*b*b*V := by
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h5
  calc
    3*a*a*a*H + 2*a*b*b*V ≤ a*b*b*V + 2*a*b*b*V := Nat.add_le_add_right h6 _
    _ = 3*a*b*b*V := by
      have hq : 2*a*b*b*V = 2*(a*b*b*V) := by ac_rfl
      have hr : 3*a*b*b*V = 3*(a*b*b*V) := by ac_rfl
      rw [hq,hr]
      omega

theorem same_edge_quadratic (a b c x y z : Int) (h : x+z=2*y) :
    2*((a*x*x+b*x+c)+(a*z*z+b*z+c)-2*(a*y*y+b*y+c)) =
      a*(x-z)*(x-z) := by grind

theorem central_deviation (b e a c : Int) :
    (a*(b+e)+c)+(a*(b-e)+c)=2*(a*b+c) := by grind

theorem quadratic_three_roots (a b c x y z : Int)
    (ha : a≠0) (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (hx : a*x*x+b*x+c=0) (hy : a*y*y+b*y+c=0) (hz : a*z*z+b*z+c=0) : False := by
  have h1 : (x-y)*(a*(x+y)+b)=0 := by grind
  have h2 : (x-z)*(a*(x+z)+b)=0 := by grind
  have hu : a*(x+y)+b=0 := by
    rcases Int.mul_eq_zero.mp h1 with h | h
    · omega
    · exact h
  have hv : a*(x+z)+b=0 := by
    rcases Int.mul_eq_zero.mp h2 with h | h
    · omega
    · exact h
  have hw : a*(y-z)=0 := by grind
  rcases Int.mul_eq_zero.mp hw with h | h
  · exact ha h
  · omega

#print axioms alteration_scaled
#print axioms same_edge_quadratic
#print axioms central_deviation
#print axioms quadratic_three_roots
end ZeroDefectRepair
