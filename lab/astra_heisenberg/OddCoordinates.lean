import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Right multiplication and the affine change of coordinates for finite Heisenberg groups.
The statements apply over any commutative ring in which a chosen h satisfies 2*h = 1. -/
namespace AtlasHeisenberg
variable {R : Type*} [CommRing R]

def mul (a g : R × R × R) : R × R × R :=
  (a.1 + g.1, a.2.1 + g.2.1, a.2.2 + g.2.2 + a.1 * g.2.1)

def atTime (x y z u v w h t : R) : R × R × R :=
  (x + t*u, y + t*v, z + t*(w + x*v) + h*t*(t-1)*u*v)

def rectify (h : R) (a : R × R × R) : R × R × R :=
  (a.1, a.2.1, a.2.2 - h*a.1*a.2.1)

theorem start (x y z u v w h : R) : atTime x y z u v w h 0 = (x,y,z) := by
  simp [atTime]

theorem advance (x y z u v w h t : R) (hh : 2*h = 1) :
    atTime x y z u v w h (t+1) = mul (atTime x y z u v w h t) (u,v,w) := by
  unfold atTime mul
  simp only [Prod.mk.injEq]
  refine ⟨by ring, by ring, ?_⟩
  linear_combination t*u*v*hh

theorem line (x y z u v w h t : R) (hh : 2*h = 1) :
    rectify h (atTime x y z u v w h t) =
    (x+t*u,y+t*v,z-h*x*y+t*(w-h*u*v+h*(x*v-y*u))) := by
  unfold rectify atTime
  simp only [Prod.mk.injEq, true_and]
  linear_combination -t*x*v*hh

theorem undo (h x y z : R) : rectify (-h) (rectify h (x,y,z)) = (x,y,z) := by
  unfold rectify
  simp only [Prod.mk.injEq, true_and]
  ring

theorem choose_vertical_step (h x y u v s : R) :
    (s + h*u*v - h*(x*v-y*u)) - h*u*v + h*(x*v-y*u) = s := by ring

def walk (a g : R × R × R) : Nat → R × R × R
  | 0 => a
  | n+1 => mul (walk a g n) g

theorem walk_eq_atTime (x y z u v w h : R) (hh : 2*h = 1) (n : Nat) :
    walk (x,y,z) (u,v,w) n = atTime x y z u v w h (n : R) := by
  induction n with
  | zero => simpa [walk] using (start x y z u v w h).symm
  | succ n ih =>
    simp only [walk, ih, Nat.cast_succ]
    exact (advance x y z u v w h (n : R) hh).symm

theorem right_progression_is_line (x y z u v w h : R) (hh : 2*h = 1) (n : Nat) :
    rectify h (walk (x,y,z) (u,v,w) n) =
    (x+(n:R)*u,y+(n:R)*v,z-h*x*y+(n:R)*(w-h*u*v+h*(x*v-y*u))) := by
  rw [walk_eq_atTime x y z u v w h hh n]
  exact line x y z u v w h (n:R) hh

#print axioms walk_eq_atTime
#print axioms right_progression_is_line
#print axioms start
#print axioms advance
#print axioms line
#print axioms undo
#print axioms choose_vertical_step
end AtlasHeisenberg
