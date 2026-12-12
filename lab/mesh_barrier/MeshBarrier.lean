import Std

/-!
# An obstruction to proving the five-fourths doubling bound by mesh inequalities

For a common denominator d > 0, F d x is 5d times the value of the
comparison profile at x/d. The comparison profile is not the extremal
function. The obstruction concerns homogeneous inequalities only.
-/

namespace MeshBarrier

def extra (d u : Nat) : Nat :=
  if 3*u ≤ d then 3*u else if 3*u ≤ 2*d then d else
  if u ≤ d then 3*u-d else 4*d-2*u

def F (d x : Nat) : Nat := 3*x + extra d (x % (2*d))

theorem bounds {d : Nat} (hd : 0 < d) (x : Nat) :
    3*x ≤ F d x ∧ F d x ≤ 6*x ∧ F d x ≤ 3*x + 2*d := by
  have := Nat.mod_le x (2*d)
  have := Nat.mod_lt x (show 0 < 2*d by omega)
  unfold F extra
  repeat' split
  all_goals omega

private theorem residue {d u : Nat} (h : u < 4*d) :
    u % (2*d) = if u < 2*d then u else u-2*d := by
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega)]
    exact Nat.mod_eq_of_lt (by omega)

private theorem localStep {d u : Nat} (h : u < 2*d) :
    extra d u + 1 ≤ 3 + extra d ((u+1) % (2*d)) ∧
    3 + extra d ((u+1) % (2*d)) ≤ extra d u + 6 := by
  rw [residue (by omega)]
  unfold extra
  repeat' split
  all_goals omega

theorem step {d : Nat} (hd : 0 < d) (x : Nat) :
    F d x + 1 ≤ F d (x+1) ∧ F d (x+1) ≤ F d x + 6 := by
  have h := localStep (Nat.mod_lt x (show 0 < 2*d by omega))
  have e : (x+1) % (2*d) = (x % (2*d)+1) % (2*d) := by
    rw [Nat.add_mod x, Nat.mod_eq_of_lt (show 1 < 2*d by omega)]
  unfold F
  rw [e]
  omega

theorem mono {d x y : Nat} (hd : 0 < d) (hle : x ≤ y) :
    F d x ≤ F d y := by
  induction y with
  | zero => have : x = 0 := by omega
            subst x
            exact Nat.le_refl _
  | succ y ih =>
    by_cases h : x ≤ y
    · have := ih h
      have := step hd y
      omega
    · have : x = y+1 := by omega
      subst x
      exact Nat.le_refl _

set_option maxHeartbeats 4000000 in
private theorem localSub {d x y : Nat} (hx : x < 2*d) (hy : y < 2*d) :
    extra d ((x+y) % (2*d)) ≤ extra d x + extra d y := by
  rw [residue (by omega)]
  unfold extra
  repeat' split
  all_goals omega

theorem sub {d : Nat} (hd : 0 < d) (x y : Nat) :
    F d (x+y) ≤ F d x + F d y := by
  have h := localSub (Nat.mod_lt x (show 0 < 2*d by omega))
    (Nat.mod_lt y (show 0 < 2*d by omega))
  unfold F
  rw [Nat.add_mod x y]
  omega

set_option maxHeartbeats 4000000 in
theorem glue {d x y : Nat} (hd : 0 < d) (hyx : y ≤ x) :
    F d x + F d y ≤ F d (2*x+y) := by
  by_cases h : 4*d ≤ 3*x
  · have := bounds hd x
    have := bounds hd y
    have := bounds hd (2*x+y)
    omega
  unfold F
  rw [Nat.mod_eq_of_lt (show x < 2*d by omega),
      Nat.mod_eq_of_lt (show y < 2*d by omega),
      residue (show 2*x+y < 4*d by omega)]
  unfold extra
  repeat' split
  all_goals omega

theorem misses {d : Nat} (hd : 0 < d) :
    F d 0 = 0 ∧ F d d = 5*d ∧ F d (2*d) = 6*d ∧
    4*F d (2*d) < 5*F d d := by
  unfold F
  rw [Nat.zero_mod, Nat.mod_eq_of_lt (show d < 2*d by omega), Nat.mod_self]
  unfold extra
  repeat' split
  all_goals omega

/-- Every lift with modulus q and b digits of density at most 1/2. -/
theorem lift {d q b : Nat} (hd : 0 < d) (hb : 2*b ≤ q) (x : Nat) :
    b * F d x ≤ F d (q*x) := by
  have h := Nat.mul_le_mul_left b (bounds hd x).2.1
  rw [Nat.mul_left_comm b 6] at h
  have h' := Nat.mul_le_mul_right x hb
  rw [Nat.mul_assoc] at h'
  have := bounds hd (q*x)
  omega

theorem liftThree {d : Nat} (hd : 0 < d) (x : Nat) :
    2 * F d x ≤ F d (3*x) := by
  have h := glue hd (Nat.le_refl x)
  rw [show 2*x+x = 3*x by omega] at h
  omega

#print axioms MeshBarrier.mono
#print axioms MeshBarrier.sub
#print axioms MeshBarrier.glue
#print axioms MeshBarrier.misses
#print axioms MeshBarrier.lift
#print axioms MeshBarrier.liftThree

end MeshBarrier
