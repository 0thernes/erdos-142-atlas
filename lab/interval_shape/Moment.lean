/- Integer certificates for the two moment criteria of problem 22.
The extension double count and Markov chain estimates are paper hypotheses.
No claim here that the input counts came from an exhaustive search. -/
import Init

namespace IntervalShape
set_option maxHeartbeats 800000

/-- x, y, z are the three row entries, Q the sum of squared extension
counts on level k-1, and S the sum of the extension counts. -/
theorem ordinary (k x y z Q S : Nat) (hk : 0 < k) (hx : 0 < x)
    (sum : S = k*y) (pairs : k*(k+1)*z ≤ Q)
    (mean : 15*k*k*x ≤ 4*S)
    (variance : 4*(x*Q) ≤ 4*(S*S) + 45*k*k*k*x*x) :
    x*z < y*y := by
  have pos := Nat.mul_pos (Nat.mul_pos hk hk) hx
  have sq := Nat.mul_le_mul mean mean
  have help : 180*((k*k*x)*(k*k*x)) < 225*((k*k*x)*(k*k*x)) :=
    Nat.mul_lt_mul_of_pos_right (by decide) (Nat.mul_pos pos pos)
  have gap : 180*((k*k*x)*(k*k*x)) < 16*(S*S) := by
    apply Nat.lt_of_lt_of_le help
    calc
      _ = (15*k*k*x)*(15*k*k*x) := by grind
      _ ≤ (4*S)*(4*S) := sq
      _ = _ := by grind
  have step : 16*k*(x*Q) < 16*(k+1)*(S*S) := by
    calc
      _ = 4*k*(4*(x*Q)) := by grind
      _ ≤ 4*k*(4*(S*S) + 45*k*k*k*x*x) := Nat.mul_le_mul_left _ variance
      _ = 16*k*(S*S) + 180*((k*k*x)*(k*k*x)) := by grind
      _ < 16*k*(S*S) + 16*(S*S) := Nat.add_lt_add_left gap _
      _ = _ := by grind
  apply Nat.lt_of_mul_lt_mul_left (a := 16*k*k*(k+1))
  calc
    _ = 16*k*x*(k*(k+1)*z) := by grind
    _ ≤ 16*k*x*Q := Nat.mul_le_mul_left _ pairs
    _ = 16*k*(x*Q) := by grind
    _ < 16*(k+1)*(S*S) := step
    _ = _ := by rw [sum]; grind

/-- u = N-k+1. B counts incompatible ordered pairs summed over the
level. Strict dominance over the centered second moment suffices. -/
theorem normalized (k u x y z Q S B : Nat) (sum : S = k*y)
    (pairs : k*(k+1)*z + S + B ≤ Q)
    (capacity : S ≤ u*x) (excess : x*Q < S*S + x*B) :
    u*(k+1)*x*z < (u-1)*k*y*y := by
  have h : k*(k+1)*x*z + S*x < S*S := by
    apply @Nat.lt_of_add_lt_add_right _ _ (x*B)
    calc
      _ = x*(k*(k+1)*z + S + B) := by grind
      _ ≤ x*Q := Nat.mul_le_mul_left x pairs
      _ < _ := excess
  have hu : 0 < u := by
    apply Decidable.byContradiction
    intro he
    have : u = 0 := by omega
    rw [this, Nat.zero_mul] at capacity
    have : S = 0 := by omega
    rw [this] at h
    simp at h
  apply Nat.lt_of_mul_lt_mul_left (a := k)
  apply @Nat.lt_of_add_lt_add_right _ _ (S*S)
  calc
    _ = u*(k*(k+1)*x*z) + S*S := by grind
    _ ≤ u*(k*(k+1)*x*z) + S*(u*x) := Nat.add_le_add_left (Nat.mul_le_mul_left _ capacity) _
    _ = u*(k*(k+1)*x*z + S*x) := by grind
    _ < u*(S*S) := Nat.mul_lt_mul_of_pos_left h hu
    _ = ((u-1)+1)*(S*S) := by rw [Nat.sub_add_cancel hu]
    _ = _ := by rw [sum]; grind

#print axioms ordinary
#print axioms normalized
end IntervalShape
