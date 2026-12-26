import Std
namespace QuarterStateWidth
theorem boundary_sequence_bound (s m : Nat) (hm : 1 <= m) :
    s ^ (m+1) <= (s+1) ^ (2*m) := by
  calc
    s ^ (m+1) <= (s+1) ^ (m+1) := Nat.pow_le_pow_left (Nat.le_succ s) _
    _ <= (s+1) ^ (2*m) := Nat.pow_le_pow_right (by omega) (by omega)

theorem greedy_count (X T m tail : Nat)
    (ht : tail < T) (hx : X <= 2*T*m + tail) (hroom : 4*T <= X) :
    1 <= m /\ X <= 4*T*m := by
  have hm : 1 <= m := by
    by_cases h : 1 <= m
    · exact h
    · have hz : m = 0 := by omega
      simp [hz] at hx
      omega
  have htm : 2*T <= 2*T*m := by
    simpa using Nat.mul_le_mul_left (2*T) hm
  have hdup : 4*T*m = 2*T*m + 2*T*m := by
    rw [show 4*T = 2*T + 2*T by omega, Nat.add_mul]
  exact And.intro hm (by rw [hdup]; omega)

theorem suffix_step_bound (Q D x d : Nat)
    (hQ : Q <= 2*D+1) (hx : x+2*d < Q) : d <= D := by omega

theorem period_step_forbidden (P D : Nat) (hP : 0 < P)
    (f : Nat -> Bool) (x : Nat) (hx : f x = true)
    (periodic : forall n, f (n+P) = f n)
    (noShort : forall n d, 0 < d -> d <= D ->
      f n = true -> f (n+d) = true -> f (n+2*d) = true -> False) :
    D < P := by
  by_cases h : D < P
  · exact h
  · have hd : P <= D := by omega
    have h1 : f (x+P) = true := (periodic x).trans hx
    have h2 : f (x+2*P) = true := by
      rw [show x+2*P=x+P+P by omega, periodic]
      exact h1
    exact False.elim (noShort x P hP hd hx h1 h2)

#print axioms boundary_sequence_bound
#print axioms greedy_count
#print axioms suffix_step_bound
#print axioms period_step_forbidden
end QuarterStateWidth
