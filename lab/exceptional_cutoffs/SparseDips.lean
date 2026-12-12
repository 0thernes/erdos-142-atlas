/- A scalar sequence on dyadic logarithmic coordinates.
   Its jumps are not statements about extremal progression-free sets. -/
namespace SparseDips

def level : Nat → Nat
  | 0 => 0
  | n+1 =>
    let s := level n
    if n+1 ≤ s*s then s else s+1

theorem upper (n : Nat) : n ≤ level n * level n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [level]
    split
    · assumption
    · simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega

theorem least (n t : Nat) (bound : n ≤ t*t) : level n ≤ t := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have prev := ih (by omega)
    rw [level]
    split
    · exact prev
    · by_cases e : level n = t
      · subst t; omega
      · omega

theorem monotone {m n : Nat} (mn : m ≤ n) : level m ≤ level n :=
  least m (level n) (Nat.le_trans mn (upper n))

theorem subadditive (m n : Nat) : level (m+n) ≤ level m + level n := by
  apply least
  have := upper m
  have := upper n
  simp only [Nat.add_mul, Nat.mul_add]
  omega

theorem square (m : Nat) : level (m*m) = m := by
  have small := least (m*m) m (Nat.le_refl _)
  have big := upper (m*m)
  by_cases e : level (m*m) < m
  · have := Nat.mul_self_lt_mul_self e
    omega
  · omega

theorem square_jump (m : Nat) : level (m*m+1) = level (m*m) + 1 := by
  rw [level, square]
  simp

def jumps (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => jumps a n + (if level (a+n) < level (a+n+1) then 1 else 0)

theorem telescoping (a n : Nat) : jumps a n + level a = level (a+n) := by
  induction n with
  | zero => simp [jumps]
  | succ n ih =>
    rw [jumps, ← Nat.add_assoc a n 1]
    have step : level (a+n+1) = level (a+n) ∨ level (a+n+1) = level (a+n)+1 := by
      rw [level]
      split <;> simp
    split <;> omega

theorem window (a m : Nat) : jumps a (m*m) ≤ m := by
  have := telescoping a (m*m)
  have z := subadditive a (m*m)
  rw [square] at z
  omega

theorem attained (m : Nat) : jumps 0 (m*m) = m := by
  have z := telescoping 0 (m*m)
  rw [Nat.zero_add, square, show level 0 = 0 from rfl] at z
  omega

#print axioms square_jump
#print axioms window
#print axioms attained
end SparseDips
