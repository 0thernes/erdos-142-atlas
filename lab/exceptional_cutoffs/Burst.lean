/- If a monotone positive density drops on a doubling, a whole interval
   of starting cutoffs sees a smaller drop. Clear finite denominators. -/
namespace CutoffBurst

theorem chain (v : Nat → Nat) {p q : Nat}
    (m : Nat) (allGood : ∀ i, i < m → q * v i < p * v (i+1)) :
    q^m * v 0 ≤ p^m * v m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have prev := ih (fun i hi => allGood i (by omega))
    have l := Nat.mul_le_mul_left q prev
    have r := Nat.mul_le_mul_left (p^m) (Nat.le_of_lt (allGood m (by omega)))
    rw [← Nat.mul_assoc, Nat.mul_comm q (q^m), ← Nat.pow_succ,
        ← Nat.mul_assoc, Nat.mul_comm q (p^m), Nat.mul_assoc] at l
    rw [Nat.pow_succ p, Nat.mul_assoc]
    exact Nat.le_trans l r

/-- A width-s partition may overshoot 2D. The bad run starts at
    ceil((x+s)/2) and ends at x. This gives at least (x-s)/2 bad starts. -/
theorem burst (b : Nat → Nat) (anti : ∀ i j, i ≤ j → b j ≤ b i)
    {D m s p q : Nat} (cover : D ≤ m*s) (small : s ≤ D)
    (spos : 0 < s)
    (dip : p^m * b (2*D) < q^m * b D) :
    ∃ x, D ≤ x ∧ x < D+m*s ∧
      x-s ≤ 2*(x+1-(x+s+1)/2) ∧
      ∀ t, (x+s+1)/2 ≤ t → t ≤ x → p*b (2*t) ≤ q*b t := by
  let v := fun i => b (D+i*s)
  have witness : ∃ i, i < m ∧ p * v (i+1) ≤ q * v i := by
    by_cases e : ∃ i, i < m ∧ p * v (i+1) ≤ q * v i
    · exact e
    · have good : ∀ i, i < m → q * v i < p * v (i+1) :=
        fun i hi => Nat.lt_of_not_ge (fun z => e ⟨i,hi,z⟩)
      have c := chain v m good
      have hi := Nat.mul_le_mul_left (p^m) (anti (2*D) (D+m*s) (by omega))
      have v0 : v 0 = b D := by simp [v]
      rw [v0] at c
      exact False.elim (Nat.not_le_of_gt dip (Nat.le_trans c hi))
  obtain ⟨i,im,loss⟩ := witness
  have lt := Nat.mul_lt_mul_of_pos_right im spos
  refine ⟨D+i*s, by omega, by omega, by omega, ?_⟩
  intro t start stop
  have a := anti (D+(i+1)*s) (2*t) (by rw [Nat.add_mul, Nat.one_mul]; omega)
  have z := anti t (D+i*s) stop
  exact Nat.le_trans (Nat.mul_le_mul_left p a)
    (Nat.le_trans loss (Nat.mul_le_mul_left q z))

#print axioms burst
end CutoffBurst
