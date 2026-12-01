import Std

/-! Transfer an interval bound with constant error to a periodic set.
The final theorem takes the two independently certified interval bounds as hypotheses. -/
namespace CyclicDensity

/-- Occupied sites in the half-open interval [0,n). -/
def count (a : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => count a n + (a n).toNat

def Periodic (a : Nat → Bool) (p : Nat) : Prop := ∀ i, a (i+p) = a i

/-- Every nonzero step modulo p is forbidden, including the half-turn for even p. -/
def CyclicFree (a : Nat → Bool) (p : Nat) : Prop :=
  ∀ i d, ¬ p ∣ d → ¬ (a i = true ∧ a (i+d) = true ∧ a (i+2*d) = true)

def Legal (D : Nat) (a : Nat → Bool) : Prop :=
  ∀ i d, 0 < d → d ≤ D → ¬ (a i = true ∧ a (i+d) = true ∧ a (i+2*d) = true)

def IntervalBound (D numerator denominator error : Nat) : Prop :=
  ∀ a, Legal D a → ∀ n, denominator * count a n ≤ numerator * n + error

theorem count_add (a : Nat → Bool) (n m : Nat) :
    count a (n+m) = count a n + count (fun i => a (n+i)) m := by
  induction m with
  | zero => simp [count]
  | succ m ih => simp [count, ih, Nat.add_assoc]

theorem count_periods {a : Nat → Bool} {p : Nat} (h : Periodic a p) (m : Nat) :
    count a (p*m) = count a p * m := by
  have shift : (fun i => a (p+i)) = a := funext fun i => by simpa [Nat.add_comm] using h i
  induction m with
  | zero => simp [count]
  | succ m ih =>
    rw [Nat.mul_succ, Nat.add_comm (p*m) p, count_add, shift, ih, Nat.mul_succ, Nat.add_comm]

/-- Repeating a period more than 'error' times removes the additive error exactly. -/
theorem periodic_upper {D P Q C p : Nat} {a : Nat → Bool}
    (bound : IntervalBound D P Q C) (hp : D < p) (period : Periodic a p)
    (free : CyclicFree a p) : Q * count a p ≤ P * p := by
  have legal : Legal D a := by
    intro i d pos small
    apply free i d
    intro dvd
    have := Nat.le_of_dvd pos dvd
    omega
  have budget := bound a legal (p*(C+1))
  rw [count_periods period, ← Nat.mul_assoc, ← Nat.mul_assoc] at budget
  apply Nat.le_of_not_gt
  intro over
  have loss := Nat.mul_le_mul_right (C+1) (show P*p+1 ≤ Q*count a p from over)
  rw [Nat.add_mul, Nat.one_mul] at loss
  omega

def word19 (i : Nat) : Bool := [8,10,11,15,16,18].contains (i % 19)

theorem word19_periodic : Periodic word19 19 := by
  intro i
  simp [word19]

private theorem word19_residues : ∀ i d : Fin 19, d.val ≠ 0 →
    ¬ (word19 i.val = true ∧ word19 (i.val+d.val) = true ∧
       word19 (i.val+2*d.val) = true) := by decide

theorem word19_free : CyclicFree word19 19 := by
  intro i d hd
  have reduced := word19_residues ⟨i%19, Nat.mod_lt _ (by decide)⟩
    ⟨d%19, Nat.mod_lt _ (by decide)⟩ (fun h => hd (Nat.dvd_of_mod_eq_zero h))
  simpa [word19, Nat.add_mod, Nat.mul_mod] using reduced

theorem word19_count : count word19 19 = 6 := by decide

/-- The largest cyclic density over every period p ≥ 13 is attained at period 19.
The cutoff-12 inequality rounds down to four occupied sites for p=13. -/
theorem sharp_over_all_periods {C₁₂ C₁₃ : Nat}
    (at12 : IntervalBound 12 56 177 C₁₂) (at13 : IntervalBound 13 6 19 C₁₃) :
    (∀ p, 13 ≤ p → ∀ a, Periodic a p → CyclicFree a p → 19 * count a p ≤ 6 * p) ∧
    (Periodic word19 19 ∧ CyclicFree word19 19 ∧ count word19 19 = 6) := by
  refine ⟨?_, word19_periodic, word19_free, word19_count⟩
  intro p hp a period free
  by_cases he : p = 13
  · subst p
    have hi := periodic_upper at12 (by decide : 12 < 13) period free
    omega
  · exact periodic_upper at13 (by omega) period free

#print axioms periodic_upper
#print axioms word19_free
#print axioms sharp_over_all_periods
end CyclicDensity
