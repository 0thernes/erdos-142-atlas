import Variation

/-! Simultaneous comparison of scaled extension estimates on intervals
crossing one center. One exceptional set serves every pair of endpoints. -/

namespace LocalVariation

open StrideMaximal AllStrides

variable {b : Nat → Nat} {r B k i j P h T D : Nat}

/-- The downward budget telescopes on every interval. -/
theorem descending (down : ∀ p, B < p → p ≤ r → p*b (p-1) ≤ p*b p + D)
    (bi : B ≤ i) (ij : i ≤ j) (jr : j ≤ r) :
    (i+1) * (b i - b j) ≤ (j-i)*D := by
  induction j with
  | zero =>
    have eq : i = 0 := by omega
    subst i
    simp
  | succ j ih =>
    by_cases eq : i = j+1
    · subst i
      simp
    have prev := ih (by omega) (by omega)
    have last := down (j+1) (by omega) jr
    rw [Nat.add_sub_cancel] at last
    have inc := Nat.mul_le_mul_right (b j - b (j+1)) (show i+1 ≤ j+1 by omega)
    rw [Nat.mul_sub, Nat.mul_sub] at inc
    rw [Nat.mul_sub] at prev
    rw [Nat.mul_sub, show j.succ-i = (j-i)+1 by omega, Nat.succ_mul (j-i) D]
    omega

/-- Positive variation on a light interval enjoys the stronger factor two. -/
theorem ascending (light : ¬ Heavy (weight b B) T (r+1) k)
    (bi : B ≤ i) (ik : i < k) (kj : k ≤ j) (jr : j ≤ r) :
    2*((i+1) * (b j - b i)) < (j-i)*T := by
  have neg : ¬ (prefixSum (weight b B) (i+1) + (j-i)*T ≤
      prefixSum (weight b B) (j+1)) := by
    intro bound
    apply light
    refine ⟨i+1,j+1,by omega,by omega,by omega,?_⟩
    rw [show j+1-(i+1) = j-i by omega]
    exact bound
  have it := interval (b:=b) bi j (by omega)
  have mono : prefixSum (weight b B) (i+1) ≤ prefixSum (weight b B) (j+1) := by
    have aux : ∀ a c, a ≤ c → prefixSum (weight b B) a ≤ prefixSum (weight b B) c := by
      intro a c
      induction c with
      | zero =>
        intro ac
        have eq : a = 0 := by omega
        subst a
        exact Nat.le_refl _
      | succ c ih =>
        intro ac
        by_cases eq : a = c+1
        · subst a
          exact Nat.le_refl _
        have prev := ih (by omega)
        rw [prefixSucc (weight b B) c]
        omega
    exact aux _ _ (by omega)
  rw [Nat.mul_sub]
  omega

def Controlled (b : Nat → Nat) (B r T D k : Nat) : Prop :=
  ∀ i j, B ≤ i → i < k → k ≤ j → j ≤ r →
    (i+1)*(b j - b i) ≤ (j-i)*T ∧ (i+1)*(b i - b j) ≤ (j-i)*D

/-- One light center controls both increments for all crossing intervals. -/
theorem lightControl (down : ∀ p, B < p → p ≤ r → p*b (p-1) ≤ p*b p + D)
    (light : ¬ Heavy (weight b B) T (r+1) k) :
    Controlled b B r T D k := by
  intro i j bi ik kj jr
  have inc := ascending light bi ik kj jr
  exact ⟨by omega, descending down bi (by omega) jr⟩

/-- The exceptional set is bounded before division, for arbitrary
nonnegative thresholds. Positive thresholds give a cardinality bound. -/
theorem countHeavy (br : B ≤ r)
    (low : ∀ p, B ≤ p → p ≤ r → P*r ≤ b p + P*B)
    (high : b r ≤ P*r + P*B)
    (down : ∀ p, B < p → p ≤ r → p*b (p-1) ≤ p*b p + 16*h*(P*B))
    (T : Nat) :
    count (Heavy (weight b B) T (r+1)) (r+1) * T ≤
      4*r*(16*h*(P*B) + 2*(P*B)) := by
  have mass := total (b:=b) (U:=P*r-P*B) (V:=2*(P*B)) br
    (fun p bp pr => by have := low p bp pr; omega) (by omega) down
  have bound := weakMaximal (weight b B) T (r+1)
  refine Nat.le_trans bound (Nat.le_trans (Nat.mul_le_mul_left 2 mass) ?_)
  exact Nat.le_of_eq (by grind)

/-- The same estimate for the centers that actually violate control. -/
theorem countViolations (br : B ≤ r)
    (low : ∀ p, B ≤ p → p ≤ r → P*r ≤ b p + P*B)
    (high : b r ≤ P*r + P*B)
    (down : ∀ p, B < p → p ≤ r → p*b (p-1) ≤ p*b p + 16*h*(P*B))
    (T : Nat) :
    count (fun k => ¬ Controlled b B r T (16*h*(P*B)) k) (r+1) * T ≤
      4*r*(16*h*(P*B) + 2*(P*B)) := by
  have mass := total (b:=b) (U:=P*r-P*B) (V:=2*(P*B)) br
    (fun p bp pr => by have := low p bp pr; omega) (by omega) down
  have bound := weakMaximalOf (weight b B) T (r+1)
    (fun k => ¬ Controlled b B r T (16*h*(P*B)) k)
    (fun _ _ bad => Classical.byContradiction (fun light => bad (lightControl down light)))
  refine Nat.le_trans bound (Nat.le_trans (Nat.mul_le_mul_left 2 mass) ?_)
  exact Nat.le_of_eq (by grind)

#print axioms descending
#print axioms ascending
#print axioms lightControl
#print axioms countHeavy
#print axioms countViolations
end LocalVariation
