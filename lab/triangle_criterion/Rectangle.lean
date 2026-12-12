import Triangle

/-! Testing the rectangular lower bounds alone suffices. -/
set_option autoImplicit false
namespace Triangle
variable {k : Nat}

def Rect (k : Nat) : Prop :=
  ∀ p : Nat, ∃ B : Nat, ∀ n : Nat, B ≤ n → ∀ a : Nat, a ≤ n →
    p*((2*n-a)*rank k a) ≤ (p+1)*(n*rank k n)

def NearRect (k : Nat) : Prop :=
  ∀ p : Nat, ∃ B : Nat, ∀ n : Nat, B ≤ n → ∀ a : Nat, a ≤ n → n ≤ 2*a →
    p*((2*n-a)*rank k a) ≤ (p+1)*(n*rank k n)

theorem testRect (hk : 3 ≤ k) (h : Test k) : Rect k := by
  intro p
  obtain ⟨B,hB⟩ := h p
  refine ⟨B,?_⟩
  intro n hn a ha
  have lo := reflectLower hk a (n-a)
  rw [show a+(n-a) = n by omega, show a+2*(n-a) = 2*n-a by omega] at lo
  exact Nat.le_trans (Nat.mul_le_mul_left _ lo) (hB n hn)

theorem rectNear (h : Rect k) : NearRect k := by
  intro p
  obtain ⟨B,hB⟩ := h p
  exact ⟨B,fun n hn a ha _ => hB n hn a ha⟩

theorem nearDouble (hk : 3 ≤ k) (h : NearRect k) : Double k := by
  apply doubleFromGrid hk
  intro m hm
  obtain ⟨B,hB⟩ := h (m*m)
  refine ⟨B,?_⟩
  intro n hn i hi
  let q := n/m
  have hq : q ≤ n := Nat.div_le_self _ _
  let a := n+i*q
  have ha : n ≤ a := Nat.le_add_right _ _
  have he := hB (a+q) (Nat.le_trans hn (Nat.le_trans ha (Nat.le_add_right _ _))) a (Nat.le_add_right _ _) (by omega)
  rw [show 2*(a+q)-a = a+2*q by omega] at he
  exact he

theorem rectCriterion (hk : 3 ≤ k) : Double k ↔ Rect k :=
  ⟨fun h => testRect hk (forward hk h),fun h => nearDouble hk (rectNear h)⟩

theorem nearRectCriterion (hk : 3 ≤ k) : Double k ↔ NearRect k :=
  ⟨fun h => rectNear ((rectCriterion hk).mp h),nearDouble hk⟩

#print axioms rectCriterion
#print axioms nearRectCriterion
end Triangle
