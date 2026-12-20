import StrictQuarter
set_option autoImplicit false

/- The comparison below quantifies over every finite competitor directly. -/
open Classical in
theorem all_finite_competitors :
    ∃ (A : Nat → Prop) (q : Nat), 0 < q ∧
      (∀ K : Nat, ∃ x, K ≤ x ∧ A x) ∧
      (∀ x y z : Nat, A x → A y → A z → x < y → y < z → x+z ≠ 2*y) ∧
      ∀ (n : Nat) (T : List Nat), T.Nodup →
        (∀ x ∈ T, x < n) →
        (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x < y → y < z → x+z ≠ 2*y) →
        (q+1)*T.length ≤ 4*q*((List.range n).filter (fun x => decide (A x))).length := by
  obtain ⟨A,q,hq,hi,hf,hu⟩ := Strict.strict_quarter
  refine ⟨A,q,hq,hi,hf,?_⟩
  intro n T nd small free
  have h := Uniform.upper n T ⟨nd,small,free⟩
  exact Nat.le_trans (Nat.mul_le_mul_left (q+1) h) (hu n)

#print axioms all_finite_competitors
