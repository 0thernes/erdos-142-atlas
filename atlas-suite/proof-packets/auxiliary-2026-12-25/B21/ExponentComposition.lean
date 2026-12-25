import Init

/-! Exact integer log-loss accounting, with no claimed analytic density increment.
Power budgets use L >= 2; positive additive phases cannot be merged by taking max.
-/
namespace B21Composition

def loss (L : Nat) (exps : List Nat) : Nat := (exps.map (fun e => L ^ e)).sum

theorem loss_cons (L e : Nat) (es : List Nat) : loss L (e :: es) = L^e + loss L es := by
  rfl

theorem upper_uniform (L a : Nat) (hL : 0 < L) (es : List Nat)
    (h : ∀ e ∈ es, e ≤ a) : loss L es ≤ es.length * L^a := by
  induction es with
  | nil => simp [loss]
  | cons x xs ih =>
    have hx : L^x ≤ L^a := Nat.pow_le_pow_right hL (h x (by simp))
    have ht := ih (fun e he => h e (by simp [he]))
    rw [loss_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem variable_round_budget (L a b : Nat) (hL : 0 < L) (es : List Nat)
    (hround : es.length ≤ L^b) (hcost : ∀ e ∈ es, e ≤ a) :
    loss L es ≤ L^(a+b) := by
  rw [Nat.pow_add, Nat.mul_comm (L^a) (L^b)]
  exact Nat.le_trans (upper_uniform L a hL es hcost) (Nat.mul_le_mul_right _ hround)

theorem member_le_loss (L e : Nat) (es : List Nat) (he : e ∈ es) : L^e ≤ loss L es := by
  induction es with
  | nil => simp at he
  | cons x xs ih =>
    rw [loss_cons]
    simp only [List.mem_cons] at he
    rcases he with h | h
    · rw [h]; omega
    · have hh := ih h; omega

theorem member_lt_loss (L e : Nat) (hL : 0 < L) (es : List Nat)
    (hm : 2 ≤ es.length) (he : e ∈ es) : L^e < loss L es := by
  cases es with
  | nil => simp at hm
  | cons x xs =>
    cases xs with
    | nil => simp at hm
    | cons y ys =>
      rw [loss_cons]
      simp only [List.mem_cons] at he
      rcases he with h | h | h
      · subst e
        have ht : 0 < loss L (y::ys) := by
          have hp : 0 < L^y := Nat.pow_pos hL
          have hm' := member_le_loss L y (y::ys) (by simp)
          omega
        omega
      · subst e
        have hm' := member_le_loss L y (y::ys) (by simp)
        have hp : 0 < L^x := Nat.pow_pos hL
        omega
      · have hm' := member_le_loss L e (y::ys) (by simp [h])
        have hp : 0 < L^x := Nat.pow_pos hL
        omega

/-- With 2..L positive power-cost phases, one full exponent of headroom is necessary
    and sufficient for the summed cost to fit an L^E budget. -/
theorem exact_additive_headroom (L E : Nat) (es : List Nat) (hL : 2 ≤ L)
    (hm : 2 ≤ es.length) (hcap : es.length ≤ L) :
    loss L es ≤ L^E ↔ ∀ e ∈ es, e < E := by
  constructor
  · intro h e he
    have hl := member_lt_loss L e (by omega) es hm he
    exact (Nat.pow_lt_pow_iff_right (by omega : 1 < L)).mp (Nat.lt_of_lt_of_le hl h)
  · intro h
    cases E with
    | zero =>
      cases es with
      | nil => simp at hm
      | cons x xs => have hh := h x (by simp); omega
    | succ a =>
      have hu := upper_uniform L a (by omega) es (fun e he => Nat.le_of_lt_succ (h e he))
      rw [Nat.pow_succ, Nat.mul_comm (L^a) L]
      exact Nat.le_trans hu (Nat.mul_le_mul_right _ hcap)

/-- Multiplicative stage costs compose by summing exponents (prior law),
    but additive merged phases instead use the strict headroom rule above. -/
theorem multiply_budget_iff (L a b E : Nat) (hL : 2 ≤ L) :
    L^a * L^b ≤ L^E ↔ a+b ≤ E := by
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_iff_right (by omega)

/-- Zero multiplicative coefficient destroys any inference about the exponent. -/
theorem controls :
    (loss 2 [3,3] = 16 ∧ ¬ loss 2 [3,3] ≤ 2^3) ∧
    (loss 2 [2,2] = 8 ∧ loss 2 [2,2] ≤ 2^3) ∧
    (loss 2 [2,2,2] = 12 ∧ ¬ loss 2 [2,2,2] ≤ 2^3) ∧
    (loss 3 [2,2,2] = 27 ∧ loss 3 [2,2,2] ≤ 3^3) ∧
    (0 * 2^100 ≤ 1 ∧ ¬ 2^100 ≤ 1) := by decide

#print axioms upper_uniform
#print axioms variable_round_budget
#print axioms member_lt_loss
#print axioms exact_additive_headroom
#print axioms multiply_budget_iff
#print axioms controls
end B21Composition
