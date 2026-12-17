import Std
set_option autoImplicit false
namespace PrimeBudget

/-- Values are in common integral units. The paper passes to real weights
by approximation. A row is an edge and a column is a modulus. -/
def total {α : Type} (xs : List α) (f : α → Nat) := (xs.map f).sum

theorem interchange {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun x => total ys (f x)) =
    total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      simp only [total, List.map_nil, List.map_cons, List.sum_cons, List.sum_nil, Nat.zero_add] at *
      exact ih
  | cons x xs ih =>
    change total ys (f x) + total xs (fun t => total ys (f t)) = _
    rw [ih]
    clear ih
    induction ys with
    | nil => simp [total]
    | cons y ys h =>
      simp only [total, List.map_cons, List.sum_cons] at *
      omega

theorem cap {α : Type} (xs : List α) (f : α → Nat) (B : Nat)
    (h : ∀ x ∈ xs, f x ≤ B) : total xs f ≤ xs.length * B := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun t ht => h t (by simp [ht]))
    simp only [total, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at *
    omega

theorem lower {α : Type} (xs : List α) (f g : α → Nat) (B : Nat)
    (h : ∀ x ∈ xs, g x * B ≤ f x) : total xs g * B ≤ total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun t ht => h t (by simp [ht]))
    simp only [total, List.map_cons, List.sum_cons, Nat.add_mul] at *
    omega

/-- Smooth moduli cost at least B internal edges each.
Each edge supports at most L units of divisibility weight. -/
theorem smooth_budget {α β : Type} (edges : List α) (mods : List β)
    (w : β → Nat) (inside : α → β → Bool) (B L : Nat)
    (row : ∀ e ∈ edges, total mods (fun p => if inside e p then w p else 0) ≤ L)
    (col : ∀ p ∈ mods, B ≤ (edges.filter (fun e => inside e p)).length) :
    total mods w * B ≤ edges.length * L := by
  let f := fun e p => if inside e p then w p else 0
  apply Nat.le_trans _ (cap edges (fun e => total mods (f e)) L row)
  rw [interchange edges mods f]
  apply lower
  intro p hp
  apply Nat.le_trans (Nat.mul_le_mul_left (w p) (col p hp))
  clear row col hp
  induction edges with
  | nil => simp [total]
  | cons e es ih =>
    cases h : inside e p <;> simp [total, f, h, Nat.mul_succ] at * <;> omega

#print axioms smooth_budget
end PrimeBudget
