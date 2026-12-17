import Cutoff19Plateau

/-! The candidate words on the next length class of the 8/27 plateau. -/
namespace Cutoff19Layer

abbrev T := Cutoff19Plateau.word 14
def Z (n : Nat) := List.replicate n false
abbrev C : List Bool := [true, true, false, true, true, false, false, false, false, false, true, true, false, true, true]
abbrev E : List Bool := [true, false, true, true, false, true, false, false, false, true, false, true, true, false, true]
abbrev X := Z 13 ++ T
abbrev Y := Z 12 ++ E

def copies (a : List Bool) : Nat → List Bool
  | 0 => []
  | n+1 => copies a n ++ a

def standard (q : Nat) := T ++ copies X q
def leftWord (q : Nat) := [false] ++ standard q
def rightWord (q : Nat) := standard q ++ [false]
def echo (q : Nat) := E ++ copies Y q
def middle (i j : Nat) := rightWord i ++ copies X (j+1)

def Family (D q : Nat) (w : List Bool) : Prop :=
  w = leftWord q ∨ w = rightWord q ∨ w = echo q ∨ (q = 0 ∧ w = C) ∨
    ∃ i j : Nat, q = i+j+1 ∧ (D ≤ 22 ∨ q = 1) ∧ w = middle i j

@[simp] theorem copies_length (a : List Bool) (n : Nat) :
    (copies a n).length = n*a.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies, List.length_append, ih, Nat.succ_mul]

@[simp] theorem copies_count (a : List Bool) (n : Nat) :
    (copies a n).count true = n * a.count true := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies, List.count_append, ih, Nat.succ_mul]

theorem copies_add (a : List Bool) (m n : Nat) :
    copies a (m+n) = copies a m ++ copies a n := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [Nat.add_succ, copies, ih, copies, List.append_assoc]

@[simp] theorem t_len : T.length = 14 := by decide
@[simp] theorem x_len : X.length = 27 := by decide
@[simp] theorem y_len : Y.length = 27 := by decide
@[simp] theorem e_len : E.length = 15 := by decide
@[simp] theorem c_len : C.length = 15 := by decide
@[simp] theorem t_weight : T.count true = 8 := by decide
@[simp] theorem x_weight : X.count true = 8 := by decide
@[simp] theorem y_weight : Y.count true = 8 := by decide
@[simp] theorem e_weight : E.count true = 8 := by decide
@[simp] theorem c_weight : C.count true = 8 := by decide

theorem dimensions {D q : Nat} {w : List Bool} (h : Family D q w) :
    w.length = 27*q + 15 ∧ w.count true = 8*(q+1) := by
  rcases h with rfl | rfl | rfl | ⟨rfl,rfl⟩ | ⟨i,j,rfl,_,rfl⟩ <;>
    simp [leftWord, rightWord, echo, middle, standard, Z] <;> omega

end Cutoff19Layer
