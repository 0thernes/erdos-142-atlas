import Triangle

/-!
  Counting all progression-free binary words by branching on the first bit.
  Each path of length n contributes the value of the summand at the
  corresponding word, extended by zeros. No asymptotic assumptions are used.
-/
set_option autoImplicit false
namespace Triangle

def wordSum : Nat → (Seq → Nat) → Nat
  | 0, f => f (fun _ => false)
  | n+1, f => wordSum n (fun A => f (cons false A)) +
              wordSum n (fun A => f (cons true A))

noncomputable def valid (k : Nat) (A : Seq) : Nat :=
  @ite Nat (Good k A) (Classical.propDecidable _) 1 0

noncomputable def ways (k n : Nat) : Nat := wordSum n (valid k)

/-- Inclusion of the supports of two indicators. -/
def subword (A B : Seq) : Prop := ∀ i, A i = true → B i = true

theorem sub_cons {A B : Seq} {u v : Bool} (h : subword A B)
    (hv : u = true → v = true) : subword (cons u A) (cons v B) := by
  intro i
  cases i with
  | zero => exact hv
  | succ i => exact h i

theorem good_sub {k : Nat} {A B : Seq} (h : subword A B) (hb : Good k B) :
    Good k A := by
  intro x d hd ap
  exact hb x d hd (fun j hj => h _ (ap j hj))

theorem wordSum_mono {f g : Seq → Nat} (n : Nat) (h : ∀ A, f A ≤ g A) :
    wordSum n f ≤ wordSum n g := by
  induction n generalizing f g with
  | zero => exact h _
  | succ n ih =>
    rw [wordSum, wordSum]
    exact Nat.add_le_add (ih (fun A => h (cons false A))) (ih (fun A => h (cons true A)))

/-- If all subwords of A contribute at least one, there are at least
    2^(count A n) contributions, counting only the first n free bits. -/
theorem subwords_lower (n : Nat) (A : Seq) (f : Seq → Nat)
    (h : ∀ B, subword B A → 1 ≤ f B) : 2 ^ count A n ≤ wordSum n f := by
  induction n generalizing A f with
  | zero => simpa [wordSum, count] using h (fun _ => false) (fun _ he => by contradiction)
  | succ n ih =>
    let T : Seq := fun i => A (i+1)
    have he : cons (A 0) T = A := by funext i; cases i <;> rfl
    have hc : count A (n+1) = bit (A 0) + count T n := by
      simpa only [he] using countCons (A 0) T n
    have step (u : Bool) (hu : u = true → A 0 = true) :
        2 ^ count T n ≤ wordSum n (fun B => f (cons u B)) := by
      apply ih
      intro B hb
      apply h
      simpa only [he] using sub_cons hb hu
    have left := step false (by simp)
    rw [wordSum, hc]
    cases ha : A 0 with
    | false =>
      simp only [bit, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact Nat.le_trans left (Nat.le_add_right _ _)
    | true =>
      have right := step true (fun _ => ha)
      simp only [bit, ↓reduceIte, Nat.add_comm 1, Nat.pow_succ]
      omega

theorem pow_rank {k : Nat} (hk : 3 ≤ k) (n : Nat) :
    2 ^ rank k n ≤ ways k n := by
  obtain ⟨A, ha, he⟩ := (rankSpec hk n).1
  change count A n = rank k n at he
  rw [← he]
  apply subwords_lower
  intro B hb
  simp [valid, good_sub hb ha]

end Triangle
