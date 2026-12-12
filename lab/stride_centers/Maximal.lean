import Init

/-!
A weak maximal inequality for nonnegative integer weights on a finite line.
Intervals are half open. Left marks at k use an interval ending just before
k and right marks use an interval starting at k, so the two pieces do not
overlap. Both one-sided estimates have constant one.
-/

namespace StrideMaximal

open scoped Classical

def prefixSum (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => prefixSum w n + w n

noncomputable def count (p : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n+1 => count p n + if p n then 1 else 0

theorem prefixSucc (w : Nat → Nat) (n : Nat) :
    prefixSum w (n+1) = prefixSum w n + w n := rfl

theorem countSucc (p : Nat → Prop) (n : Nat) :
    count p (n+1) = count p n + if p n then 1 else 0 := rfl

def Heavy (w : Nat → Nat) (T N k : Nat) : Prop :=
  ∃ a b, a ≤ k ∧ k < b ∧ b ≤ N ∧
    prefixSum w a + (b-a)*T ≤ prefixSum w b

def LeftMark (w : Nat → Nat) (T k : Nat) : Prop :=
  ∃ a, a < k ∧ prefixSum w a + (k-a)*T ≤ prefixSum w k

def RightMark (w : Nat → Nat) (T N k : Nat) : Prop :=
  ∃ b, k < b ∧ b ≤ N ∧ prefixSum w k + (b-k)*T ≤ prefixSum w b

theorem splitMark {w : Nat → Nat} {T N k : Nat} (h : Heavy w T N k) :
    LeftMark w T k ∨ RightMark w T N k := by
  obtain ⟨a,b,ha,hb,hN,hwt⟩ := h
  by_cases al : a < k ∧ prefixSum w a + (k-a)*T ≤ prefixSum w k
  · exact Or.inl ⟨a,al⟩
  refine Or.inr ⟨b,hb,hN,?_⟩
  by_cases eq : a = k
  · subst a
    exact hwt
  have partition : b-a = (k-a)+(b-k) := by omega
  rw [partition, Nat.add_mul] at hwt
  omega

theorem countSpan (p : Nat → Prop) {a b : Nat} (ab : a ≤ b) :
    count p b ≤ count p a + (b-a) := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst a
    simp
  | succ b ih =>
    by_cases e : a = b+1
    · subst a
      simp
    have h := ih (by omega)
    rw [count]
    split <;> omega

theorem leftEstimate (w : Nat → Nat) (T n : Nat) :
    count (LeftMark w T) n * T ≤ prefixSum w (n-1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp [count, prefixSum]
    | succ k =>
      change count (LeftMark w T) (k+1) * T ≤ prefixSum w k
      by_cases hit : LeftMark w T k
      · obtain ⟨a,ha,hwt⟩ := hit
        have span := countSpan (LeftMark w T) (a:=a+1) (b:=k+1) (by omega)
        rw [show k+1-(a+1) = k-a by omega] at span
        have bound := Nat.mul_le_mul_right T span
        rw [Nat.add_mul] at bound
        have prev : count (LeftMark w T) (a+1) * T ≤ prefixSum w a :=
          ih (a+1) (by omega)
        omega
      · have prev := ih k (by omega)
        simp only [countSucc, hit, ↓reduceIte, Nat.add_zero]
        apply Nat.le_trans prev
        cases k with
        | zero => exact Nat.le_refl _
        | succ j =>
          change prefixSum w j ≤ prefixSum w j + w j
          omega

theorem rightEstimate (w : Nat → Nat) (T N : Nat) :
    count (RightMark w T N) N * T ≤ prefixSum w N := by
  let R := RightMark w T N
  have tail : ∀ m i : Nat, i ≤ N → N-i ≤ m →
      count R N * T + prefixSum w i ≤ count R i * T + prefixSum w N := by
    intro m
    induction m with
    | zero =>
      intro i hi hi'
      have : i = N := by omega
      subst i
      exact Nat.le_refl _
    | succ m ih =>
      intro i hi hi'
      by_cases eq : i = N
      · subst i
        exact Nat.le_refl _
      by_cases hit : R i
      · obtain ⟨b,hib,hb,hwt⟩ := hit
        have later := ih b hb (by omega)
        have bound := Nat.mul_le_mul_right T (countSpan R (Nat.le_of_lt hib))
        rw [Nat.add_mul] at bound
        omega
      · have later := ih (i+1) (by omega) (by omega)
        simp only [countSucc, hit, ↓reduceIte, Nat.add_zero, prefixSucc] at later
        omega
  have all := tail N 0 (by omega) (by omega)
  simpa [count, prefixSum, R] using all

theorem countSplit (w : Nat → Nat) (T N : Nat) (p : Nat → Prop)
    (cover : ∀ k, k < N → p k → Heavy w T N k) {n : Nat} (hn : n ≤ N) :
    count p n ≤ count (LeftMark w T) n + count (RightMark w T N) n := by
  induction n with
  | zero => simp [count]
  | succ k ih =>
    have prev := ih (by omega)
    have mark : p k → LeftMark w T k ∨ RightMark w T N k :=
      fun h => splitMark (cover k (by omega) h)
    simp only [countSucc]
    by_cases h : p k
    · rcases mark h with hl | hr
      · rw [ite_eq_left h, ite_eq_left hl]
        omega
      · rw [ite_eq_left h, ite_eq_left hr]
        omega
    · rw [ite_eq_right h]
      omega

/-- Every predicate covered by intervals of average at least T
has cardinality times T bounded by twice the total weight. -/
theorem weakMaximalOf (w : Nat → Nat) (T N : Nat) (p : Nat → Prop)
    (cover : ∀ k, k < N → p k → Heavy w T N k) :
    count p N * T ≤ 2 * prefixSum w N := by
  have h := Nat.mul_le_mul_right T (countSplit w T N p cover (Nat.le_refl N))
  rw [Nat.add_mul] at h
  have left := leftEstimate w T N
  have right := rightEstimate w T N
  have mono : prefixSum w (N-1) ≤ prefixSum w N := by
    cases N with
    | zero => exact Nat.le_refl _
    | succ j =>
      change prefixSum w j ≤ prefixSum w j + w j
      omega
  omega

theorem weakMaximal (w : Nat → Nat) (T N : Nat) :
    count (Heavy w T N) N * T ≤ 2 * prefixSum w N :=
  weakMaximalOf w T N _ (fun _ _ h => h)

#print axioms weakMaximalOf
#print axioms weakMaximal

end StrideMaximal
