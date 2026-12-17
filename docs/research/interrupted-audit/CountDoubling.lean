/-
SPDX-License-Identifier: Apache-2.0
A correction to the raw-count doubling placeholder, for length three.
-/
import Std

set_option autoImplicit false
namespace CountDoubling

/-- An indexing of m distinct points of [0,n) without nonconstant
three-term progressions. Equal images force equal indices by using
the middle index as one of the endpoints. -/
def Pack (n m : Nat) : Prop :=
  ∃ f : Nat → Nat, (∀ i, i < m → f i < n) ∧
    ∀ i j k, i < m → j < m → k < m →
      f i + f k = 2*f j → i = j ∧ j = k

/-- The exact interval extremal function in embedding form. -/
structure Extremal (r : Nat → Nat) : Prop where
  realizes : ∀ n, Pack n (r n)
  bounds : ∀ n m, Pack n m → m ≤ r n

private theorem finite_bound {m n : Nat} (p : Pack n m) : m ≤ n := by
  obtain ⟨f,h,fr⟩ := p
  have card (a : Nat) (ha : a ≤ m) (ys : List Nat)
      (sub : ∀ i, i < a → f i ∈ ys) : a ≤ ys.length := by
    induction a generalizing ys with
    | zero => omega
    | succ a ih =>
      have mem := sub a (by omega)
      have b := ih (by omega) (ys.erase (f a)) (by
        intro i hi
        have ne : f i ≠ f a := by
          intro eq
          have := fr i a a (by omega) ha ha (by omega)
          omega
        exact (List.mem_erase_of_ne ne).mpr (sub i (by omega)))
      rw [List.length_erase_of_mem mem] at b
      have pos : 0 < ys.length := by cases ys <;> simp_all
      omega
  have := card m (Nat.le_refl _) (List.range n) (fun i hi => List.mem_range.mpr (h i hi))
  simpa using this

theorem existsExtremal : ∃ r, Extremal r := by
  have ex (n : Nat) : ∃ a, Pack n a ∧ ∀ b, Pack n b → b ≤ a := by
    have aux (c : Nat) : ∃ a, Pack n a ∧ ∀ b, b ≤ c → Pack n b → b ≤ a := by
      induction c with
      | zero =>
        exact ⟨0,⟨fun _ => 0,fun _ hi => by omega,fun _ _ _ hi => by omega⟩,
          fun _ le _ => le⟩
      | succ c ih =>
        by_cases h : Pack n (c+1)
        · exact ⟨c+1,h,fun _ le _ => le⟩
        obtain ⟨a,p,best⟩ := ih
        refine ⟨a,p,?_⟩
        intro b le hb
        rcases Nat.eq_or_lt_of_le le with rfl | lt
        · exact (h hb).elim
        exact best b (by omega) hb
    obtain ⟨a,p,best⟩ := aux n
    exact ⟨a,p,fun b hb => best b (finite_bound hb) hb⟩
  exact ⟨fun n => Classical.choose (ex n),fun n => (Classical.choose_spec (ex n)).1,
    fun n => (Classical.choose_spec (ex n)).2⟩

theorem lift {n m : Nat} (p : Pack n m) : Pack (3*n) (2*m) := by
  obtain ⟨f,small,free⟩ := p
  refine ⟨fun i => 3*f (i/2) + i%2,?_,?_⟩
  · intro i lt
    dsimp only
    have := small (i/2) (by omega)
    omega
  · intro i j k hi hj hk eq
    dsimp only at eq
    have a := free (i/2) (j/2) (k/2) (by omega) (by omega) (by omega) (by omega)
    omega

theorem quadruple {r : Nat → Nat} (h : Extremal r) (n : Nat) :
    2*r n ≤ r (4*n) := by
  apply h.bounds
  obtain ⟨f,small,free⟩ := lift (h.realizes n)
  exact ⟨f, fun i hi => Nat.lt_of_lt_of_le (small i hi) (by omega),free⟩

/-- At least one of two consecutive doublings has ratio at least √2,
expressed without division or real numbers. -/
theorem obstruction {r : Nat → Nat} (h : Extremal r) (n : Nat) :
    2*r n * r n ≤ r (2*n) * r (2*n) ∨
    2*r (2*n) * r (2*n) ≤ r (4*n) * r (4*n) := by
  have a := quadruple h n
  by_cases first : 2*r n * r n ≤ r (2*n) * r (2*n)
  · exact Or.inl first
  right
  have b := Nat.mul_le_mul_left 2 (Nat.le_of_lt (Nat.lt_of_not_ge first))
  have c := Nat.mul_le_mul a a
  rw [Nat.mul_assoc]
  have d : 2 * (2*r n * r n) = 2*r n * (2*r n) := by
    rw [← Nat.mul_assoc, Nat.mul_comm 2 (2*r n), Nat.mul_assoc]
  exact Nat.le_trans b (Nat.le_trans (Nat.le_of_eq d) c)

/-- A rational corollary already contradicts the limit one for counts. -/
theorem frequent {r : Nat → Nat} (h : Extremal r) (N : Nat) :
    ∃ n, N ≤ n ∧ 0 < n ∧ 7*r n ≤ 5*r (2*n) := by
  let m := N+1
  have b := quadruple h m
  by_cases first : 7*r m ≤ 5*r (2*m)
  · exact ⟨m,by omega,by omega,first⟩
  · exact ⟨2*m,by omega,by omega,by rw [show 2*(2*m) = 4*m by omega]; omega⟩

#print axioms existsExtremal
#print axioms lift
#print axioms quadruple
#print axioms obstruction
#print axioms frequent

end CountDoubling
