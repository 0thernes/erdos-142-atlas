-- SPDX-License-Identifier: Apache-2.0
import BreakerFirst

namespace BreakerFirst

/-- A static pairing can certify a losing position. Fixed points represent
unpaired cells. Every Maker progression avoiding the present Breaker set
must contain both ends of at least one pair of distinct cells. -/
structure Pairing (n : Nat) (p : Nat → Nat) (b : Cells) : Prop where
  bound : ∀ i, i < n → p i < n
  inv : ∀ i, i < n → p (p i) = i
  cover : ∀ s : Cells, (∀ i, i < n → s i → ¬b i) → Hit n s →
    ∃ i, i < n ∧ p i ≠ i ∧ s i ∧ s (p i)

variable {n : Nat} {p : Nat → Nat} {m b allow : Cells}

private theorem noPairHit (pair : Pairing n p b)
    (disj : ∀ i, i < n → m i → ¬b i)
    (paired : ∀ i, i < n → m i → p i ≠ i → b (p i)) :
    ¬Hit n m := by
  intro hit
  obtain ⟨i,hi,ne,mi,mpi⟩ := pair.cover _ disj hit
  exact disj _ (pair.bound _ hi) mpi (paired _ hi mi ne)

private theorem advancePair (pair : Pairing n p b)
    (disj : ∀ i, i < n → m i → ¬b i)
    (paired : ∀ i, i < n → m i → p i ≠ i → b (p i))
    {x : Nat} (free : Free n m b x) :
    ¬Hit n (add m x) ∧
    ((∃ y, Free n (add m x) b y) →
      ∃ y, Free n (add m x) b y ∧ Pairing n p (add b y) ∧
        (∀ i, i < n → add m x i → ¬add b y i) ∧
        (∀ i, i < n → add m x i → p i ≠ i → add b y (p i))) := by
  have disj' : ∀ i, i < n → add m x i → ¬b i := by
    rintro i hi (mi | eq)
    · exact disj i hi mi
    · subst i; exact free.2.2
  have unclaimed : p x ≠ x → ¬add m x (p x) := by
    intro ne h
    rcases h with h | h
    · have hx := pair.inv x free.1
      have he : p (p x) ≠ p x := by rw [hx]; exact Ne.symm ne
      have bpp := paired _ (pair.bound _ free.1) h he
      rw [hx] at bpp
      exact free.2.2 bpp
    · exact ne h
  constructor
  · intro hit
    obtain ⟨i,hi,ne,mi,mpi⟩ := pair.cover _ disj' hit
    rcases mi with mi | eq
    · exact disj' _ (pair.bound _ hi) mpi (paired _ hi mi ne)
    · subst i; exact unclaimed ne mpi
  · intro reply
    have choice : ∃ y, Free n (add m x) b y ∧ (p x ≠ x → add b y (p x)) := by
      by_cases ne : p x ≠ x
      · by_cases bx : b (p x)
        · obtain ⟨y,hy⟩ := reply
          exact ⟨y,hy,fun _ => Or.inl bx⟩
        · exact ⟨p x,⟨pair.bound _ free.1,unclaimed ne,bx⟩,fun _ => Or.inr rfl⟩
      · obtain ⟨y,hy⟩ := reply
        exact ⟨y,hy,fun h => False.elim (ne h)⟩
    obtain ⟨y,hy,force⟩ := choice
    refine ⟨y,hy,⟨pair.bound,pair.inv,?_⟩,?_,?_⟩
    · intro s hs hit
      exact pair.cover s (fun i hi si bi => hs i hi si (Or.inl bi)) hit
    · rintro i hi mi (bi | eq)
      · exact disj' i hi mi bi
      · subst i; exact hy.2.1 mi
    · rintro i hi (mi | eq) ne
      · exact Or.inl (paired _ hi mi ne)
      · subst i; exact force ne

/-- A proof rule for a losing leaf of a search tree. The last premise
is automatic when each nontrivial pair initially consists of free cells. -/
theorem pairingLoss (pair : Pairing n p b)
    (disj : ∀ i, i < n → m i → ¬b i)
    (paired : ∀ i, i < n → m i → p i ≠ i → b (p i)) :
    ¬Win n m b allow := by
  intro w
  induction w with
  | won h => exact noPairHit pair disj paired h
  | finish _ free hit => exact (advancePair pair disj paired free).1 hit
  | step _ free ex _ ih =>
    obtain ⟨y,hy,pair',disj',paired'⟩ := (advancePair pair disj paired free).2 ex
    exact ih y hy pair' disj' paired'

#print axioms pairingLoss

end BreakerFirst
