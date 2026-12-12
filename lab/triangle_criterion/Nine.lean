import Triangle

/-!
  A finite separation between cardinality and triangular optimization.
  Enumerate binary prefixes by kernel reduction, then lift the certificate
  to arbitrary progression-free indicators via prefix truncation.
-/
set_option autoImplicit false
namespace Triangle
namespace Nine

private def cut : Nat → Seq → Seq
  | 0, _ => fun _ => false
  | n+1, A => cons (A 0) (cut n (shift A 1))

private def allWords : Nat → (Seq → Bool) → Bool
  | 0, f => f (fun _ => false)
  | n+1, f => allWords n (fun A => f (cons false A)) &&
               allWords n (fun A => f (cons true A))

private theorem allWords_sound (n : Nat) (f : Seq → Bool)
    (hf : allWords n f = true) (A : Seq) : f (cut n A) = true := by
  induction n generalizing A f with
  | zero => exact hf
  | succ n ih =>
    rw [allWords, Bool.and_eq_true] at hf
    rw [cut]
    cases A 0 with
    | false => exact ih _ hf.1 (shift A 1)
    | true => exact ih _ hf.2 (shift A 1)

private def clear (A : Seq) (x d : Nat) : Bool :=
  !(A x && A (x+d) && A (x+2*d))

private theorem line {A : Seq} (ha : Good 3 A) (x d : Nat) (hd : 0 < d) :
    clear A x d = true := by
  unfold clear
  cases hx : A x <;> cases hy : A (x+d) <;> cases hz : A (x+2*d) <;> try rfl
  exfalso
  apply ha x d hd
  intro j hj
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj' with rfl|rfl|rfl
  · simpa using hx
  · simpa using hy
  · exact hz

private def passes (A : Seq) : Bool :=
  clear A 0 1 &&
  clear A 1 1 &&
  clear A 2 1 &&
  clear A 3 1 &&
  clear A 4 1 &&
  clear A 5 1 &&
  clear A 6 1 &&
  clear A 0 2 &&
  clear A 1 2 &&
  clear A 2 2 &&
  clear A 3 2 &&
  clear A 4 2 &&
  clear A 0 3 &&
  clear A 1 3 &&
  clear A 2 3 &&
  clear A 0 4

private theorem passes_of_good {A : Seq} (ha : Good 3 A) : passes (cut 9 A) = true := by
  unfold passes
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨line ha 0 1 (by decide),
    line ha 1 1 (by decide)⟩,
    line ha 2 1 (by decide)⟩,
    line ha 3 1 (by decide)⟩,
    line ha 4 1 (by decide)⟩,
    line ha 5 1 (by decide)⟩,
    line ha 6 1 (by decide)⟩,
    line ha 0 2 (by decide)⟩,
    line ha 1 2 (by decide)⟩,
    line ha 2 2 (by decide)⟩,
    line ha 3 2 (by decide)⟩,
    line ha 4 2 (by decide)⟩,
    line ha 0 3 (by decide)⟩,
    line ha 1 3 (by decide)⟩,
    line ha 2 3 (by decide)⟩,
    line ha 0 4 (by decide)⟩

private def check (A : Seq) : Bool :=
  !passes A || decide (count A 9 ≤ 5 ∧ wt A 9 ≤ 52 ∧
    (count A 9 = 5 → wt A 9 ≤ 47) ∧ (wt A 9 = 52 → count A 9 = 4))

set_option maxHeartbeats 8000000 in
private theorem enumeration : allWords 9 check = true := by decide +kernel

theorem bounds {A : Seq} (ha : Good 3 A) :
    count A 9 ≤ 5 ∧ wt A 9 ≤ 52 ∧
    (count A 9 = 5 → wt A 9 ≤ 47) ∧ (wt A 9 = 52 → count A 9 = 4) := by
  have h := allWords_sound 9 check enumeration A
  rw [check, passes_of_good ha] at h
  exact of_decide_eq_true h

def five : Seq := fun x => decide (x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 7 ∨ x = 8)
def four : Seq := fun x => decide (x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 4)

theorem fiveGood : Good 3 five := by
  intro x d hd hp
  have h0 := hp 0 (by decide)
  have h1 := hp 1 (by decide)
  have h2 := hp 2 (by decide)
  simp [five] at h0 h1 h2
  omega

theorem fourGood : Good 3 four := by
  intro x d hd hp
  have h0 := hp 0 (by decide)
  have h1 := hp 1 (by decide)
  have h2 := hp 2 (by decide)
  simp [four] at h0 h1 h2
  omega

theorem separation :
    rank 3 9 = 5 ∧ peak 3 9 = 52 ∧
    (∀ A, Good 3 A → count A 9 = rank 3 9 → wt A 9 ≤ 47) ∧
    (∀ A, Good 3 A → wt A 9 = peak 3 9 → count A 9 = 4) ∧
    (∃ A, Good 3 A ∧ count A 9 = 5 ∧ wt A 9 = 47) ∧
    (∃ A, Good 3 A ∧ count A 9 = 4 ∧ wt A 9 = 52) := by
  obtain ⟨A, ha, ea⟩ := (rankSpec (k:=3) (by decide) 9).1
  obtain ⟨B, hb, eb⟩ := (peakSpec (k:=3) (by decide) 9).1
  change count A 9 = rank 3 9 at ea
  change wt B 9 = peak 3 9 at eb
  have hr : rank 3 9 = 5 := by
    apply Nat.le_antisymm
    · rw [← ea]
      exact (bounds ha).1
    · exact (rankSpec (by decide) 9).2 five fiveGood
  have hw : peak 3 9 = 52 := by
    apply Nat.le_antisymm
    · rw [← eb]
      exact (bounds hb).2.1
    · exact (peakSpec (by decide) 9).2 four fourGood
  rw [hr, hw]
  exact ⟨rfl, rfl, fun _ h => (bounds h).2.2.1, fun _ h => (bounds h).2.2.2,
      ⟨five, fiveGood, rfl, rfl⟩, ⟨four, fourGood, rfl, rfl⟩⟩

#print axioms separation
end Nine
end Triangle
