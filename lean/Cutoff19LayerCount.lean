import Cutoff19LayerBase

/-! An explicit enumeration of the candidate words, with no repetitions. -/
namespace Cutoff19Layer

private def delayedWords (q : Nat) : List (List Bool) :=
  (List.range q).map fun i => middle i (q - i - 1)

/-- The three endpoint/echo words, followed by the exceptional short word or
    the permitted single delays. Indices in the final block increase from zero. -/
def candidates (D q : Nat) : List (List Bool) :=
  leftWord q :: rightWord q :: echo q ::
    (if q = 0 then [C] else if D ≤ 22 ∨ q = 1 then delayedWords q else [])

private theorem mem_delayedWords {q : Nat} {w : List Bool} :
    w ∈ delayedWords q ↔ ∃ i j : Nat, q = i+j+1 ∧ w = middle i j := by
  rw [delayedWords, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have := List.mem_range.mp hi
    exact ⟨i, q-i-1, by omega, rfl⟩
  · rintro ⟨i, j, rfl, rfl⟩
    refine ⟨i, List.mem_range.mpr (by omega), ?_⟩
    rw [show i+j+1-i-1 = j by omega]

@[simp] theorem mem_candidates {D q : Nat} {w : List Bool} :
    w ∈ candidates D q ↔ Family D q w := by
  unfold candidates Family
  simp only [List.mem_cons]
  by_cases h : q = 0
  · subst q
    simp
  · rw [ite_eq_right h]
    by_cases ok : D ≤ 22 ∨ q = 1
    · simp [mem_delayedWords, h, ok]
    · simp [ok, h]

private theorem front (n : Nat) : copies X (n+1) = X ++ copies X n := by
  rw [Nat.add_comm n 1, copies_add]
  rfl

/-- The earlier delay leaves a zero where an undelayed block starts with one.
    Cancel the common prefix before comparing the bits at offset 13. -/
private theorem delay_ne (i j n : Nat) (tail : List Bool) :
    middle i j ≠ standard (i + (n+1)) ++ tail := by
  intro e
  unfold middle rightWord standard at e
  rw [copies_add X i (n+1), front j, front n] at e
  simp only [List.append_assoc] at e
  have diff := List.append_cancel_left (List.append_cancel_left e)
  have bit := congrArg (fun w : List Bool => w[13]?) diff
  change some false = some true at bit
  contradiction

private theorem delayed_nodup (q : Nat) : (delayedWords q).Nodup := by
  unfold delayedWords List.Nodup
  rw [List.pairwise_map]
  refine List.Pairwise.imp ?_ List.pairwise_lt_range
  intro i k h
  obtain ⟨n, rfl⟩ : ∃ n : Nat, k = i + (n+1) := ⟨k-i-1, by omega⟩
  intro e
  apply delay_ne i (q-i-1) n ([false] ++ copies X (q-(i+(n+1))-1+1))
  rw [← List.append_assoc]
  exact e

private theorem core_nodup (q : Nat) (ws : List (List Bool))
    (sub : ∀ w ∈ ws, w ∈ delayedWords q) (nd : ws.Nodup) :
    (leftWord q :: rightWord q :: echo q :: ws).Nodup := by
  have lr : leftWord q ≠ rightWord q := by
    intro h
    have hh := congrArg (List.take 2) h
    change [false,true] = [true,true] at hh
    contradiction
  have le : leftWord q ≠ echo q := by
    intro h
    have hh := congrArg (List.take 2) h
    change [false,true] = [true,false] at hh
    contradiction
  have re : rightWord q ≠ echo q := by
    intro h
    have hh := congrArg (List.take 2) h
    change [true,true] = [true,false] at hh
    contradiction
  have nl : leftWord q ∉ ws := by
    intro h
    obtain ⟨i,j,_,e⟩ := mem_delayedWords.mp (sub _ h)
    have hh := congrArg (List.take 2) e
    change [false,true] = [true,true] at hh
    contradiction
  have ne : echo q ∉ ws := by
    intro h
    obtain ⟨i,j,_,e⟩ := mem_delayedWords.mp (sub _ h)
    have hh := congrArg (List.take 2) e
    change [true,false] = [true,true] at hh
    contradiction
  have nr : rightWord q ∉ ws := by
    intro h
    obtain ⟨i,j,hq,e⟩ := mem_delayedWords.mp (sub _ h)
    rw [show q = i + (j+1) by omega] at e
    exact delay_ne i j j [false] e.symm
  simp [lr, le, re, nl, nr, ne, nd]

theorem candidates_nodup (D q : Nat) : (candidates D q).Nodup := by
  by_cases h : q = 0
  · subst q
    unfold candidates
    rw [ite_eq_left rfl]
    decide
  unfold candidates
  rw [ite_eq_right h]
  split
  · exact core_nodup q _ (fun _ hw => hw) (delayed_nodup q)
  · exact core_nodup q [] (by simp) (by simp)

theorem candidates_length (D q : Nat) :
    (candidates D q).length = if q ≤ 1 then 4 else if D ≤ 22 then q+3 else 3 := by
  by_cases h0 : q = 0
  · subst q
    simp [candidates]
  by_cases h1 : q = 1
  · subst q
    simp [candidates, delayedWords]
  have h2 : ¬q ≤ 1 := by omega
  by_cases hd : D ≤ 22 <;> simp [candidates, delayedWords, h0, h1, h2, hd]

/-- The sole central delay is distinct from the three persistent words. -/
theorem center_nodup (q i : Nat) (h : q = 2*i+1) :
    [leftWord q, rightWord q, echo q, middle i i].Nodup := by
  refine core_nodup q [middle i i] ?_ (by simp)
  intro w hw
  rw [List.mem_singleton] at hw
  exact mem_delayedWords.mpr ⟨i, i, by omega, hw⟩

end Cutoff19Layer
