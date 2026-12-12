import Std

/-!
# Interval extrema and restriction to arithmetic progressions

Words are read on the half-open interval [0,n). Bits outside this interval
are immaterial. Only progressions of strictly positive step are forbidden.
The maximum is defined by a bounded existence proof, with no external
numerical or asymptotic hypotheses.
-/
namespace Interval

abbrev Word := Nat → Bool

def count (w : Word) : Nat → Nat
  | 0 => 0
  | n + 1 => count w n + (if w n then 1 else 0)

theorem count_le (w : Word) (n : Nat) : count w n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [count]
    split <;> omega

theorem count_congr {w v : Word} {n : Nat} (h : ∀ i, i < n → w i = v i) :
    count w n = count v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count, count, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem count_add (w : Word) (m n : Nat) :
    count w (m+n) = count w m + count (fun i => w (m+i)) n := by
  induction n with
  | zero => simp [count]
  | succ n ih => rw [Nat.add_succ, count, ih, Nat.add_assoc]; rfl

def Free (k n : Nat) (w : Word) : Prop :=
  ∀ a d : Nat, 0 < d →
    (∀ i, i < k → a + d*i < n ∧ w (a + d*i) = true) → False

/-- The maximum of a nonempty set of natural numbers in [0,b]. -/
private theorem largest (P : Nat → Prop) (b : Nat) (hzero : P 0) :
    ∃ m, P m ∧ m ≤ b ∧ ∀ j, P j → j ≤ b → j ≤ m := by
  induction b with
  | zero => exact ⟨0, hzero, Nat.le_refl _, fun _ _ h => h⟩
  | succ b ih =>
    by_cases h : P (b+1)
    · exact ⟨b+1, h, Nat.le_refl _, fun _ _ hj => hj⟩
    · obtain ⟨m, hm, hmb, hmax⟩ := ih
      refine ⟨m, hm, by omega, ?_⟩
      intro j hj hjb
      have hjne : j ≠ b+1 := by intro he; exact h (he ▸ hj)
      exact hmax j hj (by omega)

private theorem maximal (k n : Nat) (hk : 0 < k) :
    ∃ m, (∃ w, Free k n w ∧ count w n = m) ∧ m ≤ n ∧
      ∀ j, (∃ w, Free k n w ∧ count w n = j) → j ≤ n → j ≤ m := by
  apply largest (fun j => ∃ w, Free k n w ∧ count w n = j) n
  refine ⟨fun _ => false, ?_, ?_⟩
  · intro a d hd hp
    exact Bool.false_ne_true (hp 0 hk).2
  · induction n with
    | zero => rfl
    | succ n ih => simp [count, ih]

/-- Maximum occupancy of a k-AP-free subset of [0,n).
The degenerate k=0 case has no admissible word and is assigned zero. -/
noncomputable def r (k n : Nat) : Nat :=
  if hk : 0 < k then Classical.choose (maximal k n hk) else 0

theorem attained {k : Nat} (hk : 0 < k) (n : Nat) :
    ∃ w, Free k n w ∧ count w n = r k n := by
  simp only [r, hk, ↓reduceDIte]
  exact (Classical.choose_spec (maximal k n hk)).1

theorem bound {k n : Nat} {w : Word} (hw : Free k n w) :
    count w n ≤ r k n := by
  have hk : 0 < k := by
    apply Classical.byContradiction
    intro h
    exact hw 0 1 (by decide) (by intro i hi; omega)
  simp only [r, hk, ↓reduceDIte]
  exact (Classical.choose_spec (maximal k n hk)).2.2 _ ⟨w, hw, rfl⟩ (count_le w n)

theorem le_length (k n : Nat) : r k n ≤ n := by
  unfold r
  split
  · exact (Classical.choose_spec (maximal k n ‹0 < k›)).2.1
  · omega

theorem zero (k : Nat) : r k 0 = 0 := Nat.eq_zero_of_le_zero (le_length k 0)

theorem pos {k : Nat} (hk : 3 ≤ k) (n : Nat) (hn : 0 < n) : 0 < r k n := by
  let w : Word := fun i => decide (i = 0)
  have hw : Free k n w := by
    intro a d hd hp
    have h1 := (hp 1 (by omega)).2
    simp [w] at h1
    omega
  have hc : 0 < count w n := by
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.add_comm n 1, count_add]
      have : count w 1 = 1 := rfl
      omega
  exact Nat.lt_of_lt_of_le hc (bound hw)

private theorem extended {k m n : Nat} (hk : 0 < k) (h : m ≤ n) :
    ∃ w, Free k n w ∧ count w n = r k m ∧ count w m = r k m := by
  obtain ⟨w, hw, hc⟩ := attained hk m
  let v : Word := fun i => if i < m then w i else false
  have hv : Free k n v := by
    intro a d hd hp
    apply hw a d hd
    intro i hi
    have ht := (hp i hi).2
    simp [v] at ht
    exact ht
  have he : count v m = count w m := count_congr (fun i hi => by simp [v, hi])
  refine ⟨v, hv, ?_, he.trans hc⟩
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
  have hz : count (fun i => v (m+i)) j = 0 := by
    clear hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [count, ih]
      simp [v, Nat.not_lt.mpr (Nat.le_add_right m j)]
  rw [hj, count_add, hz, Nat.add_zero, he, hc]

theorem mono {k m n : Nat} (h : m ≤ n) : r k m ≤ r k n := by
  by_cases hk : 0 < k
  · obtain ⟨w, hw, hc, _⟩ := extended hk h
    rw [← hc]
    exact bound hw
  · simp [r, hk]

structure Cell where
  start : Nat
  step : Nat
  len : Nat

def Cell.atIndex (c : Cell) (i : Nat) : Nat := c.start + c.step*i

def Cell.Inside (c : Cell) (n : Nat) : Prop :=
  0 < c.step ∧ ∀ i, i < c.len → c.atIndex i < n

def Cell.occupancy (c : Cell) (w : Word) : Nat :=
  count (fun i => w (c.atIndex i)) c.len

/-- Extend an optimizer of the prefix by zero, preserving both occupancies. -/
theorem padded {k m n : Nat} (hk : 3 ≤ k) (h : m ≤ n) :
    ∃ w, Free k n w ∧ count w n = r k m ∧ (Cell.mk 0 1 m).occupancy w = r k m := by
  obtain ⟨w, hw, hn, hm⟩ := extended (k:=k) (by omega) h
  refine ⟨w, hw, hn, ?_⟩
  simpa [Cell.occupancy, Cell.atIndex] using hm

theorem restrict_free {k n : Nat} {w : Word} {c : Cell}
    (hw : Free k n w) (hc : c.Inside n) :
    Free k c.len (fun i => w (c.atIndex i)) := by
  intro a d hd hp
  apply hw (c.atIndex a) (c.step*d) (Nat.mul_pos hc.1 hd)
  intro i hi
  have he : c.atIndex a + c.step*d*i = c.atIndex (a + d*i) := by
    simp only [Cell.atIndex, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
  rw [he]
  exact ⟨hc.2 _ (hp i hi).1, (hp i hi).2⟩

theorem cell_bound {k n : Nat} {w : Word} {c : Cell}
    (hw : Free k n w) (hc : c.Inside n) : c.occupancy w ≤ r k c.len :=
  bound (restrict_free hw hc)

theorem sub (k m n : Nat) : r k (m+n) ≤ r k m + r k n := by
  by_cases hk : 0 < k
  · obtain ⟨w, hw, hc⟩ := attained hk (m+n)
    have h₁ : (Cell.mk 0 1 m).Inside (m+n) := by
      refine ⟨Nat.zero_lt_one, ?_⟩
      intro i hi
      simp [Cell.atIndex] at hi ⊢
      omega
    have h₂ : (Cell.mk m 1 n).Inside (m+n) := by
      refine ⟨Nat.zero_lt_one, ?_⟩
      intro i hi
      simp [Cell.atIndex] at hi ⊢
      exact hi
    have hleft := cell_bound hw h₁
    have hright := cell_bound hw h₂
    simp [Cell.occupancy, Cell.atIndex] at hleft hright
    rw [← hc, count_add]
    exact Nat.add_le_add hleft hright
  · simp [r, hk]

end Interval
