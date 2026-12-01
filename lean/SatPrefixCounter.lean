import Std

/-!
Semantics of the order-encoded prefix counters and interval clauses in
`grok-dossier/lab/r3_212/gen_cnf.py`. Indices of selected elements start at 1.
The counter stores only positive thresholds at most the prefix length and cap.
-/

namespace SatPrefixCounter

set_option autoImplicit false

def count (bits : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i + 1 => count bits i + (if bits (i + 1) then 1 else 0)

theorem count_le (bits : Nat → Bool) (i : Nat) : count bits i ≤ i := by
  induction i with
  | zero => exact Nat.le_refl 0
  | succ i ih => cases h : bits (i + 1) <;> simp [count, h] <;> omega

/-- Semantic interpretation of the generator's `c(i, v)`, including constants. -/
def cell (cap : Nat) (aux : Nat → Nat → Bool) (i v : Nat) : Prop :=
  v = 0 ∨ (v ≤ i ∧ v ≤ cap ∧ aux i v = true)

/-- The four emitted clauses, in generator order. -/
def gate (a b x z : Prop) : Prop :=
  (¬a ∨ z) ∧ (¬b ∨ ¬x ∨ z) ∧ (¬z ∨ a ∨ x) ∧ (¬z ∨ a ∨ b)

theorem gate_iff (a b x z : Prop) : gate a b x z ↔ (z ↔ a ∨ (b ∧ x)) := by
  unfold gate
  grind

def rows (bits : Nat → Bool) (aux : Nat → Nat → Bool) (n cap : Nat) : Prop :=
  ∀ i v, i < n → 0 < v → v ≤ i + 1 → v ≤ cap →
    gate (cell cap aux i v) (cell cap aux i (v - 1))
      (bits (i + 1) = true) (cell cap aux (i + 1) v)

private theorem count_step (bits : Nat → Bool) (i v : Nat) :
    v ≤ count bits (i + 1) ↔
      v ≤ count bits i ∨ (v - 1 ≤ count bits i ∧ bits (i + 1) = true) := by
  cases h : bits (i + 1) <;> simp [count, h] <;> omega

/-- Every satisfying auxiliary assignment gives the exact clipped prefix counts. -/
theorem rows_determine_cells {bits : Nat → Bool} {aux : Nat → Nat → Bool}
    {n cap : Nat} (h : rows bits aux n cap)
    {i : Nat} (hi : i ≤ n) (v : Nat) :
    cell cap aux i v ↔ v ≤ min (count bits i) cap := by
  induction i generalizing v with
  | zero => simp [cell, count] <;> omega
  | succ i ih =>
    by_cases hz : v = 0
    · simp [hz, cell]
    by_cases hc : v ≤ cap
    · by_cases hr : v ≤ i + 1
      · have recurrence := (gate_iff ..).mp (h i v (by omega) (by omega) hr hc)
        rw [recurrence, ih (by omega) v, ih (by omega) (v - 1)]
        have hprev : v - 1 ≤ cap := by omega
        simpa [Nat.le_min, hc, hprev] using (count_step bits i v).symm
      · have bound := count_le bits (i + 1)
        simp only [cell, Nat.le_min]
        omega
    · simp [cell, hz, hc, Nat.le_min]

def canonical (bits : Nat → Bool) (i v : Nat) : Bool := decide (v ≤ count bits i)

private theorem canonical_cell (bits : Nat → Bool) (i v cap : Nat) :
    cell cap (canonical bits) i v ↔ v ≤ min (count bits i) cap := by
  have bound := count_le bits i
  simp only [cell, canonical, decide_eq_true_eq, Nat.le_min]
  omega

/-- Every primary assignment extends to a model of the counter clauses. -/
theorem canonical_rows (bits : Nat → Bool) (n cap : Nat) :
    rows bits (canonical bits) n cap := by
  intro i v _ _ _ hc
  apply (gate_iff ..).mpr
  have hprev : v - 1 ≤ cap := by omega
  simpa [canonical_cell, Nat.le_min, hc, hprev] using count_step bits i v

/-- All interval clauses for [i+1,j], interpreted on a model of the counters. -/
theorem interval_clauses_iff {bits : Nat → Bool} {aux : Nat → Nat → Bool}
    {n cap : Nat} (h : rows bits aux n cap)
    {i j : Nat} (hi : i ≤ n) (hj : j ≤ n) (r : Nat) :
    (∀ v, v + r + 1 ≤ cap →
      cell cap aux j (v + r + 1) → cell cap aux i (v + 1)) ↔
      min (count bits j) cap ≤ count bits i + r := by
  simp only [rows_determine_cells h hi, rows_determine_cells h hj, Nat.le_min]
  constructor
  · intro all
    specialize all (count bits i)
    omega
  · intro bound v hcap hcount
    omega

/-- No selected triple with positive common difference lies in the interval [1,n]. -/
def avoidsTriples (bits : Nat → Bool) (n : Nat) : Prop :=
  ∀ a d, 0 < a → 0 < d → a + 2 * d ≤ n →
    ¬(bits a = true ∧ bits (a + d) = true ∧ bits (a + 2 * d) = true)

private theorem count_eq_zero_iff (bits : Nat → Bool) (i : Nat) :
    count bits i = 0 ↔ ∀ a, 0 < a → a ≤ i → bits a = false := by
  induction i with
  | zero =>
    simp only [count, Nat.le_zero, true_iff]
    intro a hpos hz
    omega
  | succ i ih =>
    have splitLast : (∀ a, 0 < a → a ≤ i + 1 → bits a = false) ↔
        (∀ a, 0 < a → a ≤ i → bits a = false) ∧ bits (i + 1) = false := by
      constructor
      · intro h
        exact ⟨fun a ha hi => h a ha (by omega), h (i + 1) (by omega) (by omega)⟩
      · rintro ⟨h, hlast⟩ a ha hi
        by_cases eqLast : a = i + 1
        · simpa [eqLast] using hlast
        · exact h a ha (by omega)
    rw [splitLast, ← ih]
    cases hb : bits (i + 1) <;> simp [count, hb]

/-- At cap zero the generator emits negative primary units for the first half. -/
def symmetry (bits : Nat → Bool) (aux : Nat → Nat → Bool) (n cap : Nat) : Prop :=
  if cap = 0 then ∀ a, 0 < a → a ≤ n / 2 → bits a = false
  else ¬cell cap aux (n / 2) (cap / 2 + 1)

private theorem symmetry_iff {bits : Nat → Bool} {aux : Nat → Nat → Bool}
    {n cap : Nat} (h : rows bits aux n cap) :
    symmetry bits aux n cap ↔ count bits (n / 2) ≤ cap / 2 := by
  unfold symmetry
  split
  · rename_i hzero
    subst cap
    rw [← count_eq_zero_iff]
    simp
  · rw [rows_determine_cells h (Nat.div_le_self ..)]
    omega

/-- Logical clause families of the generator before DIMACS serialization. -/
def encoding (bits : Nat → Bool) (aux : Nat → Nat → Bool)
    (n cap : Nat) (r : Nat → Nat) : Prop :=
  rows bits aux n cap ∧ avoidsTriples bits n ∧
    (∀ i j, i < j → j ≤ n → j - i < n →
      ∀ v, v + r (j - i) + 1 ≤ cap →
        cell cap aux j (v + r (j - i) + 1) → cell cap aux i (v + 1)) ∧
    cell cap aux n cap ∧ symmetry bits aux n cap

/-- Projection to the primary bits for every size, cap and input interval table. -/
theorem exists_extension_iff (bits : Nat → Bool) (n cap : Nat) (r : Nat → Nat) :
    (∃ aux, encoding bits aux n cap r) ↔
      avoidsTriples bits n ∧
        (∀ i j, i < j → j ≤ n → j - i < n →
          min (count bits j) cap ≤ count bits i + r (j - i)) ∧
        cap ≤ count bits n ∧ count bits (n / 2) ≤ cap / 2 := by
  constructor
  · rintro ⟨aux, hrows, hap, hinter, htotal, hhalf⟩
    refine ⟨hap, ?_, ?_⟩
    · intro i j hij hj hlen
      exact (interval_clauses_iff hrows (by omega) hj _).mp (hinter i j hij hj hlen)
    · rw [rows_determine_cells hrows (Nat.le_refl n)] at htotal
      rw [symmetry_iff hrows] at hhalf
      omega
  · rintro ⟨hap, hinter, htotal, hhalf⟩
    have hrows := canonical_rows bits n cap
    refine ⟨canonical bits, hrows, hap, ?_, ?_, ?_⟩
    · intro i j hij hj hlen
      exact (interval_clauses_iff hrows (by omega) hj _).mpr (hinter i j hij hj hlen)
    · rw [canonical_cell]
      omega
    · exact (symmetry_iff hrows).mpr hhalf

end SatPrefixCounter
