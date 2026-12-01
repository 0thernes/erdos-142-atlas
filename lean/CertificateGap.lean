import IntervalMaximum

/-! A finite block separates a linear certificate from the interval extremum. -/
namespace Erdos142Patched.CertificateGap

private theorem split_length (S : List Nat) (m : Nat) :
    (S.filter (· < m)).length + (S.filter (m ≤ ·)).length = S.length := by
  induction S with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x < m
    · simp [h, Nat.not_le_of_lt h, ih, Nat.succ_add]
    · simp [h, Nat.le_of_not_gt h, ← Nat.add_assoc, ih]

/-- Restricting an extremizer to two adjacent intervals gives subadditivity. -/
theorem r_subadditive {k : Nat} (hk : 1 ≤ k) (m n : Nat) :
    r k (m+n) ≤ r k m + r k n := by
  obtain ⟨S, hS, hlen⟩ := interval_r_attained hk (m+n)
  let left := S.filter (· < m)
  let right := S.filter (m ≤ ·)
  have inRight {x : Nat} (hx : x ∈ right) : x ∈ S ∧ m ≤ x := by
    simpa [right] using hx
  have hleft : IntervalAdmissible k m left := by
    refine ⟨List.filter_sublist.nodup hS.1, ?_, ?_⟩
    · intro x hx
      exact of_decide_eq_true (List.mem_filter.mp hx).2
    · intro a d hd allIn
      exact hS.2.2 a d hd fun i hi => (List.mem_filter.mp (allIn i hi)).1
  have hright : IntervalAdmissible k n (right.map (· - m)) := by
    refine ⟨List.pairwise_map.mpr (?_), ?_, ?_⟩
    · apply List.Pairwise.imp_of_mem _ (List.filter_sublist.nodup hS.1 : right.Nodup)
      intro a b ha hb hne
      have := (inRight ha).2
      have := (inRight hb).2
      dsimp
      omega
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have := hS.2.1 y (inRight hy).1
      have := (inRight hy).2
      omega
    · intro a d hd allIn
      apply hS.2.2 (m+a) d hd
      intro i hi
      obtain ⟨y, hy, heq⟩ := List.mem_map.mp (allIn i hi)
      have := (inRight hy).2
      have heq' : y = m+a+i*d := by omega
      exact heq' ▸ (inRight hy).1
  have smaller := Nat.add_le_add (interval_length_le_r _ _ _ hleft)
    (interval_length_le_r _ _ _ hright)
  simpa [List.length_map, left, right, split_length, hlen] using smaller

/-- A floor-affine bound gains at least `gain` in a block of length `block`. -/
theorem floor_gain {p q offset block gain : Nat} (hq : 0 < q)
    (slope : gain*q ≤ p*block) (n : Nat) :
    (p*n+offset)/q + gain ≤ (p*(n+block)+offset)/q := by
  apply (Nat.le_div_iff_mul_le hq).2
  rw [Nat.add_mul, Nat.mul_add]
  have product := Nat.div_mul_le_self (p*n+offset) q
  omega

/-- With the tabulated 211-site bound and a certified line, every interval
of length at least 211 has an additive gap of at least eleven. -/
theorem row_gap {p q offset : Nat} (hq : 0 < q) (slope : 54*q ≤ p*211)
    (cert : ∀ n, r 3 n ≤ (p*n+offset)/q) (block : r 3 211 ≤ 43) (n : Nat) :
    r 3 (n+211) + 11 ≤ (p*(n+211)+offset)/q := by
  have upper := r_subadditive (k := 3) (by decide) n 211
  have lower := floor_gain (offset := offset) hq slope n
  have := cert n
  omega

/-- Compare the unrounded upper certificates of Neon and Grok at four-term cutoff 22.
    The smaller asymptotic slope becomes at least as strong at length 34. -/
theorem cutoff22_affine_crossover (n : Nat) :
    16 * (13*n+178) ≤ 31 * (7*n+82) ↔ 34 ≤ n := by omega

/-- After rounding down to integers, strict improvement is permanent from 78.
    The two integer bounds are both 38 at length 77. -/
theorem cutoff22_strict_tail (N : Nat) :
    (∀ n, N ≤ n → (13*n+178)/31 < (7*n+82)/16) ↔ 78 ≤ N := by
  constructor
  · intro h
    by_cases below : N ≤ 77
    · have h77 := h 77 below
      omega
    · omega
  · intro h n hn
    by_cases large : 90 ≤ n
    · omega
    · have small : ∀ i : Fin 12,
          (13*(78+i.val)+178)/31 < (7*(78+i.val)+82)/16 := by decide
      let i : Fin 12 := ⟨n-78, by omega⟩
      have hi : 78+i.val = n := by dsimp [i]; omega
      simpa only [hi] using small i

/-- GR210 versus GR205 at cutoff 22, before rounding. Both lines equal
20 at length 34, and the GR210 line is smaller at all greater lengths. -/
theorem cutoff22_round5_affine (n : Nat) :
    (31 * (18*n+248) ≤ 43 * (13*n+178) ↔ 34 ≤ n) ∧
    (31 * (18*n+248) = 43 * (13*n+178) ↔ n = 34) := by
  constructor <;> constructor <;> intro h <;> omega

/-- The GR210 integer bound is at least as strong as GR205 at every length. -/
theorem cutoff22_round5_dominates (n : Nat) :
    (18*n+248)/43 ≤ (13*n+178)/31 := by omega

/-- The first strict integer improvement is at 65, from 33 to 32. -/
theorem cutoff22_round5_first_strict :
    (∀ n : Nat, n < 65 → (18*n+248)/43 = (13*n+178)/31) ∧
    (18*65+248)/43 = 32 ∧ (13*65+178)/31 = 33 := by
  constructor
  · intro n hn
    have small : ∀ i : Fin 65, (18*i.val+248)/43 = (13*i.val+178)/31 := by decide
    exact small ⟨n, hn⟩
  · decide

/-- Both integer bounds are 560 at 1324. At all greater lengths GR210
improves GR205 by at least one. -/
theorem cutoff22_round5_strict_tail (N : Nat) :
    (∀ n, N ≤ n → (18*n+248)/43 < (13*n+178)/31) ↔ 1325 ≤ N := by
  constructor
  · intro h
    by_cases below : N ≤ 1324
    · have atLastTie := h 1324 below
      omega
    · omega
  · intro h n hn
    omega

#print axioms cutoff22_round5_affine
#print axioms cutoff22_round5_dominates
#print axioms cutoff22_round5_first_strict
#print axioms cutoff22_round5_strict_tail

#print axioms cutoff22_affine_crossover
#print axioms cutoff22_strict_tail
#print axioms r_subadditive
#print axioms floor_gain
#print axioms row_gap

end Erdos142Patched.CertificateGap
