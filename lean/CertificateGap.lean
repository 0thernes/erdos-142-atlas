import CutoffWindow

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

/-- An additive constant in an all-word certificate vanishes in the limiting
density. No positivity assumption on the numerator is needed. -/
theorem density_upper_of_affine {k D a b p q C : Nat}
    (density : CutoffDensity.IsDensity k D a b)
    (cert : ∀ w, CutoffDensity.Admissible k D w → q*w.count true ≤ p*w.length+C) :
    a*q ≤ b*p := by
  let t := q*b+2
  obtain ⟨N, every⟩ := density.2 t (by dsimp [t]; omega)
  let n := N + (t*b)*C + 1
  obtain ⟨w, len, legal, low⟩ := (every n (by dsimp [n]; omega)).2
  have high := cert w legal
  rw [len] at high
  have bound : (t*(a*q))*n ≤ (t*(b*p) + q*b + 1)*n := calc
    (t*(a*q))*n = q*(t*(a*n)) := by ac_rfl
    _ ≤ q*(t*(b*w.count true)+b*n) := Nat.mul_le_mul_left q low
    _ = (t*b)*(q*w.count true) + (q*b)*n := by rw [Nat.mul_add]; ac_rfl
    _ ≤ (t*b)*(p*n+C) + (q*b)*n :=
      Nat.add_le_add_right (Nat.mul_le_mul_left (t*b) high) _
    _ = (t*(b*p) + q*b)*n + (t*b)*C := by
      rw [Nat.mul_add (t*b) (p*n) C, Nat.add_mul (t*(b*p)) (q*b) n]; ac_rfl
    _ ≤ (t*(b*p) + q*b)*n + n := Nat.add_le_add_left (by dsimp [n]; omega) _
    _ = (t*(b*p) + q*b + 1)*n := (Nat.succ_mul (t*(b*p)+q*b) n).symm
  have h := Nat.le_of_mul_le_mul_right bound (show 0 < n by dsimp [n]; omega)
  by_cases ok : a*q ≤ b*p
  · exact ok
  have inc := Nat.mul_le_mul_left t (show b*p+1 ≤ a*q by omega)
  rw [Nat.mul_succ] at inc
  dsimp [t] at h inc
  omega

/-- The eleven occupied residues of the period-27 word in GrokFinite.beta4_22_lower. -/
def four22Residues : List Nat := [0, 3, 11, 13, 14, 16, 17, 18, 23, 24, 25]

set_option maxRecDepth 20000 in
private theorem four22_modular : ∀ x : Fin 27, ∀ j : Fin 22,
    ¬ ∀ i : Fin 4, (x.val+i.val*(j.val+1))%27 ∈ four22Residues := by decide

/-- Every finite prefix of that word avoids four-term progressions with
positive step at most 22. Reduction modulo 27 links the finite check to all lengths. -/
theorem four22_period_admissible (n : Nat) :
    CutoffDensity.Admissible 4 22 (CutoffWindow.periodicWord four22Residues 27 n) := by
  intro x d pos small allIn
  apply four22_modular ⟨x%27, Nat.mod_lt _ (by decide)⟩ ⟨d-1, by omega⟩
  intro i
  have hit := (CutoffWindow.periodic_at.mp (allIn i)).2
  have step : d-1+1 = d := by omega
  simpa only [step, Nat.mod_add_mod] using hit

/-- The period witness supplies the lower endpoint internally. The upper
endpoint assumes precisely the all-word certificate with offset 318. -/
theorem four22_density_bracket {a b : Nat} (density : CutoffDensity.IsDensity 4 22 a b)
    (cert : ∀ w, CutoffDensity.Admissible 4 22 w → 55*w.count true ≤ 23*w.length+318) :
    11*b ≤ 27*a ∧ 55*a ≤ 23*b := by
  have bound : ∀ x ∈ four22Residues, x < 27 := by
    intro x hx
    simp [four22Residues] at hx
    omega
  have lower := CutoffWindow.density_lower_of_period (by decide : 0 < 27)
    (by decide : four22Residues.Nodup) bound four22_period_admissible density
  have upper := density_upper_of_affine density cert
  change b*11 ≤ a*27 at lower
  omega

/-- Exact rational improvement over the previous slope and width above the
periodic lower endpoint. Both constants are positive. -/
theorem four22_bracket_arithmetic :
    (23/55 : Rat) < 18/43 ∧ (18/43 : Rat) - 23/55 = 1/2365 ∧
    (11/27 : Rat) < 23/55 ∧ (23/55 : Rat) - 11/27 = 16/1485 := by decide +kernel

#print axioms density_upper_of_affine
#print axioms four22_period_admissible
#print axioms four22_density_bracket
#print axioms four22_bracket_arithmetic

#print axioms cutoff22_affine_crossover
#print axioms cutoff22_strict_tail
#print axioms r_subadditive
#print axioms floor_gain
#print axioms row_gap

/-- Compare the 23/55 and 18/43 certificate lines at cutoff 22. Both equal
20 at length 34. The unrounded 23/55 line is strictly smaller thereafter. -/
theorem cutoff22_23_55_affine (n : Nat) :
    (43 * (23*n+318) ≤ 55 * (18*n+248) ↔ 34 ≤ n) ∧
    (43 * (23*n+318) = 55 * (18*n+248) ↔ n = 34) := by
  constructor <;> constructor <;> intro h <;> omega

/-- The first integer improvement over GR210 occurs at 77, from 38 to 37. -/
theorem cutoff22_23_55_first_strict :
    (∀ n : Nat, n < 77 → (23*n+318)/55 = (18*n+248)/43) ∧
    (23*77+318)/55 = 37 ∧ (18*77+248)/43 = 38 := by
  constructor
  · intro n hn
    have small : ∀ i : Fin 77, (23*i.val+318)/55 = (18*i.val+248)/43 := by decide
    exact small ⟨n, hn⟩
  · decide

/-- The 23/55 integer bound is at least as strong as GR210 at every length. -/
theorem cutoff22_23_55_dominates (n : Nat) :
    (23*n+318)/55 ≤ (18*n+248)/43 := by
  by_cases early : n < 77
  · exact Nat.le_of_eq (cutoff22_23_55_first_strict.1 n early)
  · omega

/-- The last tie is 986 at length 2344. At every greater length the
23/55 integer bound improves the 18/43 bound by at least one. -/
theorem cutoff22_23_55_strict_tail (N : Nat) :
    (∀ n, N ≤ n → (23*n+318)/55 < (18*n+248)/43) ↔ 2345 ≤ N := by
  constructor
  · intro h
    by_cases below : N ≤ 2344
    · have atLastTie := h 2344 below
      omega
    · omega
  · intro h n hn
    omega

/-- The 20 occupied sites from row 34 of grok-dossier/lab/g2_k4.jsonl.
    The deposited coordinates start at one, while list indexing starts at zero. -/
def cutoff22Witness34 : List Bool :=
  (List.range 34).map fun i =>
    [1, 2, 3, 5, 6, 8, 9, 14, 15, 16, 18, 19, 25, 26, 27, 29, 30, 32, 33, 34].contains (i+1)

/-- The deposited word attains weight 20 in a legal 34-site interval. -/
theorem cutoff22_witness34 :
    cutoff22Witness34.length = 34 ∧ cutoff22Witness34.count true = 20 ∧
    CutoffDensity.Admissible 4 22 cutoff22Witness34 := by
  refine ⟨by decide, by decide, ?_⟩
  intro start d hd hD hall
  have first : cutoff22Witness34[start]? = some true := by simpa using hall (0 : Fin 4)
  have hs : start < 34 := by
    simpa [cutoff22Witness34] using (List.getElem?_eq_some_iff.mp first).1
  have checked : ∀ a : Fin 34, ∀ e : Fin 23, 0 < e.val →
      ¬ ∀ j : Fin 4, cutoff22Witness34[a.val + j.val * e.val]? = some true := by decide
  exact checked ⟨start, hs⟩ ⟨d, by omega⟩ hd hall

/-- A fixed-slope cutoff-22 upper bound covering every admissible word of every length. -/
def Cutoff22LineHolds (p q c : Nat) : Prop :=
  ∀ n (w : List Bool), w.length = n → CutoffDensity.Admissible 4 22 w →
    q * w.count true ≤ p * n + c

theorem cutoff22_intercept_necessary {p q c : Nat} (bound : Cutoff22LineHolds p q c) :
    q * 20 ≤ p * 34 + c := by
  obtain ⟨len, weight, legal⟩ := cutoff22_witness34
  simpa only [weight] using bound 34 cutoff22Witness34 len legal

private theorem cutoff22_sharp_intercept {p q C : Nat} (touch : q * 20 = p * 34 + C)
    (bound : Cutoff22LineHolds p q C) (c : Nat) : Cutoff22LineHolds p q c ↔ C ≤ c := by
  constructor
  · intro other
    have h := cutoff22_intercept_necessary other
    omega
  · intro le n w len legal
    exact Nat.le_trans (bound n w len legal) (Nat.add_le_add_left le (p*n))

/-- Given each computational upper certificate, its intercept is the least
    possible at that slope. Each implication uses just its own certificate. -/
theorem cutoff22_four_sharp_intercepts (c : Nat) :
    (Cutoff22LineHolds 7 16 82 → (Cutoff22LineHolds 7 16 c ↔ 82 ≤ c)) ∧
    (Cutoff22LineHolds 13 31 178 → (Cutoff22LineHolds 13 31 c ↔ 178 ≤ c)) ∧
    (Cutoff22LineHolds 18 43 248 → (Cutoff22LineHolds 18 43 c ↔ 248 ≤ c)) ∧
    (Cutoff22LineHolds 23 55 318 → (Cutoff22LineHolds 23 55 c ↔ 318 ≤ c)) := by
  exact ⟨fun h => cutoff22_sharp_intercept (by decide) h c,
    fun h => cutoff22_sharp_intercept (by decide) h c,
    fun h => cutoff22_sharp_intercept (by decide) h c,
    fun h => cutoff22_sharp_intercept (by decide) h c⟩

#print axioms cutoff22_witness34
#print axioms cutoff22_intercept_necessary
#print axioms cutoff22_four_sharp_intercepts
#print axioms cutoff22_23_55_affine
#print axioms cutoff22_23_55_first_strict
#print axioms cutoff22_23_55_dominates
#print axioms cutoff22_23_55_strict_tail


end Erdos142Patched.CertificateGap
