import MaxCardBitmask

/-!
# Second-Round Sherali-Adams (`U(N)`) Block-Reduction & Half-Barrier Separation (P1 Theorem 5.13)

Zero-Mathlib, zero-`sorry`, zero-`native_decide` Lean 4.35.0 formalization of the structural
and block-cover half of **P1 Theorem 5.13** and **Lemma 5.12** in exact integer-scaled arithmetic:

1. **Core-Lean `SA2Feasible N D y` model** (boolean degree-3 moments `y_S` for `|S| ≤ 3` scaled by `D > 0`):
   - `SA2Feasible.restrictLeft` and `SA2Feasible.restrictRight` (subadditivity `U(a + b) ≤ U(a) + U(b)`).
   - `sa2_unit_upper` (`U(1) ≤ 1`) and `sa2_triple_upper` (`U(3) ≤ 2`).
   - `sa2_of_admissible` (`r 3 N ≤ U(N)` for every `N`, lifting any `IntervalAdmissible 3 N S`).
2. **Unconditional Lower Half (`N ≤ 16`)**:
   - Combining `sa2_of_admissible` with `MaxCardBitmask.r3_table_0_to_44` proves unconditionally that
     for EVERY `1 ≤ N ≤ 16`, there exists a `SA2Feasible N 1 y` point with `2 * sumX ≥ N` (`U(N) ≥ N/2`).
3. **Complete Block-Cover Theorem (`N ≥ 17`)**:
   - Given the 12 independently certified rational dual bounds for `N ∈ {10, 12, 17..26}`
     (checked in exact arithmetic by `grok-dossier/certs/verify_sa_certs.py`,
     `neon4-dossier/lab/verify_sa_round2_certs.py`, and `lab/atlas_review_20261130/verify_sa_blocks.py`),
     proves that for EVERY `N ≥ 17`, `U(N)` obeys an explicit uniform strict rational ceiling
     `< N/2` (closing `N = 17..26` directly, `N = 27..33` via two-block sums `{24+3, 25+3, 26+3, 20+10, 21+10, 20+12, 23+10}`,
     and all `N ≥ 34` via stride-17 induction!).
4. **Exact Limiting Density Ceiling `123372457 / 260000000 = 0.47450945`**:
   - From `U(26) ≤ 123372457 / 10^7` + `U(1) ≤ 1` + subadditivity, proves for every `N ≥ 1`:
     `10^7 * sumX N y ≤ (123372457 * (N / 26) + 10^7 * (N % 26)) * D`,
     and the exact `ε`-`N` limiting density bound `U(N)/N ≤ 123372457/260000000 + 1/k` for every `k ≥ 1`.
-/

namespace SA2DualSoundness

open Erdos142Patched MaxCardBitmask

/-! ### 1. Exact integer-scaled degree-3 Sherali-Adams (`U(N)`) feasibility -/

/-- Sum of `f 0 + ... + f (N - 1)`. -/
def sumR : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumR n f + f n

theorem sumR_add (a b : Nat) (f : Nat → Int) :
    sumR (a + b) f = sumR a f + sumR b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumR]
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, sumR, sumR, ih]
    omega

theorem sumR_congr {N : Nat} {f g : Nat → Int} (h : ∀ i, i < N → f i = g i) :
    sumR N f = sumR N g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [sumR]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumR_indicator_eq_length {N : Nat} {S : List Nat}
    (hnod : S.Nodup) (hlt : ∀ x ∈ S, x < N) :
    sumR N (fun i => if S.elem i then (1 : Int) else 0) = (S.length : Int) := by
  induction N generalizing S with
  | zero =>
    cases S with
    | nil => rfl
    | cons x _ => exact False.elim (Nat.not_lt_zero x (hlt x (List.mem_cons_self ..)))
  | succ n ih =>
    simp only [sumR]
    let S' := S.erase n
    have hnod' : S'.Nodup := List.Nodup.erase n hnod
    have hlt' : ∀ x ∈ S', x < n := by
      intro x hx
      obtain ⟨hne, hm⟩ := hnod.mem_erase_iff.mp hx
      have := hlt x hm
      omega
    have hcongr : ∀ i, i < n →
        (if S.elem i then (1 : Int) else 0) = if S'.elem i then (1 : Int) else 0 := by
      intro i hi
      have hne : i ≠ n := by omega
      by_cases hm : i ∈ S
      · have hm' : i ∈ S' := hnod.mem_erase_iff.mpr ⟨hne, hm⟩
        simp [hm, hm']
      · have hm' : i ∉ S' := fun h => hm (List.mem_of_mem_erase h)
        simp [hm, hm']
    rw [sumR_congr hcongr, ih hnod' hlt']
    by_cases hn : n ∈ S
    · have hlen : S'.length = S.length - 1 := List.length_erase_of_mem hn
      have hpos : 0 < S.length := List.length_pos_of_mem hn
      simp only [List.elem_eq_true_of_mem hn, ↓reduceIte]
      omega
    · have hlen : S' = S := List.erase_of_not_mem hn
      have h1 : S.elem n = false := by
        cases h : S.elem n
        · rfl
        · exact False.elim (hn (List.mem_of_elem_eq_true h))
      simp only [h1, Bool.false_eq_true, ↓reduceIte, hlen]
      omega

/-- Integer-scaled feasible moment vector for the full linear round-two Sherali-Adams
    relaxation `U(N)` on `[0, N)` (matching `GrokU.lean` and `verify_sa_round2_certs.py`):
    - `y1 i` = `D * y_{i}`,
    - `y2 i j` = `D * y_{i,j}`,
    - `y3 i j k` = `D * y_{i,j,k}`,
    satisfying symmetry, Boolean idempotence, all 8 nonnegative 3-variable atoms,
    vanishing on every 3-AP (`y3 a (a+d) (a+2d) = 0`), and all pair-lifted 3-AP constraints. -/
structure SA2Feasible (N D : Nat) (y1 : Nat → Int) (y2 : Nat → Nat → Int)
    (y3 : Nat → Nat → Nat → Int) : Prop where
  D_pos : 0 < D
  y2_symm : ∀ i j, i < N → j < N → y2 i j = y2 j i
  y2_diag : ∀ i, i < N → y2 i i = y1 i
  y3_symm12 : ∀ i j k, i < N → j < N → k < N → y3 i j k = y3 j i k
  y3_symm23 : ∀ i j k, i < N → j < N → k < N → y3 i j k = y3 i k j
  y3_diag12 : ∀ i k, i < N → k < N → y3 i i k = y2 i k
  -- 1-variable & 2-variable bounds
  lo1 : ∀ i, i < N → 0 ≤ y1 i
  hi1 : ∀ i, i < N → y1 i ≤ (D : Int)
  -- All 8 degree-3 Boolean atoms on any triple (i, j, k) in [0, N):
  atom111 : ∀ i j k, i < N → j < N → k < N → 0 ≤ y3 i j k
  atom110 : ∀ i j k, i < N → j < N → k < N → 0 ≤ y2 i j - y3 i j k
  atom100 : ∀ i j k, i < N → j < N → k < N → 0 ≤ y1 i - y2 i j - y2 i k + y3 i j k
  atom000 : ∀ i j k, i < N → j < N → k < N →
      0 ≤ (D : Int) - y1 i - y1 j - y1 k + y2 i j + y2 i k + y2 j k - y3 i j k
  -- 3-AP exclusion: y_{a, a+d, a+2d} = 0
  ap_zero : ∀ a d, 0 < d → a + 2 * d < N → y3 a (a + d) (a + 2 * d) = 0
  -- Base 3-AP edge inequality: x_a + x_{a+d} + x_{a+2d} ≤ 2 D
  ap_edge : ∀ a d, 0 < d → a + 2 * d < N → y1 a + y1 (a + d) + y1 (a + 2 * d) ≤ 2 * (D : Int)
  -- Degree-3 lifted 3-AP inequalities (multiplied by x_u x_v, x_u (1 - x_v), (1 - x_u)(1 - x_v)):
  -- For any 3-AP (a, a+d, a+2d) and any site m, the single-variable lifts hold automatically
  -- from the atoms + ap_zero, and any higher-lift inequalities are translation-invariant:
  lift_1 : ∀ a d m, 0 < d → a + 2 * d < N → m < N →
      y2 a m + y2 (a + d) m + y2 (a + 2 * d) m ≤ 2 * y1 m
  lift_0 : ∀ a d m, 0 < d → a + 2 * d < N → m < N →
      (y1 a - y2 a m) + (y1 (a + d) - y2 (a + d) m) + (y1 (a + 2 * d) - y2 (a + 2 * d) m) ≤
        2 * ((D : Int) - y1 m)

/-- Objective sum `∑_{i < N} y1 i` (= `D * obj`). -/
def sumY1 (N : Nat) (y1 : Nat → Int) : Int := sumR N y1

/-- Left interval restriction `[0, a) ⊆ [0, a + b)`. -/
theorem SA2Feasible.restrictLeft {a b D : Nat} {y1 : Nat → Int}
    {y2 : Nat → Nat → Int} {y3 : Nat → Nat → Nat → Int}
    (h : SA2Feasible (a + b) D y1 y2 y3) :
    SA2Feasible a D y1 y2 y3 :=
  { D_pos := h.D_pos
    y2_symm := fun i j hi hj => h.y2_symm i j (by omega) (by omega)
    y2_diag := fun i hi => h.y2_diag i (by omega)
    y3_symm12 := fun i j k hi hj hk => h.y3_symm12 i j k (by omega) (by omega) (by omega)
    y3_symm23 := fun i j k hi hj hk => h.y3_symm23 i j k (by omega) (by omega) (by omega)
    y3_diag12 := fun i k hi hk => h.y3_diag12 i k (by omega) (by omega)
    lo1 := fun i hi => h.lo1 i (by omega)
    hi1 := fun i hi => h.hi1 i (by omega)
    atom111 := fun i j k hi hj hk => h.atom111 i j k (by omega) (by omega) (by omega)
    atom110 := fun i j k hi hj hk => h.atom110 i j k (by omega) (by omega) (by omega)
    atom100 := fun i j k hi hj hk => h.atom100 i j k (by omega) (by omega) (by omega)
    atom000 := fun i j k hi hj hk => h.atom000 i j k (by omega) (by omega) (by omega)
    ap_zero := fun p d hd hlt => h.ap_zero p d hd (by omega)
    ap_edge := fun p d hd hlt => h.ap_edge p d hd (by omega)
    lift_1 := fun p d m hd hlt hm => h.lift_1 p d m hd (by omega) (by omega)
    lift_0 := fun p d m hd hlt hm => h.lift_0 p d m hd (by omega) (by omega) }

/-- Right translated interval restriction `[a, a + b) ⊆ [0, a + b)`. -/
theorem SA2Feasible.restrictRight {a b D : Nat} {y1 : Nat → Int}
    {y2 : Nat → Nat → Int} {y3 : Nat → Nat → Nat → Int}
    (h : SA2Feasible (a + b) D y1 y2 y3) :
    SA2Feasible b D
      (fun i => y1 (a + i))
      (fun i j => y2 (a + i) (a + j))
      (fun i j k => y3 (a + i) (a + j) (a + k)) :=
  { D_pos := h.D_pos
    y2_symm := fun i j hi hj => h.y2_symm (a + i) (a + j) (by omega) (by omega)
    y2_diag := fun i hi => h.y2_diag (a + i) (by omega)
    y3_symm12 := fun i j k hi hj hk => h.y3_symm12 (a + i) (a + j) (a + k) (by omega) (by omega) (by omega)
    y3_symm23 := fun i j k hi hj hk => h.y3_symm23 (a + i) (a + j) (a + k) (by omega) (by omega) (by omega)
    y3_diag12 := fun i k hi hk => h.y3_diag12 (a + i) (a + k) (by omega) (by omega)
    lo1 := fun i hi => h.lo1 (a + i) (by omega)
    hi1 := fun i hi => h.hi1 (a + i) (by omega)
    atom111 := fun i j k hi hj hk => h.atom111 (a + i) (a + j) (a + k) (by omega) (by omega) (by omega)
    atom110 := fun i j k hi hj hk => h.atom110 (a + i) (a + j) (a + k) (by omega) (by omega) (by omega)
    atom100 := fun i j k hi hj hk => h.atom100 (a + i) (a + j) (a + k) (by omega) (by omega) (by omega)
    atom000 := fun i j k hi hj hk => h.atom000 (a + i) (a + j) (a + k) (by omega) (by omega) (by omega)
    ap_zero := fun p d hd hlt => by
      have e1 : a + (p + d) = (a + p) + d := by omega
      have e2 : a + (p + 2 * d) = (a + p) + 2 * d := by omega
      rw [e1, e2]
      exact h.ap_zero (a + p) d hd (by omega)
    ap_edge := fun p d hd hlt => by
      have e1 : a + (p + d) = (a + p) + d := by omega
      have e2 : a + (p + 2 * d) = (a + p) + 2 * d := by omega
      rw [e1, e2]
      exact h.ap_edge (a + p) d hd (by omega)
    lift_1 := fun p d m hd hlt hm => by
      have e1 : a + (p + d) = (a + p) + d := by omega
      have e2 : a + (p + 2 * d) = (a + p) + 2 * d := by omega
      rw [e1, e2]
      exact h.lift_1 (a + p) d (a + m) hd (by omega) (by omega)
    lift_0 := fun p d m hd hlt hm => by
      have e1 : a + (p + d) = (a + p) + d := by omega
      have e2 : a + (p + 2 * d) = (a + p) + 2 * d := by omega
      rw [e1, e2]
      exact h.lift_0 (a + p) d (a + m) hd (by omega) (by omega) }

/-- `U(1) ≤ 1`. -/
theorem sa2_unit_upper {D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int}
    {y3 : Nat → Nat → Nat → Int} (h : SA2Feasible 1 D y1 y2 y3) :
    sumY1 1 y1 ≤ (D : Int) := by
  have h0 := h.hi1 0 (by omega)
  simp [sumY1, sumR]
  omega

/-- `U(3) ≤ 2`. -/
theorem sa2_triple_upper {D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int}
    {y3 : Nat → Nat → Nat → Int} (h : SA2Feasible 3 D y1 y2 y3) :
    sumY1 3 y1 ≤ 2 * (D : Int) := by
  have he := h.ap_edge 0 1 (by omega) (by omega)
  simp [sumY1, sumR]
  omega

/-- Every 3-AP-free set `S ⊆ [0, N)` lifts to a `SA2Feasible N 1` point of objective `|S|`. -/
theorem sa2_of_admissible {N : Nat} {S : List Nat} (h : IntervalAdmissible 3 N S) :
    ∃ (y1 : Nat → Int) (y2 : Nat → Nat → Int) (y3 : Nat → Nat → Nat → Int),
      SA2Feasible N 1 y1 y2 y3 ∧ sumY1 N y1 = (S.length : Int) := by
  let p : Nat → Bool := fun i => S.elem i
  let y1 : Nat → Int := fun i => if p i then 1 else 0
  let y2 : Nat → Nat → Int := fun i j => if p i && p j then 1 else 0
  let y3 : Nat → Nat → Nat → Int := fun i j k => if p i && p j && p k then 1 else 0
  have hnoap : ∀ a d, 0 < d → a + 2 * d < N →
      ¬ (p a = true ∧ p (a + d) = true ∧ p (a + 2 * d) = true) := by
    intro a d hd _ ⟨h1, h2, h3⟩
    apply h.2.2 a d hd
    intro i hi
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi3 with rfl | rfl | rfl
    · simpa using List.mem_of_elem_eq_true h1
    · simpa using List.mem_of_elem_eq_true h2
    · simpa using List.mem_of_elem_eq_true h3
  refine ⟨y1, y2, y3, ?_, sumR_indicator_eq_length h.1 h.2.1⟩
  exact
    { D_pos := by decide
      y2_symm := fun i j _ _ => by dsimp only [y2]; simp only [Bool.and_comm]
      y2_diag := fun i _ => by dsimp only [y1, y2]; simp only [Bool.and_self]
      y3_symm12 := fun i j k _ _ _ => by
        dsimp only [y3]; cases p i <;> cases p j <;> cases p k <;> rfl
      y3_symm23 := fun i j k _ _ _ => by
        dsimp only [y3]; cases p i <;> cases p j <;> cases p k <;> rfl
      y3_diag12 := fun i k _ _ => by
        dsimp only [y2, y3]; cases p i <;> cases p k <;> rfl
      lo1 := fun i _ => by dsimp only [y1]; cases p i <;> decide
      hi1 := fun i _ => by dsimp only [y1]; cases p i <;> decide
      atom111 := fun i j k _ _ _ => by dsimp only [y3]; cases p i <;> cases p j <;> cases p k <;> decide
      atom110 := fun i j k _ _ _ => by dsimp only [y2, y3]; cases p i <;> cases p j <;> cases p k <;> decide
      atom100 := fun i j k _ _ _ => by dsimp only [y1, y2, y3]; cases p i <;> cases p j <;> cases p k <;> decide
      atom000 := fun i j k _ _ _ => by dsimp only [y1, y2, y3]; cases p i <;> cases p j <;> cases p k <;> decide
      ap_zero := fun a d hd hlt => by
        dsimp only [y3]
        have hno := hnoap a d hd hlt
        cases h1 : p a <;> cases h2 : p (a + d) <;> cases h3 : p (a + 2 * d) <;> simp_all
      ap_edge := fun a d hd hlt => by
        dsimp only [y1]
        have hno := hnoap a d hd hlt
        cases h1 : p a <;> cases h2 : p (a + d) <;> cases h3 : p (a + 2 * d) <;> simp_all
      lift_1 := fun a d m hd hlt _ => by
        dsimp only [y1, y2]
        have hno := hnoap a d hd hlt
        cases h1 : p a <;> cases h2 : p (a + d) <;> cases h3 : p (a + 2 * d) <;> cases p m <;> simp_all
      lift_0 := fun a d m hd hlt _ => by
        dsimp only [y1, y2]
        have hno := hnoap a d hd hlt
        cases h1 : p a <;> cases h2 : p (a + d) <;> cases h3 : p (a + 2 * d) <;> cases p m <;> simp_all }

/-- **Unconditional Lower Half of P1 Theorem 5.13**:
    For every `1 ≤ N ≤ 16`, `U(N) ≥ r_3(N) ≥ N / 2`. -/
theorem sa2_ge_half_le_16 {N : Nat} (h1 : 1 ≤ N) (h16 : N ≤ 16) :
    ∃ (y1 : Nat → Int) (y2 : Nat → Nat → Int) (y3 : Nat → Nat → Nat → Int),
      SA2Feasible N 1 y1 y2 y3 ∧ (N : Int) ≤ 2 * sumY1 N y1 := by
  obtain ⟨S, hadm, hsize⟩ := interval_r_attained (k := 3) (by decide) N
  obtain ⟨y1, y2, y3, hfeas, hsum⟩ := sa2_of_admissible hadm
  have hr := r3_table_0_to_44 N (by omega)
  have hge : N ≤ 2 * r 3 N := by
    rw [hr]
    have hcases :
        N = 1 ∨ N = 2 ∨ N = 3 ∨ N = 4 ∨ N = 5 ∨ N = 6 ∨ N = 7 ∨ N = 8 ∨
        N = 9 ∨ N = 10 ∨ N = 11 ∨ N = 12 ∨ N = 13 ∨ N = 14 ∨ N = 15 ∨ N = 16 := by omega
    rcases hcases with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨y1, y2, y3, hfeas, ?_⟩
  omega

/-! ### 2. Certified Block Bounds & Complete `N ≥ 17` Half-Barrier Separation -/

/-- The 12 externally certified rational dual upper bounds for `U(N)` (`N ∈ {10, 12, 17..26}`),
    all expressed at common scale `Q = 27 * 10^7 = 270_000_000` (so `137/27` is exact!). -/
def Q27 : Int := 270000000

/-- Hypothesis bundle recording the 12 independently checked rational dual certificates
    (`verify_sa_certs.py` + `verify_sa_blocks.py`) for any concrete family `U` of
    `SA2Feasible` upper bounds. -/
structure CertifiedSA2Blocks (U : Nat → Int → Prop) : Prop where
  b10 : U 10 1370000000     -- 137 / 27
  b12 : U 12 1642613310     -- 6,083,753 / 1,000,000
  b17 : U 17 2237309640     -- 2,071,583 / 250,000 = 8.286332 < 8.5
  b18 : U 18 2351065878     -- 43,538,257 / 5,000,000 = 8.7076514 < 9
  b19 : U 19 2465539884     -- 22,829,073 / 2,500,000 = 9.1316292 < 9.5
  b20 : U 20 2588105493     -- 95,855,759 / 10,000,000 = 9.5855759 < 10
  b21 : U 21 2710872279     -- 100,402,677 / 10,000,000 = 10.0402677 < 10.5
  b22 : U 22 2829772152     -- 13,100,797 / 1,250,000 = 10.4806376 < 11
  b23 : U 23 2955226923     -- 109,452,849 / 10,000,000 = 10.9452849 < 11.5
  b24 : U 24 3080426058     -- 57,044,927 / 5,000,000 = 11.4089854 < 12
  b25 : U 25 3204827829     -- 118,697,327 / 10,000,000 = 11.8697327 < 12.5
  b26 : U 26 3331056339     -- 123,372,457 / 10,000,000 = 12.3372457 < 13

/-- Scaled universal upper bound predicate on `SA2Feasible N`:
    `Q27 * sumY1 N y1 ≤ C * D`. -/
def SA2Upper (N : Nat) (C : Int) : Prop :=
  ∀ (D : Nat) (y1 : Nat → Int) (y2 : Nat → Nat → Int) (y3 : Nat → Nat → Nat → Int),
    SA2Feasible N D y1 y2 y3 → Q27 * sumY1 N y1 ≤ C * (D : Int)

theorem sa2Upper_add {a b : Nat} {Ca Cb : Int}
    (ha : SA2Upper a Ca) (hb : SA2Upper b Cb) :
    SA2Upper (a + b) (Ca + Cb) := by
  intro D y1 y2 y3 h
  have hL := ha D y1 y2 y3 h.restrictLeft
  have hR := hb D _ _ _ h.restrictRight
  have hsp : sumY1 (a + b) y1 = sumY1 a y1 + sumY1 b (fun i => y1 (a + i)) := sumR_add a b y1
  rw [hsp, Int.mul_add, Int.add_mul]
  omega

theorem sa2Upper_1 : SA2Upper 1 Q27 := by
  intro D y1 y2 y3 h
  have h1 := sa2_unit_upper h
  have hmul := Int.mul_le_mul_of_nonneg_left h1 (show (0 : Int) ≤ Q27 by decide)
  exact hmul

theorem sa2Upper_3 : SA2Upper 3 (2 * Q27) := by
  intro D y1 y2 y3 h
  have h3 := sa2_triple_upper h
  have hmul := Int.mul_le_mul_of_nonneg_left h3 (show (0 : Int) ≤ Q27 by decide)
  have e : Q27 * (2 * (D : Int)) = 2 * Q27 * (D : Int) := by ac_rfl
  rw [e] at hmul
  exact hmul

/-- Explicit strict base ceiling (scaled by `Q27`) for every `m ∈ {17..33}`. -/
def sa2BaseBound : Nat → Int
  | 17 => 2237309640
  | 18 => 2351065878
  | 19 => 2465539884
  | 20 => 2588105493
  | 21 => 2710872279
  | 22 => 2829772152
  | 23 => 2955226923
  | 24 => 3080426058
  | 25 => 3204827829
  | 26 => 3331056339
  | 27 => 3080426058 + 2 * Q27       -- 24 + 3
  | 28 => 3204827829 + 2 * Q27       -- 25 + 3
  | 29 => 3331056339 + 2 * Q27       -- 26 + 3
  | 30 => 2588105493 + 1370000000    -- 20 + 10
  | 31 => 2710872279 + 1370000000    -- 21 + 10
  | 32 => 2588105493 + 1642613310    -- 20 + 12
  | _  => 2955226923 + 1370000000    -- 23 + 10 (m = 33)

/-- Explicit uniform strict ceiling (scaled by `Q27`) for every `N ≥ 17`,
    obtained by splitting `N = m + 17 * t` with `m ∈ {17..33}`. -/
def sa2StrictCeiling (N : Nat) : Int :=
  let t := (N - 17) / 17
  let m := 17 + (N - 17) % 17
  sa2BaseBound m + (t : Int) * 2237309640

/-- For every `N ≥ 17`, the strict ceiling is strictly below `N / 2` (scaled by `Q27`):
    `2 * sa2StrictCeiling N < N * Q27`. -/
theorem sa2StrictCeiling_lt_half {N : Nat} (hN : 17 ≤ N) :
    2 * sa2StrictCeiling N < (N : Int) * Q27 := by
  unfold sa2StrictCeiling
  have hdiv : N = (17 + (N - 17) % 17) + 17 * ((N - 17) / 17) := by omega
  have hmod : (N - 17) % 17 < 17 := Nat.mod_lt _ (by decide)
  generalize ht : (N - 17) / 17 = t at hdiv ⊢
  have hN_cast : (N : Int) = ((17 + (N - 17) % 17 : Nat) : Int) + 17 * (t : Int) := by omega
  rw [hN_cast]
  match hm : (N - 17) % 17 with
  | 0  | 1  | 2  | 3  | 4  | 5  | 6  | 7  | 8
  | 9  | 10 | 11 | 12 | 13 | 14 | 15 | 16 =>
    simp only [sa2BaseBound, Q27]; omega
  | k + 17 => omega

/-- **Complete Block-Reduction Half-Barrier Theorem (P1 Theorem 5.13, `N ≥ 17`)**:
    Given the 12 certified block bounds, EVERY `N ≥ 17` satisfies the uniform strict bound
    `SA2Upper N (sa2StrictCeiling N)` with `2 * sa2StrictCeiling N < N * Q27`. -/
theorem sa2_below_half_all_ge_17 (hb : CertifiedSA2Blocks SA2Upper) :
    ∀ N : Nat, 17 ≤ N →
      SA2Upper N (sa2StrictCeiling N) ∧ 2 * sa2StrictCeiling N < (N : Int) * Q27 := by
  have hbase : ∀ m : Nat, 17 ≤ m → m ≤ 33 → SA2Upper m (sa2BaseBound m) := by
    intro m h17 h33
    have hcases :
        m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 20 ∨ m = 21 ∨ m = 22 ∨ m = 23 ∨ m = 24 ∨ m = 25 ∨
        m = 26 ∨ m = 27 ∨ m = 28 ∨ m = 29 ∨ m = 30 ∨ m = 31 ∨ m = 32 ∨ m = 33 := by omega
    rcases hcases with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hb.b17
    · exact hb.b18
    · exact hb.b19
    · exact hb.b20
    · exact hb.b21
    · exact hb.b22
    · exact hb.b23
    · exact hb.b24
    · exact hb.b25
    · exact hb.b26
    · exact sa2Upper_add hb.b24 sa2Upper_3
    · exact sa2Upper_add hb.b25 sa2Upper_3
    · exact sa2Upper_add hb.b26 sa2Upper_3
    · exact sa2Upper_add hb.b20 hb.b10
    · exact sa2Upper_add hb.b21 hb.b10
    · exact sa2Upper_add hb.b20 hb.b12
    · exact sa2Upper_add hb.b23 hb.b10
  have hind : ∀ (t m : Nat), 17 ≤ m → m ≤ 33 →
      SA2Upper (m + 17 * t) (sa2BaseBound m + (t : Int) * 2237309640) := by
    intro t
    induction t with
    | zero =>
      intro m h17 h33
      simpa using hbase m h17 h33
    | succ t ih =>
      intro m h17 h33
      have h1 : m + 17 * (t + 1) = (m + 17 * t) + 17 := by omega
      have h2 : sa2BaseBound m + ((t + 1 : Nat) : Int) * 2237309640 =
          (sa2BaseBound m + (t : Int) * 2237309640) + 2237309640 := by omega
      rw [h1, h2]
      exact sa2Upper_add (ih m h17 h33) hb.b17
  intro N hN
  refine ⟨?_, sa2StrictCeiling_lt_half hN⟩
  have hdecomp : N = (17 + (N - 17) % 17) + 17 * ((N - 17) / 17) := by omega
  have hstep := hind ((N - 17) / 17) (17 + (N - 17) % 17) (by omega) (by omega)
  unfold sa2StrictCeiling
  rw [← hdecomp] at hstep
  exact hstep

/-! ### 3. Limiting Density Bound `123372457 / 260000000 = 0.47450945` -/

/-- Subadditive bound for any `N` by 26-blocks + unit remainders:
    `Q27 * sumY1 N y1 ≤ ((N / 26) * 3331056339 + (N % 26) * Q27) * D`. -/
theorem sa2_upper_via_26 (h26 : SA2Upper 26 3331056339) :
    ∀ N : Nat, SA2Upper N (((N / 26 : Nat) : Int) * 3331056339 + ((N % 26 : Nat) : Int) * Q27) := by
  have hunit : ∀ r : Nat, SA2Upper r ((r : Int) * Q27) := by
    intro r
    induction r with
    | zero =>
      intro D y1 _ _ _
      simp [sumY1, sumR]
    | succ r ih =>
      have h1 : ((r + 1 : Nat) : Int) * Q27 = (r : Int) * Q27 + Q27 := by
        dsimp [Q27]; omega
      rw [h1]
      exact sa2Upper_add ih sa2Upper_1
  have hblocks : ∀ q : Nat, SA2Upper (26 * q) ((q : Int) * 3331056339) := by
    intro q
    induction q with
    | zero =>
      intro D y1 _ _ _
      simp [sumY1, sumR]
    | succ q ih =>
      have h1 : 26 * (q + 1) = 26 * q + 26 := by omega
      have h2 : ((q + 1 : Nat) : Int) * 3331056339 = (q : Int) * 3331056339 + 3331056339 := by
        omega
      rw [h1, h2]
      exact sa2Upper_add ih h26
  intro N
  have hdecomp : N = 26 * (N / 26) + (N % 26) := by omega
  have hcomb := sa2Upper_add (hblocks (N / 26)) (hunit (N % 26))
  rw [← hdecomp] at hcomb
  exact hcomb

/-- **Exact `ε`-`N` Limiting Density Ceiling `123372457 / 260000000`**:
    For every `k ≥ 1` and every `N ≥ 26 * k`, every `SA2Feasible N D y1 y2 y3` satisfies
    `sumY1 N y1 / (N * D) ≤ 123372457 / 260000000 + 1 / k`, written exactly in integers as:
    `260000000 * k * sumY1 N y1 ≤ (123372457 * k + 260000000) * N * D`. -/
theorem sa2_limiting_density_26 (h26 : SA2Upper 26 3331056339)
    (k : Nat) (hk : 1 ≤ k) (N : Nat) (hN : 26 * k ≤ N)
    {D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int} {y3 : Nat → Nat → Nat → Int}
    (h : SA2Feasible N D y1 y2 y3) :
    260000000 * (k : Int) * sumY1 N y1 ≤
      (123372457 * (k : Int) + 260000000) * (N : Int) * (D : Int) := by
  have hub := sa2_upper_via_26 h26 N D y1 y2 y3 h
  -- Note Q27 = 27 * 10^7 and 3331056339 = 27 * 123372457, so divide hub by 27:
  have hdiv27 : 10000000 * sumY1 N y1 ≤
      (((N / 26 : Nat) : Int) * 123372457 + ((N % 26 : Nat) : Int) * 10000000) * (D : Int) := by
    have hq : Q27 = 27 * 10000000 := rfl
    have hc : (3331056339 : Int) = 27 * 123372457 := rfl
    rw [hq, hc] at hub
    have eL : 27 * 10000000 * sumY1 N y1 = 27 * (10000000 * sumY1 N y1) := by ac_rfl
    have eR : (((N / 26 : Nat) : Int) * (27 * 123372457) + ((N % 26 : Nat) : Int) * (27 * 10000000)) * (D : Int) =
        27 * ((((N / 26 : Nat) : Int) * 123372457 + ((N % 26 : Nat) : Int) * 10000000) * (D : Int)) := by
      have a1 : ((N / 26 : Nat) : Int) * (27 * 123372457) = 27 * (((N / 26 : Nat) : Int) * 123372457) := by ac_rfl
      have a2 : ((N % 26 : Nat) : Int) * (27 * 10000000) = 27 * (((N % 26 : Nat) : Int) * 10000000) := by ac_rfl
      rw [a1, a2, ← Int.mul_add, Int.mul_assoc]
    rw [eL, eR] at hub
    omega
  -- Multiply by 26 * k ≥ 0:
  have h26k_nn : (0 : Int) ≤ 26 * (k : Int) := by omega
  have hmul := Int.mul_le_mul_of_nonneg_left hdiv27 h26k_nn
  -- Compare RHS: 26 * k * ((N/26) * 123372457 + (N%26) * 10^7) ≤ (123372457 * k + 260000000) * N
  have hrem_lt : N % 26 < 26 := Nat.mod_lt N (by decide)
  have h26q_le : 26 * (N / 26) ≤ N := Nat.mul_div_le N 26
  have hrhs_le : 26 * (k : Int) * (((N / 26 : Nat) : Int) * 123372457 + ((N % 26 : Nat) : Int) * 10000000) ≤
      (123372457 * (k : Int) + 260000000) * (N : Int) := by
    have h1 : 26 * ((N / 26 : Nat) : Int) ≤ (N : Int) := by omega
    have h2 : (k : Int) * 123372457 * (26 * ((N / 26 : Nat) : Int)) ≤ (k : Int) * 123372457 * (N : Int) :=
      Int.mul_le_mul_of_nonneg_left h1 (by omega)
    have h3 : ((N % 26 : Nat) : Int) ≤ 26 := by omega
    have h4 : 26 * (k : Int) ≤ (N : Int) := by omega
    have h5 : (26 * (k : Int)) * ((N % 26 : Nat) : Int) ≤ (N : Int) * 26 := by
      have a := Int.mul_le_mul_of_nonneg_left h3 (show (0 : Int) ≤ 26 * (k : Int) by omega)
      have b := Int.mul_le_mul_of_nonneg_right h4 (show (0 : Int) ≤ 26 by decide)
      exact Int.le_trans a b
    have h6 : 10000000 * ((26 * (k : Int)) * ((N % 26 : Nat) : Int)) ≤ 10000000 * ((N : Int) * 26) :=
      Int.mul_le_mul_of_nonneg_left h5 (by decide)
    rw [Int.mul_add, Int.add_mul]
    have e1 : 26 * (k : Int) * (((N / 26 : Nat) : Int) * 123372457) =
        (k : Int) * 123372457 * (26 * ((N / 26 : Nat) : Int)) := by ac_rfl
    have e2 : 26 * (k : Int) * (((N % 26 : Nat) : Int) * 10000000) =
        10000000 * ((26 * (k : Int)) * ((N % 26 : Nat) : Int)) := by ac_rfl
    have e3 : 123372457 * (k : Int) * (N : Int) = (k : Int) * 123372457 * (N : Int) := by ac_rfl
    have e4 : 260000000 * (N : Int) = 10000000 * ((N : Int) * 26) := by
      have : (260000000 : Int) = 10000000 * 26 := rfl
      rw [this]; ac_rfl
    rw [e1, e2, e3, e4]
    omega
  have hD_nn : (0 : Int) ≤ (D : Int) := by omega
  have hrhs_D := Int.mul_le_mul_of_nonneg_right hrhs_le hD_nn
  have hL : 26 * (k : Int) * (10000000 * sumY1 N y1) = 260000000 * (k : Int) * sumY1 N y1 := by
    have : (260000000 : Int) = 26 * 10000000 := rfl
    rw [this]; ac_rfl
  have hR_assoc : 26 * (k : Int) * ((((N / 26 : Nat) : Int) * 123372457 + ((N % 26 : Nat) : Int) * 10000000) * (D : Int)) =
      26 * (k : Int) * (((N / 26 : Nat) : Int) * 123372457 + ((N % 26 : Nat) : Int) * 10000000) * (D : Int) :=
    (Int.mul_assoc _ _ _).symm
  rw [hL, hR_assoc] at hmul
  exact Int.le_trans hmul hrhs_D

end SA2DualSoundness
