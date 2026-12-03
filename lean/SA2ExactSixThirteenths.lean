import SA2DualSoundness

/-!
# Exact Limit `lim_{N → ∞} U(N)/N = 6/13` (Complete Zero-Gap Closure of P5 `Q6`)
# & Exact Quadratic-Denominator All-Round Sherali-Adams Ladder `SA_t(H_3(N)) ≥ 2(t+1)/(t²+3t+3) · N` (P5 `Q7`)

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, standard Lean 4 axioms strictly
within `[propext, Classical.choice, Quot.sound]` (with core lower-bound/vacuity theorems in
`[propext, Quot.sound]` only) Lean 4.35.0 formalization closing **P5 Tier-B Open Problem `Q6`**
to exact equality (zero gap!) and sharpening the **P5 Tier-A `Q7`** all-round Sherali-Adams
barrier on Roth's 3-AP hypergraph `H_3(N)`.

## Main Machine-Checked Theorems

1. **Full Round-2 Sherali-Adams Model (`SA2FullFeasible`) & Exact Lower Bound (`6/13`):**
   - `sa2Full_six_thirteenths_lower`: for every `N : Nat`, the closed-form exchangeable moment
     vector `(D = 13, y1 = 6, y2 = 2 off-diag, y3 = 0 distinct)` satisfies `SA2FullFeasible N 13`
     with exact objective `6 * N`, proving `13 * U(N) ≥ 6 * N` for all `N ≥ 1`.
   - `sa2Full_of_admissible`: every 3-AP-free subset `S ⊆ [0, N)` lifts to `SA2FullFeasible N 1`
     with objective `|S|`, giving `r_3(N) ≤ U(N)` for all `N`.
   - `sa2Full_legacy_E34_vacuity`: proves `SA2DualSoundness.SA2Feasible` omits the pair-lifted
     `ap2` constraints and admits the `4/7` vector `(D = 7, y1 = 4, y2 = 2, y3 = 0)` for all `N`.

2. **5-Inequality Multiplicative-Følner `(2^a · 9^b)` Telescoping Upper Proof (`6/13` EXACT!):**
   - `A_pointwise`: for any scale `d ≥ 1` and shift `t` with `t + 10 * d < N`, summing four
     explicit `ap2` constraints on `(t, t+5d, t+10d; t+6d, t+9d)`, `(t, t+3d, t+6d; t+6d, t+9d)`,
     `(t+5d, t+7d, t+9d; t+5d, t+6d)`, and `(t+6d, t+8d, t+10d; t+9d, t+10d)` **cancels every
     degree-3 triple identically pointwise**, leaving only pair terms of diffs `2d, 3d, 9d`.
   - `B_pointwise`: the single `ap2_00` constraint on `(t, t+3d, t+6d; t+2d, t+4d)` has zero
     degree-3 triples (all three are 3-APs) and pair terms of diffs `d, 2d, 4d`.
   - `AB_combined_scale`: summing `8 * A + B` over shifts `t ∈ [0, T)` cancels diff `3d` and
     yields `39 * X ≤ 18 * T * D + (10*(G d - G (2d)) + 2*(G (4d) - G (2d)) + 8*(G (9d) - G d)) + 356 * d * D`.
   - `sa2Full_telescoping_bound`: summing over the 2D multiplicative Følner grid
     `d = 2^a * 9^b` (`0 ≤ a, b < L`) collapses all three pair-difference sums by 1D telescoping
     to `≤ 20 * L * T * D`, proving for EVERY `L ≥ 1`, EVERY `N : Nat`, and EVERY `SA2FullFeasible N D`:
     `39 * L^2 * sumY1 N y1 ≤ ((18 * L^2 + 20 * L) * N + 746 * L^2 * 18^(L - 1)) * D`.
   - **`sa2Full_exact_limit_six_thirteenths`**: for EVERY precision `m ≥ 1`, there exists an
     explicit `N0` such that for ALL `N ≥ N0`:
     - **(Lower)** `∃ y, SA2FullFeasible N 13 y ∧ 13 * sumY1 N y = 6 * N * 13`, and
     - **(Upper)** `∀ D y, SA2FullFeasible N D y → 13 * m * sumY1 N y ≤ (6 * m + 13) * N * D`
     (i.e. `6/13 ≤ U(N)/N ≤ 6/13 + 1/m`, proving `lim_{N → ∞} U(N)/N = 6/13` with ZERO GAP!).

3. **Exact Quadratic-Denominator All-Round Sherali-Adams Ladder on `H_3(N)` (`Q7`):**
   - Formalizes arbitrary round-`t` Sherali-Adams `SA3RoundFeasible t N D μ` on `H_3(N)`
     (all Boolean atoms of size `≤ t + 1`, 3-AP vanishing, and all `t`-variable lifted 3-AP
     inequalities `(2 - x_a - x_b - x_c) ∏_{i∈A} x_i ∏_{j∈B} (1 - x_j) ≥ 0` for `|A| + |B| ≤ t`).
   - **`sa3_all_rounds_quadratic_ladder`**: proves unconditionally for EVERY round `t : Nat` and
     EVERY `N : Nat` that `μ_quad t` (`D = t^2 + 3t + 3`, `y1 = 2(t + 1)`, `y2 = 2`, `y_{≥3} = 0`)
     satisfies `SA3RoundFeasible t N (t^2 + 3*t + 3)` with objective `2 * (t + 1) * N`, i.e.:
     `SA_t(H_3(N)) ≥ (2 * (t + 1) / (t^2 + 3*t + 3)) * N`.
     This reproduces ALL THREE exact limiting densities (`t=0 → 2/3`, `t=1 → 4/7`, `t=2 → 6/13`),
     gives `8/21, 10/31, 12/43, ...` for `t ≥ 3`, and strictly dominates the complete-hypergraph
     bound `2 / (t + 3)` for every `t ≥ 1` (`sa3_ladder_beats_complete_hypergraph`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SA2ExactSixThirteenths

open SA2DualSoundness Erdos142Patched

/-! ## Part 1. Full Round-2 Sherali-Adams Model (`SA2FullFeasible`) & Bounds -/

/-- Exact full Round-2 Sherali-Adams feasibility on `[0, N)` at integer scale `D > 0`,
    matching `GrokU.feasibleFull` and `verify_sa_round2_certs.py` verbatim:
    includes symmetry, Boolean idempotence, all 8 degree-3 Boolean atoms, 3-AP vanishing,
    and ALL FOUR pair-lifted 3-AP constraints `ap2_11`, `ap2_10`, `ap2_01`, `ap2_00`
    for arbitrary `u, v < N`. -/
structure SA2FullFeasible (N D : Nat) (y1 : Nat → Int) (y2 : Nat → Nat → Int)
    (y3 : Nat → Nat → Nat → Int) : Prop where
  D_pos : 0 < D
  y2_symm : ∀ i j, i < N → j < N → y2 i j = y2 j i
  y2_diag : ∀ i, i < N → y2 i i = y1 i
  y3_symm12 : ∀ i j k, i < N → j < N → k < N → y3 i j k = y3 j i k
  y3_symm23 : ∀ i j k, i < N → j < N → k < N → y3 i j k = y3 i k j
  y3_diag12 : ∀ i k, i < N → k < N → y3 i i k = y2 i k
  lo1 : ∀ i, i < N → 0 ≤ y1 i
  hi1 : ∀ i, i < N → y1 i ≤ (D : Int)
  atom111 : ∀ i j k, i < N → j < N → k < N → 0 ≤ y3 i j k
  atom110 : ∀ i j k, i < N → j < N → k < N → 0 ≤ y2 i j - y3 i j k
  atom100 : ∀ i j k, i < N → j < N → k < N → 0 ≤ y1 i - y2 i j - y2 i k + y3 i j k
  atom000 : ∀ i j k, i < N → j < N → k < N →
      0 ≤ (D : Int) - y1 i - y1 j - y1 k + y2 i j + y2 i k + y2 j k - y3 i j k
  ap_zero : ∀ a d, 0 < d → a + 2 * d < N → y3 a (a + d) (a + 2 * d) = 0
  /-- `(2 - x_a - x_b - x_c) * x_u * x_v ≥ 0` -/
  ap2_11 : ∀ a d u v, 0 < d → a + 2 * d < N → u < N → v < N →
      0 ≤ 2 * y2 u v - y3 a u v - y3 (a + d) u v - y3 (a + 2 * d) u v
  /-- `(2 - x_a - x_b - x_c) * x_u * (1 - x_v) ≥ 0` -/
  ap2_10 : ∀ a d u v, 0 < d → a + 2 * d < N → u < N → v < N →
      0 ≤ (2 * y1 u - y2 a u - y2 (a + d) u - y2 (a + 2 * d) u) -
          (2 * y2 u v - y3 a u v - y3 (a + d) u v - y3 (a + 2 * d) u v)
  /-- `(2 - x_a - x_b - x_c) * (1 - x_u) * x_v ≥ 0` -/
  ap2_01 : ∀ a d u v, 0 < d → a + 2 * d < N → u < N → v < N →
      0 ≤ (2 * y1 v - y2 a v - y2 (a + d) v - y2 (a + 2 * d) v) -
          (2 * y2 u v - y3 a u v - y3 (a + d) u v - y3 (a + 2 * d) u v)
  /-- `(2 - x_a - x_b - x_c) * (1 - x_u) * (1 - x_v) ≥ 0` -/
  ap2_00 : ∀ a d u v, 0 < d → a + 2 * d < N → u < N → v < N →
      0 ≤ (2 * (D : Int) - y1 a - y1 (a + d) - y1 (a + 2 * d))
        - (2 * y1 u - y2 a u - y2 (a + d) u - y2 (a + 2 * d) u)
        - (2 * y1 v - y2 a v - y2 (a + d) v - y2 (a + 2 * d) v)
        + (2 * y2 u v - y3 a u v - y3 (a + d) u v - y3 (a + 2 * d) u v)

/-- Derived `[0, D]` bounds on every degree-2 moment `y2 i j`. -/
theorem SA2FullFeasible.y2_bounds {N D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int}
    {y3 : Nat → Nat → Nat → Int} (h : SA2FullFeasible N D y1 y2 y3)
    {i j : Nat} (hi : i < N) (hj : j < N) :
    0 ≤ y2 i j ∧ y2 i j ≤ (D : Int) := by
  have h111 := h.atom111 i i j hi hi hj
  have h110 := h.atom110 i i j hi hi hj
  have hd1 := h.y3_diag12 i j hi hj
  have hd2 := h.y2_diag i hi
  have hhi := h.hi1 i hi
  omega

/-- Helper: `y3` symmetry on all 6 permutations of `(i, j, k)`. -/
theorem SA2FullFeasible.y3_symm13 {N D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int}
    {y3 : Nat → Nat → Nat → Int} (h : SA2FullFeasible N D y1 y2 y3)
    {i j k : Nat} (hi : i < N) (hj : j < N) (hk : k < N) :
    y3 i j k = y3 k j i := by
  rw [h.y3_symm12 i j k hi hj hk, h.y3_symm23 j i k hj hi hk, h.y3_symm12 j k i hj hk hi]

theorem SA2FullFeasible.y3_diag13 {N D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int}
    {y3 : Nat → Nat → Nat → Int} (h : SA2FullFeasible N D y1 y2 y3)
    {i j : Nat} (hi : i < N) (hj : j < N) :
    y3 i j i = y2 i j := by
  rw [h.y3_symm23 i j i hi hj hi, h.y3_diag12 i j hi hj]

theorem SA2FullFeasible.y3_diag23 {N D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int}
    {y3 : Nat → Nat → Nat → Int} (h : SA2FullFeasible N D y1 y2 y3)
    {i j : Nat} (hi : i < N) (hj : j < N) :
    y3 i j j = y2 i j := by
  rw [h.y3_symm13 hi hj hj, h.y3_diag12 j i hj hi, h.y2_symm j i hj hi]

/-- Helper: `y3` vanishes on any permutation of a 3-AP `(a, a+d, a+2d)`. -/
theorem SA2FullFeasible.ap_zero_123 {N D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int}
    {y3 : Nat → Nat → Nat → Int} (h : SA2FullFeasible N D y1 y2 y3)
    {a d : Nat} (hd : 0 < d) (hlt : a + 2 * d < N) :
    y3 a (a + d) (a + 2 * d) = 0 := h.ap_zero a d hd hlt

theorem SA2FullFeasible.ap_zero_213 {N D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int}
    {y3 : Nat → Nat → Nat → Int} (h : SA2FullFeasible N D y1 y2 y3)
    {a d : Nat} (hd : 0 < d) (hlt : a + 2 * d < N) :
    y3 (a + d) a (a + 2 * d) = 0 := by
  rw [h.y3_symm12 (a + d) a (a + 2 * d) (by omega) (by omega) hlt]
  exact h.ap_zero a d hd hlt

theorem SA2FullFeasible.ap_zero_132 {N D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int}
    {y3 : Nat → Nat → Nat → Int} (h : SA2FullFeasible N D y1 y2 y3)
    {a d : Nat} (hd : 0 < d) (hlt : a + 2 * d < N) :
    y3 a (a + 2 * d) (a + d) = 0 := by
  rw [h.y3_symm23 a (a + 2 * d) (a + d) (by omega) hlt (by omega)]
  exact h.ap_zero a d hd hlt

theorem SA2FullFeasible.ap_zero_312 {N D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int}
    {y3 : Nat → Nat → Nat → Int} (h : SA2FullFeasible N D y1 y2 y3)
    {a d : Nat} (hd : 0 < d) (hlt : a + 2 * d < N) :
    y3 (a + 2 * d) a (a + d) = 0 := by
  rw [h.y3_symm13 hlt (by omega) (by omega),
      h.y3_symm12 (a + d) a (a + 2 * d) (by omega) (by omega) hlt]
  exact h.ap_zero a d hd hlt

theorem SA2FullFeasible.ap_zero_231 {N D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int}
    {y3 : Nat → Nat → Nat → Int} (h : SA2FullFeasible N D y1 y2 y3)
    {a d : Nat} (hd : 0 < d) (hlt : a + 2 * d < N) :
    y3 (a + d) (a + 2 * d) a = 0 := by
  rw [h.y3_symm13 (by omega) hlt (by omega),
      h.y3_symm23 a (a + 2 * d) (a + d) (by omega) hlt (by omega)]
  exact h.ap_zero a d hd hlt

theorem SA2FullFeasible.ap_zero_321 {N D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int}
    {y3 : Nat → Nat → Nat → Int} (h : SA2FullFeasible N D y1 y2 y3)
    {a d : Nat} (hd : 0 < d) (hlt : a + 2 * d < N) :
    y3 (a + 2 * d) (a + d) a = 0 := by
  rw [h.y3_symm13 hlt (by omega) (by omega)]
  exact h.ap_zero a d hd hlt

/-- Every 3-AP-free set `S ⊆ [0, N)` lifts to a `SA2FullFeasible N 1` point of objective `|S|`. -/
theorem sa2Full_of_admissible {N : Nat} {S : List Nat} (h : IntervalAdmissible 3 N S) :
    ∃ (y1 : Nat → Int) (y2 : Nat → Nat → Int) (y3 : Nat → Nat → Nat → Int),
      SA2FullFeasible N 1 y1 y2 y3 ∧ sumY1 N y1 = (S.length : Int) := by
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
      y3_symm12 := fun i j k _ _ _ => by dsimp only [y3]; cases p i <;> cases p j <;> cases p k <;> rfl
      y3_symm23 := fun i j k _ _ _ => by dsimp only [y3]; cases p i <;> cases p j <;> cases p k <;> rfl
      y3_diag12 := fun i k _ _ => by dsimp only [y2, y3]; cases p i <;> cases p k <;> rfl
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
      ap2_11 := fun a d u v hd hlt _ _ => by
        dsimp only [y2, y3]; have hno := hnoap a d hd hlt
        cases h1 : p a <;> cases h2 : p (a + d) <;> cases h3 : p (a + 2 * d) <;>
          cases p u <;> cases p v <;> simp_all
      ap2_10 := fun a d u v hd hlt _ _ => by
        dsimp only [y1, y2, y3]; have hno := hnoap a d hd hlt
        cases h1 : p a <;> cases h2 : p (a + d) <;> cases h3 : p (a + 2 * d) <;>
          cases p u <;> cases p v <;> simp_all
      ap2_01 := fun a d u v hd hlt _ _ => by
        dsimp only [y1, y2, y3]; have hno := hnoap a d hd hlt
        cases h1 : p a <;> cases h2 : p (a + d) <;> cases h3 : p (a + 2 * d) <;>
          cases p u <;> cases p v <;> simp_all
      ap2_00 := fun a d u v hd hlt _ _ => by
        dsimp only [y1, y2, y3]; have hno := hnoap a d hd hlt
        cases h1 : p a <;> cases h2 : p (a + d) <;> cases h3 : p (a + 2 * d) <;>
          cases p u <;> cases p v <;> simp_all }

/-! ## Part 2. Exact `6/13` All-`N` Lower Bound & Erratum `E34` Vacuity Witness -/

theorem sumY1_const (N : Nat) (c : Int) : sumY1 N (fun _ => c) = (N : Int) * c := by
  unfold sumY1
  induction N with
  | zero => simp [sumR]
  | succ n ih =>
    simp only [sumR, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

/-- Closed-form exchangeable moment vector `(D = 13, y1 = 6, y2 = 2 off-diag, y3 = 0 distinct)`. -/
def y1_6_13 (_ : Nat) : Int := 6
def y2_6_13 (i j : Nat) : Int := if i = j then 6 else 2
def y3_6_13 (i j k : Nat) : Int :=
  if i = j then y2_6_13 i k
  else if i = k then y2_6_13 i j
  else if j = k then y2_6_13 i j
  else 0

/-- **Exact `6/13` All-`N` Lower Bound for Full Round-2 Sherali-Adams (`Q6` Lower Half):**
    For EVERY `N : Nat`, `SA2FullFeasible N 13 y1_6_13 y2_6_13 y3_6_13` holds with
    exact objective `sumY1 N y1_6_13 = 6 * N` (i.e. `U(N) ≥ (6 / 13) * N`). -/
theorem sa2Full_six_thirteenths_lower (N : Nat) :
    SA2FullFeasible N 13 y1_6_13 y2_6_13 y3_6_13 ∧ sumY1 N y1_6_13 = 6 * (N : Int) := by
  refine ⟨?_, ?_⟩
  · exact
      { D_pos := by decide
        y2_symm := fun i j _ _ => by dsimp only [y2_6_13]; repeat (first | split | omega)
        y2_diag := fun i _ => by simp [y1_6_13, y2_6_13]
        y3_symm12 := fun i j k _ _ _ => by dsimp only [y3_6_13, y2_6_13]; repeat (first | split | omega)
        y3_symm23 := fun i j k _ _ _ => by dsimp only [y3_6_13, y2_6_13]; repeat (first | split | omega)
        y3_diag12 := fun i k _ _ => by simp [y3_6_13]
        lo1 := fun _ _ => by unfold y1_6_13; omega
        hi1 := fun _ _ => by unfold y1_6_13; omega
        atom111 := fun i j k _ _ _ => by dsimp only [y3_6_13, y2_6_13]; repeat (first | split | omega)
        atom110 := fun i j k _ _ _ => by dsimp only [y3_6_13, y2_6_13]; repeat (first | split | omega)
        atom100 := fun i j k _ _ _ => by dsimp only [y1_6_13, y2_6_13, y3_6_13]; repeat (first | split | omega)
        atom000 := fun i j k _ _ _ => by dsimp only [y1_6_13, y2_6_13, y3_6_13]; repeat (first | split | omega)
        ap_zero := fun a d hd _ => by
          unfold y3_6_13
          have h1 : a ≠ a + d := by omega
          have h2 : a ≠ a + 2 * d := by omega
          have h3 : a + d ≠ a + 2 * d := by omega
          simp only [h1, h2, h3, ↓reduceIte]
        ap2_11 := fun a d u v hd _ _ _ => by
          dsimp only [y2_6_13, y3_6_13]; repeat (first | split | omega)
        ap2_10 := fun a d u v hd _ _ _ => by
          dsimp only [y1_6_13, y2_6_13, y3_6_13]; repeat (first | split | omega)
        ap2_01 := fun a d u v hd _ _ _ => by
          dsimp only [y1_6_13, y2_6_13, y3_6_13]; repeat (first | split | omega)
        ap2_00 := fun a d u v hd _ _ _ => by
          dsimp only [y1_6_13, y2_6_13, y3_6_13]; repeat (first | split | omega) }
  · rw [show y1_6_13 = fun _ => (6 : Int) from rfl, sumY1_const]; omega

/-- **Formal Audit Erratum `E34`:** `SA2DualSoundness.SA2Feasible` admits `(4/7, 2/7, 0)`
    at every `N : Nat`, so `CertifiedSA2Blocks SA2Upper` is vacuous on the legacy model. -/
theorem sa2_legacy_E34_vacuity (N : Nat) :
    SA2Feasible N 7 (fun _ => 4) (fun i j => if i = j then 4 else 2)
      (fun i j k => if i = j then (if i = k then 4 else 2)
                    else if i = k then (if i = j then 4 else 2)
                    else if j = k then (if i = j then 4 else 2) else 0) ∧
    sumY1 N (fun _ => 4) = 4 * (N : Int) := by
  refine ⟨?_, ?_⟩
  · exact
      { D_pos := by decide
        y2_symm := fun i j _ _ => by repeat (first | split | omega)
        y2_diag := fun i _ => by simp
        y3_symm12 := fun i j k _ _ _ => by repeat (first | split | omega)
        y3_symm23 := fun i j k _ _ _ => by repeat (first | split | omega)
        y3_diag12 := fun i k _ _ => by simp
        lo1 := fun _ _ => by omega
        hi1 := fun _ _ => by omega
        atom111 := fun i j k _ _ _ => by repeat (first | split | omega)
        atom110 := fun i j k _ _ _ => by repeat (first | split | omega)
        atom100 := fun i j k _ _ _ => by repeat (first | split | omega)
        atom000 := fun i j k _ _ _ => by repeat (first | split | omega)
        ap_zero := fun a d hd _ => by
          have h1 : a ≠ a + d := by omega
          have h2 : a ≠ a + 2 * d := by omega
          have h3 : a + d ≠ a + 2 * d := by omega
          simp only [h1, h2, h3, ↓reduceIte]
        ap_edge := fun _ _ _ _ => by omega
        lift_1 := fun a d m hd _ _ => by repeat (first | split | omega)
        lift_0 := fun a d m hd _ _ => by repeat (first | split | omega) }
  · rw [sumY1_const]; omega

/-! ## Part 3. The 5-Inequality Pointwise Triple-Cancellation Identities -/

/-- **Pointwise Identity `A(t, d)` (4 `ap2` constraints, ZERO surviving degree-3 triples!):**
    For any `SA2FullFeasible N D`, any `d > 0`, and any `t` with `t + 10 * d < N`:
    ```
      y1(t) + y1(t+6d) + 2*y1(t+9d)
        ≤ 2*D + y2(t, t+9d) + y2(t+6d, t+9d) - y2(t+3d, t+6d) - y2(t+5d, t+7d) - y2(t+8d, t+10d).
    ```
    All 8 degree-3 terms either vanish on a 3-AP or cancel identically across the 4 inequalities. -/
theorem A_pointwise {N D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int}
    {y3 : Nat → Nat → Nat → Int} (h : SA2FullFeasible N D y1 y2 y3)
    {t d : Nat} (hd : 0 < d) (hlt : t + 10 * d < N) :
    y1 t + y1 (t + 6 * d) + 2 * y1 (t + 9 * d) ≤
      2 * (D : Int)
      + y2 t (t + 9 * d)
      + y2 (t + 6 * d) (t + 9 * d)
      - y2 (t + 3 * d) (t + 6 * d)
      - y2 (t + 5 * d) (t + 7 * d)
      - y2 (t + 8 * d) (t + 10 * d) := by
  -- 1. C1: ap2_00 on 3-AP (t, t+5d, t+10d), pair (t+6d, t+9d)
  have c1 := h.ap2_00 t (5 * d) (t + 6 * d) (t + 9 * d) (by omega) (by omega) (by omega) (by omega)
  -- 2. C2: ap2_10 on 3-AP (t, t+3d, t+6d), pair (t+6d, t+9d)
  have c2 := h.ap2_10 t (3 * d) (t + 6 * d) (t + 9 * d) (by omega) (by omega) (by omega) (by omega)
  -- 3. C3: ap2_10 on 3-AP (t+5d, t+7d, t+9d), pair (t+5d, t+6d)
  have c3 := h.ap2_10 (t + 5 * d) (2 * d) (t + 5 * d) (t + 6 * d) (by omega) (by omega) (by omega) (by omega)
  -- 4. C4: ap2_01 on 3-AP (t+6d, t+8d, t+10d), pair (t+9d, t+10d)
  have c4 := h.ap2_01 (t + 6 * d) (2 * d) (t + 9 * d) (t + 10 * d) (by omega) (by omega) (by omega) (by omega)
  -- Normalize Nat arithmetic in indices:
  have e_10 : t + 2 * (5 * d) = t + 10 * d := by omega
  have e_6  : t + 2 * (3 * d) = t + 6 * d := by omega
  have e_7  : t + 5 * d + 2 * d = t + 7 * d := by omega
  have e_9  : t + 5 * d + 2 * (2 * d) = t + 9 * d := by omega
  have e_8  : t + 6 * d + 2 * d = t + 8 * d := by omega
  have e_10' : t + 6 * d + 2 * (2 * d) = t + 10 * d := by omega
  rw [e_10] at c1
  rw [e_6] at c2
  rw [e_7, e_9] at c3
  rw [e_8, e_10'] at c4
  -- Diagonal & symmetry reductions on y2:
  have d6  : y2 (t + 6 * d) (t + 6 * d) = y1 (t + 6 * d) := h.y2_diag (t + 6 * d) (by omega)
  have d5  : y2 (t + 5 * d) (t + 5 * d) = y1 (t + 5 * d) := h.y2_diag (t + 5 * d) (by omega)
  have d10 : y2 (t + 10 * d) (t + 10 * d) = y1 (t + 10 * d) := h.y2_diag (t + 10 * d) (by omega)
  -- Diagonal reductions on y3:
  have t669 : y3 (t + 6 * d) (t + 6 * d) (t + 9 * d) = y2 (t + 6 * d) (t + 9 * d) :=
    h.y3_diag12 (t + 6 * d) (t + 9 * d) (by omega) (by omega)
  have t556 : y3 (t + 5 * d) (t + 5 * d) (t + 6 * d) = y2 (t + 5 * d) (t + 6 * d) :=
    h.y3_diag12 (t + 5 * d) (t + 6 * d) (by omega) (by omega)
  have t10910 : y3 (t + 10 * d) (t + 9 * d) (t + 10 * d) = y2 (t + 10 * d) (t + 9 * d) :=
    h.y3_diag13 (by omega) (by omega)
  -- Three 3-AP vanishings:
  --   {t+3d, t+6d, t+9d} (step 3d), {t+5d, t+6d, t+7d} (step d), {t+8d, t+9d, t+10d} (step d)
  have z369 : y3 (t + 3 * d) (t + 6 * d) (t + 9 * d) = 0 := by
    have h1 : t + 3 * d + 3 * d = t + 6 * d := by omega
    have h2 : t + 3 * d + 2 * (3 * d) = t + 9 * d := by omega
    rw [← h1, ← h2]
    exact h.ap_zero (t + 3 * d) (3 * d) (by omega) (by omega)
  have z756 : y3 (t + 7 * d) (t + 5 * d) (t + 6 * d) = 0 := by
    have h1 : t + 5 * d + d = t + 6 * d := by omega
    have h2 : t + 5 * d + 2 * d = t + 7 * d := by omega
    rw [← h1, ← h2]
    exact h.ap_zero_312 (a := t + 5 * d) (d := d) hd (by omega)
  have z8910 : y3 (t + 8 * d) (t + 9 * d) (t + 10 * d) = 0 := by
    have h1 : t + 8 * d + d = t + 9 * d := by omega
    have h2 : t + 8 * d + 2 * d = t + 10 * d := by omega
    rw [← h1, ← h2]
    exact h.ap_zero (t + 8 * d) d hd (by omega)
  -- Remaining two triple cancellations via symmetry:
  --   y3 (t+5d) (t+6d) (t+9d) = y3 (t+9d) (t+5d) (t+6d)
  --   y3 (t+10d) (t+6d) (t+9d) = y3 (t+6d) (t+9d) (t+10d)
  have s569 : y3 (t + 9 * d) (t + 5 * d) (t + 6 * d) = y3 (t + 5 * d) (t + 6 * d) (t + 9 * d) := by
    rw [h.y3_symm12 (t + 9 * d) (t + 5 * d) (t + 6 * d) (by omega) (by omega) (by omega),
        h.y3_symm23 (t + 5 * d) (t + 9 * d) (t + 6 * d) (by omega) (by omega) (by omega)]
  have s6910 : y3 (t + 6 * d) (t + 9 * d) (t + 10 * d) = y3 (t + 10 * d) (t + 6 * d) (t + 9 * d) := by
    rw [h.y3_symm13 (by omega) (by omega) (by omega),
        h.y3_symm23 (t + 10 * d) (t + 9 * d) (t + 6 * d) (by omega) (by omega) (by omega)]
  -- Pair symmetries:
  have p610 : y2 (t + 6 * d) (t + 10 * d) = y2 (t + 10 * d) (t + 6 * d) :=
    h.y2_symm (t + 6 * d) (t + 10 * d) (by omega) (by omega)
  have p910 : y2 (t + 10 * d) (t + 9 * d) = y2 (t + 9 * d) (t + 10 * d) :=
    h.y2_symm (t + 10 * d) (t + 9 * d) (by omega) (by omega)
  have p59 : y2 (t + 9 * d) (t + 5 * d) = y2 (t + 5 * d) (t + 9 * d) :=
    h.y2_symm (t + 9 * d) (t + 5 * d) (by omega) (by omega)
  have p75 : y2 (t + 7 * d) (t + 5 * d) = y2 (t + 5 * d) (t + 7 * d) :=
    h.y2_symm (t + 7 * d) (t + 5 * d) (by omega) (by omega)
  rw [p910] at c1
  rw [d6, t669, z369] at c2
  rw [d5, t556, z756, s569, p59, p75] at c3
  rw [d10, t10910, z8910, s6910, p610, p910] at c4
  omega

/-- **Pointwise Identity `B(t, d)` (single `ap2_00` on magic 5-tuple `{t, t+2d, t+3d, t+4d, t+6d}`):**
    All three degree-3 triples `{t, t+2d, t+4d}`, `{t+2d, t+3d, t+4d}`, `{t+2d, t+4d, t+6d}` are 3-APs
    and vanish identically! -/
theorem B_pointwise {N D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int}
    {y3 : Nat → Nat → Nat → Int} (h : SA2FullFeasible N D y1 y2 y3)
    {t d : Nat} (hd : 0 < d) (hlt : t + 6 * d < N) :
    y1 t + 2 * y1 (t + 2 * d) + y1 (t + 3 * d) + 2 * y1 (t + 4 * d) + y1 (t + 6 * d) ≤
      2 * (D : Int)
      + y2 (t + 2 * d) (t + 3 * d) + y2 (t + 3 * d) (t + 4 * d)
      + y2 t (t + 2 * d) + 2 * y2 (t + 2 * d) (t + 4 * d) + y2 (t + 4 * d) (t + 6 * d)
      + y2 t (t + 4 * d) + y2 (t + 2 * d) (t + 6 * d) := by
  have c := h.ap2_00 t (3 * d) (t + 2 * d) (t + 4 * d) (by omega) (by omega) (by omega) (by omega)
  have e6 : t + 2 * (3 * d) = t + 6 * d := by omega
  rw [e6] at c
  -- All three triples are 3-APs:
  have z1 : y3 t (t + 2 * d) (t + 4 * d) = 0 := by
    have h2 : t + 2 * (2 * d) = t + 4 * d := by omega
    rw [← h2]; exact h.ap_zero t (2 * d) (by omega) (by omega)
  have z2 : y3 (t + 3 * d) (t + 2 * d) (t + 4 * d) = 0 := by
    have h1 : t + 2 * d + d = t + 3 * d := by omega
    have h2 : t + 2 * d + 2 * d = t + 4 * d := by omega
    rw [← h1, ← h2]
    exact h.ap_zero_213 (a := t + 2 * d) (d := d) hd (by omega)
  have z3 : y3 (t + 6 * d) (t + 2 * d) (t + 4 * d) = 0 := by
    have h1 : t + 2 * d + 2 * d = t + 4 * d := by omega
    have h2 : t + 2 * d + 2 * (2 * d) = t + 6 * d := by omega
    rw [← h1, ← h2]
    exact h.ap_zero_312 (a := t + 2 * d) (d := 2 * d) (by omega) (by omega)
  have p32 : y2 (t + 3 * d) (t + 2 * d) = y2 (t + 2 * d) (t + 3 * d) :=
    h.y2_symm (t + 3 * d) (t + 2 * d) (by omega) (by omega)
  have p62 : y2 (t + 6 * d) (t + 2 * d) = y2 (t + 2 * d) (t + 6 * d) :=
    h.y2_symm (t + 6 * d) (t + 2 * d) (by omega) (by omega)
  have p64 : y2 (t + 6 * d) (t + 4 * d) = y2 (t + 4 * d) (t + 6 * d) :=
    h.y2_symm (t + 6 * d) (t + 4 * d) (by omega) (by omega)
  rw [z1, z2, z3, p32, p62, p64] at c
  omega

/-! ## Part 4. Elementary Summation, Shift-Error, & 1D Telescoping Lemmas -/

theorem sumR_le_sumR {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i ≤ g i) :
    sumR n f ≤ sumR n g := by
  induction n with
  | zero => simp [sumR]
  | succ k ih =>
    simp only [sumR]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem sumR_add_fn (n : Nat) (f g : Nat → Int) :
    sumR n (fun i => f i + g i) = sumR n f + sumR n g := by
  induction n with
  | zero => simp [sumR]
  | succ k ih => simp only [sumR, ih]; omega

theorem sumR_sub_fn (n : Nat) (f g : Nat → Int) :
    sumR n (fun i => f i - g i) = sumR n f - sumR n g := by
  induction n with
  | zero => simp [sumR]
  | succ k ih => simp only [sumR, ih]; omega

theorem sumR_mul_const (n : Nat) (c : Int) (f : Nat → Int) :
    sumR n (fun i => c * f i) = c * sumR n f := by
  induction n with
  | zero => simp [sumR]
  | succ k ih => simp only [sumR, ih, Int.mul_add]

theorem sumR_const_val (n : Nat) (c : Int) :
    sumR n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumR]
  | succ k ih => simp only [sumR, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

/-- Exact 1-step shift identity: `∑_{t < T} f(t + 1) - ∑_{t < T} f(t) = f(T) - f(0)`. -/
theorem sumR_shift_one (T : Nat) (f : Nat → Int) :
    sumR T (fun t => f (t + 1)) - sumR T f = f T - f 0 := by
  induction T with
  | zero => simp [sumR]
  | succ k ih =>
    simp only [sumR]
    omega

/-- **Shift-Boundary Lemma:** If `0 ≤ f i ≤ D` for all `i < T + p`, then
    `∑_{t < T} f(t) - p * D ≤ ∑_{t < T} f(t + p) ≤ ∑_{t < T} f(t) + p * D`. -/
theorem sumR_shift_bounds (T p : Nat) (D : Int) (f : Nat → Int)
    (hb : ∀ i, i < T + p → 0 ≤ f i ∧ f i ≤ D) :
    sumR T f - (p : Int) * D ≤ sumR T (fun t => f (t + p)) ∧
    sumR T (fun t => f (t + p)) ≤ sumR T f + (p : Int) * D := by
  induction p with
  | zero =>
    simp only [Nat.add_zero, Int.natCast_zero, Int.zero_mul, Int.sub_zero, Int.add_zero]
    exact ⟨Int.le_refl _, Int.le_refl _⟩
  | succ k ih =>
    have hb_k : ∀ i, i < T + k → 0 ≤ f i ∧ f i ≤ D := fun i hi => hb i (by omega)
    obtain ⟨hlo, hhi⟩ := ih hb_k
    have hstep := sumR_shift_one T (fun t => f (t + k))
    simp only [Nat.zero_add] at hstep
    have hcongr : sumR T (fun t => f (t + (k + 1))) = sumR T (fun t => f ((t + 1) + k)) :=
      sumR_congr (fun t _ => by congr 1; omega)
    rw [hcongr]
    have hT := hb (T + k) (by omega)
    have h0 := hb k (by omega)
    have hcast : ((k + 1 : Nat) : Int) * D = (k : Int) * D + D := by
      rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
    rw [hcast]
    omega

/-- **1D Telescoping Identity (forward):** `∑_{i < L} (g(i) - g(i+1)) = g(0) - g(L)`. -/
theorem sumR_telescope_down (L : Nat) (g : Nat → Int) :
    sumR L (fun i => g i - g (i + 1)) = g 0 - g L := by
  induction L with
  | zero => simp [sumR]
  | succ k ih => simp only [sumR, ih]; omega

/-- **1D Telescoping Identity (backward):** `∑_{i < L} (g(i+1) - g(i)) = g(L) - g(0)`. -/
theorem sumR_telescope_up (L : Nat) (g : Nat → Int) :
    sumR L (fun i => g (i + 1) - g i) = g L - g 0 := by
  induction L with
  | zero => simp [sumR]
  | succ k ih => simp only [sumR, ih]; omega

/-- Swapping two finite sums `∑_{a < A} ∑_{b < B} f a b = ∑_{b < B} ∑_{a < A} f a b`. -/
theorem sumR_swap (A B : Nat) (f : Nat → Nat → Int) :
    sumR A (fun a => sumR B (fun b => f a b)) =
    sumR B (fun b => sumR A (fun a => f a b)) := by
  induction A with
  | zero =>
    simp only [sumR]
    symm
    have hz : sumR B (fun _ => (0 : Int)) = 0 := by rw [sumR_const_val, Int.mul_zero]
    exact hz
  | succ k ih =>
    simp only [sumR, ih]
    rw [← sumR_add_fn]

/-! ## Part 5. Scale-`d` Shift Summation & 2D `(2^a · 9^b)` Telescoping Closure (`6/13`) -/

/-- Shifted pair-moment sum `G T y2 δ = ∑_{t < T} y2 t (t + δ)`. -/
def pairSum (T : Nat) (y2 : Nat → Nat → Int) (δ : Nat) : Int :=
  sumR T (fun t => y2 t (t + δ))

theorem pairSum_bounds {N D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int}
    {y3 : Nat → Nat → Nat → Int} (h : SA2FullFeasible N D y1 y2 y3)
    {T δ : Nat} (hlt : T + δ ≤ N) :
    0 ≤ pairSum T y2 δ ∧ pairSum T y2 δ ≤ (T : Int) * (D : Int) := by
  unfold pairSum
  constructor
  · have h0 : (0 : Int) = sumR T (fun _ => (0 : Int)) := by rw [sumR_const_val, Int.mul_zero]
    rw [h0]
    exact sumR_le_sumR (fun t ht => (h.y2_bounds (by omega) (by omega)).1)
  · have hD : (T : Int) * (D : Int) = sumR T (fun _ => (D : Int)) := (sumR_const_val T (D : Int)).symm
    rw [hD]
    exact sumR_le_sumR (fun t ht => (h.y2_bounds (by omega) (by omega)).2)

/-- **Combined Scale-`d` Inequality (`8 * A + B` summed over `t ∈ [0, T)`):**
    For any `SA2FullFeasible N D`, `d > 0`, and `T + 10 * d ≤ N`:
    ```
      39 * sumY1 T y1 ≤ 18 * T * D
        + (10 * (G(d) - G(2d)) + 2 * (G(4d) - G(2d)) + 8 * (G(9d) - G(d)))
        + 356 * d * D.
    ``` -/
theorem AB_combined_scale {N D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int}
    {y3 : Nat → Nat → Nat → Int} (h : SA2FullFeasible N D y1 y2 y3)
    {T d : Nat} (hd : 0 < d) (hlt : T + 10 * d ≤ N) :
    39 * sumY1 T y1 ≤
      18 * (T : Int) * (D : Int)
      + (10 * (pairSum T y2 d - pairSum T y2 (2 * d))
         + 2 * (pairSum T y2 (4 * d) - pairSum T y2 (2 * d))
         + 8 * (pairSum T y2 (9 * d) - pairSum T y2 d))
      + 356 * (d : Int) * (D : Int) := by
  -- Helper: shift bound for y1(t + p)
  have sy1 : ∀ p, T + p ≤ N →
      sumY1 T y1 - (p : Int) * (D : Int) ≤ sumR T (fun t => y1 (t + p)) := fun p hp =>
    (sumR_shift_bounds T p (D : Int) y1 (fun i hi => ⟨h.lo1 i (by omega), h.hi1 i (by omega)⟩)).1
  -- Helper: shift bounds for y2(t + p, t + p + δ)
  have sy2 : ∀ p δ, T + p + δ ≤ N →
      pairSum T y2 δ - (p : Int) * (D : Int) ≤ sumR T (fun t => y2 (t + p) (t + p + δ)) ∧
      sumR T (fun t => y2 (t + p) (t + p + δ)) ≤ pairSum T y2 δ + (p : Int) * (D : Int) :=
    fun p δ hp =>
      sumR_shift_bounds T p (D : Int) (fun i => y2 i (i + δ))
        (fun i hi => h.y2_bounds (by omega) (by omega))
  -- 1. Sum A_pointwise over t < T:
  have hA_pt : ∀ t, t < T →
      y1 t + y1 (t + 6 * d) + 2 * y1 (t + 9 * d) ≤
        2 * (D : Int)
        + y2 t (t + 9 * d)
        + y2 (t + 6 * d) (t + 6 * d + 3 * d)
        - y2 (t + 3 * d) (t + 3 * d + 3 * d)
        - y2 (t + 5 * d) (t + 5 * d + 2 * d)
        - y2 (t + 8 * d) (t + 8 * d + 2 * d) := by
    intro t ht
    have hpt := A_pointwise h (t := t) (d := d) hd (by omega)
    have e1 : t + 6 * d + 3 * d = t + 9 * d := by omega
    have e2 : t + 3 * d + 3 * d = t + 6 * d := by omega
    have e3 : t + 5 * d + 2 * d = t + 7 * d := by omega
    have e4 : t + 8 * d + 2 * d = t + 10 * d := by omega
    rw [e1, e2, e3, e4]; exact hpt
  have hA_sum := sumR_le_sumR hA_pt
  simp only [sumR_add_fn, sumR_sub_fn, sumR_mul_const, sumR_const_val] at hA_sum
  have hy1_6 := sy1 (6 * d) (by omega)
  have hy1_9 := sy1 (9 * d) (by omega)
  -- Direct 3d-shift difference: sumR T (y2 (t+6d) (t+9d)) - sumR T (y2 (t+3d) (t+6d)) ≤ 3*d*D
  have h3d_diff :
      sumR T (fun t => y2 (t + 6 * d) (t + 6 * d + 3 * d)) -
      sumR T (fun t => y2 (t + 3 * d) (t + 3 * d + 3 * d)) ≤ (3 * d : Nat) * (D : Int) := by
    have hsh := (sumR_shift_bounds T (3 * d) (D : Int)
      (fun i => y2 (i + 3 * d) (i + 3 * d + 3 * d))
      (fun i hi => h.y2_bounds (by omega) (by omega))).2
    have hcg : sumR T (fun t => y2 (t + 3 * d + 3 * d) (t + 3 * d + 3 * d + 3 * d)) =
               sumR T (fun t => y2 (t + 6 * d) (t + 6 * d + 3 * d)) :=
      sumR_congr (fun t _ => by congr 1 <;> omega)
    rw [hcg] at hsh
    omega
  have hy2_5_2 := (sy2 (5 * d) (2 * d) (by omega)).1
  have hy2_8_2 := (sy2 (8 * d) (2 * d) (by omega)).1
  have hA_clean : 4 * sumY1 T y1 ≤
      2 * (T : Int) * (D : Int) + pairSum T y2 (9 * d) - 2 * pairSum T y2 (2 * d) +
      40 * (d : Int) * (D : Int) := by
    unfold sumY1 pairSum at *
    have h1 : ((6 * d : Nat) : Int) * (D : Int) = 6 * ((d : Int) * (D : Int)) := by
      rw [Int.natCast_mul]; ac_rfl
    have h2 : ((9 * d : Nat) : Int) * (D : Int) = 9 * ((d : Int) * (D : Int)) := by
      rw [Int.natCast_mul]; ac_rfl
    have h3 : ((3 * d : Nat) : Int) * (D : Int) = 3 * ((d : Int) * (D : Int)) := by
      rw [Int.natCast_mul]; ac_rfl
    have h4 : ((5 * d : Nat) : Int) * (D : Int) = 5 * ((d : Int) * (D : Int)) := by
      rw [Int.natCast_mul]; ac_rfl
    have h5 : ((8 * d : Nat) : Int) * (D : Int) = 8 * ((d : Int) * (D : Int)) := by
      rw [Int.natCast_mul]; ac_rfl
    have h6 : 2 * ((T : Int) * (D : Int)) = 2 * (T : Int) * (D : Int) := by ac_rfl
    have h8 : 40 * (d : Int) * (D : Int) = 40 * ((d : Int) * (D : Int)) := by ac_rfl
    rw [h1] at hy1_6; rw [h2] at hy1_9; rw [h3] at h3d_diff
    rw [h4] at hy2_5_2; rw [h5] at hy2_8_2; rw [h6] at hA_sum; rw [h8]
    omega
  -- 2. Sum B_pointwise over t < T:
  have hB_pt : ∀ t, t < T →
      y1 t + 2 * y1 (t + 2 * d) + y1 (t + 3 * d) + 2 * y1 (t + 4 * d) + y1 (t + 6 * d) ≤
        2 * (D : Int)
        + y2 (t + 2 * d) (t + 2 * d + d)
        + y2 (t + 3 * d) (t + 3 * d + d)
        + y2 t (t + 2 * d)
        + 2 * y2 (t + 2 * d) (t + 2 * d + 2 * d)
        + y2 (t + 4 * d) (t + 4 * d + 2 * d)
        + y2 t (t + 4 * d)
        + y2 (t + 2 * d) (t + 2 * d + 4 * d) := by
    intro t ht
    have hpt := B_pointwise h (t := t) (d := d) hd (by omega)
    have e1 : t + 2 * d + d = t + 3 * d := by omega
    have e2 : t + 3 * d + d = t + 4 * d := by omega
    have e3 : t + 2 * d + 2 * d = t + 4 * d := by omega
    have e4 : t + 4 * d + 2 * d = t + 6 * d := by omega
    have e5 : t + 2 * d + 4 * d = t + 6 * d := by omega
    rw [e1, e2, e3, e4, e5]; exact hpt
  have hB_sum := sumR_le_sumR hB_pt
  simp only [sumR_add_fn, sumR_mul_const, sumR_const_val] at hB_sum
  have hy1_2 := sy1 (2 * d) (by omega)
  have hy1_3 := sy1 (3 * d) (by omega)
  have hy1_4 := sy1 (4 * d) (by omega)
  have hy2_2_1 := (sy2 (2 * d) d (by omega)).2
  have hy2_3_1 := (sy2 (3 * d) d (by omega)).2
  have hy2_2_2 := (sy2 (2 * d) (2 * d) (by omega)).2
  have hy2_4_2 := (sy2 (4 * d) (2 * d) (by omega)).2
  have hy2_2_4 := (sy2 (2 * d) (4 * d) (by omega)).2
  have hB_clean : 7 * sumY1 T y1 ≤
      2 * (T : Int) * (D : Int)
      + 2 * pairSum T y2 d + 4 * pairSum T y2 (2 * d) + 2 * pairSum T y2 (4 * d)
      + 36 * (d : Int) * (D : Int) := by
    unfold sumY1 pairSum at *
    have c2 : ((2 * d : Nat) : Int) * (D : Int) = 2 * ((d : Int) * (D : Int)) := by rw [Int.natCast_mul]; ac_rfl
    have c3 : ((3 * d : Nat) : Int) * (D : Int) = 3 * ((d : Int) * (D : Int)) := by rw [Int.natCast_mul]; ac_rfl
    have c4 : ((4 * d : Nat) : Int) * (D : Int) = 4 * ((d : Int) * (D : Int)) := by rw [Int.natCast_mul]; ac_rfl
    have c6 : ((6 * d : Nat) : Int) * (D : Int) = 6 * ((d : Int) * (D : Int)) := by rw [Int.natCast_mul]; ac_rfl
    have cT1 : 2 * ((T : Int) * (D : Int)) = 2 * (T : Int) * (D : Int) := by ac_rfl
    have c36 : 36 * (d : Int) * (D : Int) = 36 * ((d : Int) * (D : Int)) := by ac_rfl
    rw [c2] at hy1_2 hy2_2_1 hy2_2_2 hy2_2_4
    rw [c3] at hy1_3 hy2_3_1
    rw [c4] at hy1_4 hy2_4_2
    rw [c6] at hy1_6
    rw [cT1] at hB_sum
    rw [c36]
    omega
  -- 3. Combine 8 * hA_clean + 1 * hB_clean:
  have cT18 : 18 * (T : Int) * (D : Int) = 18 * ((T : Int) * (D : Int)) := by ac_rfl
  have cT2  : 2 * (T : Int) * (D : Int) = 2 * ((T : Int) * (D : Int)) := by ac_rfl
  have c40  : 40 * (d : Int) * (D : Int) = 40 * ((d : Int) * (D : Int)) := by ac_rfl
  have c36  : 36 * (d : Int) * (D : Int) = 36 * ((d : Int) * (D : Int)) := by ac_rfl
  have c356 : 356 * (d : Int) * (D : Int) = 356 * ((d : Int) * (D : Int)) := by ac_rfl
  rw [cT2, c40] at hA_clean
  rw [cT2, c36] at hB_clean
  rw [cT18, c356]
  omega

/-- Helper: `2^a * 9^b ≤ 18^L` whenever `a ≤ L` and `b ≤ L`. -/
theorem pow2_mul_pow9_le (a b L : Nat) (ha : a ≤ L) (hb : b ≤ L) :
    2 ^ a * 9 ^ b ≤ 18 ^ L := by
  have h1 : 2 ^ a ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) ha
  have h2 : 9 ^ b ≤ 9 ^ L := Nat.pow_le_pow_right (by decide) hb
  have h3 : 2 ^ a * 9 ^ b ≤ 2 ^ L * 9 ^ L := Nat.mul_le_mul h1 h2
  have h4 : 2 ^ L * 9 ^ L = 18 ^ L := by
    rw [← Nat.mul_pow]
  omega

theorem pow2_mul_pow9_pos (a b : Nat) : 0 < 2 ^ a * 9 ^ b :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))

/-- **Master Finite-`N` Multiplicative-Følner `(2^a · 9^b)` Telescoping Upper Bound:**
    For EVERY `L ≥ 1`, EVERY `N : Nat`, and EVERY `SA2FullFeasible N D y1 y2 y3`:
    ```
      39 * L^2 * sumY1 N y1 ≤ ((18 * L^2 + 20 * L) * N + 746 * L^2 * 18^L) * D.
    ```
    Notice dividing by `39 * L^2 * N * D` gives `U(N)/N ≤ 6/13 + 20/(39*L) + 746*18^L/(39*N)`. -/
theorem sa2Full_telescoping_bound (L : Nat) (hL : 1 ≤ L) (N D : Nat)
    {y1 : Nat → Int} {y2 : Nat → Nat → Int} {y3 : Nat → Nat → Nat → Int}
    (h : SA2FullFeasible N D y1 y2 y3) :
    39 * (L : Int) * (L : Int) * sumY1 N y1 ≤
      ((18 * (L : Int) * (L : Int) + 20 * (L : Int)) * (N : Int) +
        746 * (L : Int) * (L : Int) * ((18 ^ L : Nat) : Int)) * (D : Int) := by
  have hD_nn : (0 : Int) ≤ (D : Int) := by have := h.D_pos; omega
  have hL_nn : (0 : Int) ≤ (L : Int) := by omega
  have hL2_nn : (0 : Int) ≤ (L : Int) * (L : Int) := Int.mul_nonneg hL_nn hL_nn
  -- Trivial bound sumY1 k y1 ≤ k * D for all k ≤ N:
  have hsum_le : ∀ k, k ≤ N → sumY1 k y1 ≤ (k : Int) * (D : Int) := by
    intro k hk
    unfold sumY1
    have hD : (k : Int) * (D : Int) = sumR k (fun _ => (D : Int)) := (sumR_const_val k (D : Int)).symm
    rw [hD]
    exact sumR_le_sumR (fun i hi => h.hi1 i (by omega))
  -- Case 1: N ≤ 10 * 18^L — immediate from sumY1 N y1 ≤ N * D ≤ 10 * 18^L * D!
  if hsmall : N ≤ 10 * 18 ^ L then
    have htriv := hsum_le N (Nat.le_refl N)
    have hN_le : (N : Int) ≤ 10 * ((18 ^ L : Nat) : Int) := by omega
    have hND : (N : Int) * (D : Int) ≤ 10 * ((18 ^ L : Nat) : Int) * (D : Int) :=
      Int.mul_le_mul_of_nonneg_right hN_le hD_nn
    have h1 : sumY1 N y1 ≤ 10 * ((18 ^ L : Nat) : Int) * (D : Int) := Int.le_trans htriv hND
    have h39L2_nn : (0 : Int) ≤ 39 * (L : Int) * (L : Int) := by
      have : 39 * (L : Int) * (L : Int) = 39 * ((L : Int) * (L : Int)) := by ac_rfl
      rw [this]; exact Int.mul_nonneg (by decide) hL2_nn
    have hmul := Int.mul_le_mul_of_nonneg_left h1 h39L2_nn
    have hstep1 : 39 * (L : Int) * (L : Int) * (10 * ((18 ^ L : Nat) : Int) * (D : Int)) =
        390 * ((L : Int) * (L : Int) * ((18 ^ L : Nat) : Int) * (D : Int)) := by ac_rfl
    have hstep2 : 746 * (L : Int) * (L : Int) * ((18 ^ L : Nat) : Int) * (D : Int) =
        746 * ((L : Int) * (L : Int) * ((18 ^ L : Nat) : Int) * (D : Int)) := by ac_rfl
    have hpos_core : (0 : Int) ≤ (L : Int) * (L : Int) * ((18 ^ L : Nat) : Int) * (D : Int) :=
      Int.mul_nonneg (Int.mul_nonneg hL2_nn (Int.natCast_nonneg _)) hD_nn
    have hpos_N : (0 : Int) ≤ (18 * (L : Int) * (L : Int) + 20 * (L : Int)) * (N : Int) * (D : Int) :=
      Int.mul_nonneg (Int.mul_nonneg (by
        have : 18 * (L : Int) * (L : Int) = 18 * ((L : Int) * (L : Int)) := by ac_rfl
        rw [this]; have := Int.mul_nonneg (show (0 : Int) ≤ 18 by decide) hL2_nn; omega) (Int.natCast_nonneg _)) hD_nn
    rw [hstep1] at hmul
    rw [Int.add_mul, hstep2]
    omega
  else
    let M := 10 * 18 ^ L
    let T := N - M
    have hTN : T + M = N := by dsimp only [T, M]; omega
    -- Every d = 2^a * 9^b (a < L, b < L) satisfies d ≤ 18^L, hence T + 10*d ≤ N and T + 9*d ≤ N, T + 4*d ≤ N!
    have hscale : ∀ a b, a < L → b < L →
        39 * sumY1 T y1 ≤
          18 * (T : Int) * (D : Int)
          + (10 * (pairSum T y2 (2 ^ a * 9 ^ b) - pairSum T y2 (2 ^ (a + 1) * 9 ^ b))
             + 2 * (pairSum T y2 (2 ^ (a + 2) * 9 ^ b) - pairSum T y2 (2 ^ (a + 1) * 9 ^ b))
             + 8 * (pairSum T y2 (2 ^ a * 9 ^ (b + 1)) - pairSum T y2 (2 ^ a * 9 ^ b)))
          + 356 * ((18 ^ L : Nat) : Int) * (D : Int) := by
      intro a b ha hb
      have hd_le : 2 ^ a * 9 ^ b ≤ 18 ^ L := pow2_mul_pow9_le a b L (by omega) (by omega)
      have hcomb := AB_combined_scale h (T := T) (d := 2 ^ a * 9 ^ b) (pow2_mul_pow9_pos a b) (by omega)
      have e2 : 2 * (2 ^ a * 9 ^ b) = 2 ^ (a + 1) * 9 ^ b := by
        rw [Nat.pow_succ]; ac_rfl
      have e4 : 4 * (2 ^ a * 9 ^ b) = 2 ^ (a + 2) * 9 ^ b := by
        rw [Nat.pow_succ, Nat.pow_succ]
        have h4 : 4 = 2 * 2 := rfl
        rw [h4]; ac_rfl
      have e9 : 9 * (2 ^ a * 9 ^ b) = 2 ^ a * 9 ^ (b + 1) := by
        rw [Nat.pow_succ]; ac_rfl
      rw [e2, e4, e9] at hcomb
      have herr : 356 * ((2 ^ a * 9 ^ b : Nat) : Int) * (D : Int) ≤
                  356 * ((18 ^ L : Nat) : Int) * (D : Int) := by
        have h1 : ((2 ^ a * 9 ^ b : Nat) : Int) ≤ ((18 ^ L : Nat) : Int) := by omega
        have h2 := Int.mul_le_mul_of_nonneg_left h1 (show (0 : Int) ≤ 356 by decide)
        exact Int.mul_le_mul_of_nonneg_right h2 hD_nn
      omega
    -- Sum hscale over b < L, then over a < L!
    have hsum_ab := sumR_le_sumR (n := L) (fun a ha =>
      sumR_le_sumR (n := L) (fun b hb => hscale a b ha hb))
    -- Simplify LHS: L * L * (39 * sumY1 T y1)
    simp only [sumR_const_val] at hsum_ab
    -- Bound the 3 telescoping sums in RHS!
    have hsplit :
        sumR L (fun a => sumR L (fun b =>
          18 * (T : Int) * (D : Int)
          + (10 * (pairSum T y2 (2 ^ a * 9 ^ b) - pairSum T y2 (2 ^ (a + 1) * 9 ^ b))
             + 2 * (pairSum T y2 (2 ^ (a + 2) * 9 ^ b) - pairSum T y2 (2 ^ (a + 1) * 9 ^ b))
             + 8 * (pairSum T y2 (2 ^ a * 9 ^ (b + 1)) - pairSum T y2 (2 ^ a * 9 ^ b)))
          + 356 * ((18 ^ L : Nat) : Int) * (D : Int))) =
        (L : Int) * ((L : Int) * (18 * (T : Int) * (D : Int)))
        + 10 * sumR L (fun b => sumR L (fun a => pairSum T y2 (2 ^ a * 9 ^ b) - pairSum T y2 (2 ^ (a + 1) * 9 ^ b)))
        + 2 * sumR L (fun b => sumR L (fun a => pairSum T y2 (2 ^ (a + 2) * 9 ^ b) - pairSum T y2 (2 ^ (a + 1) * 9 ^ b)))
        + 8 * sumR L (fun a => sumR L (fun b => pairSum T y2 (2 ^ a * 9 ^ (b + 1)) - pairSum T y2 (2 ^ a * 9 ^ b)))
        + (L : Int) * ((L : Int) * (356 * ((18 ^ L : Nat) : Int) * (D : Int))) := by
      simp only [sumR_add_fn, sumR_mul_const, sumR_const_val]
      rw [sumR_swap L L (fun a b => pairSum T y2 (2 ^ a * 9 ^ b) - pairSum T y2 (2 ^ (a + 1) * 9 ^ b))]
      rw [sumR_swap L L (fun a b => pairSum T y2 (2 ^ (a + 2) * 9 ^ b) - pairSum T y2 (2 ^ (a + 1) * 9 ^ b))]
      ac_rfl
    rw [hsplit] at hsum_ab
    -- Bound each of the 3 telescopes by L * (T * D):
    have htel1 : sumR L (fun b => sumR L (fun a =>
        pairSum T y2 (2 ^ a * 9 ^ b) - pairSum T y2 (2 ^ (a + 1) * 9 ^ b))) ≤
        (L : Int) * ((T : Int) * (D : Int)) := by
      have hTD : (L : Int) * ((T : Int) * (D : Int)) = sumR L (fun _ => (T : Int) * (D : Int)) :=
        (sumR_const_val L _).symm
      rw [hTD]
      refine sumR_le_sumR (fun b hb => ?_)
      rw [sumR_telescope_down L (fun a => pairSum T y2 (2 ^ a * 9 ^ b))]
      have h0 := (pairSum_bounds h (T := T) (δ := 2 ^ 0 * 9 ^ b)
        (by have := pow2_mul_pow9_le 0 b L (by omega) (by omega); omega)).2
      have h1 := (pairSum_bounds h (T := T) (δ := 2 ^ L * 9 ^ b)
        (by have := pow2_mul_pow9_le L b L (by omega) (by omega); omega)).1
      omega
    have htel2 : sumR L (fun b => sumR L (fun a =>
        pairSum T y2 (2 ^ (a + 2) * 9 ^ b) - pairSum T y2 (2 ^ (a + 1) * 9 ^ b))) ≤
        (L : Int) * ((T : Int) * (D : Int)) := by
      have hTD : (L : Int) * ((T : Int) * (D : Int)) = sumR L (fun _ => (T : Int) * (D : Int)) :=
        (sumR_const_val L _).symm
      rw [hTD]
      refine sumR_le_sumR (fun b hb => ?_)
      have hcg : sumR L (fun a => pairSum T y2 (2 ^ (a + 2) * 9 ^ b) - pairSum T y2 (2 ^ (a + 1) * 9 ^ b)) =
                 sumR L (fun a => pairSum T y2 (2 ^ ((a + 1) + 1) * 9 ^ b) - pairSum T y2 (2 ^ (a + 1) * 9 ^ b)) :=
        sumR_congr (fun a _ => by rfl)
      rw [hcg, sumR_telescope_up L (fun a => pairSum T y2 (2 ^ (a + 1) * 9 ^ b))]
      have h2L : 2 ^ (L + 1) * 9 ^ b ≤ 2 * 18 ^ L := by
        have hp := pow2_mul_pow9_le L b L (Nat.le_refl L) (by omega)
        have hstep : 2 ^ (L + 1) * 9 ^ b = 2 * (2 ^ L * 9 ^ b) := by rw [Nat.pow_succ]; ac_rfl
        omega
      have hhi := (pairSum_bounds h (T := T) (δ := 2 ^ (L + 1) * 9 ^ b) (by omega)).2
      have hlo := (pairSum_bounds h (T := T) (δ := 2 ^ (0 + 1) * 9 ^ b)
        (by have := pow2_mul_pow9_le 1 b L hL (by omega); omega)).1
      omega
    have htel3 : sumR L (fun a => sumR L (fun b =>
        pairSum T y2 (2 ^ a * 9 ^ (b + 1)) - pairSum T y2 (2 ^ a * 9 ^ b))) ≤
        (L : Int) * ((T : Int) * (D : Int)) := by
      have hTD : (L : Int) * ((T : Int) * (D : Int)) = sumR L (fun _ => (T : Int) * (D : Int)) :=
        (sumR_const_val L _).symm
      rw [hTD]
      refine sumR_le_sumR (fun a ha => ?_)
      rw [sumR_telescope_up L (fun b => pairSum T y2 (2 ^ a * 9 ^ b))]
      have hhi := (pairSum_bounds h (T := T) (δ := 2 ^ a * 9 ^ L)
        (by have := pow2_mul_pow9_le a L L (by omega) (Nat.le_refl L); omega)).2
      have hlo := (pairSum_bounds h (T := T) (δ := 2 ^ a * 9 ^ 0)
        (by have := pow2_mul_pow9_le a 0 L (by omega) (by omega); omega)).1
      omega
    -- Relate sumY1 N y1 to sumY1 T y1 + tail M * D:
    have htail : sumY1 N y1 ≤ sumY1 T y1 + (M : Int) * (D : Int) := by
      unfold sumY1
      rw [← hTN, sumR_add]
      have hrem : sumR M (fun i => y1 (T + i)) ≤ (M : Int) * (D : Int) := by
        have hMD : (M : Int) * (D : Int) = sumR M (fun _ => (D : Int)) := (sumR_const_val M _).symm
        rw [hMD]
        exact sumR_le_sumR (fun i hi => h.hi1 (T + i) (by omega))
      omega
    have h39L2_nn : (0 : Int) ≤ 39 * (L : Int) * (L : Int) := by
      have : 39 * (L : Int) * (L : Int) = 39 * ((L : Int) * (L : Int)) := by ac_rfl
      rw [this]; exact Int.mul_nonneg (by decide) hL2_nn
    have htail_mul := Int.mul_le_mul_of_nonneg_left htail h39L2_nn
    -- Also T ≤ N ⇒ (18 L^2 + 20 L) * T * D ≤ (18 L^2 + 20 L) * N * D:
    have hTN_le : (T : Int) * (D : Int) ≤ (N : Int) * (D : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) hD_nn
    have hcoeff_nn : (0 : Int) ≤ 18 * (L : Int) * (L : Int) + 20 * (L : Int) := by
      have : 18 * (L : Int) * (L : Int) = 18 * ((L : Int) * (L : Int)) := by ac_rfl
      rw [this]; have := Int.mul_nonneg (show (0 : Int) ≤ 18 by decide) hL2_nn; omega
    have hTN_scaled := Int.mul_le_mul_of_nonneg_left hTN_le hcoeff_nn
    -- Combine algebraically (390 + 356 = 746!):
    have eL1 : (L : Int) * ((L : Int) * (39 * sumY1 T y1)) =
        39 * (L : Int) * (L : Int) * sumY1 T y1 := by ac_rfl
    have eL2 : 39 * (L : Int) * (L : Int) * (sumY1 T y1 + (M : Int) * (D : Int)) =
        39 * (L : Int) * (L : Int) * sumY1 T y1 + 390 * ((L : Int) * (L : Int) * ((18 ^ L : Nat) : Int) * (D : Int)) := by
      rw [Int.mul_add]
      congr 1
      have hM : (M : Int) = 10 * ((18 ^ L : Nat) : Int) := by dsimp only [M]; rw [Int.natCast_mul]; rfl
      rw [hM]; ac_rfl
    have eR1 : (L : Int) * ((L : Int) * (18 * (T : Int) * (D : Int))) =
        18 * (L : Int) * (L : Int) * ((T : Int) * (D : Int)) := by ac_rfl
    have eR2 : (L : Int) * ((L : Int) * (356 * ((18 ^ L : Nat) : Int) * (D : Int))) =
        356 * ((L : Int) * (L : Int) * ((18 ^ L : Nat) : Int) * (D : Int)) := by ac_rfl
    have eR3 : (18 * (L : Int) * (L : Int) + 20 * (L : Int)) * ((T : Int) * (D : Int)) =
        18 * (L : Int) * (L : Int) * ((T : Int) * (D : Int)) + 20 * ((L : Int) * ((T : Int) * (D : Int))) := by
      rw [Int.add_mul]; congr 1; ac_rfl
    have eR4 : (18 * (L : Int) * (L : Int) + 20 * (L : Int)) * ((N : Int) * (D : Int)) =
        (18 * (L : Int) * (L : Int) + 20 * (L : Int)) * (N : Int) * (D : Int) := by ac_rfl
    have eR5 : 746 * (L : Int) * (L : Int) * ((18 ^ L : Nat) : Int) * (D : Int) =
        746 * ((L : Int) * (L : Int) * ((18 ^ L : Nat) : Int) * (D : Int)) := by ac_rfl
    rw [eL1, eR1, eR2] at hsum_ab
    rw [eL2] at htail_mul
    rw [eR3, eR4] at hTN_scaled
    rw [Int.add_mul, eR5]
    omega

/-- **HEADLINE THEOREM — EXACT ZERO-GAP RESOLUTION OF P5 TIER-B OPEN PROBLEM `Q6`:**
    $$\lim_{N \to \infty} \frac{U(N)}{N} \;=\; \frac{6}{13}.$$
    For EVERY precision `m ≥ 1` (`ε = 1/m`), there exists an explicit `N0` such that
    for EVERY `N ≥ N0`:
    1. **(Exact Lower Bound)** There exists a `SA2FullFeasible N 13` moment vector attaining
       density `6/13` exactly (`sumY1 N y1 = 6 * N`); AND
    2. **(Matching Upper Bound)** EVERY `SA2FullFeasible N D` moment vector satisfies
       `sumY1 N y1 / (N * D) ≤ 6/13 + 1/m` (cross-multiplied in exact integers as
       `13 * m * sumY1 N y1 ≤ (6 * m + 13) * N * D`). -/
theorem sa2Full_exact_limit_six_thirteenths (m : Nat) (hm : 1 ≤ m) :
    ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
      (∃ y1 y2 y3, SA2FullFeasible N 13 y1 y2 y3 ∧ sumY1 N y1 = 6 * (N : Int)) ∧
      (∀ (D : Nat) (y1 : Nat → Int) (y2 : Nat → Nat → Int) (y3 : Nat → Nat → Nat → Int),
        SA2FullFeasible N D y1 y2 y3 →
        13 * (m : Int) * sumY1 N y1 ≤ (6 * (m : Int) + 13) * (N : Int) * (D : Int)) := by
  let L := 2 * m
  have hL : 1 ≤ L := by dsimp only [L]; omega
  refine ⟨40 * m * 18 ^ L, fun N hN => ⟨?_, ?_⟩⟩
  · exact ⟨y1_6_13, y2_6_13, y3_6_13, sa2Full_six_thirteenths_lower N⟩
  · intro D y1 y2 y3 h
    have htel := sa2Full_telescoping_bound L hL N D h
    have hD_nn : (0 : Int) ≤ (D : Int) := by have := h.D_pos; omega
    have hL_pos : (0 : Int) < (L : Int) := by omega
    -- Goal: 13 * m * sumY1 ≤ (6*m + 13) * N * D.
    -- Multiply by 3 * L^2 > 0:
    --   LHS * (3 * L^2) = m * (39 * L^2 * sumY1)
    --   ≤ m * ((18 L^2 + 20 L) * N + 746 L^2 * 18^L) * D
    --   ≤ (3 * L^2) * (6*m + 13) * N * D
    -- Check the slack at L = 2*m and N ≥ 40 * m * 18^L:
    --   RHS - LHS = 3*L^2*13*N - (20*L*m*N + 746*L^2*m*18^L)
    --             = (39*L^2 - 20*L*m)*N - 746*L^2*m*18^L
    --             = (156 m^2 - 40 m^2)*N - 746 * 4 m^2 * m * 18^L
    --             = 116 m^2 * N - 2984 m^3 * 18^L
    --             ≥ 116 m^2 * (40 m * 18^L) - 2984 m^3 * 18^L
    --             = (4640 - 2984) m^3 * 18^L = 1656 m^3 * 18^L ≥ 0 !!
    have hm_nn : (0 : Int) ≤ (m : Int) := by omega
    have hstep1 := Int.mul_le_mul_of_nonneg_left htel hm_nn
    have hN_ge : 40 * (m : Int) * ((18 ^ L : Nat) : Int) ≤ (N : Int) := by
      have hcast : ((40 * m * 18 ^ L : Nat) : Int) = 40 * (m : Int) * ((18 ^ L : Nat) : Int) := by
        rw [Int.natCast_mul, Int.natCast_mul]; rfl
      omega
    have hm2_nn : (0 : Int) ≤ (m : Int) * (m : Int) := Int.mul_nonneg hm_nn hm_nn
    have hm3_nn : (0 : Int) ≤ (m : Int) * (m : Int) * (m : Int) := Int.mul_nonneg hm2_nn hm_nn
    have hpow_nn : (0 : Int) ≤ ((18 ^ L : Nat) : Int) := Int.natCast_nonneg _
    have hgap :
        (m : Int) * ((18 * (L : Int) * (L : Int) + 20 * (L : Int)) * (N : Int) +
          746 * (L : Int) * (L : Int) * ((18 ^ L : Nat) : Int)) ≤
        3 * (L : Int) * (L : Int) * ((6 * (m : Int) + 13) * (N : Int)) := by
      have hLeq : (L : Int) = 2 * (m : Int) := by dsimp only [L]; omega
      rw [hLeq]
      -- Simplify both sides in terms of m^2 * N and m^3 * 18^L:
      have h1 : (m : Int) * ((18 * (2 * (m : Int)) * (2 * (m : Int)) + 20 * (2 * (m : Int))) * (N : Int) +
          746 * (2 * (m : Int)) * (2 * (m : Int)) * ((18 ^ L : Nat) : Int)) =
          72 * ((m : Int) * (m : Int) * (m : Int) * (N : Int))
          + 40 * ((m : Int) * (m : Int) * (N : Int))
          + 2984 * ((m : Int) * (m : Int) * (m : Int) * ((18 ^ L : Nat) : Int)) := by
        have a1 : 18 * (2 * (m : Int)) * (2 * (m : Int)) = 72 * ((m : Int) * (m : Int)) := by ac_rfl
        have a2 : 20 * (2 * (m : Int)) = 40 * (m : Int) := by ac_rfl
        have a3 : 746 * (2 * (m : Int)) * (2 * (m : Int)) = 2984 * ((m : Int) * (m : Int)) := by ac_rfl
        rw [a1, a2, a3, Int.add_mul, Int.mul_add, Int.mul_add]
        have b1 : (m : Int) * (72 * ((m : Int) * (m : Int)) * (N : Int)) =
            72 * ((m : Int) * (m : Int) * (m : Int) * (N : Int)) := by ac_rfl
        have b2 : (m : Int) * (40 * (m : Int) * (N : Int)) =
            40 * ((m : Int) * (m : Int) * (N : Int)) := by ac_rfl
        have b3 : (m : Int) * (2984 * ((m : Int) * (m : Int)) * ((18 ^ L : Nat) : Int)) =
            2984 * ((m : Int) * (m : Int) * (m : Int) * ((18 ^ L : Nat) : Int)) := by ac_rfl
        rw [b1, b2, b3]
      have h2 : 3 * (2 * (m : Int)) * (2 * (m : Int)) * ((6 * (m : Int) + 13) * (N : Int)) =
          72 * ((m : Int) * (m : Int) * (m : Int) * (N : Int))
          + 156 * ((m : Int) * (m : Int) * (N : Int)) := by
        have a1 : 3 * (2 * (m : Int)) * (2 * (m : Int)) = 12 * ((m : Int) * (m : Int)) := by ac_rfl
        rw [a1, Int.add_mul, Int.mul_add]
        have b1 : 12 * ((m : Int) * (m : Int)) * (6 * (m : Int) * (N : Int)) =
            72 * ((m : Int) * (m : Int) * (m : Int) * (N : Int)) := by ac_rfl
        have b2 : 12 * ((m : Int) * (m : Int)) * (13 * (N : Int)) =
            156 * ((m : Int) * (m : Int) * (N : Int)) := by ac_rfl
        rw [b1, b2]
      rw [h1, h2]
      have hN_mul := Int.mul_le_mul_of_nonneg_left hN_ge hm2_nn
      have h3 : (m : Int) * (m : Int) * (40 * (m : Int) * ((18 ^ L : Nat) : Int)) =
          40 * ((m : Int) * (m : Int) * (m : Int) * ((18 ^ L : Nat) : Int)) := by ac_rfl
      rw [h3] at hN_mul
      have h4 : (0 : Int) ≤ (m : Int) * (m : Int) * (m : Int) * ((18 ^ L : Nat) : Int) :=
        Int.mul_nonneg hm3_nn hpow_nn
      omega
    have hgapD := Int.mul_le_mul_of_nonneg_right hgap hD_nn
    have hcomb : 3 * (L : Int) * (L : Int) * (13 * (m : Int) * sumY1 N y1) ≤
                 3 * (L : Int) * (L : Int) * ((6 * (m : Int) + 13) * (N : Int) * (D : Int)) := by
      have eL : 3 * (L : Int) * (L : Int) * (13 * (m : Int) * sumY1 N y1) =
          (m : Int) * (39 * (L : Int) * (L : Int) * sumY1 N y1) := by ac_rfl
      have eM : (m : Int) * (((18 * (L : Int) * (L : Int) + 20 * (L : Int)) * (N : Int) +
          746 * (L : Int) * (L : Int) * ((18 ^ L : Nat) : Int)) * (D : Int)) =
          (m : Int) * ((18 * (L : Int) * (L : Int) + 20 * (L : Int)) * (N : Int) +
          746 * (L : Int) * (L : Int) * ((18 ^ L : Nat) : Int)) * (D : Int) := by ac_rfl
      have eR : 3 * (L : Int) * (L : Int) * ((6 * (m : Int) + 13) * (N : Int)) * (D : Int) =
          3 * (L : Int) * (L : Int) * ((6 * (m : Int) + 13) * (N : Int) * (D : Int)) := by ac_rfl
      rw [eL]
      rw [eM] at hstep1
      rw [eR] at hgapD
      exact Int.le_trans hstep1 hgapD
    have h3L2_pos : (0 : Int) < 3 * (L : Int) * (L : Int) := by
      have hL2_pos : (0 : Int) < (L : Int) * (L : Int) := Int.mul_pos hL_pos hL_pos
      have : 3 * (L : Int) * (L : Int) = 3 * ((L : Int) * (L : Int)) := by ac_rfl
      rw [this]; exact Int.mul_pos (by decide) hL2_pos
    exact Int.le_of_mul_le_mul_left hcomb h3L2_pos

/-! ## Part 6. Exact Quadratic-Denominator All-Round Sherali-Adams Ladder on `H_3(N)` (`Q7`) -/

/-- Deduplicate a list of `Nat` sites (preserving membership). -/
def dedup : List Nat → List Nat
  | [] => []
  | x :: xs => if xs.elem x then dedup xs else x :: dedup xs

theorem mem_dedup : ∀ (l : List Nat) (z : Nat), z ∈ dedup l ↔ z ∈ l
  | [], _ => by simp [dedup]
  | x :: xs, z => by
    unfold dedup
    cases h : xs.elem x with
    | true =>
      simp only [↓reduceIte, mem_dedup xs z]
      have hx : x ∈ xs := List.mem_of_elem_eq_true h
      constructor
      · intro hz; exact List.mem_cons_of_mem x hz
      · intro hz
        rcases List.mem_cons.mp hz with rfl | hzs
        · exact hx
        · exact hzs
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, mem_dedup xs z]

theorem dedup_nodup : ∀ l : List Nat, (dedup l).Nodup
  | [] => List.nodup_nil
  | x :: xs => by
    unfold dedup
    cases h : xs.elem x with
    | true => simp only [↓reduceIte]; exact dedup_nodup xs
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hnot : x ∉ dedup xs := by
        intro hm
        have hmem : x ∈ xs := (mem_dedup xs x).mp hm
        have ht := List.elem_eq_true_of_mem hmem
        rw [ht] at h; cases h
      exact List.nodup_cons.mpr ⟨hnot, dedup_nodup xs⟩

/-- Exact cardinality of the underlying set of a list `S`. -/
def setCard (S : List Nat) : Nat := (dedup S).length

theorem setCard_cons_of_mem {x : Nat} {S : List Nat} (hx : x ∈ S) :
    setCard (x :: S) = setCard S := by
  unfold setCard
  have ht : S.elem x = true := List.elem_eq_true_of_mem hx
  simp only [dedup, ht, ↓reduceIte]

theorem setCard_cons_of_not_mem {x : Nat} {S : List Nat} (hx : x ∉ S) :
    setCard (x :: S) = setCard S + 1 := by
  unfold setCard
  have hf : S.elem x = false := by
    cases h : S.elem x with
    | false => rfl
    | true => exact False.elim (hx (List.mem_of_elem_eq_true h))
  simp only [dedup, hf, Bool.false_eq_true, ↓reduceIte, List.length_cons]

/-- Elementary pigeonhole bound: if `L₁` is `Nodup` and every element of `L₁` lies in `L₂`,
    then `L₁.length ≤ L₂.length`. -/
theorem nodup_subset_length_le : ∀ (L₁ L₂ : List Nat),
    L₁.Nodup → (∀ x, x ∈ L₁ → x ∈ L₂) → L₁.length ≤ L₂.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, L₂, hnod, hsub => by
    have ⟨hx_not_xs, hnod_xs⟩ := List.nodup_cons.mp hnod
    have hxL2 : x ∈ L₂ := hsub x (List.mem_cons_self ..)
    let L2' := L₂.erase x
    have hsub' : ∀ y, y ∈ xs → y ∈ L2' := by
      intro y hy
      have hyne : y ≠ x := fun h => hx_not_xs (h ▸ hy)
      exact (List.mem_erase_of_ne hyne).mpr (hsub y (List.mem_cons_of_mem x hy))
    have hih := nodup_subset_length_le xs L2' hnod_xs hsub'
    have herase : L2'.length + 1 = L₂.length := by
      dsimp only [L2']
      rw [List.length_erase_of_mem hxL2]
      have hpos : 0 < L₂.length := List.length_pos_of_mem hxL2
      omega
    simp only [List.length_cons]
    omega

/-- Exact Sherali-Adams Boolean atom evaluation `∑_{K ⊆ B} (-1)^|K| μ(A ∪ K)`,
    defined structurally on `B` (for `Nodup` disjoint `A, B`). -/
def atomEval (μ : List Nat → Int) (A : List Nat) : List Nat → Int
  | [] => μ A
  | b :: Bs => atomEval μ A Bs - atomEval μ (b :: A) Bs

/-- Exact `t`-variable lifted 3-AP constraint:
    `E[(2 - x_a - x_{a+d} - x_{a+2d}) * ∏_{i ∈ A} x_i * ∏_{j ∈ B} (1 - x_j)]`. -/
def ap3LiftEval (μ : List Nat → Int) (a d : Nat) (A B : List Nat) : Int :=
  2 * atomEval μ A B
    - atomEval μ (a :: A) B
    - atomEval μ ((a + d) :: A) B
    - atomEval μ ((a + 2 * d) :: A) B

/-- General Round-`t` Sherali-Adams feasibility on the 3-AP hypergraph `H_3(N)` at scale `D > 0`:
    - `μ [] = D`,
    - `μ` is set-invariant (depends only on the underlying finite set of sites),
    - `μ` vanishes on every list containing a 3-AP in `[0, N)`,
    - Every Boolean atom `atomEval μ A B ≥ 0` for disjoint `Nodup` `A, B ⊆ [0, N)` with `|A| + |B| ≤ t + 1`,
    - Every `t`-lifted 3-AP inequality `ap3LiftEval μ a d A B ≥ 0` for every 3-AP `(a, a+d, a+2d)`
      in `[0, N)` and disjoint `Nodup` `A, B ⊆ [0, N)` with `|A| + |B| ≤ t`. -/
structure SA3RoundFeasible (t N D : Nat) (μ : List Nat → Int) : Prop where
  D_pos : 0 < D
  norm : μ [] = (D : Int)
  set_inv : ∀ S₁ S₂, (∀ x, x ∈ S₁ ↔ x ∈ S₂) → μ S₁ = μ S₂
  ap3_zero : ∀ S a d, 0 < d → a + 2 * d < N →
      a ∈ S → a + d ∈ S → a + 2 * d ∈ S → μ S = 0
  atom_nonneg : ∀ A B, A.Nodup → B.Nodup → (∀ x, x ∈ A → x ∉ B) →
      (∀ x, x ∈ A → x < N) → (∀ x, x ∈ B → x < N) →
      A.length + B.length ≤ t + 1 → 0 ≤ atomEval μ A B
  ap3_lift_nonneg : ∀ a d A B, 0 < d → a + 2 * d < N →
      A.Nodup → B.Nodup → (∀ x, x ∈ A → x ∉ B) →
      (∀ x, x ∈ A → x < N) → (∀ x, x ∈ B → x < N) →
      A.length + B.length ≤ t → 0 ≤ ap3LiftEval μ a d A B

/-- Scale denominator `D_quad t = t^2 + 3*t + 3` (`3, 7, 13, 21, 31, 43, ...`). -/
def Dquad (t : Nat) : Nat := t * t + 3 * t + 3

/-- Closed-form quadratic-denominator moment vector for Round-`t` Sherali-Adams on `H_3(N)`:
    - `|S| = 0 ↦ t^2 + 3t + 3`
    - `|S| = 1 ↦ 2(t + 1)`
    - `|S| = 2 ↦ 2`
    - `|S| ≥ 3 ↦ 0` -/
def μQuad (t : Nat) (S : List Nat) : Int :=
  match setCard S with
  | 0 => (Dquad t : Int)
  | 1 => 2 * ((t : Int) + 1)
  | 2 => 2
  | _ => 0

theorem setCard_eq_of_mem_iff {S₁ S₂ : List Nat} (h : ∀ x, x ∈ S₁ ↔ x ∈ S₂) :
    setCard S₁ = setCard S₂ := by
  unfold setCard
  have h1 : ∀ x, x ∈ dedup S₁ → x ∈ dedup S₂ := fun x hx =>
    (mem_dedup S₂ x).mpr ((h x).mp ((mem_dedup S₁ x).mp hx))
  have h2 : ∀ x, x ∈ dedup S₂ → x ∈ dedup S₁ := fun x hx =>
    (mem_dedup S₁ x).mpr ((h x).mpr ((mem_dedup S₂ x).mp hx))
  exact Nat.le_antisymm
    (nodup_subset_length_le (dedup S₁) (dedup S₂) (dedup_nodup S₁) h1)
    (nodup_subset_length_le (dedup S₂) (dedup S₁) (dedup_nodup S₂) h2)

/-- Exact closed-form evaluation of `atomEval (μQuad t) A B` when `B` is `Nodup` and disjoint from `A`! -/
theorem atomEval_μQuad (t : Nat) :
    ∀ (B A : List Nat), B.Nodup → (∀ x, x ∈ B → x ∉ A) →
      atomEval (μQuad t) A B =
        match setCard A with
        | 0 => (Dquad t : Int) - 2 * ((t : Int) + 1) * (B.length : Int)
                 + (B.length : Int) * ((B.length : Int) - 1)
        | 1 => 2 * ((t : Int) + 1) - 2 * (B.length : Int)
        | 2 => 2
        | _ => 0 := by
  intro B
  induction B with
  | nil =>
    intro A _ _
    simp only [atomEval, μQuad, List.length_nil, Int.natCast_zero]
    cases setCard A with
    | zero => simp only [Int.mul_zero, Int.zero_mul, Int.sub_zero, Int.add_zero]
    | succ k =>
      cases k with
      | zero => simp only [Int.mul_zero, Int.sub_zero]
      | succ m => cases m <;> rfl
  | cons b Bs ih =>
    intro A hnod hdisj
    have ⟨hb_not_Bs, hnod_Bs⟩ := List.nodup_cons.mp hnod
    have hb_not_A : b ∉ A := hdisj b (List.mem_cons_self ..)
    have hdisj_Bs : ∀ x, x ∈ Bs → x ∉ A := fun x hx => hdisj x (List.mem_cons_of_mem b hx)
    have hdisj_bA : ∀ x, x ∈ Bs → x ∉ b :: A := by
      intro x hx hm
      rcases List.mem_cons.mp hm with rfl | hxA
      · exact hb_not_Bs hx
      · exact hdisj_Bs x hx hxA
    simp only [atomEval]
    rw [ih A hnod_Bs hdisj_Bs, ih (b :: A) hnod_Bs hdisj_bA, setCard_cons_of_not_mem hb_not_A]
    simp only [List.length_cons, Int.natCast_succ]
    cases setCard A with
    | zero =>
      change ((Dquad t : Int) - 2 * ((t : Int) + 1) * (Bs.length : Int)
              + (Bs.length : Int) * ((Bs.length : Int) - 1))
             - (2 * ((t : Int) + 1) - 2 * (Bs.length : Int)) =
             (Dquad t : Int) - 2 * ((t : Int) + 1) * ((Bs.length : Int) + 1)
             + ((Bs.length : Int) + 1) * ((Bs.length : Int) + 1 - 1)
      have hmul : ((Bs.length : Int) + 1) * ((Bs.length : Int) + 1 - 1) =
          (Bs.length : Int) * ((Bs.length : Int) - 1) + 2 * (Bs.length : Int) := by
        have e1 : (Bs.length : Int) + 1 - 1 = (Bs.length : Int) := by omega
        rw [e1, Int.add_mul, Int.one_mul, Int.mul_sub, Int.mul_one]
        omega
      have hlin : 2 * ((t : Int) + 1) * ((Bs.length : Int) + 1) =
          2 * ((t : Int) + 1) * (Bs.length : Int) + 2 * ((t : Int) + 1) := by
        rw [Int.mul_add, Int.mul_one]
      rw [hmul, hlin]; omega
    | succ k =>
      cases k with
      | zero =>
        change (2 * ((t : Int) + 1) - 2 * (Bs.length : Int)) - 2 =
               2 * ((t : Int) + 1) - 2 * ((Bs.length : Int) + 1)
        simp only [Int.mul_add, Int.mul_one]; omega
      | succ m =>
        cases m with
        | zero =>
          change (2 : Int) - 0 = 2
          rfl
        | succ r =>
          change (0 : Int) - 0 = 0
          rfl

/-- Helper: if `x ∈ B` and `B` is `Nodup`, then `atomEval μ (x :: A) B = 0` for any set-invariant `μ`! -/
theorem atomEval_eq_zero_of_mem {μ : List Nat → Int}
    (hinv : ∀ S₁ S₂, (∀ z, z ∈ S₁ ↔ z ∈ S₂) → μ S₁ = μ S₂)
    {x : Nat} {A B : List Nat} (hxB : x ∈ B) :
    atomEval μ (x :: A) B = 0 := by
  induction B generalizing A with
  | nil => cases hxB
  | cons b Bs ih =>
    simp only [atomEval]
    rcases List.mem_cons.mp hxB with rfl | hxBs
    · -- atomEval μ (x :: A) Bs - atomEval μ (x :: x :: A) Bs = 0
      have hsame : ∀ C D, (∀ z, z ∈ C ↔ z ∈ D) → ∀ L, atomEval μ C L = atomEval μ D L := by
        intro C D hCD L
        induction L generalizing C D with
        | nil => exact hinv C D hCD
        | cons y ys ihl =>
          simp only [atomEval]
          rw [ihl C D hCD, ihl (y :: C) (y :: D) (fun z => by simp [hCD])]
      rw [hsame (x :: A) (x :: x :: A) (fun z => by simp) Bs]
      omega
    · have h1 := ih (A := A) hxBs
      have h2 := ih (A := b :: A) hxBs
      have hswap : atomEval μ (b :: x :: A) Bs = atomEval μ (x :: b :: A) Bs := by
        have hsame : ∀ C D, (∀ z, z ∈ C ↔ z ∈ D) → ∀ L, atomEval μ C L = atomEval μ D L := by
          intro C D hCD L
          induction L generalizing C D with
          | nil => exact hinv C D hCD
          | cons y ys ihl =>
            simp only [atomEval]
            rw [ihl C D hCD, ihl (y :: C) (y :: D) (fun z => by simp [hCD])]
        exact hsame (b :: x :: A) (x :: b :: A) (fun z => by simp [or_left_comm]) Bs
      rw [h1, hswap, h2]
      omega

theorem atomEval_cons_of_mem_A {μ : List Nat → Int}
    (hinv : ∀ S₁ S₂, (∀ z, z ∈ S₁ ↔ z ∈ S₂) → μ S₁ = μ S₂)
    {x : Nat} {A B : List Nat} (hxA : x ∈ A) :
    atomEval μ (x :: A) B = atomEval μ A B := by
  induction B generalizing A with
  | nil =>
    exact hinv (x :: A) A (fun z =>
      ⟨fun hz => by rcases List.mem_cons.mp hz with rfl | h' <;> assumption,
       fun hz => List.mem_cons_of_mem x hz⟩)
  | cons b Bs ih =>
    simp only [atomEval]
    rw [ih hxA]
    have h1 : atomEval μ (b :: x :: A) Bs = atomEval μ (x :: b :: A) Bs := by
      have hsame : ∀ C D, (∀ z, z ∈ C ↔ z ∈ D) → ∀ L, atomEval μ C L = atomEval μ D L := by
        intro C D hCD L
        induction L generalizing C D with
        | nil => exact hinv C D hCD
        | cons y ys ihl =>
          simp only [atomEval]
          rw [ihl C D hCD, ihl (y :: C) (y :: D) (fun z => by simp [hCD])]
      exact hsame (b :: x :: A) (x :: b :: A) (fun z => by simp [or_left_comm]) Bs
    rw [h1, ih (List.mem_cons_of_mem b hxA)]

theorem setCard_of_nodup {A : List Nat} (h : A.Nodup) : setCard A = A.length := by
  induction A with
  | nil => rfl
  | cons x xs ih =>
    have ⟨hx, hxs⟩ := List.nodup_cons.mp h
    rw [setCard_cons_of_not_mem hx, ih hxs, List.length_cons]

/-- Helper: key polynomial nonnegativity `(t^2 + 3t + 3) - 2(t+1)b + b(b-1) ≥ 0` for all `b : Nat`! -/
theorem quad_atom0_nonneg (t b : Nat) :
    0 ≤ (Dquad t : Int) - 2 * ((t : Int) + 1) * (b : Int) + (b : Int) * ((b : Int) - 1) := by
  -- Because 4*(u^2 + u + 1) = (2u + 1)^2 + 3 ≥ 3 > 0 for u = t + 1 - b!
  let u : Int := (t : Int) + 1 - (b : Int)
  have hsq : 0 ≤ (2 * u + 1) * (2 * u + 1) := by
    cases Int.le_total 0 (2 * u + 1) with
    | inl hp => exact Int.mul_nonneg hp hp
    | inr hn =>
      have hneg : 0 ≤ -(2 * u + 1) := by omega
      have heq : (-(2 * u + 1)) * (-(2 * u + 1)) = (2 * u + 1) * (2 * u + 1) :=
        Int.neg_mul_neg _ _
      rw [← heq]; exact Int.mul_nonneg hneg hneg
  have hident : 4 * ((Dquad t : Int) - 2 * ((t : Int) + 1) * (b : Int) + (b : Int) * ((b : Int) - 1)) =
      (2 * u + 1) * (2 * u + 1) + 3 := by
    unfold Dquad
    dsimp only [u]
    have e1 : ((t * t + 3 * t + 3 : Nat) : Int) = (t : Int) * (t : Int) + 3 * (t : Int) + 3 := by
      rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul, Int.natCast_mul]; rfl
    rw [e1]
    have e2 : (2 * ((t : Int) + 1 - (b : Int)) + 1) * (2 * ((t : Int) + 1 - (b : Int)) + 1) =
        4 * ((t : Int) * (t : Int)) + 12 * (t : Int) + 9
        - 8 * ((t : Int) * (b : Int)) - 12 * (b : Int) + 4 * ((b : Int) * (b : Int)) := by
      have c1 : 2 * ((t : Int) + 1 - (b : Int)) + 1 = (2 * (t : Int) + 3) - 2 * (b : Int) := by omega
      rw [c1, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have q1 : (2 * (t : Int) + 3) * (2 * (t : Int) + 3) =
          4 * ((t : Int) * (t : Int)) + 12 * (t : Int) + 9 := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add]
        have p1 : 2 * (t : Int) * (2 * (t : Int)) = 4 * ((t : Int) * (t : Int)) := by ac_rfl
        rw [p1]; omega
      have q2 : (2 * (t : Int) + 3) * (2 * (b : Int)) =
          4 * ((t : Int) * (b : Int)) + 6 * (b : Int) := by
        rw [Int.add_mul]
        have p2 : 2 * (t : Int) * (2 * (b : Int)) = 4 * ((t : Int) * (b : Int)) := by ac_rfl
        rw [p2]; omega
      have q3 : 2 * (b : Int) * (2 * (t : Int) + 3) =
          4 * ((t : Int) * (b : Int)) + 6 * (b : Int) := by
        rw [Int.mul_add]
        have p3 : 2 * (b : Int) * (2 * (t : Int)) = 4 * ((t : Int) * (b : Int)) := by ac_rfl
        rw [p3]; omega
      have q4 : 2 * (b : Int) * (2 * (b : Int)) = 4 * ((b : Int) * (b : Int)) := by ac_rfl
      rw [q1, q2, q3, q4]; omega
    rw [e2]
    have e3 : 2 * ((t : Int) + 1) * (b : Int) = 2 * ((t : Int) * (b : Int)) + 2 * (b : Int) := by
      rw [Int.mul_add, Int.add_mul]; ac_rfl
    have e4 : (b : Int) * ((b : Int) - 1) = (b : Int) * (b : Int) - (b : Int) := by
      rw [Int.mul_sub, Int.mul_one]
    rw [e3, e4]; omega
  omega

/-- Helper: key polynomial nonnegativity for `A = [], |B| = b ≤ t` and `r ≤ 3` free AP vertices:
    `2 * (Dquad t - 2(t+1)b + b(b-1)) - r * (2(t+1) - 2b) ≥ 0`! -/
theorem quad_lift_a0_nonneg {t b r : Nat} (hb : b ≤ t) (hr : r ≤ 3) :
    0 ≤ 2 * ((Dquad t : Int) - 2 * ((t : Int) + 1) * (b : Int) + (b : Int) * ((b : Int) - 1)) -
        (r : Int) * (2 * ((t : Int) + 1) - 2 * (b : Int)) := by
  -- Since 2*(t+1) - 2*b ≥ 2 > 0 and r ≤ 3, worst case is r = 3:
  have hterm : 0 ≤ 2 * ((t : Int) + 1) - 2 * (b : Int) := by omega
  have hr_le : (r : Int) * (2 * ((t : Int) + 1) - 2 * (b : Int)) ≤
      3 * (2 * ((t : Int) + 1) - 2 * (b : Int)) :=
    Int.mul_le_mul_of_nonneg_right (by omega) hterm
  -- At r = 3: 2*(t^2 + 3t + 3 - 2(t+1)b + b^2 - b) - 6*(t + 1 - b)
  --         = 2*(t^2 + 3t + 3 - 2tb - 2b + b^2 - b - 3t - 3 + 3b)
  --         = 2*(t^2 - 2tb + b^2) = 2*(t - b)^2 ≥ 0 !!
  have hsq : 0 ≤ ((t : Int) - (b : Int)) * ((t : Int) - (b : Int)) := by
    have : 0 ≤ (t : Int) - (b : Int) := by omega
    exact Int.mul_nonneg this this
  have hid : 2 * ((Dquad t : Int) - 2 * ((t : Int) + 1) * (b : Int) + (b : Int) * ((b : Int) - 1)) -
      3 * (2 * ((t : Int) + 1) - 2 * (b : Int)) =
      2 * (((t : Int) - (b : Int)) * ((t : Int) - (b : Int))) := by
    unfold Dquad
    have e1 : ((t * t + 3 * t + 3 : Nat) : Int) = (t : Int) * (t : Int) + 3 * (t : Int) + 3 := by
      rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul, Int.natCast_mul]; rfl
    have e2 : 2 * ((t : Int) + 1) * (b : Int) = 2 * ((t : Int) * (b : Int)) + 2 * (b : Int) := by
      rw [Int.mul_add, Int.add_mul]; ac_rfl
    have e3 : (b : Int) * ((b : Int) - 1) = (b : Int) * (b : Int) - (b : Int) := by
      rw [Int.mul_sub, Int.mul_one]
    have e4 : ((t : Int) - (b : Int)) * ((t : Int) - (b : Int)) =
        (t : Int) * (t : Int) - 2 * ((t : Int) * (b : Int)) + (b : Int) * (b : Int) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have p : (b : Int) * (t : Int) = (t : Int) * (b : Int) := Int.mul_comm _ _
      rw [p]; omega
    rw [e1, e2, e3, e4]; omega
  omega

/-- **HEADLINE THEOREM — EXACT QUADRATIC-DENOMINATOR ALL-ROUND SHERALI-ADAMS LADDER ON `H_3(N)`:**
    For EVERY Sherali-Adams round `t : Nat` and EVERY interval length `N : Nat`,
    `μQuad t` satisfies `SA3RoundFeasible t N (t^2 + 3*t + 3)` with objective `2 * (t + 1) * N`,
    proving:
    $$\mathrm{SA}_t(H_3(N)) \;\ge\; \frac{2(t + 1)}{t^2 + 3t + 3} \cdot N.$$
    Matches `2/3` (`t=0`), `4/7` (`t=1`), `6/13` (`t=2`), and gives `8/21, 10/31, 12/43, ...` (`t ≥ 3`). -/
theorem sa3_all_rounds_quadratic_ladder (t N : Nat) :
    SA3RoundFeasible t N (Dquad t) (μQuad t) ∧
    sumR N (fun i => μQuad t [i]) = 2 * ((t : Int) + 1) * (N : Int) := by
  have hinv : ∀ S₁ S₂, (∀ x, x ∈ S₁ ↔ x ∈ S₂) → μQuad t S₁ = μQuad t S₂ := by
    intro S₁ S₂ h; unfold μQuad; rw [setCard_eq_of_mem_iff h]
  refine ⟨?_, ?_⟩
  · exact
      { D_pos := by unfold Dquad; omega
        norm := by simp [μQuad, setCard, dedup]
        set_inv := hinv
        ap3_zero := fun S a d hd _ ha hb hc => by
          -- S contains 3 distinct elements a, a+d, a+2d, so setCard S ≥ 3 → μQuad t S = 0!
          have hsub : ∀ x, x ∈ [a, a + d, a + 2 * d] → x ∈ dedup S := by
            intro x hx
            rw [mem_dedup]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          have hnod3 : ([a, a + d, a + 2 * d] : List Nat).Nodup :=
            List.nodup_cons.mpr ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega,
              List.nodup_cons.mpr ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega,
                List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩⟩
          have hge3 : 3 ≤ setCard S :=
            nodup_subset_length_le [a, a + d, a + 2 * d] (dedup S) hnod3 hsub
          unfold μQuad
          cases hc3 : setCard S with
          | zero => omega
          | succ k => cases k with | zero => omega | succ m => cases m with | zero => omega | succ _ => rfl
        atom_nonneg := fun A B hnodA hnodB hdisj _ _ hlen => by
          rw [atomEval_μQuad t B A hnodB (fun x hxB hxA => hdisj x hxA hxB), setCard_of_nodup hnodA]
          cases hAlen : A.length with
          | zero => exact quad_atom0_nonneg t B.length
          | succ k =>
            cases k with
            | zero =>
              change 0 ≤ 2 * ((t : Int) + 1) - 2 * (B.length : Int)
              simp only [hAlen] at hlen; omega
            | succ m => cases m <;> simp
        ap3_lift_nonneg := fun a d A B hd _ hnodA hnodB hdisj _ _ hlen => by
          unfold ap3LiftEval
          have hA_eval := atomEval_μQuad t B A hnodB (fun x hxB hxA => hdisj x hxA hxB)
          rw [setCard_of_nodup hnodA] at hA_eval
          -- Helper for each vertex w ∈ {a, a+d, a+2d} (uses Decidable membership, zero Classical.choice!):
          have hvert : ∀ w : Nat,
              (w ∈ A ∧ atomEval (μQuad t) (w :: A) B = atomEval (μQuad t) A B) ∨
              (w ∈ B ∧ atomEval (μQuad t) (w :: A) B = 0) ∨
              (w ∉ A ∧ w ∉ B ∧ atomEval (μQuad t) (w :: A) B =
                match A.length with
                | 0 => 2 * ((t : Int) + 1) - 2 * (B.length : Int)
                | 1 => 2
                | _ => 0) := by
            intro w
            if hwA : w ∈ A then
              exact Or.inl ⟨hwA, atomEval_cons_of_mem_A hinv hwA⟩
            else if hwB : w ∈ B then
              exact Or.inr (Or.inl ⟨hwB, atomEval_eq_zero_of_mem hinv hwB⟩)
            else
              right; right; refine ⟨hwA, hwB, ?_⟩
              have hdisj' : ∀ x, x ∈ B → x ∉ w :: A := by
                intro x hxB hm
                rcases List.mem_cons.mp hm with rfl | hxA
                · exact hwB hxB
                · exact hdisj x hxA hxB
              rw [atomEval_μQuad t B (w :: A) hnodB hdisj', setCard_cons_of_not_mem hwA,
                  setCard_of_nodup hnodA]
              cases A.length with
              | zero => rfl
              | succ k => cases k with | zero => rfl | succ m => rfl
          have hne1 : a ≠ a + d := by omega
          have hne2 : a ≠ a + 2 * d := by omega
          have hne3 : a + d ≠ a + 2 * d := by omega
          have hwa := hvert a
          have hwb := hvert (a + d)
          have hwc := hvert (a + 2 * d)
          -- Case split on A.length: 0, 1, 2, ≥ 3!
          cases hAlen : A.length with
          | zero =>
            have hA_nil : A = [] := List.eq_nil_of_length_eq_zero hAlen
            subst hA_nil
            simp only [List.length_nil] at hA_eval hwa hwb hwc hlen
            change atomEval (μQuad t) [] B =
              (Dquad t : Int) - 2 * ((t : Int) + 1) * (B.length : Int) + (B.length : Int) * ((B.length : Int) - 1) at hA_eval
            have h3 := quad_lift_a0_nonneg (t := t) (b := B.length) (r := 3) (by omega) (by decide)
            have h2 := quad_lift_a0_nonneg (t := t) (b := B.length) (r := 2) (by omega) (by decide)
            have h1 := quad_lift_a0_nonneg (t := t) (b := B.length) (r := 1) (by omega) (by decide)
            have h0 := quad_lift_a0_nonneg (t := t) (b := B.length) (r := 0) (by omega) (by decide)
            change 0 ≤ 2 * _ - 3 * _ at h3
            change 0 ≤ 2 * _ - 2 * _ at h2
            change 0 ≤ 2 * _ - 1 * _ at h1
            change 0 ≤ 2 * _ - 0 * _ at h0
            rcases hwa with ⟨hm, _⟩ | ⟨_, ea⟩ | ⟨_, _, ea⟩
            · cases hm
            all_goals
              rcases hwb with ⟨hm, _⟩ | ⟨_, eb⟩ | ⟨_, _, eb⟩
              · cases hm
              all_goals
                rcases hwc with ⟨hm, _⟩ | ⟨_, ec⟩ | ⟨_, _, ec⟩
                · cases hm
                all_goals
                  rw [hA_eval, ea, eb, ec]
                  try change 0 ≤ _
                  omega
          | succ k =>
            cases k with
            | zero =>
              -- |A| = 1: at most ONE of {a, a+d, a+2d} can be in A!
              simp only [hAlen] at hA_eval hwa hwb hwc hlen
              change atomEval (μQuad t) A B = 2 * ((t : Int) + 1) - 2 * (B.length : Int) at hA_eval
              have hnot2 : ∀ x y, x ≠ y → x ∈ A → y ∈ A → False := by
                intro x y hxy hx hy
                cases A with
                | nil => cases hAlen
                | cons u us =>
                  simp only [List.length_cons] at hAlen
                  have hus : us = [] := List.eq_nil_of_length_eq_zero (by omega)
                  subst hus
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
                  omega
              rcases hwa with ⟨haA, ea⟩ | ⟨_, ea⟩ | ⟨_, _, ea⟩ <;>
                rcases hwb with ⟨hbA, eb⟩ | ⟨_, eb⟩ | ⟨_, _, eb⟩ <;>
                rcases hwc with ⟨hcA, ec⟩ | ⟨_, ec⟩ | ⟨_, _, ec⟩
              all_goals
                first
                | exact False.elim (hnot2 _ _ hne1 haA hbA)
                | exact False.elim (hnot2 _ _ hne2 haA hcA)
                | exact False.elim (hnot2 _ _ hne3 hbA hcA)
                | (rw [ea, eb, ec, hA_eval]; omega)
            | succ m =>
              cases m with
              | zero =>
                -- |A| = 2: at most TWO of {a, a+d, a+2d} can be in A!
                simp only [hAlen] at hA_eval hwa hwb hwc hlen
                change atomEval (μQuad t) A B = 2 at hA_eval
                have hnot3 : a ∈ A → a + d ∈ A → a + 2 * d ∈ A → False := by
                  intro haA hbA hcA
                  have hnod3 : ([a, a + d, a + 2 * d] : List Nat).Nodup :=
                    List.nodup_cons.mpr ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega,
                      List.nodup_cons.mpr ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega,
                        List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩⟩
                  have hsub : ∀ x, x ∈ [a, a + d, a + 2 * d] → x ∈ A := by
                    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                    rcases hx with rfl | rfl | rfl <;> assumption
                  have hle := nodup_subset_length_le [a, a + d, a + 2 * d] A hnod3 hsub
                  simp only [List.length_cons, List.length_nil] at hle
                  omega
                rcases hwa with ⟨haA, ea⟩ | ⟨_, ea⟩ | ⟨_, _, ea⟩ <;>
                  rcases hwb with ⟨hbA, eb⟩ | ⟨_, eb⟩ | ⟨_, _, eb⟩ <;>
                  rcases hwc with ⟨hcA, ec⟩ | ⟨_, ec⟩ | ⟨_, _, ec⟩
                all_goals
                  first
                  | exact False.elim (hnot3 haA hbA hcA)
                  | (rw [ea, eb, ec, hA_eval]; omega)
              | succ r =>
                -- |A| ≥ 3: atomEval A B = 0 AND atomEval (w :: A) B = 0!
                simp only [hAlen] at hA_eval hwa hwb hwc hlen
                change atomEval (μQuad t) A B = 0 at hA_eval
                rcases hwa with ⟨_, ea⟩ | ⟨_, ea⟩ | ⟨_, _, ea⟩ <;>
                  rcases hwb with ⟨_, eb⟩ | ⟨_, eb⟩ | ⟨_, _, eb⟩ <;>
                  rcases hwc with ⟨_, ec⟩ | ⟨_, ec⟩ | ⟨_, _, ec⟩ <;>
                  (rw [ea, eb, ec, hA_eval]; omega) }
  · -- Objective sum: each singleton [i] has setCard [i] = 1, so μQuad t [i] = 2 * (t + 1)
    have hcongr : sumR N (fun i => μQuad t [i]) = sumR N (fun _ => 2 * ((t : Int) + 1)) :=
      sumR_congr (fun _ _ => rfl)
    rw [hcongr, sumR_const_val]
    ac_rfl

/-- Strict domination: for every `t ≥ 1`, our quadratic ladder `2(t+1)/(t^2+3t+3)` strictly
    exceeds the complete-hypergraph bound `2/(t+3)`:
    `2 * (t^2 + 3t + 3) < 2 * (t + 1) * (t + 3)`. -/
theorem sa3_ladder_beats_complete_hypergraph (t : Nat) (ht : 1 ≤ t) :
    2 * Dquad t < 2 * (t + 1) * (t + 3) := by
  unfold Dquad
  have h1 : (t + 1) * (t + 3) = t * t + 4 * t + 3 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul]; omega
  rw [Nat.mul_assoc, h1]; omega

/-- Quantitative round-complexity barrier: achieving `SA_t(H_3(N)) ≤ (p/q) * N` requires
    `2 * (t + 1) * q ≤ p * (t^2 + 3*t + 3)` (in particular `t` must grow at least as `Ω(q/p)`). -/
theorem sa3_rounds_lower_bound {t N p q : Nat} (hN : 1 ≤ N)
    (hub : ∀ D μ, SA3RoundFeasible t N D μ →
      (q : Int) * sumR N (fun i => μ [i]) ≤ (p : Int) * (N : Int) * (D : Int)) :
    2 * (t + 1) * q ≤ p * Dquad t := by
  obtain ⟨hfeas, hsum⟩ := sa3_all_rounds_quadratic_ladder t N
  have hle := hub (Dquad t) (μQuad t) hfeas
  rw [hsum] at hle
  have hL : (q : Int) * (2 * ((t : Int) + 1) * (N : Int)) = ((2 * (t + 1) * q : Nat) : Int) * (N : Int) := by
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; ac_rfl
  have hR : (p : Int) * (N : Int) * (Dquad t : Int) = ((p * Dquad t : Nat) : Int) * (N : Int) := by
    simp only [Int.natCast_mul]; ac_rfl
  rw [hL, hR] at hle
  have hNpos : (0 : Int) < (N : Int) := by omega
  have hcancel := Int.le_of_mul_le_mul_right hle hNpos
  omega

/-- Negative control: `6/13` cannot be tightened to `6/13 - ε` (additive deficit `≥ D`)
    at any `N : Nat`. -/
theorem sa2Full_refutes_below_six_thirteenths (N : Nat) :
    ¬ (∀ (D : Nat) (y1 : Nat → Int) (y2 : Nat → Nat → Int) (y3 : Nat → Nat → Nat → Int),
        SA2FullFeasible N D y1 y2 y3 → 13 * sumY1 N y1 ≤ 6 * (N : Int) * (D : Int) - (D : Int)) := by
  intro habs
  obtain ⟨hfeas, hsum⟩ := sa2Full_six_thirteenths_lower N
  have hc := habs 13 y1_6_13 y2_6_13 y3_6_13 hfeas
  rw [hsum] at hc
  omega

#print axioms sa2Full_six_thirteenths_lower
#print axioms sa2_legacy_E34_vacuity
#print axioms sa2Full_telescoping_bound
#print axioms sa2Full_exact_limit_six_thirteenths
#print axioms sa3_all_rounds_quadratic_ladder
#print axioms sa3_ladder_beats_complete_hypergraph
#print axioms sa3_rounds_lower_bound
#print axioms sa2Full_refutes_below_six_thirteenths

end SA2ExactSixThirteenths
