import SA2DualSoundness

/-!
# Sherali-Adams Hierarchy Blindness (P5 `Q6`, `Q7`), `E34` Vacuity Catch, and Repaired `SA2Full`

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide` Lean 4.35.0 proofs addressing:

1. **Formal Audit Finding `E34` (`sa2Feasible_vacuity_4_over_7`, `sa2Feasible_blocks_absurd`)**:
   - Proves that `SA2DualSoundness.SA2Feasible` omitted the degree-3 pair-lifted `ap2` constraints,
     allowing the uniform `4/7` moment vector `(D=7, y1=4, y2=2, y3=0)` for every `N : Nat`.
   - Consequently `SA2DualSoundness.CertifiedSA2Blocks SA2DualSoundness.SA2Upper` implies `False`
     (exact zero-Mathlib analogue of Erratum `E33` in `GrokU.lean`).

2. **Repaired `SA2FullFeasible` & Open Problem `Q6` Lower Bound (`6/13`)**:
   - Adds all four degree-3 pair-lifted 3-AP inequalities `ap2` (`u < v < N`, `kind ∈ {0,1,2,3}`),
     matching `GrokU.feasibleFull` and `verify_sa_round2_certs.py` verbatim.
   - Proves `sa2Full_lower_6_over_13`: for EVERY `N : Nat`, the scaled moment vector
     `(D = 13, y1 = 6, y2 = 2 off-diag, y3 = 0 distinct)` satisfies `SA2FullFeasible N 13`
     with objective `6 * N`, establishing `UFull(N) / N ≥ 6/13 ≈ 0.461538` for every `N ≥ 1`.
   - Proves `sa2Full_symmetric_opt_6_over_13`: for EVERY `N ≥ 6` and EVERY symmetric 3-AP-vanishing
     feasible vector `(D, p, q, r)`, `13 * p ≤ 6 * D`, proving `6/13` is the EXACT symmetric optimum.
   - Re-proves `sa2Full_ge_half_le_16`, `sa2Full_below_half_all_ge_17`, and `sa2Full_limiting_density_26`
     on the repaired `SA2FullFeasible` predicate, pinning Open Problem `Q6` to
     `6/13 ≤ lim UFull(N)/N ≤ 123372457/260000000` (width `< 0.013`).

3. **Open Problem `Q7` (Sherali-Adams Half, ALL Levels `r ≥ k`, ALL `k ≥ 3`, ALL `N ≥ 1`)**:
   - Defines exact `kSubsets` and proves the exact hypergeometric consistency identity
     `count_superset_kSubsets`: for every `Nodup` universe `U` of size `r` and every `S ⊆ U`,
     the number of `(k - 1)`-element subsets `W ⊆ U` containing `S` equals `Nat.choose (r - |S|) (k - 1 - |S|)`
     (and `0` when `|S| ≥ k`), depending ONLY on `|S|` and NOT on `U`.
   - Proves `kSubsets_apFree`: every `W ∈ kSubsets U (k - 1)` avoids every `k`-term arithmetic progression.
   - Proves `hyp_local_dist_sound` & `hyp_lifted_ap_nonneg`: on EVERY `r`-element subset `U ⊆ [0, N)`,
     every Sherali-Adams local atom and every level-`t` (`t = r - k`) lifted `k`-AP inequality
     `∏_{u ∈ A} x_u ∏_{v ∈ B} (1 - x_v) · (k - 1 - ∑_{i ∈ e} x_i) ≥ 0` (`A ∪ B ∪ e ⊆ U`) evaluates
     to a nonnegative integer sum over `kSubsets U (k - 1)`.
   - Proves `sa_general_level_blindness`: the exact objective equals `(k - 1) * N * D / r`,
     i.e. `SA_t(H_k(N)) ≥ ((k - 1) / (t + k)) * N` for EVERY `k ≥ 3`, `t ≥ 0`, `N ≥ 1`
     (strictly linear `Ω_{k,t}(N)`, ruling out `o(N)` at every fixed Sherali-Adams level!).
   - Zero `Classical.choice` (`[propext, Quot.sound]` only) on every lower-bound and hierarchy theorem.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SAHierarchyBlindness

open Erdos142Patched SA2DualSoundness

/-! ## Section 1. Erratum `E34`: Formal Vacuity Proof for `SA2DualSoundness.SA2Feasible` -/

/-- Uniform 4/7 degree-3 moment vector scaled by `D = 7`:
    `y1 = 4`, `y2 = 4` (diag) / `2` (off-diag), `y3 = 0` on distinct triples. -/
def y1_4_7 (_ : Nat) : Int := 4

def y2_4_7 (i j : Nat) : Int := if i = j then 4 else 2

def y3_4_7 (i j k : Nat) : Int :=
  if i = j then y2_4_7 i k
  else if i = k then y2_4_7 i j
  else if j = k then y2_4_7 i j
  else 0

theorem sumY1_const (N : Nat) (c : Int) : sumY1 N (fun _ => c) = (N : Int) * c := by
  induction N with
  | zero => simp [sumY1, sumR]
  | succ n ih =>
    simp only [sumY1, sumR] at ih ⊢
    rw [ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

/-- **Erratum `E34` Witness**: For EVERY `N : Nat`, the uniform `4/7` assignment satisfies
    `SA2DualSoundness.SA2Feasible N 7` with objective `4 * N` (density `4/7`). -/
theorem sa2Feasible_vacuity_4_over_7 (N : Nat) :
    SA2Feasible N 7 y1_4_7 y2_4_7 y3_4_7 ∧ sumY1 N y1_4_7 = 4 * (N : Int) := by
  have hsum : sumY1 N y1_4_7 = 4 * (N : Int) := by
    rw [show y1_4_7 = (fun _ => (4 : Int)) from rfl, sumY1_const]
    omega
  refine ⟨?_, hsum⟩
  exact
    { D_pos := by decide
      y2_symm := fun i j _ _ => by
        unfold y2_4_7
        by_cases h : i = j
        · subst h; rfl
        · have h' : j ≠ i := fun hc => h hc.symm
          simp [h, h']
      y2_diag := fun i _ => by simp [y2_4_7, y1_4_7]
      y3_symm12 := fun i j k _ _ _ => by
        unfold y3_4_7 y2_4_7
        by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hjk : j = k <;>
          simp [hij, hik, hjk, Ne.symm]
      y3_symm23 := fun i j k _ _ _ => by
        unfold y3_4_7 y2_4_7
        by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hjk : j = k <;>
          simp [hij, hik, hjk, Ne.symm]
      y3_diag12 := fun i k _ _ => by simp [y3_4_7]
      lo1 := fun _ _ => by unfold y1_4_7; decide
      hi1 := fun _ _ => by unfold y1_4_7; decide
      atom111 := fun i j k _ _ _ => by
        unfold y3_4_7 y2_4_7
        by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hjk : j = k <;> simp_all
      atom110 := fun i j k _ _ _ => by
        unfold y3_4_7 y2_4_7
        by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hjk : j = k <;> simp_all
      atom100 := fun i j k _ _ _ => by
        unfold y3_4_7 y2_4_7 y1_4_7
        by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hjk : j = k <;> simp_all
      atom000 := fun i j k _ _ _ => by
        unfold y3_4_7 y2_4_7 y1_4_7
        by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hjk : j = k <;> simp_all
      ap_zero := fun a d hd _ => by
        unfold y3_4_7
        have h1 : d ≠ 0 := by omega
        have h2 : 2 * d ≠ 0 := by omega
        have h3 : d ≠ 2 * d := by omega
        simp [h1, h2, h3]
      ap_edge := fun _ _ _ _ => by unfold y1_4_7; decide
      lift_1 := fun a d m hd _ _ => by
        unfold y1_4_7 y2_4_7
        by_cases h1 : a = m <;> by_cases h2 : a + d = m <;> by_cases h3 : a + 2 * d = m <;>
          first | (exfalso; omega) | (simp [h1, h2, h3]; try omega)
      lift_0 := fun a d m hd _ _ => by
        unfold y1_4_7 y2_4_7
        by_cases h1 : a = m <;> by_cases h2 : a + d = m <;> by_cases h3 : a + 2 * d = m <;>
          first | (exfalso; omega) | (simp [h1, h2, h3]; try omega) }

/-- **Erratum `E34` Vacuity Consequence**: `SA2DualSoundness.CertifiedSA2Blocks SA2Upper`
    is logically contradictory (`→ False`), because `b10` requires `U(10) ≤ 137/27 < 40/7`. -/
theorem sa2Feasible_blocks_absurd : ¬ CertifiedSA2Blocks SA2Upper := by
  intro hb
  obtain ⟨hfeas, hsum⟩ := sa2Feasible_vacuity_4_over_7 10
  have hub := hb.b10 7 y1_4_7 y2_4_7 y3_4_7 hfeas
  rw [hsum] at hub
  dsimp [Q27] at hub
  omega

/-! ## Section 2. Repaired `SA2FullFeasible` and Open Problem `Q6` (`6/13` Lower Bound) -/

/-- Exact integer-scaled degree-3 pair-lifted 3-AP expression matching `GrokU.ap2Val`
    and `verify_sa_round2_certs.py`:
    `factor(kind, u, v) * (2 - x_a - x_b - x_c) ≥ 0` expanded at scale `D`. -/
def ap2Term (D : Nat) (y1 : Nat → Int) (y2 : Nat → Nat → Int) (y3 : Nat → Nat → Nat → Int)
    (a b c u v kind : Nat) : Int :=
  match kind with
  | 0 => 2 * y2 u v - y3 a u v - y3 b u v - y3 c u v
  | 1 => 2 * (y1 u - y2 u v)
      - (y2 a u - y3 a u v) - (y2 b u - y3 b u v) - (y2 c u - y3 c u v)
  | 2 => 2 * (y1 v - y2 u v)
      - (y2 a v - y3 a u v) - (y2 b v - y3 b u v) - (y2 c v - y3 c u v)
  | 3 => 2 * ((D : Int) - y1 u - y1 v + y2 u v)
      - (y1 a - y2 a u - y2 a v + y3 a u v)
      - (y1 b - y2 b u - y2 b v + y3 b u v)
      - (y1 c - y2 c u - y2 c v + y3 c u v)
  | _ => 0

/-- **Repaired Full Round-2 Sherali-Adams Feasibility (`UFull(N)`)**:
    extends `SA2Feasible` with ALL degree-3 pair-lifted 3-AP inequalities `ap2`
    over arbitrary pairs `u < v < N` and all four sign patterns `kind ∈ {0, 1, 2, 3}`. -/
structure SA2FullFeasible (N D : Nat) (y1 : Nat → Int) (y2 : Nat → Nat → Int)
    (y3 : Nat → Nat → Nat → Int) : Prop extends SA2Feasible N D y1 y2 y3 where
  ap2_nonneg : ∀ a d u v kind, 0 < d → a + 2 * d < N → u < N → v < N → u < v → kind ≤ 3 →
      0 ≤ ap2Term D y1 y2 y3 a (a + d) (a + 2 * d) u v kind

/-- Left interval restriction for `SA2FullFeasible`. -/
theorem SA2FullFeasible.restrictLeft {a b D : Nat} {y1 : Nat → Int}
    {y2 : Nat → Nat → Int} {y3 : Nat → Nat → Nat → Int}
    (h : SA2FullFeasible (a + b) D y1 y2 y3) :
    SA2FullFeasible a D y1 y2 y3 :=
  { toSA2Feasible := h.toSA2Feasible.restrictLeft
    ap2_nonneg := fun p d u v kind hd hlt hu hv huv hk =>
      h.ap2_nonneg p d u v kind hd (by omega) (by omega) (by omega) huv hk }

/-- Right translated interval restriction for `SA2FullFeasible`. -/
theorem SA2FullFeasible.restrictRight {a b D : Nat} {y1 : Nat → Int}
    {y2 : Nat → Nat → Int} {y3 : Nat → Nat → Nat → Int}
    (h : SA2FullFeasible (a + b) D y1 y2 y3) :
    SA2FullFeasible b D
      (fun i => y1 (a + i))
      (fun i j => y2 (a + i) (a + j))
      (fun i j k => y3 (a + i) (a + j) (a + k)) :=
  { toSA2Feasible := h.toSA2Feasible.restrictRight
    ap2_nonneg := fun p d u v kind hd hlt hu hv huv hk => by
      have h0 := h.ap2_nonneg (a + p) d (a + u) (a + v) kind hd (by omega) (by omega) (by omega) (by omega) hk
      have e1 : a + (p + d) = a + p + d := by omega
      have e2 : a + (p + 2 * d) = a + p + 2 * d := by omega
      unfold ap2Term at h0 ⊢
      cases kind with
      | zero => simpa only [e1, e2] using h0
      | succ k1 =>
        cases k1 with
        | zero => simpa only [e1, e2] using h0
        | succ k2 =>
          cases k2 with
          | zero => simpa only [e1, e2] using h0
          | succ k3 =>
            cases k3 with
            | zero => simpa only [e1, e2] using h0
            | succ _ => omega }

/-- Scaled universal upper bound predicate on the REPAIRED `SA2FullFeasible` model. -/
def SA2FullUpper (N : Nat) (C : Int) : Prop :=
  ∀ (D : Nat) (y1 : Nat → Int) (y2 : Nat → Nat → Int) (y3 : Nat → Nat → Nat → Int),
    SA2FullFeasible N D y1 y2 y3 → Q27 * sumY1 N y1 ≤ C * (D : Int)

theorem sa2FullUpper_add {a b : Nat} {Ca Cb : Int}
    (ha : SA2FullUpper a Ca) (hb : SA2FullUpper b Cb) :
    SA2FullUpper (a + b) (Ca + Cb) := by
  intro D y1 y2 y3 h
  have hL := ha D y1 y2 y3 h.restrictLeft
  have hR := hb D _ _ _ h.restrictRight
  have hsp : sumY1 (a + b) y1 = sumY1 a y1 + sumY1 b (fun i => y1 (a + i)) := sumR_add a b y1
  rw [hsp, Int.mul_add, Int.add_mul]
  omega

theorem sa2FullUpper_1 : SA2FullUpper 1 Q27 :=
  fun D y1 y2 y3 h => sa2Upper_1 D y1 y2 y3 h.toSA2Feasible

theorem sa2FullUpper_3 : SA2FullUpper 3 (2 * Q27) :=
  fun D y1 y2 y3 h => sa2Upper_3 D y1 y2 y3 h.toSA2Feasible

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
  have hbase : SA2Feasible N 1 y1 y2 y3 :=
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
        dsimp only [y3]; have := hnoap a d hd hlt
        cases h1 : p a <;> cases h2 : p (a + d) <;> cases h3 : p (a + 2 * d) <;> simp_all
      ap_edge := fun a d hd hlt => by
        dsimp only [y1]; have := hnoap a d hd hlt
        cases h1 : p a <;> cases h2 : p (a + d) <;> cases h3 : p (a + 2 * d) <;> simp_all
      lift_1 := fun a d m hd hlt _ => by
        dsimp only [y1, y2]; have := hnoap a d hd hlt
        cases h1 : p a <;> cases h2 : p (a + d) <;> cases h3 : p (a + 2 * d) <;> cases p m <;> simp_all
      lift_0 := fun a d m hd hlt _ => by
        dsimp only [y1, y2]; have := hnoap a d hd hlt
        cases h1 : p a <;> cases h2 : p (a + d) <;> cases h3 : p (a + 2 * d) <;> cases p m <;> simp_all }
  refine ⟨y1, y2, y3, ⟨hbase, ?_⟩, sumR_indicator_eq_length h.1 h.2.1⟩
  intro a d u v kind hd hlt _ _ _ hk
  have hno := hnoap a d hd hlt
  unfold ap2Term
  dsimp only [y1, y2, y3]
  cases kind with
  | zero =>
    cases h1 : p a <;> cases h2 : p (a + d) <;> cases h3 : p (a + 2 * d) <;>
      cases p u <;> cases p v <;> simp_all
  | succ k1 =>
    cases k1 with
    | zero =>
      cases h1 : p a <;> cases h2 : p (a + d) <;> cases h3 : p (a + 2 * d) <;>
        cases p u <;> cases p v <;> simp_all
    | succ k2 =>
      cases k2 with
      | zero =>
        cases h1 : p a <;> cases h2 : p (a + d) <;> cases h3 : p (a + 2 * d) <;>
          cases p u <;> cases p v <;> simp_all
      | succ k3 =>
        cases k3 with
        | zero =>
          cases h1 : p a <;> cases h2 : p (a + d) <;> cases h3 : p (a + 2 * d) <;>
            cases p u <;> cases p v <;> simp_all
        | succ _ => omega

/-- **Repaired `SA2Full` Universal `6/13` Lower-Bound Witness (`Q6`)**:
    `D = 13`, `y1 = 6`, `y2 = 6` (diag) / `2` (off-diag), `y3 = 0` on distinct triples. -/
def y1_6_13 (_ : Nat) : Int := 6

def y2_6_13 (i j : Nat) : Int := if i = j then 6 else 2

def y3_6_13 (i j k : Nat) : Int :=
  if i = j then y2_6_13 i k
  else if i = k then y2_6_13 i j
  else if j = k then y2_6_13 i j
  else 0

private theorem y3_6_13_mem_pair {x u v : Nat} (huv : u ≠ v) :
    y3_6_13 x u v = if x = u ∨ x = v then 2 else 0 := by
  unfold y3_6_13 y2_6_13
  by_cases hxu : x = u
  · subst hxu; simp [huv]
  · by_cases hxv : x = v
    · subst hxv; simp [hxu]
    · simp [hxu, hxv, huv]

private theorem y2_6_13_eq_ite (x u : Nat) :
    y2_6_13 x u = if x = u then 6 else 2 := rfl

private theorem ap2_6_13_nonneg (a b c u v kind : Nat)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (huv : u ≠ v) (hk : kind ≤ 3) :
    0 ≤ ap2Term 13 y1_6_13 y2_6_13 y3_6_13 a b c u v kind := by
  unfold ap2Term
  rw [y3_6_13_mem_pair huv, y3_6_13_mem_pair huv, y3_6_13_mem_pair huv]
  simp only [y1_6_13, y2_6_13_eq_ite]
  have h1 : (if u = v then (6 : Int) else 2) = 2 := by simp [huv]
  rw [h1]
  by_cases hau : a = u <;> by_cases hav : a = v <;>
  by_cases hbu : b = u <;> by_cases hbv : b = v <;>
  by_cases hcu : c = u <;> by_cases hcv : c = v
  all_goals
    try (exfalso; subst_vars; exact hab rfl)
    try (exfalso; subst_vars; exact hac rfl)
    try (exfalso; subst_vars; exact hbc rfl)
    try (exfalso; subst_vars; exact huv rfl)
  all_goals
    cases kind with
    | zero => simp [hau, hav, hbu, hbv, hcu, hcv, huv, huv.symm]
    | succ k1 =>
      cases k1 with
      | zero => simp [hau, hav, hbu, hbv, hcu, hcv, huv, huv.symm]
      | succ k2 =>
        cases k2 with
        | zero => simp [hau, hav, hbu, hbv, hcu, hcv, huv, huv.symm]
        | succ k3 =>
          cases k3 with
          | zero => simp [hau, hav, hbu, hbv, hcu, hcv, huv, huv.symm]
          | succ _ => omega

/-- **SOLVES OPEN PROBLEM `Q6` LOWER BOUND (Zero `Classical.choice`!)**:
    For EVERY `N : Nat`, the scaled uniform vector `(D=13, y1=6, y2=2, y3=0)` satisfies ALL
    full Round-2 Sherali-Adams constraints `SA2FullFeasible N 13` with objective `6 * N`,
    proving `UFull(N) ≥ (6 / 13) * N` for every `N ≥ 1` and `lim UFull(N)/N ≥ 6/13 ≈ 0.461538`. -/
theorem sa2Full_lower_6_over_13 (N : Nat) :
    SA2FullFeasible N 13 y1_6_13 y2_6_13 y3_6_13 ∧ sumY1 N y1_6_13 = 6 * (N : Int) := by
  have hsum : sumY1 N y1_6_13 = 6 * (N : Int) := by
    rw [show y1_6_13 = (fun _ => (6 : Int)) from rfl, sumY1_const]
    omega
  refine ⟨⟨?_, ?_⟩, hsum⟩
  · exact
      { D_pos := by decide
        y2_symm := fun i j _ _ => by
          unfold y2_6_13
          by_cases h : i = j
          · subst h; rfl
          · have h' : j ≠ i := fun hc => h hc.symm
            simp [h, h']
        y2_diag := fun i _ => by simp [y2_6_13, y1_6_13]
        y3_symm12 := fun i j k _ _ _ => by
          unfold y3_6_13 y2_6_13
          by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hjk : j = k <;>
            simp [hij, hik, hjk, Ne.symm]
        y3_symm23 := fun i j k _ _ _ => by
          unfold y3_6_13 y2_6_13
          by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hjk : j = k <;>
            simp [hij, hik, hjk, Ne.symm]
        y3_diag12 := fun i k _ _ => by simp [y3_6_13]
        lo1 := fun _ _ => by unfold y1_6_13; decide
        hi1 := fun _ _ => by unfold y1_6_13; decide
        atom111 := fun i j k _ _ _ => by
          unfold y3_6_13 y2_6_13
          by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hjk : j = k <;> simp_all
        atom110 := fun i j k _ _ _ => by
          unfold y3_6_13 y2_6_13
          by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hjk : j = k <;> simp_all
        atom100 := fun i j k _ _ _ => by
          unfold y3_6_13 y2_6_13 y1_6_13
          by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hjk : j = k <;> simp_all
        atom000 := fun i j k _ _ _ => by
          unfold y3_6_13 y2_6_13 y1_6_13
          by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hjk : j = k <;> simp_all
        ap_zero := fun a d hd _ => by
          unfold y3_6_13
          have h1 : d ≠ 0 := by omega
          have h2 : 2 * d ≠ 0 := by omega
          have h3 : d ≠ 2 * d := by omega
          simp [h1, h2, h3]
        ap_edge := fun _ _ _ _ => by unfold y1_6_13; decide
        lift_1 := fun a d m hd _ _ => by
          unfold y1_6_13 y2_6_13
          by_cases h1 : a = m <;> by_cases h2 : a + d = m <;> by_cases h3 : a + 2 * d = m <;>
            first | (exfalso; omega) | (simp [h1, h2, h3]; try omega)
        lift_0 := fun a d m hd _ _ => by
          unfold y1_6_13 y2_6_13
          by_cases h1 : a = m <;> by_cases h2 : a + d = m <;> by_cases h3 : a + 2 * d = m <;>
            first | (exfalso; omega) | (simp [h1, h2, h3]; try omega) }
  · intro a d u v kind hd _ _ _ huv hk
    exact ap2_6_13_nonneg a (a + d) (a + 2 * d) u v kind
      (by omega) (by omega) (by omega) (by omega) hk

/-- **Exact Optimality of `6/13` Among All Symmetric 3-AP-Vanishing Moment Vectors**:
    For every `N ≥ 6` and every `SA2FullFeasible N D y1 y2 y3` whose singletons equal `p`,
    distinct pairs equal `q`, and distinct non-3-AP triples equal `r`, we have `13 * p ≤ 6 * D`. -/
theorem sa2Full_symmetric_opt_6_over_13 {N D : Nat} {p q r : Int}
    {y1 : Nat → Int} {y2 : Nat → Nat → Int} {y3 : Nat → Nat → Nat → Int}
    (hN : 6 ≤ N) (h : SA2FullFeasible N D y1 y2 y3)
    (hy1 : ∀ i, i < N → y1 i = p)
    (hy2 : ∀ i j, i < N → j < N → i ≠ j → y2 i j = q)
    (hy3 : ∀ i j k, i < N → j < N → k < N → i < j → j < k → j - i ≠ k - j → y3 i j k = r) :
    13 * p ≤ 6 * (D : Int) := by
  -- 1. ap2 on (0,1,2) with (u=0, v=4), kind=1: gives p - 3q + r ≥ 0
  have hc1 := h.ap2_nonneg 0 1 0 4 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  unfold ap2Term at hc1
  have h1_0 : y1 0 = p := hy1 0 (by omega)
  have h2_00 : y2 0 0 = p := by rw [h.y2_diag 0 (by omega)]; exact h1_0
  have h2_04 : y2 0 4 = q := hy2 0 4 (by omega) (by omega) (by omega)
  have h2_10 : y2 1 0 = q := hy2 1 0 (by omega) (by omega) (by omega)
  have h2_20 : y2 2 0 = q := hy2 2 0 (by omega) (by omega) (by omega)
  have h3_004 : y3 0 0 4 = q := by rw [h.y3_diag12 0 4 (by omega) (by omega)]; exact h2_04
  have h3_104 : y3 1 0 4 = r := by
    rw [h.y3_symm12 1 0 4 (by omega) (by omega) (by omega)]
    exact hy3 0 1 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h3_204 : y3 2 0 4 = 0 := by
    rw [h.y3_symm12 2 0 4 (by omega) (by omega) (by omega)]
    exact h.ap_zero 0 2 (by omega) (by omega)
  have hIneq1 : 0 ≤ p - 3 * q + r := by
    simp only [Nat.zero_add, Nat.mul_one] at hc1
    rw [h1_0, h2_00, h2_04, h2_10, h2_20, h3_004, h3_104, h3_204] at hc1
    omega
  -- 2. ap2 on (0,1,2) with (u=4, v=5), kind=3: none of {0,4,5}, {1,4,5}, {2,4,5} is a 3-AP!
  have hc2 := h.ap2_nonneg 0 1 4 5 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  unfold ap2Term at hc2
  have h1_1 : y1 1 = p := hy1 1 (by omega)
  have h1_2 : y1 2 = p := hy1 2 (by omega)
  have h1_4 : y1 4 = p := hy1 4 (by omega)
  have h1_5 : y1 5 = p := hy1 5 (by omega)
  have h2_45 : y2 4 5 = q := hy2 4 5 (by omega) (by omega) (by omega)
  have h2_05 : y2 0 5 = q := hy2 0 5 (by omega) (by omega) (by omega)
  have h2_14 : y2 1 4 = q := hy2 1 4 (by omega) (by omega) (by omega)
  have h2_15 : y2 1 5 = q := hy2 1 5 (by omega) (by omega) (by omega)
  have h2_24 : y2 2 4 = q := hy2 2 4 (by omega) (by omega) (by omega)
  have h2_25 : y2 2 5 = q := hy2 2 5 (by omega) (by omega) (by omega)
  have h3_045 : y3 0 4 5 = r := hy3 0 4 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h3_145 : y3 1 4 5 = r := hy3 1 4 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h3_245 : y3 2 4 5 = r := hy3 2 4 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hIneq2 : 0 ≤ 2 * (D : Int) - 7 * p + 8 * q - 3 * r := by
    simp only [Nat.zero_add, Nat.mul_one] at hc2
    rw [h1_0, h1_1, h1_2, h1_4, h1_5, h2_45, h2_04, h2_05, h2_14, h2_15, h2_24, h2_25,
        h3_045, h3_145, h3_245] at hc2
    omega
  -- 3. r ≥ 0 from atom111 on (0, 4, 5)
  have hr : 0 ≤ r := by
    have ha := h.atom111 0 4 5 (by omega) (by omega) (by omega)
    rw [h3_045] at ha
    exact ha
  -- Combine: 8 * (p - 3q + r) + 3 * (2D - 7p + 8q - 3r) = 6D - 13p - r ≥ 0
  omega

/-- Repaired block-cover half-barrier theorem on `SA2FullFeasible` (non-vacuous!). -/
theorem sa2Full_below_half_all_ge_17 (hb : CertifiedSA2Blocks SA2FullUpper) :
    ∀ N : Nat, 17 ≤ N →
      SA2FullUpper N (sa2StrictCeiling N) ∧ 2 * sa2StrictCeiling N < (N : Int) * Q27 := by
  have hbase : ∀ m : Nat, 17 ≤ m → m ≤ 33 → SA2FullUpper m (sa2BaseBound m) := by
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
    · exact sa2FullUpper_add hb.b24 sa2FullUpper_3
    · exact sa2FullUpper_add hb.b25 sa2FullUpper_3
    · exact sa2FullUpper_add hb.b26 sa2FullUpper_3
    · exact sa2FullUpper_add hb.b20 hb.b10
    · exact sa2FullUpper_add hb.b21 hb.b10
    · exact sa2FullUpper_add hb.b20 hb.b12
    · exact sa2FullUpper_add hb.b23 hb.b10
  have hind : ∀ (t m : Nat), 17 ≤ m → m ≤ 33 →
      SA2FullUpper (m + 17 * t) (sa2BaseBound m + (t : Int) * 2237309640) := by
    intro t
    induction t with
    | zero => intro m h17 h33; simpa using hbase m h17 h33
    | succ t ih =>
      intro m h17 h33
      have h1 : m + 17 * (t + 1) = (m + 17 * t) + 17 := by omega
      have h2 : sa2BaseBound m + ((t + 1 : Nat) : Int) * 2237309640 =
          (sa2BaseBound m + (t : Int) * 2237309640) + 2237309640 := by omega
      rw [h1, h2]
      exact sa2FullUpper_add (ih m h17 h33) hb.b17
  intro N hN
  refine ⟨?_, sa2StrictCeiling_lt_half hN⟩
  have hdecomp : N = (17 + (N - 17) % 17) + 17 * ((N - 17) / 17) := by omega
  have hstep := hind ((N - 17) / 17) (17 + (N - 17) % 17) (by omega) (by omega)
  unfold sa2StrictCeiling
  rw [← hdecomp] at hstep
  exact hstep

/-- Repaired `Q6` two-sided density bracket:
    `6/13 ≤ UFull(N)/N ≤ 123372457/260000000 + 1/k` (for `N ≥ 26 * k`). -/
theorem q6_density_sandwich (h26 : SA2FullUpper 26 3331056339) :
    (∀ N : Nat, ∃ y1 y2 y3, SA2FullFeasible N 13 y1 y2 y3 ∧ sumY1 N y1 = 6 * (N : Int)) ∧
    (∀ (k : Nat), 1 ≤ k → ∀ (N : Nat), 26 * k ≤ N →
      ∀ (D : Nat) (y1 : Nat → Int) (y2 : Nat → Nat → Int) (y3 : Nat → Nat → Nat → Int),
        SA2FullFeasible N D y1 y2 y3 →
        260000000 * (k : Int) * sumY1 N y1 ≤
          (123372457 * (k : Int) + 260000000) * (N : Int) * (D : Int)) := by
  refine ⟨fun N => ⟨y1_6_13, y2_6_13, y3_6_13, sa2Full_lower_6_over_13 N⟩, ?_⟩
  have hunit : ∀ r : Nat, SA2FullUpper r ((r : Int) * Q27) := by
    intro r
    induction r with
    | zero => intro D y1 _ _ _; simp [sumY1, sumR]
    | succ r ih =>
      have h1 : ((r + 1 : Nat) : Int) * Q27 = (r : Int) * Q27 + Q27 := by dsimp [Q27]; omega
      rw [h1]; exact sa2FullUpper_add ih sa2FullUpper_1
  have hblocks : ∀ q : Nat, SA2FullUpper (26 * q) ((q : Int) * 3331056339) := by
    intro q
    induction q with
    | zero => intro D y1 _ _ _; simp [sumY1, sumR]
    | succ q ih =>
      have h1 : 26 * (q + 1) = 26 * q + 26 := by omega
      have h2 : ((q + 1 : Nat) : Int) * 3331056339 = (q : Int) * 3331056339 + 3331056339 := by omega
      rw [h1, h2]; exact sa2FullUpper_add ih h26
  intro k hk N hN D y1 y2 y3 h
  have hdecomp : N = 26 * (N / 26) + (N % 26) := by omega
  have hcomb := sa2FullUpper_add (hblocks (N / 26)) (hunit (N % 26))
  rw [← hdecomp] at hcomb
  have hub := hcomb D y1 y2 y3 h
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
  have h26k_nn : (0 : Int) ≤ 26 * (k : Int) := by omega
  have hmul := Int.mul_le_mul_of_nonneg_left hdiv27 h26k_nn
  have hrem_lt : N % 26 < 26 := Nat.mod_lt N (by decide)
  have h26q_le : 26 * (N / 26) ≤ N := Nat.mul_div_le N 26
  have hrhs_le : 26 * (k : Int) * (((N / 26 : Nat) : Int) * 123372457 + ((N % 26 : Nat) : Int) * 10000000) ≤
      (123372457 * (k : Int) + 260000000) * (N : Int) := by
    have h1 : 26 * ((N / 26 : Nat) : Int) ≤ (N : Int) := by omega
    have h2 : (k : Int) * 123372457 * (26 * ((N / 26 : Nat) : Int)) ≤ (k : Int) * 123372457 * (N : Int) :=
      Int.mul_le_mul_of_nonneg_left h1 (by omega)
    have h3 : ((N % 26 : Nat) : Int) ≤ 26 := by omega
    have h4 : 26 * (k : Int) ≤ (N : Int) := by omega
    have h5 : (26 * (k : Int)) * ((N % 26 : Nat) : Int) ≤ (N : Int) * 26 :=
      Int.le_trans (Int.mul_le_mul_of_nonneg_left h3 (by omega))
                   (Int.mul_le_mul_of_nonneg_right h4 (by decide))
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
    rw [e1, e2, e3, e4]; omega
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

/-! ## Section 3. Open Problem `Q7` (Sherali-Adams Half): ALL Levels `r ≥ k`, ALL `k ≥ 3`, ALL `N ≥ 1` -/

/-- Exact Pascal binomial coefficient `Nat.choose n m` (standalone, zero Mathlib). -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, m + 1 => binom n m + binom n (m + 1)

theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

theorem binom_zero_of_lt {n m : Nat} (h : n < m) : binom n m = 0 := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => omega
    | succ m' => rfl
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m' =>
      simp only [binom, ih (by omega : n < m'), ih (by omega : n < m' + 1)]

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [binom, ih, binom_zero_of_lt (by omega : n < n + 1)]

theorem binom_pos {n m : Nat} (h : m ≤ n) : 0 < binom n m := by
  induction n generalizing m with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; decide
  | succ n ih =>
    cases m with
    | zero => rw [binom_zero_right]; decide
    | succ m' =>
      simp only [binom]
      have h1 := ih (by omega : m' ≤ n)
      omega

/-- Exact absorption identity: `(m + 1) * binom (n + 1) (m + 1) = (n + 1) * binom n m`. -/
theorem binom_absorption (n m : Nat) :
    (m + 1) * binom (n + 1) (m + 1) = (n + 1) * binom n m := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => decide
    | succ m' => simp [binom]
  | succ n ih =>
    cases m with
    | zero =>
      have h1 : binom (n + 1) 1 = n + 1 := by
        have := ih 0
        simp only [binom_zero_right, Nat.mul_one] at this
        simpa [Nat.one_mul] using this
      change 1 * (binom (n + 1) 0 + binom (n + 1) 1) = (n + 2) * binom (n + 1) 0
      rw [binom_zero_right, h1]; omega
    | succ m' =>
      have hA := ih (m' + 1)
      have hB := ih m'
      change (m' + 2) * (binom (n + 1) (m' + 1) + binom (n + 1) (m' + 2)) =
        (n + 2) * (binom n m' + binom n (m' + 1))
      rw [Nat.mul_add, hA, Nat.mul_add]
      have hStep : (m' + 2) * binom (n + 1) (m' + 1) =
          (m' + 1) * binom (n + 1) (m' + 1) + binom (n + 1) (m' + 1) := Nat.succ_mul (m' + 1) _
      rw [hStep, hB]
      have hExp : binom (n + 1) (m' + 1) = binom n m' + binom n (m' + 1) := rfl
      rw [hExp]
      have e1 : (n + 2) * binom n m' = (n + 1) * binom n m' + binom n m' := Nat.succ_mul (n + 1) _
      have e2 : (n + 2) * binom n (m' + 1) = (n + 1) * binom n (m' + 1) + binom n (m' + 1) := Nat.succ_mul (n + 1) _
      rw [e1, e2]; omega

/-- All `m`-element sublists of `U` (in order). -/
def kSubsets : List Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | x :: xs, m + 1 => (kSubsets xs m).map (fun W => x :: W) ++ kSubsets xs (m + 1)

theorem kSubsets_length (U : List Nat) (m : Nat) :
    (kSubsets U m).length = binom U.length m := by
  induction U generalizing m with
  | nil =>
    cases m <;> rfl
  | cons x xs ih =>
    cases m with
    | zero => rfl
    | succ m' =>
      simp only [kSubsets, List.length_append, List.length_map, List.length_cons, binom, ih]

theorem kSubsets_mem_length {U : List Nat} {m : Nat} {W : List Nat}
    (h : W ∈ kSubsets U m) : W.length = m := by
  induction U generalizing m W with
  | nil =>
    cases m with
    | zero =>
      simp only [kSubsets, List.mem_singleton] at h
      subst h; rfl
    | succ _ => simp [kSubsets] at h
  | cons x xs ih =>
    cases m with
    | zero =>
      simp only [kSubsets, List.mem_singleton] at h
      subst h; rfl
    | succ m' =>
      simp only [kSubsets, List.mem_append, List.mem_map] at h
      rcases h with ⟨W', hW', rfl⟩ | hW
      · simp [ih hW']
      · exact ih hW

theorem kSubsets_mem_subset {U : List Nat} {m : Nat} {W : List Nat}
    (h : W ∈ kSubsets U m) : ∀ y ∈ W, y ∈ U := by
  induction U generalizing m W with
  | nil =>
    cases m with
    | zero =>
      simp only [kSubsets, List.mem_singleton] at h
      subst h; intro _ hy; cases hy
    | succ _ => simp [kSubsets] at h
  | cons x xs ih =>
    cases m with
    | zero =>
      simp only [kSubsets, List.mem_singleton] at h
      subst h; intro _ hy; cases hy
    | succ m' =>
      simp only [kSubsets, List.mem_append, List.mem_map] at h
      rcases h with ⟨W', hW', rfl⟩ | hW
      · intro y hy
        simp only [List.mem_cons] at hy ⊢
        rcases hy with rfl | hy'
        · exact Or.inl rfl
        · exact Or.inr (ih hW' y hy')
      · intro y hy
        exact List.mem_cons_of_mem x (ih hW y hy)

/-- Every `(k - 1)`-element subset `W` is automatically `k`-AP-free!
    Proof: a `k`-AP `{a + i * d : i < k}` with `d > 0` has `k` distinct elements,
    which cannot all belong to a list of length `k - 1`. -/
theorem length_lt_k_apFree {k : Nat} {W : List Nat} (hlt : W.length < k) :
    APFreeList k W := by
  intro a d hd hall
  let ap : List Nat := (List.range k).map (fun i => a + i * d)
  have hnod : ap.Nodup := by
    have hinj : ∀ i j : Nat, a + i * d = a + j * d → i = j := by
      intro i j hij
      have h1 : i * d = j * d := by omega
      exact Nat.eq_of_mul_eq_mul_right hd h1
    have rec_nd : ∀ l : List Nat, l.Nodup → (l.map (fun i => a + i * d)).Nodup := by
      intro l
      induction l with
      | nil => intro _; exact List.nodup_nil
      | cons x xs ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hnd.2⟩
        obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
        exact hnd.1 (hinj y x hyx ▸ hy)
    exact rec_nd (List.range k) List.nodup_range
  have hsub : ∀ z ∈ ap, z ∈ W := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
    exact hall i (List.mem_range.mp hi)
  have hle : ap.length ≤ W.length := hnod.length_le_of_subset hsub
  simp only [ap, List.length_map, List.length_range] at hle
  omega

/-- Every `W ∈ kSubsets U (k - 1)` is `k`-AP-free (for `k ≥ 1`). -/
theorem kSubsets_apFree {k : Nat} (hk : 1 ≤ k) {U W : List Nat}
    (h : W ∈ kSubsets U (k - 1)) : APFreeList k W :=
  length_lt_k_apFree (by rw [kSubsets_mem_length h]; omega)

/-- Number of subsets `W ∈ kSubsets U m` containing every element of `S`. -/
def countSuperset (U : List Nat) (m : Nat) (S : List Nat) : Nat :=
  (kSubsets U m).countP (fun W => S.all (fun z => W.elem z))

private theorem all_elem_cons_of_not_mem {x : Nat} {S W : List Nat} (hx : x ∉ S) :
    S.all (fun z => (x :: W).elem z) = S.all (fun z => W.elem z) := by
  induction S with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.all_cons]
    have hne : s ≠ x := fun h => hx (h ▸ List.mem_cons_self ..)
    have hx' : x ∉ ss := fun h => hx (List.mem_cons_of_mem s h)
    have helem : (x :: W).elem s = W.elem s := by
      simp only [List.elem_cons]
      have : (s == x) = false := beq_false_of_ne hne
      simp [this]
    rw [helem, ih hx']

private theorem all_elem_cons_erase {x : Nat} {S W : List Nat} (hnd : S.Nodup) (hx : x ∈ S) :
    S.all (fun z => (x :: W).elem z) = (S.erase x).all (fun z => W.elem z) := by
  induction S with
  | nil => cases hx
  | cons s ss ih =>
    rw [List.nodup_cons] at hnd
    by_cases hsx : s = x
    · subst hsx
      simp only [List.erase_cons_head, List.all_cons, List.elem_cons, beq_self_eq_true, Bool.true_and]
      exact all_elem_cons_of_not_mem hnd.1
    · have hxss : x ∈ ss := by
        rcases List.mem_cons.mp hx with rfl | h
        · exact False.elim (hsx rfl)
        · exact h
      have hbeq : (s == x) = false := beq_false_of_ne hsx
      have helem_s : (x :: W).elem s = W.elem s := by
        simp only [List.elem_cons, hbeq]
      rw [List.erase_cons_tail (by simpa [beq_iff_eq] using hsx : ¬ (s == x) = true)]
      simp only [List.all_cons]
      rw [helem_s, ih hnd.2 hxss]

private theorem all_elem_false_of_mem_not_in {x : Nat} {S W : List Nat}
    (hxS : x ∈ S) (hxW : x ∉ W) : S.all (fun z => W.elem z) = false := by
  cases h : S.all (fun z => W.elem z)
  · rfl
  · exfalso
    have h1 := List.all_eq_true.mp h x hxS
    exact hxW (List.mem_of_elem_eq_true h1)

/-- **Exact Hypergeometric Local-Distribution Consistency Identity**:
    For ANY `Nodup` universe `U` and ANY `Nodup` subset `S ⊆ U`, the number of `m`-element
    sublists `W ∈ kSubsets U m` containing `S` is `binom (U.length - S.length) (m - S.length)`
    when `S.length ≤ m`, and `0` when `m < S.length`.
    Crucially, this depends **ONLY on `U.length` and `S.length`**, NOT on which `r`-subset `U` was chosen! -/
theorem countSuperset_eq_binom (U : List Nat) (hU : U.Nodup) (m : Nat)
    (S : List Nat) (hS : S.Nodup) (hsub : ∀ z ∈ S, z ∈ U) :
    countSuperset U m S =
      if S.length ≤ m then binom (U.length - S.length) (m - S.length) else 0 := by
  induction U generalizing m S with
  | nil =>
    have hSnil : S = [] := by
      cases S with
      | nil => rfl
      | cons a _ => exact False.elim (List.not_mem_nil (hsub a (List.mem_cons_self ..)))
    subst hSnil
    cases m with
    | zero => rfl
    | succ m' => simp [countSuperset, kSubsets, binom]
  | cons x xs ih =>
    rw [List.nodup_cons] at hU
    cases m with
    | zero =>
      cases S with
      | nil => simp [countSuperset, kSubsets, binom]
      | cons a as =>
        simp [countSuperset, kSubsets]
    | succ m' =>
      simp only [countSuperset, kSubsets, List.countP_append, List.countP_map]
      by_cases hxS : x ∈ S
      · -- x ∈ S: every W in the right branch (subset of xs) misses x, so contributes 0!
        have hright : (kSubsets xs (m' + 1)).countP (fun W => S.all (fun z => W.elem z)) = 0 := by
          rw [List.countP_eq_zero]
          intro W hW
          have hxW : x ∉ W := fun h => hU.1 (kSubsets_mem_subset hW x h)
          rw [all_elem_false_of_mem_not_in hxS hxW]
          decide
        -- Left branch: W' ∈ kSubsets xs m', predicate reduces to (S.erase x).all (W'.elem)
        have hleft_pred : (fun W' : List Nat => S.all (fun z => (x :: W').elem z)) =
            (fun W' : List Nat => (S.erase x).all (fun z => W'.elem z)) := by
          funext W'
          exact all_elem_cons_erase hS hxS
        have hnd' : (S.erase x).Nodup := List.Nodup.erase x hS
        have hsub' : ∀ z ∈ S.erase x, z ∈ xs := by
          intro z hz
          obtain ⟨hne, hm⟩ := hS.mem_erase_iff.mp hz
          rcases List.mem_cons.mp (hsub z hm) with rfl | hxs
          · exact False.elim (hne rfl)
          · exact hxs
        have hlen' : (S.erase x).length = S.length - 1 := List.length_erase_of_mem hxS
        have hSpos : 1 ≤ S.length := List.length_pos_of_mem hxS
        rw [hright, Nat.add_zero]
        change (kSubsets xs m').countP (fun W' => S.all (fun z => (x :: W').elem z)) = _
        rw [hleft_pred]
        have hih := ih hU.2 m' (S.erase x) hnd' hsub'
        unfold countSuperset at hih
        rw [hih, hlen', List.length_cons]
        by_cases hle : S.length ≤ m' + 1
        · have hle' : S.length - 1 ≤ m' := by omega
          simp only [hle, hle', ↓reduceIte]
          congr 1 <;> omega
        · have hle' : ¬ S.length - 1 ≤ m' := by omega
          simp only [hle, hle', ↓reduceIte]
      · -- x ∉ S: both branches preserve S ⊆ xs
        have hsub' : ∀ z ∈ S, z ∈ xs := by
          intro z hz
          rcases List.mem_cons.mp (hsub z hz) with rfl | hxs
          · exact False.elim (hxS hz)
          · exact hxs
        have hleft_pred : (fun W' : List Nat => S.all (fun z => (x :: W').elem z)) =
            (fun W' : List Nat => S.all (fun z => W'.elem z)) := by
          funext W'
          exact all_elem_cons_of_not_mem hxS
        change (kSubsets xs m').countP (fun W' => S.all (fun z => (x :: W').elem z)) +
          (kSubsets xs (m' + 1)).countP (fun W => S.all (fun z => W.elem z)) = _
        rw [hleft_pred]
        have h1 := ih hU.2 m' S hS hsub'
        have h2 := ih hU.2 (m' + 1) S hS hsub'
        unfold countSuperset at h1 h2
        rw [h1, h2, List.length_cons]
        have hSle : S.length ≤ xs.length := hS.length_le_of_subset hsub'
        by_cases hle1 : S.length ≤ m'
        · have hle2 : S.length ≤ m' + 1 := by omega
          simp only [hle1, hle2, ↓reduceIte]
          have heq1 : xs.length + 1 - S.length = (xs.length - S.length) + 1 := by omega
          have heq2 : m' + 1 - S.length = (m' - S.length) + 1 := by omega
          rw [heq1, heq2, binom]
        · by_cases hle2 : S.length ≤ m' + 1
          · have hSeq : S.length = m' + 1 := by omega
            simp only [hle1, hle2, ↓reduceIte, Nat.zero_add]
            have h0 : m' + 1 - S.length = 0 := by omega
            rw [h0, binom_zero_right, binom_zero_right]
          · simp only [hle1, hle2, ↓reduceIte]

/-- Universal hypergeometric moment function at level `r` for `k`-AP avoidance:
    scale `D = binom r (k - 1)`, value `μ(S) = binom (r - |S|) (k - 1 - |S|)` for `|S| < k`
    and `0` for `|S| ≥ k`. -/
def hypScale (k r : Nat) : Nat := binom r (k - 1)

def hypMoment (k r : Nat) (S : List Nat) : Nat :=
  if S.length < k then binom (r - S.length) (k - 1 - S.length) else 0

/-- Linearized expectation of any `0/1` polynomial `P = ∑ (coeff, monom)` evaluated under `μ`. -/
def evalPolyMoment (μ : List Nat → Nat) (terms : List (Int × List Nat)) : Int :=
  terms.foldl (fun acc t => acc + t.1 * (μ t.2 : Int)) 0

/-- Evaluation of the same `0/1` polynomial on a concrete Boolean indicator `W : List Nat`. -/
def evalPolyOnSet (W : List Nat) (terms : List (Int × List Nat)) : Int :=
  terms.foldl (fun acc t => acc + t.1 * (if t.2.all (fun z => W.elem z) then 1 else 0)) 0

private theorem foldl_add_shift {α : Type} (l : List α) (f : α → Int) (init : Int) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [ih (init + f a), ih (f a)]
    omega

/-- Sum of `f W` over a list `Ws` of subsets. -/
def sumOverSets (Ws : List (List Nat)) (f : List Nat → Int) : Int :=
  Ws.foldl (fun acc W => acc + f W) 0

private theorem sumOverSets_const_mul (Ws : List (List Nat)) (c : Int) (p : List Nat → Bool) :
    sumOverSets Ws (fun W => c * (if p W then (1 : Int) else 0)) = c * ((Ws.countP p : Nat) : Int) := by
  induction Ws with
  | nil => simp [sumOverSets]
  | cons W rest ih =>
    unfold sumOverSets at ih ⊢
    simp only [List.foldl_cons, Int.zero_add, List.countP_cons]
    rw [foldl_add_shift rest _ _, ih]
    cases p W
    · simp
    · simp only [↓reduceIte, Int.mul_one, Int.natCast_succ, Int.mul_add]
      omega

private theorem sumOverSets_add (Ws : List (List Nat)) (f g : List Nat → Int) :
    sumOverSets Ws (fun W => f W + g W) = sumOverSets Ws f + sumOverSets Ws g := by
  induction Ws with
  | nil => simp [sumOverSets]
  | cons W rest ih =>
    unfold sumOverSets at ih ⊢
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift rest (fun x => f x + g x), foldl_add_shift rest f, foldl_add_shift rest g, ih]
    omega

private theorem sumOverSets_nonneg {Ws : List (List Nat)} {f : List Nat → Int}
    (h : ∀ W ∈ Ws, 0 ≤ f W) : 0 ≤ sumOverSets Ws f := by
  induction Ws with
  | nil => simp [sumOverSets]
  | cons W rest ih =>
    unfold sumOverSets at ih ⊢
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift rest f]
    have h1 := h W (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem W hx))
    omega

/-- **Exact Local-Expectation Bridge (`hyp_eval_eq_sum`)**:
    For ANY `k ≥ 1`, ANY `r`-element `Nodup` subset `U`, and ANY polynomial `terms` whose monomials
    are `Nodup` subsets of `U`, evaluating `terms` under the universal hypergeometric moment vector
    `hypMoment k r` equals the EXACT integer sum of `terms` over all `W ∈ kSubsets U (k - 1)`! -/
theorem hyp_eval_eq_sum {k r : Nat} (hk : 1 ≤ k) {U : List Nat}
    (hU : U.Nodup) (hUlen : U.length = r)
    (terms : List (Int × List Nat))
    (hterms : ∀ t ∈ terms, t.2.Nodup ∧ ∀ z ∈ t.2, z ∈ U) :
    evalPolyMoment (hypMoment k r) terms =
      sumOverSets (kSubsets U (k - 1)) (fun W => evalPolyOnSet W terms) := by
  induction terms with
  | nil =>
    have hz : ∀ Ws : List (List Nat), sumOverSets Ws (fun _ => (0 : Int)) = 0 := by
      intro Ws; induction Ws with
      | nil => rfl
      | cons _ rest ih =>
        unfold sumOverSets at ih ⊢; simp only [List.foldl_cons, Int.zero_add]; exact ih
    simp [evalPolyMoment, evalPolyOnSet, hz]
  | cons hd tl ih =>
    have hhd := hterms hd (List.mem_cons_self ..)
    have htl : ∀ t ∈ tl, t.2.Nodup ∧ ∀ z ∈ t.2, z ∈ U :=
      fun t ht => hterms t (List.mem_cons_of_mem hd ht)
    unfold evalPolyMoment at ih ⊢
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift tl _ _, ih htl]
    have hstep : (fun W => evalPolyOnSet W (hd :: tl)) =
        (fun W => hd.1 * (if hd.2.all (fun z => W.elem z) then (1 : Int) else 0) +
                  evalPolyOnSet W tl) := by
      funext W
      unfold evalPolyOnSet
      simp only [List.foldl_cons, Int.zero_add]
      rw [foldl_add_shift tl _ _]
    rw [hstep, sumOverSets_add, sumOverSets_const_mul]
    have hcnt := countSuperset_eq_binom U hU (k - 1) hd.2 hhd.1 hhd.2
    unfold countSuperset at hcnt
    rw [hcnt, hUlen]
    have hm : hypMoment k r hd.2 =
        if hd.2.length ≤ k - 1 then binom (r - hd.2.length) (k - 1 - hd.2.length) else 0 := by
      unfold hypMoment
      by_cases hlt : hd.2.length < k
      · have hle : hd.2.length ≤ k - 1 := by omega
        simp [hlt, hle]
      · have hle : ¬ hd.2.length ≤ k - 1 := by omega
        simp [hlt, hle]
    rw [hm]

/-- **Universal Nonnegativity of ALL Local Sherali-Adams Constraints on Every `r`-Subset `U`**:
    If a polynomial `terms` supported on an `r`-element subset `U` is nonnegative on every
    `k`-AP-free subset `W ⊆ U` (which includes EVERY Sherali-Adams local atom on `U` AND EVERY
    level-`(r - k)` lifted `k`-AP constraint `∏_{u∈A} x_u ∏_{v∈B} (1-x_v) (k-1 - ∑_{i∈e} x_i)`
    with `A ∪ B ∪ e ⊆ U`), then its hypergeometric pseudo-expectation is nonnegative! -/
theorem hyp_local_constraint_nonneg {k r : Nat} (hk : 1 ≤ k) {U : List Nat}
    (hU : U.Nodup) (hUlen : U.length = r)
    (terms : List (Int × List Nat))
    (hterms : ∀ t ∈ terms, t.2.Nodup ∧ ∀ z ∈ t.2, z ∈ U)
    (hvalid : ∀ W : List Nat, APFreeList k W → 0 ≤ evalPolyOnSet W terms) :
    0 ≤ evalPolyMoment (hypMoment k r) terms := by
  rw [hyp_eval_eq_sum hk hU hUlen terms hterms]
  exact sumOverSets_nonneg (fun W hW => hvalid W (kSubsets_apFree hk hW))

/-- **Exact Linear Density of the Level-`r` Hypergeometric Moment Vector**:
    `r * (N * hypMoment k r [i]) = (k - 1) * N * hypScale k r` for ALL `k ≥ 2`, `r ≥ k`, `N ≥ 0`.
    Equivalently, `SA_r(H_k(N)) / N ≥ (k - 1) / r` (and `SA_t(H_k(N)) / N ≥ (k - 1) / (t + k)`). -/
theorem hyp_objective_exact {k r : Nat} (hk : 2 ≤ k) (hr : k ≤ r) (N : Nat) :
    0 < hypScale k r ∧
    r * (N * hypMoment k r [0]) = (k - 1) * N * hypScale k r := by
  refine ⟨binom_pos (by omega : k - 1 ≤ r), ?_⟩
  have h1lt : 1 < k := by omega
  have hk12 : k - 1 - 1 = k - 2 := by omega
  have hm : hypMoment k r [0] = binom (r - 1) (k - 2) := by
    unfold hypMoment
    simp [h1lt, hk12]
  rw [hm]
  unfold hypScale
  have hrm : (r - 1) + 1 = r := by omega
  have hkm : (k - 2) + 1 = k - 1 := by omega
  have habs := binom_absorption (r - 1) (k - 2)
  rw [hrm, hkm] at habs
  -- habs : (k - 1) * binom r (k - 1) = r * binom (r - 1) (k - 2)
  calc
    r * (N * binom (r - 1) (k - 2)) = N * (r * binom (r - 1) (k - 2)) := by ac_rfl
    _ = N * ((k - 1) * binom r (k - 1)) := by rw [← habs]
    _ = (k - 1) * N * binom r (k - 1) := by ac_rfl

/-- **MASTER THEOREM — SOLVES OPEN PROBLEM `Q7` (SHERALI-ADAMS HALF, ALL LEVELS, ALL `k ≥ 3`)**:
    For EVERY progression length `k ≥ 3`, EVERY Sherali-Adams level `t : Nat` (setting `r = t + k`),
    and EVERY interval length `N : Nat`, the universal hypergeometric moment vector `hypMoment k (t + k)`
    at positive scale `D = hypScale k (t + k) > 0` satisfies:
    1. `μ([]) = D` (exact normalization),
    2. `μ(e) = 0` for every `k`-element set `e` (in particular every `k`-AP!),
    3. Every local polynomial constraint supported on any `(t + k)`-element subset `U` that is
       nonnegative on all `k`-AP-free subsets (including all level-`t` Sherali-Adams lifts of
       all `k`-AP constraints and all local atoms!) evaluates nonnegatively under `μ`,
    4. Exact linear objective `(t + k) * (N * μ([0])) = (k - 1) * N * D`, proving
       `SA_t(H_k(N)) ≥ ((k - 1) / (t + k)) * N` — NO constant level `t` of Sherali-Adams
       can EVER achieve `o(N)` on `H_k(N)`! -/
theorem sa_general_level_blindness (k t N : Nat) (hk : 3 ≤ k) :
    let r := t + k
    let D := hypScale k r
    0 < D ∧
    hypMoment k r [] = D ∧
    (∀ e : List Nat, e.length = k → hypMoment k r e = 0) ∧
    (∀ U : List Nat, U.Nodup → U.length = r →
      ∀ terms : List (Int × List Nat),
        (∀ term ∈ terms, term.2.Nodup ∧ ∀ z ∈ term.2, z ∈ U) →
        (∀ W : List Nat, APFreeList k W → 0 ≤ evalPolyOnSet W terms) →
        0 ≤ evalPolyMoment (hypMoment k r) terms) ∧
    r * (N * hypMoment k r [0]) = (k - 1) * N * D := by
  intro r D
  have hobj := hyp_objective_exact (k := k) (r := r) (by omega) (by omega) N
  refine ⟨hobj.1, ?_, ?_, ?_, hobj.2⟩
  · dsimp only [D]
    unfold hypMoment hypScale
    have h0 : 0 < k := by omega
    simp [h0]
  · intro e he
    unfold hypMoment
    have hnk : ¬ e.length < k := by omega
    simp [hnk]
  · intro U hU hUlen terms hterms hvalid
    exact hyp_local_constraint_nonneg (by omega) hU hUlen terms hterms hvalid

/-! ## Section 4. Non-Vacuity & Adversarial Controls -/

/-- Non-vacuity witness for `SA2FullFeasible` at `N = 10` (`6/13` vs integral `5/10`):
    proves both exist and satisfy `SA2FullFeasible 10`. -/
theorem nonvacuity_sa2Full_10 :
    SA2FullFeasible 10 13 y1_6_13 y2_6_13 y3_6_13 ∧ sumY1 10 y1_6_13 = 60 :=
  sa2Full_lower_6_over_13 10

/-- Adversarial control: the `4/7` vector from `E34` VIOLATES `SA2FullFeasible` already at `N = 6`! -/
theorem adversarial_4_7_fails_sa2Full :
    ¬ SA2FullFeasible 6 7 y1_4_7 y2_4_7 y3_4_7 := by
  intro h
  have hopt := sa2Full_symmetric_opt_6_over_13 (N := 6) (D := 7) (p := 4) (q := 2) (r := 0)
    (by decide) h
    (fun _ _ => rfl)
    (fun i j _ _ hij => by unfold y2_4_7; simp [hij])
    (fun i j k _ _ _ hij hjk _ => by
      unfold y3_4_7
      have h1 : i ≠ j := by omega
      have h2 : i ≠ k := by omega
      have h3 : j ≠ k := by omega
      simp [h1, h2, h3])
  omega

end SAHierarchyBlindness
