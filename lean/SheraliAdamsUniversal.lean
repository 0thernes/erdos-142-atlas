import SA2DualSoundness

/-!
# Universal Fixed-Level Sherali-Adams Blindness (`Q7`), Sharp Round-2 Lower Bound (`Q6`), and Formal Audit Erratum `E34`

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, zero-`Classical.choice`
(`propext` and `Quot.sound` only) Lean 4.35.0 formalization of three linked theorems on the
Sherali-Adams relaxation hierarchy for $k$-AP-free sets $H_k(N)$:

1. **Formal Audit Erratum `E34` (`erratum_E34_sa2_four_sevenths_barrier`,
   `erratum_E34_certified_blocks_vacuous`)**:
   `SA2DualSoundness.SA2Feasible` omits the degree-3 pair-lifted 3-AP inequalities
   `factor(x_u, x_v) * (2 - x_a - x_b - x_c) ≥ 0` (the exact zero-Mathlib twin of Erratum `E33`
   in `GrokU.lean`). Consequently, the symmetric `(D=7, y1=4, y2=2, y3=0)` moment vector is
   feasible for `SA2DualSoundness.SA2Feasible N` for every `N`, yielding objective `4N/7 > N/2`
   and proving unconditionally `¬ SA2DualSoundness.CertifiedSA2Blocks SA2DualSoundness.SA2Upper`.
2. **Repaired Full Round-2 Sherali-Adams Model (`SA2FullFeasible`) & Sharp `6/13` Lower Bound
   (answering Open Problem `Q6`)**:
   Defines `SA2FullFeasible N D y1 y2 y3` including ALL four pair-lifted 3-AP constraints
   (`ap2_11`, `ap2_10`, `ap2_01`, `ap2_00`, matching `GrokU.UFull` and `verify_sa_round2_certs.py`
   verbatim), proves subadditivity, unit/triple bounds, integral lifting `r_3(N) ≤ UFull(N)`,
   and proves unconditionally for EVERY `N : Nat` that the symmetric `(D=13, y1=6, y2=2, y3=0)`
   moment vector is `SA2FullFeasible` with objective `6N/13` (`sa2Full_six_thirteenths_lower`),
   pinning `lim U(N)/N ∈ [6/13, 123372457/260000000] = [0.461538..., 0.47450945]`.
3. **Universal Fixed-Level Sherali-Adams Blindness for All `k ≥ 3` and All Rounds `t ≥ 0`
   (answering the Sherali-Adams half of Tier-A Open Problem `Q7`)**:
   Defines general level-`t` Sherali-Adams feasibility `SAkFeasible k t N D μ` on the `k`-AP
   hypergraph `H_k(N)` (all Boolean atoms on sets of size `≤ t + k`, vanishing on every `k`-AP,
   and all degree-`t` lifted `k`-AP inequalities `(k - 1 - ∑_{x∈P} x_x) ∏_{i∈A} x_i ∏_{j∈B} (1 - x_j) ≥ 0`
   for `|A| + |B| ≤ t`), proves `saK_of_admissible` (`r_k(N) ≤ SA_t(H_k(N))`), and constructs the
   exact uniform `(k-1)`-subset pseudo-distribution `μ_univ k t` with scale `D = C(t + k, k - 1)`,
   proving unconditionally for EVERY `k ≥ 3`, EVERY fixed round `t ≥ 0`, and EVERY `N : Nat`:
   `(t + k) * sumSingletons N (μ_univ k t) = (k - 1) * N * D`, i.e.
   `SA_t(H_k(N)) ≥ ((k - 1) / (t + k)) * N`.
   No fixed level of Sherali-Adams can ever achieve `o(N)` on `H_k(N)` for any `k ≥ 3`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SheraliAdamsUniversal

open SA2DualSoundness Erdos142Patched

/-! ## Part 1. Formal Audit Erratum `E34`: Vacuity Proof for `SA2DualSoundness.SA2Feasible` -/

/-- Symmetric `(D=7, y1=4, y2=2, y3=0)` moment vector witnessing the `4/7` barrier on
    `SA2DualSoundness.SA2Feasible` (which omits pair-lifted 3-AP inequalities). -/
def y1FourSevenths (_ : Nat) : Int := 4
def y2FourSevenths (i j : Nat) : Int := if i == j then 4 else 2
def y3FourSevenths (i j k : Nat) : Int :=
  if i == j then y2FourSevenths i k
  else if i == k then y2FourSevenths i j
  else if j == k then y2FourSevenths i j
  else 0

theorem sumY1_const (N : Nat) (c : Int) : sumY1 N (fun _ => c) = (N : Int) * c := by
  unfold sumY1
  induction N with
  | zero => simp [sumR]
  | succ n ih =>
    simp only [sumR]
    rw [ih]
    have hcast : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]

/-- **Erratum `E34` (Part 1)**: For EVERY `N : Nat`, the `4/7`-density symmetric vector
    satisfies `SA2DualSoundness.SA2Feasible N 7` with objective `4 * N` (density `4/7 > 1/2`). -/
theorem erratum_E34_sa2_four_sevenths_barrier (N : Nat) :
    SA2Feasible N 7 y1FourSevenths y2FourSevenths y3FourSevenths ∧
      sumY1 N y1FourSevenths = 4 * (N : Int) := by
  refine ⟨?_, ?_⟩
  · exact
      { D_pos := by decide
        y2_symm := fun i j _ _ => by
          dsimp only [y2FourSevenths]
          by_cases h : i = j
          · subst h; simp
          · have h1 : (i == j) = false := beq_false_of_ne h
            have h2 : (j == i) = false := beq_false_of_ne (Ne.symm h)
            simp [h1, h2]
        y2_diag := fun i _ => by simp [y1FourSevenths, y2FourSevenths]
        y3_symm12 := fun i j k _ _ _ => by
          dsimp only [y3FourSevenths, y2FourSevenths]
          by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hjk : j = k <;>
            simp_all [beq_iff_eq] <;> omega
        y3_symm23 := fun i j k _ _ _ => by
          dsimp only [y3FourSevenths, y2FourSevenths]
          by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hjk : j = k <;>
            simp_all [beq_iff_eq] <;> omega
        y3_diag12 := fun i k _ _ => by simp [y3FourSevenths]
        lo1 := fun _ _ => by dsimp only [y1FourSevenths]; decide
        hi1 := fun _ _ => by dsimp only [y1FourSevenths]; decide
        atom111 := fun i j k _ _ _ => by
          dsimp only [y3FourSevenths, y2FourSevenths]
          by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hjk : j = k <;>
            simp_all [beq_iff_eq]
        atom110 := fun i j k _ _ _ => by
          dsimp only [y3FourSevenths, y2FourSevenths]
          by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hjk : j = k <;>
            simp_all [beq_iff_eq]
        atom100 := fun i j k _ _ _ => by
          dsimp only [y1FourSevenths, y3FourSevenths, y2FourSevenths]
          by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hjk : j = k <;>
            simp_all [beq_iff_eq]
        atom000 := fun i j k _ _ _ => by
          dsimp only [y1FourSevenths, y3FourSevenths, y2FourSevenths]
          by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hjk : j = k <;>
            simp_all [beq_iff_eq]
        ap_zero := fun a d hd _ => by
          dsimp only [y3FourSevenths]
          have h1 : (a == a + d) = false := beq_false_of_ne (by omega)
          have h2 : (a == a + 2 * d) = false := beq_false_of_ne (by omega)
          have h3 : (a + d == a + 2 * d) = false := beq_false_of_ne (by omega)
          simp [h1, h2, h3]
        ap_edge := fun _ _ _ _ => by dsimp only [y1FourSevenths]; decide
        lift_1 := fun a d m hd _ _ => by
          dsimp only [y1FourSevenths, y2FourSevenths]
          by_cases h1 : a = m <;> by_cases h2 : a + d = m <;> by_cases h3 : a + 2 * d = m <;>
            simp_all [beq_iff_eq] <;> omega
        lift_0 := fun a d m hd _ _ => by
          dsimp only [y1FourSevenths, y2FourSevenths]
          by_cases h1 : a = m <;> by_cases h2 : a + d = m <;> by_cases h3 : a + 2 * d = m <;>
            simp_all [beq_iff_eq] <;> omega }
  · have hs : sumY1 N y1FourSevenths = (N : Int) * 4 := sumY1_const N 4
    omega

/-- **Erratum `E34` (Part 2)**: Because `SA2DualSoundness.SA2Feasible` admits the `4/7`
    barrier for all `N`, the hypothesis bundle `CertifiedSA2Blocks SA2Upper` is **vacuously false**
    (already contradicted at `N = 17` where `4 * 17 / 7 = 68/7 > 8.286332`). -/
theorem erratum_E34_certified_blocks_vacuous :
    ¬ CertifiedSA2Blocks SA2Upper := by
  intro hb
  obtain ⟨hfeas, hsum⟩ := erratum_E34_sa2_four_sevenths_barrier 17
  have h17 := hb.b17 7 y1FourSevenths y2FourSevenths y3FourSevenths hfeas
  rw [hsum] at h17
  dsimp only [Q27] at h17
  omega

/-! ## Part 2. Repaired Full Round-2 Sherali-Adams (`SA2FullFeasible`) & Sharp `6/13` Lower Bound (`Q6`) -/

/-- Repaired full Round-2 Sherali-Adams LP feasibility on `H_3(N)`, matching `GrokU.UFull`
    and `verify_sa_round2_certs.py` verbatim by including ALL four pair-lifted 3-AP inequalities
    (`ap2_11`, `ap2_10`, `ap2_01`, `ap2_00`) for arbitrary pairs `(u, v)` in `[0, N)`. -/
structure SA2FullFeasible (N D : Nat) (y1 : Nat → Int) (y2 : Nat → Nat → Int)
    (y3 : Nat → Nat → Nat → Int) : Prop extends SA2Feasible N D y1 y2 y3 where
  /-- `x_u x_v (2 - x_a - x_{a+d} - x_{a+2d}) ≥ 0` -/
  ap2_11 : ∀ a d u v, 0 < d → a + 2 * d < N → u < N → v < N →
      0 ≤ 2 * y2 u v - y3 a u v - y3 (a + d) u v - y3 (a + 2 * d) u v
  /-- `x_u (1 - x_v) (2 - x_a - x_{a+d} - x_{a+2d}) ≥ 0` -/
  ap2_10 : ∀ a d u v, 0 < d → a + 2 * d < N → u < N → v < N →
      0 ≤ 2 * (y1 u - y2 u v)
          - (y2 a u - y3 a u v)
          - (y2 (a + d) u - y3 (a + d) u v)
          - (y2 (a + 2 * d) u - y3 (a + 2 * d) u v)
  /-- `(1 - x_u) x_v (2 - x_a - x_{a+d} - x_{a+2d}) ≥ 0` -/
  ap2_01 : ∀ a d u v, 0 < d → a + 2 * d < N → u < N → v < N →
      0 ≤ 2 * (y1 v - y2 u v)
          - (y2 a v - y3 a u v)
          - (y2 (a + d) v - y3 (a + d) u v)
          - (y2 (a + 2 * d) v - y3 (a + 2 * d) u v)
  /-- `(1 - x_u) (1 - x_v) (2 - x_a - x_{a+d} - x_{a+2d}) ≥ 0` -/
  ap2_00 : ∀ a d u v, 0 < d → a + 2 * d < N → u < N → v < N →
      0 ≤ 2 * ((D : Int) - y1 u - y1 v + y2 u v)
          - (y1 a - y2 a u - y2 a v + y3 a u v)
          - (y1 (a + d) - y2 (a + d) u - y2 (a + d) v + y3 (a + d) u v)
          - (y1 (a + 2 * d) - y2 (a + 2 * d) u - y2 (a + 2 * d) v + y3 (a + 2 * d) u v)

/-- Left interval restriction for `SA2FullFeasible` (subadditivity). -/
theorem SA2FullFeasible.restrictLeft {a b D : Nat} {y1 : Nat → Int}
    {y2 : Nat → Nat → Int} {y3 : Nat → Nat → Nat → Int}
    (h : SA2FullFeasible (a + b) D y1 y2 y3) :
    SA2FullFeasible a D y1 y2 y3 :=
  { toSA2Feasible := h.toSA2Feasible.restrictLeft
    ap2_11 := fun p d u v hd hlt hu hv => h.ap2_11 p d u v hd (by omega) (by omega) (by omega)
    ap2_10 := fun p d u v hd hlt hu hv => h.ap2_10 p d u v hd (by omega) (by omega) (by omega)
    ap2_01 := fun p d u v hd hlt hu hv => h.ap2_01 p d u v hd (by omega) (by omega) (by omega)
    ap2_00 := fun p d u v hd hlt hu hv => h.ap2_00 p d u v hd (by omega) (by omega) (by omega) }

/-- Right translated interval restriction for `SA2FullFeasible` (subadditivity). -/
theorem SA2FullFeasible.restrictRight {a b D : Nat} {y1 : Nat → Int}
    {y2 : Nat → Nat → Int} {y3 : Nat → Nat → Nat → Int}
    (h : SA2FullFeasible (a + b) D y1 y2 y3) :
    SA2FullFeasible b D
      (fun i => y1 (a + i))
      (fun i j => y2 (a + i) (a + j))
      (fun i j k => y3 (a + i) (a + j) (a + k)) :=
  { toSA2Feasible := h.toSA2Feasible.restrictRight
    ap2_11 := fun p d u v hd hlt hu hv => by
      have e1 : a + (p + d) = (a + p) + d := by omega
      have e2 : a + (p + 2 * d) = (a + p) + 2 * d := by omega
      rw [e1, e2]
      exact h.ap2_11 (a + p) d (a + u) (a + v) hd (by omega) (by omega) (by omega)
    ap2_10 := fun p d u v hd hlt hu hv => by
      have e1 : a + (p + d) = (a + p) + d := by omega
      have e2 : a + (p + 2 * d) = (a + p) + 2 * d := by omega
      rw [e1, e2]
      exact h.ap2_10 (a + p) d (a + u) (a + v) hd (by omega) (by omega) (by omega)
    ap2_01 := fun p d u v hd hlt hu hv => by
      have e1 : a + (p + d) = (a + p) + d := by omega
      have e2 : a + (p + 2 * d) = (a + p) + 2 * d := by omega
      rw [e1, e2]
      exact h.ap2_01 (a + p) d (a + u) (a + v) hd (by omega) (by omega) (by omega)
    ap2_00 := fun p d u v hd hlt hu hv => by
      have e1 : a + (p + d) = (a + p) + d := by omega
      have e2 : a + (p + 2 * d) = (a + p) + 2 * d := by omega
      rw [e1, e2]
      exact h.ap2_00 (a + p) d (a + u) (a + v) hd (by omega) (by omega) (by omega) }

/-- Every 3-AP-free subset `S ⊆ [0, N)` lifts to a `SA2FullFeasible N 1` point of objective `|S|`. -/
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
  refine ⟨y1, y2, y3, ?_, sumR_indicator_eq_length h.1 h.2.1⟩
  exact
    { toSA2Feasible := hbase
      ap2_11 := fun a d u v hd hlt _ _ => by
        dsimp only [y2, y3]
        have hno := hnoap a d hd hlt
        cases h1 : p a <;> cases h2 : p (a + d) <;> cases h3 : p (a + 2 * d) <;>
          cases p u <;> cases p v <;> simp_all
      ap2_10 := fun a d u v hd hlt _ _ => by
        dsimp only [y1, y2, y3]
        have hno := hnoap a d hd hlt
        cases h1 : p a <;> cases h2 : p (a + d) <;> cases h3 : p (a + 2 * d) <;>
          cases p u <;> cases p v <;> simp_all
      ap2_01 := fun a d u v hd hlt _ _ => by
        dsimp only [y1, y2, y3]
        have hno := hnoap a d hd hlt
        cases h1 : p a <;> cases h2 : p (a + d) <;> cases h3 : p (a + 2 * d) <;>
          cases p u <;> cases p v <;> simp_all
      ap2_00 := fun a d u v hd hlt _ _ => by
        dsimp only [y1, y2, y3]
        have hno := hnoap a d hd hlt
        cases h1 : p a <;> cases h2 : p (a + d) <;> cases h3 : p (a + 2 * d) <;>
          cases p u <;> cases p v <;> simp_all }

/-- Symmetric `(D = 13, y1 = 6, y2 = 2, y3 = 0)` moment vector achieving density `6/13`
    on the FULL repaired Round-2 Sherali-Adams LP `SA2FullFeasible` for EVERY `N : Nat`. -/
def y1SixThirteenths (_ : Nat) : Int := 6
def y2SixThirteenths (i j : Nat) : Int := if i == j then 6 else 2
def y3SixThirteenths (i j k : Nat) : Int :=
  if i == j then y2SixThirteenths i k
  else if i == k then y2SixThirteenths i j
  else if j == k then y2SixThirteenths i j
  else 0

private theorem ap2_11_sixThirteenths {a b c u v : Nat} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    0 ≤ 2 * y2SixThirteenths u v - y3SixThirteenths a u v
        - y3SixThirteenths b u v - y3SixThirteenths c u v := by
  dsimp only [y3SixThirteenths, y2SixThirteenths]
  by_cases huv : u = v
  · subst huv
    by_cases hau : a = u <;> by_cases hbu : b = u <;> by_cases hcu : c = u <;>
      simp_all [beq_iff_eq]
  · by_cases hau : a = u <;> by_cases hav : a = v <;>
      by_cases hbu : b = u <;> by_cases hbv : b = v <;>
      by_cases hcu : c = u <;> by_cases hcv : c = v <;>
      simp_all [beq_iff_eq]

private theorem ap2_10_sixThirteenths {a b c u v : Nat} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    0 ≤ 2 * (y1SixThirteenths u - y2SixThirteenths u v)
        - (y2SixThirteenths a u - y3SixThirteenths a u v)
        - (y2SixThirteenths b u - y3SixThirteenths b u v)
        - (y2SixThirteenths c u - y3SixThirteenths c u v) := by
  dsimp only [y1SixThirteenths, y3SixThirteenths, y2SixThirteenths]
  by_cases huv : u = v
  · subst huv
    by_cases hau : a = u <;> by_cases hbu : b = u <;> by_cases hcu : c = u <;>
      simp_all [beq_iff_eq]
  · by_cases hau : a = u <;> by_cases hav : a = v <;>
      by_cases hbu : b = u <;> by_cases hbv : b = v <;>
      by_cases hcu : c = u <;> by_cases hcv : c = v <;>
      simp_all [beq_iff_eq]

private theorem ap2_00_sixThirteenths {a b c u v : Nat} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    0 ≤ 2 * ((13 : Int) - y1SixThirteenths u - y1SixThirteenths v + y2SixThirteenths u v)
        - (y1SixThirteenths a - y2SixThirteenths a u - y2SixThirteenths a v + y3SixThirteenths a u v)
        - (y1SixThirteenths b - y2SixThirteenths b u - y2SixThirteenths b v + y3SixThirteenths b u v)
        - (y1SixThirteenths c - y2SixThirteenths c u - y2SixThirteenths c v + y3SixThirteenths c u v) := by
  dsimp only [y1SixThirteenths, y3SixThirteenths, y2SixThirteenths]
  by_cases huv : u = v
  · subst huv
    by_cases hau : a = u <;> by_cases hbu : b = u <;> by_cases hcu : c = u <;>
      simp_all [beq_iff_eq]
  · by_cases hau : a = u <;> by_cases hav : a = v <;>
      by_cases hbu : b = u <;> by_cases hbv : b = v <;>
      by_cases hcu : c = u <;> by_cases hcv : c = v <;>
      simp_all [beq_iff_eq]

private theorem y2Six_symm (i j : Nat) : y2SixThirteenths i j = y2SixThirteenths j i := by
  dsimp only [y2SixThirteenths]
  by_cases h : i = j
  · subst h; simp
  · simp [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]

private theorem y3Six_symm23 (i j k : Nat) : y3SixThirteenths i j k = y3SixThirteenths i k j := by
  dsimp only [y3SixThirteenths, y2SixThirteenths]
  by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hjk : j = k <;>
    simp_all [beq_iff_eq] <;> omega

/-- **Sharp Universal Lower Bound for Full Round-2 Sherali-Adams (Open Question `Q6`)**:
    For EVERY `N : Nat`, there exists a `SA2FullFeasible N 13` moment vector with objective
    `6 * N`, establishing `UFull(N) ≥ (6/13) * N` for all `N` (density `6/13 ≈ 0.46153846`,
    zero `Classical.choice`). Combined with `UFull(26)/26 ≤ 123372457/260000000 = 0.47450945`,
    this brackets `lim UFull(N)/N` to width `< 0.013`. -/
theorem sa2Full_six_thirteenths_lower (N : Nat) :
    SA2FullFeasible N 13 y1SixThirteenths y2SixThirteenths y3SixThirteenths ∧
      sumY1 N y1SixThirteenths = 6 * (N : Int) := by
  refine ⟨?_, ?_⟩
  · exact
      { D_pos := by decide
        y2_symm := fun i j _ _ => y2Six_symm i j
        y2_diag := fun i _ => by simp [y1SixThirteenths, y2SixThirteenths]
        y3_symm12 := fun i j k _ _ _ => by
          dsimp only [y3SixThirteenths, y2SixThirteenths]
          by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hjk : j = k <;>
            simp_all [beq_iff_eq] <;> omega
        y3_symm23 := fun i j k _ _ _ => y3Six_symm23 i j k
        y3_diag12 := fun i k _ _ => by simp [y3SixThirteenths]
        lo1 := fun _ _ => by dsimp only [y1SixThirteenths]; decide
        hi1 := fun _ _ => by dsimp only [y1SixThirteenths]; decide
        atom111 := fun i j k _ _ _ => by
          dsimp only [y3SixThirteenths, y2SixThirteenths]
          by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hjk : j = k <;>
            simp_all [beq_iff_eq]
        atom110 := fun i j k _ _ _ => by
          dsimp only [y3SixThirteenths, y2SixThirteenths]
          by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hjk : j = k <;>
            simp_all [beq_iff_eq]
        atom100 := fun i j k _ _ _ => by
          dsimp only [y1SixThirteenths, y3SixThirteenths, y2SixThirteenths]
          by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hjk : j = k <;>
            simp_all [beq_iff_eq]
        atom000 := fun i j k _ _ _ => by
          dsimp only [y1SixThirteenths, y3SixThirteenths, y2SixThirteenths]
          by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hjk : j = k <;>
            simp_all [beq_iff_eq]
        ap_zero := fun a d hd _ => by
          dsimp only [y3SixThirteenths]
          have h1 : (a == a + d) = false := beq_false_of_ne (by omega)
          have h2 : (a == a + 2 * d) = false := beq_false_of_ne (by omega)
          have h3 : (a + d == a + 2 * d) = false := beq_false_of_ne (by omega)
          simp [h1, h2, h3]
        ap_edge := fun _ _ _ _ => by dsimp only [y1SixThirteenths]; decide
        lift_1 := fun a d m hd _ _ => by
          dsimp only [y1SixThirteenths, y2SixThirteenths]
          by_cases h1 : a = m <;> by_cases h2 : a + d = m <;> by_cases h3 : a + 2 * d = m <;>
            simp_all [beq_iff_eq] <;> omega
        lift_0 := fun a d m hd _ _ => by
          dsimp only [y1SixThirteenths, y2SixThirteenths]
          by_cases h1 : a = m <;> by_cases h2 : a + d = m <;> by_cases h3 : a + 2 * d = m <;>
            simp_all [beq_iff_eq] <;> omega
        ap2_11 := fun a d u v hd _ _ _ =>
          ap2_11_sixThirteenths (by omega) (by omega) (by omega)
        ap2_10 := fun a d u v hd _ _ _ =>
          ap2_10_sixThirteenths (by omega) (by omega) (by omega)
        ap2_01 := fun a d u v hd _ _ _ => by
          have h := ap2_10_sixThirteenths (a := a) (b := a + d) (c := a + 2 * d) (u := v) (v := u)
            (by omega) (by omega) (by omega)
          rw [y2Six_symm v u, y3Six_symm23 a v u, y3Six_symm23 (a + d) v u,
            y3Six_symm23 (a + 2 * d) v u] at h
          exact h
        ap2_00 := fun a d u v hd _ _ _ =>
          ap2_00_sixThirteenths (by omega) (by omega) (by omega) }
  · have hs : sumY1 N y1SixThirteenths = (N : Int) * 6 := sumY1_const N 6
    omega

/-! ## Part 3. Universal Fixed-Level Sherali-Adams Blindness for All `k ≥ 3` and All Rounds `t ≥ 0` (`Q7`) -/

/-- Exact Pascal binomial coefficient `C(n, r)`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, r + 1 => binom n r + binom n (r + 1)

theorem binom_one (n : Nat) : binom n 1 = n := by
  induction n with
  | zero => rfl
  | succ m ih => simp [binom, ih]; omega

theorem binom_pos {n r : Nat} (h : r ≤ n) : 0 < binom n r := by
  induction n generalizing r with
  | zero =>
    have hr : r = 0 := by omega
    subst hr; simp [binom]
  | succ n ih =>
    cases r with
    | zero => simp [binom]
    | succ r =>
      simp only [binom]
      have h1 : 0 < binom n r := ih (by omega)
      omega

/-- Exact absorption identity: `(n + 1) * C(n, r) = (r + 1) * C(n + 1, r + 1)`. -/
theorem mul_binom_pred (n r : Nat) :
    (n + 1) * binom n r = (r + 1) * binom (n + 1) (r + 1) := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => decide
    | succ r => simp [binom]
  | succ n ih =>
    cases r with
    | zero =>
      simp only [binom]
      have hb1 : binom n (0 + 1) = n := binom_one n
      rw [hb1]
      omega
    | succ r =>
      have hpas1 : binom (n + 1) (r + 1) = binom n r + binom n (r + 1) := rfl
      have hpas2 : binom (n + 1) (r + 2) = binom n (r + 1) + binom n (r + 2) := rfl
      have hpas3 : binom (n + 2) (r + 2) = binom (n + 1) (r + 1) + binom (n + 1) (r + 2) := rfl
      have ih1 := ih r
      have ih2 := ih (r + 1)
      have h1 : (n + 2) * binom n r = (n + 1) * binom n r + binom n r := by
        rw [show n + 2 = (n + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
      have h2 : (n + 2) * binom n (r + 1) = (n + 1) * binom n (r + 1) + binom n (r + 1) := by
        rw [show n + 2 = (n + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
      have h3 : (r + 2) * binom (n + 1) (r + 1) =
          (r + 1) * binom (n + 1) (r + 1) + binom (n + 1) (r + 1) := by
        rw [show r + 2 = (r + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
      have hL : (n + 2) * binom (n + 1) (r + 1) =
          (r + 1) * binom (n + 1) (r + 1) + binom n r +
          ((r + 2) * binom (n + 1) (r + 2) + binom n (r + 1)) := by
        rw [hpas1, Nat.mul_add, h1, h2, ih1, ih2]
        have hr2 : r + 1 + 1 = r + 2 := rfl
        rw [hr2, ← hpas1]
      change (n + 2) * binom (n + 1) (r + 1) = (r + 2) * binom (n + 2) (r + 2)
      rw [hL, hpas3, Nat.mul_add, h3]
      have hterm : binom (n + 1) (r + 1) = binom n r + binom n (r + 1) := hpas1
      omega

/-- List of all `r`-element sublists of `W`. -/
def kSubsets : List Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | x :: xs, r + 1 => (kSubsets xs r).map (x :: ·) ++ kSubsets xs (r + 1)

theorem kSubsets_length_elem {W : List Nat} {r : Nat} {X : List Nat}
    (hX : X ∈ kSubsets W r) : X.length = r := by
  induction W generalizing r X with
  | nil =>
    cases r with
    | zero => simp [kSubsets] at hX; subst hX; rfl
    | succ r => simp [kSubsets] at hX
  | cons x xs ih =>
    cases r with
    | zero => simp [kSubsets] at hX; subst hX; rfl
    | succ r =>
      simp only [kSubsets, List.mem_append, List.mem_map] at hX
      rcases hX with ⟨Y, hY, rfl⟩ | hX
      · simp [ih hY]
      · exact ih hX

theorem kSubsets_subset {W : List Nat} {r : Nat} {X : List Nat}
    (hX : X ∈ kSubsets W r) : ∀ z ∈ X, z ∈ W := by
  induction W generalizing r X with
  | nil =>
    cases r with
    | zero => simp [kSubsets] at hX; subst hX; intro z hz; cases hz
    | succ r => simp [kSubsets] at hX
  | cons x xs ih =>
    cases r with
    | zero => simp [kSubsets] at hX; subst hX; intro z hz; cases hz
    | succ r =>
      simp only [kSubsets, List.mem_append, List.mem_map] at hX
      rcases hX with ⟨Y, hY, rfl⟩ | hX
      · intro z hz
        cases List.mem_cons.mp hz with
        | inl h => subst h; exact List.mem_cons_self
        | inr h => exact List.mem_cons_of_mem x (ih hY z h)
      · intro z hz
        exact List.mem_cons_of_mem x (ih hX z hz)

/-- Boolean containment check `S ⊆ X`. -/
def listSubsetBool (S X : List Nat) : Bool :=
  S.all (fun z => X.elem z)

theorem listSubsetBool_cons_right_of_not_mem {S X : List Nat} {x : Nat} (hx : x ∉ S) :
    listSubsetBool S (x :: X) = listSubsetBool S X := by
  unfold listSubsetBool
  induction S with
  | nil => rfl
  | cons s ss ih =>
    have hxs : x ≠ s := fun h => hx (by subst h; exact List.mem_cons_self)
    have hxss : x ∉ ss := fun h => hx (List.mem_cons_of_mem s h)
    simp only [List.all_cons, ih hxss]
    have he : ((x :: X).elem s) = X.elem s := by
      simp only [List.elem_cons, beq_false_of_ne (Ne.symm hxs)]
    rw [he]

theorem listSubsetBool_erase_cons {S X : List Nat} {x : Nat}
    (hnd : S.Nodup) (hx : x ∈ S) :
    listSubsetBool S (x :: X) = listSubsetBool (S.erase x) X := by
  induction S with
  | nil => cases hx
  | cons s ss ih =>
    rw [List.nodup_cons] at hnd
    by_cases hxs : s = x
    · subst hxs
      have hnot : s ∉ ss := hnd.1
      have her : (s :: ss).erase s = ss := by simp [List.erase]
      rw [her]
      unfold listSubsetBool
      simp only [List.all_cons]
      have hel : (s :: X).elem s = true := by simp
      rw [hel, Bool.true_and]
      exact listSubsetBool_cons_right_of_not_mem hnot
    · have hxss : x ∈ ss := by
        cases List.mem_cons.mp hx with
        | inl h => exact False.elim (hxs h.symm)
        | inr h => exact h
      have her : (s :: ss).erase x = s :: ss.erase x := List.erase_cons_tail (by simp [beq_false_of_ne hxs])
      rw [her]
      unfold listSubsetBool
      simp only [List.all_cons]
      have hel : (x :: X).elem s = X.elem s := by
        simp only [List.elem_cons, beq_false_of_ne hxs]
      rw [hel]
      have ih' := ih hnd.2 hxss
      unfold listSubsetBool at ih'
      rw [ih']

/-- **Core Combinatorial Count**: Among all `r`-subsets of a nodup list `W`, the exact number
    containing a nodup subset `S ⊆ W` equals `C(|W| - |S|, r - |S|)` if `|S| ≤ r` and `0` otherwise. -/
theorem count_kSubsets_containing (W : List Nat) (hW : W.Nodup) :
    ∀ (r : Nat) (S : List Nat), S.Nodup → (∀ z ∈ S, z ∈ W) →
      ((kSubsets W r).filter (listSubsetBool S)).length =
        if S.length ≤ r then binom (W.length - S.length) (r - S.length) else 0 := by
  induction W with
  | nil =>
    intro r S _ hsub
    cases S with
    | nil =>
      cases r with
      | zero => simp [kSubsets, listSubsetBool, binom]
      | succ r => simp [kSubsets, binom]
    | cons s _ =>
      exact False.elim (List.not_mem_nil (hsub s List.mem_cons_self))
  | cons x xs ih =>
    rw [List.nodup_cons] at hW
    intro r S hS hsub
    cases r with
    | zero =>
      cases S with
      | nil => simp [kSubsets, listSubsetBool, binom]
      | cons s ss =>
        simp [kSubsets, listSubsetBool]
    | succ r =>
      simp only [kSubsets, List.filter_append, List.length_append, List.filter_map, List.length_map]
      by_cases hxS : x ∈ S
      · -- x ∈ S: none of `kSubsets xs (r + 1)` contain `x`, and `x :: Y` contains `S` iff `Y` contains `S.erase x`.
        have hright_zero : ((kSubsets xs (r + 1)).filter (listSubsetBool S)).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro Y hY
          intro htrue
          unfold listSubsetBool at htrue
          rw [List.all_eq_true] at htrue
          have hxY : x ∈ Y := List.mem_of_elem_eq_true (htrue x hxS)
          exact hW.1 (kSubsets_subset hY x hxY)
        have hleft_eq :
            ((kSubsets xs r).filter (listSubsetBool S ∘ (x :: ·))).length =
            ((kSubsets xs r).filter (listSubsetBool (S.erase x))).length := by
          congr 1
          apply List.filter_congr
          intro Y _
          exact listSubsetBool_erase_cons hS hxS
        rw [hright_zero, Nat.add_zero, hleft_eq]
        have hsub' : ∀ z ∈ S.erase x, z ∈ xs := by
          intro z hz
          obtain ⟨hzx, hzS⟩ := hS.mem_erase_iff.mp hz
          cases List.mem_cons.mp (hsub z hzS) with
          | inl h => exact False.elim (hzx h)
          | inr h => exact h
        rw [ih hW.2 r (S.erase x) (List.Nodup.erase x hS) hsub']
        have hlen : (S.erase x).length = S.length - 1 := List.length_erase_of_mem hxS
        have hpos : 0 < S.length := List.length_pos_of_mem hxS
        rw [hlen]
        simp only [List.length_cons]
        have he1 : S.length - 1 ≤ r ↔ S.length ≤ r + 1 := by omega
        have he2 : xs.length - (S.length - 1) = xs.length + 1 - S.length := by omega
        have he3 : r - (S.length - 1) = r + 1 - S.length := by omega
        by_cases hle : S.length ≤ r + 1
        · have hle' : S.length - 1 ≤ r := by omega
          simp [hle, hle', he2, he3]
        · have hle' : ¬ (S.length - 1 ≤ r) := by omega
          simp [hle, hle']
      · -- x ∉ S: both branches preserve containment of S!
        have hsub' : ∀ z ∈ S, z ∈ xs := by
          intro z hz
          cases List.mem_cons.mp (hsub z hz) with
          | inl h => subst h; exact False.elim (hxS hz)
          | inr h => exact h
        have hleft_eq :
            ((kSubsets xs r).filter (listSubsetBool S ∘ (x :: ·))).length =
            ((kSubsets xs r).filter (listSubsetBool S)).length := by
          congr 1
          apply List.filter_congr
          intro Y _
          exact listSubsetBool_cons_right_of_not_mem hxS
        rw [hleft_eq, ih hW.2 r S hS hsub', ih hW.2 (r + 1) S hS hsub']
        simp only [List.length_cons]
        have hSlen : S.length ≤ xs.length := by
          -- S is nodup and S ⊆ xs, so S.length ≤ xs.length
          exact hS.length_le_of_subset hsub'
        by_cases h1 : S.length ≤ r
        · have h2 : S.length ≤ r + 1 := by omega
          simp only [h1, h2, ↓reduceIte]
          have hd1 : xs.length + 1 - S.length = (xs.length - S.length) + 1 := by omega
          have hd2 : r + 1 - S.length = (r - S.length) + 1 := by omega
          rw [hd1, hd2, binom]
        · by_cases h2 : S.length ≤ r + 1
          · have heq : S.length = r + 1 := by omega
            have hnot : ¬ (r + 1 ≤ r) := by omega
            rw [heq]
            simp [hnot, binom]
          · simp [h1, h2]

/-- Deduplicate a list preserving membership. -/
def dedup : List Nat → List Nat
  | [] => []
  | a :: as => if as.elem a then dedup as else a :: dedup as

theorem mem_dedup_iff {a : Nat} {l : List Nat} : a ∈ dedup l ↔ a ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons x xs ih =>
    simp only [dedup]
    by_cases h : xs.elem x = true
    · simp only [h, ↓reduceIte, ih, List.mem_cons]
      constructor
      · exact Or.inr
      · intro hm
        rcases hm with rfl | hm
        · exact List.mem_of_elem_eq_true h
        · exact hm
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]

theorem dedup_nodup (l : List Nat) : (dedup l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [dedup]
    by_cases h : xs.elem x = true
    · simp only [h, ↓reduceIte]; exact ih
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.nodup_cons]
      refine ⟨?_, ih⟩
      rw [mem_dedup_iff]
      intro hm
      exact h (List.elem_eq_true_of_mem hm)

theorem dedup_length_le (l : List Nat) : (dedup l).length ≤ l.length := by
  induction l with
  | nil => simp [dedup]
  | cons x xs ih =>
    simp only [dedup]
    by_cases h : xs.elem x = true
    · simp only [h, ↓reduceIte, List.length_cons]; omega
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega

theorem listSubsetBool_dedup (S X : List Nat) :
    listSubsetBool (dedup S) X = listSubsetBool S X := by
  cases h1 : listSubsetBool (dedup S) X <;> cases h2 : listSubsetBool S X
  · rfl
  · exfalso
    unfold listSubsetBool at h1 h2
    rw [List.all_eq_true] at h2
    have htrue : (dedup S).all (fun z => X.elem z) = true := by
      rw [List.all_eq_true]
      intro z hz
      exact h2 z (mem_dedup_iff.mp hz)
    rw [htrue] at h1; cases h1
  · exfalso
    unfold listSubsetBool at h1 h2
    rw [List.all_eq_true] at h1
    have htrue : S.all (fun z => X.elem z) = true := by
      rw [List.all_eq_true]
      intro z hz
      exact h1 z (mem_dedup_iff.mpr hz)
    rw [htrue] at h2; cases h2
  · rfl

/-- Exact Möbius-inverted expectation of `∏_{i ∈ A} x_i · ∏_{j ∈ B} (1 - x_j)` under a
    pseudo-distribution `μ : List Nat → Int`: recursive expansion on `B`. -/
def mobiusEval (μ : List Nat → Int) (A : List Nat) : List Nat → Int
  | [] => μ A
  | b :: bs => mobiusEval μ A bs - mobiusEval μ (b :: A) bs

/-- Exact point-set indicator evaluation of `∏_{i ∈ A} x_i · ∏_{j ∈ B} (1 - x_j)` on a concrete
    subset `X : List Nat`. -/
def indEval (X : List Nat) (A B : List Nat) : Int :=
  if A.all (fun z => X.elem z) && B.all (fun z => !X.elem z) then 1 else 0

theorem mobiusEval_indicator (X : List Nat) (A B : List Nat) :
    mobiusEval (fun S => if listSubsetBool S X then (1 : Int) else 0) A B = indEval X A B := by
  induction B generalizing A with
  | nil =>
    simp [mobiusEval, indEval, listSubsetBool]
  | cons b bs ih =>
    simp only [mobiusEval, ih]
    unfold indEval
    by_cases hA : A.all (fun z => X.elem z) = true <;>
      by_cases hB : bs.all (fun z => !X.elem z) = true <;>
      by_cases hb : X.elem b = true <;>
      simp_all [List.all_cons]

/-- Exact sum of a function `f` over a list of subsets `Xs`. -/
def sumListInt {α : Type} (l : List α) (f : α → Int) : Int :=
  l.foldl (fun acc x => acc + f x) 0

theorem sumListInt_nil {α : Type} (f : α → Int) : sumListInt [] f = 0 := rfl

theorem sumListInt_cons {α : Type} (a : α) (as : List α) (f : α → Int) :
    sumListInt (a :: as) f = f a + sumListInt as f := by
  unfold sumListInt
  have hgen : ∀ (init : Int) (l : List α),
      l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
    intro init l
    induction l generalizing init with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, Int.zero_add]
      rw [ih (init + f x), ih (f x)]
      omega
  simp only [List.foldl_cons, Int.zero_add]
  exact hgen (f a) as

theorem sumListInt_sub {α : Type} (l : List α) (f g : α → Int) :
    sumListInt l (fun x => f x - g x) = sumListInt l f - sumListInt l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [sumListInt_cons, sumListInt_cons, sumListInt_cons, ih]
    omega

theorem sumListInt_add {α : Type} (l : List α) (f g : α → Int) :
    sumListInt l (fun x => f x + g x) = sumListInt l f + sumListInt l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [sumListInt_cons, sumListInt_cons, sumListInt_cons, ih]
    omega

theorem sumListInt_zero {α : Type} (l : List α) : sumListInt l (fun _ => (0 : Int)) = 0 := by
  induction l with
  | nil => rfl
  | cons _ xs ih => rw [sumListInt_cons, ih]; rfl

theorem sumListInt_nonneg {α : Type} {l : List α} {f : α → Int}
    (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ sumListInt l f := by
  induction l with
  | nil => simp [sumListInt]
  | cons x xs ih =>
    rw [sumListInt_cons]
    have hx := h x List.mem_cons_self
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

theorem sumListInt_count_bool {α : Type} (l : List α) (p : α → Bool) :
    sumListInt l (fun x => if p x then (1 : Int) else 0) = ((l.filter p).length : Int) := by
  induction l with
  | nil => simp [sumListInt]
  | cons x xs ih =>
    rw [sumListInt_cons, ih]
    cases hp : p x <;> simp [List.filter, hp] <;> omega

theorem mobiusEval_sum_comm {α : Type} (Xs : List α) (F : α → List Nat → Int) (A B : List Nat) :
    mobiusEval (fun S => sumListInt Xs (fun X => F X S)) A B =
      sumListInt Xs (fun X => mobiusEval (F X) A B) := by
  induction B generalizing A with
  | nil => rfl
  | cons b bs ih =>
    simp only [mobiusEval, ih]
    rw [← sumListInt_sub]

/-- Explicit `k`-term arithmetic progression `[a, a+d, ..., a+(k-1)*d]`. -/
def apList : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | k + 1, a, d => a :: apList k (a + d) d

theorem apList_length (k a d : Nat) : (apList k a d).length = k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => simp [apList, ih]

theorem apList_mem_iff {k a d x : Nat} :
    x ∈ apList k a d ↔ ∃ i, i < k ∧ x = a + i * d := by
  induction k generalizing a with
  | zero => simp [apList]
  | succ k ih =>
    simp only [apList, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨0, by omega, by omega⟩
      · exact ⟨i + 1, by omega, by rw [Nat.add_mul, Nat.one_mul]; omega⟩
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero => exact Or.inl (by omega)
      | succ i =>
        right
        exact ⟨i, by omega, by rw [Nat.add_mul, Nat.one_mul]; omega⟩

theorem apList_nodup {k a d : Nat} (hd : 0 < d) : (apList k a d).Nodup := by
  induction k generalizing a with
  | zero => exact List.nodup_nil
  | succ k ih =>
    rw [apList, List.nodup_cons]
    refine ⟨?_, ih⟩
    intro hm
    obtain ⟨i, _, hi⟩ := apList_mem_iff.mp hm
    have : 0 < (i + 1) * d := Nat.mul_pos (by omega) hd
    omega

/-- Exact degree-`t` lifted `k`-AP constraint on a `k`-AP `P`, positive set `A`, negative set `B`:
    `E[(k - 1 - ∑_{x ∈ P} x_x) · ∏_{i ∈ A} x_i · ∏_{j ∈ B} (1 - x_j)]`. -/
def liftedAPEval (μ : List Nat → Int) (k : Nat) (P A B : List Nat) : Int :=
  ((k - 1 : Nat) : Int) * mobiusEval μ A B - sumListInt P (fun x => mobiusEval μ (x :: A) B)

/-- General level-`t` Sherali-Adams feasibility on the `k`-AP hypergraph `H_k(N)` at integer
    scale `D > 0`:
    1. `μ [] = D`,
    2. `ap_zero`: `μ(apList k a d) = 0` for every `k`-AP in `[0, N)`,
    3. `atom_nonneg`: every Boolean atom `∏_{i∈A} x_i ∏_{j∈B} (1 - x_j)` with `A ∪ B ⊆ [0, N)`
       and `|A| + |B| ≤ t + k` has nonnegative pseudo-expectation,
    4. `lifted_ap_nonneg`: every degree-`t` lifted `k`-AP inequality
       `(k - 1 - ∑_{x∈P} x_x) ∏_{i∈A} x_i ∏_{j∈B} (1 - x_j)` with `|A| + |B| ≤ t` is nonnegative. -/
structure SAkFeasible (k t N D : Nat) (μ : List Nat → Int) : Prop where
  D_pos : 0 < D
  norm_empty : μ [] = (D : Int)
  ap_zero : ∀ a d, 0 < d → a + (k - 1) * d < N → μ (apList k a d) = 0
  atom_nonneg : ∀ A B : List Nat,
      (∀ x ∈ A, x < N) → (∀ x ∈ B, x < N) → A.length + B.length ≤ t + k →
      0 ≤ mobiusEval μ A B
  lifted_ap_nonneg : ∀ a d, 0 < d → a + (k - 1) * d < N →
      ∀ A B : List Nat, (∀ x ∈ A, x < N) → (∀ x ∈ B, x < N) → A.length + B.length ≤ t →
      0 ≤ liftedAPEval μ k (apList k a d) A B

/-- Objective sum `∑_{i < N} μ([i])`. -/
def sumSingletons (N : Nat) (μ : List Nat → Int) : Int :=
  sumR N (fun i => μ [i])

/-- **Non-Vacuity / Relaxation Soundness (`r_k(N) ≤ SA_t(H_k(N))`)**:
    For EVERY `k ≥ 3`, EVERY round `t : Nat`, and EVERY `k`-AP-free subset `S ⊆ [0, N)`,
    its indicator moment vector satisfies `SAkFeasible k t N 1` with objective `|S|`. -/
theorem saK_of_admissible {k t N : Nat} (hk : 3 ≤ k) {S : List Nat}
    (h : IntervalAdmissible k N S) :
    ∃ μ : List Nat → Int, SAkFeasible k t N 1 μ ∧ sumSingletons N μ = (S.length : Int) := by
  let μ : List Nat → Int := fun T => if listSubsetBool T S then 1 else 0
  have hnoap : ∀ a d, 0 < d → a + (k - 1) * d < N → ¬ (∀ x ∈ apList k a d, x ∈ S) := by
    intro a d hd _ hall
    apply h.2.2 a d hd
    intro i hi
    exact hall (a + i * d) (apList_mem_iff.mpr ⟨i, hi, rfl⟩)
  refine ⟨μ, ?_, ?_⟩
  · exact
      { D_pos := by decide
        norm_empty := rfl
        ap_zero := fun a d hd hlt => by
          dsimp only [μ]
          cases hsub : listSubsetBool (apList k a d) S
          · rfl
          · exfalso
            unfold listSubsetBool at hsub
            rw [List.all_eq_true] at hsub
            exact hnoap a d hd hlt (fun x hx => List.mem_of_elem_eq_true (hsub x hx))
        atom_nonneg := fun A B _ _ _ => by
          dsimp only [μ]
          rw [mobiusEval_indicator]
          unfold indEval
          split <;> decide
        lifted_ap_nonneg := fun a d hd hlt A B _ _ _ => by
          dsimp only [liftedAPEval, μ]
          rw [mobiusEval_indicator]
          have hsum_eq :
              sumListInt (apList k a d) (fun x => mobiusEval (fun T => if listSubsetBool T S then 1 else 0) (x :: A) B) =
              sumListInt (apList k a d) (fun x => if S.elem x then indEval S A B else 0) := by
            congr 1
            funext x
            rw [mobiusEval_indicator]
            unfold indEval
            cases hSx : S.elem x <;>
              cases hA : A.all (fun z => S.elem z) <;>
              cases hB : B.all (fun z => !S.elem z) <;>
              simp_all [List.all_cons]
          rw [hsum_eq]
          unfold indEval
          by_cases hAB : (A.all (fun z => S.elem z) && B.all (fun z => !S.elem z)) = true
          · simp only [hAB, ↓reduceIte, Int.mul_one]
            rw [sumListInt_count_bool]
            have hlt_k : ((apList k a d).filter (fun x => S.elem x)).length < k := by
              have hle : ((apList k a d).filter (fun x => S.elem x)).length ≤ (apList k a d).length :=
                List.length_filter_le _ _
              rw [apList_length] at hle
              by_cases heq : ((apList k a d).filter (fun x => S.elem x)).length = k
              · exfalso
                have hfil_all : ∀ (L : List Nat) (q : Nat → Bool),
                    (L.filter q).length = L.length → ∀ x ∈ L, q x = true := by
                  intro L q
                  induction L with
                  | nil => intro _ x hx; cases hx
                  | cons y ys ih =>
                    intro hle x hx
                    cases hqy : q y with
                    | false =>
                      simp only [List.filter, hqy] at hle
                      have hb := List.length_filter_le q ys
                      simp only [List.length_cons] at hle
                      omega
                    | true =>
                      simp only [List.filter, hqy, List.length_cons] at hle
                      cases List.mem_cons.mp hx with
                      | inl h => subst h; exact hqy
                      | inr h => exact ih (by omega) x h
                have hall : ∀ x ∈ apList k a d, S.elem x = true :=
                  hfil_all (apList k a d) (fun x => S.elem x) (by rw [heq, apList_length])
                exact hnoap a d hd hlt (fun x hx => List.mem_of_elem_eq_true (hall x hx))
              · omega
            omega
          · simp only [hAB, Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
            have hzero : sumListInt (apList k a d) (fun x => if S.elem x then (0 : Int) else 0) = 0 := by
              clear hnoap
              induction apList k a d with
              | nil => rfl
              | cons y ys ih => rw [sumListInt_cons, ih]; cases S.elem y <;> simp
            rw [hzero]; decide }
  · have hcongr : ∀ i, i < N → μ [i] = if S.elem i then (1 : Int) else 0 := by
      intro i _
      dsimp only [μ, listSubsetBool]
      simp
    unfold sumSingletons
    rw [sumR_congr hcongr]
    exact sumR_indicator_eq_length h.1 h.2.1

/-- Universal uniform `(k - 1)`-subset pseudo-distribution at level `t` on `H_k(N)`. -/
def μUniv (k t : Nat) (S : List Nat) : Int :=
  let s := (dedup S).length
  if s ≤ k - 1 then (binom (t + k - s) (k - 1 - s) : Int) else 0

/-- Append `r` fresh dummy elements `start, start + 1, ..., start + r - 1` to pad any nodup list
    `U ⊆ [0, N)` up to exact length `m`. -/
def padList (start : Nat) : Nat → List Nat
  | 0 => []
  | r + 1 => start :: padList (start + 1) r

theorem padList_length (start r : Nat) : (padList start r).length = r := by
  induction r generalizing start with
  | zero => rfl
  | succ r ih => simp [padList, ih]

theorem padList_ge {start r x : Nat} (hx : x ∈ padList start r) : start ≤ x := by
  induction r generalizing start with
  | zero => cases hx
  | succ r ih =>
    cases List.mem_cons.mp hx with
    | inl h => omega
    | inr h => have := ih h; omega

theorem padList_nodup (start r : Nat) : (padList start r).Nodup := by
  induction r generalizing start with
  | zero => exact List.nodup_nil
  | succ r ih =>
    rw [padList, List.nodup_cons]
    refine ⟨fun hm => ?_, ih (start + 1)⟩
    have := padList_ge hm
    omega

theorem append_pad_nodup {U : List Nat} {N r : Nat}
    (hU : U.Nodup) (hlt : ∀ x ∈ U, x < N) : (U ++ padList N r).Nodup := by
  rw [List.nodup_append]
  refine ⟨hU, padList_nodup N r, ?_⟩
  intro x hx y hy heq
  subst heq
  have h1 := hlt x hx
  have h2 := padList_ge hy
  omega

/-- Every `S` supported in a nodup `W` of length `t + k` satisfies
    `μUniv k t S = ∑_{X ∈ kSubsets W (k - 1)} [S ⊆ X]`. -/
theorem μUniv_eq_sum_kSubsets {k t : Nat} {W : List Nat}
    (hW : W.Nodup) (hWlen : W.length = t + k) {S : List Nat} (hsub : ∀ z ∈ S, z ∈ W) :
    μUniv k t S =
      sumListInt (kSubsets W (k - 1)) (fun X => if listSubsetBool S X then (1 : Int) else 0) := by
  rw [sumListInt_count_bool]
  have hfeq : (kSubsets W (k - 1)).filter (listSubsetBool S) =
      (kSubsets W (k - 1)).filter (listSubsetBool (dedup S)) := by
    apply List.filter_congr
    intro X _
    exact (listSubsetBool_dedup S X).symm
  rw [hfeq]
  have hsub' : ∀ z ∈ dedup S, z ∈ W := fun z hz => hsub z (mem_dedup_iff.mp hz)
  rw [count_kSubsets_containing W hW (k - 1) (dedup S) (dedup_nodup S) hsub', hWlen]
  unfold μUniv
  by_cases hle : (dedup S).length ≤ k - 1
  · simp [hle]
  · simp [hle]

/-- Helper: `mobiusEval` only queries lists whose elements lie in `A ++ B`. -/
theorem mobiusEval_congr_support {μ1 μ2 : List Nat → Int} {W : List Nat}
    (h : ∀ S, (∀ z ∈ S, z ∈ W) → μ1 S = μ2 S)
    {A B : List Nat} (hA : ∀ z ∈ A, z ∈ W) (hB : ∀ z ∈ B, z ∈ W) :
    mobiusEval μ1 A B = mobiusEval μ2 A B := by
  induction B generalizing A with
  | nil => exact h A hA
  | cons b bs ih =>
    simp only [mobiusEval]
    have hbW : b ∈ W := hB b List.mem_cons_self
    have hbsW : ∀ z ∈ bs, z ∈ W := fun z hz => hB z (List.mem_cons_of_mem b hz)
    have hA' : ∀ z ∈ b :: A, z ∈ W := fun z hz =>
      (List.mem_cons.mp hz).elim (fun e => e ▸ hbW) (hA z)
    rw [ih hA hbsW, ih hA' hbsW]

/-- For ANY nodup list `P` and ANY list `X`, the count of `x ∈ P` belonging to `X` is at most
    `X.length`. -/
theorem filter_elem_length_le {P X : List Nat} (hP : P.Nodup) :
    (P.filter (fun x => X.elem x)).length ≤ X.length := by
  have hnd : (P.filter (fun x => X.elem x)).Nodup := hP.filter _
  have hsub : ∀ z ∈ P.filter (fun x => X.elem x), z ∈ X := fun z hz =>
    List.mem_of_elem_eq_true (List.mem_filter.mp hz).2
  exact hnd.length_le_of_subset hsub

/-- **UNIVERSAL FIXED-LEVEL SHERALI-ADAMS BLINDNESS THEOREM (Tier-A Open Problem `Q7`)**:
    For EVERY progression length `k ≥ 3`, EVERY fixed Sherali-Adams level `t ≥ 0`, and EVERY
    interval length `N : Nat`:
    1. `μUniv k t` is a valid level-`t` Sherali-Adams pseudo-distribution on `H_k(N)` at
       positive integer scale `D = binom (t + k) (k - 1)`, satisfying ALL local Boolean atoms
       up to size `t + k`, vanishing on EVERY `k`-AP, and satisfying ALL degree-`t` lifted
       `k`-AP constraints.
    2. Its objective satisfies the exact identity
       `(t + k) * sumSingletons N (μUniv k t) = (k - 1) * N * D`,
       i.e. `SA_t(H_k(N)) ≥ ((k - 1) / (t + k)) * N` for ALL `N ≥ 1`.
    Thus NO fixed level of Sherali-Adams can ever break the linear barrier `Ω(N)` on `H_k(N)`. -/
theorem sa_universal_blindness (k t N : Nat) (hk : 3 ≤ k) :
    SAkFeasible k t N (binom (t + k) (k - 1)) (μUniv k t) ∧
      ((t + k : Nat) : Int) * sumSingletons N (μUniv k t) =
        ((k - 1 : Nat) : Int) * (N : Int) * (binom (t + k) (k - 1) : Int) := by
  refine ⟨?_, ?_⟩
  · exact
      { D_pos := binom_pos (by omega)
        norm_empty := by
          unfold μUniv
          simp [dedup]
        ap_zero := fun a d hd _ => by
          unfold μUniv
          have hnd : (apList k a d).Nodup := apList_nodup hd
          have hded : (dedup (apList k a d)).length = k := by
            have hperm : (dedup (apList k a d)).length = (apList k a d).length := by
              have h1 : (dedup (apList k a d)).length ≤ (apList k a d).length := dedup_length_le _
              have h2 : (apList k a d).length ≤ (dedup (apList k a d)).length :=
                hnd.length_le_of_subset (fun z hz => mem_dedup_iff.mpr hz)
              omega
            rw [hperm, apList_length]
          have hnot : ¬ (k ≤ k - 1) := by omega
          simp [hded, hnot]
        atom_nonneg := fun A B hA hB hlen => by
          let U := dedup (A ++ B)
          have hUnd : U.Nodup := dedup_nodup _
          have hUlen : U.length ≤ t + k := by
            have h1 := dedup_length_le (A ++ B)
            rw [List.length_append] at h1
            dsimp only [U]
            omega
          have hUlt : ∀ x ∈ U, x < N := by
            intro x hx
            cases List.mem_append.mp (mem_dedup_iff.mp hx) with
            | inl h => exact hA x h
            | inr h => exact hB x h
          let W := U ++ padList N (t + k - U.length)
          have hWnd : W.Nodup := append_pad_nodup hUnd hUlt
          have hWlen : W.length = t + k := by
            simp only [W, List.length_append, padList_length]; omega
          have hAW : ∀ x ∈ A, x ∈ W := fun x hx =>
            List.mem_append_left _ (mem_dedup_iff.mpr (List.mem_append_left _ hx))
          have hBW : ∀ x ∈ B, x ∈ W := fun x hx =>
            List.mem_append_left _ (mem_dedup_iff.mpr (List.mem_append_right _ hx))
          rw [mobiusEval_congr_support (fun S hS => μUniv_eq_sum_kSubsets hWnd hWlen hS) hAW hBW]
          rw [mobiusEval_sum_comm]
          apply sumListInt_nonneg
          intro X _
          rw [mobiusEval_indicator]
          unfold indEval
          split <;> decide
        lifted_ap_nonneg := fun a d hd hlt A B hA hB hlen => by
          let P := apList k a d
          let U := dedup (P ++ (A ++ B))
          have hUnd : U.Nodup := dedup_nodup _
          have hUlen : U.length ≤ t + k := by
            have h1 := dedup_length_le (P ++ (A ++ B))
            simp only [List.length_append, P, apList_length] at h1
            dsimp only [U, P]
            omega
          have hPlt : ∀ x ∈ P, x < N := by
            intro x hx
            obtain ⟨i, hi, rfl⟩ := apList_mem_iff.mp hx
            have hmul : i * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
            omega
          have hUlt : ∀ x ∈ U, x < N := by
            intro x hx
            rcases List.mem_append.mp (mem_dedup_iff.mp hx) with h | h
            · exact hPlt x h
            · rcases List.mem_append.mp h with h | h
              · exact hA x h
              · exact hB x h
          let W := U ++ padList N (t + k - U.length)
          have hWnd : W.Nodup := append_pad_nodup hUnd hUlt
          have hWlen : W.length = t + k := by
            simp only [W, List.length_append, padList_length]; omega
          have hPW : ∀ x ∈ P, x ∈ W := fun x hx =>
            List.mem_append_left _ (mem_dedup_iff.mpr (List.mem_append_left _ hx))
          have hAW : ∀ x ∈ A, x ∈ W := fun x hx =>
            List.mem_append_left _ (mem_dedup_iff.mpr (List.mem_append_right _ (List.mem_append_left _ hx)))
          have hBW : ∀ x ∈ B, x ∈ W := fun x hx =>
            List.mem_append_left _ (mem_dedup_iff.mpr (List.mem_append_right _ (List.mem_append_right _ hx)))
          unfold liftedAPEval
          change 0 ≤ ((k - 1 : Nat) : Int) * mobiusEval (μUniv k t) A B -
              sumListInt P (fun x => mobiusEval (μUniv k t) (x :: A) B)
          rw [mobiusEval_congr_support (fun S hS => μUniv_eq_sum_kSubsets hWnd hWlen hS) hAW hBW]
          rw [mobiusEval_sum_comm]
          have hsumP :
              sumListInt P (fun x => mobiusEval (μUniv k t) (x :: A) B) =
              sumListInt (kSubsets W (k - 1))
                (fun X => sumListInt P (fun x => if X.elem x then indEval X A B else 0)) := by
            have hstep1 :
                sumListInt P (fun x => mobiusEval (μUniv k t) (x :: A) B) =
                sumListInt P (fun x => sumListInt (kSubsets W (k - 1))
                  (fun X => if X.elem x then indEval X A B else 0)) := by
              have hrec : ∀ L : List Nat, (∀ x ∈ L, x ∈ W) →
                  sumListInt L (fun x => mobiusEval (μUniv k t) (x :: A) B) =
                  sumListInt L (fun x => sumListInt (kSubsets W (k - 1))
                    (fun X => if X.elem x then indEval X A B else 0)) := by
                intro L hLW
                induction L with
                | nil => rfl
                | cons y ys ih =>
                  rw [sumListInt_cons, sumListInt_cons, ih (fun z hz => hLW z (List.mem_cons_of_mem y hz))]
                  congr 1
                  have hyAW : ∀ z ∈ y :: A, z ∈ W := fun z hz =>
                    (List.mem_cons.mp hz).elim (fun e => e ▸ hLW y List.mem_cons_self) (hAW z)
                  rw [mobiusEval_congr_support (fun S hS => μUniv_eq_sum_kSubsets hWnd hWlen hS) hyAW hBW]
                  rw [mobiusEval_sum_comm]
                  congr 1; funext X
                  rw [mobiusEval_indicator]
                  unfold indEval
                  cases hXy : X.elem y <;>
                    cases hAX : A.all (fun z => X.elem z) <;>
                    cases hBX : B.all (fun z => !X.elem z) <;>
                    simp_all [List.all_cons]
              exact hrec P hPW
            rw [hstep1]
            -- Swap finite sums over P and kSubsets W (k - 1):
            have hswap : ∀ (L1 : List Nat) (L2 : List (List Nat)) (G : Nat → List Nat → Int),
                sumListInt L1 (fun x => sumListInt L2 (fun X => G x X)) =
                sumListInt L2 (fun X => sumListInt L1 (fun x => G x X)) := by
              intro L1 L2 G
              induction L1 with
              | nil =>
                simp only [sumListInt_nil]
                exact (sumListInt_zero L2).symm
              | cons y ys ih1 =>
                rw [sumListInt_cons, ih1, ← sumListInt_add]
                congr 1; funext X
                exact (sumListInt_cons y ys (fun x => G x X)).symm
            exact hswap P (kSubsets W (k - 1)) (fun x X => if X.elem x then indEval X A B else 0)
          rw [hsumP]
          have hmul_sum :
              ((k - 1 : Nat) : Int) * sumListInt (kSubsets W (k - 1)) (fun X => mobiusEval (fun S => if listSubsetBool S X then 1 else 0) A B) =
              sumListInt (kSubsets W (k - 1)) (fun X => ((k - 1 : Nat) : Int) * indEval X A B) := by
            have hmul_gen : ∀ (c : Int) (L : List (List Nat)) (f : List Nat → Int),
                c * sumListInt L f = sumListInt L (fun X => c * f X) := by
              intro c L f
              induction L with
              | nil => simp [sumListInt]
              | cons X Xs ih => rw [sumListInt_cons, sumListInt_cons, Int.mul_add, ih]
            rw [hmul_gen]
            congr 1; funext X
            rw [mobiusEval_indicator]
          rw [hmul_sum, ← sumListInt_sub]
          apply sumListInt_nonneg
          intro X hX
          have hXlen : X.length = k - 1 := kSubsets_length_elem hX
          unfold indEval
          by_cases hAB : (A.all (fun z => X.elem z) && B.all (fun z => !X.elem z)) = true
          · simp only [hAB, ↓reduceIte, Int.mul_one]
            rw [sumListInt_count_bool]
            have hle : (P.filter (fun x => X.elem x)).length ≤ X.length :=
              filter_elem_length_le (apList_nodup hd)
            omega
          · simp only [hAB, Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
            have hz : sumListInt P (fun x => if X.elem x then (0 : Int) else 0) = 0 := by
              clear hX hXlen hAB hPW hPlt hUlt hWnd hWlen hAW hBW
              induction P with
              | nil => rfl
              | cons y ys ih => rw [sumListInt_cons, ih]; cases X.elem y <;> simp
            rw [hz]; decide }
  · -- Objective identity: (t + k) * sumSingletons N (μUniv k t) = (k - 1) * N * C(t + k, k - 1)
    have hsing : ∀ i, i < N → μUniv k t [i] = (binom (t + k - 1) (k - 2) : Int) := by
      intro i _
      unfold μUniv
      have hded : (dedup [i]).length = 1 := rfl
      have hle : 1 ≤ k - 1 := by omega
      simp [hded, hle]
      have hk2 : k - 1 - 1 = k - 2 := by omega
      rw [hk2]
    unfold sumSingletons
    rw [sumR_congr hsing]
    have hconst := sumY1_const N (binom (t + k - 1) (k - 2) : Int)
    unfold sumY1 at hconst
    rw [hconst]
    have habs : (t + k) * binom (t + k - 1) (k - 2) = (k - 1) * binom (t + k) (k - 1) := by
      have hm := mul_binom_pred (t + k - 1) (k - 2)
      have e1 : t + k - 1 + 1 = t + k := by omega
      have e2 : k - 2 + 1 = k - 1 := by omega
      rw [e1, e2] at hm
      exact hm
    have habs_int : ((t + k : Nat) : Int) * (binom (t + k - 1) (k - 2) : Int) =
        ((k - 1 : Nat) : Int) * (binom (t + k) (k - 1) : Int) := by
      exact_mod_cast habs
    calc
      ((t + k : Nat) : Int) * ((N : Int) * (binom (t + k - 1) (k - 2) : Int))
          = (N : Int) * (((t + k : Nat) : Int) * (binom (t + k - 1) (k - 2) : Int)) := by ac_rfl
      _ = (N : Int) * (((k - 1 : Nat) : Int) * (binom (t + k) (k - 1) : Int)) := by rw [habs_int]
      _ = ((k - 1 : Nat) : Int) * (N : Int) * (binom (t + k) (k - 1) : Int) := by ac_rfl

/-- Concrete specializations of `sa_universal_blindness` for `k = 3`:
    `SA_t(H_3(N)) ≥ (2 / (t + 3)) * N` for every fixed round `t` and every `N`. -/
theorem sa_universal_blindness_k3 (t N : Nat) :
    SAkFeasible 3 t N (binom (t + 3) 2) (μUniv 3 t) ∧
      ((t + 3 : Nat) : Int) * sumSingletons N (μUniv 3 t) =
        2 * (N : Int) * (binom (t + 3) 2 : Int) :=
  sa_universal_blindness 3 t N (by decide)

end SheraliAdamsUniversal
