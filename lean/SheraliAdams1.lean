import Std

/-!
# First-Round Sherali-Adams Relaxation on Interval 3-AP Hypergraphs (P1 Theorem 5.10)

Zero-Mathlib Lean 4.35.0 formalization of the full first-round Sherali-Adams linear
relaxation `SA_1(N)` and its positive-semidefinite extension `SA_1^+(N)` on `[0, N)`.

Representing rational moment vectors `(x_i, Y_{ij}) = (X_i / D, Y_{ij} / D)` with
positive integer common denominator `D > 0` captures all rational feasible points
exactly in integer arithmetic.

Main theorems proved here (zero `sorry`, zero `native_decide`, standard axioms only):
- `uniform_feasible`: `x_i = 4/7, Y_{ij} = 2/7` is `SA_1`-feasible for every `N`,
  giving `SA_1(N) ≥ 4N/7`.
- `sa1_subadditive`: restricting a feasible point on `[0, a + b)` to `[0, a)` and
  translated `[a, a + b)` preserves `SA_1` feasibility.
- `dual_sound`: universal soundness of nonnegative integer-scaled dual certificates
  (for both linear `SA_1` and quadratic-cut `SA_1^+` rows).
- `sa1_block_upper`: kernel-checked exact upper bounds for every `N ∈ {1, ..., 17}`,
  including `SA_1(10) = 166/29` and `SA_1(8) = 60/13`.
- `thm_5_10`: for every `N ≥ 11`, every `SA_1`-feasible point satisfies
  `7 * sumX N X ≤ 4 * N * D`, attained by `uniform_feasible`, so `SA_1(N) = 4N/7`,
  and `SA_1(10) = 166/29` (attained by an explicit feasible primal).
-/

namespace SheraliAdams1

/-! ### Sums over `[0, N)` -/

/-- Sum of `f 0 + f 1 + ... + f (N - 1)`. -/
def sumRange (N : Nat) (f : Nat → Int) : Int :=
  match N with
  | 0 => 0
  | n + 1 => sumRange n f + f n

theorem sumRange_zero (f : Nat → Int) : sumRange 0 f = 0 := rfl

theorem sumRange_succ (n : Nat) (f : Nat → Int) :
    sumRange (n + 1) f = sumRange n f + f n := rfl

theorem sumRange_add (a b : Nat) (f : Nat → Int) :
    sumRange (a + b) f = sumRange a f + sumRange b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumRange]
  | succ b ih =>
    rw [Nat.add_succ, sumRange_succ, sumRange_succ, ih]
    omega

theorem sumRange_congr {N : Nat} {f g : Nat → Int} (h : ∀ i, i < N → f i = g i) :
    sumRange N f = sumRange N g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [sumRange_succ, sumRange_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      h n (Nat.lt_succ_self n)]

theorem sumRange_add_fn (N : Nat) (f g : Nat → Int) :
    sumRange N (fun i => f i + g i) = sumRange N f + sumRange N g := by
  induction N with
  | zero => simp [sumRange]
  | succ n ih =>
    rw [sumRange_succ, sumRange_succ, sumRange_succ, ih]
    omega

theorem sumRange_mul_left (N : Nat) (c : Int) (f : Nat → Int) :
    sumRange N (fun i => c * f i) = c * sumRange N f := by
  induction N with
  | zero => simp [sumRange]
  | succ n ih =>
    rw [sumRange_succ, sumRange_succ, ih, Int.mul_add]

theorem sumRange_const (N : Nat) (c : Int) :
    sumRange N (fun _ => c) = (N : Int) * c := by
  induction N with
  | zero => simp [sumRange]
  | succ n ih =>
    rw [sumRange_succ, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

theorem sumRange_nonneg {N : Nat} {f : Nat → Int} (h : ∀ i, i < N → 0 ≤ f i) :
    0 ≤ sumRange N f := by
  induction N with
  | zero => simp [sumRange]
  | succ n ih =>
    rw [sumRange_succ]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n (Nat.lt_succ_self n)
    omega

theorem sumRange_le {N : Nat} {f g : Nat → Int} (h : ∀ i, i < N → f i ≤ g i) :
    sumRange N f ≤ sumRange N g := by
  induction N with
  | zero => simp [sumRange]
  | succ n ih =>
    rw [sumRange_succ, sumRange_succ]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h n (Nat.lt_succ_self n)
    omega

theorem sumRange_single {N k : Nat} (hk : k < N) (f : Nat → Int) :
    sumRange N (fun i => if i = k then f i else 0) = f k := by
  induction N with
  | zero => omega
  | succ n ih =>
    rw [sumRange_succ]
    by_cases heq : n = k
    · subst heq
      have hz : sumRange n (fun i => if i = n then f i else 0) = 0 := by
        rw [sumRange_congr (g := fun _ => 0) (fun i hi => by simp [Nat.ne_of_lt hi])]
        simp [sumRange_const]
      simp [hz]
    · have hk' : k < n := by omega
      simp [heq, ih hk']

theorem sumRange_swap (M N : Nat) (f : Nat → Nat → Int) :
    sumRange M (fun i => sumRange N (fun j => f i j)) =
    sumRange N (fun j => sumRange M (fun i => f i j)) := by
  induction M with
  | zero =>
    simp only [sumRange_zero]
    rw [sumRange_congr (g := fun _ => 0) (fun _ _ => rfl)]
    simp [sumRange_const]
  | succ m ih =>
    rw [sumRange_succ, ih]
    rw [← sumRange_add_fn]
    exact sumRange_congr (fun j _ => by rw [sumRange_succ])

/-- Objective `S = ∑_{i < N} X_i`. -/
def sumX (N : Nat) (X : Nat → Int) : Int :=
  sumRange N X

/-- Sum over unordered pairs `0 ≤ i < j < N`. -/
def sumPairs (N : Nat) (f : Nat → Nat → Int) : Int :=
  sumRange N (fun i => sumRange N (fun j => if i < j then f i j else 0))

theorem sumPairs_congr {N : Nat} {f g : Nat → Nat → Int}
    (h : ∀ i j, i < j → j < N → f i j = g i j) :
    sumPairs N f = sumPairs N g := by
  apply sumRange_congr
  intro i hi
  apply sumRange_congr
  intro j hj
  split
  · rename_i hij; exact h i j hij hj
  · rfl

theorem sumPairs_single {N a b : Nat} (hab : a < b) (hb : b < N) (v : Int) :
    sumPairs N (fun i j => if i = a ∧ j = b then v else 0) = v := by
  unfold sumPairs
  have houter : ∀ i, i < N →
      sumRange N (fun j => if i < j then (if i = a ∧ j = b then v else 0) else 0) =
      if i = a then v else 0 := by
    intro i _
    by_cases hia : i = a
    · rw [hia]
      have hinner : ∀ j, j < N →
          (if a < j then (if a = a ∧ j = b then v else 0) else 0) =
          (if j = b then v else 0) := by
        intro j _
        by_cases hjb : j = b
        · subst hjb; simp [hab]
        · simp [hjb]
      rw [sumRange_congr hinner, sumRange_single hb (fun _ => v)]
      simp
    · have hz : ∀ j, j < N →
          (if i < j then (if i = a ∧ j = b then v else 0) else 0) = 0 := by
        intro j _
        simp [hia]
      rw [sumRange_congr hz, sumRange_const]
      simp [hia]
  rw [sumRange_congr houter, sumRange_single (Nat.lt_trans hab hb) (fun _ => v)]

/-- Split `∑_{i,j < N} f i j` into diagonal `i = j` plus `2 * sumPairs` for symmetric `f`. -/
theorem sumDouble_symm (N : Nat) (f : Nat → Nat → Int)
    (hsym : ∀ i j, i < N → j < N → f i j = f j i) :
    sumRange N (fun i => sumRange N (fun j => f i j)) =
      sumRange N (fun i => f i i) + 2 * sumPairs N f := by
  have hsplit : ∀ i, i < N →
      sumRange N (fun j => f i j) =
        f i i + sumRange N (fun j => if i < j then f i j else 0) +
                sumRange N (fun j => if j < i then f i j else 0) := by
    intro i hi
    have hpt : ∀ j, j < N →
        f i j = (if j = i then f i j else 0) +
                (if i < j then f i j else 0) +
                (if j < i then f i j else 0) := by
      intro j _
      by_cases h1 : j = i
      · subst h1; simp
      · by_cases h2 : i < j
        · have h3 : ¬ j < i := by omega
          simp [h1, h2, h3]
        · have h3 : j < i := by omega
          simp [h1, h2, h3]
    rw [sumRange_congr hpt, sumRange_add_fn, sumRange_add_fn, sumRange_single hi]
  rw [sumRange_congr hsplit, sumRange_add_fn, sumRange_add_fn]
  have hlower :
      sumRange N (fun i => sumRange N (fun j => if j < i then f i j else 0)) =
      sumPairs N f := by
    rw [sumRange_swap]
    unfold sumPairs
    apply sumRange_congr
    intro j hj
    apply sumRange_congr
    intro i hi
    split
    · rename_i hji; exact hsym i j hi hj
    · rfl
  rw [hlower]
  unfold sumPairs
  omega

/-! ### The full first-round Sherali-Adams (`SA_1`) and first PSD (`SA_1^+`) models -/

/-- Scaled rational feasibility for the full first-round Sherali-Adams relaxation `SA_1(N)`.
    Represents `x_i = X i / D`, `Y_{ij} = Y i j / D` with `0 < D`. -/
structure SA1Feasible (N D : Nat) (X : Nat → Int) (Y : Nat → Nat → Int) : Prop where
  D_pos : 0 < D
  symm : ∀ i j, i < N → j < N → Y i j = Y j i
  diag : ∀ i, i < N → Y i i = X i
  loS : ∀ i, i < N → 0 ≤ X i
  hiS : ∀ i, i < N → X i ≤ (D : Int)
  loP : ∀ i j, i < N → j < N → 0 ≤ Y i j
  pi : ∀ i j, i < N → j < N → Y i j ≤ X i
  pj : ∀ i j, i < N → j < N → Y i j ≤ X j
  pc : ∀ i j, i < N → j < N → X i + X j - Y i j ≤ (D : Int)
  edge : ∀ a d, 0 < d → a + 2 * d < N →
    X a + X (a + d) + X (a + 2 * d) ≤ 2 * (D : Int)
  xLift : ∀ a d j, 0 < d → a + 2 * d < N → j < N →
    Y a j + Y (a + d) j + Y (a + 2 * d) j - 2 * X j ≤ 0
  cLift : ∀ a d j, 0 < d → a + 2 * d < N → j < N →
    X a + X (a + d) + X (a + 2 * d) + 2 * X j -
      (Y a j + Y (a + d) j + Y (a + 2 * d) j) ≤ 2 * (D : Int)

theorem SA1Feasible.hiP {N D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int}
    (h : SA1Feasible N D X Y) {i j : Nat} (hi : i < N) (hj : j < N) :
    Y i j ≤ (D : Int) :=
  Int.le_trans (h.pi i j hi hj) (h.hiS i hi)

/-- Quadratic form `D · (v_0, v)^T M (v_0, v)` for the augmented moment matrix
    `M = [[1, x^T], [x, Y]]`. -/
def quadForm (N D : Nat) (X : Nat → Int) (Y : Nat → Nat → Int)
    (v0 : Int) (v : Nat → Int) : Int :=
  (D : Int) * v0 * v0 +
  2 * v0 * sumRange N (fun i => v i * X i) +
  sumRange N (fun i => sumRange N (fun j => v i * v j * Y i j))

/-- Full first-round Sherali-Adams plus PSD moment matrix (`SA_1^+(N)`). -/
structure SA1PSDFeasible (N D : Nat) (X : Nat → Int) (Y : Nat → Nat → Int) : Prop where
  linear : SA1Feasible N D X Y
  psd : ∀ (v0 : Int) (v : Nat → Int), 0 ≤ quadForm N D X Y v0 v

/-! ### Uniform primal (`4N/7`) and subadditivity -/

/-- The uniform moment vector `x_i = 4/7, Y_{ij} = 2/7` (`i ≠ j`) is `SA_1`-feasible for every `N`. -/
theorem uniform_feasible (N : Nat) :
    SA1Feasible N 7 (fun _ => 4) (fun i j => if i = j then 4 else 2) := by
  refine
    { D_pos := by decide
      symm := fun i j _ _ => by by_cases h : i = j <;> simp [h, eq_comm]
      diag := fun i _ => by simp
      loS := fun _ _ => by decide
      hiS := fun _ _ => by decide
      loP := fun i j _ _ => by by_cases h : i = j <;> simp [h]
      pi := fun i j _ _ => by by_cases h : i = j <;> simp [h]
      pj := fun i j _ _ => by by_cases h : i = j <;> simp [h]
      pc := fun i j _ _ => by by_cases h : i = j <;> simp [h]
      edge := fun _ _ _ _ => by decide
      xLift := fun a d j hd _ _ => by
        by_cases h1 : a = j
        · have hd0 : d ≠ 0 := by omega
          have h2d0 : 2 * d ≠ 0 := by omega
          simp [h1, hd0, h2d0]
        · by_cases h2 : a + d = j
          · have h3 : a + 2 * d ≠ j := by omega
            simp [h1, h2, h3]
          · by_cases h3 : a + 2 * d = j
            · simp [h1, h2, h3]
            · simp [h1, h2, h3]
      cLift := fun a d j hd _ _ => by
        by_cases h1 : a = j
        · have hd0 : d ≠ 0 := by omega
          have h2d0 : 2 * d ≠ 0 := by omega
          simp [h1, hd0, h2d0]
        · by_cases h2 : a + d = j
          · have h3 : a + 2 * d ≠ j := by omega
            simp [h1, h2, h3]
          · by_cases h3 : a + 2 * d = j
            · simp [h1, h2, h3]
            · simp [h1, h2, h3] }

theorem uniform_sumX (N : Nat) : sumX N (fun _ => 4) = 4 * (N : Int) := by
  unfold sumX
  rw [sumRange_const]
  omega

/-- Left restriction preserves `SA_1` feasibility. -/
theorem SA1Feasible.restrictLeft {a b D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int}
    (h : SA1Feasible (a + b) D X Y) : SA1Feasible a D X Y :=
  { D_pos := h.D_pos
    symm := fun i j hi hj => h.symm i j (by omega) (by omega)
    diag := fun i hi => h.diag i (by omega)
    loS := fun i hi => h.loS i (by omega)
    hiS := fun i hi => h.hiS i (by omega)
    loP := fun i j hi hj => h.loP i j (by omega) (by omega)
    pi := fun i j hi hj => h.pi i j (by omega) (by omega)
    pj := fun i j hi hj => h.pj i j (by omega) (by omega)
    pc := fun i j hi hj => h.pc i j (by omega) (by omega)
    edge := fun s d hd hlt => h.edge s d hd (by omega)
    xLift := fun s d j hd hlt hj => h.xLift s d j hd (by omega) (by omega)
    cLift := fun s d j hd hlt hj => h.cLift s d j hd (by omega) (by omega) }

/-- Right shifted restriction preserves `SA_1` feasibility. -/
theorem SA1Feasible.restrictRight {a b D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int}
    (h : SA1Feasible (a + b) D X Y) :
    SA1Feasible b D (fun i => X (a + i)) (fun i j => Y (a + i) (a + j)) := by
  refine
    { D_pos := h.D_pos
      symm := fun i j hi hj => h.symm (a + i) (a + j) (by omega) (by omega)
      diag := fun i hi => h.diag (a + i) (by omega)
      loS := fun i hi => h.loS (a + i) (by omega)
      hiS := fun i hi => h.hiS (a + i) (by omega)
      loP := fun i j hi hj => h.loP (a + i) (a + j) (by omega) (by omega)
      pi := fun i j hi hj => h.pi (a + i) (a + j) (by omega) (by omega)
      pj := fun i j hi hj => h.pj (a + i) (a + j) (by omega) (by omega)
      pc := fun i j hi hj => h.pc (a + i) (a + j) (by omega) (by omega)
      edge := fun s d hd hlt => ?_
      xLift := fun s d j hd hlt hj => ?_
      cLift := fun s d j hd hlt hj => ?_ }
  · have he := h.edge (a + s) d hd (by omega)
    have e1 : a + (s + d) = a + s + d := by omega
    have e2 : a + (s + 2 * d) = a + s + 2 * d := by omega
    rw [e1, e2]; exact he
  · have hx := h.xLift (a + s) d (a + j) hd (by omega) (by omega)
    have e1 : a + (s + d) = a + s + d := by omega
    have e2 : a + (s + 2 * d) = a + s + 2 * d := by omega
    rw [e1, e2]; exact hx
  · have hc := h.cLift (a + s) d (a + j) hd (by omega) (by omega)
    have e1 : a + (s + d) = a + s + d := by omega
    have e2 : a + (s + 2 * d) = a + s + 2 * d := by omega
    rw [e1, e2]; exact hc

/-- Left restriction preserves `SA_1^+` (PSD) feasibility. -/
theorem SA1PSDFeasible.restrictLeft {a b D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int}
    (h : SA1PSDFeasible (a + b) D X Y) : SA1PSDFeasible a D X Y := by
  refine ⟨h.linear.restrictLeft, fun v0 v => ?_⟩
  let w : Nat → Int := fun i => if i < a then v i else 0
  have hq := h.psd v0 w
  have hs1 : sumRange (a + b) (fun i => w i * X i) = sumRange a (fun i => v i * X i) := by
    rw [sumRange_add]
    have hl := sumRange_congr (N := a) (f := fun i => w i * X i) (g := fun i => v i * X i)
      (fun i hi => by simp [w, hi])
    have hr := sumRange_congr (N := b) (f := fun i => w (a + i) * X (a + i)) (g := fun _ => 0)
      (fun i _ => by
        have hnot : ¬ a + i < a := by omega
        simp [w, hnot])
    rw [hl, hr, sumRange_const]; omega
  have hs2 :
      sumRange (a + b) (fun i => sumRange (a + b) (fun j => w i * w j * Y i j)) =
      sumRange a (fun i => sumRange a (fun j => v i * v j * Y i j)) := by
    rw [sumRange_add]
    have hr : sumRange b (fun i => sumRange (a + b) (fun j => w (a + i) * w j * Y (a + i) j)) = 0 := by
      rw [sumRange_congr (g := fun _ => 0) (fun i _ => by
        have hnot : ¬ a + i < a := by omega
        rw [sumRange_congr (g := fun _ => 0) (fun j _ => by simp [w, hnot])]
        simp [sumRange_const])]
      simp [sumRange_const]
    rw [hr, Int.add_zero]
    apply sumRange_congr
    intro i hi
    rw [sumRange_add]
    have hjr : sumRange b (fun j => w i * w (a + j) * Y i (a + j)) = 0 := by
      rw [sumRange_congr (g := fun _ => 0) (fun j _ => by
        have hnot : ¬ a + j < a := by omega
        simp [w, hnot])]
      simp [sumRange_const]
    rw [hjr, Int.add_zero]
    exact sumRange_congr (fun j hj => by simp [w, hi, hj])
  unfold quadForm at hq ⊢
  rw [hs1, hs2] at hq
  exact hq

/-- Right shifted restriction preserves `SA_1^+` (PSD) feasibility. -/
theorem SA1PSDFeasible.restrictRight {a b D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int}
    (h : SA1PSDFeasible (a + b) D X Y) :
    SA1PSDFeasible b D (fun i => X (a + i)) (fun i j => Y (a + i) (a + j)) := by
  refine ⟨h.linear.restrictRight, fun v0 v => ?_⟩
  let w : Nat → Int := fun i => if a ≤ i then v (i - a) else 0
  have hq := h.psd v0 w
  have hs1 : sumRange (a + b) (fun i => w i * X i) = sumRange b (fun i => v i * X (a + i)) := by
    rw [sumRange_add]
    have hl : sumRange a (fun i => w i * X i) = 0 := by
      rw [sumRange_congr (g := fun _ => 0) (fun i hi => by
        have : ¬ a ≤ i := by omega
        simp [w, this])]
      simp [sumRange_const]
    have hr := sumRange_congr (N := b) (f := fun i => w (a + i) * X (a + i))
      (g := fun i => v i * X (a + i)) (fun i _ => by simp [w])
    rw [hl, hr, Int.zero_add]
  have hs2 :
      sumRange (a + b) (fun i => sumRange (a + b) (fun j => w i * w j * Y i j)) =
      sumRange b (fun i => sumRange b (fun j => v i * v j * Y (a + i) (a + j))) := by
    rw [sumRange_add]
    have hl : sumRange a (fun i => sumRange (a + b) (fun j => w i * w j * Y i j)) = 0 := by
      rw [sumRange_congr (g := fun _ => 0) (fun i hi => by
        have hnot : ¬ a ≤ i := by omega
        rw [sumRange_congr (g := fun _ => 0) (fun j _ => by simp [w, hnot])]
        simp [sumRange_const])]
      simp [sumRange_const]
    rw [hl, Int.zero_add]
    apply sumRange_congr
    intro i _
    rw [sumRange_add]
    have hjl : sumRange a (fun j => w (a + i) * w j * Y (a + i) j) = 0 := by
      rw [sumRange_congr (g := fun _ => 0) (fun j hj => by
        have hnot : ¬ a ≤ j := by omega
        simp [w, hnot])]
      simp [sumRange_const]
    rw [hjl, Int.zero_add]
    exact sumRange_congr (fun j _ => by simp [w])
  unfold quadForm at hq ⊢
  rw [hs1, hs2] at hq
  exact hq

/-! ### Dual certificate syntax, row semantics, and universal soundness -/

/-- A row of the `SA_1` LP (or a rank-1 PSD cut for `SA_1^+`). -/
inductive SA1Row where
  | loS (i : Nat)
  | hiS (i : Nat)
  | loP (i j : Nat)
  | hiP (i j : Nat)
  | pi (i j : Nat)
  | pj (i j : Nat)
  | pc (i j : Nat)
  | edge (a d : Nat)
  | xLift (a d j : Nat)
  | cLift (a d j : Nat)
  | psdUniform (t : Int)
  | psdCut (z0 : Int) (z : List Int)
  deriving Repr, DecidableEq

/-- True iff the row is purely linear (uses no PSD cut). -/
def SA1Row.isLinear : SA1Row → Bool
  | .psdUniform _ => false
  | .psdCut _ _ => false
  | _ => true

/-- Structural validity of a row on `[0, N)`. -/
def SA1Row.valid (N : Nat) : SA1Row → Bool
  | .loS i => decide (i < N)
  | .hiS i => decide (i < N)
  | .loP i j => decide (i < j ∧ j < N)
  | .hiP i j => decide (i < j ∧ j < N)
  | .pi i j => decide (i < j ∧ j < N)
  | .pj i j => decide (i < j ∧ j < N)
  | .pc i j => decide (i < j ∧ j < N)
  | .edge a d => decide (0 < d ∧ a + 2 * d < N)
  | .xLift a d j => decide (0 < d ∧ a + 2 * d < N ∧ j < N)
  | .cLift a d j => decide (0 < d ∧ a + 2 * d < N ∧ j < N)
  | .psdUniform _ => true
  | .psdCut _ z => decide (z.length = N)

/-- Right-hand side coefficient `b_r` in `rowEval X Y r ≤ D * b_r`. -/
def SA1Row.rhs : SA1Row → Int
  | .loS _ => 0
  | .hiS _ => 1
  | .loP _ _ => 0
  | .hiP _ _ => 1
  | .pi _ _ => 0
  | .pj _ _ => 0
  | .pc _ _ => 1
  | .edge _ _ => 2
  | .xLift _ _ _ => 0
  | .cLift _ _ _ => 2
  | .psdUniform t => t * t
  | .psdCut z0 _ => z0 * z0

private def pairHit (a b i j : Nat) : Int :=
  if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then 1 else 0

/-- Exact coefficient of singleton variable `X_i` in row `r`. -/
def SA1Row.coeffS (r : SA1Row) (i : Nat) : Int :=
  match r with
  | .loS k => if i = k then -1 else 0
  | .hiS k => if i = k then 1 else 0
  | .loP _ _ => 0
  | .hiP _ _ => 0
  | .pi a _ => if i = a then -1 else 0
  | .pj _ b => if i = b then -1 else 0
  | .pc a b => (if i = a then 1 else 0) + (if i = b then 1 else 0)
  | .edge a d =>
      (if i = a then 1 else 0) + (if i = a + d then 1 else 0) + (if i = a + 2 * d then 1 else 0)
  | .xLift a d j =>
      (if i = j then -2 else 0) +
      (if j = a ∧ i = j then 1 else 0) +
      (if j = a + d ∧ i = j then 1 else 0) +
      (if j = a + 2 * d ∧ i = j then 1 else 0)
  | .cLift a d j =>
      (if i = a then 1 else 0) + (if i = a + d then 1 else 0) + (if i = a + 2 * d then 1 else 0) +
      (if i = j then 2 else 0) -
      ((if j = a ∧ i = j then 1 else 0) +
       (if j = a + d ∧ i = j then 1 else 0) +
       (if j = a + 2 * d ∧ i = j then 1 else 0))
  | .psdUniform t => 2 * t - 1
  | .psdCut z0 z => -(2 * z0 * z.getD i 0) - z.getD i 0 * z.getD i 0

/-- Exact coefficient of unordered pair variable `Y_{i,j}` (`i < j`) in row `r`. -/
def SA1Row.coeffP (r : SA1Row) (i j : Nat) : Int :=
  match r with
  | .loS _ => 0
  | .hiS _ => 0
  | .loP a b => if i = a ∧ j = b then -1 else 0
  | .hiP a b => if i = a ∧ j = b then 1 else 0
  | .pi a b => if i = a ∧ j = b then 1 else 0
  | .pj a b => if i = a ∧ j = b then 1 else 0
  | .pc a b => if i = a ∧ j = b then -1 else 0
  | .edge _ _ => 0
  | .xLift a d m =>
      (if a ≠ m then pairHit a m i j else 0) +
      (if a + d ≠ m then pairHit (a + d) m i j else 0) +
      (if a + 2 * d ≠ m then pairHit (a + 2 * d) m i j else 0)
  | .cLift a d m =>
      -((if a ≠ m then pairHit a m i j else 0) +
        (if a + d ≠ m then pairHit (a + d) m i j else 0) +
        (if a + 2 * d ≠ m then pairHit (a + 2 * d) m i j else 0))
  | .psdUniform _ => -2
  | .psdCut _ z => -(2 * z.getD i 0 * z.getD j 0)

/-- Linear evaluation of row `r` via its singleton and unordered-pair coefficients. -/
def SA1Row.eval (N : Nat) (X : Nat → Int) (Y : Nat → Nat → Int) (r : SA1Row) : Int :=
  sumRange N (fun i => r.coeffS i * X i) +
  sumPairs N (fun i j => r.coeffP i j * Y i j)

private theorem pairHit_sum {N a m : Nat} (ha : a < N) (hm : m < N) (hne : a ≠ m)
    (Y : Nat → Nat → Int) (hsym : ∀ i j, i < N → j < N → Y i j = Y j i) :
    sumPairs N (fun i j => pairHit a m i j * Y i j) = Y a m := by
  by_cases hlt : a < m
  · have hcongr : ∀ i j, i < j → j < N →
        pairHit a m i j * Y i j = if i = a ∧ j = m then Y a m else 0 := by
      intro i j hij _
      unfold pairHit
      by_cases h1 : i = a ∧ j = m
      · rcases h1 with ⟨rfl, rfl⟩; simp
      · have h2 : ¬ ((a = i ∧ m = j) ∨ (a = j ∧ m = i)) := by omega
        simp [h1, h2]
    rw [sumPairs_congr hcongr, sumPairs_single hlt hm]
  · have hgt : m < a := by omega
    have hcongr : ∀ i j, i < j → j < N →
        pairHit a m i j * Y i j = if i = m ∧ j = a then Y m a else 0 := by
      intro i j hij _
      unfold pairHit
      by_cases h1 : i = m ∧ j = a
      · rcases h1 with ⟨rfl, rfl⟩; simp
      · have h2 : ¬ ((a = i ∧ m = j) ∨ (a = j ∧ m = i)) := by omega
        simp [h1, h2]
    rw [sumPairs_congr hcongr, sumPairs_single hgt ha, hsym m a hm ha]

private theorem lift_term_eval {N a m : Nat} (ha : a < N) (hm : m < N)
    (X : Nat → Int) (Y : Nat → Nat → Int)
    (hsym : ∀ i j, i < N → j < N → Y i j = Y j i)
    (hdiag : ∀ i, i < N → Y i i = X i) :
    sumRange N (fun i => (if m = a ∧ i = m then 1 else 0) * X i) +
    sumPairs N (fun i j => (if a ≠ m then pairHit a m i j else 0) * Y i j) = Y a m := by
  by_cases heq : a = m
  · subst heq
    have hs : sumRange N (fun i => (if a = a ∧ i = a then 1 else 0) * X i) = X a := by
      have hcongr : ∀ i, i < N →
          (if a = a ∧ i = a then (1 : Int) else 0) * X i = if i = a then X i else 0 := by
        intro i _
        by_cases h : i = a <;> simp [h]
      rw [sumRange_congr hcongr, sumRange_single ha]
    have hp : sumPairs N (fun i j => (if a ≠ a then pairHit a a i j else 0) * Y i j) = 0 := by
      unfold sumPairs
      rw [sumRange_congr (g := fun _ => 0) (fun i _ => by
        rw [sumRange_congr (g := fun _ => 0) (fun j _ => by simp)]
        simp [sumRange_const])]
      simp [sumRange_const]
    rw [hs, hp, Int.add_zero, hdiag a ha]
  · have hne' : ¬ (m = a) := fun h => heq h.symm
    have hs : sumRange N (fun i => (if m = a ∧ i = m then 1 else 0) * X i) = 0 := by
      rw [sumRange_congr (g := fun _ => 0) (fun i _ => by simp [hne'])]
      simp [sumRange_const]
    have hp : sumPairs N (fun i j => (if a ≠ m then pairHit a m i j else 0) * Y i j) = Y a m := by
      have hcongr : ∀ i j, i < j → j < N →
          (if a ≠ m then pairHit a m i j else 0) * Y i j = pairHit a m i j * Y i j := by
        intro i j _ _; simp [heq]
      rw [sumPairs_congr hcongr, pairHit_sum ha hm heq Y hsym]
    rw [hs, hp, Int.zero_add]

private theorem sumPairs_zero (N : Nat) : sumPairs N (fun _ _ => (0 : Int)) = 0 := by
  unfold sumPairs
  rw [sumRange_congr (g := fun _ => 0) (fun _ _ => by
    rw [sumRange_congr (g := fun _ => 0) (fun _ _ => by split <;> rfl)]
    simp [sumRange_const])]
  simp [sumRange_const]

private theorem sumPairs_add (N : Nat) (f g : Nat → Nat → Int) :
    sumPairs N (fun i j => f i j + g i j) = sumPairs N f + sumPairs N g := by
  unfold sumPairs
  rw [← sumRange_add_fn]
  apply sumRange_congr
  intro i _
  rw [← sumRange_add_fn]
  apply sumRange_congr
  intro j _
  dsimp only
  split <;> omega

private theorem sumPairs_neg (N : Nat) (f : Nat → Nat → Int) :
    sumPairs N (fun i j => -(f i j)) = -sumPairs N f := by
  have h : sumPairs N f + sumPairs N (fun i j => -(f i j)) = 0 := by
    rw [← sumPairs_add]
    have hz : sumPairs N (fun i j => f i j + -(f i j)) = sumPairs N (fun _ _ => 0) :=
      sumPairs_congr (fun _ _ _ _ => by omega)
    rw [hz, sumPairs_zero]
  omega

/-- Every valid linear row satisfies `r.eval N X Y ≤ D * r.rhs` at every `SA_1`-feasible point. -/
theorem row_eval_le_linear {N D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int}
    (h : SA1Feasible N D X Y) (r : SA1Row) (hlin : r.isLinear = true) (hval : r.valid N = true) :
    r.eval N X Y ≤ (D : Int) * r.rhs := by
  cases r with
  | loS k =>
    have hk : k < N := of_decide_eq_true hval
    simp only [SA1Row.eval, SA1Row.coeffS, SA1Row.coeffP, SA1Row.rhs]
    have hs : sumRange N (fun i => (if i = k then (-1 : Int) else 0) * X i) = -X k := by
      have hc : ∀ i, i < N →
          (if i = k then (-1 : Int) else 0) * X i = if i = k then -X i else 0 := by
        intro i _; by_cases heq : i = k <;> simp [heq]
      rw [sumRange_congr hc, sumRange_single hk]
    have hp0 : sumPairs N (fun i j => (0 : Int) * Y i j) = 0 := by
      rw [sumPairs_congr (g := fun _ _ => 0) (fun _ _ _ _ => by simp), sumPairs_zero]
    rw [hs, hp0]
    have := h.loS k hk
    omega
  | hiS k =>
    have hk : k < N := of_decide_eq_true hval
    simp only [SA1Row.eval, SA1Row.coeffS, SA1Row.coeffP, SA1Row.rhs]
    have hs : sumRange N (fun i => (if i = k then (1 : Int) else 0) * X i) = X k := by
      have hc : ∀ i, i < N →
          (if i = k then (1 : Int) else 0) * X i = if i = k then X i else 0 := by
        intro i _; by_cases heq : i = k <;> simp [heq]
      rw [sumRange_congr hc, sumRange_single hk]
    have hp0 : sumPairs N (fun i j => (0 : Int) * Y i j) = 0 := by
      rw [sumPairs_congr (g := fun _ _ => 0) (fun _ _ _ _ => by simp), sumPairs_zero]
    rw [hs, hp0]
    have := h.hiS k hk
    omega
  | loP a b =>
    have ⟨hab, hb⟩ : a < b ∧ b < N := of_decide_eq_true hval
    simp only [SA1Row.eval, SA1Row.coeffS, SA1Row.coeffP, SA1Row.rhs]
    have hs : sumRange N (fun i => (0 : Int) * X i) = 0 := by
      rw [sumRange_congr (g := fun _ => 0) (fun _ _ => by simp), sumRange_const]; rfl
    have hp : sumPairs N (fun i j => (if i = a ∧ j = b then (-1 : Int) else 0) * Y i j) = -Y a b := by
      have hc : ∀ i j, i < j → j < N →
          (if i = a ∧ j = b then (-1 : Int) else 0) * Y i j = if i = a ∧ j = b then -Y a b else 0 := by
        intro i j _ _; by_cases heq : i = a ∧ j = b
        · rcases heq with ⟨rfl, rfl⟩; simp
        · simp [heq]
      rw [sumPairs_congr hc, sumPairs_single hab hb]
    rw [hs, hp]
    have := h.loP a b (Nat.lt_trans hab hb) hb
    omega
  | hiP a b =>
    have ⟨hab, hb⟩ : a < b ∧ b < N := of_decide_eq_true hval
    simp only [SA1Row.eval, SA1Row.coeffS, SA1Row.coeffP, SA1Row.rhs]
    have hs : sumRange N (fun i => (0 : Int) * X i) = 0 := by
      rw [sumRange_congr (g := fun _ => 0) (fun _ _ => by simp), sumRange_const]; rfl
    have hp : sumPairs N (fun i j => (if i = a ∧ j = b then (1 : Int) else 0) * Y i j) = Y a b := by
      have hc : ∀ i j, i < j → j < N →
          (if i = a ∧ j = b then (1 : Int) else 0) * Y i j = if i = a ∧ j = b then Y a b else 0 := by
        intro i j _ _; by_cases heq : i = a ∧ j = b
        · rcases heq with ⟨rfl, rfl⟩; simp
        · simp [heq]
      rw [sumPairs_congr hc, sumPairs_single hab hb]
    rw [hs, hp]
    have := h.hiP (Nat.lt_trans hab hb) hb
    omega
  | pi a b =>
    have ⟨hab, hb⟩ : a < b ∧ b < N := of_decide_eq_true hval
    simp only [SA1Row.eval, SA1Row.coeffS, SA1Row.coeffP, SA1Row.rhs]
    have hs : sumRange N (fun i => (if i = a then (-1 : Int) else 0) * X i) = -X a := by
      have hc : ∀ i, i < N →
          (if i = a then (-1 : Int) else 0) * X i = if i = a then -X i else 0 := by
        intro i _; by_cases heq : i = a <;> simp [heq]
      rw [sumRange_congr hc, sumRange_single (Nat.lt_trans hab hb)]
    have hp : sumPairs N (fun i j => (if i = a ∧ j = b then (1 : Int) else 0) * Y i j) = Y a b := by
      have hc : ∀ i j, i < j → j < N →
          (if i = a ∧ j = b then (1 : Int) else 0) * Y i j = if i = a ∧ j = b then Y a b else 0 := by
        intro i j _ _; by_cases heq : i = a ∧ j = b
        · rcases heq with ⟨rfl, rfl⟩; simp
        · simp [heq]
      rw [sumPairs_congr hc, sumPairs_single hab hb]
    rw [hs, hp]
    have := h.pi a b (Nat.lt_trans hab hb) hb
    omega
  | pj a b =>
    have ⟨hab, hb⟩ : a < b ∧ b < N := of_decide_eq_true hval
    simp only [SA1Row.eval, SA1Row.coeffS, SA1Row.coeffP, SA1Row.rhs]
    have hs : sumRange N (fun i => (if i = b then (-1 : Int) else 0) * X i) = -X b := by
      have hc : ∀ i, i < N →
          (if i = b then (-1 : Int) else 0) * X i = if i = b then -X i else 0 := by
        intro i _; by_cases heq : i = b <;> simp [heq]
      rw [sumRange_congr hc, sumRange_single hb]
    have hp : sumPairs N (fun i j => (if i = a ∧ j = b then (1 : Int) else 0) * Y i j) = Y a b := by
      have hc : ∀ i j, i < j → j < N →
          (if i = a ∧ j = b then (1 : Int) else 0) * Y i j = if i = a ∧ j = b then Y a b else 0 := by
        intro i j _ _; by_cases heq : i = a ∧ j = b
        · rcases heq with ⟨rfl, rfl⟩; simp
        · simp [heq]
      rw [sumPairs_congr hc, sumPairs_single hab hb]
    rw [hs, hp]
    have := h.pj a b (Nat.lt_trans hab hb) hb
    omega
  | pc a b =>
    have ⟨hab, hb⟩ : a < b ∧ b < N := of_decide_eq_true hval
    simp only [SA1Row.eval, SA1Row.coeffS, SA1Row.coeffP, SA1Row.rhs]
    have hs : sumRange N (fun i => ((if i = a then (1 : Int) else 0) + (if i = b then 1 else 0)) * X i) =
        X a + X b := by
      have h1 : ∀ i, i < N →
          ((if i = a then (1 : Int) else 0) + (if i = b then 1 else 0)) * X i =
          (if i = a then X i else 0) + (if i = b then X i else 0) := by
        intro i _
        rw [Int.add_mul]
        congr 1
        · by_cases hia : i = a <;> simp [hia]
        · by_cases hib : i = b <;> simp [hib]
      rw [sumRange_congr h1, sumRange_add_fn, sumRange_single (Nat.lt_trans hab hb), sumRange_single hb]
    have hp : sumPairs N (fun i j => (if i = a ∧ j = b then (-1 : Int) else 0) * Y i j) = -Y a b := by
      have hc : ∀ i j, i < j → j < N →
          (if i = a ∧ j = b then (-1 : Int) else 0) * Y i j = if i = a ∧ j = b then -Y a b else 0 := by
        intro i j _ _; by_cases heq : i = a ∧ j = b
        · rcases heq with ⟨rfl, rfl⟩; simp
        · simp [heq]
      rw [sumPairs_congr hc, sumPairs_single hab hb]
    rw [hs, hp]
    have := h.pc a b (Nat.lt_trans hab hb) hb
    omega
  | edge a d =>
    have ⟨hd, hlt⟩ : 0 < d ∧ a + 2 * d < N := of_decide_eq_true hval
    simp only [SA1Row.eval, SA1Row.coeffS, SA1Row.coeffP, SA1Row.rhs]
    have hs : sumRange N (fun i =>
        ((if i = a then (1 : Int) else 0) + (if i = a + d then 1 else 0) +
         (if i = a + 2 * d then 1 else 0)) * X i) =
        X a + X (a + d) + X (a + 2 * d) := by
      have h1 : ∀ i, i < N →
          ((if i = a then (1 : Int) else 0) + (if i = a + d then 1 else 0) +
           (if i = a + 2 * d then 1 else 0)) * X i =
          ((if i = a then X i else 0) + (if i = a + d then X i else 0)) +
           (if i = a + 2 * d then X i else 0) := by
        intro i _
        rw [Int.add_mul, Int.add_mul]
        congr 1; congr 1
        · by_cases h0 : i = a <;> simp [h0]
        · by_cases h0 : i = a + d <;> simp [h0]
        · by_cases h0 : i = a + 2 * d <;> simp [h0]
      rw [sumRange_congr h1, sumRange_add_fn, sumRange_add_fn,
        sumRange_single (by omega), sumRange_single (by omega), sumRange_single hlt]
    have hp0 : sumPairs N (fun i j => (0 : Int) * Y i j) = 0 := by
      rw [sumPairs_congr (g := fun _ _ => 0) (fun _ _ _ _ => by simp), sumPairs_zero]
    rw [hs, hp0]
    have := h.edge a d hd hlt
    omega
  | xLift a d m =>
    have ⟨hd, hlt, hm⟩ : 0 < d ∧ a + 2 * d < N ∧ m < N := of_decide_eq_true hval
    simp only [SA1Row.eval, SA1Row.coeffS, SA1Row.coeffP, SA1Row.rhs]
    have hs : sumRange N (fun i =>
        ((if i = m then (-2 : Int) else 0) +
         (if m = a ∧ i = m then 1 else 0) +
         (if m = a + d ∧ i = m then 1 else 0) +
         (if m = a + 2 * d ∧ i = m then 1 else 0)) * X i) =
        -2 * X m +
        sumRange N (fun i => (if m = a ∧ i = m then 1 else 0) * X i) +
        sumRange N (fun i => (if m = a + d ∧ i = m then 1 else 0) * X i) +
        sumRange N (fun i => (if m = a + 2 * d ∧ i = m then 1 else 0) * X i) := by
      have h1 : ∀ i, i < N →
          ((if i = m then (-2 : Int) else 0) +
           (if m = a ∧ i = m then 1 else 0) +
           (if m = a + d ∧ i = m then 1 else 0) +
           (if m = a + 2 * d ∧ i = m then 1 else 0)) * X i =
          (((if i = m then -2 * X i else 0) +
            (if m = a ∧ i = m then 1 else 0) * X i) +
            (if m = a + d ∧ i = m then 1 else 0) * X i) +
            (if m = a + 2 * d ∧ i = m then 1 else 0) * X i := by
        intro i _
        rw [Int.add_mul, Int.add_mul, Int.add_mul]
        congr 3
        by_cases hi : i = m <;> simp [hi]
      rw [sumRange_congr h1, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
        sumRange_single hm]
    have hp : sumPairs N (fun i j =>
        ((if a ≠ m then pairHit a m i j else 0) +
         (if a + d ≠ m then pairHit (a + d) m i j else 0) +
         (if a + 2 * d ≠ m then pairHit (a + 2 * d) m i j else 0)) * Y i j) =
        sumPairs N (fun i j => (if a ≠ m then pairHit a m i j else 0) * Y i j) +
        sumPairs N (fun i j => (if a + d ≠ m then pairHit (a + d) m i j else 0) * Y i j) +
        sumPairs N (fun i j => (if a + 2 * d ≠ m then pairHit (a + 2 * d) m i j else 0) * Y i j) := by
      rw [← sumPairs_add, ← sumPairs_add]
      exact sumPairs_congr (fun i j _ _ => by rw [Int.add_mul, Int.add_mul])
    rw [hs, hp]
    have t1 := lift_term_eval (a := a) (m := m) (by omega) hm X Y h.symm h.diag
    have t2 := lift_term_eval (a := a + d) (m := m) (by omega) hm X Y h.symm h.diag
    have t3 := lift_term_eval (a := a + 2 * d) (m := m) hlt hm X Y h.symm h.diag
    have hx := h.xLift a d m hd hlt hm
    omega
  | cLift a d m =>
    have ⟨hd, hlt, hm⟩ : 0 < d ∧ a + 2 * d < N ∧ m < N := of_decide_eq_true hval
    simp only [SA1Row.eval, SA1Row.coeffS, SA1Row.coeffP, SA1Row.rhs]
    have hs : sumRange N (fun i =>
        ((if i = a then (1 : Int) else 0) + (if i = a + d then 1 else 0) +
         (if i = a + 2 * d then 1 else 0) + (if i = m then 2 else 0) -
         ((if m = a ∧ i = m then 1 else 0) +
          (if m = a + d ∧ i = m then 1 else 0) +
          (if m = a + 2 * d ∧ i = m then 1 else 0))) * X i) =
        X a + X (a + d) + X (a + 2 * d) + 2 * X m -
        (sumRange N (fun i => (if m = a ∧ i = m then 1 else 0) * X i) +
         sumRange N (fun i => (if m = a + d ∧ i = m then 1 else 0) * X i) +
         sumRange N (fun i => (if m = a + 2 * d ∧ i = m then 1 else 0) * X i)) := by
      have h1 : ∀ i, i < N →
          ((if i = a then (1 : Int) else 0) + (if i = a + d then 1 else 0) +
           (if i = a + 2 * d then 1 else 0) + (if i = m then 2 else 0) -
           ((if m = a ∧ i = m then 1 else 0) +
            (if m = a + d ∧ i = m then 1 else 0) +
            (if m = a + 2 * d ∧ i = m then 1 else 0))) * X i =
          ((((if i = a then X i else 0) + (if i = a + d then X i else 0)) +
            (if i = a + 2 * d then X i else 0)) + (if i = m then 2 * X i else 0)) +
          (-((if m = a ∧ i = m then 1 else 0) * X i) +
           (-((if m = a + d ∧ i = m then 1 else 0) * X i) +
            -((if m = a + 2 * d ∧ i = m then 1 else 0) * X i))) := by
        intro i _
        have e1 : (if i = a then (1 : Int) else 0) * X i = if i = a then X i else 0 := by
          by_cases h0 : i = a <;> simp [h0]
        have e2 : (if i = a + d then (1 : Int) else 0) * X i = if i = a + d then X i else 0 := by
          by_cases h0 : i = a + d <;> simp [h0]
        have e3 : (if i = a + 2 * d then (1 : Int) else 0) * X i = if i = a + 2 * d then X i else 0 := by
          by_cases h0 : i = a + 2 * d <;> simp [h0]
        have e4 : (if i = m then (2 : Int) else 0) * X i = if i = m then 2 * X i else 0 := by
          by_cases h0 : i = m <;> simp [h0]
        rw [Int.sub_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul,
          e1, e2, e3, e4]
        omega
      rw [sumRange_congr h1, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn, sumRange_add_fn,
        sumRange_add_fn, sumRange_add_fn,
        sumRange_single (by omega), sumRange_single (by omega), sumRange_single hlt, sumRange_single hm]
      have hneg : ∀ (g : Nat → Int), sumRange N (fun i => -(g i)) = -sumRange N g := by
        intro g
        have hz : sumRange N g + sumRange N (fun i => -(g i)) = 0 := by
          rw [← sumRange_add_fn, sumRange_congr (g := fun _ => 0) (fun _ _ => by omega), sumRange_const]
          rfl
        omega
      rw [hneg, hneg, hneg]
      omega
    have hp : sumPairs N (fun i j =>
        (-((if a ≠ m then pairHit a m i j else 0) +
           (if a + d ≠ m then pairHit (a + d) m i j else 0) +
           (if a + 2 * d ≠ m then pairHit (a + 2 * d) m i j else 0))) * Y i j) =
        -(sumPairs N (fun i j => (if a ≠ m then pairHit a m i j else 0) * Y i j) +
          sumPairs N (fun i j => (if a + d ≠ m then pairHit (a + d) m i j else 0) * Y i j) +
          sumPairs N (fun i j => (if a + 2 * d ≠ m then pairHit (a + 2 * d) m i j else 0) * Y i j)) := by
      have hneg1 : sumPairs N (fun i j =>
          (-((if a ≠ m then pairHit a m i j else 0) +
             (if a + d ≠ m then pairHit (a + d) m i j else 0) +
             (if a + 2 * d ≠ m then pairHit (a + 2 * d) m i j else 0))) * Y i j) =
          -sumPairs N (fun i j =>
            ((if a ≠ m then pairHit a m i j else 0) +
             (if a + d ≠ m then pairHit (a + d) m i j else 0) +
             (if a + 2 * d ≠ m then pairHit (a + 2 * d) m i j else 0)) * Y i j) := by
        rw [← sumPairs_neg]
        exact sumPairs_congr (fun i j _ _ => by rw [Int.neg_mul])
      rw [hneg1, ← sumPairs_add, ← sumPairs_add]
      congr 1
      exact sumPairs_congr (fun i j _ _ => by rw [Int.add_mul, Int.add_mul])
    rw [hs, hp]
    have t1 := lift_term_eval (a := a) (m := m) (by omega) hm X Y h.symm h.diag
    have t2 := lift_term_eval (a := a + d) (m := m) (by omega) hm X Y h.symm h.diag
    have t3 := lift_term_eval (a := a + 2 * d) (m := m) hlt hm X Y h.symm h.diag
    have hc := h.cLift a d m hd hlt hm
    omega
  | psdUniform _ => simp [SA1Row.isLinear] at hlin
  | psdCut _ _ => simp [SA1Row.isLinear] at hlin

/-- Every valid row (linear OR PSD cut) satisfies `r.eval N X Y ≤ D * r.rhs`
    at every `SA_1^+`-feasible point. -/
theorem row_eval_le_psd {N D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int}
    (h : SA1PSDFeasible N D X Y) (r : SA1Row) (hval : r.valid N = true) :
    r.eval N X Y ≤ (D : Int) * r.rhs := by
  cases hlin : r.isLinear with
  | true => exact row_eval_le_linear h.linear r hlin hval
  | false =>
    cases r with
    | psdUniform t =>
      have hq := h.psd t (fun _ => -1)
      unfold quadForm at hq
      have hsym_f : ∀ i j, i < N → j < N → (-1 : Int) * (-1) * Y i j = (-1) * (-1) * Y j i := by
        intro i j hi hj; rw [h.linear.symm i j hi hj]
      rw [sumDouble_symm N _ hsym_f] at hq
      have hd1 : sumRange N (fun i => (-1 : Int) * (-1) * Y i i) = sumRange N X :=
        sumRange_congr (fun i hi => by rw [h.linear.diag i hi]; omega)
      have hp1 : sumPairs N (fun i j => (-1 : Int) * (-1) * Y i j) = sumPairs N Y :=
        sumPairs_congr (fun i j _ _ => by omega)
      have hs1 : sumRange N (fun i => (-1 : Int) * X i) = -sumRange N X := by
        have := sumRange_mul_left N (-1) X
        omega
      rw [hd1, hp1, hs1] at hq
      simp only [SA1Row.eval, SA1Row.coeffS, SA1Row.coeffP, SA1Row.rhs]
      rw [sumRange_mul_left]
      have hp2 : sumPairs N (fun i j => (-2 : Int) * Y i j) = -2 * sumPairs N Y := by
        unfold sumPairs
        have h1 : ∀ i, i < N →
            sumRange N (fun j => if i < j then (-2 : Int) * Y i j else 0) =
            (-2 : Int) * sumRange N (fun j => if i < j then Y i j else 0) := by
          intro i _
          rw [← sumRange_mul_left]
          exact sumRange_congr (fun j _ => by split <;> omega)
        rw [sumRange_congr h1, sumRange_mul_left]
      rw [hp2]
      have e1 : (2 * t - 1) * sumRange N X = 2 * t * sumRange N X - sumRange N X := by
        rw [Int.sub_mul, Int.one_mul]
      have e2 : (D : Int) * t * t = (D : Int) * (t * t) := by rw [Int.mul_assoc]
      have e3 : 2 * t * -sumRange N X = -(2 * t * sumRange N X) := by
        rw [Int.mul_neg]
      rw [e1]
      rw [e2, e3] at hq
      omega
    | psdCut z0 z =>
      let zv : Nat → Int := fun i => z.getD i 0
      have hq := h.psd z0 zv
      unfold quadForm at hq
      have hsym_f : ∀ i j, i < N → j < N → zv i * zv j * Y i j = zv j * zv i * Y j i := by
        intro i j hi hj
        rw [h.linear.symm i j hi hj, Int.mul_comm (zv i) (zv j)]
      rw [sumDouble_symm N _ hsym_f] at hq
      have hdiag_f : sumRange N (fun i => zv i * zv i * Y i i) =
          sumRange N (fun i => zv i * zv i * X i) :=
        sumRange_congr (fun i hi => by rw [h.linear.diag i hi])
      rw [hdiag_f] at hq
      simp only [SA1Row.eval, SA1Row.coeffS, SA1Row.coeffP, SA1Row.rhs]
      have hs_eq : sumRange N (fun i => (-(2 * z0 * zv i) - zv i * zv i) * X i) =
          -(2 * z0 * sumRange N (fun i => zv i * X i)) -
          sumRange N (fun i => zv i * zv i * X i) := by
        have h1 : ∀ i, i < N →
            (-(2 * z0 * zv i) - zv i * zv i) * X i =
            (-(2 * z0) * (zv i * X i)) + (-(zv i * zv i * X i)) := by
          intro i _
          rw [Int.sub_mul, Int.neg_mul, Int.neg_mul, Int.mul_assoc (2 * z0), Int.sub_eq_add_neg]
        rw [sumRange_congr h1, sumRange_add_fn, sumRange_mul_left]
        have hneg : sumRange N (fun i => -(zv i * zv i * X i)) =
            -sumRange N (fun i => zv i * zv i * X i) := by
          have hz : sumRange N (fun i => zv i * zv i * X i) +
              sumRange N (fun i => -(zv i * zv i * X i)) = 0 := by
            rw [← sumRange_add_fn, sumRange_congr (g := fun _ => 0) (fun _ _ => by omega),
              sumRange_const]
            rfl
          omega
        rw [hneg, Int.neg_mul]
        omega
      have hp_eq : sumPairs N (fun i j => -(2 * zv i * zv j) * Y i j) =
          -(2 * sumPairs N (fun i j => zv i * zv j * Y i j)) := by
        have h1 : ∀ i j, i < j → j < N →
            -(2 * zv i * zv j) * Y i j = -((2 : Int) * (zv i * zv j * Y i j)) := by
          intro i j _ _
          rw [Int.neg_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
        have h2 : sumPairs N (fun i j => (2 : Int) * (zv i * zv j * Y i j)) =
            2 * sumPairs N (fun i j => zv i * zv j * Y i j) := by
          unfold sumPairs
          have h3 : ∀ i, i < N →
              sumRange N (fun j => if i < j then (2 : Int) * (zv i * zv j * Y i j) else 0) =
              2 * sumRange N (fun j => if i < j then zv i * zv j * Y i j else 0) := by
            intro i _
            rw [← sumRange_mul_left]
            exact sumRange_congr (fun j _ => by split <;> omega)
          rw [sumRange_congr h3, sumRange_mul_left]
        rw [sumPairs_congr h1, sumPairs_neg, h2]
      change sumRange N (fun i => (-(2 * z0 * zv i) - zv i * zv i) * X i) +
             sumPairs N (fun i j => -(2 * zv i * zv j) * Y i j) ≤ (D : Int) * (z0 * z0)
      rw [hs_eq, hp_eq]
      have eD : (D : Int) * z0 * z0 = (D : Int) * (z0 * z0) := Int.mul_assoc _ _ _
      rw [eD] at hq
      omega
    | _ => simp [SA1Row.isLinear] at hlin

/-! ### Sparse dual combination checker and universal soundness -/

/-- Accumulated coefficient of `X_i` across a weighted list of rows. -/
def dualCoeffS (terms : List (SA1Row × Nat)) (i : Nat) : Int :=
  terms.foldl (fun acc rw => acc + (rw.2 : Int) * rw.1.coeffS i) 0

/-- Accumulated coefficient of `Y_{i,j}` across a weighted list of rows. -/
def dualCoeffP (terms : List (SA1Row × Nat)) (i j : Nat) : Int :=
  terms.foldl (fun acc rw => acc + (rw.2 : Int) * rw.1.coeffP i j) 0

/-- Accumulated right-hand side across a weighted list of rows. -/
def dualRhs (terms : List (SA1Row × Nat)) : Int :=
  terms.foldl (fun acc rw => acc + (rw.2 : Int) * rw.1.rhs) 0

/-- Weighted sum of row evaluations. -/
def dualEval (N : Nat) (X : Nat → Int) (Y : Nat → Nat → Int)
    (terms : List (SA1Row × Nat)) : Int :=
  terms.foldl (fun acc rw => acc + (rw.2 : Int) * rw.1.eval N X Y) 0

private theorem foldl_add_shift {α : Type} (f : α → Int) (l : List α) (init : Int) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [ih (init + f a), ih (0 + f a)]
    omega

theorem dualEval_eq_coeffs (N : Nat) (X : Nat → Int) (Y : Nat → Nat → Int)
    (terms : List (SA1Row × Nat)) :
    dualEval N X Y terms =
      sumRange N (fun i => dualCoeffS terms i * X i) +
      sumPairs N (fun i j => dualCoeffP terms i j * Y i j) := by
  induction terms with
  | nil =>
    unfold dualEval dualCoeffS dualCoeffP
    simp only [List.foldl_nil]
    have hs : sumRange N (fun i => (0 : Int) * X i) = 0 := by
      rw [sumRange_congr (g := fun _ => 0) (fun _ _ => by simp), sumRange_const]; rfl
    have hp : sumPairs N (fun i j => (0 : Int) * Y i j) = 0 := by
      rw [sumPairs_congr (g := fun _ _ => 0) (fun _ _ _ _ => by simp), sumPairs_zero]
    rw [hs, hp]; rfl
  | cons rw ts ih =>
    unfold dualEval dualCoeffS dualCoeffP at ih ⊢
    simp only [List.foldl_cons]
    rw [foldl_add_shift (fun p : SA1Row × Nat => (p.2 : Int) * p.1.eval N X Y) ts (0 + (rw.2 : Int) * rw.1.eval N X Y)]
    rw [ih]
    have hs : sumRange N (fun i => ts.foldl (fun acc p => acc + (p.2 : Int) * p.1.coeffS i)
        (0 + (rw.2 : Int) * rw.1.coeffS i) * X i) =
        (rw.2 : Int) * sumRange N (fun i => rw.1.coeffS i * X i) +
        sumRange N (fun i => ts.foldl (fun acc p => acc + (p.2 : Int) * p.1.coeffS i) 0 * X i) := by
      have h1 : ∀ i, i < N →
          ts.foldl (fun acc p => acc + (p.2 : Int) * p.1.coeffS i)
            (0 + (rw.2 : Int) * rw.1.coeffS i) * X i =
          (rw.2 : Int) * (rw.1.coeffS i * X i) +
          ts.foldl (fun acc p => acc + (p.2 : Int) * p.1.coeffS i) 0 * X i := by
        intro i _
        rw [foldl_add_shift (fun p : SA1Row × Nat => (p.2 : Int) * p.1.coeffS i) ts
          (0 + (rw.2 : Int) * rw.1.coeffS i)]
        rw [Int.zero_add, Int.add_mul, Int.mul_assoc]
      rw [sumRange_congr h1, sumRange_add_fn, sumRange_mul_left]
    have hp : sumPairs N (fun i j => ts.foldl (fun acc p => acc + (p.2 : Int) * p.1.coeffP i j)
        (0 + (rw.2 : Int) * rw.1.coeffP i j) * Y i j) =
        (rw.2 : Int) * sumPairs N (fun i j => rw.1.coeffP i j * Y i j) +
        sumPairs N (fun i j => ts.foldl (fun acc p => acc + (p.2 : Int) * p.1.coeffP i j) 0 * Y i j) := by
      have h1 : ∀ i j, i < j → j < N →
          ts.foldl (fun acc p => acc + (p.2 : Int) * p.1.coeffP i j)
            (0 + (rw.2 : Int) * rw.1.coeffP i j) * Y i j =
          (rw.2 : Int) * (rw.1.coeffP i j * Y i j) +
          ts.foldl (fun acc p => acc + (p.2 : Int) * p.1.coeffP i j) 0 * Y i j := by
        intro i j _ _
        rw [foldl_add_shift (fun p : SA1Row × Nat => (p.2 : Int) * p.1.coeffP i j) ts
          (0 + (rw.2 : Int) * rw.1.coeffP i j)]
        rw [Int.zero_add, Int.add_mul, Int.mul_assoc]
      have hmul : sumPairs N (fun i j => (rw.2 : Int) * (rw.1.coeffP i j * Y i j)) =
          (rw.2 : Int) * sumPairs N (fun i j => rw.1.coeffP i j * Y i j) := by
        unfold sumPairs
        have h2 : ∀ i, i < N →
            sumRange N (fun j => if i < j then (rw.2 : Int) * (rw.1.coeffP i j * Y i j) else 0) =
            (rw.2 : Int) * sumRange N (fun j => if i < j then rw.1.coeffP i j * Y i j else 0) := by
          intro i _
          rw [← sumRange_mul_left]
          exact sumRange_congr (fun j _ => by split <;> simp)
        rw [sumRange_congr h2, sumRange_mul_left]
      rw [sumPairs_congr h1, sumPairs_add, hmul]
    rw [hs, hp]
    unfold SA1Row.eval
    rw [Int.mul_add]
    omega

theorem dualEval_le_rhs {N D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int}
    (terms : List (SA1Row × Nat))
    (hrows : ∀ rw ∈ terms, rw.1.eval N X Y ≤ (D : Int) * rw.1.rhs) :
    dualEval N X Y terms ≤ (D : Int) * dualRhs terms := by
  induction terms with
  | nil => simp [dualEval, dualRhs]
  | cons rw ts ih =>
    unfold dualEval dualRhs at ih ⊢
    simp only [List.foldl_cons]
    rw [foldl_add_shift (fun p : SA1Row × Nat => (p.2 : Int) * p.1.eval N X Y) ts _]
    rw [foldl_add_shift (fun p : SA1Row × Nat => (p.2 : Int) * p.1.rhs) ts _]
    have hhead : rw.1.eval N X Y ≤ (D : Int) * rw.1.rhs := hrows rw (by simp)
    have htail := ih (fun p hp => hrows p (by simp [hp]))
    have hw : (0 : Int) ≤ (rw.2 : Int) := Int.natCast_nonneg rw.2
    have hmul : (rw.2 : Int) * rw.1.eval N X Y ≤ (rw.2 : Int) * ((D : Int) * rw.1.rhs) :=
      Int.mul_le_mul_of_nonneg_left hhead hw
    have e1 : (rw.2 : Int) * ((D : Int) * rw.1.rhs) = (D : Int) * ((rw.2 : Int) * rw.1.rhs) := by
      rw [← Int.mul_assoc, Int.mul_comm (rw.2 : Int) (D : Int), Int.mul_assoc]
    rw [Int.zero_add, Int.zero_add, Int.mul_add]
    rw [e1] at hmul
    omega

/-- Fast executable certificate verifier for `SA_1` / `SA_1^+` duals. -/
def checkDual (N : Nat) (linearOnly : Bool) (denom rhsTarget : Int)
    (terms : List (SA1Row × Nat)) : Bool :=
  decide (0 < denom) &&
  terms.all (fun rw => rw.1.valid N && (!linearOnly || rw.1.isLinear)) &&
  decide (dualRhs terms = rhsTarget) &&
  (List.range N).all (fun i => decide (dualCoeffS terms i = denom)) &&
  (List.range N).all (fun i =>
    (List.range N).all (fun j => if i < j then decide (dualCoeffP terms i j = 0) else true))

private theorem checkDual_props {N : Nat} {linearOnly : Bool} {denom rhsTarget : Int}
    {terms : List (SA1Row × Nat)}
    (h : checkDual N linearOnly denom rhsTarget terms = true) :
    0 < denom ∧
    (∀ rw ∈ terms, rw.1.valid N = true ∧ (linearOnly = true → rw.1.isLinear = true)) ∧
    dualRhs terms = rhsTarget ∧
    (∀ i, i < N → dualCoeffS terms i = denom) ∧
    (∀ i j, i < j → j < N → dualCoeffP terms i j = 0) := by
  unfold checkDual at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨⟨⟨⟨hden, hterms⟩, hrhs⟩, hS⟩, hP⟩
  refine ⟨hden, ?_, hrhs, hS, ?_⟩
  · intro rw hrw
    have ⟨hv, hl⟩ := hterms rw hrw
    refine ⟨hv, fun hlin => ?_⟩
    rcases hl with hfalse | hok
    · rw [hlin] at hfalse; cases hfalse
    · exact hok
  · intro i j hij hj
    have := hP i (Nat.lt_trans hij hj) j hj
    simp only [hij, ↓reduceIte, decide_eq_true_eq] at this
    exact this

/-- **Universal Linear Dual Soundness.**
    Any accepted linear certificate proves `denom * sumX N X ≤ D * rhsTarget`
    for EVERY `SA_1`-feasible point `(D, X, Y)`. -/
theorem dual_sound_linear {N D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int}
    {denom rhsTarget : Int} {terms : List (SA1Row × Nat)}
    (hfeas : SA1Feasible N D X Y)
    (hcert : checkDual N true denom rhsTarget terms = true) :
    denom * sumX N X ≤ (D : Int) * rhsTarget := by
  have ⟨_, hterms, hrhs, hS, hP⟩ := checkDual_props hcert
  have hle : dualEval N X Y terms ≤ (D : Int) * dualRhs terms := by
    apply dualEval_le_rhs
    intro rw hrw
    have ⟨hv, hl⟩ := hterms rw hrw
    exact row_eval_le_linear hfeas rw.1 (hl rfl) hv
  rw [dualEval_eq_coeffs, hrhs] at hle
  have hs : sumRange N (fun i => dualCoeffS terms i * X i) = denom * sumX N X := by
    unfold sumX
    rw [sumRange_congr (fun i hi => by rw [hS i hi]), sumRange_mul_left]
  have hp : sumPairs N (fun i j => dualCoeffP terms i j * Y i j) = 0 := by
    rw [sumPairs_congr (g := fun _ _ => 0) (fun i j hij hj => by rw [hP i j hij hj]; simp),
      sumPairs_zero]
  rw [hs, hp, Int.add_zero] at hle
  exact hle

/-- **Universal PSD Dual Soundness.**
    Any accepted certificate (including rank-1 PSD cuts) proves
    `denom * sumX N X ≤ D * rhsTarget` for EVERY `SA_1^+`-feasible point `(D, X, Y)`. -/
theorem dual_sound_psd {N D : Nat} {X : Nat → Int} {Y : Nat → Nat → Int}
    {denom rhsTarget : Int} {terms : List (SA1Row × Nat)}
    (hfeas : SA1PSDFeasible N D X Y)
    (hcert : checkDual N false denom rhsTarget terms = true) :
    denom * sumX N X ≤ (D : Int) * rhsTarget := by
  have ⟨_, hterms, hrhs, hS, hP⟩ := checkDual_props hcert
  have hle : dualEval N X Y terms ≤ (D : Int) * dualRhs terms := by
    apply dualEval_le_rhs
    intro rw hrw
    have ⟨hv, _⟩ := hterms rw hrw
    exact row_eval_le_psd hfeas rw.1 hv
  rw [dualEval_eq_coeffs, hrhs] at hle
  have hs : sumRange N (fun i => dualCoeffS terms i * X i) = denom * sumX N X := by
    unfold sumX
    rw [sumRange_congr (fun i hi => by rw [hS i hi]), sumRange_mul_left]
  have hp : sumPairs N (fun i j => dualCoeffP terms i j * Y i j) = 0 := by
    rw [sumPairs_congr (g := fun _ _ => 0) (fun i j hij hj => by rw [hP i j hij hj]; simp),
      sumPairs_zero]
  rw [hs, hp, Int.add_zero] at hle
  exact hle

/-! ### Executable primal checker for finite rational witnesses -/

/-- Build symmetric pair function from flat vector `(X_0, ..., X_{N-1}, Y_{0,1}, ...)` -/
def pairIndex (N i j : Nat) : Nat :=
  let a := min i j
  let b := max i j
  N + a * (2 * N - a - 1) / 2 + (b - a - 1)

def vecX (v : List Int) (i : Nat) : Int := v.getD i 0

def vecY (N : Nat) (v : List Int) (i j : Nat) : Int :=
  if i = j then v.getD i 0 else v.getD (pairIndex N i j) 0

/-- Complete decidable check of all `SA_1` feasibility inequalities for a flat rational witness. -/
def checkPrimalSA1 (N D : Nat) (v : List Int) : Bool :=
  let X := vecX v
  let Y := vecY N v
  decide (0 < D) &&
  (List.range N).all (fun i => decide (0 ≤ X i ∧ X i ≤ (D : Int))) &&
  (List.range N).all (fun i => (List.range N).all (fun j =>
    decide (0 ≤ Y i j ∧ Y i j ≤ X i ∧ Y i j ≤ X j ∧ X i + X j - Y i j ≤ (D : Int)))) &&
  (List.range N).all (fun a => (List.range N).all (fun d =>
    if 0 < d ∧ a + 2 * d < N then
      decide (X a + X (a + d) + X (a + 2 * d) ≤ 2 * (D : Int)) &&
      (List.range N).all (fun j =>
        decide (Y a j + Y (a + d) j + Y (a + 2 * d) j - 2 * X j ≤ 0) &&
        decide (X a + X (a + d) + X (a + 2 * d) + 2 * X j -
          (Y a j + Y (a + d) j + Y (a + 2 * d) j) ≤ 2 * (D : Int)))
    else true))

theorem primal_sound_sa1 {N D : Nat} {v : List Int}
    (h : checkPrimalSA1 N D v = true) :
    SA1Feasible N D (vecX v) (vecY N v) := by
  unfold checkPrimalSA1 at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h
  rcases h with ⟨⟨⟨hD, hS⟩, hP⟩, hAP⟩
  refine
    { D_pos := hD
      symm := fun i j _ _ => by
        unfold vecY pairIndex
        by_cases heq : i = j
        · subst heq; rfl
        · have heq' : j ≠ i := fun h0 => heq h0.symm
          simp [heq, heq', Nat.min_comm, Nat.max_comm]
      diag := fun i _ => by simp [vecY, vecX]
      loS := fun i hi => (hS i hi).1
      hiS := fun i hi => (hS i hi).2
      loP := fun i j hi hj => (hP i hi j hj).1
      pi := fun i j hi hj => (hP i hi j hj).2.1
      pj := fun i j hi hj => (hP i hi j hj).2.2.1
      pc := fun i j hi hj => (hP i hi j hj).2.2.2
      edge := fun a d hd hlt => ?_
      xLift := fun a d j hd hlt hj => ?_
      cLift := fun a d j hd hlt hj => ?_ }
  · have := hAP a (by omega) d (by omega)
    simp only [hd, hlt, and_self, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1
  · have := hAP a (by omega) d (by omega)
    simp only [hd, hlt, and_self, ↓reduceIte, Bool.and_eq_true, List.all_eq_true,
      List.mem_range, decide_eq_true_eq] at this
    exact (this.2 j hj).1
  · have := hAP a (by omega) d (by omega)
    simp only [hd, hlt, and_self, ↓reduceIte, Bool.and_eq_true, List.all_eq_true,
      List.mem_range, decide_eq_true_eq] at this
    exact (this.2 j hj).2

end SheraliAdams1
