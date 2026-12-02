/-!
# Order-2 Lasserre / Degree-4 Boolean Moment Relaxation (`P1 Proposition 5.14`)

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide` Lean 4.35.0 formalization
of the order-2 Lasserre (degree-4 Boolean moment) relaxation `L_2(N)` for 3-AP-free
subsets of `[0, N)`, matching `lab/astra_lasserre2/check.py` and `lab/astra_lasserre2/README.md`.

Main results (standard axioms `[propext, Quot.sound]` only — zero `Classical.choice`):
1. **Exact Model (`Row2`, `Supp4`, `FeasibleL2`) & Derived Moment Bounds**:
   - Canonical degree-≤2 row indices `Row2` (size `1 + N + N(N-1)/2`) and degree-≤4 supports `Supp4`.
   - `FeasibleL2 N D μ`: integer-scaled moments `y_S = μ S / D` (`D > 0`, `μ ∅ = D`,
     3-AP vanishing `μ S = 0`, and PSD order-2 moment matrix `M_2(μ) ⪰ 0`).
   - Derived unconditionally from `norm` + `psd`: `0 ≤ μ(I) ≤ D` for `|I| ≤ 2` (`row_bounds`),
     Cauchy-Schwarz `μ(I ∪ J)^2 ≤ μ(I) μ(J)`, and `|μ(S)| ≤ D` for all `|S| ≤ 4` (`abs_le_D`).
   - `integral_L2_feasible`: every 3-AP-free Boolean indicator yields a rank-1 `FeasibleL2 N 1` point.
   - `FeasibleL2.restrictLeft`, `FeasibleL2.restrictRight`, `FeasibleL2.extendZero`
     (giving subadditivity `L_2(a + b) ≤ L_2(a) + L_2(b)` and monotonicity `L_2(N) ≤ L_2(M)`).
2. **General Algebraic Soundness of Integer Gram Certificates (`lasserre2_gram_sound`)**:
   - Exact closed-form regrouping of `∑_{I,J ∈ R(N)} G(I,J) μ(I ∪ J)` into supports of size 0..4.
   - Unconditional proof matching `lab/astra_lasserre2/check.py`: for every `FeasibleL2 N D μ`,
     `scale^2 * sumObj N μ ≤ (coeff0 F + gramResidual N scale F) * D`.
3. **LIVE Kernel-Checked Exact Certificates (`decide`, zero external trust)**:
   - `l2_unit_upper`: `L_2(1) ≤ 1`.
   - `l2_triple_upper`: `L_2(3) ≤ 2` (exact zero-residual 5-column integer Gram certificate).
   - `l2_upper_8` & `l2_strict_sep_sa1_8`: `L_2(8) ≤ 402169753 / 100000000 < 60 / 13 = SA_1^+(8)`.
   - `l2_upper_10`, `l2_strict_sep_sa2_10`, `l2_strict_sep_sa1_10`:
     `L_2(10) ≤ 501849601 / 100000000 < 137 / 27 = U(10) < 166 / 29 = SA_1^+(10)`.
4. **Unconditional Lower Half (`1 ≤ N ≤ 16`), All-`N ≥ 17` Threshold Block-Cover, and Limiting Density**:
   - `lasserre2_ge_half_le_16`: unconditional lower witnesses (`{0,1,3,4,9,10,12,13}` and `{0,1,3,7,8}`)
     showing `L_2(N) ≥ N / 2` for every `1 ≤ N ≤ 16`, plus `L_2(17) ≥ 8`.
   - `lasserre2_below_half_all_ge_17`: given the three certified rational bounds from
     `block.json` (`N=17`), `block19.json` (`N=19`), and `block23.json` (`N=23`),
     proves `2 * sumObj N μ < N * D` for EVERY `N ≥ 17`, with exact minimum margin
     `1136376878297401 / 5000000000000000` on `17 ≤ N ≤ 33`.
   - `lasserre2_limiting_density_23`: exact `ε`-`N` limiting density bound
     `L_2(N) / N ≤ 46363623121702599 / 115000000000000000 + 1 / k` (`< 4032 / 10000 < 1/2`).
5. **Negative Tamper Controls**: 5 `decide` counterexamples confirming single-entry Gram
   perturbations and below-bound tightenings fail verification.
-/

namespace Lasserre2Cert

/-! ### 1. Elementary Integer Sums and Triangular Iterators -/

/-- Sum of `f 0 + f 1 + ... + f (N - 1)`. -/
def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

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

theorem sumRange_succ_shift (n : Nat) (f : Nat → Int) :
    sumRange (n + 1) f = f 0 + sumRange n (fun i => f (i + 1)) := by
  have h1 : n + 1 = 1 + n := by omega
  rw [h1, sumRange_add]
  simp only [sumRange, Int.zero_add]
  congr 1
  exact sumRange_congr (fun i _ => by congr 1; omega)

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

theorem sumRange_mul_right (N : Nat) (f : Nat → Int) (c : Int) :
    sumRange N (fun i => f i * c) = sumRange N f * c := by
  induction N with
  | zero => simp [sumRange]
  | succ n ih =>
    rw [sumRange_succ, sumRange_succ, ih, Int.add_mul]

theorem sumRange_const (N : Nat) (c : Int) :
    sumRange N (fun _ => c) = (N : Int) * c := by
  induction N with
  | zero => simp [sumRange]
  | succ n ih =>
    rw [sumRange_succ, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

theorem sumRange_eq_zero {N : Nat} {f : Nat → Int} (h : ∀ i, i < N → f i = 0) :
    sumRange N f = 0 := by
  rw [sumRange_congr h, sumRange_const, Int.mul_zero]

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
      have hz : sumRange n (fun i => if i = n then f i else 0) = 0 :=
        sumRange_eq_zero (fun i hi => by simp [Nat.ne_of_lt hi])
      simp [hz]
    · have hk' : k < n := by omega
      simp [heq, ih hk']

theorem sumRange_single_symm {N k : Nat} (hk : k < N) (f : Nat → Int) :
    sumRange N (fun i => if k = i then f i else 0) = f k := by
  have hcongr : ∀ i, i < N → (if k = i then f i else 0) = (if i = k then f i else 0) := by
    intro i _
    by_cases h : i = k
    · subst h; simp
    · have h' : k ≠ i := fun hc => h hc.symm
      simp [h, h']
  rw [sumRange_congr hcongr, sumRange_single hk]

theorem sumRange_swap (M N : Nat) (f : Nat → Nat → Int) :
    sumRange M (fun i => sumRange N (fun j => f i j)) =
    sumRange N (fun j => sumRange M (fun i => f i j)) := by
  induction M with
  | zero =>
    simp only [sumRange_zero]
    symm
    exact sumRange_eq_zero (fun _ _ => rfl)
  | succ m ih =>
    rw [sumRange_succ, ih, ← sumRange_add_fn]
    exact sumRange_congr (fun j _ => by rw [sumRange_succ])

theorem sumRange_mul_sumRange (M N : Nat) (a b : Nat → Int) :
    sumRange M (fun i => sumRange N (fun j => a i * b j)) = sumRange M a * sumRange N b := by
  have h : ∀ i, i < M → sumRange N (fun j => a i * b j) = a i * sumRange N b :=
    fun i _ => sumRange_mul_left N (a i) b
  rw [sumRange_congr h, sumRange_mul_right]

theorem sumRange_lt_eq {N b : Nat} (hb : b ≤ N) (g : Nat → Int) :
    sumRange N (fun a => if a < b then g a else 0) = sumRange b g := by
  have hN : N = b + (N - b) := by omega
  conv => lhs; rw [hN]
  rw [sumRange_add]
  have h1 : sumRange b (fun a => if a < b then g a else 0) = sumRange b g :=
    sumRange_congr (fun a ha => by simp [ha])
  have h2 : sumRange (N - b) (fun i => if b + i < b then g (b + i) else 0) = 0 :=
    sumRange_eq_zero (fun i _ => by
      have : ¬ b + i < b := by omega
      simp [this])
  rw [h1, h2, Int.add_zero]

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have h1 : 0 ≤ -x := by omega
    have h2 : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← h2]
    exact Int.mul_nonneg h1 h1

/-- Tight triangular sum over pairs `0 ≤ a < b < N` (exact `C(N, 2)` steps). -/
def sumPairs (N : Nat) (f : Nat → Nat → Int) : Int :=
  sumRange N (fun b => sumRange b (fun a => f a b))

/-- Tight triangular sum over triples `0 ≤ a < b < c < N` (exact `C(N, 3)` steps). -/
def sumTriples (N : Nat) (f : Nat → Nat → Nat → Int) : Int :=
  sumRange N (fun c => sumRange c (fun b => sumRange b (fun a => f a b c)))

/-- Tight triangular sum over quadruples `0 ≤ a < b < c < d < N` (exact `C(N, 4)` steps). -/
def sumQuads (N : Nat) (f : Nat → Nat → Nat → Nat → Int) : Int :=
  sumRange N (fun d => sumRange d (fun c => sumRange c (fun b => sumRange b (fun a => f a b c d))))

theorem sumPairs_congr {N : Nat} {f g : Nat → Nat → Int}
    (h : ∀ a b, a < b → b < N → f a b = g a b) :
    sumPairs N f = sumPairs N g := by
  unfold sumPairs
  exact sumRange_congr (fun b hb => sumRange_congr (fun a ha => h a b ha hb))

theorem sumPairs_add_fn (N : Nat) (f g : Nat → Nat → Int) :
    sumPairs N (fun a b => f a b + g a b) = sumPairs N f + sumPairs N g := by
  unfold sumPairs
  rw [← sumRange_add_fn]
  exact sumRange_congr (fun b _ => sumRange_add_fn b _ _)

theorem sumPairs_mul_left (N : Nat) (c : Int) (f : Nat → Nat → Int) :
    sumPairs N (fun a b => c * f a b) = c * sumPairs N f := by
  unfold sumPairs
  rw [← sumRange_mul_left]
  exact sumRange_congr (fun b _ => sumRange_mul_left b c _)

theorem sumPairs_mul_right (N : Nat) (f : Nat → Nat → Int) (c : Int) :
    sumPairs N (fun a b => f a b * c) = sumPairs N f * c := by
  unfold sumPairs
  rw [← sumRange_mul_right]
  exact sumRange_congr (fun b _ => sumRange_mul_right b _ c)

theorem sumPairs_le {N : Nat} {f g : Nat → Nat → Int}
    (h : ∀ a b, a < b → b < N → f a b ≤ g a b) :
    sumPairs N f ≤ sumPairs N g := by
  unfold sumPairs
  exact sumRange_le (fun b hb => sumRange_le (fun a ha => h a b ha hb))

theorem sumTriples_congr {N : Nat} {f g : Nat → Nat → Nat → Int}
    (h : ∀ a b c, a < b → b < c → c < N → f a b c = g a b c) :
    sumTriples N f = sumTriples N g := by
  unfold sumTriples
  exact sumRange_congr (fun c hc => sumRange_congr (fun b hb =>
    sumRange_congr (fun a ha => h a b c ha hb hc)))

theorem sumTriples_add_fn (N : Nat) (f g : Nat → Nat → Nat → Int) :
    sumTriples N (fun a b c => f a b c + g a b c) = sumTriples N f + sumTriples N g := by
  unfold sumTriples
  rw [← sumRange_add_fn]
  exact sumRange_congr (fun c _ => by
    rw [← sumRange_add_fn]
    exact sumRange_congr (fun b _ => sumRange_add_fn b _ _))

theorem sumTriples_le {N : Nat} {f g : Nat → Nat → Nat → Int}
    (h : ∀ a b c, a < b → b < c → c < N → f a b c ≤ g a b c) :
    sumTriples N f ≤ sumTriples N g := by
  unfold sumTriples
  exact sumRange_le (fun c hc => sumRange_le (fun b hb =>
    sumRange_le (fun a ha => h a b c ha hb hc)))

theorem sumQuads_congr {N : Nat} {f g : Nat → Nat → Nat → Nat → Int}
    (h : ∀ a b c d, a < b → b < c → c < d → d < N → f a b c d = g a b c d) :
    sumQuads N f = sumQuads N g := by
  unfold sumQuads
  exact sumRange_congr (fun d hd => sumRange_congr (fun c hc =>
    sumRange_congr (fun b hb => sumRange_congr (fun a ha => h a b c d ha hb hc hd))))

theorem sumQuads_add_fn (N : Nat) (f g : Nat → Nat → Nat → Nat → Int) :
    sumQuads N (fun a b c d => f a b c d + g a b c d) = sumQuads N f + sumQuads N g := by
  unfold sumQuads
  rw [← sumRange_add_fn]
  exact sumRange_congr (fun d _ => by
    rw [← sumRange_add_fn]
    exact sumRange_congr (fun c _ => by
      rw [← sumRange_add_fn]
      exact sumRange_congr (fun b _ => sumRange_add_fn b _ _)))

theorem sumQuads_le {N : Nat} {f g : Nat → Nat → Nat → Nat → Int}
    (h : ∀ a b c d, a < b → b < c → c < d → d < N → f a b c d ≤ g a b c d) :
    sumQuads N f ≤ sumQuads N g := by
  unfold sumQuads
  exact sumRange_le (fun d hd => sumRange_le (fun c hc =>
    sumRange_le (fun b hb => sumRange_le (fun a ha => h a b c d ha hb hc hd))))

theorem sumPairs_eq_sumRange (N : Nat) (f : Nat → Nat → Int) :
    sumPairs N f = sumRange N (fun a => sumRange N (fun b => if a < b then f a b else 0)) := by
  unfold sumPairs
  rw [sumRange_swap]
  exact sumRange_congr (fun b hb => (sumRange_lt_eq (by omega) (fun a => f a b)).symm)

theorem sumTriples_eq_sumRange (N : Nat) (f : Nat → Nat → Nat → Int) :
    sumTriples N f =
      sumRange N (fun a => sumRange N (fun b => sumRange N (fun c =>
        if a < b ∧ b < c then f a b c else 0))) := by
  unfold sumTriples
  have hstep1 : sumRange N (fun c => sumRange c (fun b => sumRange b (fun a => f a b c))) =
      sumRange N (fun c => sumRange N (fun b => sumRange N (fun a =>
        if a < b ∧ b < c then f a b c else 0))) := by
    apply sumRange_congr; intro c hc
    rw [← sumRange_lt_eq (N := N) (b := c) (by omega)]
    apply sumRange_congr; intro b hb
    by_cases hbc : b < c
    · simp only [hbc, ↓reduceIte, and_true]
      exact (sumRange_lt_eq (by omega) (fun a => f a b c)).symm
    · simp only [hbc, ↓reduceIte, and_false]
      symm; exact sumRange_eq_zero (fun _ _ => rfl)
  rw [hstep1]
  -- Swap c, b, a to a, b, c
  rw [sumRange_swap]
  have h1 : ∀ b, b < N →
      sumRange N (fun c => sumRange N (fun a => if a < b ∧ b < c then f a b c else 0)) =
      sumRange N (fun a => sumRange N (fun c => if a < b ∧ b < c then f a b c else 0)) :=
    fun b _ => sumRange_swap N N _
  rw [sumRange_congr h1, sumRange_swap]

theorem sumQuads_eq_sumRange (N : Nat) (f : Nat → Nat → Nat → Nat → Int) :
    sumQuads N f =
      sumRange N (fun a => sumRange N (fun b => sumRange N (fun c => sumRange N (fun d =>
        if a < b ∧ b < c ∧ c < d then f a b c d else 0)))) := by
  unfold sumQuads
  have hstep1 :
      sumRange N (fun d => sumRange d (fun c => sumRange c (fun b => sumRange b (fun a => f a b c d)))) =
      sumRange N (fun d => sumRange N (fun c => sumRange N (fun b => sumRange N (fun a =>
        if a < b ∧ b < c ∧ c < d then f a b c d else 0)))) := by
    apply sumRange_congr; intro d hd
    rw [← sumRange_lt_eq (N := N) (b := d) (by omega)]
    apply sumRange_congr; intro c hc
    by_cases hcd : c < d
    · simp only [hcd, ↓reduceIte, and_true]
      rw [← sumRange_lt_eq (N := N) (b := c) (by omega)]
      apply sumRange_congr; intro b hb
      by_cases hbc : b < c
      · simp only [hbc, ↓reduceIte, and_true]
        exact (sumRange_lt_eq (by omega) (fun a => f a b c d)).symm
      · simp only [hbc, ↓reduceIte, and_false]
        symm; exact sumRange_eq_zero (fun _ _ => rfl)
    · simp only [hcd, ↓reduceIte, and_false]
      symm; exact sumRange_eq_zero (fun _ _ => sumRange_eq_zero (fun _ _ => rfl))
  rw [hstep1]
  -- Move `d` innermost: (d, c, b, a) -> (c, d, b, a) -> (c, b, d, a) -> (c, b, a, d)
  -- then (c, b, a) -> (a, b, c)
  rw [sumRange_swap]
  have s1 : ∀ c, c < N →
      sumRange N (fun d => sumRange N (fun b => sumRange N (fun a =>
        if a < b ∧ b < c ∧ c < d then f a b c d else 0))) =
      sumRange N (fun b => sumRange N (fun d => sumRange N (fun a =>
        if a < b ∧ b < c ∧ c < d then f a b c d else 0))) :=
    fun c _ => sumRange_swap N N _
  rw [sumRange_congr s1]
  have s2 : ∀ c, c < N →
      sumRange N (fun b => sumRange N (fun d => sumRange N (fun a =>
        if a < b ∧ b < c ∧ c < d then f a b c d else 0))) =
      sumRange N (fun b => sumRange N (fun a => sumRange N (fun d =>
        if a < b ∧ b < c ∧ c < d then f a b c d else 0))) :=
    fun c _ => sumRange_congr (fun b _ => sumRange_swap N N _)
  rw [sumRange_congr s2]
  -- Now order is (c, b, a, d). Swap (c, b) -> (b, c), then (c, a) -> (a, c), then (b, a) -> (a, b).
  rw [sumRange_swap]
  have s3 : ∀ b, b < N →
      sumRange N (fun c => sumRange N (fun a => sumRange N (fun d =>
        if a < b ∧ b < c ∧ c < d then f a b c d else 0))) =
      sumRange N (fun a => sumRange N (fun c => sumRange N (fun d =>
        if a < b ∧ b < c ∧ c < d then f a b c d else 0))) :=
    fun b _ => sumRange_swap N N _
  rw [sumRange_congr s3, sumRange_swap]

/-! ### 2. Canonical Rows (`Row2`), Degree-4 Supports (`Supp4`), and `FeasibleL2` -/

/-- Canonical row index of the order-2 moment matrix `M_2(μ)`: subsets of size `≤ 2`.
    Canonical validity on `[0, N)` requires `i < N` for `one i` and `i < j ∧ j < N` for `two i j`. -/
inductive Row2 where
  | empty : Row2
  | one (i : Nat) : Row2
  | two (i j : Nat) : Row2
  deriving DecidableEq, Repr

/-- Canonical support of cardinality `≤ 4` (elements in strictly increasing order). -/
inductive Supp4 where
  | s0 : Supp4
  | s1 (a : Nat) : Supp4
  | s2 (a b : Nat) : Supp4
  | s3 (a b c : Nat) : Supp4
  | s4 (a b c d : Nat) : Supp4
  deriving DecidableEq, Repr

def Row2.valid (N : Nat) : Row2 → Prop
  | .empty => True
  | .one i => i < N
  | .two i j => i < j ∧ j < N

def Row2.allLt (N : Nat) : Row2 → Bool
  | .empty => true
  | .one i => decide (i < N)
  | .two i j => decide (i < N) && decide (j < N)

def Row2.shift (a : Nat) : Row2 → Row2
  | .empty => .empty
  | .one i => .one (a + i)
  | .two i j => .two (a + i) (a + j)

def Row2.unshift (a : Nat) : Row2 → Option Row2
  | .empty => some .empty
  | .one i => if a ≤ i then some (.one (i - a)) else none
  | .two i j => if a ≤ i then some (.two (i - a) (j - a)) else none

def Row2.allSat (p : Nat → Bool) : Row2 → Bool
  | .empty => true
  | .one i => p i
  | .two i j => p i && p j

def Supp4.valid (N : Nat) : Supp4 → Prop
  | .s0 => True
  | .s1 a => a < N
  | .s2 a b => a < b ∧ b < N
  | .s3 a b c => a < b ∧ b < c ∧ c < N
  | .s4 a b c d => a < b ∧ b < c ∧ c < d ∧ d < N

def Supp4.allLt (N : Nat) : Supp4 → Bool
  | .s0 => true
  | .s1 a => decide (a < N)
  | .s2 a b => decide (a < N) && decide (b < N)
  | .s3 a b c => decide (a < N) && decide (b < N) && decide (c < N)
  | .s4 a b c d => decide (a < N) && decide (b < N) && decide (c < N) && decide (d < N)

def Supp4.shift (a : Nat) : Supp4 → Supp4
  | .s0 => .s0
  | .s1 x => .s1 (a + x)
  | .s2 x y => .s2 (a + x) (a + y)
  | .s3 x y z => .s3 (a + x) (a + y) (a + z)
  | .s4 x y z w => .s4 (a + x) (a + y) (a + z) (a + w)

def Supp4.allSat (p : Nat → Bool) : Supp4 → Bool
  | .s0 => true
  | .s1 a => p a
  | .s2 a b => p a && p b
  | .s3 a b c => p a && p b && p c
  | .s4 a b c d => p a && p b && p c && p d

/-- Exact 3-AP detection on a strictly sorted `Supp4`. -/
def Supp4.has3AP : Supp4 → Bool
  | .s0 => false
  | .s1 _ => false
  | .s2 _ _ => false
  | .s3 a b c => a + c == 2 * b
  | .s4 a b c d =>
      (a + c == 2 * b) || (a + d == 2 * b) || (a + d == 2 * c) || (b + d == 2 * c)

def Supp4.ofRow2 : Row2 → Supp4
  | .empty => .s0
  | .one a => .s1 a
  | .two a b => .s2 a b

/-- Insert `x` into a strictly sorted `Supp4` of cardinality `≤ 3`, deduplicating. -/
def Supp4.insert (x : Nat) : Supp4 → Supp4
  | .s0 => .s1 x
  | .s1 a =>
      if x < a then .s2 x a
      else if x = a then .s1 a
      else .s2 a x
  | .s2 a b =>
      if x < a then .s3 x a b
      else if x = a then .s2 a b
      else if x < b then .s3 a x b
      else if x = b then .s2 a b
      else .s3 a b x
  | .s3 a b c =>
      if x < a then .s4 x a b c
      else if x = a then .s3 a b c
      else if x < b then .s4 a x b c
      else if x = b then .s3 a b c
      else if x < c then .s4 a b x c
      else if x = c then .s3 a b c
      else .s4 a b c x
  | .s4 a b c d => .s4 a b c d

/-- Canonical union `I ∪ J` of two order-2 row indices (implements Boolean idempotence `x_i^2 = x_i`). -/
def unionRow2 (I J : Row2) : Supp4 :=
  match J with
  | .empty => Supp4.ofRow2 I
  | .one j => Supp4.insert j (Supp4.ofRow2 I)
  | .two j1 j2 => Supp4.insert j2 (Supp4.insert j1 (Supp4.ofRow2 I))

theorem unionRow2_empty_right (I : Row2) : unionRow2 I .empty = Supp4.ofRow2 I := rfl

theorem unionRow2_empty_left {N : Nat} {I : Row2} (hI : I.valid N) :
    unionRow2 .empty I = Supp4.ofRow2 I := by
  cases I with
  | empty => rfl
  | one i => rfl
  | two i j =>
    dsimp [Row2.valid] at hI
    have hlt : ¬ j < i := by omega
    have hne : j ≠ i := by omega
    simp [unionRow2, Supp4.ofRow2, Supp4.insert, hlt, hne]

theorem unionRow2_self {N : Nat} {I : Row2} (hI : I.valid N) :
    unionRow2 I I = Supp4.ofRow2 I := by
  cases I with
  | empty => rfl
  | one i => simp [unionRow2, Supp4.ofRow2, Supp4.insert]
  | two i j =>
    dsimp [Row2.valid] at hI
    have h1 : ¬ j < i := by omega
    have h2 : j ≠ i := by omega
    simp [unionRow2, Supp4.ofRow2, Supp4.insert, h1, h2]

def Supp4.toList : Supp4 → List Nat
  | .s0 => []
  | .s1 a => [a]
  | .s2 a b => [a, b]
  | .s3 a b c => [a, b, c]
  | .s4 a b c d => [a, b, c, d]

private def StrictInc : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => a < b ∧ StrictInc (b :: t)

private theorem strictInc_head_lt {a : Nat} {t : List Nat} (h : StrictInc (a :: t)) :
    ∀ x ∈ t, a < x := by
  induction t generalizing a with
  | nil => intro x hx; cases hx
  | cons b t ih =>
    intro x hx
    cases List.mem_cons.mp hx with
    | inl he => subst he; exact h.1
    | inr hm => exact Nat.lt_trans h.1 (ih h.2 x hm)

private theorem strictInc_ext {l1 l2 : List Nat}
    (h1 : StrictInc l1) (h2 : StrictInc l2) (hm : ∀ x, x ∈ l1 ↔ x ∈ l2) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b t =>
      have := (hm b).mpr (List.mem_cons_self ..)
      cases this
  | cons a t1 ih =>
    cases l2 with
    | nil =>
      have := (hm a).mp (List.mem_cons_self ..)
      cases this
    | cons b t2 =>
      have hab : a = b := by
        have ha : a ∈ b :: t2 := (hm a).mp (List.mem_cons_self ..)
        have hb : b ∈ a :: t1 := (hm b).mpr (List.mem_cons_self ..)
        cases List.mem_cons.mp ha with
        | inl h => exact h
        | inr ha' =>
          cases List.mem_cons.mp hb with
          | inl h => exact h.symm
          | inr hb' =>
            have hlt1 := strictInc_head_lt h2 a ha'
            have hlt2 := strictInc_head_lt h1 b hb'
            omega
      subst hab
      congr 1
      have h1' : StrictInc t1 := by cases t1 with | nil => trivial | cons _ _ => exact h1.2
      have h2' : StrictInc t2 := by cases t2 with | nil => trivial | cons _ _ => exact h2.2
      apply ih h1' h2'
      intro x
      constructor
      · intro hx
        have hlt := strictInc_head_lt h1 x hx
        have hmem := (hm x).mp (List.mem_cons_of_mem a hx)
        cases List.mem_cons.mp hmem with
        | inl he => omega
        | inr hm' => exact hm'
      · intro hx
        have hlt := strictInc_head_lt h2 x hx
        have hmem := (hm x).mpr (List.mem_cons_of_mem a hx)
        cases List.mem_cons.mp hmem with
        | inl he => omega
        | inr hm' => exact hm'

private theorem Supp4.toList_inj {S1 S2 : Supp4} (h : S1.toList = S2.toList) : S1 = S2 := by
  cases S1 <;> cases S2 <;> simp [Supp4.toList] at h
  · rfl
  · subst h; rfl
  · rcases h with ⟨rfl, rfl⟩; rfl
  · rcases h with ⟨rfl, rfl, rfl⟩; rfl
  · rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl

private theorem Supp4.insert_strictInc (x : Nat) (S : Supp4) (hS : StrictInc S.toList) :
    StrictInc (Supp4.insert x S).toList := by
  cases S with
  | s0 => trivial
  | s1 a =>
    simp only [Supp4.insert]
    by_cases h1 : x < a
    · rw [ite_eq_left h1]; exact ⟨h1, trivial⟩
    · rw [ite_eq_right h1]
      by_cases h2 : x = a
      · rw [ite_eq_left h2]; trivial
      · rw [ite_eq_right h2]; exact ⟨by omega, trivial⟩
  | s2 a b =>
    simp only [Supp4.toList, StrictInc] at hS
    simp only [Supp4.insert]
    by_cases h1 : x < a
    · rw [ite_eq_left h1]; exact ⟨h1, hS.1, trivial⟩
    · rw [ite_eq_right h1]
      by_cases h2 : x = a
      · rw [ite_eq_left h2]; exact hS
      · rw [ite_eq_right h2]
        by_cases h3 : x < b
        · rw [ite_eq_left h3]; exact ⟨by omega, h3, trivial⟩
        · rw [ite_eq_right h3]
          by_cases h4 : x = b
          · rw [ite_eq_left h4]; exact hS
          · rw [ite_eq_right h4]; exact ⟨hS.1, by omega, trivial⟩
  | s3 a b c =>
    simp only [Supp4.toList, StrictInc] at hS
    simp only [Supp4.insert]
    by_cases h1 : x < a
    · rw [ite_eq_left h1]; exact ⟨h1, hS.1, hS.2.1, trivial⟩
    · rw [ite_eq_right h1]
      by_cases h2 : x = a
      · rw [ite_eq_left h2]; exact hS
      · rw [ite_eq_right h2]
        by_cases h3 : x < b
        · rw [ite_eq_left h3]; exact ⟨by omega, h3, hS.2.1, trivial⟩
        · rw [ite_eq_right h3]
          by_cases h4 : x = b
          · rw [ite_eq_left h4]; exact hS
          · rw [ite_eq_right h4]
            by_cases h5 : x < c
            · rw [ite_eq_left h5]; exact ⟨hS.1, by omega, h5, trivial⟩
            · rw [ite_eq_right h5]
              by_cases h6 : x = c
              · rw [ite_eq_left h6]; exact hS
              · rw [ite_eq_right h6]; exact ⟨hS.1, hS.2.1, by omega, trivial⟩
  | s4 a b c d => exact hS

private theorem Supp4.insert_mem_toList (x y : Nat) (S : Supp4)
    (hnot4 : ∀ a b c d, S ≠ .s4 a b c d) :
    y ∈ (Supp4.insert x S).toList ↔ y = x ∨ y ∈ S.toList := by
  cases S with
  | s0 => simp [Supp4.insert, Supp4.toList]
  | s1 a =>
    simp only [Supp4.insert]
    by_cases h1 : x < a
    · rw [ite_eq_left h1]; simp [Supp4.toList]
    · rw [ite_eq_right h1]
      by_cases h2 : x = a
      · rw [ite_eq_left h2]; subst h2; simp [Supp4.toList]
      · rw [ite_eq_right h2]; simp [Supp4.toList, or_comm]
  | s2 a b =>
    simp only [Supp4.insert]
    by_cases h1 : x < a
    · rw [ite_eq_left h1]; simp [Supp4.toList]
    · rw [ite_eq_right h1]
      by_cases h2 : x = a
      · rw [ite_eq_left h2]; subst h2
        simp only [Supp4.toList, List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨fun h => Or.inr h, fun h => by rcases h with rfl | h; exact Or.inl rfl; exact h⟩
      · rw [ite_eq_right h2]
        by_cases h3 : x < b
        · rw [ite_eq_left h3]
          simp only [Supp4.toList, List.mem_cons, List.not_mem_nil, or_false]
          exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp,
                 fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
        · rw [ite_eq_right h3]
          by_cases h4 : x = b
          · rw [ite_eq_left h4]; subst h4
            simp only [Supp4.toList, List.mem_cons, List.not_mem_nil, or_false]
            exact ⟨fun h => Or.inr h, fun h => by rcases h with rfl | h; exact Or.inr rfl; exact h⟩
          · rw [ite_eq_right h4]
            simp only [Supp4.toList, List.mem_cons, List.not_mem_nil, or_false]
            exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp,
                   fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
  | s3 a b c =>
    simp only [Supp4.insert]
    by_cases h1 : x < a
    · rw [ite_eq_left h1]; simp [Supp4.toList]
    · rw [ite_eq_right h1]
      by_cases h2 : x = a
      · rw [ite_eq_left h2]; subst h2
        simp only [Supp4.toList, List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨fun h => Or.inr h, fun h => by rcases h with rfl | h; exact Or.inl rfl; exact h⟩
      · rw [ite_eq_right h2]
        by_cases h3 : x < b
        · rw [ite_eq_left h3]
          simp only [Supp4.toList, List.mem_cons, List.not_mem_nil, or_false]
          exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
                 fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
        · rw [ite_eq_right h3]
          by_cases h4 : x = b
          · rw [ite_eq_left h4]; subst h4
            simp only [Supp4.toList, List.mem_cons, List.not_mem_nil, or_false]
            exact ⟨fun h => Or.inr h, fun h => by rcases h with rfl | h; exact Or.inr (Or.inl rfl); exact h⟩
          · rw [ite_eq_right h4]
            by_cases h5 : x < c
            · rw [ite_eq_left h5]
              simp only [Supp4.toList, List.mem_cons, List.not_mem_nil, or_false]
              exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
                     fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
            · rw [ite_eq_right h5]
              by_cases h6 : x = c
              · rw [ite_eq_left h6]; subst h6
                simp only [Supp4.toList, List.mem_cons, List.not_mem_nil, or_false]
                exact ⟨fun h => Or.inr h, fun h => by rcases h with rfl | h; exact Or.inr (Or.inr rfl); exact h⟩
              · rw [ite_eq_right h6]
                simp only [Supp4.toList, List.mem_cons, List.not_mem_nil, or_false]
                exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
                       fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
  | s4 a b c d => exact False.elim (hnot4 a b c d rfl)

private theorem ofRow2_strictInc {N : Nat} {I : Row2} (hI : I.valid N) :
    StrictInc (Supp4.ofRow2 I).toList := by
  cases I with
  | empty | one _ => trivial
  | two a b => exact ⟨hI.1, trivial⟩

private theorem ofRow2_not4 (I : Row2) : ∀ a b c d, Supp4.ofRow2 I ≠ .s4 a b c d := by
  cases I <;> intro a b c d h <;> cases h

private theorem insert_ofRow2_not4 (I : Row2) (x : Nat) :
    ∀ a b c d, Supp4.insert x (Supp4.ofRow2 I) ≠ .s4 a b c d := by
  cases I with
  | empty => intro a b c d h; simp [Supp4.ofRow2, Supp4.insert] at h
  | one i =>
    intro a b c d h
    simp only [Supp4.ofRow2, Supp4.insert] at h
    split at h
    · cases h
    · split at h <;> cases h
  | two i1 i2 =>
    intro a b c d h
    simp only [Supp4.ofRow2, Supp4.insert] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h <;> cases h

private theorem unionRow2_strictInc {N : Nat} {I J : Row2} (hI : I.valid N) :
    StrictInc (unionRow2 I J).toList := by
  cases J with
  | empty => exact ofRow2_strictInc hI
  | one j => exact Supp4.insert_strictInc j _ (ofRow2_strictInc hI)
  | two j1 j2 =>
    exact Supp4.insert_strictInc j2 _ (Supp4.insert_strictInc j1 _ (ofRow2_strictInc hI))

private theorem unionRow2_mem_toList (I J : Row2) (y : Nat) :
    y ∈ (unionRow2 I J).toList ↔ y ∈ (Supp4.ofRow2 I).toList ∨ y ∈ (Supp4.ofRow2 J).toList := by
  cases J with
  | empty => simp [unionRow2, Supp4.ofRow2, Supp4.toList]
  | one j =>
    simp only [unionRow2]
    rw [Supp4.insert_mem_toList j y _ (ofRow2_not4 I)]
    change y = j ∨ y ∈ (Supp4.ofRow2 I).toList ↔ y ∈ (Supp4.ofRow2 I).toList ∨ y ∈ [j]
    simp only [List.mem_singleton]
    exact or_comm
  | two j1 j2 =>
    simp only [unionRow2]
    rw [Supp4.insert_mem_toList j2 y _ (insert_ofRow2_not4 I j1),
        Supp4.insert_mem_toList j1 y _ (ofRow2_not4 I)]
    change y = j2 ∨ y = j1 ∨ y ∈ (Supp4.ofRow2 I).toList ↔
      y ∈ (Supp4.ofRow2 I).toList ∨ y ∈ [j1, j2]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl | h)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl h
    · rintro (h | rfl | rfl)
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl

theorem unionRow2_symm {N : Nat} {I J : Row2} (hI : I.valid N) (hJ : J.valid N) :
    unionRow2 I J = unionRow2 J I := by
  apply Supp4.toList_inj
  apply strictInc_ext (unionRow2_strictInc hI) (unionRow2_strictInc hJ)
  intro y
  rw [unionRow2_mem_toList, unionRow2_mem_toList]
  exact or_comm

theorem Supp4.insert_shift (a x : Nat) (S : Supp4) :
    Supp4.insert (a + x) (S.shift a) = (Supp4.insert x S).shift a := by
  cases S with
  | s0 => rfl
  | s1 p =>
    simp only [Supp4.shift, Supp4.insert]
    by_cases h1 : x < p
    · rw [ite_eq_left h1, ite_eq_left (by omega : a + x < a + p)]
    · rw [ite_eq_right h1, ite_eq_right (by omega : ¬ a + x < a + p)]
      by_cases h2 : x = p
      · rw [ite_eq_left h2, ite_eq_left (by omega : a + x = a + p)]
      · rw [ite_eq_right h2, ite_eq_right (by omega : ¬ a + x = a + p)]
  | s2 p q =>
    simp only [Supp4.shift, Supp4.insert]
    by_cases h1 : x < p
    · rw [ite_eq_left h1, ite_eq_left (by omega : a + x < a + p)]
    · rw [ite_eq_right h1, ite_eq_right (by omega : ¬ a + x < a + p)]
      by_cases h2 : x = p
      · rw [ite_eq_left h2, ite_eq_left (by omega : a + x = a + p)]
      · rw [ite_eq_right h2, ite_eq_right (by omega : ¬ a + x = a + p)]
        by_cases h3 : x < q
        · rw [ite_eq_left h3, ite_eq_left (by omega : a + x < a + q)]
        · rw [ite_eq_right h3, ite_eq_right (by omega : ¬ a + x < a + q)]
          by_cases h4 : x = q
          · rw [ite_eq_left h4, ite_eq_left (by omega : a + x = a + q)]
          · rw [ite_eq_right h4, ite_eq_right (by omega : ¬ a + x = a + q)]
  | s3 p q r =>
    simp only [Supp4.shift, Supp4.insert]
    by_cases h1 : x < p
    · rw [ite_eq_left h1, ite_eq_left (by omega : a + x < a + p)]
    · rw [ite_eq_right h1, ite_eq_right (by omega : ¬ a + x < a + p)]
      by_cases h2 : x = p
      · rw [ite_eq_left h2, ite_eq_left (by omega : a + x = a + p)]
      · rw [ite_eq_right h2, ite_eq_right (by omega : ¬ a + x = a + p)]
        by_cases h3 : x < q
        · rw [ite_eq_left h3, ite_eq_left (by omega : a + x < a + q)]
        · rw [ite_eq_right h3, ite_eq_right (by omega : ¬ a + x < a + q)]
          by_cases h4 : x = q
          · rw [ite_eq_left h4, ite_eq_left (by omega : a + x = a + q)]
          · rw [ite_eq_right h4, ite_eq_right (by omega : ¬ a + x = a + q)]
            by_cases h5 : x < r
            · rw [ite_eq_left h5, ite_eq_left (by omega : a + x < a + r)]
            · rw [ite_eq_right h5, ite_eq_right (by omega : ¬ a + x < a + r)]
              by_cases h6 : x = r
              · rw [ite_eq_left h6, ite_eq_left (by omega : a + x = a + r)]
              · rw [ite_eq_right h6, ite_eq_right (by omega : ¬ a + x = a + r)]
  | s4 p q r s => rfl

theorem unionRow2_shift (a : Nat) (I J : Row2) :
    unionRow2 (I.shift a) (J.shift a) = (unionRow2 I J).shift a := by
  have hof : Supp4.ofRow2 (I.shift a) = (Supp4.ofRow2 I).shift a := by
    cases I <;> rfl
  cases J with
  | empty => exact hof
  | one j =>
    change Supp4.insert (a + j) (Supp4.ofRow2 (I.shift a)) = (Supp4.insert j (Supp4.ofRow2 I)).shift a
    rw [hof, Supp4.insert_shift]
  | two j1 j2 =>
    change Supp4.insert (a + j2) (Supp4.insert (a + j1) (Supp4.ofRow2 (I.shift a))) =
      (Supp4.insert j2 (Supp4.insert j1 (Supp4.ofRow2 I))).shift a
    rw [hof, Supp4.insert_shift, Supp4.insert_shift]

private theorem nat_beq_shift (a u v t : Nat) :
    (a + u + (a + t) == 2 * (a + v)) = (u + t == 2 * v) := by
  by_cases he : u + t = 2 * v
  · have he' : a + u + (a + t) = 2 * (a + v) := by omega
    rw [beq_iff_eq.mpr he', beq_iff_eq.mpr he]
  · have he' : a + u + (a + t) ≠ 2 * (a + v) := by omega
    rw [beq_false_of_ne he', beq_false_of_ne he]

theorem Supp4.shift_has3AP (a : Nat) (S : Supp4) :
    (S.shift a).has3AP = S.has3AP := by
  cases S with
  | s0 | s1 _ | s2 _ _ => rfl
  | s3 x y z => exact nat_beq_shift a x y z
  | s4 x y z w =>
    simp only [Supp4.shift, Supp4.has3AP, nat_beq_shift]

theorem Supp4.insert_allSat (p : Nat → Bool) (x : Nat) (S : Supp4)
    (hnot4 : ∀ a b c d, S ≠ .s4 a b c d) :
    (Supp4.insert x S).allSat p = (p x && S.allSat p) := by
  cases S with
  | s0 => simp [Supp4.insert, Supp4.allSat]
  | s1 a =>
    simp only [Supp4.insert, Supp4.allSat]
    by_cases h1 : x < a
    · simp [h1]
    · by_cases h2 : x = a
      · subst h2; simp
      · simp [h1, h2, Bool.and_comm]
  | s2 a b =>
    simp only [Supp4.insert, Supp4.allSat]
    by_cases h1 : x < a
    · simp [h1, Bool.and_assoc]
    · by_cases h2 : x = a
      · subst h2; simp
      · by_cases h3 : x < b
        · simp only [h1, h2, h3, ↓reduceIte]
          cases p x <;> cases p a <;> cases p b <;> rfl
        · by_cases h4 : x = b
          · subst h4; simp only [h1, h2, h3, ↓reduceIte]
            cases p a <;> cases p x <;> rfl
          · simp only [h1, h2, h3, h4, ↓reduceIte]
            cases p x <;> cases p a <;> cases p b <;> rfl
  | s3 a b c =>
    simp only [Supp4.insert, Supp4.allSat]
    by_cases h1 : x < a
    · simp only [h1, ↓reduceIte]
      cases p x <;> cases p a <;> cases p b <;> cases p c <;> rfl
    · by_cases h2 : x = a
      · subst h2; simp only [h1, ↓reduceIte]
        cases p x <;> cases p b <;> cases p c <;> rfl
      · by_cases h3 : x < b
        · simp only [h1, h2, h3, ↓reduceIte]
          cases p x <;> cases p a <;> cases p b <;> cases p c <;> rfl
        · by_cases h4 : x = b
          · subst h4; simp only [h1, h2, h3, ↓reduceIte]
            cases p a <;> cases p x <;> cases p c <;> rfl
          · by_cases h5 : x < c
            · simp only [h1, h2, h3, h4, h5, ↓reduceIte]
              cases p x <;> cases p a <;> cases p b <;> cases p c <;> rfl
            · by_cases h6 : x = c
              · subst h6; simp only [h1, h2, h3, h4, h5, ↓reduceIte]
                cases p a <;> cases p b <;> cases p x <;> rfl
              · simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
                cases p x <;> cases p a <;> cases p b <;> cases p c <;> rfl
  | s4 a b c d => exact False.elim (hnot4 a b c d rfl)

theorem unionRow2_allSat (p : Nat → Bool) (I J : Row2) :
    (unionRow2 I J).allSat p = (I.allSat p && J.allSat p) := by
  have hof : (Supp4.ofRow2 I).allSat p = I.allSat p := by cases I <;> rfl
  cases J with
  | empty =>
    change (Supp4.ofRow2 I).allSat p = (I.allSat p && true)
    rw [hof, Bool.and_true]
  | one j =>
    change (Supp4.insert j (Supp4.ofRow2 I)).allSat p = (I.allSat p && p j)
    rw [Supp4.insert_allSat p j _ (ofRow2_not4 I), hof, Bool.and_comm]
  | two j1 j2 =>
    change (Supp4.insert j2 (Supp4.insert j1 (Supp4.ofRow2 I))).allSat p =
      (I.allSat p && (p j1 && p j2))
    rw [Supp4.insert_allSat p j2 _ (insert_ofRow2_not4 I j1),
        Supp4.insert_allSat p j1 _ (ofRow2_not4 I), hof]
    cases I.allSat p <;> cases p j1 <;> cases p j2 <;> rfl

theorem Supp4.allLt_eq_allSat (N : Nat) (S : Supp4) :
    S.allLt N = S.allSat (fun i => decide (i < N)) := by
  cases S <;> rfl

theorem Row2.allLt_eq_allSat (N : Nat) (I : Row2) :
    I.allLt N = I.allSat (fun i => decide (i < N)) := by
  cases I <;> rfl

theorem unionRow2_allLt (N : Nat) (I J : Row2) :
    (unionRow2 I J).allLt N = (I.allLt N && J.allLt N) := by
  rw [Supp4.allLt_eq_allSat, Row2.allLt_eq_allSat, Row2.allLt_eq_allSat]
  exact unionRow2_allSat (fun i => decide (i < N)) I J

/-- Sum over all `R(N) = 1 + N + N(N-1)/2` canonical rows `I ∈ R(N)`. -/
def sumRows (N : Nat) (f : Row2 → Int) : Int :=
  f .empty + sumRange N (fun i => f (.one i)) + sumPairs N (fun i j => f (.two i j))

theorem sumRows_congr {N : Nat} {f g : Row2 → Int}
    (h : ∀ I : Row2, I.valid N → f I = g I) :
    sumRows N f = sumRows N g := by
  unfold sumRows
  rw [h .empty trivial,
      sumRange_congr (fun i hi => h (.one i) hi),
      sumPairs_congr (fun i j hij hj => h (.two i j) ⟨hij, hj⟩)]

theorem sumRows_add_fn (N : Nat) (f g : Row2 → Int) :
    sumRows N (fun I => f I + g I) = sumRows N f + sumRows N g := by
  unfold sumRows
  rw [sumRange_add_fn, sumPairs_add_fn]
  dsimp only []
  omega

theorem sumRows_mul_left (N : Nat) (c : Int) (f : Row2 → Int) :
    sumRows N (fun I => c * f I) = c * sumRows N f := by
  unfold sumRows
  rw [sumRange_mul_left, sumPairs_mul_left, Int.mul_add, Int.mul_add]

theorem sumRows_mul_right (N : Nat) (f : Row2 → Int) (c : Int) :
    sumRows N (fun I => f I * c) = sumRows N f * c := by
  unfold sumRows
  rw [sumRange_mul_right, sumPairs_mul_right, Int.add_mul, Int.add_mul]

theorem sumRows_mul_sumRows (N : Nat) (a b : Row2 → Int) :
    sumRows N (fun I => sumRows N (fun J => a I * b J)) = sumRows N a * sumRows N b := by
  have h : ∀ I, I.valid N → sumRows N (fun J => a I * b J) = a I * sumRows N b :=
    fun I _ => sumRows_mul_left N (a I) b
  rw [sumRows_congr h, sumRows_mul_right]

theorem sumRows_swap_sumRange (N K : Nat) (f : Row2 → Nat → Int) :
    sumRows N (fun I => sumRange K (fun k => f I k)) =
    sumRange K (fun k => sumRows N (fun I => f I k)) := by
  induction K with
  | zero =>
    simp only [sumRange_zero]
    unfold sumRows sumPairs
    have h1 : sumRange N (fun _ => (0 : Int)) = 0 := sumRange_eq_zero (fun _ _ => rfl)
    have h2 : sumRange N (fun b => sumRange b (fun _ => (0 : Int))) = 0 :=
      sumRange_eq_zero (fun b _ => sumRange_eq_zero (fun _ _ => rfl))
    rw [h1, h2]; rfl
  | succ k ih =>
    rw [sumRange_succ, ← ih, ← sumRows_add_fn]
    exact sumRows_congr (fun I _ => sumRange_succ k (f I))

theorem sumRows_single {N : Nat} {R0 : Row2} (hR : R0.valid N) (f : Row2 → Int) :
    sumRows N (fun I => if I = R0 then f I else 0) = f R0 := by
  unfold sumRows
  cases R0 with
  | empty =>
    have h1 : sumRange N (fun i => if Row2.one i = .empty then f (.one i) else 0) = 0 :=
      sumRange_eq_zero (fun _ _ => rfl)
    have h2 : sumPairs N (fun i j => if Row2.two i j = .empty then f (.two i j) else 0) = 0 := by
      unfold sumPairs; exact sumRange_eq_zero (fun _ _ => sumRange_eq_zero (fun _ _ => rfl))
    rw [h1, h2]; simp
  | one k =>
    dsimp [Row2.valid] at hR
    have h1 : sumRange N (fun i => if Row2.one i = .one k then f (.one i) else 0) = f (.one k) := by
      have hc : ∀ i, i < N →
          (if Row2.one i = .one k then f (.one i) else 0) = if i = k then f (.one i) else 0 := by
        intro i _; by_cases he : i = k <;> simp [he]
      rw [sumRange_congr hc, sumRange_single hR]
    have h2 : sumPairs N (fun i j => if Row2.two i j = .one k then f (.two i j) else 0) = 0 := by
      unfold sumPairs; exact sumRange_eq_zero (fun _ _ => sumRange_eq_zero (fun _ _ => rfl))
    rw [h1, h2]; simp
  | two a b =>
    dsimp [Row2.valid] at hR
    have h1 : sumRange N (fun i => if Row2.one i = .two a b then f (.one i) else 0) = 0 :=
      sumRange_eq_zero (fun _ _ => rfl)
    have h2 : sumPairs N (fun i j => if Row2.two i j = .two a b then f (.two i j) else 0) = f (.two a b) := by
      unfold sumPairs
      have hc : ∀ j, j < N →
          sumRange j (fun i => if Row2.two i j = .two a b then f (.two i j) else 0) =
          if j = b then f (.two a b) else 0 := by
        intro j _
        by_cases hjb : j = b
        · subst hjb
          have hi : ∀ i, i < j →
              (if Row2.two i j = .two a j then f (.two i j) else 0) =
              if i = a then f (.two i j) else 0 := by
            intro i _; by_cases hia : i = a <;> simp [hia]
          rw [sumRange_congr hi, sumRange_single hR.1]; simp
        · simp only [hjb, ↓reduceIte]
          exact sumRange_eq_zero (fun i _ => by simp [hjb])
      rw [sumRange_congr hc, sumRange_single hR.2]
    rw [h1, h2]; simp

/-- Order-2 moment quadratic form `v^T M_2(μ) v = ∑_{I, J ∈ R(N)} v(I) v(J) μ(I ∪ J)`. -/
def quadL2 (N : Nat) (μ : Supp4 → Int) (v : Row2 → Int) : Int :=
  sumRows N (fun I => sumRows N (fun J => v I * v J * μ (unionRow2 I J)))

/-- Objective sum `∑_{i < N} μ({i})`. -/
def sumObj (N : Nat) (μ : Supp4 → Int) : Int :=
  sumRange N (fun i => μ (.s1 i))

/-- Integer-scaled feasible degree-4 Boolean moment vector for the order-2 Lasserre
    relaxation `L_2(N)` on `[0, N)`, matching `lab/astra_lasserre2/README.md` and `check.py`.
    Represents rational moments `y_S = μ S / D` with `0 < D`:
    - `norm`: `μ ∅ = D` (`y_∅ = 1`),
    - `ap_zero`: `μ S = 0` whenever `S` contains a 3-AP,
    - `psd`: `M_2(μ) ⪰ 0` (`quadL2 N μ v ≥ 0` for all `v : Row2 → Int`).
    Note: moment boundedness `0 ≤ μ(I) ≤ D` (`|I| ≤ 2`) and `|μ(S)| ≤ D` (`|S| ≤ 4`)
    follow unconditionally from `norm` and `psd` (proved below as `row_bounds` and `abs_le_D`). -/
structure FeasibleL2 (N D : Nat) (μ : Supp4 → Int) : Prop where
  D_pos : 0 < D
  norm : μ .s0 = (D : Int)
  ap_zero : ∀ S : Supp4, S.valid N → S.has3AP = true → μ S = 0
  psd : ∀ v : Row2 → Int, 0 ≤ quadL2 N μ v

/-! ### 3. Derived Moment Boundedness (`0 ≤ μ(I) ≤ D` and `|μ(S)| ≤ D`) -/

/-- Exact 2×2 integer PSD minor lemma: `a^2 A + 2ab B + b^2 C ≥ 0` for all `a, b ∈ ℤ`
    implies `A ≥ 0`, `C ≥ 0`, and `B^2 ≤ A C`. -/
theorem int_psd_2x2 {A B C : Int}
    (h : ∀ a b : Int, 0 ≤ a * a * A + 2 * a * b * B + b * b * C) :
    0 ≤ A ∧ 0 ≤ C ∧ B * B ≤ A * C := by
  have hA : 0 ≤ A := by
    have h1 := h 1 0
    simp at h1; omega
  have hC : 0 ≤ C := by
    have h1 := h 0 1
    simp at h1; omega
  refine ⟨hA, hC, ?_⟩
  by_cases hA0 : A = 0
  · subst hA0
    have hB0 : B = 0 := by
      by_cases hpos : 0 < B
      · have h1 := h (-(C + 1)) 1
        have hmul : 2 * -(C + 1) * 1 * B ≤ -2 * (C + 1) := by
          have : 1 ≤ B := by omega
          have hm := Int.mul_le_mul_of_nonneg_left this (show (0 : Int) ≤ 2 * (C + 1) by omega)
          rw [Int.mul_one] at hm
          have heq : 2 * -(C + 1) * 1 * B = -(2 * (C + 1) * B) := by
            rw [Int.mul_neg, Int.neg_mul, Int.mul_one, Int.neg_mul]
          omega
        simp only [Int.mul_zero, Int.zero_add, Int.one_mul] at h1
        omega
      · by_cases hneg : B < 0
        · have h1 := h (C + 1) 1
          have hmul : 2 * (C + 1) * 1 * B ≤ -2 * (C + 1) := by
            have : 1 ≤ -B := by omega
            have hm := Int.mul_le_mul_of_nonneg_left this (show (0 : Int) ≤ 2 * (C + 1) by omega)
            rw [Int.mul_one, Int.mul_neg] at hm
            have heq : 2 * (C + 1) * 1 * B = 2 * (C + 1) * B := by rw [Int.mul_one]
            omega
          simp only [Int.mul_zero, Int.zero_add, Int.one_mul] at h1
          omega
        · omega
    subst hB0; simp
  · have hApos : 0 < A := by omega
    have h1 := h B (-A)
    have hident : B * B * A + 2 * B * (-A) * B + (-A) * (-A) * C = A * (A * C - B * B) := by
      rw [Int.neg_mul_neg, Int.mul_neg, Int.neg_mul, Int.mul_sub]
      have e1 : B * B * A = A * (B * B) := by ac_rfl
      have e2 : 2 * B * A * B = 2 * (A * (B * B)) := by ac_rfl
      have e3 : A * A * C = A * (A * C) := by ac_rfl
      rw [e1, e2, e3]; omega
    rw [hident] at h1
    by_cases hok : B * B ≤ A * C
    · exact hok
    · exfalso
      have hlt : A * C - B * B ≤ -1 := by omega
      have hm := Int.mul_le_mul_of_nonneg_left hlt (show (0 : Int) ≤ A by omega)
      omega

/-- Principal 2×2 minor evaluation of `M_2(μ)` at two distinct valid rows `R1 ≠ R2`. -/
theorem quadL2_two_point {N : Nat} (μ : Supp4 → Int) {R1 R2 : Row2}
    (h1 : R1.valid N) (h2 : R2.valid N) (hne : R1 ≠ R2) (a b : Int) :
    quadL2 N μ (fun I => (if I = R1 then a else 0) + (if I = R2 then b else 0)) =
      a * a * μ (Supp4.ofRow2 R1) +
      2 * a * b * μ (unionRow2 R1 R2) +
      b * b * μ (Supp4.ofRow2 R2) := by
  unfold quadL2
  let v : Row2 → Int := fun I => (if I = R1 then a else 0) + (if I = R2 then b else 0)
  have hinner : ∀ I, I.valid N →
      sumRows N (fun J => v I * v J * μ (unionRow2 I J)) =
      v I * a * μ (unionRow2 I R1) + v I * b * μ (unionRow2 I R2) := by
    intro I _
    have hsplit : ∀ J, J.valid N →
        v I * v J * μ (unionRow2 I J) =
        (if J = R1 then v I * a * μ (unionRow2 I J) else 0) +
        (if J = R2 then v I * b * μ (unionRow2 I J) else 0) := by
      intro J _
      dsimp only [v]
      by_cases c1 : J = R1
      · subst c1; simp [hne]
      · by_cases c2 : J = R2
        · subst c2; simp [c1]
        · simp [c1, c2]
    rw [sumRows_congr hsplit, sumRows_add_fn, sumRows_single h1, sumRows_single h2]
  rw [sumRows_congr hinner, sumRows_add_fn]
  have hL : sumRows N (fun I => v I * a * μ (unionRow2 I R1)) =
      a * a * μ (unionRow2 R1 R1) + b * a * μ (unionRow2 R2 R1) := by
    have hs : ∀ I, I.valid N →
        v I * a * μ (unionRow2 I R1) =
        (if I = R1 then a * a * μ (unionRow2 I R1) else 0) +
        (if I = R2 then b * a * μ (unionRow2 I R1) else 0) := by
      intro I _
      dsimp only [v]
      by_cases c1 : I = R1
      · subst c1; simp [hne]
      · by_cases c2 : I = R2
        · subst c2; simp [c1]
        · simp [c1, c2]
    rw [sumRows_congr hs, sumRows_add_fn, sumRows_single h1, sumRows_single h2]
  have hR : sumRows N (fun I => v I * b * μ (unionRow2 I R2)) =
      a * b * μ (unionRow2 R1 R2) + b * b * μ (unionRow2 R2 R2) := by
    have hs : ∀ I, I.valid N →
        v I * b * μ (unionRow2 I R2) =
        (if I = R1 then a * b * μ (unionRow2 I R2) else 0) +
        (if I = R2 then b * b * μ (unionRow2 I R2) else 0) := by
      intro I _
      dsimp only [v]
      by_cases c1 : I = R1
      · subst c1; simp [hne]
      · by_cases c2 : I = R2
        · subst c2; simp [c1]
        · simp [c1, c2]
    rw [sumRows_congr hs, sumRows_add_fn, sumRows_single h1, sumRows_single h2]
  rw [hL, hR, unionRow2_self h1, unionRow2_self h2, unionRow2_symm h2 h1]
  have heq1 : b * a * μ (unionRow2 R1 R2) = a * b * μ (unionRow2 R1 R2) := by ac_rfl
  have heq2 : 2 * a * b * μ (unionRow2 R1 R2) = 2 * (a * b * μ (unionRow2 R1 R2)) := by ac_rfl
  rw [heq1, heq2]
  omega

/-- Every degree-≤2 moment satisfies `0 ≤ μ(I) ≤ D` (principal minor on `{∅, I}`). -/
theorem FeasibleL2.row_bounds {N D : Nat} {μ : Supp4 → Int} (h : FeasibleL2 N D μ)
    {I : Row2} (hI : I.valid N) :
    0 ≤ μ (Supp4.ofRow2 I) ∧ μ (Supp4.ofRow2 I) ≤ (D : Int) := by
  by_cases hem : I = .empty
  · subst hem
    have hD := h.D_pos
    simp only [Supp4.ofRow2, h.norm]
    omega
  · have h2x2 : ∀ a b : Int,
        0 ≤ a * a * (D : Int) + 2 * a * b * μ (Supp4.ofRow2 I) + b * b * μ (Supp4.ofRow2 I) := by
      intro a b
      have hq := h.psd (fun K => (if K = .empty then a else 0) + (if K = I then b else 0))
      rw [quadL2_two_point (R1 := .empty) (R2 := I) μ trivial hI (fun hc => hem hc.symm) a b,
          Supp4.ofRow2, h.norm, unionRow2_empty_left hI] at hq
      exact hq
    obtain ⟨_, hnn, hsq⟩ := int_psd_2x2 h2x2
    refine ⟨hnn, ?_⟩
    by_cases hle : μ (Supp4.ofRow2 I) ≤ (D : Int)
    · exact hle
    · exfalso
      have hpos : 0 < μ (Supp4.ofRow2 I) := by have := h.D_pos; omega
      have hgt : (D : Int) + 1 ≤ μ (Supp4.ofRow2 I) := by omega
      have hm := Int.mul_le_mul_of_nonneg_right hgt (show (0 : Int) ≤ μ (Supp4.ofRow2 I) by omega)
      rw [Int.add_mul, Int.one_mul] at hm
      have hcomm : (D : Int) * μ (Supp4.ofRow2 I) = μ (Supp4.ofRow2 I) * (D : Int) := Int.mul_comm _ _
      omega

/-- Cauchy-Schwarz for moments: `μ(I ∪ J)^2 ≤ μ(I) μ(J)` for all valid `I, J`. -/
theorem FeasibleL2.cauchy_schwarz {N D : Nat} {μ : Supp4 → Int} (h : FeasibleL2 N D μ)
    {I J : Row2} (hI : I.valid N) (hJ : J.valid N) :
    μ (unionRow2 I J) * μ (unionRow2 I J) ≤ μ (Supp4.ofRow2 I) * μ (Supp4.ofRow2 J) := by
  by_cases heq : I = J
  · subst heq
    rw [unionRow2_self hI]
    exact Int.le_refl _
  · have h2x2 : ∀ a b : Int,
        0 ≤ a * a * μ (Supp4.ofRow2 I) + 2 * a * b * μ (unionRow2 I J) + b * b * μ (Supp4.ofRow2 J) := by
      intro a b
      have hq := h.psd (fun K => (if K = I then a else 0) + (if K = J then b else 0))
      rw [quadL2_two_point μ hI hJ heq a b] at hq
      exact hq
    exact (int_psd_2x2 h2x2).2.2

private theorem abs_le_of_sq_le {x D : Int} (hD : 0 ≤ D) (hsq : x * x ≤ D * D) :
    -D ≤ x ∧ x ≤ D := by
  constructor
  · by_cases hok : -D ≤ x
    · exact hok
    · exfalso
      have h1 : D + 1 ≤ -x := by omega
      have h2 := Int.mul_le_mul_of_nonneg_left h1 (show (0 : Int) ≤ D + 1 by omega)
      have h3 := Int.mul_le_mul_of_nonneg_right h1 (show (0 : Int) ≤ -x by omega)
      have h4 : (-x) * (-x) = x * x := Int.neg_mul_neg x x
      have h5 : (D + 1) * (D + 1) = D * D + 2 * D + 1 := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
      omega
  · by_cases hok : x ≤ D
    · exact hok
    · exfalso
      have h1 : D + 1 ≤ x := by omega
      have h2 := Int.mul_le_mul_of_nonneg_left h1 (show (0 : Int) ≤ D + 1 by omega)
      have h3 := Int.mul_le_mul_of_nonneg_right h1 (show (0 : Int) ≤ x by omega)
      have h5 : (D + 1) * (D + 1) = D * D + 2 * D + 1 := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
      omega

/-- Every valid degree-≤4 moment satisfies `|μ(S)| ≤ D` (`-D ≤ μ S ∧ μ S ≤ D`). -/
theorem FeasibleL2.abs_le_D {N D : Nat} {μ : Supp4 → Int} (h : FeasibleL2 N D μ)
    {S : Supp4} (hS : S.valid N) :
    -(D : Int) ≤ μ S ∧ μ S ≤ (D : Int) := by
  have hDnn : (0 : Int) ≤ (D : Int) := by have := h.D_pos; omega
  cases S with
  | s0 => rw [h.norm]; omega
  | s1 a =>
    have ⟨h1, h2⟩ := h.row_bounds (I := .one a) hS
    simp only [Supp4.ofRow2] at h1 h2
    exact ⟨by omega, h2⟩
  | s2 a b =>
    have ⟨h1, h2⟩ := h.row_bounds (I := .two a b) hS
    simp only [Supp4.ofRow2] at h1 h2
    exact ⟨by omega, h2⟩
  | s3 a b c =>
    dsimp [Supp4.valid] at hS
    have hI : (Row2.two a b).valid N := ⟨hS.1, by omega⟩
    have hJ : (Row2.one c).valid N := hS.2.2
    have hun : unionRow2 (.two a b) (.one c) = .s3 a b c := by
      have h1 : ¬ c < a := by omega
      have h2 : c ≠ a := by omega
      have h3 : ¬ c < b := by omega
      have h4 : c ≠ b := by omega
      simp [unionRow2, Supp4.ofRow2, Supp4.insert, h1, h2, h3, h4]
    have hcs := h.cauchy_schwarz hI hJ
    rw [hun] at hcs
    have ⟨hI0, hID⟩ := h.row_bounds hI
    have ⟨hJ0, hJD⟩ := h.row_bounds hJ
    have hprod : μ (Supp4.ofRow2 (.two a b)) * μ (Supp4.ofRow2 (.one c)) ≤ (D : Int) * (D : Int) :=
      Int.le_trans (Int.mul_le_mul_of_nonneg_left hJD hI0) (Int.mul_le_mul_of_nonneg_right hID hDnn)
    exact abs_le_of_sq_le hDnn (Int.le_trans hcs hprod)
  | s4 a b c d =>
    dsimp [Supp4.valid] at hS
    have hI : (Row2.two a b).valid N := ⟨hS.1, by omega⟩
    have hJ : (Row2.two c d).valid N := ⟨hS.2.2.1, hS.2.2.2⟩
    have hun : unionRow2 (.two a b) (.two c d) = .s4 a b c d := by
      have h1 : ¬ c < a := by omega
      have h2 : c ≠ a := by omega
      have h3 : ¬ c < b := by omega
      have h4 : c ≠ b := by omega
      have h5 : ¬ d < a := by omega
      have h6 : d ≠ a := by omega
      have h7 : ¬ d < b := by omega
      have h8 : d ≠ b := by omega
      have h9 : ¬ d < c := by omega
      have h10 : d ≠ c := by omega
      simp [unionRow2, Supp4.ofRow2, Supp4.insert, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    have hcs := h.cauchy_schwarz hI hJ
    rw [hun] at hcs
    have ⟨hI0, hID⟩ := h.row_bounds hI
    have ⟨hJ0, hJD⟩ := h.row_bounds hJ
    have hprod : μ (Supp4.ofRow2 (.two a b)) * μ (Supp4.ofRow2 (.two c d)) ≤ (D : Int) * (D : Int) :=
      Int.le_trans (Int.mul_le_mul_of_nonneg_left hJD hI0) (Int.mul_le_mul_of_nonneg_right hID hDnn)
    exact abs_le_of_sq_le hDnn (Int.le_trans hcs hprod)

/-- Integer absolute value. -/
def intAbs (x : Int) : Int := if x < 0 then -x else x

theorem mul_moment_le_abs {N D : Nat} {μ : Supp4 → Int} (h : FeasibleL2 N D μ)
    (c : Int) {S : Supp4} (hS : S.valid N) :
    c * μ S ≤ intAbs c * (D : Int) := by
  have ⟨hlo, hhi⟩ := h.abs_le_D hS
  unfold intAbs
  by_cases hneg : c < 0
  · simp only [hneg, ↓reduceIte]
    have hpos : 0 ≤ -c := by omega
    have h1 : -(μ S) ≤ (D : Int) := by omega
    have hm := Int.mul_le_mul_of_nonneg_left h1 hpos
    rw [Int.neg_mul_neg] at hm
    exact hm
  · simp only [hneg, ↓reduceIte]
    exact Int.mul_le_mul_of_nonneg_left hhi (by omega)

/-- `L_2(1) ≤ 1`. -/
theorem l2_unit_upper {D : Nat} {μ : Supp4 → Int} (h : FeasibleL2 1 D μ) :
    sumObj 1 μ ≤ (D : Int) := by
  have h0 := (h.row_bounds (I := .one 0) (by decide : (0 : Nat) < 1)).2
  simp only [sumObj, sumRange, Int.zero_add]
  exact h0

/-! ### 4. Integral Feasibility, Restriction, Subadditivity, and Monotonicity -/

/-- Decidable check that a Boolean indicator `p` on `[0, N)` avoids 3-APs. -/
def is3APFreeBool (N : Nat) (p : Nat → Bool) : Bool :=
  (List.range N).all (fun a =>
    (List.range N).all (fun d =>
      if 0 < d ∧ a + 2 * d < N then
        !(p a && p (a + d) && p (a + 2 * d))
      else true))

/-- Rank-1 integral feasibility: every 3-AP-free indicator `p` on `[0, N)` defines a
    `FeasibleL2 N 1` moment vector `μ_p(S) = 1_{S ⊆ p}` with objective `∑_{i < N} 1_{p i}`. -/
theorem integral_L2_feasible {N : Nat} {p : Nat → Bool}
    (hfree : is3APFreeBool N p = true) :
    FeasibleL2 N 1 (fun S => if S.allSat p then 1 else 0) := by
  have hnoap : ∀ x y z, x < y → y < z → z < N → x + z = 2 * y →
      ¬ (p x = true ∧ p y = true ∧ p z = true) := by
    unfold is3APFreeBool at hfree
    simp only [List.all_eq_true, List.mem_range] at hfree
    intro x y z hxy hyz hz heq ⟨h1, h2, h3⟩
    have hd : 0 < y - x := by omega
    have hlt : x + 2 * (y - x) < N := by omega
    have hchk := hfree x (by omega) (y - x) (by omega)
    have hcond : 0 < y - x ∧ x + 2 * (y - x) < N := ⟨hd, hlt⟩
    rw [ite_eq_left hcond] at hchk
    have e1 : x + (y - x) = y := by omega
    have e2 : x + 2 * (y - x) = z := by omega
    rw [e1, e2, h1, h2, h3] at hchk
    cases hchk
  refine
    { D_pos := by decide
      norm := rfl
      ap_zero := ?_
      psd := ?_ }
  · intro S hS hap
    cases S with
    | s0 | s1 _ | s2 _ _ => simp [Supp4.has3AP] at hap
    | s3 a b c =>
      dsimp [Supp4.valid] at hS
      simp only [Supp4.has3AP, beq_iff_eq] at hap
      have hno := hnoap a b c hS.1 hS.2.1 hS.2.2 hap
      have hfalse : (Supp4.s3 a b c).allSat p = false := by
        simp only [Supp4.allSat]
        cases h1 : p a <;> cases h2 : p b <;> cases h3 : p c
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · exact False.elim (hno ⟨h1, h2, h3⟩)
      rw [hfalse]; rfl
    | s4 a b c d =>
      dsimp [Supp4.valid] at hS
      simp only [Supp4.has3AP, Bool.or_eq_true, beq_iff_eq] at hap
      have hfalse : (Supp4.s4 a b c d).allSat p = false := by
        simp only [Supp4.allSat]
        cases h1 : p a
        · rfl
        · cases h2 : p b
          · rfl
          · cases h3 : p c
            · rfl
            · cases h4 : p d
              · rfl
              · exfalso
                rcases hap with ((h | h) | h) | h
                · exact hnoap a b c hS.1 hS.2.1 (by omega) h ⟨h1, h2, h3⟩
                · exact hnoap a b d hS.1 (by omega) hS.2.2.2 h ⟨h1, h2, h4⟩
                · exact hnoap a c d (by omega) hS.2.2.1 hS.2.2.2 h ⟨h1, h3, h4⟩
                · exact hnoap b c d hS.2.1 hS.2.2.1 hS.2.2.2 h ⟨h2, h3, h4⟩
      rw [hfalse]; rfl
  · intro v
    unfold quadL2
    let ind : Row2 → Int := fun I => if I.allSat p then 1 else 0
    have hprod : ∀ I J,
        v I * v J * (if (unionRow2 I J).allSat p then (1 : Int) else 0) =
        (v I * ind I) * (v J * ind J) := by
      intro I J
      rw [unionRow2_allSat]
      dsimp only [ind]
      cases I.allSat p <;> cases J.allSat p <;> simp
    have heq :
        sumRows N (fun I => sumRows N (fun J =>
          v I * v J * (if (unionRow2 I J).allSat p then (1 : Int) else 0))) =
        sumRows N (fun I => v I * ind I) * sumRows N (fun I => v I * ind I) := by
      rw [sumRows_congr (fun I _ => sumRows_congr (fun J _ => hprod I J))]
      exact sumRows_mul_sumRows N (fun I => v I * ind I) (fun J => v J * ind J)
    rw [heq]
    exact sq_nonneg _

theorem sumRows_prefix_zero (a b : Nat) (f : Row2 → Int) :
    sumRows (a + b) (fun I => if I.allLt a then f I else 0) = sumRows a f := by
  unfold sumRows
  have h1 : sumRange (a + b) (fun i => if (Row2.one i).allLt a then f (.one i) else 0) =
      sumRange a (fun i => f (.one i)) := by
    rw [sumRange_add]
    have hL : sumRange a (fun i => if (Row2.one i).allLt a then f (.one i) else 0) =
        sumRange a (fun i => f (.one i)) :=
      sumRange_congr (fun i hi => by simp [Row2.allLt, hi])
    have hR : sumRange b (fun i => if (Row2.one (a + i)).allLt a then f (.one (a + i)) else 0) = 0 :=
      sumRange_eq_zero (fun i _ => by
        have : ¬ a + i < a := by omega
        simp [Row2.allLt, this])
    rw [hL, hR, Int.add_zero]
  have h2 : sumPairs (a + b) (fun i j => if (Row2.two i j).allLt a then f (.two i j) else 0) =
      sumPairs a (fun i j => f (.two i j)) := by
    unfold sumPairs
    rw [sumRange_add]
    have hL : sumRange a (fun j => sumRange j (fun i =>
        if (Row2.two i j).allLt a then f (.two i j) else 0)) =
        sumRange a (fun j => sumRange j (fun i => f (.two i j))) :=
      sumRange_congr (fun j hj => sumRange_congr (fun i hi => by
        have hi' : i < a := by omega
        simp [Row2.allLt, hi', hj]))
    have hR : sumRange b (fun j => sumRange (a + j) (fun i =>
        if (Row2.two i (a + j)).allLt a then f (.two i (a + j)) else 0)) = 0 :=
      sumRange_eq_zero (fun j _ => sumRange_eq_zero (fun i _ => by
        have : ¬ a + j < a := by omega
        simp [Row2.allLt, this]))
    rw [hL, hR, Int.add_zero]
  rw [h1, h2]; rfl

/-- Left interval restriction `[0, a) ⊆ [0, a + b)`. -/
theorem FeasibleL2.restrictLeft {a b D : Nat} {μ : Supp4 → Int}
    (h : FeasibleL2 (a + b) D μ) :
    FeasibleL2 a D μ := by
  refine
    { D_pos := h.D_pos
      norm := h.norm
      ap_zero := fun S hS hap => by
        apply h.ap_zero S _ hap
        cases S <;> dsimp [Supp4.valid] at hS ⊢ <;> omega
      psd := fun v => ?_ }
  let v' : Row2 → Int := fun I => if I.allLt a then v I else 0
  have hq := h.psd v'
  unfold quadL2 at hq ⊢
  have hinner : ∀ I, I.valid (a + b) →
      sumRows (a + b) (fun J => v' I * v' J * μ (unionRow2 I J)) =
      if I.allLt a then sumRows a (fun J => v I * v J * μ (unionRow2 I J)) else 0 := by
    intro I _
    by_cases hI : I.allLt a = true
    · rw [ite_eq_left hI]
      have hc : ∀ J, J.valid (a + b) →
          v' I * v' J * μ (unionRow2 I J) =
          if J.allLt a then v I * v J * μ (unionRow2 I J) else 0 := by
        intro J _
        dsimp only [v']
        cases hJ : J.allLt a <;> simp [hI]
      rw [sumRows_congr hc, sumRows_prefix_zero]
    · rw [ite_eq_right hI]
      have hz : ∀ J, J.valid (a + b) → v' I * v' J * μ (unionRow2 I J) = 0 := by
        intro J _; dsimp only [v']; simp [hI]
      rw [sumRows_congr hz]
      unfold sumRows sumPairs
      simp [sumRange_eq_zero]
  rw [sumRows_congr hinner, sumRows_prefix_zero] at hq
  exact hq

theorem sumRows_suffix_shift (a b : Nat) (f : Row2 → Int) :
    sumRows (a + b) (fun I => match I.unshift a with | some I0 => f I0 | none => 0) =
      sumRows b f := by
  unfold sumRows
  have h1 : sumRange (a + b) (fun i =>
      match (Row2.one i).unshift a with | some I0 => f I0 | none => 0) =
      sumRange b (fun i => f (.one i)) := by
    rw [sumRange_add]
    have hL : sumRange a (fun i =>
        match (Row2.one i).unshift a with | some I0 => f I0 | none => 0) = 0 :=
      sumRange_eq_zero (fun i hi => by
        have : ¬ a ≤ i := by omega
        simp [Row2.unshift, this])
    have hR : sumRange b (fun i =>
        match (Row2.one (a + i)).unshift a with | some I0 => f I0 | none => 0) =
        sumRange b (fun i => f (.one i)) :=
      sumRange_congr (fun i _ => by
        have hle : a ≤ a + i := by omega
        have hsub : a + i - a = i := by omega
        simp [Row2.unshift, hle, hsub])
    rw [hL, hR, Int.zero_add]
  have h2 : sumPairs (a + b) (fun i j =>
      match (Row2.two i j).unshift a with | some I0 => f I0 | none => 0) =
      sumPairs b (fun i j => f (.two i j)) := by
    unfold sumPairs
    rw [sumRange_add]
    have hL : sumRange a (fun j => sumRange j (fun i =>
        match (Row2.two i j).unshift a with | some I0 => f I0 | none => 0)) = 0 :=
      sumRange_eq_zero (fun j hj => sumRange_eq_zero (fun i hi => by
        have : ¬ a ≤ i := by omega
        simp [Row2.unshift, this]))
    have hR : sumRange b (fun j => sumRange (a + j) (fun i =>
        match (Row2.two i (a + j)).unshift a with | some I0 => f I0 | none => 0)) =
        sumRange b (fun j => sumRange j (fun i => f (.two i j))) := by
      apply sumRange_congr; intro j _
      rw [sumRange_add]
      have hRL : sumRange a (fun i =>
          match (Row2.two i (a + j)).unshift a with | some I0 => f I0 | none => 0) = 0 :=
        sumRange_eq_zero (fun i hi => by
          have : ¬ a ≤ i := by omega
          simp [Row2.unshift, this])
      have hRR : sumRange j (fun i =>
          match (Row2.two (a + i) (a + j)).unshift a with | some I0 => f I0 | none => 0) =
          sumRange j (fun i => f (.two i j)) :=
        sumRange_congr (fun i _ => by
          have hle : a ≤ a + i := by omega
          have h1 : a + i - a = i := by omega
          have h2 : a + j - a = j := by omega
          simp [Row2.unshift, hle, h1, h2])
      rw [hRL, hRR, Int.zero_add]
    rw [hL, hR, Int.zero_add]
  rw [h1, h2]; rfl

private theorem shift_unshift_eq {a b : Nat} {I I0 : Row2} (hI : I.valid (a + b))
    (hu : I.unshift a = some I0) : I0.shift a = I := by
  cases I with
  | empty => simp [Row2.unshift] at hu; subst hu; rfl
  | one i =>
    simp only [Row2.unshift] at hu
    split at hu
    · rename_i hle
      injection hu with hu; subst hu
      simp [Row2.shift]; omega
    · cases hu
  | two i j =>
    dsimp [Row2.valid] at hI
    simp only [Row2.unshift] at hu
    split at hu
    · rename_i hle
      injection hu with hu; subst hu
      simp [Row2.shift]; omega
    · cases hu

/-- Right translated interval restriction `[a, a + b) ⊆ [0, a + b)`. -/
theorem FeasibleL2.restrictRight {a b D : Nat} {μ : Supp4 → Int}
    (h : FeasibleL2 (a + b) D μ) :
    FeasibleL2 b D (fun S => μ (S.shift a)) := by
  refine
    { D_pos := h.D_pos
      norm := h.norm
      ap_zero := fun S hS hap => by
        apply h.ap_zero (S.shift a)
        · cases S <;> dsimp [Supp4.valid, Supp4.shift] at hS ⊢ <;> omega
        · rw [Supp4.shift_has3AP]; exact hap
      psd := fun v => ?_ }
  let v' : Row2 → Int := fun I => match I.unshift a with | some I0 => v I0 | none => 0
  have hq := h.psd v'
  unfold quadL2 at hq ⊢
  have hinner : ∀ I, I.valid (a + b) →
      sumRows (a + b) (fun J => v' I * v' J * μ (unionRow2 I J)) =
      match I.unshift a with
      | some I0 => sumRows b (fun J0 => v I0 * v J0 * μ ((unionRow2 I0 J0).shift a))
      | none => 0 := by
    intro I hI
    cases huI : I.unshift a with
    | none =>
      have hz : ∀ J, J.valid (a + b) → v' I * v' J * μ (unionRow2 I J) = 0 := by
        intro J _; dsimp only [v']; simp [huI]
      rw [sumRows_congr hz]
      unfold sumRows sumPairs
      simp [sumRange_eq_zero]
    | some I0 =>
      have hIs : I0.shift a = I := shift_unshift_eq (b := b) hI huI
      have hc : ∀ J, J.valid (a + b) →
          v' I * v' J * μ (unionRow2 I J) =
          match J.unshift a with
          | some J0 => v I0 * v J0 * μ ((unionRow2 I0 J0).shift a)
          | none => 0 := by
        intro J hJ
        dsimp only [v']
        rw [huI]
        cases huJ : J.unshift a with
        | none => simp
        | some J0 =>
          have hJs : J0.shift a = J := shift_unshift_eq (b := b) hJ huJ
          rw [← hIs, ← hJs, unionRow2_shift]
      rw [sumRows_congr hc, sumRows_suffix_shift]
  rw [sumRows_congr hinner, sumRows_suffix_shift] at hq
  exact hq

/-- Zero-padding monotonicity: extending a feasible moment on `[0, N)` by `0` outside `[0, N)`
    gives a feasible moment on `[0, M)` for any `N ≤ M` with identical objective. -/
theorem FeasibleL2.extendZero {N M D : Nat} {μ : Supp4 → Int}
    (h : FeasibleL2 N D μ) (hNM : N ≤ M) :
    FeasibleL2 M D (fun S => if S.allLt N then μ S else 0) := by
  refine
    { D_pos := h.D_pos
      norm := by simp [Supp4.allLt, h.norm]
      ap_zero := fun S hS hap => by
        by_cases hlt : S.allLt N = true
        · simp only [hlt, ↓reduceIte]
          apply h.ap_zero S _ hap
          cases S <;> simp [Supp4.allLt, Supp4.valid] at hlt hS ⊢ <;> omega
        · simp [hlt]
      psd := fun v => ?_ }
  unfold quadL2
  have hM : M = N + (M - N) := by omega
  rw [hM]
  have hinner : ∀ I, I.valid (N + (M - N)) →
      sumRows (N + (M - N)) (fun J =>
        v I * v J * (if (unionRow2 I J).allLt N then μ (unionRow2 I J) else 0)) =
      if I.allLt N then sumRows N (fun J => v I * v J * μ (unionRow2 I J)) else 0 := by
    intro I _
    by_cases hI : I.allLt N = true
    · simp only [hI, ↓reduceIte]
      have hc : ∀ J, J.valid (N + (M - N)) →
          v I * v J * (if (unionRow2 I J).allLt N then μ (unionRow2 I J) else 0) =
          if J.allLt N then v I * v J * μ (unionRow2 I J) else 0 := by
        intro J _
        rw [unionRow2_allLt, hI, Bool.true_and]
        cases J.allLt N <;> simp
      rw [sumRows_congr hc, sumRows_prefix_zero]
    · rw [ite_eq_right hI]
      have hIf : I.allLt N = false := Bool.eq_false_iff.mpr hI
      have hz : ∀ J, J.valid (N + (M - N)) →
          v I * v J * (if (unionRow2 I J).allLt N then μ (unionRow2 I J) else 0) = 0 := by
        intro J _
        rw [unionRow2_allLt, hIf, Bool.false_and]
        simp
      rw [sumRows_congr hz]
      unfold sumRows sumPairs
      simp [sumRange_eq_zero]
  rw [sumRows_congr hinner, sumRows_prefix_zero]
  exact h.psd v

theorem sumObj_extendZero {N M : Nat} (μ : Supp4 → Int) (hNM : N ≤ M) :
    sumObj M (fun S => if S.allLt N then μ S else 0) = sumObj N μ := by
  unfold sumObj
  have hM : M = N + (M - N) := by omega
  rw [hM, sumRange_add]
  have hL : sumRange N (fun i => if (Supp4.s1 i).allLt N then μ (.s1 i) else 0) =
      sumRange N (fun i => μ (.s1 i)) :=
    sumRange_congr (fun i hi => by simp [Supp4.allLt, hi])
  have hR : sumRange (M - N) (fun i => if (Supp4.s1 (N + i)).allLt N then μ (.s1 (N + i)) else 0) = 0 :=
    sumRange_eq_zero (fun i _ => by
      have : ¬ N + i < N := by omega
      simp [Supp4.allLt, this])
  rw [hL, hR, Int.add_zero]

/-- Universal scaled upper bound on `L_2(N)`: `Q * sumObj N μ ≤ C * D`. -/
def L2Upper (Q : Int) (N : Nat) (C : Int) : Prop :=
  ∀ (D : Nat) (μ : Supp4 → Int), FeasibleL2 N D μ → Q * sumObj N μ ≤ C * (D : Int)

/-- Subadditivity of `L_2`: `L_2(a + b) ≤ L_2(a) + L_2(b)`. -/
theorem L2_subadditive {Q : Int} {a b : Nat} {Ca Cb : Int}
    (ha : L2Upper Q a Ca) (hb : L2Upper Q b Cb) :
    L2Upper Q (a + b) (Ca + Cb) := by
  intro D μ h
  have hL := ha D μ h.restrictLeft
  have hR := hb D (fun S => μ (S.shift a)) h.restrictRight
  have hsp : sumObj (a + b) μ = sumObj a μ + sumObj b (fun S => μ (S.shift a)) := by
    unfold sumObj
    rw [sumRange_add]
    rfl
  rw [hsp, Int.mul_add, Int.add_mul]
  omega

/-- Monotonicity of `L_2`: if `N ≤ M` then `L_2(N) ≤ L_2(M)`. -/
theorem L2_mono {Q : Int} {N M : Nat} {C : Int}
    (hNM : N ≤ M) (hM : L2Upper Q M C) :
    L2Upper Q N C := by
  intro D μ h
  have hext := hM D (fun S => if S.allLt N then μ S else 0) (h.extendZero hNM)
  rw [sumObj_extendZero μ hNM] at hext
  exact hext

theorem l2Upper_1 {Q : Int} (hQ : 0 ≤ Q) : L2Upper Q 1 Q := by
  intro D μ h
  exact Int.mul_le_mul_of_nonneg_left (l2_unit_upper h) hQ

/-! ### 5. Exact Gram Certificate Engine and Unconditional Soundness (`lasserre2_gram_sound`) -/

/-- Exact integer inner product of two factor rows (zero-padded if lengths differ). -/
def dotList : List Int → List Int → Int
  | x :: xs, y :: ys => x * y + dotList xs ys
  | _, _ => 0

theorem dotList_comm (xs ys : List Int) : dotList xs ys = dotList ys xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys => simp only [dotList, Int.mul_comm x y, ih ys]

theorem dotList_eq_sumRange_getD (xs ys : List Int) (K : Nat) (hK : xs.length ≤ K) :
    dotList xs ys = sumRange K (fun k => xs.getD k 0 * ys.getD k 0) := by
  induction xs generalizing ys K with
  | nil =>
    simp only [dotList]
    symm
    exact sumRange_eq_zero (fun k _ => by simp [List.getD])
  | cons x xs ih =>
    cases K with
    | zero => simp at hK
    | succ k =>
      rw [sumRange_succ_shift]
      cases ys with
      | nil =>
        simp only [dotList, List.getD, List.getElem?_nil, Option.getD_none, Int.mul_zero, Int.zero_add]
        symm
        exact sumRange_eq_zero (fun i _ => by simp)
      | cons y ys =>
        simp only [dotList, List.getD, List.getElem?_cons_zero, Option.getD_some,
          List.getElem?_cons_succ]
        congr 1
        exact ih ys k (by simp at hK; omega)

/-- Gram matrix entry `G(I, J) = ∑_k F_{I,k} F_{J,k}` induced by factor rows `F : Row2 → List Int`. -/
def gram (F : Row2 → List Int) (I J : Row2) : Int :=
  dotList (F I) (F J)

theorem gram_symm (F : Row2 → List Int) (I J : Row2) : gram F I J = gram F J I :=
  dotList_comm (F I) (F J)

private def maxRange (N : Nat) (f : Nat → Nat) : Nat :=
  match N with
  | 0 => 0
  | n + 1 => Nat.max (maxRange n f) (f n)

private theorem le_maxRange {N i : Nat} (hi : i < N) (f : Nat → Nat) :
    f i ≤ maxRange N f := by
  induction N with
  | zero => omega
  | succ n ih =>
    simp only [maxRange]
    by_cases he : i = n
    · subst he; exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

private def maxRowLen (N : Nat) (F : Row2 → List Int) : Nat :=
  Nat.max (F .empty).length
    (Nat.max (maxRange N (fun i => (F (.one i)).length))
      (maxRange N (fun b => maxRange b (fun a => (F (.two a b)).length))))

private theorem le_maxRowLen {N : Nat} (F : Row2 → List Int) {I : Row2} (hI : I.valid N) :
    (F I).length ≤ maxRowLen N F := by
  unfold maxRowLen
  cases I with
  | empty => exact Nat.le_max_left _ _
  | one i =>
    exact Nat.le_trans (le_maxRange hI (fun k => (F (.one k)).length))
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  | two a b =>
    dsimp [Row2.valid] at hI
    have h1 := le_maxRange hI.1 (fun x => (F (.two x b)).length)
    have h2 := le_maxRange hI.2 (fun y => maxRange y (fun x => (F (.two x y)).length))
    exact Nat.le_trans (Nat.le_trans h1 h2)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))

/-- PSD inner product nonnegativity: `⟨F F^T, M_2(μ)⟩ ≥ 0` for every `FeasibleL2 N D μ`
    and ANY factor map `F : Row2 → List Int`. -/
theorem quadL2_gram_nonneg {N D : Nat} {μ : Supp4 → Int}
    (h : FeasibleL2 N D μ) (F : Row2 → List Int) :
    0 ≤ sumRows N (fun I => sumRows N (fun J => gram F I J * μ (unionRow2 I J))) := by
  let K := maxRowLen N F
  have hrew :
      sumRows N (fun I => sumRows N (fun J => gram F I J * μ (unionRow2 I J))) =
      sumRange K (fun k => quadL2 N μ (fun I => (F I).getD k 0)) := by
    have h1 : ∀ I, I.valid N →
        sumRows N (fun J => gram F I J * μ (unionRow2 I J)) =
        sumRange K (fun k => sumRows N (fun J =>
          (F I).getD k 0 * (F J).getD k 0 * μ (unionRow2 I J))) := by
      intro I hI
      have hlen : (F I).length ≤ K := le_maxRowLen F hI
      have h2 : ∀ J, J.valid N →
          gram F I J * μ (unionRow2 I J) =
          sumRange K (fun k => (F I).getD k 0 * (F J).getD k 0 * μ (unionRow2 I J)) := by
        intro J _
        unfold gram
        rw [dotList_eq_sumRange_getD (F I) (F J) K hlen, ← sumRange_mul_right]
      rw [sumRows_congr h2, sumRows_swap_sumRange]
    rw [sumRows_congr h1, sumRows_swap_sumRange]
    rfl
  rw [hrew]
  exact sumRange_nonneg (fun k _ => h.psd (fun I => (F I).getD k 0))

/-- Closed-form support coefficients `c(S)` of `∑_{I, J ∈ R(N)} G(I, J) μ(I ∪ J)`
    for any symmetric `G : Row2 → Row2 → Int`. -/
def coeff0 (G : Row2 → Row2 → Int) : Int :=
  G .empty .empty

def coeff1 (G : Row2 → Row2 → Int) (a : Nat) : Int :=
  2 * G .empty (.one a) + G (.one a) (.one a)

def coeff2 (G : Row2 → Row2 → Int) (a b : Nat) : Int :=
  2 * G .empty (.two a b) +
  2 * G (.one a) (.one b) +
  2 * G (.one a) (.two a b) +
  2 * G (.one b) (.two a b) +
  G (.two a b) (.two a b)

def coeff3 (G : Row2 → Row2 → Int) (a b c : Nat) : Int :=
  2 * (G (.one a) (.two b c) +
       G (.one b) (.two a c) +
       G (.one c) (.two a b) +
       G (.two a b) (.two a c) +
       G (.two a b) (.two b c) +
       G (.two a c) (.two b c))

def coeff4 (G : Row2 → Row2 → Int) (a b c d : Nat) : Int :=
  2 * (G (.two a b) (.two c d) +
       G (.two a c) (.two b d) +
       G (.two a d) (.two b c))

/-! #### Exact Algebraic Regrouping of `∑_{I,J ∈ R(N)} G(I,J) μ(I ∪ J)` -/

private theorem block_one_one {N : Nat} (G : Row2 → Row2 → Int) (μ : Supp4 → Int)
    (hsym : ∀ I J, I.valid N → J.valid N → G I J = G J I) :
    sumRange N (fun i => sumRange N (fun j => G (.one i) (.one j) * μ (unionRow2 (.one i) (.one j)))) =
      sumRange N (fun a => G (.one a) (.one a) * μ (.s1 a)) +
      sumPairs N (fun a b => 2 * G (.one a) (.one b) * μ (.s2 a b)) := by
  have hsplit : ∀ i, i < N →
      sumRange N (fun j => G (.one i) (.one j) * μ (unionRow2 (.one i) (.one j))) =
      G (.one i) (.one i) * μ (.s1 i) +
      sumRange N (fun j => if i < j then G (.one i) (.one j) * μ (.s2 i j) else 0) +
      sumRange N (fun j => if j < i then G (.one j) (.one i) * μ (.s2 j i) else 0) := by
    intro i hi
    have hpt : ∀ j, j < N →
        G (.one i) (.one j) * μ (unionRow2 (.one i) (.one j)) =
        (if j = i then G (.one i) (.one i) * μ (.s1 i) else 0) +
        (if i < j then G (.one i) (.one j) * μ (.s2 i j) else 0) +
        (if j < i then G (.one j) (.one i) * μ (.s2 j i) else 0) := by
      intro j hj
      by_cases h1 : j = i
      · subst h1; simp [unionRow2, Supp4.ofRow2, Supp4.insert]
      · by_cases h2 : i < j
        · have h3 : ¬ j < i := by omega
          simp [h1, h2, h3, unionRow2, Supp4.ofRow2, Supp4.insert]
        · have h3 : j < i := by omega
          have hG := hsym (.one i) (.one j) hi hj
          simp [h1, h2, h3, hG, unionRow2, Supp4.ofRow2, Supp4.insert]
    rw [sumRange_congr hpt, sumRange_add_fn, sumRange_add_fn, sumRange_single hi]
  rw [sumRange_congr hsplit, sumRange_add_fn, sumRange_add_fn]
  have hsw :
      sumRange N (fun i => sumRange N (fun j => if j < i then G (.one j) (.one i) * μ (.s2 j i) else 0)) =
      sumRange N (fun a => sumRange N (fun b => if a < b then G (.one a) (.one b) * μ (.s2 a b) else 0)) :=
    sumRange_swap N N _
  rw [hsw, ← sumPairs_eq_sumRange, Int.add_assoc, ← sumPairs_add_fn]
  have hc : sumPairs N (fun a b =>
      G (.one a) (.one b) * μ (.s2 a b) + G (.one a) (.one b) * μ (.s2 a b)) =
      sumPairs N (fun a b => 2 * G (.one a) (.one b) * μ (.s2 a b)) :=
    sumPairs_congr (fun a b _ _ => by rw [Int.mul_assoc]; omega)
  rw [hc]

private theorem block_one_two {N : Nat} (G : Row2 → Row2 → Int) (μ : Supp4 → Int) :
    sumRange N (fun x => sumPairs N (fun a b =>
      G (.one x) (.two a b) * μ (unionRow2 (.one x) (.two a b)))) =
      sumPairs N (fun a b => (G (.one a) (.two a b) + G (.one b) (.two a b)) * μ (.s2 a b)) +
      sumTriples N (fun a b c =>
        (G (.one a) (.two b c) + G (.one b) (.two a c) + G (.one c) (.two a b)) * μ (.s3 a b c)) := by
  have hrew :
      sumRange N (fun x => sumPairs N (fun a b =>
        G (.one x) (.two a b) * μ (unionRow2 (.one x) (.two a b)))) =
      sumRange N (fun x => sumRange N (fun a => sumRange N (fun b =>
        if a < b then G (.one x) (.two a b) * μ (unionRow2 (.one x) (.two a b)) else 0))) :=
    sumRange_congr (fun x _ => sumPairs_eq_sumRange N _)
  rw [hrew]
  -- Split the 5 disjoint orderings of x relative to a < b
  have h5 : ∀ x a b,
      (if a < b then G (.one x) (.two a b) * μ (unionRow2 (.one x) (.two a b)) else 0) =
      (if a < b ∧ x = a then G (.one a) (.two a b) * μ (.s2 a b) else 0) +
      (if a < b ∧ x = b then G (.one b) (.two a b) * μ (.s2 a b) else 0) +
      (if x < a ∧ a < b then G (.one x) (.two a b) * μ (.s3 x a b) else 0) +
      (if a < x ∧ x < b then G (.one x) (.two a b) * μ (.s3 a x b) else 0) +
      (if a < b ∧ b < x then G (.one x) (.two a b) * μ (.s3 a b x) else 0) := by
    intro x a b
    by_cases hab : a < b
    · by_cases h1 : x < a
      · have : ¬ a < x := by omega
        have : x ≠ a := by omega
        have : x ≠ b := by omega
        have : ¬ b < x := by omega
        have hun : unionRow2 (.one x) (.two a b) = .s3 x a b := by
          have : ¬ a < x := by omega
          have : a ≠ x := by omega
          have : ¬ b < x := by omega
          have : b ≠ x := by omega
          have : ¬ b < a := by omega
          have : b ≠ a := by omega
          simp [unionRow2, Supp4.ofRow2, Supp4.insert, *]
        simp [*]
      · by_cases h2 : x = a
        · subst h2
          have hun : unionRow2 (.one x) (.two x b) = .s2 x b := by
            have : ¬ b < x := by omega
            have : b ≠ x := by omega
            simp [unionRow2, Supp4.ofRow2, Supp4.insert, *]
          have : ¬ x < x := by omega
          have : x ≠ b := by omega
          have : ¬ b < x := by omega
          simp [*]
        · by_cases h3 : x < b
          · have hax : a < x := by omega
            have hun : unionRow2 (.one x) (.two a b) = .s3 a x b := by
              have : ¬ b < a := by omega
              have : b ≠ a := by omega
              have : ¬ b < x := by omega
              have : b ≠ x := by omega
              simp [unionRow2, Supp4.ofRow2, Supp4.insert, *]
            have : x ≠ b := by omega
            have : ¬ b < x := by omega
            simp [*]
          · by_cases h4 : x = b
            · subst h4
              have hun : unionRow2 (.one x) (.two a x) = .s2 a x := by
                have : ¬ x < a := by omega
                have : x ≠ a := by omega
                simp [unionRow2, Supp4.ofRow2, Supp4.insert, *]
              have : ¬ x < x := by omega
              simp [*]
            · have hbx : b < x := by omega
              have hax : a < x := by omega
              have hun : unionRow2 (.one x) (.two a b) = .s3 a b x := by
                have : ¬ b < a := by omega
                have : b ≠ a := by omega
                simp [unionRow2, Supp4.ofRow2, Supp4.insert, *]
              simp [hab, h1, h2, h3, h4, hbx, hun]
    · have hnot : ¬ (a < x ∧ x < b) := by omega
      simp [hab, hnot]
  have hdist :
      sumRange N (fun x => sumRange N (fun a => sumRange N (fun b =>
        if a < b then G (.one x) (.two a b) * μ (unionRow2 (.one x) (.two a b)) else 0))) =
      sumRange N (fun x => sumRange N (fun a => sumRange N (fun b =>
        if a < b ∧ x = a then G (.one a) (.two a b) * μ (.s2 a b) else 0))) +
      sumRange N (fun x => sumRange N (fun a => sumRange N (fun b =>
        if a < b ∧ x = b then G (.one b) (.two a b) * μ (.s2 a b) else 0))) +
      sumRange N (fun x => sumRange N (fun a => sumRange N (fun b =>
        if x < a ∧ a < b then G (.one x) (.two a b) * μ (.s3 x a b) else 0))) +
      sumRange N (fun x => sumRange N (fun a => sumRange N (fun b =>
        if a < x ∧ x < b then G (.one x) (.two a b) * μ (.s3 a x b) else 0))) +
      sumRange N (fun x => sumRange N (fun a => sumRange N (fun b =>
        if a < b ∧ b < x then G (.one x) (.two a b) * μ (.s3 a b x) else 0))) := by
    have hr := sumRange_congr (N := N) (fun x _ => sumRange_congr (N := N) (fun a _ =>
      sumRange_congr (N := N) (fun b _ => h5 x a b)))
    rw [hr]
    simp only [sumRange_add_fn]
  rw [hdist]
  -- Term 1: x = a
  have t1 : sumRange N (fun x => sumRange N (fun a => sumRange N (fun b =>
      if a < b ∧ x = a then G (.one a) (.two a b) * μ (.s2 a b) else 0))) =
      sumPairs N (fun a b => G (.one a) (.two a b) * μ (.s2 a b)) := by
    rw [sumRange_swap, sumPairs_eq_sumRange]
    apply sumRange_congr; intro a ha
    rw [sumRange_swap]
    have hc : ∀ b, b < N →
        sumRange N (fun x => if a < b ∧ x = a then G (.one a) (.two a b) * μ (.s2 a b) else 0) =
        if a < b then G (.one a) (.two a b) * μ (.s2 a b) else 0 := by
      intro b _
      by_cases hab : a < b
      · simp only [hab, true_and, ↓reduceIte]
        exact sumRange_single ha (fun _ => G (.one a) (.two a b) * μ (.s2 a b))
      · simp only [hab, false_and, ↓reduceIte]
        exact sumRange_eq_zero (fun _ _ => rfl)
    exact sumRange_congr hc
  -- Term 2: x = b
  have t2 : sumRange N (fun x => sumRange N (fun a => sumRange N (fun b =>
      if a < b ∧ x = b then G (.one b) (.two a b) * μ (.s2 a b) else 0))) =
      sumPairs N (fun a b => G (.one b) (.two a b) * μ (.s2 a b)) := by
    rw [sumRange_swap, sumPairs_eq_sumRange]
    apply sumRange_congr; intro a _
    rw [sumRange_swap]
    apply sumRange_congr; intro b hb
    by_cases hab : a < b
    · simp only [hab, true_and, ↓reduceIte]
      exact sumRange_single hb (fun _ => G (.one b) (.two a b) * μ (.s2 a b))
    · simp only [hab, false_and, ↓reduceIte]
      exact sumRange_eq_zero (fun _ _ => rfl)
  -- Term 3: x < a < b
  have t3 : sumRange N (fun x => sumRange N (fun a => sumRange N (fun b =>
      if x < a ∧ a < b then G (.one x) (.two a b) * μ (.s3 x a b) else 0))) =
      sumTriples N (fun a b c => G (.one a) (.two b c) * μ (.s3 a b c)) := by
    rw [sumTriples_eq_sumRange]
  -- Term 4: a < x < b
  have t4 : sumRange N (fun x => sumRange N (fun a => sumRange N (fun b =>
      if a < x ∧ x < b then G (.one x) (.two a b) * μ (.s3 a x b) else 0))) =
      sumTriples N (fun a b c => G (.one b) (.two a c) * μ (.s3 a b c)) := by
    rw [sumRange_swap, sumTriples_eq_sumRange]
  -- Term 5: a < b < x
  have t5 : sumRange N (fun x => sumRange N (fun a => sumRange N (fun b =>
      if a < b ∧ b < x then G (.one x) (.two a b) * μ (.s3 a b x) else 0))) =
      sumTriples N (fun a b c => G (.one c) (.two a b) * μ (.s3 a b c)) := by
    rw [sumRange_swap]
    have hs : ∀ a, a < N →
        sumRange N (fun x => sumRange N (fun b =>
          if a < b ∧ b < x then G (.one x) (.two a b) * μ (.s3 a b x) else 0)) =
        sumRange N (fun b => sumRange N (fun x =>
          if a < b ∧ b < x then G (.one x) (.two a b) * μ (.s3 a b x) else 0)) :=
      fun a _ => sumRange_swap N N _
    rw [sumRange_congr hs, sumTriples_eq_sumRange]
  rw [t1, t2, t3, t4, t5]
  have hp : sumPairs N (fun a b => G (.one a) (.two a b) * μ (.s2 a b)) +
      sumPairs N (fun a b => G (.one b) (.two a b) * μ (.s2 a b)) =
      sumPairs N (fun a b => (G (.one a) (.two a b) + G (.one b) (.two a b)) * μ (.s2 a b)) := by
    rw [← sumPairs_add_fn]
    exact sumPairs_congr (fun a b _ _ => (Int.add_mul _ _ _).symm)
  have ht : sumTriples N (fun a b c => G (.one a) (.two b c) * μ (.s3 a b c)) +
      sumTriples N (fun a b c => G (.one b) (.two a c) * μ (.s3 a b c)) +
      sumTriples N (fun a b c => G (.one c) (.two a b) * μ (.s3 a b c)) =
      sumTriples N (fun a b c =>
        (G (.one a) (.two b c) + G (.one b) (.two a c) + G (.one c) (.two a b)) * μ (.s3 a b c)) := by
    rw [← sumTriples_add_fn, ← sumTriples_add_fn]
    exact sumTriples_congr (fun a b c _ _ _ => by rw [Int.add_mul, Int.add_mul])
  omega

/-- Auxiliary lemma: split a symmetric double sum over pairs `0 ≤ a < b < N` and `0 ≤ c < d < N`
    into diagonal `(a,b) = (c,d)` plus `2 *` the strictly ordered cases (`a < c`, or `a = c ∧ b < d`). -/
private theorem sumPairs_double_split {N : Nat} (H : Nat → Nat → Nat → Nat → Int)
    (hsym : ∀ a b c d, a < b → b < N → c < d → d < N → H a b c d = H c d a b) :
    sumPairs N (fun a b => sumPairs N (fun c d => H a b c d)) =
      sumPairs N (fun a b => H a b a b) +
      2 * sumRange N (fun a => sumRange N (fun b => sumRange N (fun c => sumRange N (fun d =>
        if a < b ∧ c < d ∧ (a < c ∨ (a = c ∧ b < d)) then H a b c d else 0)))) := by
  have hrew :
      sumPairs N (fun a b => sumPairs N (fun c d => H a b c d)) =
      sumRange N (fun a => sumRange N (fun b => sumRange N (fun c => sumRange N (fun d =>
        if a < b ∧ c < d then H a b c d else 0)))) := by
    rw [sumPairs_eq_sumRange]
    apply sumRange_congr; intro a _
    apply sumRange_congr; intro b _
    by_cases hab : a < b
    · simp only [hab, true_and, ↓reduceIte]
      exact sumPairs_eq_sumRange N (fun c d => H a b c d)
    · simp only [hab, false_and, ↓reduceIte]
      symm; exact sumRange_eq_zero (fun _ _ => sumRange_eq_zero (fun _ _ => rfl))
  rw [hrew]
  have hpt : ∀ a b c d, a < N → b < N → c < N → d < N →
      (if a < b ∧ c < d then H a b c d else 0) =
      (if a < b ∧ c = a ∧ d = b then H a b a b else 0) +
      (if a < b ∧ c < d ∧ (a < c ∨ (a = c ∧ b < d)) then H a b c d else 0) +
      (if c < d ∧ a < b ∧ (c < a ∨ (c = a ∧ d < b)) then H c d a b else 0) := by
    intro a b c d ha hb hc hd
    by_cases hcond : a < b ∧ c < d
    · rcases hcond with ⟨hab, hcd⟩
      by_cases heq : c = a ∧ d = b
      · rcases heq with ⟨rfl, rfl⟩
        simp [hab]
      · by_cases hlt : a < c ∨ (a = c ∧ b < d)
        · have hgt : ¬ (c < a ∨ (c = a ∧ d < b)) := by omega
          simp [hab, hcd, heq, hlt, hgt]
        · have hgt : c < a ∨ (c = a ∧ d < b) := by omega
          have hs := hsym a b c d hab hb hcd hd
          simp [hab, hcd, heq, hlt, hgt, hs]
    · have h1 : ¬ (a < b ∧ c = a ∧ d = b) := by omega
      have h2 : ¬ (a < b ∧ c < d ∧ (a < c ∨ (a = c ∧ b < d))) := by omega
      have h3 : ¬ (c < d ∧ a < b ∧ (c < a ∨ (c = a ∧ d < b))) := by omega
      simp [hcond, h1, h2, h3]
  rw [sumRange_congr (fun a ha => sumRange_congr (fun b hb =>
    sumRange_congr (fun c hc => sumRange_congr (fun d hd => hpt a b c d ha hb hc hd))))]
  simp only [sumRange_add_fn]
  have hdiag :
      sumRange N (fun a => sumRange N (fun b => sumRange N (fun c => sumRange N (fun d =>
        if a < b ∧ c = a ∧ d = b then H a b a b else 0)))) =
      sumPairs N (fun a b => H a b a b) := by
    rw [sumPairs_eq_sumRange]
    apply sumRange_congr; intro a ha
    apply sumRange_congr; intro b hb
    by_cases hab : a < b
    · simp only [hab, true_and, ↓reduceIte]
      have hc : ∀ c, c < N →
          sumRange N (fun d => if c = a ∧ d = b then H a b a b else 0) =
          if c = a then H a b a b else 0 := by
        intro c _
        by_cases hca : c = a
        · simp only [hca, true_and, ↓reduceIte]
          exact sumRange_single hb (fun _ => H a b a b)
        · simp only [hca, false_and, ↓reduceIte]
          exact sumRange_eq_zero (fun _ _ => rfl)
      rw [sumRange_congr hc, sumRange_single ha]
    · simp only [hab, false_and, ↓reduceIte]
      exact sumRange_eq_zero (fun _ _ => sumRange_eq_zero (fun _ _ => rfl))
  have hupper :
      sumRange N (fun a => sumRange N (fun b => sumRange N (fun c => sumRange N (fun d =>
        if c < d ∧ a < b ∧ (c < a ∨ (c = a ∧ d < b)) then H c d a b else 0)))) =
      sumRange N (fun a => sumRange N (fun b => sumRange N (fun c => sumRange N (fun d =>
        if a < b ∧ c < d ∧ (a < c ∨ (a = c ∧ b < d)) then H a b c d else 0)))) := by
    -- Swap (a, b) with (c, d): (a, b, c, d) -> (a, c, b, d) -> (c, a, b, d) -> (c, a, d, b) -> (c, d, a, b)
    have s1 : ∀ a, a < N →
        sumRange N (fun b => sumRange N (fun c => sumRange N (fun d =>
          if c < d ∧ a < b ∧ (c < a ∨ (c = a ∧ d < b)) then H c d a b else 0))) =
        sumRange N (fun c => sumRange N (fun b => sumRange N (fun d =>
          if c < d ∧ a < b ∧ (c < a ∨ (c = a ∧ d < b)) then H c d a b else 0))) :=
      fun a _ => sumRange_swap N N _
    rw [sumRange_congr s1, sumRange_swap]
    have s2 : ∀ c, c < N →
        sumRange N (fun a => sumRange N (fun b => sumRange N (fun d =>
          if c < d ∧ a < b ∧ (c < a ∨ (c = a ∧ d < b)) then H c d a b else 0))) =
        sumRange N (fun a => sumRange N (fun d => sumRange N (fun b =>
          if c < d ∧ a < b ∧ (c < a ∨ (c = a ∧ d < b)) then H c d a b else 0))) :=
      fun c _ => sumRange_congr (fun a _ => sumRange_swap N N _)
    rw [sumRange_congr s2]
    have s3 : ∀ c, c < N →
        sumRange N (fun a => sumRange N (fun d => sumRange N (fun b =>
          if c < d ∧ a < b ∧ (c < a ∨ (c = a ∧ d < b)) then H c d a b else 0))) =
        sumRange N (fun d => sumRange N (fun a => sumRange N (fun b =>
          if c < d ∧ a < b ∧ (c < a ∨ (c = a ∧ d < b)) then H c d a b else 0))) :=
      fun c _ => sumRange_swap N N _
    rw [sumRange_congr s3]
  rw [hdiag, hupper]
  omega

private theorem block_two_two {N : Nat} (G : Row2 → Row2 → Int) (μ : Supp4 → Int)
    (hsym : ∀ I J, I.valid N → J.valid N → G I J = G J I) :
    sumPairs N (fun a b => sumPairs N (fun c d =>
      G (.two a b) (.two c d) * μ (unionRow2 (.two a b) (.two c d)))) =
      sumPairs N (fun a b => G (.two a b) (.two a b) * μ (.s2 a b)) +
      sumTriples N (fun x y z =>
        2 * (G (.two x y) (.two x z) + G (.two x y) (.two y z) + G (.two x z) (.two y z)) * μ (.s3 x y z)) +
      sumQuads N (fun x y z w =>
        2 * (G (.two x y) (.two z w) + G (.two x z) (.two y w) + G (.two x w) (.two y z)) * μ (.s4 x y z w)) := by
  let H : Nat → Nat → Nat → Nat → Int :=
    fun a b c d => G (.two a b) (.two c d) * μ (unionRow2 (.two a b) (.two c d))
  have hHsym : ∀ a b c d, a < b → b < N → c < d → d < N → H a b c d = H c d a b := by
    intro a b c d hab hb hcd hd
    dsimp only [H]
    rw [hsym (.two a b) (.two c d) ⟨hab, hb⟩ ⟨hcd, hd⟩,
        unionRow2_symm (N := N) (I := .two a b) (J := .two c d) ⟨hab, hb⟩ ⟨hcd, hd⟩]
  have hsp := sumPairs_double_split H hHsym
  change sumPairs N (fun a b => sumPairs N (fun c d => H a b c d)) = _
  rw [hsp]
  have hdiag : sumPairs N (fun a b => H a b a b) =
      sumPairs N (fun a b => G (.two a b) (.two a b) * μ (.s2 a b)) :=
    sumPairs_congr (fun a b hab hb => by
      dsimp only [H]
      rw [unionRow2_self (N := N) (I := .two a b) ⟨hab, hb⟩]; rfl)
  rw [hdiag]
  -- Split the 6 ordered cases of `a < b ∧ c < d ∧ (a < c ∨ (a = c ∧ b < d))`:
  -- 3 triples: (1) a = c ∧ b < d, (2) a < b ∧ b = c ∧ c < d, (3) a < c ∧ c < b ∧ b = d
  -- 3 quads:   (4) a < b ∧ b < c ∧ c < d, (5) a < c ∧ c < b ∧ b < d, (6) a < c ∧ c < d ∧ d < b
  have h6 : ∀ a b c d,
      (if a < b ∧ c < d ∧ (a < c ∨ (a = c ∧ b < d)) then H a b c d else 0) =
      (if a < b ∧ c = a ∧ b < d then G (.two a b) (.two a d) * μ (.s3 a b d) else 0) +
      (if a < b ∧ c = b ∧ b < d then G (.two a b) (.two b d) * μ (.s3 a b d) else 0) +
      (if a < c ∧ c < b ∧ d = b then G (.two a b) (.two c b) * μ (.s3 a c b) else 0) +
      (if a < b ∧ b < c ∧ c < d then G (.two a b) (.two c d) * μ (.s4 a b c d) else 0) +
      (if a < c ∧ c < b ∧ b < d then G (.two a b) (.two c d) * μ (.s4 a c b d) else 0) +
      (if a < c ∧ c < d ∧ d < b then G (.two a b) (.two c d) * μ (.s4 a c d b) else 0) := by
    intro a b c d
    by_cases hcond : a < b ∧ c < d ∧ (a < c ∨ (a = c ∧ b < d))
    · rcases hcond with ⟨hab, hcd, hor⟩
      rcases hor with hac | ⟨rfl, hbd⟩
      · -- a < c < d, compare b against c and d
        by_cases hbc : b < c
        · have hun : unionRow2 (.two a b) (.two c d) = .s4 a b c d := by
            have : ¬ c < a := by omega
            have : c ≠ a := by omega
            have : ¬ c < b := by omega
            have : c ≠ b := by omega
            have : ¬ d < a := by omega
            have : d ≠ a := by omega
            have : ¬ d < b := by omega
            have : d ≠ b := by omega
            have : ¬ d < c := by omega
            have : d ≠ c := by omega
            simp [unionRow2, Supp4.ofRow2, Supp4.insert, *]
          have : c ≠ a := by omega
          have : c ≠ b := by omega
          have : ¬ c < b := by omega
          have : d ≠ b := by omega
          have : ¬ d < b := by omega
          simp [H, *]
        · by_cases hbc2 : b = c
          · subst hbc2
            have hun : unionRow2 (.two a b) (.two b d) = .s3 a b d := by
              have : ¬ b < a := by omega
              have : b ≠ a := by omega
              have : ¬ d < a := by omega
              have : d ≠ a := by omega
              have : ¬ d < b := by omega
              have : d ≠ b := by omega
              simp [unionRow2, Supp4.ofRow2, Supp4.insert, *]
            have : b ≠ a := by omega
            have : ¬ b < b := by omega
            have : d ≠ b := by omega
            have : ¬ d < b := by omega
            simp [H, *]
          · have hcb : c < b := by omega
            by_cases hbd : b < d
            · have hun : unionRow2 (.two a b) (.two c d) = .s4 a c b d := by
                have : ¬ c < a := by omega
                have : c ≠ a := by omega
                have : ¬ d < a := by omega
                have : d ≠ a := by omega
                have : ¬ d < c := by omega
                have : d ≠ c := by omega
                have : ¬ d < b := by omega
                have : d ≠ b := by omega
                simp [unionRow2, Supp4.ofRow2, Supp4.insert, *]
              have : c ≠ a := by omega
              have : c ≠ b := by omega
              have : d ≠ b := by omega
              have : ¬ d < b := by omega
              simp [H, *]
            · by_cases hbd2 : b = d
              · subst hbd2
                have hun : unionRow2 (.two a b) (.two c b) = .s3 a c b := by
                  have : ¬ c < a := by omega
                  have : c ≠ a := by omega
                  have : ¬ b < a := by omega
                  have : b ≠ a := by omega
                  have : ¬ b < c := by omega
                  have : b ≠ c := by omega
                  simp [unionRow2, Supp4.ofRow2, Supp4.insert, *]
                have : c ≠ a := by omega
                have : c ≠ b := by omega
                have : ¬ b < b := by omega
                simp [H, *]
              · have hdb : d < b := by omega
                have hun : unionRow2 (.two a b) (.two c d) = .s4 a c d b := by
                  have : ¬ c < a := by omega
                  have : c ≠ a := by omega
                  have : ¬ d < a := by omega
                  have : d ≠ a := by omega
                  have : ¬ d < c := by omega
                  have : d ≠ c := by omega
                  simp [unionRow2, Supp4.ofRow2, Supp4.insert, *]
                have : c ≠ a := by omega
                have : c ≠ b := by omega
                have : d ≠ b := by omega
                simp [H, *]
      · -- a = c ∧ b < d
        have hun : unionRow2 (.two a b) (.two a d) = .s3 a b d := by
          have : ¬ d < a := by omega
          have : d ≠ a := by omega
          have : ¬ d < b := by omega
          have : d ≠ b := by omega
          simp [unionRow2, Supp4.ofRow2, Supp4.insert, *]
        have : a ≠ b := by omega
        have : ¬ a < a := by omega
        have : ¬ b < a := by omega
        simp [H, *]
    · have f1 : ¬ (a < b ∧ c = a ∧ b < d) := by omega
      have f2 : ¬ (a < b ∧ c = b ∧ b < d) := by omega
      have f3 : ¬ (a < c ∧ c < b ∧ d = b) := by omega
      have f4 : ¬ (a < b ∧ b < c ∧ c < d) := by omega
      have f5 : ¬ (a < c ∧ c < b ∧ b < d) := by omega
      have f6 : ¬ (a < c ∧ c < d ∧ d < b) := by omega
      simp [hcond, f1, f2, f3, f4, f5, f6]
  rw [sumRange_congr (fun a _ => sumRange_congr (fun b _ =>
    sumRange_congr (fun c _ => sumRange_congr (fun d _ => h6 a b c d))))]
  simp only [sumRange_add_fn]
  -- Evaluate each of the 6 sums cleanly:
  have u1 : sumRange N (fun a => sumRange N (fun b => sumRange N (fun c => sumRange N (fun d =>
      if a < b ∧ c = a ∧ b < d then G (.two a b) (.two a d) * μ (.s3 a b d) else 0)))) =
      sumTriples N (fun x y z => G (.two x y) (.two x z) * μ (.s3 x y z)) := by
    rw [sumTriples_eq_sumRange]
    apply sumRange_congr; intro a ha
    apply sumRange_congr; intro b _
    rw [sumRange_swap]
    apply sumRange_congr; intro d _
    by_cases h : a < b ∧ b < d
    · have hc : ∀ c, c < N →
          (if a < b ∧ c = a ∧ b < d then G (.two a b) (.two a d) * μ (.s3 a b d) else 0) =
          if c = a then G (.two a b) (.two a d) * μ (.s3 a b d) else 0 := by
        intro c _; simp [h.1, h.2]
      rw [sumRange_congr hc, sumRange_single ha]; simp [h]
    · have hz : ∀ c, c < N →
          (if a < b ∧ c = a ∧ b < d then G (.two a b) (.two a d) * μ (.s3 a b d) else 0) = 0 := by
        intro c _; by_cases hc : c = a <;> simp [h, hc]
      rw [sumRange_eq_zero hz]; simp [h]
  have u2 : sumRange N (fun a => sumRange N (fun b => sumRange N (fun c => sumRange N (fun d =>
      if a < b ∧ c = b ∧ b < d then G (.two a b) (.two b d) * μ (.s3 a b d) else 0)))) =
      sumTriples N (fun x y z => G (.two x y) (.two y z) * μ (.s3 x y z)) := by
    rw [sumTriples_eq_sumRange]
    apply sumRange_congr; intro a _
    apply sumRange_congr; intro b hb
    rw [sumRange_swap]
    apply sumRange_congr; intro d _
    by_cases h : a < b ∧ b < d
    · have hc : ∀ c, c < N →
          (if a < b ∧ c = b ∧ b < d then G (.two a b) (.two b d) * μ (.s3 a b d) else 0) =
          if c = b then G (.two a b) (.two b d) * μ (.s3 a b d) else 0 := by
        intro c _; simp [h.1, h.2]
      rw [sumRange_congr hc, sumRange_single hb]; simp [h]
    · have hz : ∀ c, c < N →
          (if a < b ∧ c = b ∧ b < d then G (.two a b) (.two b d) * μ (.s3 a b d) else 0) = 0 := by
        intro c _; by_cases hc : c = b <;> simp [h, hc]
      rw [sumRange_eq_zero hz]; simp [h]
  have u3 : sumRange N (fun a => sumRange N (fun b => sumRange N (fun c => sumRange N (fun d =>
      if a < c ∧ c < b ∧ d = b then G (.two a b) (.two c b) * μ (.s3 a c b) else 0)))) =
      sumTriples N (fun x y z => G (.two x z) (.two y z) * μ (.s3 x y z)) := by
    rw [sumTriples_eq_sumRange]
    apply sumRange_congr; intro a _
    rw [sumRange_swap]
    apply sumRange_congr; intro c _
    apply sumRange_congr; intro b hb
    by_cases h : a < c ∧ c < b
    · have hc : ∀ d, d < N →
          (if a < c ∧ c < b ∧ d = b then G (.two a b) (.two c b) * μ (.s3 a c b) else 0) =
          if d = b then G (.two a b) (.two c b) * μ (.s3 a c b) else 0 := by
        intro d _; simp [h.1, h.2]
      rw [sumRange_congr hc, sumRange_single hb]; simp [h]
    · have hz : ∀ d, d < N →
          (if a < c ∧ c < b ∧ d = b then G (.two a b) (.two c b) * μ (.s3 a c b) else 0) = 0 := by
        intro d _; by_cases hd : d = b <;> simp [h, hd]
      rw [sumRange_eq_zero hz]; simp [h]
  have u4 : sumRange N (fun a => sumRange N (fun b => sumRange N (fun c => sumRange N (fun d =>
      if a < b ∧ b < c ∧ c < d then G (.two a b) (.two c d) * μ (.s4 a b c d) else 0)))) =
      sumQuads N (fun x y z w => G (.two x y) (.two z w) * μ (.s4 x y z w)) := by
    rw [sumQuads_eq_sumRange]
  have u5 : sumRange N (fun a => sumRange N (fun b => sumRange N (fun c => sumRange N (fun d =>
      if a < c ∧ c < b ∧ b < d then G (.two a b) (.two c d) * μ (.s4 a c b d) else 0)))) =
      sumQuads N (fun x y z w => G (.two x z) (.two y w) * μ (.s4 x y z w)) := by
    rw [sumQuads_eq_sumRange]
    apply sumRange_congr; intro a _
    exact sumRange_swap N N _
  have u6 : sumRange N (fun a => sumRange N (fun b => sumRange N (fun c => sumRange N (fun d =>
      if a < c ∧ c < d ∧ d < b then G (.two a b) (.two c d) * μ (.s4 a c d b) else 0)))) =
      sumQuads N (fun x y z w => G (.two x w) (.two y z) * μ (.s4 x y z w)) := by
    rw [sumQuads_eq_sumRange]
    apply sumRange_congr; intro a _
    rw [sumRange_swap]
    apply sumRange_congr; intro c _
    exact sumRange_swap N N _
  rw [u1, u2, u3, u4, u5, u6]
  have hT : 2 * (sumTriples N (fun x y z => G (.two x y) (.two x z) * μ (.s3 x y z)) +
      sumTriples N (fun x y z => G (.two x y) (.two y z) * μ (.s3 x y z)) +
      sumTriples N (fun x y z => G (.two x z) (.two y z) * μ (.s3 x y z))) =
      sumTriples N (fun x y z =>
        2 * (G (.two x y) (.two x z) + G (.two x y) (.two y z) + G (.two x z) (.two y z)) * μ (.s3 x y z)) := by
    rw [← sumTriples_add_fn, ← sumTriples_add_fn]
    unfold sumTriples
    rw [← sumRange_mul_left]
    apply sumRange_congr; intro z _
    rw [← sumRange_mul_left]
    apply sumRange_congr; intro y _
    rw [← sumRange_mul_left]
    apply sumRange_congr; intro x _
    dsimp only []
    rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul,
        Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
  have hQ : 2 * (sumQuads N (fun x y z w => G (.two x y) (.two z w) * μ (.s4 x y z w)) +
      sumQuads N (fun x y z w => G (.two x z) (.two y w) * μ (.s4 x y z w)) +
      sumQuads N (fun x y z w => G (.two x w) (.two y z) * μ (.s4 x y z w))) =
      sumQuads N (fun x y z w =>
        2 * (G (.two x y) (.two z w) + G (.two x z) (.two y w) + G (.two x w) (.two y z)) * μ (.s4 x y z w)) := by
    rw [← sumQuads_add_fn, ← sumQuads_add_fn]
    unfold sumQuads
    rw [← sumRange_mul_left]
    apply sumRange_congr; intro w _
    rw [← sumRange_mul_left]
    apply sumRange_congr; intro z _
    rw [← sumRange_mul_left]
    apply sumRange_congr; intro y _
    rw [← sumRange_mul_left]
    apply sumRange_congr; intro x _
    dsimp only []
    rw [Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul,
        Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
  omega

/-- **Master Double-Sum Regrouping Identity**: for every `N`, every symmetric `G : Row2 → Row2 → Int`,
    and every `μ : Supp4 → Int`, the order-2 moment inner product `⟨G, M_2(μ)⟩` groups
    exact-by-support into cardinalities `0, 1, 2, 3, 4`. -/
theorem sumRows_double_regroup {N : Nat} (G : Row2 → Row2 → Int) (μ : Supp4 → Int)
    (hsym : ∀ I J, I.valid N → J.valid N → G I J = G J I) :
    sumRows N (fun I => sumRows N (fun J => G I J * μ (unionRow2 I J))) =
      coeff0 G * μ .s0 +
      sumRange N (fun a => coeff1 G a * μ (.s1 a)) +
      sumPairs N (fun a b => coeff2 G a b * μ (.s2 a b)) +
      sumTriples N (fun a b c => coeff3 G a b c * μ (.s3 a b c)) +
      sumQuads N (fun a b c d => coeff4 G a b c d * μ (.s4 a b c d)) := by
  -- Expand outer and inner `sumRows` into the 9 blocks
  have houter :
      sumRows N (fun I => sumRows N (fun J => G I J * μ (unionRow2 I J))) =
      (G .empty .empty * μ .s0 +
       sumRange N (fun j => G .empty (.one j) * μ (.s1 j)) +
       sumPairs N (fun a b => G .empty (.two a b) * μ (.s2 a b))) +
      (sumRange N (fun i => G (.one i) .empty * μ (.s1 i)) +
       sumRange N (fun i => sumRange N (fun j => G (.one i) (.one j) * μ (unionRow2 (.one i) (.one j)))) +
       sumRange N (fun i => sumPairs N (fun a b => G (.one i) (.two a b) * μ (unionRow2 (.one i) (.two a b))))) +
      (sumPairs N (fun a b => G (.two a b) .empty * μ (.s2 a b)) +
       sumPairs N (fun a b => sumRange N (fun j => G (.two a b) (.one j) * μ (unionRow2 (.two a b) (.one j)))) +
       sumPairs N (fun a b => sumPairs N (fun c d => G (.two a b) (.two c d) * μ (unionRow2 (.two a b) (.two c d))))) := by
    unfold sumRows
    dsimp only []
    have h01 : sumRange N (fun j => G .empty (.one j) * μ (unionRow2 .empty (.one j))) =
        sumRange N (fun j => G .empty (.one j) * μ (.s1 j)) :=
      sumRange_congr (fun j hj => by rw [unionRow2_empty_left (N := N) (I := .one j) hj]; rfl)
    have h02 : sumPairs N (fun a b => G .empty (.two a b) * μ (unionRow2 .empty (.two a b))) =
        sumPairs N (fun a b => G .empty (.two a b) * μ (.s2 a b)) :=
      sumPairs_congr (fun a b hab hb => by
        rw [unionRow2_empty_left (N := N) (I := .two a b) ⟨hab, hb⟩]; rfl)
    rw [h01, h02]
    simp only [sumRange_add_fn, sumPairs_add_fn, unionRow2_empty_right, Supp4.ofRow2]
  rw [houter]
  -- Pair symmetric cross-blocks
  have h10 : sumRange N (fun i => G (.one i) .empty * μ (.s1 i)) =
      sumRange N (fun i => G .empty (.one i) * μ (.s1 i)) :=
    sumRange_congr (fun i hi => by rw [hsym (.one i) .empty hi trivial])
  have h20 : sumPairs N (fun a b => G (.two a b) .empty * μ (.s2 a b)) =
      sumPairs N (fun a b => G .empty (.two a b) * μ (.s2 a b)) :=
    sumPairs_congr (fun a b hab hb => by rw [hsym (.two a b) .empty ⟨hab, hb⟩ trivial])
  have h21 :
      sumPairs N (fun a b => sumRange N (fun j => G (.two a b) (.one j) * μ (unionRow2 (.two a b) (.one j)))) =
      sumRange N (fun j => sumPairs N (fun a b => G (.one j) (.two a b) * μ (unionRow2 (.one j) (.two a b)))) := by
    unfold sumPairs
    rw [sumRange_swap]
    have hs1 : ∀ b, b < N →
        sumRange b (fun a => sumRange N (fun j => G (.two a b) (.one j) * μ (unionRow2 (.two a b) (.one j)))) =
        sumRange N (fun j => sumRange b (fun a => G (.two a b) (.one j) * μ (unionRow2 (.two a b) (.one j)))) :=
      fun b _ => sumRange_swap b N _
    have hr1 :
        sumRange N (fun b => sumRange b (fun a => sumRange N (fun j =>
          G (.two a b) (.one j) * μ (unionRow2 (.two a b) (.one j))))) =
        sumRange N (fun b => sumRange N (fun j => sumRange b (fun a =>
          G (.two a b) (.one j) * μ (unionRow2 (.two a b) (.one j))))) :=
      sumRange_congr hs1
    rw [← sumRange_swap, hr1, sumRange_swap]
    apply sumRange_congr; intro j hj
    apply sumRange_congr; intro b hb
    apply sumRange_congr; intro a ha
    rw [hsym (.two a b) (.one j) ⟨ha, hb⟩ hj,
        unionRow2_symm (N := N) (I := .two a b) (J := .one j) ⟨ha, hb⟩ hj]
  rw [h10, h20, h21, block_one_one G μ hsym, block_one_two G μ, block_two_two G μ hsym]
  -- Combine matching cardinality sums
  have hc1 :
      sumRange N (fun j => G .empty (.one j) * μ (.s1 j)) +
      sumRange N (fun j => G .empty (.one j) * μ (.s1 j)) +
      sumRange N (fun a => G (.one a) (.one a) * μ (.s1 a)) =
      sumRange N (fun a => coeff1 G a * μ (.s1 a)) := by
    rw [← sumRange_add_fn, ← sumRange_add_fn]
    apply sumRange_congr; intro a _
    unfold coeff1
    rw [Int.add_mul, Int.mul_assoc]; omega
  have hc2 :
      sumPairs N (fun a b => G .empty (.two a b) * μ (.s2 a b)) +
      sumPairs N (fun a b => G .empty (.two a b) * μ (.s2 a b)) +
      sumPairs N (fun a b => 2 * G (.one a) (.one b) * μ (.s2 a b)) +
      2 * sumPairs N (fun a b => (G (.one a) (.two a b) + G (.one b) (.two a b)) * μ (.s2 a b)) +
      sumPairs N (fun a b => G (.two a b) (.two a b) * μ (.s2 a b)) =
      sumPairs N (fun a b => coeff2 G a b * μ (.s2 a b)) := by
    rw [← sumPairs_mul_left, ← sumPairs_add_fn, ← sumPairs_add_fn, ← sumPairs_add_fn, ← sumPairs_add_fn]
    apply sumPairs_congr; intro a b _ _
    unfold coeff2
    rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul,
        Int.mul_add, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    omega
  have hc3 :
      2 * sumTriples N (fun a b c =>
        (G (.one a) (.two b c) + G (.one b) (.two a c) + G (.one c) (.two a b)) * μ (.s3 a b c)) +
      sumTriples N (fun a b c =>
        2 * (G (.two a b) (.two a c) + G (.two a b) (.two b c) + G (.two a c) (.two b c)) * μ (.s3 a b c)) =
      sumTriples N (fun a b c => coeff3 G a b c * μ (.s3 a b c)) := by
    have hmul :
        2 * sumTriples N (fun a b c =>
          (G (.one a) (.two b c) + G (.one b) (.two a c) + G (.one c) (.two a b)) * μ (.s3 a b c)) =
        sumTriples N (fun a b c =>
          2 * (G (.one a) (.two b c) + G (.one b) (.two a c) + G (.one c) (.two a b)) * μ (.s3 a b c)) := by
      unfold sumTriples
      rw [← sumRange_mul_left]
      apply sumRange_congr; intro c _
      rw [← sumRange_mul_left]
      apply sumRange_congr; intro b _
      rw [← sumRange_mul_left]
      apply sumRange_congr; intro a _
      exact (Int.mul_assoc _ _ _).symm
    rw [hmul, ← sumTriples_add_fn]
    apply sumTriples_congr; intro a b c _ _ _
    unfold coeff3
    rw [← Int.add_mul, ← Int.mul_add]
    congr 1; congr 1; omega
  unfold coeff0 coeff4
  omega

/-- Exact integer residual `∑_{S ≠ ∅, ¬has3AP S} |c(S)|` matching `lab/astra_lasserre2/check.py`. -/
def gramResidual (N scale : Nat) (F : Row2 → List Int) : Int :=
  let G := gram F
  let denom : Int := (scale : Int) * (scale : Int)
  sumRange N (fun a => intAbs (coeff1 G a + denom)) +
  sumPairs N (fun a b => intAbs (coeff2 G a b)) +
  sumTriples N (fun a b c => if (Supp4.s3 a b c).has3AP then 0 else intAbs (coeff3 G a b c)) +
  sumQuads N (fun a b c d => if (Supp4.s4 a b c d).has3AP then 0 else intAbs (coeff4 G a b c d))

/-- Numerator `c(∅) + residual` of the exact Gram upper bound `(c(∅) + residual) / scale^2`. -/
def gramUpperNum (N scale : Nat) (F : Row2 → List Int) : Int :=
  coeff0 (gram F) + gramResidual N scale F

/-- **General Algebraic Soundness of `lab/astra_lasserre2/check.py` (`lasserre2_gram_sound`)**:
    For EVERY `N`, EVERY `FeasibleL2 N D μ`, EVERY `scale`, and EVERY integer factor
    matrix `F : Row2 → List Int`,
    `scale^2 * sumObj N μ ≤ gramUpperNum N scale F * D`. -/
theorem lasserre2_gram_sound {N D : Nat} {μ : Supp4 → Int}
    (h : FeasibleL2 N D μ) (scale : Nat) (F : Row2 → List Int) :
    ((scale : Int) * (scale : Int)) * sumObj N μ ≤
      gramUpperNum N scale F * (D : Int) := by
  let G := gram F
  let denom : Int := (scale : Int) * (scale : Int)
  have hpsd : 0 ≤ sumRows N (fun I => sumRows N (fun J => G I J * μ (unionRow2 I J))) :=
    quadL2_gram_nonneg h F
  have hreg := sumRows_double_regroup (N := N) G μ (fun I J _ _ => gram_symm F I J)
  rw [hreg, h.norm] at hpsd
  -- Add `denom * sumObj N μ` to both sides:
  -- `denom * sumObj N μ ≤ coeff0 G * D + ∑ (coeff1 G a + denom) μ(a) + ...`
  have h1 : sumRange N (fun a => (coeff1 G a + denom) * μ (.s1 a)) =
      sumRange N (fun a => coeff1 G a * μ (.s1 a)) + denom * sumObj N μ := by
    unfold sumObj
    rw [← sumRange_mul_left, ← sumRange_add_fn]
    exact sumRange_congr (fun a _ => Int.add_mul _ _ _)
  have hb1 : sumRange N (fun a => (coeff1 G a + denom) * μ (.s1 a)) ≤
      sumRange N (fun a => intAbs (coeff1 G a + denom)) * (D : Int) := by
    rw [← sumRange_mul_right]
    exact sumRange_le (fun a ha => mul_moment_le_abs h (coeff1 G a + denom) (S := .s1 a) ha)
  have hb2 : sumPairs N (fun a b => coeff2 G a b * μ (.s2 a b)) ≤
      sumPairs N (fun a b => intAbs (coeff2 G a b)) * (D : Int) := by
    rw [← sumPairs_mul_right]
    exact sumPairs_le (fun a b hab hb => mul_moment_le_abs h (coeff2 G a b) (S := .s2 a b) ⟨hab, hb⟩)
  have hb3 : sumTriples N (fun a b c => coeff3 G a b c * μ (.s3 a b c)) ≤
      sumTriples N (fun a b c => if (Supp4.s3 a b c).has3AP then 0 else intAbs (coeff3 G a b c)) * (D : Int) := by
    have hmul :
        sumTriples N (fun a b c => if (Supp4.s3 a b c).has3AP then 0 else intAbs (coeff3 G a b c)) * (D : Int) =
        sumTriples N (fun a b c => (if (Supp4.s3 a b c).has3AP then 0 else intAbs (coeff3 G a b c)) * (D : Int)) := by
      unfold sumTriples
      rw [← sumRange_mul_right]
      exact sumRange_congr (fun c _ => by
        rw [← sumRange_mul_right]
        exact sumRange_congr (fun b _ => (sumRange_mul_right b _ _).symm))
    rw [hmul]
    apply sumTriples_le
    intro a b c hab hbc hc
    by_cases hap : (Supp4.s3 a b c).has3AP = true
    · simp only [hap, ↓reduceIte, Int.zero_mul]
      rw [h.ap_zero (.s3 a b c) ⟨hab, hbc, hc⟩ hap, Int.mul_zero]
      exact Int.le_refl 0
    · rw [ite_eq_right hap]
      exact mul_moment_le_abs h (coeff3 G a b c) (S := .s3 a b c) ⟨hab, hbc, hc⟩
  have hb4 : sumQuads N (fun a b c d => coeff4 G a b c d * μ (.s4 a b c d)) ≤
      sumQuads N (fun a b c d => if (Supp4.s4 a b c d).has3AP then 0 else intAbs (coeff4 G a b c d)) * (D : Int) := by
    have hmul :
        sumQuads N (fun a b c d => if (Supp4.s4 a b c d).has3AP then 0 else intAbs (coeff4 G a b c d)) * (D : Int) =
        sumQuads N (fun a b c d => (if (Supp4.s4 a b c d).has3AP then 0 else intAbs (coeff4 G a b c d)) * (D : Int)) := by
      unfold sumQuads
      rw [← sumRange_mul_right]
      exact sumRange_congr (fun d _ => by
        rw [← sumRange_mul_right]
        exact sumRange_congr (fun c _ => by
          rw [← sumRange_mul_right]
          exact sumRange_congr (fun b _ => (sumRange_mul_right b _ _).symm)))
    rw [hmul]
    apply sumQuads_le
    intro a b c d hab hbc hcd hd
    by_cases hap : (Supp4.s4 a b c d).has3AP = true
    · simp only [hap, ↓reduceIte, Int.zero_mul]
      rw [h.ap_zero (.s4 a b c d) ⟨hab, hbc, hcd, hd⟩ hap, Int.mul_zero]
      exact Int.le_refl 0
    · rw [ite_eq_right hap]
      exact mul_moment_le_abs h (coeff4 G a b c d) (S := .s4 a b c d) ⟨hab, hbc, hcd, hd⟩
  unfold gramUpperNum gramResidual
  dsimp only [G, denom] at hpsd h1 hb1 hb2 hb3 hb4 ⊢
  rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
  omega

/-- Decidable certificate verifier: checks `scale > 0`, `q > 0`, and
    `gramUpperNum N scale F * q ≤ p * scale^2`, certifying `L_2(N) ≤ p / q`. -/
def checkGramBound (N scale : Nat) (p q : Int) (F : Row2 → List Int) : Bool :=
  decide (0 < scale) &&
  decide (0 < q) &&
  decide (gramUpperNum N scale F * q ≤ p * ((scale : Int) * (scale : Int)))

/-- Soundness of `checkGramBound`: any certificate passing `checkGramBound` certifies
    `q * sumObj N μ ≤ p * D` for EVERY `FeasibleL2 N D μ`. -/
theorem lasserre2_of_checkGramBound {N scale : Nat} {p q : Int} {F : Row2 → List Int}
    (hchk : checkGramBound N scale p q F = true)
    {D : Nat} {μ : Supp4 → Int} (h : FeasibleL2 N D μ) :
    q * sumObj N μ ≤ p * (D : Int) := by
  unfold checkGramBound at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hscale, hq⟩, hbound⟩
  have hsound := lasserre2_gram_sound h scale F
  let S2 : Int := (scale : Int) * (scale : Int)
  have hS2_pos : 0 < S2 := Int.mul_pos (by omega) (by omega)
  have h1 : S2 * (q * sumObj N μ) ≤ (gramUpperNum N scale F * q) * (D : Int) := by
    have hm := Int.mul_le_mul_of_nonneg_left hsound (by omega : (0 : Int) ≤ q)
    have eL : q * (S2 * sumObj N μ) = S2 * (q * sumObj N μ) := by ac_rfl
    have eR : q * (gramUpperNum N scale F * (D : Int)) = (gramUpperNum N scale F * q) * (D : Int) := by ac_rfl
    rw [eL, eR] at hm
    exact hm
  have h2 : (gramUpperNum N scale F * q) * (D : Int) ≤ S2 * (p * (D : Int)) := by
    have hm := Int.mul_le_mul_of_nonneg_right hbound (by omega : (0 : Int) ≤ (D : Int))
    have eR : p * S2 * (D : Int) = S2 * (p * (D : Int)) := by ac_rfl
    rw [eR] at hm
    exact hm
  have hcomb := Int.le_trans h1 h2
  by_cases hok : q * sumObj N μ ≤ p * (D : Int)
  · exact hok
  · exfalso
    have hgt : p * (D : Int) + 1 ≤ q * sumObj N μ := by omega
    have hm := Int.mul_le_mul_of_nonneg_left hgt (by omega : (0 : Int) ≤ S2)
    rw [Int.mul_add, Int.mul_one] at hm
    omega

/-! ### 6. Fast Balanced Binary Tree Storage & LIVE Kernel-Checked Certificates -/

/-- Balanced binary tree with subtree-size tags for `O(log R)` kernel row lookup. -/
inductive BinTree (α : Type) where
  | leaf (val : α) : BinTree α
  | node (leftSize : Nat) (left right : BinTree α) : BinTree α

def BinTree.get {α : Type} (default : α) : BinTree α → Nat → α
  | .leaf v, _ => v
  | .node ls l r, idx => if idx < ls then l.get default idx else r.get default (idx - ls)

/-- Closed-form triangular row index `0 .. 1 + N + N(N-1)/2 - 1`. -/
def rowIdx (N : Nat) : Row2 → Nat
  | .empty => 0
  | .one i => 1 + i
  | .two a b => 1 + N + (b * (b - 1)) / 2 + a

/-- Row-lookup adapter from a balanced `BinTree` to `Row2 → List Int`. -/
def treeFactor (N : Nat) (t : BinTree (List Int)) : Row2 → List Int :=
  fun r => t.get [] (rowIdx N r)

/-! #### 6a. Exact Zero-Residual Certificate for `N = 3`: `L_2(3) ≤ 2` -/

/-- Exact 5-column integer Gram factor matrix (`scale = 1`, `const = 2`, `residual = 0`)
    encoding `2 p_{000}^2 + p_{100}^2 + p_{010}^2 + p_{001}^2 ≡ 2 - (x_0 + x_1 + x_2) (mod x_0 x_1 x_2)`. -/
def certTree_3 : BinTree (List Int) :=
  (.node 3
    (.node 1 (.leaf [1, 1, 0, 0, 0]) (.node 1 (.leaf [-1, -1, 1, 0, 0]) (.leaf [-1, -1, 0, 1, 0])))
    (.node 2
      (.node 1 (.leaf [-1, -1, 0, 0, 1]) (.leaf [1, 1, -1, -1, 0]))
      (.node 1 (.leaf [1, 1, -1, 0, -1]) (.leaf [1, 1, 0, -1, -1]))))

theorem cert3_zero_residual : gramResidual 3 1 (treeFactor 3 certTree_3) = 0 := by decide

theorem cert3_ok : checkGramBound 3 1 2 1 (treeFactor 3 certTree_3) = true := by decide

/-- `L_2(3) ≤ 2`, kernel-checked via the zero-residual 5-column integer Gram certificate. -/
theorem l2_triple_upper {D : Nat} {μ : Supp4 → Int} (h : FeasibleL2 3 D μ) :
    sumObj 3 μ ≤ 2 * (D : Int) := by
  have h1 := lasserre2_of_checkGramBound cert3_ok h
  omega

theorem l2Upper_3 {Q : Int} (hQ : 0 ≤ Q) : L2Upper Q 3 (2 * Q) := by
  intro D μ h
  have hm := Int.mul_le_mul_of_nonneg_left (l2_triple_upper h) hQ
  have e : Q * (2 * (D : Int)) = 2 * Q * (D : Int) := by ac_rfl
  rw [e] at hm
  exact hm

/-! #### 6b. LIVE Kernel-Checked `N = 8` Separation Certificate (`L_2(8) ≤ 4.02169753 < 60/13 = SA_1^+(8)`) -/

/-- Exact 37×9 integer Gram factor matrix for `N = 8` (`scale = 10000`, generated by
    `lab/astra_lasserre2/export_lean_cert.py`, cross-checked against `lab/astra_lasserre2/check.py`:
    `const = 401272690`, `residual = 897063`, `denom = 100000000`). -/
def certTree_8 : BinTree (List Int) :=
  (.node 18 (.node 9 (.node 4 (.node 2 (.node 1 (.leaf [0, -302, 250, 0, -2067, 0, 0, 14776, -13361]) (.leaf [-201, -612, 3297, 1150, -5747, 2081, 4897, -2790, 6049])) (.node 1 (.leaf [-201, -2454, 2421, -1735, 5188, -3178, -1990, -726, 5468]) (.leaf [167, 2471, 2023, -711, 1452, 703, -3073, 776, 7142]))) (.node 2 (.node 1 (.leaf [43, -1093, -4088, -5990, -1459, -848, 45, 338, 10695]) (.leaf [-43, -1093, -4088, 5990, -1459, 848, -45, 338, 10695])) (.node 1 (.leaf [-167, 2471, 2023, 711, 1452, -703, 3073, 776, 7142]) (.node 1 (.leaf [201, -2454, 2421, 1735, 5188, 3178, 1990, -726, 5468]) (.leaf [201, -612, 3297, -1150, -5747, -2081, -4897, -2790, 6049]))))) (.node 4 (.node 2 (.node 1 (.leaf [190, 850, -2068, 500, 386, -3883, 2063, -319, -491]) (.leaf [4, -579, -1942, -971, 1960, -5664, 1595, -682, -1081])) (.node 1 (.leaf [143, -271, -1437, 2325, -3820, -2884, 5487, -2278, -1099]) (.leaf [-20, 1401, 98, 4209, 4375, 1130, -7357, -822, 2325]))) (.node 2 (.node 1 (.leaf [116, 974, 196, 1908, -1045, 1471, 3616, -2564, -5659]) (.leaf [-55, -573, 733, 902, 698, -27, 3511, -3335, -7003])) (.node 1 (.leaf [24, 211, 86, -1774, 1979, -3548, -3044, -2052, -5958]) (.node 1 (.leaf [78, 1871, 706, -4277, -865, 6098, 1774, -1931, 2369]) (.leaf [-102, -1087, 422, -1139, -1322, -3020, -15, -3379, -5938])))))) (.node 9 (.node 4 (.node 2 (.node 1 (.leaf [0, 139, 3093, 0, 592, 0, 0, -3523, -11309]) (.leaf [144, -650, -1677, -181, 933, -229, -2182, -2242, -2559])) (.node 1 (.leaf [90, 262, -1702, -64, -395, 1600, -1102, -2186, -2187]) (.leaf [0, -1377, -1248, 0, 426, 0, 0, -3122, -3227]))) (.node 2 (.node 1 (.leaf [102, -1087, 422, 1139, -1322, 3020, 15, -3379, -5938]) (.leaf [55, -573, 733, -902, 698, 27, -3511, -3335, -7003])) (.node 1 (.leaf [85, 1234, -1502, 485, 652, -952, -1309, -1648, -2568]) (.node 1 (.leaf [0, 1741, -1703, 0, -2274, 0, 0, -2241, -1879]) (.leaf [-90, 262, -1702, 64, -395, -1600, 1102, -2186, -2187]))))) (.node 5 (.node 2 (.node 1 (.leaf [-78, 1871, 706, 4277, -865, -6098, -1774, -1931, 2369]) (.leaf [-116, 974, 196, -1908, -1045, -1471, -3616, -2564, -5659])) (.node 1 (.leaf [-143, -271, -1437, -2325, -3820, 2884, -5487, -2278, -1099]) (.node 1 (.leaf [0, 387, -2040, 0, 3518, 0, 0, -1273, -2381]) (.leaf [-85, 1234, -1502, -485, 652, 952, 1309, -1648, -2568])))) (.node 2 (.node 1 (.leaf [-144, -650, -1677, 181, 933, 229, 2182, -2242, -2559]) (.leaf [-24, 211, 86, 1774, 1979, 3548, 3044, -2052, -5958])) (.node 1 (.leaf [20, 1401, 98, -4209, 4375, -1130, 7357, -822, 2325]) (.node 1 (.leaf [-4, -579, -1942, 971, 1960, 5664, -1595, -682, -1081]) (.leaf [-190, 850, -2068, -500, 386, 3883, -2063, -319, -491])))))))

theorem cert8_ok : checkGramBound 8 10000 402169753 100000000 (treeFactor 8 certTree_8) = true := by
  decide

/-- Live kernel-checked upper bound: `L_2(8) ≤ 402169753 / 100000000` (`4.02169753`). -/
theorem l2_upper_8 {D : Nat} {μ : Supp4 → Int} (h : FeasibleL2 8 D μ) :
    100000000 * sumObj 8 μ ≤ 402169753 * (D : Int) :=
  lasserre2_of_checkGramBound cert8_ok h

/-- Live kernel-checked strict separation at `N = 8`: `L_2(8) < 60 / 13 = SA_1^+(8)`. -/
theorem l2_strict_sep_sa1_8 {D : Nat} {μ : Supp4 → Int} (h : FeasibleL2 8 D μ) :
    13 * sumObj 8 μ < 60 * (D : Int) := by
  have hub := l2_upper_8 h
  have hD := h.D_pos
  omega

/-! #### 6c. LIVE Kernel-Checked `N = 10` Separation Certificate (`L_2(10) ≤ 5.01849601 < 137/27 = U(10) < 166/29 = SA_1^+(10)`) -/

/-- Exact 56×14 integer Gram factor matrix for `N = 10` (`scale = 10000`, generated by
    `lab/astra_lasserre2/export_lean_cert.py`, cross-checked against `lab/astra_lasserre2/check.py`:
    `const = 499990592`, `residual = 1859009`, `denom = 100000000`). -/
def certTree_10 : BinTree (List Int) :=
  (.node 28 (.node 14 (.node 7 (.node 3 (.node 1 (.leaf [3, 0, 261, 0, 343, 0, 0, 160, -640, 430, 0, 683, 0, 22332]) (.node 1 (.leaf [88, -357, 5, 754, -319, 2513, -408, -649, -2873, -1116, 1787, -1420, 718, -2956]) (.leaf [465, 145, 1950, 400, 1532, 1132, -1053, 329, -1223, 1573, -374, 191, 3965, -3241]))) (.node 2 (.node 1 (.leaf [-319, 494, 1705, -2055, 17, -1439, 458, -287, 509, -900, 231, -1252, 577, -2630]) (.leaf [30, 38, 1913, 1169, -192, 1007, 3203, 1603, -1184, 1828, -1001, 116, -795, -3128])) (.node 1 (.leaf [-115, -188, 107, -1922, 2532, -117, 257, -2144, 2084, 545, 122, 2050, -1140, -3044]) (.leaf [-115, 188, 107, 1922, 2532, 117, -257, -2144, 2084, 545, -122, 2050, 1140, -3044])))) (.node 3 (.node 1 (.leaf [30, -38, 1913, -1169, -192, -1007, -3203, 1603, -1184, 1828, 1001, 116, 795, -3128]) (.node 1 (.leaf [-319, -494, 1705, 2055, 17, 1439, -458, -287, 509, -900, -231, -1252, -577, -2630]) (.leaf [465, -145, 1950, -400, 1532, -1132, 1053, 329, -1223, 1573, 374, 191, -3965, -3241]))) (.node 2 (.node 1 (.leaf [88, 357, 5, -754, -319, -2513, 408, -649, -2873, -1116, -1787, -1420, -718, -2956]) (.leaf [-178, -47, -654, -1933, -602, 829, 385, -274, -371, -1775, -839, -167, 575, -1332])) (.node 1 (.leaf [-167, -1033, -1503, 711, 2036, -1377, 1235, 357, -935, 222, -1106, 5095, 5128, -1809]) (.leaf [-291, -789, -843, -973, -889, 2260, 3629, -4339, -350, 1373, -1971, -1123, -1041, -1480]))))) (.node 7 (.node 3 (.node 1 (.leaf [-537, 290, -1169, -420, 1593, -2131, -1684, 3574, 1033, 2368, 312, -2544, -51, -1004]) (.node 1 (.leaf [238, 344, -1708, 511, -522, 1023, 909, -787, 240, -119, -1059, 37, -603, -752]) (.leaf [285, 793, -899, -774, 337, 399, 1082, -1209, 364, -4, -1448, -903, -203, -634]))) (.node 2 (.node 1 (.leaf [233, -368, -23, 707, -489, -2860, 2317, 1960, 59, -2428, 2942, 2834, -1900, -1016]) (.leaf [-269, -394, -761, 464, 18, -544, -2317, 291, -2787, -2410, -3907, 421, -5588, -1141])) (.node 1 (.leaf [405, 475, -1580, 524, -1391, -962, 644, 2193, -657, 4850, 851, 2617, 2303, -1507]) (.leaf [-68, 731, 106, -518, -775, 1485, 1187, 375, 2349, -1071, 713, 1431, 1439, -894])))) (.node 3 (.node 1 (.leaf [140, -158, -380, -1119, -1054, -1264, 1110, -249, 327, 2291, -693, -2139, -1892, 322]) (.node 1 (.leaf [102, 493, -1011, 2055, 619, -660, 417, 2327, 1788, -1380, -2358, -6124, -3161, -1086]) (.leaf [87, -84, -625, -320, -962, 1070, 457, 489, -3447, -2225, 5511, -1009, -5648, -1306]))) (.node 2 (.node 1 (.leaf [-66, -274, 101, 658, -765, -817, 70, 378, 2354, -1090, -1149, 1406, -1564, -900]) (.leaf [-17, 0, 871, 0, -3544, 0, 0, 1138, 3058, 363, 0, 1097, 0, -1953])) (.node 1 (.leaf [-532, 779, 476, 904, -2424, -494, 2778, -1502, -100, 2494, -1130, 198, -909, -619]) (.leaf [243, -108, -1729, 348, -525, 387, -357, -764, 267, -140, -615, 102, -602, -828])))))) (.node 14 (.node 7 (.node 3 (.node 1 (.leaf [290, 345, -926, -931, 353, -195, -179, -1183, 388, -36, -1003, -874, -172, -712]) (.node 1 (.leaf [-964, 0, -1365, 0, 150, 0, 0, 425, -330, 969, 0, -1270, 0, -566]) (.leaf [-66, 274, 101, -658, -765, 817, -70, 378, 2354, -1090, 1149, 1406, 1564, -900]))) (.node 2 (.node 1 (.leaf [-68, -731, 106, 518, -775, -1485, -1187, 375, 2349, -1071, -713, 1431, -1439, -894]) (.leaf [90, -162, 207, -1834, -1480, -1082, 574, 630, 1172, -1076, -1273, 20, -524, -367])) (.node 1 (.leaf [25, -97, -436, -568, -688, -2709, 1274, 729, 906, -1280, -40, 1596, 764, -264]) (.leaf [387, 0, -307, 0, -1659, 0, 0, 925, 254, -1106, 0, 149, 0, -418])))) (.node 3 (.node 1 (.leaf [290, -345, -926, 931, 353, 195, 179, -1183, 388, -36, 1003, -874, 172, -712]) (.node 1 (.leaf [87, 84, -625, 320, -962, -1070, -457, 489, -3447, -2225, -5511, -1009, 5648, -1306]) (.leaf [405, -475, -1580, -524, -1391, 962, -644, 2193, -657, 4850, -851, 2617, -2303, -1507]))) (.node 2 (.node 1 (.leaf [285, -793, -899, 774, 337, -399, -1082, -1209, 364, -4, 1448, -903, 203, -634]) (.leaf [-272, -73, 56, -1320, -469, 1564, -685, 416, 1805, -1257, -1267, 1435, -1360, -259])) (.node 1 (.leaf [-338, 0, -579, 0, 304, 0, 0, 540, 1532, -1460, 0, 3029, 0, -116]) (.leaf [25, 97, -436, 568, -688, 2709, -1274, 729, 906, -1280, 40, 1596, -764, -264]))))) (.node 7 (.node 3 (.node 1 (.leaf [243, 108, -1729, -348, -525, -387, 357, -764, 267, -140, 615, 102, 602, -828]) (.node 1 (.leaf [102, -493, -1011, -2055, 619, 660, -417, 2327, 1788, -1380, 2358, -6124, 3161, -1086]) (.leaf [-269, 394, -761, -464, 18, 544, 2317, 291, -2787, -2410, 3907, 421, 5588, -1141]))) (.node 2 (.node 1 (.leaf [238, -344, -1708, -511, -522, -1023, -909, -787, 240, -119, 1059, 37, 603, -752]) (.leaf [-291, 789, -843, 973, -889, -2260, -3629, -4339, -350, 1373, 1971, -1123, 1041, -1480])) (.node 1 (.leaf [690, 0, -173, 0, 1146, 0, 0, -2471, 4140, -218, 0, -1739, 0, -259]) (.leaf [-272, 73, 56, 1320, -469, -1564, 685, 416, 1805, -1257, 1267, 1435, 1360, -259])))) (.node 3 (.node 1 (.leaf [90, 162, 207, 1834, -1480, 1082, -574, 630, 1172, -1076, 1273, 20, 524, -367]) (.node 1 (.leaf [-532, -779, 476, -904, -2424, 494, -2778, -1502, -100, 2494, 1130, 198, 909, -619]) (.leaf [140, 158, -380, 1119, -1054, 1264, -1110, -249, 327, 2291, 693, -2139, 1892, 322]))) (.node 2 (.node 1 (.leaf [233, 368, -23, -707, -489, 2860, -2317, 1960, 59, -2428, -2942, 2834, 1900, -1016]) (.leaf [-537, -290, -1169, 420, 1593, 2131, 1684, 3574, 1033, 2368, -312, -2544, 51, -1004])) (.node 1 (.leaf [-167, 1033, -1503, -711, 2036, 1377, -1235, 357, -935, 222, 1106, 5095, -5128, -1809]) (.leaf [-178, 47, -654, 1933, -602, -829, -385, -274, -371, -1775, 839, -167, -575, -1332])))))))

theorem cert10_ok : checkGramBound 10 10000 501849601 100000000 (treeFactor 10 certTree_10) = true := by
  decide

/-- Live kernel-checked upper bound: `L_2(10) ≤ 501849601 / 100000000` (`5.01849601`). -/
theorem l2_upper_10 {D : Nat} {μ : Supp4 → Int} (h : FeasibleL2 10 D μ) :
    100000000 * sumObj 10 μ ≤ 501849601 * (D : Int) :=
  lasserre2_of_checkGramBound cert10_ok h

/-- Live kernel-checked strict separation at `N = 10`: `L_2(10) < 137 / 27 = U(10)`
    (separating order-2 Lasserre strictly below pure linear round-2 Sherali-Adams!). -/
theorem l2_strict_sep_sa2_10 {D : Nat} {μ : Supp4 → Int} (h : FeasibleL2 10 D μ) :
    27 * sumObj 10 μ < 137 * (D : Int) := by
  have hub := l2_upper_10 h
  have hD := h.D_pos
  omega

/-- Live kernel-checked strict separation at `N = 10`: `L_2(10) < 166 / 29 = SA_1^+(10)`. -/
theorem l2_strict_sep_sa1_10 {D : Nat} {μ : Supp4 → Int} (h : FeasibleL2 10 D μ) :
    29 * sumObj 10 μ < 166 * (D : Int) := by
  have hub := l2_upper_10 h
  have hD := h.D_pos
  omega

/-! ### 7. Unconditional Lower Half (`1 ≤ N ≤ 16`) and `N = 17` Witness (`check.py:41`) -/

/-- Explicit 0-indexed 3-AP-free witness `{0, 1, 3, 4, 9, 10, 12, 13}` (1-indexed `{1,2,4,5,10,11,13,14}` in `check.py`). -/
def witnessA (i : Nat) : Bool :=
  i == 0 || i == 1 || i == 3 || i == 4 || i == 9 || i == 10 || i == 12 || i == 13

/-- Explicit 0-indexed 3-AP-free witness `{0, 1, 3, 7, 8}` (1-indexed `{1,2,4,8,9}` in `check.py`). -/
def witnessB (i : Nat) : Bool :=
  i == 0 || i == 1 || i == 3 || i == 7 || i == 8

theorem witnessA_free : is3APFreeBool 17 witnessA = true := by decide
theorem witnessB_free : is3APFreeBool 17 witnessB = true := by decide

private theorem is3APFreeBool_mono {N M : Nat} {p : Nat → Bool} (hNM : N ≤ M)
    (hfree : is3APFreeBool M p = true) : is3APFreeBool N p = true := by
  unfold is3APFreeBool at hfree ⊢
  simp only [List.all_eq_true, List.mem_range] at hfree ⊢
  intro a ha d hd
  by_cases hcond : 0 < d ∧ a + 2 * d < N
  · have hM := hfree a (by omega) d (by omega)
    have hcondM : 0 < d ∧ a + 2 * d < M := ⟨hcond.1, by omega⟩
    rw [ite_eq_left hcondM] at hM
    rw [ite_eq_left hcond]
    exact hM
  · simp [hcond]

/-- **Unconditional Lower Half of P1 Proposition 5.14 (`1 ≤ N ≤ 16`)**:
    For every `1 ≤ N ≤ 16`, restricting either `witnessA` or `witnessB` to `[0, N)` yields
    an integral `FeasibleL2 N 1` moment with `2 * sumObj N μ ≥ N` (so `L_2(N) ≥ N / 2`). -/
theorem lasserre2_ge_half_le_16 {N : Nat} (h1 : 1 ≤ N) (h16 : N ≤ 16) :
    ∃ μ : Supp4 → Int, FeasibleL2 N 1 μ ∧ (N : Int) ≤ 2 * sumObj N μ := by
  have hcases :
      N = 1 ∨ N = 2 ∨ N = 3 ∨ N = 4 ∨ N = 5 ∨ N = 6 ∨ N = 7 ∨ N = 8 ∨
      N = 9 ∨ N = 10 ∨ N = 11 ∨ N = 12 ∨ N = 13 ∨ N = 14 ∨ N = 15 ∨ N = 16 := by omega
  rcases hcases with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  -- Witness A reaches half on N ∈ {1,2,3,4,5,6,7,8,10,11,12,13,14,15,16}; Witness B covers N = 9 (5/9).
  · exact ⟨fun S => if S.allSat witnessA then 1 else 0,
      integral_L2_feasible (is3APFreeBool_mono (by decide) witnessA_free), by decide⟩
  · exact ⟨fun S => if S.allSat witnessA then 1 else 0,
      integral_L2_feasible (is3APFreeBool_mono (by decide) witnessA_free), by decide⟩
  · exact ⟨fun S => if S.allSat witnessA then 1 else 0,
      integral_L2_feasible (is3APFreeBool_mono (by decide) witnessA_free), by decide⟩
  · exact ⟨fun S => if S.allSat witnessA then 1 else 0,
      integral_L2_feasible (is3APFreeBool_mono (by decide) witnessA_free), by decide⟩
  · exact ⟨fun S => if S.allSat witnessA then 1 else 0,
      integral_L2_feasible (is3APFreeBool_mono (by decide) witnessA_free), by decide⟩
  · exact ⟨fun S => if S.allSat witnessA then 1 else 0,
      integral_L2_feasible (is3APFreeBool_mono (by decide) witnessA_free), by decide⟩
  · exact ⟨fun S => if S.allSat witnessA then 1 else 0,
      integral_L2_feasible (is3APFreeBool_mono (by decide) witnessA_free), by decide⟩
  · exact ⟨fun S => if S.allSat witnessA then 1 else 0,
      integral_L2_feasible (is3APFreeBool_mono (by decide) witnessA_free), by decide⟩
  · exact ⟨fun S => if S.allSat witnessB then 1 else 0,
      integral_L2_feasible (is3APFreeBool_mono (by decide) witnessB_free), by decide⟩
  · exact ⟨fun S => if S.allSat witnessA then 1 else 0,
      integral_L2_feasible (is3APFreeBool_mono (by decide) witnessA_free), by decide⟩
  · exact ⟨fun S => if S.allSat witnessA then 1 else 0,
      integral_L2_feasible (is3APFreeBool_mono (by decide) witnessA_free), by decide⟩
  · exact ⟨fun S => if S.allSat witnessA then 1 else 0,
      integral_L2_feasible (is3APFreeBool_mono (by decide) witnessA_free), by decide⟩
  · exact ⟨fun S => if S.allSat witnessA then 1 else 0,
      integral_L2_feasible (is3APFreeBool_mono (by decide) witnessA_free), by decide⟩
  · exact ⟨fun S => if S.allSat witnessA then 1 else 0,
      integral_L2_feasible (is3APFreeBool_mono (by decide) witnessA_free), by decide⟩
  · exact ⟨fun S => if S.allSat witnessA then 1 else 0,
      integral_L2_feasible (is3APFreeBool_mono (by decide) witnessA_free), by decide⟩
  · exact ⟨fun S => if S.allSat witnessA then 1 else 0,
      integral_L2_feasible (is3APFreeBool_mono (by decide) witnessA_free), by decide⟩

/-- At `N = 17`, `witnessA` attains objective `8` (`L_2(17) ≥ 8`). -/
theorem lasserre2_ge_8_at_17 :
    ∃ μ : Supp4 → Int, FeasibleL2 17 1 μ ∧ sumObj 17 μ = 8 :=
  ⟨fun S => if S.allSat witnessA then 1 else 0, integral_L2_feasible witnessA_free, by decide⟩

/-! ### 8. All-`N ≥ 17` Threshold Block-Cover & Limiting Density (P1 Proposition 5.14) -/

/-- Common exact rational denominator `5 * 10^15` of `block.json`, `block19.json`, `block23.json`. -/
def Q5 : Int := 5000000000000000

/-- Exact rational upper bounds from `lab/astra_lasserre2/{block,block19,block23}.json`,
    verified by `lab/astra_lasserre2/check.py` (whose algebraic soundness is proved unconditionally
    by `lasserre2_gram_sound` above). -/
structure CertifiedL2Blocks : Prop where
  b17 : L2Upper Q5 17 40007124496144471
  b19 : L2Upper Q5 19 41311698349313621
  b23 : L2Upper Q5 23 46363623121702599

/-- Exact strict base ceiling (scaled by `Q5`) for every `m ∈ {17..33}`, matching `check.py:57-60`. -/
def l2BaseBound : Nat → Int
  | 17 => 40007124496144471
  | 18 => 41311698349313621
  | 19 => 41311698349313621
  | 20 => 46363623121702599
  | 21 => 46363623121702599
  | 22 => 46363623121702599
  | 23 => 46363623121702599
  | 24 => 46363623121702599 + 1 * Q5   -- 23 + 1
  | 25 => 46363623121702599 + 2 * Q5   -- 23 + 2
  | 26 => 46363623121702599 + 2 * Q5   -- 23 + 3
  | 27 => 46363623121702599 + 3 * Q5   -- 23 + 3 + 1
  | 28 => 46363623121702599 + 4 * Q5   -- 23 + 3 + 2
  | 29 => 46363623121702599 + 4 * Q5   -- 23 + 3 + 3
  | 30 => 46363623121702599 + 5 * Q5   -- 23 + 3 + 3 + 1
  | 31 => 46363623121702599 + 6 * Q5   -- 23 + 3 + 3 + 2
  | 32 => 46363623121702599 + 6 * Q5   -- 23 + 3 + 3 + 3
  | _  => 46363623121702599 + 7 * Q5   -- 23 + 3 + 3 + 3 + 1 (m = 33)

/-- Explicit uniform strict ceiling (scaled by `Q5`) for every `N ≥ 17`,
    obtained by splitting `N = m + 17 * t` with `m ∈ {17..33}`. -/
def l2StrictCeiling (N : Nat) : Int :=
  let t := (N - 17) / 17
  let m := 17 + (N - 17) % 17
  l2BaseBound m + (t : Int) * 40007124496144471

/-- Exact minimum strict margin below `N/2` across `17 ≤ m ≤ 33` is `1136376878297401 / Q5`
    (attained at `m = 31`), matching `check.py:64`. -/
theorem min_margin_17_33 {m : Nat} (h17 : 17 ≤ m) (h33 : m ≤ 33) :
    2 * 1136376878297401 ≤ (m : Int) * Q5 - 2 * l2BaseBound m := by
  have hcases :
      m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 20 ∨ m = 21 ∨ m = 22 ∨ m = 23 ∨ m = 24 ∨ m = 25 ∨
      m = 26 ∨ m = 27 ∨ m = 28 ∨ m = 29 ∨ m = 30 ∨ m = 31 ∨ m = 32 ∨ m = 33 := by omega
  rcases hcases with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem l2StrictCeiling_lt_half {N : Nat} (hN : 17 ≤ N) :
    2 * l2StrictCeiling N < (N : Int) * Q5 := by
  unfold l2StrictCeiling
  dsimp only []
  have hdiv : N = (17 + (N - 17) % 17) + 17 * ((N - 17) / 17) := by omega
  have hmod : (N - 17) % 17 < 17 := Nat.mod_lt _ (by decide)
  have hm_margin := min_margin_17_33 (m := 17 + (N - 17) % 17) (by omega) (by omega)
  generalize ht : (N - 17) / 17 = t at hdiv ⊢
  have hN_cast : (N : Int) = ((17 + (N - 17) % 17 : Nat) : Int) + 17 * (t : Int) := by omega
  rw [hN_cast, Int.add_mul]
  have hstep : 2 * ((t : Int) * 40007124496144471) ≤ 17 * (t : Int) * Q5 := by
    have h1 : (2 * 40007124496144471 : Int) ≤ 17 * Q5 := by decide
    have hm := Int.mul_le_mul_of_nonneg_left h1 (by omega : (0 : Int) ≤ (t : Int))
    have eL : (t : Int) * (2 * 40007124496144471) = 2 * ((t : Int) * 40007124496144471) := by ac_rfl
    have eR : (t : Int) * (17 * Q5) = 17 * (t : Int) * Q5 := by ac_rfl
    rw [eL, eR] at hm
    exact hm
  omega

/-- **Complete All-`N ≥ 17` Threshold Block-Cover Theorem (P1 Proposition 5.14)**:
    Given the three certified Gram bounds (`N = 17, 19, 23`), EVERY `N ≥ 17` satisfies
    `L2Upper Q5 N (l2StrictCeiling N)` with `2 * l2StrictCeiling N < N * Q5`, hence
    `2 * sumObj N μ < N * D` for every `FeasibleL2 N D μ`. -/
theorem lasserre2_below_half_all_ge_17 (hb : CertifiedL2Blocks) :
    ∀ N : Nat, 17 ≤ N →
      L2Upper Q5 N (l2StrictCeiling N) ∧
      2 * l2StrictCeiling N < (N : Int) * Q5 ∧
      (∀ (D : Nat) (μ : Supp4 → Int), FeasibleL2 N D μ → 2 * sumObj N μ < (N : Int) * (D : Int)) := by
  have hQ5 : (0 : Int) ≤ Q5 := by decide
  have h1 : L2Upper Q5 1 Q5 := l2Upper_1 hQ5
  have h2 : L2Upper Q5 2 (2 * Q5) := by
    have ha := L2_subadditive h1 h1
    have e : Q5 + Q5 = 2 * Q5 := by decide
    rw [e] at ha; exact ha
  have h3 : L2Upper Q5 3 (2 * Q5) := l2Upper_3 hQ5
  have hbase : ∀ m : Nat, 17 ≤ m → m ≤ 33 → L2Upper Q5 m (l2BaseBound m) := by
    intro m h17 h33
    have hcases :
        m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 20 ∨ m = 21 ∨ m = 22 ∨ m = 23 ∨ m = 24 ∨ m = 25 ∨
        m = 26 ∨ m = 27 ∨ m = 28 ∨ m = 29 ∨ m = 30 ∨ m = 31 ∨ m = 32 ∨ m = 33 := by omega
    rcases hcases with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hb.b17
    · exact L2_mono (by decide : 18 ≤ 19) hb.b19
    · exact hb.b19
    · exact L2_mono (by decide : 20 ≤ 23) hb.b23
    · exact L2_mono (by decide : 21 ≤ 23) hb.b23
    · exact L2_mono (by decide : 22 ≤ 23) hb.b23
    · exact hb.b23
    · simpa [l2BaseBound] using L2_subadditive hb.b23 h1
    · simpa [l2BaseBound] using L2_subadditive hb.b23 h2
    · simpa [l2BaseBound] using L2_subadditive hb.b23 h3
    · have h4 := L2_subadditive h3 h1
      have ha := L2_subadditive hb.b23 h4
      have e : 46363623121702599 + (2 * Q5 + Q5) = l2BaseBound 27 := by decide
      rw [e] at ha; exact ha
    · have h5 := L2_subadditive h3 h2
      have ha := L2_subadditive hb.b23 h5
      have e : 46363623121702599 + (2 * Q5 + 2 * Q5) = l2BaseBound 28 := by decide
      rw [e] at ha; exact ha
    · have h6 := L2_subadditive h3 h3
      have ha := L2_subadditive hb.b23 h6
      have e : 46363623121702599 + (2 * Q5 + 2 * Q5) = l2BaseBound 29 := by decide
      rw [e] at ha; exact ha
    · have h7 := L2_subadditive (L2_subadditive h3 h3) h1
      have ha := L2_subadditive hb.b23 h7
      have e : 46363623121702599 + (2 * Q5 + 2 * Q5 + Q5) = l2BaseBound 30 := by decide
      rw [e] at ha; exact ha
    · have h8 := L2_subadditive (L2_subadditive h3 h3) h2
      have ha := L2_subadditive hb.b23 h8
      have e : 46363623121702599 + (2 * Q5 + 2 * Q5 + 2 * Q5) = l2BaseBound 31 := by decide
      rw [e] at ha; exact ha
    · have h9 := L2_subadditive (L2_subadditive h3 h3) h3
      have ha := L2_subadditive hb.b23 h9
      have e : 46363623121702599 + (2 * Q5 + 2 * Q5 + 2 * Q5) = l2BaseBound 32 := by decide
      rw [e] at ha; exact ha
    · have h10 := L2_subadditive (L2_subadditive (L2_subadditive h3 h3) h3) h1
      have ha := L2_subadditive hb.b23 h10
      have e : 46363623121702599 + (2 * Q5 + 2 * Q5 + 2 * Q5 + Q5) = l2BaseBound 33 := by decide
      rw [e] at ha; exact ha
  have hind : ∀ (t m : Nat), 17 ≤ m → m ≤ 33 →
      L2Upper Q5 (m + 17 * t) (l2BaseBound m + (t : Int) * 40007124496144471) := by
    intro t
    induction t with
    | zero =>
      intro m h17 h33
      simpa using hbase m h17 h33
    | succ t ih =>
      intro m h17 h33
      have e1 : m + 17 * (t + 1) = (m + 17 * t) + 17 := by omega
      have e2 : l2BaseBound m + ((t + 1 : Nat) : Int) * 40007124496144471 =
          (l2BaseBound m + (t : Int) * 40007124496144471) + 40007124496144471 := by omega
      rw [e1, e2]
      exact L2_subadditive (ih m h17 h33) hb.b17
  intro N hN
  have hdecomp : N = (17 + (N - 17) % 17) + 17 * ((N - 17) / 17) := by omega
  have hup : L2Upper Q5 N (l2StrictCeiling N) := by
    have hstep := hind ((N - 17) / 17) (17 + (N - 17) % 17) (by omega) (by omega)
    unfold l2StrictCeiling
    rw [← hdecomp] at hstep
    exact hstep
  have hlt := l2StrictCeiling_lt_half hN
  refine ⟨hup, hlt, fun D μ h => ?_⟩
  have hQ5_pos : (0 : Int) < Q5 := by decide
  have hD_pos : (0 : Int) < (D : Int) := by have := h.D_pos; omega
  have hub := hup D μ h
  have h2ub : Q5 * (2 * sumObj N μ) ≤ (2 * l2StrictCeiling N) * (D : Int) := by
    have hm := Int.mul_le_mul_of_nonneg_left hub (by decide : (0 : Int) ≤ 2)
    have eL : 2 * (Q5 * sumObj N μ) = Q5 * (2 * sumObj N μ) := by ac_rfl
    have eR : 2 * (l2StrictCeiling N * (D : Int)) = (2 * l2StrictCeiling N) * (D : Int) := by ac_rfl
    rw [eL, eR] at hm; exact hm
  have hstrict : (2 * l2StrictCeiling N) * (D : Int) < Q5 * ((N : Int) * (D : Int)) := by
    have hdiff : 2 * l2StrictCeiling N + 1 ≤ (N : Int) * Q5 := by omega
    have hm := Int.mul_le_mul_of_nonneg_right hdiff (by omega : (0 : Int) ≤ (D : Int))
    rw [Int.add_mul, Int.one_mul] at hm
    have eR : (N : Int) * Q5 * (D : Int) = Q5 * ((N : Int) * (D : Int)) := by ac_rfl
    rw [eR] at hm
    omega
  by_cases hok : 2 * sumObj N μ < (N : Int) * (D : Int)
  · exact hok
  · exfalso
    have hge : (N : Int) * (D : Int) ≤ 2 * sumObj N μ := by omega
    have hm := Int.mul_le_mul_of_nonneg_left hge (by omega : (0 : Int) ≤ Q5)
    omega

/-- Subadditive bound for any `N` by 23-blocks + unit remainders:
    `Q5 * sumObj N μ ≤ ((N / 23) * 46363623121702599 + (N % 23) * Q5) * D`. -/
theorem lasserre2_upper_via_23 (h23 : L2Upper Q5 23 46363623121702599) :
    ∀ N : Nat, L2Upper Q5 N (((N / 23 : Nat) : Int) * 46363623121702599 + ((N % 23 : Nat) : Int) * Q5) := by
  have hQ5 : (0 : Int) ≤ Q5 := by decide
  have hunit : ∀ r : Nat, L2Upper Q5 r ((r : Int) * Q5) := by
    intro r
    induction r with
    | zero =>
      intro D μ _
      simp [sumObj, sumRange]
    | succ r ih =>
      have e : ((r + 1 : Nat) : Int) * Q5 = (r : Int) * Q5 + Q5 := by
        dsimp [Q5]; omega
      rw [e]
      exact L2_subadditive ih (l2Upper_1 hQ5)
  have hblocks : ∀ q : Nat, L2Upper Q5 (23 * q) ((q : Int) * 46363623121702599) := by
    intro q
    induction q with
    | zero =>
      intro D μ _
      simp [sumObj, sumRange]
    | succ q ih =>
      have e1 : 23 * (q + 1) = 23 * q + 23 := by omega
      have e2 : ((q + 1 : Nat) : Int) * 46363623121702599 =
          (q : Int) * 46363623121702599 + 46363623121702599 := by omega
      rw [e1, e2]
      exact L2_subadditive ih h23
  intro N
  have hdecomp : N = 23 * (N / 23) + (N % 23) := by omega
  have hcomb := L2_subadditive (hblocks (N / 23)) (hunit (N % 23))
  rw [← hdecomp] at hcomb
  exact hcomb

/-- Exact rational density comparison:
    `46363623121702599 / 115000000000000000 < 4032 / 10000 < 1 / 2`. -/
theorem lasserre2_density_lt_4032 :
    (46363623121702599 : Int) * 10000 < 4032 * 115000000000000000 ∧
    (4032 : Int) * 2 < 10000 := by
  decide

/-- **Exact `ε`-`N` Limiting Density Ceiling `46363623121702599 / 115000000000000000 < 0.4032 < 1/2`**:
    For every `k ≥ 1`, every `N ≥ 23 * k`, and every `FeasibleL2 N D μ`,
    `sumObj N μ / (N * D) ≤ 46363623121702599 / 115000000000000000 + 1 / k`,
    stated exactly in integer arithmetic as:
    `115000000000000000 * k * sumObj N μ ≤ (46363623121702599 * k + 115000000000000000) * N * D`. -/
theorem lasserre2_limiting_density_23 (h23 : L2Upper Q5 23 46363623121702599)
    (k : Nat) (hk : 1 ≤ k) (N : Nat) (hN : 23 * k ≤ N)
    {D : Nat} {μ : Supp4 → Int} (h : FeasibleL2 N D μ) :
    115000000000000000 * (k : Int) * sumObj N μ ≤
      (46363623121702599 * (k : Int) + 115000000000000000) * (N : Int) * (D : Int) := by
  have hub := lasserre2_upper_via_23 h23 N D μ h
  have h23k_nn : (0 : Int) ≤ 23 * (k : Int) := by omega
  have hmul := Int.mul_le_mul_of_nonneg_left hub h23k_nn
  have hrem_lt : N % 23 < 23 := Nat.mod_lt N (by decide)
  have h23q_le : 23 * (N / 23) ≤ N := Nat.mul_div_le N 23
  have hrhs_le :
      23 * (k : Int) * (((N / 23 : Nat) : Int) * 46363623121702599 + ((N % 23 : Nat) : Int) * Q5) ≤
      (46363623121702599 * (k : Int) + 115000000000000000) * (N : Int) := by
    have h1 : 23 * ((N / 23 : Nat) : Int) ≤ (N : Int) := by omega
    have h2 : (k : Int) * 46363623121702599 * (23 * ((N / 23 : Nat) : Int)) ≤
        (k : Int) * 46363623121702599 * (N : Int) :=
      Int.mul_le_mul_of_nonneg_left h1 (by omega)
    have h3 : ((N % 23 : Nat) : Int) ≤ 23 := by omega
    have h4 : 23 * (k : Int) ≤ (N : Int) := by omega
    have h5 : (23 * (k : Int)) * ((N % 23 : Nat) : Int) ≤ (N : Int) * 23 :=
      Int.le_trans
        (Int.mul_le_mul_of_nonneg_left h3 (by omega : (0 : Int) ≤ 23 * (k : Int)))
        (Int.mul_le_mul_of_nonneg_right h4 (by decide : (0 : Int) ≤ 23))
    have h6 : Q5 * ((23 * (k : Int)) * ((N % 23 : Nat) : Int)) ≤ Q5 * ((N : Int) * 23) :=
      Int.mul_le_mul_of_nonneg_left h5 (by decide)
    rw [Int.mul_add, Int.add_mul]
    have e1 : 23 * (k : Int) * (((N / 23 : Nat) : Int) * 46363623121702599) =
        (k : Int) * 46363623121702599 * (23 * ((N / 23 : Nat) : Int)) := by ac_rfl
    have e2 : 23 * (k : Int) * (((N % 23 : Nat) : Int) * Q5) =
        Q5 * ((23 * (k : Int)) * ((N % 23 : Nat) : Int)) := by ac_rfl
    have e3 : 46363623121702599 * (k : Int) * (N : Int) =
        (k : Int) * 46363623121702599 * (N : Int) := by ac_rfl
    have e4 : 115000000000000000 * (N : Int) = Q5 * ((N : Int) * 23) := by
      have : (115000000000000000 : Int) = Q5 * 23 := rfl
      rw [this]; ac_rfl
    rw [e1, e2, e3, e4]
    omega
  have hD_nn : (0 : Int) ≤ (D : Int) := by have := h.D_pos; omega
  have hrhs_D := Int.mul_le_mul_of_nonneg_right hrhs_le hD_nn
  have hL : 23 * (k : Int) * (Q5 * sumObj N μ) = 115000000000000000 * (k : Int) * sumObj N μ := by
    have : (115000000000000000 : Int) = 23 * Q5 := rfl
    rw [this]; ac_rfl
  have hR_assoc :
      23 * (k : Int) * ((((N / 23 : Nat) : Int) * 46363623121702599 + ((N % 23 : Nat) : Int) * Q5) * (D : Int)) =
      23 * (k : Int) * (((N / 23 : Nat) : Int) * 46363623121702599 + ((N % 23 : Nat) : Int) * Q5) * (D : Int) :=
    (Int.mul_assoc _ _ _).symm
  rw [hL, hR_assoc] at hmul
  exact Int.le_trans hmul hrhs_D

/-! ### 9. Negative Tamper Controls -/

/-- Tamper 1: tightening the certified `N = 8` numerator by 1 fails `checkGramBound`. -/
example : checkGramBound 8 10000 402169752 100000000 (treeFactor 8 certTree_8) = false := by
  decide

/-- Tamper 2: perturbing a single Gram factor entry (`row .empty`, first entry `0 → 1`) in `N = 8` fails. -/
example :
    let tampered : Row2 → List Int := fun r =>
      if r = .empty then [1, -302, 250, 0, -2067, 0, 0, 14776, -13361]
      else treeFactor 8 certTree_8 r
    checkGramBound 8 10000 402169753 100000000 tampered = false := by
  decide

/-- Tamper 3: tightening the certified `N = 10` numerator by 1 fails `checkGramBound`. -/
example : checkGramBound 10 10000 501849600 100000000 (treeFactor 10 certTree_10) = false := by
  decide

/-- Tamper 4: claiming `L_2(3) ≤ 199/100` (below true optimum `2`) with `certTree_3` fails. -/
example : checkGramBound 3 1 199 100 (treeFactor 3 certTree_3) = false := by
  decide

/-- Tamper 5: perturbing a single entry in `certTree_3` (`row .empty` `[1,1,0,0,0] → [2,1,0,0,0]`) fails. -/
example :
    let tampered : Row2 → List Int := fun r =>
      if r = .empty then [2, 1, 0, 0, 0] else treeFactor 3 certTree_3 r
    checkGramBound 3 1 2 1 tampered = false := by
  decide

end Lasserre2Cert
