/-!
# The Krawtchouk–Lasserre Telescoping Pivot Theorem & Universal Order-`t` Localizing Lasserre Linear Blindness on `H_k(N)` (`Q7`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard Lean 4.35.0
axioms (`[propext, Classical.choice, Quot.sound]`) formalization of a complete universal
phase diagram for the **Full Localizing Order-`t` Lasserre / Degree-`2t` Sum-of-Squares**
hierarchy `L_t^{\mathrm{loc}+}(H_k(N))` over `k`-AP hypergraphs `H_k(N)`:

## Headline Machine-Checked Theorems

1. **Exact Bernoulli Order-`t` Moment PSD & Top-Degree Diagonal Slack (`bernoulli_moment_psd`, `bernoulli_moment_top_slack`)**:
   For EVERY `N, t : Nat` and `0 ≤ p ≤ q` (`q > 0`), the integer-scaled Bernoulli(`p/q`)
   moment functional `μ(S) = p^|S| * q^(2t - |S|)` decomposes identically as a sum of squares
   over all subsets `T ⊆ [0, N)` of size `|T| ≤ t`, with exact top-degree diagonal slack:
     `quadMoment N t (muBern p q t) v ≥ p^t * (q - p)^t * ∑_{|T| = t} v(T)^2`.

2. **The Krawtchouk–Lasserre Telescoping Pivot Theorem (`krawtchouk_jacobi_pos`, `krawtchouk_jacobi_neg`, `krawtchouk_jacobi_psd_iff`, `localizing_bernoulli_psd_all_N`)**:
   For EVERY `k ≥ 3`, EVERY Lasserre level `t ≥ 1` (`t < k`), EVERY `N : Nat`, EVERY `k`-element
   set `P ⊆ [0, N)` (in particular every `k`-AP), and EVERY `0 < p < q`:
   - **Sufficiency:** Whenever `k * p ≤ (k - t) * q`, EVERY Order-`(t - 1)` localizing matrix
     `M_{t - 1}((k - 1 - ∑_{u ∈ P} x_u) · B(p/q))` is positive semidefinite for ALL `N : Nat`!
   - **Necessity / Exact Sharpness:** Whenever `(k - t) * q < k * p` (`0 < p < q`), an explicit
     telescoping kernel polynomial drives the Order-`(t - 1)` localizing quadratic form
     STRICTLY NEGATIVE (`< 0`), proving `α*(k, t) = (k - t) / k` is **EXACT**!

3. **Super-Critical Universal Full-Localizing Linear Blindness (`lasserre_supercritical_linear_barrier`)**:
   For EVERY `t ≥ 1`, EVERY `k ≥ 2 * t + 1`, and EVERY `N : Nat`:
     `L_t^{\mathrm{loc}+}(H_k(N)) ≥ ((k - t) / k) * N`
   (simultaneously satisfying `M_t(μ) ⪰ 0`, `μ(S) ≥ 0`, `μ(P) = 0` on all `k`-APs of size `≤ 2t`,
   AND EVERY Order-`(t - 1)` `k`-AP localizing matrix `M_{t - 1}(g_P · μ) ⪰ 0`!).

4. **Critical-Boundary (`k = 2 t`) Universal Full-Localizing Linear Blindness (`lasserre_critical_2t_barrier_all_t`)**:
   At `k = 2 * t` (`L_2(H_4), L_3(H_6), L_4(H_8), ...`), every `t`-subset belongs to at most
   `C(2t, 2) = t * (2t - 1)` `(2t)`-APs (quadratic, not exponential!), and `t * (2t - 1) * 2^t ≤ 5^t`
   for EVERY `t ≥ 2`, yielding the unconditional uniform all-`t`, all-`N` barrier:
     `L_t^{\mathrm{loc}+}(H_{2t}(N)) ≥ (2 / 7) * N`  (`∀ t ≥ 2, ∀ N : Nat`)!
   In particular, `L_2^{\mathrm{loc}+}(H_4(N)) ≥ (2 / 7) * N` (`lasserre_k4_t2_sharp_2_over_7`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LasserreLocalizingExact

/-! ## Section 1. Elementary Integer, List-Sum, and Binomial Helpers -/

def sumList {α : Type} : List α → (α → Int) → Int
  | [], _ => 0
  | x :: xs, f => f x + sumList xs f

theorem sumList_nil {α : Type} (f : α → Int) : sumList [] f = 0 := rfl

theorem sumList_cons {α : Type} (x : α) (xs : List α) (f : α → Int) :
    sumList (x :: xs) f = f x + sumList xs f := rfl

theorem sumList_append {α : Type} (L1 L2 : List α) (f : α → Int) :
    sumList (L1 ++ L2) f = sumList L1 f + sumList L2 f := by
  induction L1 with
  | nil => simp [sumList]
  | cons x xs ih => simp only [List.cons_append, sumList, ih]; omega

theorem sumList_map {α β : Type} (L : List α) (g : α → β) (f : β → Int) :
    sumList (L.map g) f = sumList L (fun x => f (g x)) := by
  induction L with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, sumList, ih]

theorem sumList_congr {α : Type} {L : List α} {f g : α → Int}
    (h : ∀ x ∈ L, f x = g x) : sumList L f = sumList L g := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumList]
    rw [h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem sumList_add {α : Type} (L : List α) (f g : α → Int) :
    sumList L (fun x => f x + g x) = sumList L f + sumList L g := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih => simp only [sumList, ih]; omega

theorem sumList_sub {α : Type} (L : List α) (f g : α → Int) :
    sumList L (fun x => f x - g x) = sumList L f - sumList L g := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih => simp only [sumList, ih]; omega

theorem sumList_mul_left {α : Type} (c : Int) (L : List α) (f : α → Int) :
    sumList L (fun x => c * f x) = c * sumList L f := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih => simp only [sumList, ih, Int.mul_add]

theorem sumList_mul_right {α : Type} (c : Int) (L : List α) (f : α → Int) :
    sumList L (fun x => f x * c) = sumList L f * c := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih => simp only [sumList, ih, Int.add_mul]

theorem sumList_const {α : Type} (L : List α) (c : Int) :
    sumList L (fun _ => c) = (L.length : Int) * c := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih =>
    simp only [sumList, ih, List.length_cons, Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

theorem sumList_zero {α : Type} (L : List α) : sumList L (fun _ => 0) = 0 := by
  rw [sumList_const, Int.mul_zero]

theorem sumList_eq_zero {α : Type} {L : List α} {f : α → Int}
    (h : ∀ x ∈ L, f x = 0) : sumList L f = 0 := by
  rw [sumList_congr h, sumList_zero]

theorem sumList_nonneg {α : Type} {L : List α} {f : α → Int}
    (h : ∀ x ∈ L, 0 ≤ f x) : 0 ≤ sumList L f := by
  induction L with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [sumList]; omega

theorem sumList_le {α : Type} {L : List α} {f g : α → Int}
    (h : ∀ x ∈ L, f x ≤ g x) : sumList L f ≤ sumList L g := by
  induction L with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [sumList]; omega

theorem sumList_swap {α β : Type} (A : List α) (B : List β) (f : α → β → Int) :
    sumList A (fun a => sumList B (fun b => f a b)) =
    sumList B (fun b => sumList A (fun a => f a b)) := by
  induction A with
  | nil => simp [sumList, sumList_zero]
  | cons a as ih => simp only [sumList, ih]; rw [← sumList_add]

theorem sumList_sq_eq {α : Type} (L : List α) (f : α → Int) :
    sumList L f * sumList L f = sumList L (fun x => sumList L (fun y => f x * f y)) := by
  rw [← sumList_mul_right]
  apply sumList_congr; intro x _
  rw [sumList_mul_left]

theorem sumList_filter_add {α : Type} (L : List α) (p : α → Bool) (f : α → Int) :
    sumList L f = sumList (L.filter p) f + sumList (L.filter (fun x => !p x)) f := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih =>
    cases hpx : p x <;> simp [hpx, sumList, ih] <;> omega

theorem sumList_ite_filter {α : Type} (L : List α) (p : α → Bool) (f : α → Int) :
    sumList L (fun x => if p x then f x else 0) = sumList (L.filter p) f := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih =>
    cases hpx : p x <;> simp [hpx, sumList, ih]

theorem sumList_single {α : Type} [DecidableEq α] {L : List α} (hnd : L.Nodup) {a : α}
    (ha : a ∈ L) (f : α → Int) :
    sumList L (fun x => if x = a then f x else 0) = f a := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
    have hcons := List.nodup_cons.mp hnd
    by_cases hxa : x = a
    · subst hxa
      simp only [sumList, ↓reduceIte]
      have hz : sumList xs (fun y => if y = x then f y else 0) = 0 :=
        sumList_eq_zero (fun y hy => by
          have hne : y ≠ x := fun h => hcons.1 (h ▸ hy)
          simp [hne])
      rw [hz]; omega
    · have ha' : a ∈ xs := by
        cases List.mem_cons.mp ha with
        | inl heq => exact False.elim (hxa heq.symm)
        | inr hmem => exact hmem
      simp only [sumList, hxa, ↓reduceIte]
      rw [ih hcons.2 ha']; omega

theorem sumList_single_le {α : Type} [DecidableEq α] {L : List α} (hnd : L.Nodup)
    (a : α) (c : Int) (hc : 0 ≤ c) :
    sumList L (fun x => if x = a then c else 0) ≤ c := by
  if ha : a ∈ L then
    rw [sumList_single hnd ha (fun _ => c)]
    exact Int.le_refl c
  else
    have hz : sumList L (fun x => if x = a then c else 0) = 0 :=
      sumList_eq_zero (fun x hx => by
        have hne : x ≠ a := fun h => ha (h ▸ hx)
        simp [hne])
    rw [hz]; exact hc

def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

theorem sumRange_zero (f : Nat → Int) : sumRange 0 f = 0 := rfl
theorem sumRange_succ (n : Nat) (f : Nat → Int) : sumRange (n + 1) f = sumRange n f + f n := rfl

theorem sumRange_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem sumRange_add (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumRange, ih]; omega

theorem sumRange_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih => simp only [sumRange, ih, Int.mul_add]

theorem sumRange_mul_right (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange n (fun i => f i * c) = sumRange n f * c := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih => simp only [sumRange, ih, Int.add_mul]

theorem sumRange_const (n : Nat) (c : Int) : sumRange n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih =>
    simp only [sumRange, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

theorem sumRange_zero_fn (n : Nat) : sumRange n (fun _ => 0) = 0 := by
  rw [sumRange_const, Int.mul_zero]

theorem sumRange_eq_zero {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → f i = 0) :
    sumRange n f = 0 := by
  rw [sumRange_congr h, sumRange_zero_fn]

theorem sumRange_nonneg {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumRange n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    simp only [sumRange]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h m (Nat.lt_succ_self m)
    omega

theorem sumRange_le {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i ≤ g i) :
    sumRange n f ≤ sumRange n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    simp only [sumRange]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h m (Nat.lt_succ_self m)
    omega

theorem sumRange_single {n i0 : Nat} (hi0 : i0 < n) (f : Nat → Int) :
    sumRange n (fun i => if i = i0 then f i else 0) = f i0 := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumRange]
    if h : m = i0 then
      subst h
      have hz : sumRange m (fun i => if i = m then f i else 0) = 0 :=
        sumRange_eq_zero (fun i hi => ite_eq_right (by omega))
      rw [hz]; simp
    else
      have hlt : i0 < m := by omega
      rw [ih hlt]; simp [h]

theorem sumRange_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumRange m (fun i => sumRange n (fun j => f i j)) =
    sumRange n (fun j => sumRange m (fun i => f i j)) := by
  induction m with
  | zero => simp [sumRange, sumRange_zero_fn]
  | succ r ih => simp only [sumRange, ih, sumRange_add]

theorem sumRange_eq_sumList_range (n : Nat) (f : Nat → Int) :
    sumRange n f = sumList (List.range n) f := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, sumList_append, sumRange_succ, ih]
    simp [sumList]

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n => exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    change 0 ≤ Int.ofNat ((n + 1) * (n + 1))
    exact Int.natCast_nonneg _

theorem pow_nonneg {x : Int} (hx : 0 ≤ x) : ∀ n : Nat, 0 ≤ x ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_nonneg (pow_nonneg hx n) hx

theorem pow_pos {x : Int} (hx : 0 < x) : ∀ n : Nat, 0 < x ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Int.pow_succ]
    exact Int.mul_pos (pow_pos hx n) hx

theorem sumList_cauchy_schwarz {α : Type} (L : List α) (f : α → Int) :
    sumList L f * sumList L f ≤ (L.length : Int) * sumList L (fun x => f x * f x) := by
  have hdiff : 0 ≤ sumList L (fun x => sumList L (fun y => (f x - f y) * (f x - f y))) :=
    sumList_nonneg (fun _ _ => sumList_nonneg (fun _ _ => sq_nonneg _))
  have hexp : sumList L (fun x => sumList L (fun y => (f x - f y) * (f x - f y))) =
      2 * ((L.length : Int) * sumList L (fun x => f x * f x) - sumList L f * sumList L f) := by
    have h1 : ∀ x y, (f x - f y) * (f x - f y) = f x * f x + f y * f y - 2 * (f x * f y) := by
      intro x y
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (f y) (f x)]
      omega
    have h2 : sumList L (fun x => sumList L (fun y => (f x - f y) * (f x - f y))) =
        sumList L (fun x => sumList L (fun y => f x * f x)) +
        sumList L (fun x => sumList L (fun y => f y * f y)) -
        sumList L (fun x => sumList L (fun y => 2 * (f x * f y))) := by
      rw [← sumList_add, ← sumList_sub]
      apply sumList_congr; intro x _
      rw [← sumList_add, ← sumList_sub]
      apply sumList_congr; intro y _
      exact h1 x y
    rw [h2]
    have ha : sumList L (fun x => sumList L (fun _ => f x * f x)) =
        (L.length : Int) * sumList L (fun x => f x * f x) := by
      rw [← sumList_mul_left]
      apply sumList_congr; intro x _
      rw [sumList_const]
    have hb : sumList L (fun _ => sumList L (fun y => f y * f y)) =
        (L.length : Int) * sumList L (fun y => f y * f y) := by
      rw [sumList_const]
    have hc : sumList L (fun x => sumList L (fun y => 2 * (f x * f y))) =
        2 * (sumList L f * sumList L f) := by
      rw [sumList_sq_eq, ← sumList_mul_left]
      apply sumList_congr; intro x _
      rw [sumList_mul_left]
    rw [ha, hb, hc]; omega
  omega

/-- Binomial coefficient `C(n, k)`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_zero (n : Nat) : binom n 0 = 1 := by cases n <;> rfl

theorem binom_eq_zero_of_lt : ∀ {n k : Nat}, n < k → binom n k = 0
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    simp only [binom]
    rw [binom_eq_zero_of_lt (by omega), binom_eq_zero_of_lt (by omega)]

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have hz : binom m (m + 1) = 0 := binom_eq_zero_of_lt (by omega)
    simp [binom, ih, hz]

theorem binom_one (n : Nat) : binom n 1 = n := by
  induction n with
  | zero => rfl
  | succ m ih => simp [binom, binom_zero, ih]; omega

theorem binom_pos : ∀ {n k : Nat}, k ≤ n → 0 < binom n k
  | _, 0, _ => by rw [binom_zero]; omega
  | 0, _ + 1, h => by omega
  | n + 1, k + 1, h => by
    simp only [binom]
    have h1 := binom_pos (n := n) (k := k) (by omega)
    omega

/-- Fundamental binomial absorption identity: `(k + 1) * C(n, k + 1) = (n - k) * C(n, k)`. -/
theorem binom_succ_mul (n k : Nat) :
    (k + 1) * binom n (k + 1) = (n - k) * binom n k := by
  induction n generalizing k with
  | zero => simp [binom]
  | succ m ih =>
    cases k with
    | zero => simp [binom_one, binom_zero]
    | succ r =>
      simp only [binom]
      have h1 := ih r
      have h2 := ih (r + 1)
      if hmr : r + 1 ≤ m then
        have step1 : (r + 2) * (binom m (r + 1) + binom m (r + 2)) =
            (r + 1) * binom m (r + 1) + binom m (r + 1) + (r + 2) * binom m (r + 2) := by
          have hadd : (r + 2) * binom m (r + 1) = (r + 1) * binom m (r + 1) + binom m (r + 1) := by
            have : r + 2 = (r + 1) + 1 := rfl
            rw [this, Nat.add_mul, Nat.one_mul]
          rw [Nat.mul_add, hadd]
        rw [step1, h1, h2]
        have hsub : m + 1 - (r + 1) = m - r := by omega
        rw [hsub, Nat.mul_add]
        have hsub2 : m - r = (m - (r + 1)) + 1 := by omega
        have hmul2 : (m - r) * binom m (r + 1) = (m - (r + 1)) * binom m (r + 1) + binom m (r + 1) := by
          rw [hsub2, Nat.add_mul, Nat.one_mul]
        rw [hmul2]; omega
      else
        have hz1 : binom m (r + 2) = 0 := binom_eq_zero_of_lt (by omega)
        if hmr0 : r ≤ m then
          have hm_eq : m = r := by omega
          subst hm_eq
          have hz2 : binom m (m + 1) = 0 := binom_eq_zero_of_lt (by omega)
          simp [hz1, hz2]
        else
          have hz2 : binom m (r + 1) = 0 := binom_eq_zero_of_lt (by omega)
          have hz3 : binom m r = 0 := binom_eq_zero_of_lt (by omega)
          simp [hz1, hz2, hz3]

/-- Upper absorption: `(n + 1 - k) * C(n + 1, k) = (n + 1) * C(n, k)` for `k ≤ n + 1`. -/
theorem binom_upper_mul (n k : Nat) (hk : k ≤ n + 1) :
    (n + 1 - k) * binom (n + 1) k = (n + 1) * binom n k := by
  cases k with
  | zero => simp [binom_zero]
  | succ r =>
    simp only [binom]
    have h1 := binom_succ_mul n r
    have hsub : n + 1 - (r + 1) = n - r := by omega
    rw [hsub, Nat.mul_add, ← h1]
    have h2 : (r + 1) * binom n (r + 1) + (n - r) * binom n (r + 1) =
        (n + 1) * binom n (r + 1) := by
      rw [← Nat.add_mul]
      have : r + 1 + (n - r) = n + 1 := by omega
      rw [this]
    have h3 : (n + 1) * (binom n r + binom n (r + 1)) =
        (n + 1) * binom n r + (n + 1) * binom n (r + 1) := Nat.mul_add _ _ _
    have h4 : (n - r) * binom n r + (r + 1) * binom n r = (n + 1) * binom n r := by
      rw [← Nat.add_mul]
      have : n - r + (r + 1) = n + 1 := by omega
      rw [this]
    -- Wait: RHS is `(n + 1) * binom n (r + 1)`!
    -- Check: `(n - r) * (binom n r + binom n (r + 1)) = (n - r) * binom n r + (n - r) * binom n (r + 1)
    -- = (r + 1) * binom n (r + 1) + (n - r) * binom n (r + 1) = (n + 1) * binom n (r + 1)`!
    omega

/-- Subset-absorption identity: `C(n, j) * C(n - j, m - j) = C(n, m) * C(m, j)` for `j ≤ m ≤ n`. -/
theorem binom_mul_binom (n m j : Nat) (hjm : j ≤ m) (hmn : m ≤ n) :
    binom n j * binom (n - j) (m - j) = binom n m * binom m j := by
  have hd : ∀ d : Nat, j + d ≤ n →
      binom n j * binom (n - j) d = binom n (j + d) * binom (j + d) j := by
    intro d
    induction d with
    | zero => intro _; simp [binom_zero, binom_self]
    | succ d ih =>
      intro hle
      have hprev := ih (by omega)
      -- Multiply both sides by `(d + 1) * (j + d + 1)`!
      have hpos : 0 < (d + 1) * (j + d + 1) := Nat.mul_pos (by omega) (by omega)
      apply Nat.eq_of_mul_eq_mul_left hpos
      have hL : (d + 1) * (j + d + 1) * (binom n j * binom (n - j) (d + 1)) =
          (j + d + 1) * (n - j - d) * (binom n j * binom (n - j) d) := by
        have hstep := binom_succ_mul (n - j) d
        calc (d + 1) * (j + d + 1) * (binom n j * binom (n - j) (d + 1))
            = (j + d + 1) * binom n j * ((d + 1) * binom (n - j) (d + 1)) := by ac_rfl
          _ = (j + d + 1) * binom n j * ((n - j - d) * binom (n - j) d) := by rw [hstep]
          _ = (j + d + 1) * (n - j - d) * (binom n j * binom (n - j) d) := by ac_rfl
      have hR : (d + 1) * (j + d + 1) * (binom n (j + (d + 1)) * binom (j + (d + 1)) j) =
          (j + d + 1) * (n - (j + d)) * (binom n (j + d) * binom (j + d) j) := by
        have hstep1 := binom_succ_mul n (j + d)
        have hstep2 := binom_upper_mul (j + d) j (by omega)
        have hsub : j + d + 1 - j = d + 1 := by omega
        rw [hsub] at hstep2
        have hj1 : j + (d + 1) = (j + d) + 1 := by omega
        rw [hj1]
        calc (d + 1) * (j + d + 1) * (binom n (j + d + 1) * binom (j + d + 1) j)
            = ((j + d + 1) * binom n (j + d + 1)) * ((d + 1) * binom (j + d + 1) j) := by ac_rfl
          _ = ((n - (j + d)) * binom n (j + d)) * ((j + d + 1) * binom (j + d) j) := by
                rw [hstep1, hstep2]
          _ = (j + d + 1) * (n - (j + d)) * (binom n (j + d) * binom (j + d) j) := by ac_rfl
      have hsub_eq : n - j - d = n - (j + d) := by omega
      rw [hL, hR, hprev, hsub_eq]
  have hres := hd (m - j) (by omega)
  have hadd : j + (m - j) = m := by omega
  rw [hadd] at hres
  exact hres

/-! ## Section 2. The Krawtchouk–Lasserre Telescoping Pivot Theorem (Exact Jacobi `LDL^T`) -/

/-- Pivot numerator `a_i = (k - i - 1) * q - k * p`. -/
def pivotA (k : Nat) (p q : Int) (i : Nat) : Int :=
  ((k : Int) - (i : Int) - 1) * q - (k : Int) * p

/-- Krawtchouk squared-norm weight `N_i = C(k, i) * (p * (q - p))^i`. -/
def krawNorm (k : Nat) (p q : Int) (i : Nat) : Int :=
  (binom k i : Int) * (p * (q - p)) ^ i

theorem krawNorm_nonneg {k : Nat} {p q : Int} (hp : 0 ≤ p) (hpq : p ≤ q) (i : Nat) :
    0 ≤ krawNorm k p q i :=
  Int.mul_nonneg (Int.natCast_nonneg _) (pow_nonneg (Int.mul_nonneg hp (by omega)) i)

theorem krawNorm_pos {k : Nat} {p q : Int} (hp : 0 < p) (hpq : p < q) {i : Nat} (hi : i ≤ k) :
    0 < krawNorm k p q i :=
  Int.mul_pos (Int.natCast_pos.mpr (binom_pos hi)) (pow_pos (Int.mul_pos hp (by omega)) i)

/-- Exact ratio identity: `(s + 1) * N_{s + 1} = (k - s) * p * (q - p) * N_s`. -/
theorem krawNorm_succ_mul (k : Nat) (p q : Int) (s : Nat) (_hs : s ≤ k) :
    ((s + 1 : Nat) : Int) * krawNorm k p q (s + 1) =
    ((k - s : Nat) : Int) * (p * (q - p)) * krawNorm k p q s := by
  unfold krawNorm
  rw [Int.pow_succ]
  have hb := binom_succ_mul k s
  have hbInt : ((s + 1 : Nat) : Int) * (binom k (s + 1) : Int) =
      ((k - s : Nat) : Int) * (binom k s : Int) := by
    exact_mod_cast hb
  calc ((s + 1 : Nat) : Int) * ((binom k (s + 1) : Int) * ((p * (q - p)) ^ s * (p * (q - p))))
      = (((s + 1 : Nat) : Int) * (binom k (s + 1) : Int)) * ((p * (q - p)) ^ s * (p * (q - p))) := by ac_rfl
    _ = (((k - s : Nat) : Int) * (binom k s : Int)) * ((p * (q - p)) ^ s * (p * (q - p))) := by rw [hbInt]
    _ = ((k - s : Nat) : Int) * (p * (q - p)) * ((binom k s : Int) * (p * (q - p)) ^ s) := by ac_rfl

/-- Exact diagonal entry of the Jacobi tridiagonal localizing matrix in the integer Krawtchouk basis:
    `diag_i = a_0 - i * (q - 2 * p)`. -/
def jacobiDiag (k : Nat) (p q : Int) (i : Nat) : Int :=
  pivotA k p q 0 - (i : Int) * (q - 2 * p)

/-- The exact `(s + 1) × (s + 1)` Krawtchouk–Jacobi tridiagonal quadratic form:
    `J_s(u) = ∑_{i=0}^s N_i * diag_i * u_i^2 - 2 * ∑_{i=0}^{s-1} (i + 1) * N_{i+1} * u_i * u_{i+1}`. -/
def jacobiForm (k : Nat) (p q : Int) : Nat → (Nat → Int) → Int
  | 0, u => krawNorm k p q 0 * jacobiDiag k p q 0 * (u 0 * u 0)
  | s + 1, u =>
      jacobiForm k p q s u
      - 2 * ((s + 1 : Nat) : Int) * krawNorm k p q (s + 1) * (u s * u (s + 1))
      + krawNorm k p q (s + 1) * jacobiDiag k p q (s + 1) * (u (s + 1) * u (s + 1))

/-- **KEY ALGEBRAIC PIVOT IDENTITY (STEP `0 → 1`)**:
    `a_0 * J_1(u) = (a_0 * u_0 - k * p * (q - p) * u_1)^2 + (q - p) * (k - 1) * a_1 * N_1 * u_1^2`. -/
theorem jacobi_step0 (k : Nat) (hk : 1 ≤ k) (p q : Int) (u : Nat → Int) :
    pivotA k p q 0 * jacobiForm k p q 1 u =
    (pivotA k p q 0 * u 0 - (k : Int) * p * (q - p) * u 1) *
      (pivotA k p q 0 * u 0 - (k : Int) * p * (q - p) * u 1) +
    (q - p) * ((k - 1 : Nat) : Int) * pivotA k p q 1 * krawNorm k p q 1 * (u 1 * u 1) := by
  have h1 : jacobiForm k p q 1 u =
      jacobiForm k p q 0 u
      - 2 * ((1 : Nat) : Int) * krawNorm k p q 1 * (u 0 * u 1)
      + krawNorm k p q 1 * jacobiDiag k p q 1 * (u 1 * u 1) := rfl
  rw [h1]
  unfold jacobiForm jacobiDiag krawNorm pivotA
  simp only [binom_zero, binom_one, Int.pow_zero, Int.pow_one]
  have hk1 : ((k - 1 : Nat) : Int) = (k : Int) - 1 := by omega
  rw [hk1]
  grind

/-- **KEY ALGEBRAIC PIVOT IDENTITY (GENERAL STEP `s → s + 1`, `1 ≤ s < k`)**:
    `a_s * (a_{s-1} * (q - p) * (k - s) * a_s * N_s * u_s^2 / a_{s-1} + ...)` without division:
    `(q - p)*(k - s)*a_s^2*N_s*u_s^2 - 2*a_s*a_{s-1}*(s+1)*N_{s+1}*u_s*u_{s+1} + a_s*a_{s-1}*diag_{s+1}*N_{s+1}*u_{s+1}^2
     = (q - p)*(k - s)*N_s*(a_s*u_s - a_{s-1}*p*u_{s+1})^2 + a_{s-1}*(q - p)*(k - s - 1)*a_{s+1}*N_{s+1}*u_{s+1}^2`. -/
theorem jacobi_step_general (k s : Nat) (hs1 : 1 ≤ s) (hsk : s + 1 ≤ k) (p q : Int) (u : Nat → Int) :
    (q - p) * ((k - s : Nat) : Int) * (pivotA k p q s * pivotA k p q s) * krawNorm k p q s * (u s * u s)
    - 2 * pivotA k p q s * pivotA k p q (s - 1) * ((s + 1 : Nat) : Int) * krawNorm k p q (s + 1) * (u s * u (s + 1))
    + pivotA k p q s * pivotA k p q (s - 1) * jacobiDiag k p q (s + 1) * krawNorm k p q (s + 1) * (u (s + 1) * u (s + 1))
    =
    (q - p) * ((k - s : Nat) : Int) * krawNorm k p q s *
      ((pivotA k p q s * u s - pivotA k p q (s - 1) * p * u (s + 1)) *
       (pivotA k p q s * u s - pivotA k p q (s - 1) * p * u (s + 1)))
    + pivotA k p q (s - 1) * (q - p) * ((k - (s + 1) : Nat) : Int) * pivotA k p q (s + 1) *
        krawNorm k p q (s + 1) * (u (s + 1) * u (s + 1)) := by
  have hrel : ((s + 1 : Nat) : Int) * krawNorm k p q (s + 1) =
      ((k - s : Nat) : Int) * (p * (q - p)) * krawNorm k p q s :=
    krawNorm_succ_mul k p q s (by omega)
  unfold jacobiDiag pivotA
  have hks : ((k - s : Nat) : Int) = (k : Int) - (s : Int) := by omega
  have hks1 : ((k - (s + 1) : Nat) : Int) = (k : Int) - (s : Int) - 1 := by omega
  have hsm1 : ((s - 1 : Nat) : Int) = (s : Int) - 1 := by omega
  have hsp1 : ((s + 1 : Nat) : Int) = (s : Int) + 1 := by omega
  rw [hks, hsp1] at hrel
  rw [hks, hks1, hsm1, hsp1]
  grind

/-- **MAIN INDUCTIVE PIVOT BOUND (ALL `s < k`):**
    If `0 ≤ p ≤ q` and `pivotA k p q j > 0` for all `j < s`, then:
    - for `s = 0`: `J_0(u) = a_0 * u_0^2`
    - for `s ≥ 1`: `a_{s-1} * J_s(u) ≥ (q - p) * (k - s) * a_s * N_s * u_s^2`! -/
theorem jacobi_inductive_lower (k : Nat) (p q : Int) (hp : 0 ≤ p) (hpq : p ≤ q) :
    ∀ s : Nat, 1 ≤ s → s ≤ k →
      (∀ j, j < s → 0 < pivotA k p q j) →
      ∀ u : Nat → Int,
        (q - p) * ((k - s : Nat) : Int) * pivotA k p q s * krawNorm k p q s * (u s * u s) ≤
        pivotA k p q (s - 1) * jacobiForm k p q s u := by
  intro s hs1 hsk hpos u
  induction s with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      simp only [Nat.zero_add, Nat.sub_self]
      rw [jacobi_step0 k (by omega) p q u]
      have hsq := sq_nonneg (pivotA k p q 0 * u 0 - (k : Int) * p * (q - p) * u 1)
      omega
    | succ m =>
      let s' := m + 1
      have hih := ih (by omega) (by omega) (fun j hj => hpos j (by omega))
      have hAs_pos : 0 < pivotA k p q s' := hpos s' (by omega)
      have hAm_pos : 0 < pivotA k p q (s' - 1) := hpos (s' - 1) (by omega)
      -- Multiply IH by `pivotA k p q s' > 0`
      have hmul := Int.mul_le_mul_of_nonneg_left hih (by omega : 0 ≤ pivotA k p q s')
      -- Rewrite `jacobiForm k p q (s' + 1) u`
      have hform : jacobiForm k p q (s' + 1) u =
          jacobiForm k p q s' u
          - 2 * ((s' + 1 : Nat) : Int) * krawNorm k p q (s' + 1) * (u s' * u (s' + 1))
          + krawNorm k p q (s' + 1) * jacobiDiag k p q (s' + 1) * (u (s' + 1) * u (s' + 1)) := rfl
      have hstep := jacobi_step_general k s' (by omega) (by omega) p q u
      have hsq_nonneg : 0 ≤ (q - p) * ((k - s' : Nat) : Int) * krawNorm k p q s' *
          ((pivotA k p q s' * u s' - pivotA k p q (s' - 1) * p * u (s' + 1)) *
           (pivotA k p q s' * u s' - pivotA k p q (s' - 1) * p * u (s' + 1))) := by
        apply Int.mul_nonneg
        · apply Int.mul_nonneg
          · exact Int.mul_nonneg (by omega) (Int.natCast_nonneg _)
          · exact krawNorm_nonneg hp hpq s'
        · exact sq_nonneg _
      have hcombined :
          pivotA k p q (s' - 1) *
            ((q - p) * ((k - (s' + 1) : Nat) : Int) * pivotA k p q (s' + 1) *
              krawNorm k p q (s' + 1) * (u (s' + 1) * u (s' + 1))) ≤
          pivotA k p q (s' - 1) * (pivotA k p q s' * jacobiForm k p q (s' + 1) u) := by
        rw [hform]
        have hLHS_id :
            pivotA k p q (s' - 1) * (pivotA k p q s' *
              (jacobiForm k p q s' u
               - 2 * ((s' + 1 : Nat) : Int) * krawNorm k p q (s' + 1) * (u s' * u (s' + 1))
               + krawNorm k p q (s' + 1) * jacobiDiag k p q (s' + 1) * (u (s' + 1) * u (s' + 1)))) =
            pivotA k p q s' * (pivotA k p q (s' - 1) * jacobiForm k p q s' u)
            - 2 * pivotA k p q s' * pivotA k p q (s' - 1) * ((s' + 1 : Nat) : Int) *
                krawNorm k p q (s' + 1) * (u s' * u (s' + 1))
            + pivotA k p q s' * pivotA k p q (s' - 1) * jacobiDiag k p q (s' + 1) *
                krawNorm k p q (s' + 1) * (u (s' + 1) * u (s' + 1)) := by
          rw [Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub]
          have t1 : pivotA k p q (s' - 1) * (pivotA k p q s' * jacobiForm k p q s' u) =
              pivotA k p q s' * (pivotA k p q (s' - 1) * jacobiForm k p q s' u) := by ac_rfl
          have t2 : pivotA k p q (s' - 1) * (pivotA k p q s' *
              (2 * ((s' + 1 : Nat) : Int) * krawNorm k p q (s' + 1) * (u s' * u (s' + 1)))) =
              2 * pivotA k p q s' * pivotA k p q (s' - 1) * ((s' + 1 : Nat) : Int) *
                krawNorm k p q (s' + 1) * (u s' * u (s' + 1)) := by ac_rfl
          have t3 : pivotA k p q (s' - 1) * (pivotA k p q s' *
              (krawNorm k p q (s' + 1) * jacobiDiag k p q (s' + 1) * (u (s' + 1) * u (s' + 1)))) =
              pivotA k p q s' * pivotA k p q (s' - 1) * jacobiDiag k p q (s' + 1) *
                krawNorm k p q (s' + 1) * (u (s' + 1) * u (s' + 1)) := by ac_rfl
          rw [t1, t2, t3]
        rw [hLHS_id]
        have hmul' :
            (q - p) * ((k - s' : Nat) : Int) * (pivotA k p q s' * pivotA k p q s') *
              krawNorm k p q s' * (u s' * u s') ≤
            pivotA k p q s' * (pivotA k p q (s' - 1) * jacobiForm k p q s' u) := by
          have : (q - p) * ((k - s' : Nat) : Int) * (pivotA k p q s' * pivotA k p q s') *
              krawNorm k p q s' * (u s' * u s') =
            pivotA k p q s' * ((q - p) * ((k - s' : Nat) : Int) * pivotA k p q s' *
              krawNorm k p q s' * (u s' * u s')) := by ac_rfl
          rw [this]; exact hmul
        have hrhs_re :
            pivotA k p q (s' - 1) * ((q - p) * ((k - (s' + 1) : Nat) : Int) * pivotA k p q (s' + 1) *
              krawNorm k p q (s' + 1) * (u (s' + 1) * u (s' + 1))) =
            pivotA k p q (s' - 1) * (q - p) * ((k - (s' + 1) : Nat) : Int) * pivotA k p q (s' + 1) *
              krawNorm k p q (s' + 1) * (u (s' + 1) * u (s' + 1)) := by ac_rfl
        rw [hrhs_re]
        omega
      have hsub1 : s' + 1 - 1 = s' := by omega
      rw [hsub1]
      exact Int.le_of_mul_le_mul_left hcombined hAm_pos

/-- **HEADLINE JACOBI SUFFICIENCY (`k * p ≤ (k - t) * q → J_{t - 1}(u) ≥ 0`)**:
    For EVERY `k > t ≥ 1`, `0 ≤ p ≤ q`, `0 < q`, if `k * p ≤ (k - t) * q`, then
    `jacobiForm k p q (t - 1) u ≥ 0` for EVERY coefficient vector `u : Nat → Int`! -/
theorem krawtchouk_jacobi_pos {k t : Nat} (ht : 1 ≤ t) (htk : t < k)
    {p q : Int} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : 0 < q)
    (hbound : (k : Int) * p ≤ ((k - t : Nat) : Int) * q) (u : Nat → Int) :
    0 ≤ jacobiForm k p q (t - 1) u := by
  cases ht1 : t - 1 with
  | zero =>
    unfold jacobiForm jacobiDiag krawNorm pivotA
    simp only [binom_zero, Int.pow_zero, Int.ofNat_one, Int.mul_one, Int.one_mul, Int.ofNat_zero, Int.zero_mul,
      Int.sub_zero]
    have h0 : 0 ≤ ((k : Int) - 1) * q - (k : Int) * p := by
      have : ((k - t : Nat) : Int) = (k : Int) - 1 := by omega
      rw [this] at hbound; omega
    exact Int.mul_nonneg h0 (sq_nonneg _)
  | succ m =>
    have hpos : ∀ j, j < m + 1 → 0 < pivotA k p q j := by
      intro j hj
      unfold pivotA
      have hlt : ((k - t : Nat) : Int) < (k : Int) - (j : Int) - 1 := by omega
      have hmul : ((k - t : Nat) : Int) * q < ((k : Int) - (j : Int) - 1) * q :=
        Int.mul_lt_mul_of_pos_right hlt hq
      omega
    have hind := jacobi_inductive_lower k p q hp hpq (m + 1) (by omega) (by omega) hpos u
    have hlast_nonneg : 0 ≤ pivotA k p q (m + 1) := by
      unfold pivotA
      have heq : (k : Int) - ((m + 1 : Nat) : Int) - 1 = ((k - t : Nat) : Int) := by omega
      rw [heq]; omega
    have hRHS_nonneg : 0 ≤ (q - p) * ((k - (m + 1) : Nat) : Int) * pivotA k p q (m + 1) *
        krawNorm k p q (m + 1) * (u (m + 1) * u (m + 1)) := by
      apply Int.mul_nonneg
      · apply Int.mul_nonneg
        · apply Int.mul_nonneg
          · exact Int.mul_nonneg (by omega) (Int.natCast_nonneg _)
          · exact hlast_nonneg
        · exact krawNorm_nonneg hp hpq (m + 1)
      · exact sq_nonneg _
    have hpm : 0 < pivotA k p q (m + 1 - 1) := hpos (m + 1 - 1) (by omega)
    have hprod : 0 ≤ pivotA k p q (m + 1 - 1) * jacobiForm k p q (m + 1) u := by omega
    -- Since `a > 0` and `0 ≤ a * x`, we have `0 ≤ x`
    have hprod' : pivotA k p q (m + 1 - 1) * 0 ≤ pivotA k p q (m + 1 - 1) * jacobiForm k p q (m + 1) u := by
      rw [Int.mul_zero]; exact hprod
    exact Int.le_of_mul_le_mul_left hprod' hpm

/-- Exact telescoping kernel vector `uKer k p q s i`:
    makes EVERY square in `jacobi_step0` and `jacobi_step_general` vanish IDENTICALLY! -/
def uKer (k : Nat) (p q : Int) (s : Nat) (i : Nat) : Int :=
  if i = 0 then (k : Int) * (q - p) * p ^ s
  else if i ≤ s then pivotA k p q (i - 1) * p ^ (s - i)
  else 0

theorem jacobi_kernel_exact (k : Nat) (p q : Int) (s : Nat) (hs1 : 1 ≤ s) (hsk : s ≤ k)
    (hpos : ∀ j, j < s → 0 < pivotA k p q j) :
    ∀ r : Nat, 1 ≤ r → r ≤ s →
      pivotA k p q (r - 1) * jacobiForm k p q r (uKer k p q s) =
      (q - p) * ((k - r : Nat) : Int) * pivotA k p q r * krawNorm k p q r *
        (uKer k p q s r * uKer k p q s r) := by
  intro r hr1 hrs
  induction r with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [Nat.zero_add, Nat.sub_self]
      rw [jacobi_step0 k (by omega) p q (uKer k p q s)]
      have hu0 : uKer k p q s 0 = (k : Int) * (q - p) * p ^ s := by simp [uKer]
      have hu1 : uKer k p q s 1 = pivotA k p q 0 * p ^ (s - 1) := by
        unfold uKer
        have h1 : (1 : Nat) ≤ s := by omega
        simp [h1]
      have hzero : pivotA k p q 0 * uKer k p q s 0 - (k : Int) * p * (q - p) * uKer k p q s 1 = 0 := by
        rw [hu0, hu1]
        have hp : p ^ s = p ^ (s - 1) * p := by
          have : s = (s - 1) + 1 := by omega
          conv => lhs; rw [this, Int.pow_succ]
        rw [hp]
        have hcomm : pivotA k p q 0 * ((k : Int) * (q - p) * (p ^ (s - 1) * p)) =
            (k : Int) * p * (q - p) * (pivotA k p q 0 * p ^ (s - 1)) := by ac_rfl
        rw [hcomm]; omega
      rw [hzero]; omega
    | succ m' =>
      let r' := m' + 1
      have hih := ih (by omega) (by omega)
      have hAm_pos : 0 < pivotA k p q (r' - 1) := hpos (r' - 1) (by omega)
      have hstep := jacobi_step_general k r' (by omega) (by omega) p q (uKer k p q s)
      have hur : uKer k p q s r' = pivotA k p q (r' - 1) * p ^ (s - r') := by
        unfold uKer
        have hne : r' ≠ 0 := by omega
        have hle : r' ≤ s := by omega
        simp [hne, hle]
      have hur1 : uKer k p q s (r' + 1) = pivotA k p q r' * p ^ (s - (r' + 1)) := by
        unfold uKer
        have hle : r' + 1 ≤ s := by omega
        have hsub : r' + 1 - 1 = r' := by omega
        simp [hle, hsub]
      have hzero : pivotA k p q r' * uKer k p q s r' -
          pivotA k p q (r' - 1) * p * uKer k p q s (r' + 1) = 0 := by
        rw [hur, hur1]
        have hp : p ^ (s - r') = p ^ (s - (r' + 1)) * p := by
          have : s - r' = (s - (r' + 1)) + 1 := by omega
          conv => lhs; rw [this, Int.pow_succ]
        rw [hp]
        have hcomm : pivotA k p q r' * (pivotA k p q (r' - 1) * (p ^ (s - (r' + 1)) * p)) =
            pivotA k p q (r' - 1) * p * (pivotA k p q r' * p ^ (s - (r' + 1))) := by ac_rfl
        rw [hcomm]; omega
      rw [hzero, Int.zero_mul, Int.mul_zero, Int.zero_add] at hstep
      have hmul : pivotA k p q (r' - 1) * (pivotA k p q r' * jacobiForm k p q (r' + 1) (uKer k p q s)) =
          pivotA k p q (r' - 1) * ((q - p) * ((k - (r' + 1) : Nat) : Int) * pivotA k p q (r' + 1) *
            krawNorm k p q (r' + 1) * (uKer k p q s (r' + 1) * uKer k p q s (r' + 1))) := by
        have hform : jacobiForm k p q (r' + 1) (uKer k p q s) =
            jacobiForm k p q r' (uKer k p q s)
            - 2 * ((r' + 1 : Nat) : Int) * krawNorm k p q (r' + 1) * (uKer k p q s r' * uKer k p q s (r' + 1))
            + krawNorm k p q (r' + 1) * jacobiDiag k p q (r' + 1) * (uKer k p q s (r' + 1) * uKer k p q s (r' + 1)) := rfl
        rw [hform, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub]
        have t1 : pivotA k p q (r' - 1) * (pivotA k p q r' * jacobiForm k p q r' (uKer k p q s)) =
            (q - p) * ((k - r' : Nat) : Int) * (pivotA k p q r' * pivotA k p q r') *
              krawNorm k p q r' * (uKer k p q s r' * uKer k p q s r') := by
          calc pivotA k p q (r' - 1) * (pivotA k p q r' * jacobiForm k p q r' (uKer k p q s))
              = pivotA k p q r' * (pivotA k p q (r' - 1) * jacobiForm k p q r' (uKer k p q s)) := by ac_rfl
            _ = pivotA k p q r' * ((q - p) * ((k - r' : Nat) : Int) * pivotA k p q r' *
                  krawNorm k p q r' * (uKer k p q s r' * uKer k p q s r')) := by rw [hih]
            _ = (q - p) * ((k - r' : Nat) : Int) * (pivotA k p q r' * pivotA k p q r') *
                  krawNorm k p q r' * (uKer k p q s r' * uKer k p q s r') := by ac_rfl
        have t2 : pivotA k p q (r' - 1) * (pivotA k p q r' *
            (2 * ((r' + 1 : Nat) : Int) * krawNorm k p q (r' + 1) * (uKer k p q s r' * uKer k p q s (r' + 1)))) =
            2 * pivotA k p q r' * pivotA k p q (r' - 1) * ((r' + 1 : Nat) : Int) *
              krawNorm k p q (r' + 1) * (uKer k p q s r' * uKer k p q s (r' + 1)) := by ac_rfl
        have t3 : pivotA k p q (r' - 1) * (pivotA k p q r' *
            (krawNorm k p q (r' + 1) * jacobiDiag k p q (r' + 1) * (uKer k p q s (r' + 1) * uKer k p q s (r' + 1)))) =
            pivotA k p q r' * pivotA k p q (r' - 1) * jacobiDiag k p q (r' + 1) *
              krawNorm k p q (r' + 1) * (uKer k p q s (r' + 1) * uKer k p q s (r' + 1)) := by ac_rfl
        rw [t1, t2, t3, hstep]; ac_rfl
      have hsub1 : r' + 1 - 1 = r' := by omega
      rw [hsub1]
      exact Int.eq_of_mul_eq_mul_left (by omega : pivotA k p q (r' - 1) ≠ 0) hmul

/-- Extending a vector by zeros preserves `jacobiForm`. -/
theorem jacobiForm_zero_tail (k : Nat) (p q : Int) (u : Nat → Int) :
    ∀ s n : Nat, s ≤ n → (∀ i, s < i → u i = 0) →
      jacobiForm k p q n u = jacobiForm k p q s u := by
  intro s n hle hz
  induction n with
  | zero =>
    have hs0 : s = 0 := by omega
    subst hs0; rfl
  | succ m ih =>
    if hsm : s = m + 1 then
      subst hsm; rfl
    else
      have hle' : s ≤ m := by omega
      have hum : u (m + 1) = 0 := hz (m + 1) (by omega)
      simp only [jacobiForm, hum, Int.mul_zero, Int.sub_zero, Int.add_zero]
      exact ih hle'

/-- Helper: if `pivotA k p q m < 0`, find the smallest `s ≤ m` with `pivotA k p q s ≤ 0`. -/
private def firstNonPosPivot (k : Nat) (p q : Int) : Nat → Nat
  | 0 => 0
  | n + 1 =>
      let prev := firstNonPosPivot k p q n
      if pivotA k p q prev ≤ 0 then prev else n + 1

private theorem firstNonPosPivot_le (k : Nat) (p q : Int) (n : Nat) :
    firstNonPosPivot k p q n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    dsimp only [firstNonPosPivot]
    split <;> omega

/-- Unconditional invariant: every `j < firstNonPosPivot k p q n` has `0 < pivotA k p q j`,
    and if `pivotA k p q n ≤ 0` then `pivotA k p q (firstNonPosPivot k p q n) ≤ 0`. -/
private theorem firstNonPosPivot_inv (k : Nat) (p q : Int) (hq : 0 < q) :
    ∀ n : Nat,
      let s := firstNonPosPivot k p q n
      s ≤ n ∧
      (∀ j, j < s → 0 < pivotA k p q j) ∧
      (pivotA k p q n ≤ 0 → pivotA k p q s ≤ 0) := by
  intro n
  induction n with
  | zero =>
    dsimp only [firstNonPosPivot]
    exact ⟨Nat.le_refl 0, fun j hj => by omega, fun h => h⟩
  | succ m ih =>
    rcases ih with ⟨hle, hlt, hneg⟩
    dsimp only [firstNonPosPivot]
    if hprev : pivotA k p q (firstNonPosPivot k p q m) ≤ 0 then
      rw [ite_eq_left hprev]
      exact ⟨by omega, hlt, fun _ => hprev⟩
    else
      rw [ite_eq_right hprev]
      have hm_pos : 0 < pivotA k p q m := by
        if hmle : pivotA k p q m ≤ 0 then exact False.elim (hprev (hneg hmle)) else omega
      refine ⟨Nat.le_refl _, ?_, fun h => h⟩
      intro j hj
      unfold pivotA at hm_pos ⊢
      have hjm : (m : Int) ≤ (m : Int) := Int.le_refl _
      have hdiff : ((k : Int) - (m : Int) - 1) * q ≤ ((k : Int) - (j : Int) - 1) * q :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega

theorem jacobiForm_scale (k : Nat) (p q : Int) (M : Int) (u : Nat → Int) :
    ∀ s : Nat, jacobiForm k p q s (fun i => M * u i) = (M * M) * jacobiForm k p q s u := by
  intro s
  induction s with
  | zero =>
    unfold jacobiForm
    grind
  | succ r ih =>
    unfold jacobiForm
    rw [ih]
    have t1 : 2 * ((r + 1 : Nat) : Int) * krawNorm k p q (r + 1) * (M * u r * (M * u (r + 1))) =
        (M * M) * (2 * ((r + 1 : Nat) : Int) * krawNorm k p q (r + 1) * (u r * u (r + 1))) := by ac_rfl
    have t2 : krawNorm k p q (r + 1) * jacobiDiag k p q (r + 1) * (M * u (r + 1) * (M * u (r + 1))) =
        (M * M) * (krawNorm k p q (r + 1) * jacobiDiag k p q (r + 1) * (u (r + 1) * u (r + 1))) := by ac_rfl
    rw [t1, t2, ← Int.mul_sub, ← Int.mul_add]

/-- **HEADLINE JACOBI NECESSITY / EXACT SHARPNESS (`(k - t) * q < k * p → ∃ u, J_{t - 1}(u) < 0`)**:
    For EVERY `k > t ≥ 1` and `0 < p < q`, whenever `(k - t) * q < k * p`, there exists an
    explicit integer vector `u` driving `jacobiForm k p q (t - 1) u < 0` strictly! -/
theorem krawtchouk_jacobi_neg {k t : Nat} (ht : 1 ≤ t) (htk : t < k)
    {p q : Int} (hp : 0 < p) (hpq : p < q)
    (hover : ((k - t : Nat) : Int) * q < (k : Int) * p) :
    ∃ u : Nat → Int, jacobiForm k p q (t - 1) u < 0 := by
  have hq : 0 < q := by omega
  have hlast_neg : pivotA k p q (t - 1) < 0 := by
    unfold pivotA
    have heq : (k : Int) - ((t - 1 : Nat) : Int) - 1 = ((k - t : Nat) : Int) := by omega
    rw [heq]; omega
  let s := firstNonPosPivot k p q (t - 1)
  have ⟨hsle, hlt_pos, hs_nonpos_fn⟩ := firstNonPosPivot_inv k p q hq (t - 1)
  have hs_nonpos : pivotA k p q s ≤ 0 := hs_nonpos_fn (by omega)
  if hs_neg : pivotA k p q s < 0 then
    if hs0 : s = 0 then
      -- `a_0 < 0`: take `u = [1, 0, 0, ...]`
      refine ⟨fun i => if i = 0 then 1 else 0, ?_⟩
      rw [jacobiForm_zero_tail k p q _ 0 (t - 1) (Nat.zero_le _) (fun i hi => by simp [show i ≠ 0 by omega])]
      unfold jacobiForm jacobiDiag krawNorm
      simp only [binom_zero, Int.pow_zero, Int.ofNat_one, Int.mul_one, Int.one_mul, Int.ofNat_zero, Int.zero_mul,
        Int.sub_zero, ↓reduceIte]
      rw [hs0] at hs_neg; exact hs_neg
    else
      -- `s ≥ 1` and `a_s < 0`: exact telescoping kernel `uKer k p q s`!
      refine ⟨uKer k p q s, ?_⟩
      rw [jacobiForm_zero_tail k p q _ s (t - 1) hsle (fun i hi => by
        unfold uKer; rw [ite_eq_right (by omega), ite_eq_right (by omega)])]
      have hex := jacobi_kernel_exact k p q s (by omega) (by omega) hlt_pos s (by omega) (Nat.le_refl s)
      have hAm_pos : 0 < pivotA k p q (s - 1) := hlt_pos (s - 1) (by omega)
      have hus_pos : 0 < uKer k p q s s := by
        unfold uKer
        have h1 : s ≠ 0 := hs0
        have h2 : s ≤ s := Nat.le_refl s
        have h3 : s - s = 0 := Nat.sub_self s
        simp only [h1, ↓reduceIte, h2, h3, Int.pow_zero, Int.mul_one]
        exact hAm_pos
      have hNs_pos : 0 < krawNorm k p q s := krawNorm_pos hp hpq (by omega)
      have hks_pos : (0 : Int) < ((k - s : Nat) : Int) := by omega
      have hprod_pos : 0 < (q - p) * ((k - s : Nat) : Int) * krawNorm k p q s *
          (uKer k p q s s * uKer k p q s s) :=
        Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) hks_pos) hNs_pos) (Int.mul_pos hus_pos hus_pos)
      have hrhs_neg : pivotA k p q (s - 1) * jacobiForm k p q s (uKer k p q s) < 0 := by
        rw [hex]
        have hre : (q - p) * ((k - s : Nat) : Int) * pivotA k p q s * krawNorm k p q s *
            (uKer k p q s s * uKer k p q s s) =
            pivotA k p q s * ((q - p) * ((k - s : Nat) : Int) * krawNorm k p q s *
              (uKer k p q s s * uKer k p q s s)) := by ac_rfl
        rw [hre]
        exact Int.mul_neg_of_neg_of_pos hs_neg hprod_pos
      -- Since `a_{s-1} > 0` and `a_{s-1} * J < 0`, we have `J < 0`!
      if hge : 0 ≤ jacobiForm k p q s (uKer k p q s) then
        have := Int.mul_nonneg (by omega : 0 ≤ pivotA k p q (s - 1)) hge
        omega
      else
        omega
  else
    -- `pivotA k p q s = 0`, so `s < t - 1` (since `pivotA k p q (t - 1) < 0`)!
    have hs_eq0 : pivotA k p q s = 0 := by omega
    have hs_lt : s + 1 ≤ t - 1 := by
      if heq : s = t - 1 then rw [heq] at hs_eq0; omega else omega
    -- Construct `v` supported on `0 .. s + 1`: `v i = M * uKer k p q s i` for `i ≤ s`, `v (s + 1) = 1`.
    let M : Int := (Int.natAbs (jacobiDiag k p q (s + 1)) : Int) + 1
    let v : Nat → Int := fun i =>
      if i ≤ s then M * uKer k p q s i
      else if i = s + 1 then 1
      else 0
    refine ⟨v, ?_⟩
    rw [jacobiForm_zero_tail k p q v (s + 1) (t - 1) hs_lt (fun i hi => by
      dsimp only [v]; rw [ite_eq_right (by omega), ite_eq_right (by omega)])]
    have hv_eq_s : jacobiForm k p q s v = jacobiForm k p q s (fun i => M * uKer k p q s i) := by
      have hgen : ∀ r, r ≤ s → jacobiForm k p q r v = jacobiForm k p q r (fun i => M * uKer k p q s i) := by
        intro r hr
        induction r with
        | zero =>
          unfold jacobiForm
          have h0 : v 0 = M * uKer k p q s 0 := by dsimp only [v]; simp
          rw [h0]
        | succ r' ih =>
          unfold jacobiForm
          rw [ih (by omega)]
          have h1 : v r' = M * uKer k p q s r' := by
            dsimp only [v]; exact ite_eq_left (by omega)
          have h2 : v (r' + 1) = M * uKer k p q s (r' + 1) := by
            dsimp only [v]; exact ite_eq_left (by omega)
          rw [h1, h2]
      exact hgen s (Nat.le_refl s)
    have hJs_zero : jacobiForm k p q s (uKer k p q s) = 0 := by
      if hs0 : s = 0 then
        rw [hs0] at hs_eq0 ⊢
        unfold jacobiForm jacobiDiag
        simp only [Int.ofNat_zero, Int.zero_mul, Int.sub_zero, hs_eq0, Int.mul_zero, Int.zero_mul]
      else
        have hex := jacobi_kernel_exact k p q s (by omega) (by omega) hlt_pos s (by omega) (Nat.le_refl s)
        rw [hs_eq0] at hex
        simp only [Int.mul_zero, Int.zero_mul] at hex
        have hAm_pos : 0 < pivotA k p q (s - 1) := hlt_pos (s - 1) (by omega)
        have h0 : pivotA k p q (s - 1) * jacobiForm k p q s (uKer k p q s) = pivotA k p q (s - 1) * 0 := by
          rw [hex, Int.mul_zero]
        exact Int.eq_of_mul_eq_mul_left (by omega) h0
    have hvs : v s = M * uKer k p q s s := by dsimp only [v]; simp
    have hvs1 : v (s + 1) = 1 := by
      dsimp only [v]; rw [ite_eq_right (by omega), ite_eq_left rfl]
    have hus_pos : 1 ≤ uKer k p q s s := by
      if hs0 : s = 0 then
        rw [hs0]
        unfold uKer
        simp only [↓reduceIte, Int.pow_zero, Int.mul_one]
        have : 1 ≤ (k : Int) * (q - p) := Int.mul_pos (by omega) (by omega)
        omega
      else
        unfold uKer
        have h1 : s ≠ 0 := hs0
        have h2 : s ≤ s := Nat.le_refl s
        have h3 : s - s = 0 := Nat.sub_self s
        simp only [h1, ↓reduceIte, h2, h3, Int.pow_zero, Int.mul_one]
        have := hlt_pos (s - 1) (by omega)
        omega
    unfold jacobiForm
    rw [hv_eq_s, jacobiForm_scale, hJs_zero, Int.mul_zero, Int.zero_sub, hvs, hvs1]
    have hNs1_pos : 0 < krawNorm k p q (s + 1) := krawNorm_pos hp hpq (by omega)
    have hfact : -(2 * ((s + 1 : Nat) : Int) * krawNorm k p q (s + 1) * (M * uKer k p q s s * 1)) +
        krawNorm k p q (s + 1) * jacobiDiag k p q (s + 1) * (1 * 1) =
        krawNorm k p q (s + 1) * (jacobiDiag k p q (s + 1) - 2 * ((s + 1 : Nat) : Int) * M * uKer k p q s s) := by
      rw [Int.mul_sub]
      have t1 : krawNorm k p q (s + 1) * jacobiDiag k p q (s + 1) * (1 * 1) =
          krawNorm k p q (s + 1) * jacobiDiag k p q (s + 1) := by omega
      have t2 : 2 * ((s + 1 : Nat) : Int) * krawNorm k p q (s + 1) * (M * uKer k p q s s * 1) =
          krawNorm k p q (s + 1) * (2 * ((s + 1 : Nat) : Int) * M * uKer k p q s s) := by ac_rfl
      rw [t1, t2]; omega
    rw [hfact]
    have hM_ge : jacobiDiag k p q (s + 1) < M := by
      dsimp only [M]
      cases h : jacobiDiag k p q (s + 1) with
      | ofNat n => simp; omega
      | negSucc n => omega
    have hprod_ge : M ≤ 2 * ((s + 1 : Nat) : Int) * M * uKer k p q s s := by
      have hM_pos : 0 < M := by dsimp only [M]; omega
      have h2s : (1 : Int) ≤ 2 * ((s + 1 : Nat) : Int) := by omega
      have h1 : M ≤ 2 * ((s + 1 : Nat) : Int) * M := by
        have := Int.mul_le_mul_of_nonneg_right h2s (by omega : 0 ≤ M)
        omega
      have h2 : 2 * ((s + 1 : Nat) : Int) * M ≤ 2 * ((s + 1 : Nat) : Int) * M * uKer k p q s s := by
        have := Int.mul_le_mul_of_nonneg_left hus_pos (by omega : 0 ≤ 2 * ((s + 1 : Nat) : Int) * M)
        omega
      omega
    exact Int.mul_neg_of_pos_of_neg hNs1_pos (by omega)

/-- **THE KRAWTCHOUK–LASSERRE TELESCOPING PIVOT EQUIVALENCE**:
    For EVERY `k > t ≥ 1` and `0 < p < q`, the Krawtchouk–Jacobi localizing form `J_{t - 1}` is
    positive semidefinite **IF AND ONLY IF** `k * p ≤ (k - t) * q`! -/
theorem krawtchouk_jacobi_psd_iff {k t : Nat} (ht : 1 ≤ t) (htk : t < k)
    {p q : Int} (hp : 0 < p) (hpq : p < q) :
    (∀ u : Nat → Int, 0 ≤ jacobiForm k p q (t - 1) u) ↔ (k : Int) * p ≤ ((k - t : Nat) : Int) * q := by
  constructor
  · intro hall
    if hle : (k : Int) * p ≤ ((k - t : Nat) : Int) * q then exact hle
    else
      obtain ⟨u, hu⟩ := krawtchouk_jacobi_neg ht htk hp hpq (by omega)
      have := hall u; omega
  · intro hle u
    exact krawtchouk_jacobi_pos ht htk (by omega) (by omega) (by omega) hle u

/-! ## Section 3. Boolean Hypercube `{0, 1}^k`, Exact Integer Krawtchouk Basis, and Localizing PSD on `P` -/

/-- Sum over all `2^k` Boolean vectors `xs ∈ {0, 1}^k` (lists of length `k`). -/
def cubeSum : Nat → (List Bool → Int) → Int
  | 0, F => F []
  | k + 1, F => cubeSum k (fun xs => F (false :: xs)) + cubeSum k (fun xs => F (true :: xs))

theorem cubeSum_congr : ∀ {k : Nat} {F G : List Bool → Int},
    (∀ xs, xs.length = k → F xs = G xs) → cubeSum k F = cubeSum k G
  | 0, _, _, h => h [] rfl
  | k + 1, _, _, h => by
    simp only [cubeSum]
    rw [cubeSum_congr (fun xs hx => h (false :: xs) (by simp [hx])),
        cubeSum_congr (fun xs hx => h (true :: xs) (by simp [hx]))]

theorem cubeSum_add : ∀ (k : Nat) (F G : List Bool → Int),
    cubeSum k (fun xs => F xs + G xs) = cubeSum k F + cubeSum k G
  | 0, _, _ => rfl
  | k + 1, F, G => by simp only [cubeSum, cubeSum_add k]; omega

theorem cubeSum_sub : ∀ (k : Nat) (F G : List Bool → Int),
    cubeSum k (fun xs => F xs - G xs) = cubeSum k F - cubeSum k G
  | 0, _, _ => rfl
  | k + 1, F, G => by simp only [cubeSum, cubeSum_sub k]; omega

theorem cubeSum_mul_left : ∀ (k : Nat) (c : Int) (F : List Bool → Int),
    cubeSum k (fun xs => c * F xs) = c * cubeSum k F
  | 0, _, _ => rfl
  | k + 1, c, F => by simp only [cubeSum, cubeSum_mul_left k, Int.mul_add]

theorem cubeSum_nonneg : ∀ {k : Nat} {F : List Bool → Int},
    (∀ xs, xs.length = k → 0 ≤ F xs) → 0 ≤ cubeSum k F
  | 0, _, h => h [] rfl
  | k + 1, _, h => by
    simp only [cubeSum]
    have h1 := cubeSum_nonneg (k := k) (fun xs hx => h (false :: xs) (by simp [hx]))
    have h2 := cubeSum_nonneg (k := k) (fun xs hx => h (true :: xs) (by simp [hx]))
    omega

theorem cubeSum_le : ∀ {k : Nat} {F G : List Bool → Int},
    (∀ xs, xs.length = k → F xs ≤ G xs) → cubeSum k F ≤ cubeSum k G
  | 0, _, _, h => h [] rfl
  | k + 1, _, _, h => by
    simp only [cubeSum]
    have h1 := cubeSum_le (k := k) (fun xs hx => h (false :: xs) (by simp [hx]))
    have h2 := cubeSum_le (k := k) (fun xs hx => h (true :: xs) (by simp [hx]))
    omega

theorem cubeSum_sumList {α : Type} (k : Nat) (L : List α) (F : α → List Bool → Int) :
    cubeSum k (fun xs => sumList L (fun a => F a xs)) =
    sumList L (fun a => cubeSum k (fun xs => F a xs)) := by
  induction L with
  | nil =>
    simp only [sumList]
    clear F
    induction k with
    | zero => rfl
    | succ m ih => simp [cubeSum, ih]
  | cons a as ih => simp only [sumList, cubeSum_add, ih]

theorem cubeSum_sumRange (k n : Nat) (F : Nat → List Bool → Int) :
    cubeSum k (fun xs => sumRange n (fun i => F i xs)) =
    sumRange n (fun i => cubeSum k (fun xs => F i xs)) := by
  induction n with
  | zero =>
    simp only [sumRange]
    clear F
    induction k with
    | zero => rfl
    | succ m ih => simp [cubeSum, ih]
  | succ m ih => simp only [sumRange, cubeSum_add, ih]

/-- Unnormalized Bernoulli(`p/q`) weight on `{0, 1}^k`: `p^(hw xs) * (q - p)^(k - hw xs)`. -/
def bernWeight (p q : Int) : List Bool → Int
  | [] => 1
  | false :: xs => (q - p) * bernWeight p q xs
  | true  :: xs => p * bernWeight p q xs

/-- Unnormalized Bernoulli(`p/q`) expectation over `{0, 1}^k` (scaled by `q^k`). -/
def bernExpect (k : Nat) (p q : Int) (F : List Bool → Int) : Int :=
  cubeSum k (fun xs => bernWeight p q xs * F xs)

theorem bernExpect_succ (k : Nat) (p q : Int) (F : List Bool → Int) :
    bernExpect (k + 1) p q F =
    (q - p) * bernExpect k p q (fun xs => F (false :: xs)) +
    p * bernExpect k p q (fun xs => F (true :: xs)) := by
  unfold bernExpect
  simp only [cubeSum, bernWeight]
  rw [← cubeSum_mul_left, ← cubeSum_mul_left]
  congr 1
  · exact cubeSum_congr (fun xs _ => by ac_rfl)
  · exact cubeSum_congr (fun xs _ => by ac_rfl)

theorem bernExpect_congr {k : Nat} {p q : Int} {F G : List Bool → Int}
    (h : ∀ xs, xs.length = k → F xs = G xs) : bernExpect k p q F = bernExpect k p q G :=
  cubeSum_congr (fun xs hx => by rw [h xs hx])

theorem bernExpect_add (k : Nat) (p q : Int) (F G : List Bool → Int) :
    bernExpect k p q (fun xs => F xs + G xs) = bernExpect k p q F + bernExpect k p q G := by
  unfold bernExpect
  rw [← cubeSum_add]
  exact cubeSum_congr (fun xs _ => Int.mul_add _ _ _)

theorem bernExpect_sub (k : Nat) (p q : Int) (F G : List Bool → Int) :
    bernExpect k p q (fun xs => F xs - G xs) = bernExpect k p q F - bernExpect k p q G := by
  unfold bernExpect
  rw [← cubeSum_sub]
  exact cubeSum_congr (fun xs _ => Int.mul_sub _ _ _)

theorem bernExpect_mul_left (k : Nat) (p q c : Int) (F : List Bool → Int) :
    bernExpect k p q (fun xs => c * F xs) = c * bernExpect k p q F := by
  unfold bernExpect
  rw [← cubeSum_mul_left]
  exact cubeSum_congr (fun xs _ => by grind)

theorem bernExpect_sumRange (k n : Nat) (p q : Int) (F : Nat → List Bool → Int) :
    bernExpect k p q (fun xs => sumRange n (fun i => F i xs)) =
    sumRange n (fun i => bernExpect k p q (fun xs => F i xs)) := by
  unfold bernExpect
  rw [← cubeSum_sumRange]
  exact cubeSum_congr (fun xs _ => (sumRange_mul_left n (bernWeight p q xs) (fun i => F i xs)).symm)

theorem bernExpect_const (k : Nat) (p q c : Int) :
    bernExpect k p q (fun _ => c) = c * q ^ k := by
  induction k with
  | zero => simp [bernExpect, cubeSum, bernWeight]
  | succ m ih =>
    rw [bernExpect_succ, ih, Int.pow_succ]
    grind

/-- Hamming weight of a Boolean list. -/
def hammingWeight : List Bool → Nat
  | [] => 0
  | false :: xs => hammingWeight xs
  | true  :: xs => hammingWeight xs + 1

theorem hammingWeight_le_length : ∀ xs : List Bool, hammingWeight xs ≤ xs.length
  | [] => Nat.le_refl 0
  | false :: xs => by simp [hammingWeight]; have := hammingWeight_le_length xs; omega
  | true  :: xs => by simp [hammingWeight]; have := hammingWeight_le_length xs; omega

theorem bernWeight_eq_pow (p q : Int) : ∀ xs : List Bool,
    bernWeight p q xs = p ^ hammingWeight xs * (q - p) ^ (xs.length - hammingWeight xs)
  | [] => by simp [bernWeight, hammingWeight]
  | false :: xs => by
    have hle := hammingWeight_le_length xs
    simp only [bernWeight, hammingWeight, List.length_cons, bernWeight_eq_pow p q xs]
    have hsub : xs.length + 1 - hammingWeight xs = (xs.length - hammingWeight xs) + 1 := by omega
    rw [hsub, Int.pow_succ]; ac_rfl
  | true :: xs => by
    simp only [bernWeight, hammingWeight, List.length_cons, bernWeight_eq_pow p q xs]
    have hsub : xs.length + 1 - (hammingWeight xs + 1) = xs.length - hammingWeight xs := by omega
    rw [hsub, Int.pow_succ]; ac_rfl

/-- Exact integer `p`-biased Krawtchouk elementary symmetric function `K_j(xs) = e_j(q x_0 - p, ...)`. -/
def kraw (p q : Int) : Nat → List Bool → Int
  | 0, _ => 1
  | _ + 1, [] => 0
  | j + 1, b :: xs => (if b then q - p else -p) * kraw p q j xs + kraw p q (j + 1) xs

theorem kraw_zero (p q : Int) (xs : List Bool) : kraw p q 0 xs = 1 := by
  cases xs <;> rfl

/-- Exact identity: `q * (k - 1 - hw xs) = pivotA k p q 0 - kraw p q 1 xs`. -/
theorem kraw_one_eq (p q : Int) : ∀ xs : List Bool,
    kraw p q 1 xs = q * (hammingWeight xs : Int) - (xs.length : Int) * p
  | [] => by simp [kraw, hammingWeight]
  | false :: xs => by
    simp only [kraw, kraw_zero, hammingWeight, List.length_cons, Int.mul_one, kraw_one_eq p q xs]
    grind
  | true :: xs => by
    simp only [kraw, kraw_zero, hammingWeight, List.length_cons, Int.mul_one, kraw_one_eq p q xs]
    grind

theorem localizing_factor_eq_kraw (p q : Int) (xs : List Bool) :
    q * ((xs.length : Int) - 1 - (hammingWeight xs : Int)) =
    pivotA xs.length p q 0 - kraw p q 1 xs := by
  rw [kraw_one_eq]
  unfold pivotA
  simp only [Int.ofNat_zero, Int.sub_zero]
  rw [Int.mul_sub, Int.mul_sub, Int.sub_mul, Int.one_mul, Int.mul_comm q (xs.length : Int)]
  omega

/-- **EXACT KRAWTCHOUK ORTHOGONALITY ON `{0, 1}^k` (ALL `k, i, j`)**:
    `E_{B(p/q)}[K_i * K_j] = δ_{ij} * C(k, i) * (p * (q - p))^i * q^k`. -/
theorem bernExpect_kraw_mul (p q : Int) :
    ∀ (k i j : Nat),
      bernExpect k p q (fun xs => kraw p q i xs * kraw p q j xs) =
      if i = j then krawNorm k p q i * q ^ k else 0 := by
  intro k
  induction k with
  | zero =>
    intro i j
    cases i <;> cases j <;> simp [bernExpect, cubeSum, bernWeight, kraw, krawNorm, binom]
  | succ m ih =>
    intro i j
    cases i with
    | zero =>
      cases j with
      | zero =>
        simp only [kraw_zero, Int.mul_one, ↓reduceIte, krawNorm, binom_zero, Int.pow_zero, Int.ofNat_one, Int.one_mul]
        rw [bernExpect_const, Int.one_mul]
      | succ j' =>
        simp only [Nat.zero_ne_add_one, ↓reduceIte, kraw_zero, Int.one_mul]
        rw [bernExpect_succ]
        simp only [kraw, Bool.false_eq_true, ↓reduceIte]
        rw [bernExpect_add, bernExpect_add, bernExpect_mul_left, bernExpect_mul_left]
        have h1 : bernExpect m p q (fun xs => kraw p q j' xs) =
            bernExpect m p q (fun xs => kraw p q 0 xs * kraw p q j' xs) :=
          bernExpect_congr (fun xs _ => by simp [kraw_zero])
        have h2 : bernExpect m p q (fun xs => kraw p q (j' + 1) xs) =
            bernExpect m p q (fun xs => kraw p q 0 xs * kraw p q (j' + 1) xs) :=
          bernExpect_congr (fun xs _ => by simp [kraw_zero])
        rw [h1, h2, ih 0 j', ih 0 (j' + 1)]
        simp only [Nat.zero_ne_add_one, ↓reduceIte, Int.add_zero]
        grind
    | succ i' =>
      cases j with
      | zero =>
        have hcomm : bernExpect (m + 1) p q (fun xs => kraw p q (i' + 1) xs * kraw p q 0 xs) =
            bernExpect (m + 1) p q (fun xs => kraw p q 0 xs * kraw p q (i' + 1) xs) :=
          bernExpect_congr (fun xs _ => Int.mul_comm _ _)
        rw [hcomm, bernExpect_succ]
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Int.one_mul, kraw, Bool.false_eq_true]
        rw [bernExpect_add, bernExpect_add, bernExpect_mul_left, bernExpect_mul_left]
        have h1 : bernExpect m p q (fun xs => kraw p q i' xs) =
            bernExpect m p q (fun xs => kraw p q 0 xs * kraw p q i' xs) :=
          bernExpect_congr (fun xs _ => by simp [kraw_zero])
        have h2 : bernExpect m p q (fun xs => kraw p q (i' + 1) xs) =
            bernExpect m p q (fun xs => kraw p q 0 xs * kraw p q (i' + 1) xs) :=
          bernExpect_congr (fun xs _ => by simp [kraw_zero])
        rw [h1, h2, ih 0 i', ih 0 (i' + 1)]
        simp only [Nat.zero_ne_add_one, ↓reduceIte, Int.add_zero]
        grind
      | succ j' =>
        rw [bernExpect_succ]
        simp only [kraw, Bool.false_eq_true, ↓reduceIte]
        have hexp : ∀ (z : Int) (xs : List Bool),
            (z * kraw p q i' xs + kraw p q (i' + 1) xs) * (z * kraw p q j' xs + kraw p q (j' + 1) xs) =
            (z * z) * (kraw p q i' xs * kraw p q j' xs) +
            z * (kraw p q i' xs * kraw p q (j' + 1) xs + kraw p q (i' + 1) xs * kraw p q j' xs) +
            kraw p q (i' + 1) xs * kraw p q (j' + 1) xs := by
          intro z xs; grind
        rw [bernExpect_congr (fun xs _ => hexp (-p) xs),
            bernExpect_congr (fun xs _ => hexp (q - p) xs)]
        repeat rw [bernExpect_add]
        repeat rw [bernExpect_mul_left]
        repeat rw [bernExpect_add]
        rw [ih i' j', ih i' (j' + 1), ih (i' + 1) j', ih (i' + 1) (j' + 1)]
        if hij : i' = j' then
          subst hij
          simp only [↓reduceIte, krawNorm, binom, Int.natCast_add, Int.pow_succ]
          grind
        else
          have hne : i' + 1 ≠ j' + 1 := by omega
          simp only [hij, hne, ↓reduceIte]
          grind

/-- **EXACT KRAWTCHOUK TRIDIAGONAL `K_1 * K_i * K_j` EXPECTATION (ALL `k, i, j`)**: -/
theorem bernExpect_kraw1_mul_mul (p q : Int) :
    ∀ (k i j : Nat),
      bernExpect k p q (fun xs => kraw p q 1 xs * kraw p q i xs * kraw p q j xs) =
      (if i = j then (i : Int) * (q - 2 * p) * krawNorm k p q i * q ^ k
       else if j = i + 1 then ((i + 1 : Nat) : Int) * krawNorm k p q (i + 1) * q ^ k
       else if i = j + 1 then ((j + 1 : Nat) : Int) * krawNorm k p q (j + 1) * q ^ k
       else 0) := by
  intro k
  induction k with
  | zero =>
    intro i j
    cases i <;> cases j <;> simp [bernExpect, cubeSum, bernWeight, kraw, krawNorm, binom]
  | succ m ih =>
    intro i j
    -- Key moment identities for single coordinate `z ∈ {-p, q - p}`:
    -- `E[z] = 0`, `E[z^2] = q * p * (q - p)`, `E[z^3] = q * p * (q - p) * (q - 2*p)`.
    have hE1 : ∀ X : Int, (q - p) * (-p * X) + p * ((q - p) * X) = 0 := by intro X; grind
    have hE2 : ∀ X : Int, (q - p) * ((-p * -p) * X) + p * (((q - p) * (q - p)) * X) =
        q * (p * (q - p)) * X := by intro X; grind
    have hE3 : ∀ X : Int, (q - p) * ((-p * -p * -p) * X) + p * (((q - p) * (q - p) * (q - p)) * X) =
        q * (p * (q - p)) * (q - 2 * p) * X := by intro X; grind
    have hE0 : ∀ X : Int, (q - p) * X + p * X = q * X := by intro X; grind
    -- Helper: write `kraw p q r (b :: xs) = z * prev_r + kraw p q r xs` uniformly!
    let prevK (r : Nat) (xs : List Bool) : Int :=
      match r with
      | 0 => 0
      | r' + 1 => kraw p q r' xs
    have hkraw_step : ∀ (r : Nat) (b : Bool) (xs : List Bool),
        kraw p q r (b :: xs) = (if b then q - p else -p) * prevK r xs + kraw p q r xs := by
      intro r b xs
      cases r with
      | zero => simp [kraw, prevK]
      | succ r' => rfl
    have hprev_orth : ∀ (a b : Nat),
        bernExpect m p q (fun xs => prevK a xs * kraw p q b xs) =
        match a with
        | 0 => 0
        | a' + 1 => if a' = b then krawNorm m p q a' * q ^ m else 0 := by
      intro a b
      cases a with
      | zero =>
        dsimp only [prevK]
        have hz : bernExpect m p q (fun _ => 0) = 0 := by rw [bernExpect_const, Int.zero_mul]
        exact (bernExpect_congr (fun _ _ => Int.zero_mul _)).trans hz
      | succ a' => exact bernExpect_kraw_mul p q m a' b
    have hprev_prev : ∀ (a b : Nat),
        bernExpect m p q (fun xs => prevK a xs * prevK b xs) =
        match a, b with
        | a' + 1, b' + 1 => if a' = b' then krawNorm m p q a' * q ^ m else 0
        | _, _ => 0 := by
      intro a b
      cases a with
      | zero =>
        dsimp only [prevK]
        have hz : bernExpect m p q (fun _ => 0) = 0 := by rw [bernExpect_const, Int.zero_mul]
        exact (bernExpect_congr (fun _ _ => Int.zero_mul _)).trans hz
      | succ a' =>
        cases b with
        | zero =>
          dsimp only [prevK]
          have hz : bernExpect m p q (fun _ => 0) = 0 := by rw [bernExpect_const, Int.zero_mul]
          exact (bernExpect_congr (fun _ _ => Int.mul_zero _)).trans hz
        | succ b' => exact bernExpect_kraw_mul p q m a' b'
    have hprev_tri : ∀ (a b : Nat),
        bernExpect m p q (fun xs => kraw p q 1 xs * prevK a xs * prevK b xs) =
        match a, b with
        | a' + 1, b' + 1 =>
            if a' = b' then (a' : Int) * (q - 2 * p) * krawNorm m p q a' * q ^ m
            else if b' = a' + 1 then ((a' + 1 : Nat) : Int) * krawNorm m p q (a' + 1) * q ^ m
            else if a' = b' + 1 then ((b' + 1 : Nat) : Int) * krawNorm m p q (b' + 1) * q ^ m
            else 0
        | _, _ => 0 := by
      intro a b
      cases a with
      | zero =>
        dsimp only [prevK]
        have hz : bernExpect m p q (fun _ => 0) = 0 := by rw [bernExpect_const, Int.zero_mul]
        exact (bernExpect_congr (fun _ _ => by simp)).trans hz
      | succ a' =>
        cases b with
        | zero =>
          dsimp only [prevK]
          have hz : bernExpect m p q (fun _ => 0) = 0 := by rw [bernExpect_const, Int.zero_mul]
          exact (bernExpect_congr (fun _ _ => by simp)).trans hz
        | succ b' => exact ih a' b'
    -- Expand `(z + K1) * (z * Pi + Ki) * (z * Pj + Kj)` by degree in `z` (0, 1, 2, 3)!
    have hexp3 : ∀ (z : Int) (xs : List Bool),
        (z + kraw p q 1 xs) * (z * prevK i xs + kraw p q i xs) * (z * prevK j xs + kraw p q j xs) =
        (z * z * z) * (prevK i xs * prevK j xs)
        + (z * z) * (prevK i xs * kraw p q j xs + kraw p q i xs * prevK j xs +
                     kraw p q 1 xs * prevK i xs * prevK j xs)
        + z * (kraw p q i xs * kraw p q j xs +
               kraw p q 1 xs * prevK i xs * kraw p q j xs +
               kraw p q 1 xs * kraw p q i xs * prevK j xs)
        + kraw p q 1 xs * kraw p q i xs * kraw p q j xs := by
      intro z xs; grind
    rw [bernExpect_succ]
    have hstep_f : ∀ xs, kraw p q 1 (false :: xs) * kraw p q i (false :: xs) * kraw p q j (false :: xs) =
        (-p + kraw p q 1 xs) * (-p * prevK i xs + kraw p q i xs) * (-p * prevK j xs + kraw p q j xs) := by
      intro xs
      rw [hkraw_step 1 false xs, hkraw_step i false xs, hkraw_step j false xs]
      simp [prevK, kraw_zero]
    have hstep_t : ∀ xs, kraw p q 1 (true :: xs) * kraw p q i (true :: xs) * kraw p q j (true :: xs) =
        ((q - p) + kraw p q 1 xs) * ((q - p) * prevK i xs + kraw p q i xs) * ((q - p) * prevK j xs + kraw p q j xs) := by
      intro xs
      rw [hkraw_step 1 true xs, hkraw_step i true xs, hkraw_step j true xs]
      simp [prevK, kraw_zero]
    rw [bernExpect_congr (fun xs _ => (hstep_f xs).trans (hexp3 (-p) xs)),
        bernExpect_congr (fun xs _ => (hstep_t xs).trans (hexp3 (q - p) xs))]
    repeat rw [bernExpect_add]
    repeat rw [bernExpect_mul_left]
    repeat rw [bernExpect_add]
    let X3 := bernExpect m p q (fun xs => prevK i xs * prevK j xs)
    let X2 := bernExpect m p q (fun xs => prevK i xs * kraw p q j xs) +
              bernExpect m p q (fun xs => kraw p q i xs * prevK j xs) +
              bernExpect m p q (fun xs => kraw p q 1 xs * prevK i xs * prevK j xs)
    let X1 := bernExpect m p q (fun xs => kraw p q i xs * kraw p q j xs) +
              bernExpect m p q (fun xs => kraw p q 1 xs * prevK i xs * kraw p q j xs) +
              bernExpect m p q (fun xs => kraw p q 1 xs * kraw p q i xs * prevK j xs)
    let X0 := bernExpect m p q (fun xs => kraw p q 1 xs * kraw p q i xs * kraw p q j xs)
    have hcomb :
        (q - p) * ((-p * -p * -p) * X3 + (-p * -p) * X2 + (-p) * X1 + X0) +
        p * (((q - p) * (q - p) * (q - p)) * X3 + ((q - p) * (q - p)) * X2 + (q - p) * X1 + X0) =
        q * (p * (q - p)) * (q - 2 * p) * X3 + q * (p * (q - p)) * X2 + q * X0 := by
      have c3 := hE3 X3; have c2 := hE2 X2; have c1 := hE1 X1; have c0 := hE0 X0
      grind
    rw [hcomb]
    -- Substitute closed forms of `X3, X2, X0`!
    have hX2_b : bernExpect m p q (fun xs => kraw p q i xs * prevK j xs) =
        bernExpect m p q (fun xs => prevK j xs * kraw p q i xs) :=
      bernExpect_congr (fun _ _ => Int.mul_comm _ _)
    dsimp only [X3, X2, X0]
    rw [hX2_b, hprev_prev i j, hprev_orth i j, hprev_orth j i, hprev_tri i j, ih i j]
    -- Case-split on `i` and `j` (0 vs succ) and close by Pascal's identity!
    cases i with
    | zero =>
      cases j with
      | zero => simp [krawNorm, binom]
      | succ j' =>
        cases j' with
        | zero =>
          simp only [↓reduceIte, Nat.zero_ne_add_one, Nat.zero_add, Int.zero_add, Int.add_zero, Int.mul_zero,
            krawNorm, binom_zero, binom_one, Int.pow_zero, Int.pow_succ]
          grind
        | succ j'' =>
          simp
    | succ i' =>
      cases j with
      | zero =>
        cases i' with
        | zero =>
          simp only [↓reduceIte, Nat.add_one_ne_zero, Nat.zero_add, Int.zero_add, Int.add_zero, Int.mul_zero,
            krawNorm, binom_zero, binom_one, Int.pow_zero, Int.pow_succ]
          grind
        | succ i'' =>
          simp
      | succ j' =>
        if hij : i' = j' then
          subst hij
          have hne1 : ¬ (i' = i' + 1) := by omega
          simp only [↓reduceIte, hne1, Int.zero_add, Int.add_zero]
          unfold krawNorm
          simp only [binom, Int.natCast_add, Int.pow_succ]
          grind
        else if hji : j' = i' + 1 then
          subst hji
          have h1 : ¬ (i' = i' + 1) := by omega
          have h2 : ¬ (i' + 1 = i' + 2) := by omega
          have h3 : ¬ (i' = i' + 2) := by omega
          simp only [↓reduceIte, h1, h2, h3, Int.zero_add, Int.mul_zero]
          unfold krawNorm
          simp only [binom, Int.natCast_add, Int.pow_succ]
          grind
        else if hij1 : i' = j' + 1 then
          subst hij1
          have h1 : ¬ (j' + 1 = j') := by omega
          have h2 : ¬ (j' + 2 = j' + 1) := by omega
          have h3 : ¬ (j' = j' + 2) := by omega
          have h4 : ¬ (j' + 1 = j' + 3) := by omega
          simp only [↓reduceIte, h1, h2, h3, h4, Int.zero_add, Int.add_zero, Int.mul_zero]
          unfold krawNorm
          simp only [binom, Int.natCast_add, Int.pow_succ]
          grind
        else
          simp [hij, hji, hij1]

/-- **EXACT IDENTITY CONNECTING BOOLEAN LOCALIZING FORM TO `jacobiForm`:**
    For ANY `k, t` (`1 ≤ t`), `p, q`, and any coefficients `u : Nat → Int`:
    `q * E_{B(p/q)}[(k - 1 - hw xs) * (∑_{i < t} u_i K_i(xs))^2] = q^k * jacobiForm k p q (t - 1) u`! -/
theorem bernExpect_kraw_localizing_eq_jacobi (k t : Nat) (ht : 1 ≤ t) (p q : Int) (u : Nat → Int) :
    bernExpect k p q (fun xs =>
      q * ((k : Int) - 1 - (hammingWeight xs : Int)) *
        (sumRange t (fun i => u i * kraw p q i xs) * sumRange t (fun j => u j * kraw p q j xs))) =
    q ^ k * jacobiForm k p q (t - 1) u := by
  have h1 : bernExpect k p q (fun xs =>
      q * ((k : Int) - 1 - (hammingWeight xs : Int)) *
        (sumRange t (fun i => u i * kraw p q i xs) * sumRange t (fun j => u j * kraw p q j xs))) =
      sumRange t (fun i => sumRange t (fun j =>
        (u i * u j) * bernExpect k p q (fun xs =>
          (pivotA k p q 0 - kraw p q 1 xs) * kraw p q i xs * kraw p q j xs))) := by
    have hcongr : ∀ xs, xs.length = k →
        q * ((k : Int) - 1 - (hammingWeight xs : Int)) *
          (sumRange t (fun i => u i * kraw p q i xs) * sumRange t (fun j => u j * kraw p q j xs)) =
        sumRange t (fun i => sumRange t (fun j =>
          (u i * u j) * ((pivotA k p q 0 - kraw p q 1 xs) * kraw p q i xs * kraw p q j xs))) := by
      intro xs hlen
      have hfac := localizing_factor_eq_kraw p q xs
      rw [hlen] at hfac
      rw [hfac, ← sumRange_mul_right, ← sumRange_mul_left]
      apply sumRange_congr; intro i _
      rw [← sumRange_mul_left, ← sumRange_mul_left]
      apply sumRange_congr; intro j _
      grind
    rw [bernExpect_congr hcongr, bernExpect_sumRange]
    apply sumRange_congr; intro i _
    rw [bernExpect_sumRange]
    apply sumRange_congr; intro j _
    rw [bernExpect_mul_left]
  rw [h1]
  -- Evaluate the inner `bernExpect` using `bernExpect_kraw_mul` and `bernExpect_kraw1_mul_mul`!
  have hterm : ∀ i j : Nat,
      bernExpect k p q (fun xs => (pivotA k p q 0 - kraw p q 1 xs) * kraw p q i xs * kraw p q j xs) =
      q ^ k * (if i = j then krawNorm k p q i * jacobiDiag k p q i
               else if j = i + 1 then -(((i + 1 : Nat) : Int) * krawNorm k p q (i + 1))
               else if i = j + 1 then -(((j + 1 : Nat) : Int) * krawNorm k p q (j + 1))
               else 0) := by
    intro i j
    have hsplit : ∀ xs, (pivotA k p q 0 - kraw p q 1 xs) * kraw p q i xs * kraw p q j xs =
        pivotA k p q 0 * (kraw p q i xs * kraw p q j xs) -
        (kraw p q 1 xs * kraw p q i xs * kraw p q j xs) := by
      intro xs; rw [Int.sub_mul, Int.sub_mul]; ac_rfl
    rw [bernExpect_congr (fun xs _ => hsplit xs), bernExpect_sub, bernExpect_mul_left,
        bernExpect_kraw_mul, bernExpect_kraw1_mul_mul]
    if hij : i = j then
      subst hij
      simp only [↓reduceIte, jacobiDiag]
      grind
    else if hji : j = i + 1 then
      subst hji
      simp only [hij, ↓reduceIte, Int.mul_zero, Int.zero_sub, Int.mul_neg]
      congr 1; ac_rfl
    else if hij1 : i = j + 1 then
      subst hij1
      have hne : ¬ (j = j + 2) := by omega
      simp only [hij, hne, ↓reduceIte, Int.mul_zero, Int.zero_sub, Int.mul_neg]
      congr 1; ac_rfl
    else
      simp [hij, hji, hij1]
  -- Now prove by induction on `s = t - 1` that the double sum equals `q^k * jacobiForm k p q s u`!
  have hmain : ∀ s : Nat,
      sumRange (s + 1) (fun i => sumRange (s + 1) (fun j =>
        (u i * u j) * bernExpect k p q (fun xs =>
          (pivotA k p q 0 - kraw p q 1 xs) * kraw p q i xs * kraw p q j xs))) =
      q ^ k * jacobiForm k p q s u := by
    intro s
    induction s with
    | zero =>
      simp only [sumRange, Int.zero_add, hterm 0 0, ↓reduceIte, jacobiForm]
      ac_rfl
    | succ r ih =>
      -- Split `(r + 2) × (r + 2)` sum into `(r + 1) × (r + 1)` + last row + last col + corner
      rw [sumRange_succ (r + 1)]
      have hsplit_i : sumRange (r + 1) (fun i => sumRange (r + 1 + 1) (fun j =>
            (u i * u j) * bernExpect k p q (fun xs =>
              (pivotA k p q 0 - kraw p q 1 xs) * kraw p q i xs * kraw p q j xs))) =
          sumRange (r + 1) (fun i => sumRange (r + 1) (fun j =>
            (u i * u j) * bernExpect k p q (fun xs =>
              (pivotA k p q 0 - kraw p q 1 xs) * kraw p q i xs * kraw p q j xs))) +
          sumRange (r + 1) (fun i =>
            (u i * u (r + 1)) * bernExpect k p q (fun xs =>
              (pivotA k p q 0 - kraw p q 1 xs) * kraw p q i xs * kraw p q (r + 1) xs)) := by
        rw [← sumRange_add]
        exact sumRange_congr (fun i _ => sumRange_succ (r + 1) _)
      rw [hsplit_i, ih, sumRange_succ (r + 1)]
      -- Collapse last column `i < r + 1` with `j = r + 1`: only `i = r` survives!
      have hcol : sumRange (r + 1) (fun i =>
            (u i * u (r + 1)) * bernExpect k p q (fun xs =>
              (pivotA k p q 0 - kraw p q 1 xs) * kraw p q i xs * kraw p q (r + 1) xs)) =
          -(q ^ k * (((r + 1 : Nat) : Int) * krawNorm k p q (r + 1) * (u r * u (r + 1)))) := by
        have hcon : sumRange (r + 1) (fun i =>
              (u i * u (r + 1)) * bernExpect k p q (fun xs =>
                (pivotA k p q 0 - kraw p q 1 xs) * kraw p q i xs * kraw p q (r + 1) xs)) =
            sumRange (r + 1) (fun i => if i = r then
              -(q ^ k * (((r + 1 : Nat) : Int) * krawNorm k p q (r + 1) * (u r * u (r + 1)))) else 0) := by
          apply sumRange_congr; intro i hi
          rw [hterm i (r + 1)]
          if hir : i = r then
            subst hir
            have h1 : ¬ (i = i + 1) := by omega
            rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_left rfl]
            grind
          else
            have h1 : ¬ (i = r + 1) := by omega
            have h2 : ¬ (r + 1 = i + 1) := by omega
            have h3 : ¬ (i = r + 1 + 1) := by omega
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right hir]
            simp
        rw [hcon, sumRange_single (Nat.lt_succ_self r)]
      -- Collapse last row `j < r + 1` with `i = r + 1`: only `j = r` survives!
      have hrow : sumRange (r + 1) (fun j =>
            (u (r + 1) * u j) * bernExpect k p q (fun xs =>
              (pivotA k p q 0 - kraw p q 1 xs) * kraw p q (r + 1) xs * kraw p q j xs)) =
          -(q ^ k * (((r + 1 : Nat) : Int) * krawNorm k p q (r + 1) * (u r * u (r + 1)))) := by
        have hcon : sumRange (r + 1) (fun j =>
              (u (r + 1) * u j) * bernExpect k p q (fun xs =>
                (pivotA k p q 0 - kraw p q 1 xs) * kraw p q (r + 1) xs * kraw p q j xs)) =
            sumRange (r + 1) (fun j => if j = r then
              -(q ^ k * (((r + 1 : Nat) : Int) * krawNorm k p q (r + 1) * (u r * u (r + 1)))) else 0) := by
          apply sumRange_congr; intro j hj
          rw [hterm (r + 1) j]
          if hjr : j = r then
            subst hjr
            have h1 : ¬ (j + 1 = j) := by omega
            have h2 : ¬ (j = j + 1 + 1) := by omega
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left rfl, ite_eq_left rfl]
            grind
          else
            have h1 : ¬ (r + 1 = j) := by omega
            have h2 : ¬ (j = r + 1 + 1) := by omega
            have h3 : ¬ (r + 1 = j + 1) := by omega
            rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right hjr]
            simp
        rw [hcon, sumRange_single (Nat.lt_succ_self r)]
      -- Corner `(r + 1, r + 1)`
      have hcorner : (u (r + 1) * u (r + 1)) * bernExpect k p q (fun xs =>
            (pivotA k p q 0 - kraw p q 1 xs) * kraw p q (r + 1) xs * kraw p q (r + 1) xs) =
          q ^ k * (krawNorm k p q (r + 1) * jacobiDiag k p q (r + 1) * (u (r + 1) * u (r + 1))) := by
        rw [hterm (r + 1) (r + 1)]
        simp only [↓reduceIte]; ac_rfl
      rw [hcol, hrow, hcorner]
      have hj : jacobiForm k p q (r + 1) u =
          jacobiForm k p q r u
          - 2 * ((r + 1 : Nat) : Int) * krawNorm k p q (r + 1) * (u r * u (r + 1))
          + krawNorm k p q (r + 1) * jacobiDiag k p q (r + 1) * (u (r + 1) * u (r + 1)) := rfl
      rw [hj, Int.mul_add, Int.mul_sub]
      have h2 : q ^ k * (2 * ((r + 1 : Nat) : Int) * krawNorm k p q (r + 1) * (u r * u (r + 1))) =
          2 * (q ^ k * (((r + 1 : Nat) : Int) * krawNorm k p q (r + 1) * (u r * u (r + 1)))) := by ac_rfl
      rw [h2]; omega
  have ht_eq : (t - 1) + 1 = t := by omega
  have hm := hmain (t - 1)
  rw [ht_eq] at hm
  exact hm

/-- Elementary symmetric polynomial `e_j(xs) = C(hw xs, j)` on `{0, 1}^k`, defined recursively. -/
def elemSym : Nat → List Bool → Int
  | 0, _ => 1
  | _ + 1, [] => 0
  | j + 1, false :: xs => elemSym (j + 1) xs
  | j + 1, true  :: xs => elemSym j xs + elemSym (j + 1) xs

theorem elemSym_eq_binom : ∀ (j : Nat) (xs : List Bool),
    elemSym j xs = (binom (hammingWeight xs) j : Int)
  | 0, xs => by simp [elemSym, binom_zero]
  | j + 1, [] => by simp [elemSym, hammingWeight, binom]
  | j + 1, false :: xs => by simp [elemSym, hammingWeight, elemSym_eq_binom (j + 1) xs]
  | j + 1, true  :: xs => by
    simp only [elemSym, hammingWeight, binom, Int.natCast_add]
    rw [elemSym_eq_binom j xs, elemSym_eq_binom (j + 1) xs]

/-- **EXACT INTEGER CHANGE-OF-BASIS IDENTITY (`q^j * C(hw xs, j)` IN KRAWTCHOUK BASIS `K_0 .. K_j`)**:
    For EVERY `j : Nat` and EVERY `xs : List Bool` of length `k`:
    `q^j * elemSym j xs = ∑_{r = 0}^j C(k - r, j - r) * p^(j - r) * kraw p q r xs`. -/
theorem pow_mul_elemSym_eq_kraw (p q : Int) :
    ∀ (xs : List Bool) (j : Nat),
      q ^ j * elemSym j xs =
      sumRange (j + 1) (fun r => (binom (xs.length - r) (j - r) : Int) * p ^ (j - r) * kraw p q r xs) := by
  intro xs
  induction xs with
  | nil =>
    intro j
    cases j with
    | zero => simp [elemSym, sumRange, binom_zero, kraw]
    | succ j' =>
      simp only [elemSym, Int.mul_zero, List.length_nil]
      symm
      apply sumRange_eq_zero; intro r hr
      cases r with
      | zero => simp [binom]
      | succ r' => simp [kraw]
  | cons b rest ih =>
    intro j
    cases j with
    | zero => simp [elemSym, sumRange, binom_zero, kraw]
    | succ j' =>
      -- Rewrite LHS using `q^(j'+1) * elemSym (j'+1) (b :: rest)` = `q * (if b then q^j' * elemSym j' rest else 0) + q^(j'+1) * elemSym (j'+1) rest`
      -- Write `q * (if b then 1 else 0) = z + p` where `z = if b then q - p else -p`!
      let z : Int := if b then q - p else -p
      have hzp : (if b then q else 0) = z + p := by cases b <;> dsimp [z] <;> omega
      have hLHS : q ^ (j' + 1) * elemSym (j' + 1) (b :: rest) =
          (z + p) * (q ^ j' * elemSym j' rest) + q ^ (j' + 1) * elemSym (j' + 1) rest := by
        cases b
        · simp only [elemSym, Bool.false_eq_true, ↓reduceIte] at hzp ⊢
          rw [← hzp, Int.zero_mul, Int.zero_add]
        · simp only [elemSym, ↓reduceIte] at hzp ⊢
          rw [← hzp, Int.mul_add, Int.pow_succ]
          congr 1; ac_rfl
      rw [hLHS, ih j', ih (j' + 1)]
      rw [Int.add_mul, ← sumRange_mul_left, ← sumRange_mul_left]
      -- Expand RHS `sumRange (j'+2)` by `kraw p q r (b :: rest)` and match coefficients of `kraw p q r rest`!
      -- Split `z * ∑_{r=0}^{j'} ...` by shifting index `r' = r + 1`!
      have hshift : ∀ (n : Nat) (f : Nat → Int),
          sumRange (n + 1) (fun r => match r with | 0 => 0 | r' + 1 => f r') = sumRange n f := by
        intro n f
        induction n with
        | zero => simp [sumRange]
        | succ m ihm =>
          rw [sumRange_succ (m + 1), ihm, sumRange_succ m]
      have hz_part : sumRange (j' + 1) (fun r => z * ((binom (rest.length - r) (j' - r) : Int) * p ^ (j' - r) * kraw p q r rest)) =
          sumRange (j' + 2) (fun r => match r with
            | 0 => 0
            | r' + 1 => (binom (rest.length - r') (j' - r') : Int) * p ^ (j' - r') * (z * kraw p q r' rest)) := by
        rw [hshift (j' + 1)]
        exact sumRange_congr (fun r _ => by ac_rfl)
      have hp_part : sumRange (j' + 1) (fun r => p * ((binom (rest.length - r) (j' - r) : Int) * p ^ (j' - r) * kraw p q r rest)) =
          sumRange (j' + 2) (fun r => if r ≤ j' then
            (binom (rest.length - r) (j' - r) : Int) * p ^ (j' + 1 - r) * kraw p q r rest else 0) := by
        rw [sumRange_succ (j' + 1)]
        have hlast : ¬ (j' + 1 ≤ j') := by omega
        simp only [hlast, ↓reduceIte, Int.add_zero]
        apply sumRange_congr; intro r hr
        have hle : r ≤ j' := by omega
        simp only [hle, ↓reduceIte]
        have hexp : j' + 1 - r = (j' - r) + 1 := by omega
        rw [hexp, Int.pow_succ]; ac_rfl
      rw [hz_part, hp_part, ← sumRange_add, ← sumRange_add]
      apply sumRange_congr; intro r hr
      cases r with
      | zero =>
        simp only [kraw_zero, List.length_cons, Nat.sub_zero, Nat.zero_le, ↓reduceIte, Int.zero_add,
          binom, Int.natCast_add, Int.add_mul, Int.mul_one]
      | succ r' =>
        simp only [kraw, List.length_cons]
        have hsub_len : rest.length + 1 - (r' + 1) = rest.length - r' := by omega
        have hsub_j : j' + 1 - (r' + 1) = j' - r' := by omega
        rw [hsub_len, hsub_j]
        if hrj : r' + 1 ≤ j' then
          simp only [hrj, ↓reduceIte]
          -- Pascal on `binom (rest.length - r') (j' - r')` vs `binom (rest.length - (r' + 1)) ...`
          if hlen : r' + 1 ≤ rest.length then
            have hstep_len : rest.length - r' = (rest.length - (r' + 1)) + 1 := by omega
            have hstep_j : j' + 1 - (r' + 1) = (j' - (r' + 1)) + 1 := by omega
            have hstep_j' : j' - r' = (j' - (r' + 1)) + 1 := by omega
            have hpascal : binom (rest.length - r') (j' - r') =
                binom (rest.length - (r' + 1)) (j' - (r' + 1)) +
                binom (rest.length - (r' + 1)) (j' + 1 - (r' + 1)) := by
              rw [hstep_len, hstep_j', binom, ← hstep_j]
            rw [Int.mul_add]
            have h1 : (binom (rest.length - r') (j' - r') : Int) * p ^ (j' - r') * (z * kraw p q r' rest) =
                (binom (rest.length - r') (j' - r') : Int) * p ^ (j' - r') * (z * kraw p q r' rest) := rfl
            have h2 : (binom (rest.length - r') (j' - r') : Int) * p ^ (j' - r') * kraw p q (r' + 1) rest =
                (binom (rest.length - (r' + 1)) (j' - (r' + 1)) : Int) * p ^ (j' + 1 - (r' + 1)) * kraw p q (r' + 1) rest +
                (binom (rest.length - (r' + 1)) (j' + 1 - (r' + 1)) : Int) * p ^ (j' + 1 - (r' + 1)) * kraw p q (r' + 1) rest := by
              rw [hpascal, Int.natCast_add, Int.add_mul, Int.add_mul, ← hsub_j]
            rw [h2]; dsimp [z]; grind
          else
            -- `rest.length < r' + 1`, so `kraw p q (r' + 1) rest = 0`!
            have hkraw_zero : ∀ (m : Nat) (l : List Bool), l.length < m → kraw p q m l = 0 := by
              intro m l
              induction l generalizing m with
              | nil => intro hm; cases m with | zero => omega | succ _ => rfl
              | cons c cs ihc =>
                intro hm
                cases m with
                | zero => omega
                | succ m' =>
                  simp only [kraw, List.length_cons] at hm ⊢
                  rw [ihc m' (by omega), ihc (m' + 1) (by omega)]; omega
            have hz1 : kraw p q (r' + 1) rest = 0 := hkraw_zero (r' + 1) rest (by omega)
            rw [hz1, Int.add_zero, Int.mul_zero, Int.mul_zero, Int.add_zero, Int.add_zero]
        else
          have heq : r' = j' := by omega
          subst heq
          have hnot : ¬ (r' + 1 ≤ r') := by omega
          rw [ite_eq_right hnot]
          simp only [Nat.sub_self, binom_zero, Int.pow_zero, Int.ofNat_one, Int.mul_one, Int.one_mul, Int.add_zero]
          dsimp [z]

/-- Slice list: all Boolean lists of length `k` and exact Hamming weight `m`. -/
def sliceList : Nat → Nat → List (List Bool)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | k + 1, 0 => (sliceList k 0).map (false :: ·)
  | k + 1, m + 1 => (sliceList k (m + 1)).map (false :: ·) ++ (sliceList k m).map (true :: ·)

theorem sliceList_length : ∀ k m : Nat, (sliceList k m).length = binom k m
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | k + 1, 0 => by simp [sliceList, sliceList_length k 0, binom_zero]
  | k + 1, m + 1 => by
    simp only [sliceList, List.length_append, List.length_map, sliceList_length k (m + 1),
      sliceList_length k m, binom]
    omega

theorem sliceList_mem_spec : ∀ {k m : Nat} {xs : List Bool},
    xs ∈ sliceList k m → xs.length = k ∧ hammingWeight xs = m
  | 0, 0, xs, h => by simp [sliceList] at h; subst h; exact ⟨rfl, rfl⟩
  | 0, _ + 1, _, h => by simp [sliceList] at h
  | k + 1, 0, xs, h => by
    simp only [sliceList, List.mem_map] at h
    rcases h with ⟨rest, hrest, rfl⟩
    have ⟨hl, hw⟩ := sliceList_mem_spec hrest
    exact ⟨by simp [hl], by simp [hammingWeight, hw]⟩
  | k + 1, m + 1, xs, h => by
    simp only [sliceList, List.mem_append, List.mem_map] at h
    rcases h with ⟨rest, hrest, rfl⟩ | ⟨rest, hrest, rfl⟩
    · have ⟨hl, hw⟩ := sliceList_mem_spec hrest
      exact ⟨by simp [hl], by simp [hammingWeight, hw]⟩
    · have ⟨hl, hw⟩ := sliceList_mem_spec hrest
      exact ⟨by simp [hl], by simp [hammingWeight, hw]⟩

/-- Grouping `cubeSum k F` by Hamming weight `m = 0 .. k`. -/
theorem cubeSum_eq_sumRange_slices (k : Nat) (F : List Bool → Int) :
    cubeSum k F = sumRange (k + 1) (fun m => sumList (sliceList k m) F) := by
  induction k generalizing F with
  | zero => simp [cubeSum, sumRange, sliceList, sumList]
  | succ r ih =>
    simp only [cubeSum]
    rw [ih (fun xs => F (false :: xs)), ih (fun xs => F (true :: xs))]
    -- Align `sumRange (r + 2)` on RHS:
    -- `m = 0` gets `sliceList r 0` mapped with `false ::`,
    -- `m + 1` (`m < r`) gets `false ::` on `m + 1` plus `true ::` on `m`,
    -- `m = r + 1` gets `sliceList r (r + 1) = []` plus `true ::` on `r`!
    have hsplit_zero : ∀ (n : Nat) (g : Nat → Int),
        sumRange (n + 1) g = g 0 + sumRange n (fun m => g (m + 1)) := by
      intro n g
      induction n with
      | zero => simp [sumRange]
      | succ d ihd => rw [sumRange_succ (d + 1), ihd, sumRange_succ d]; omega
    rw [hsplit_zero (r + 1), hsplit_zero r]
    have h0 : sumList (sliceList (r + 1) 0) F = sumList (sliceList r 0) (fun xs => F (false :: xs)) := by
      simp [sliceList, sumList_map]
    rw [h0]
    have htail : sumRange (r + 1) (fun m => sumList (sliceList (r + 1) (m + 1)) F) =
        sumRange r (fun m => sumList (sliceList r (m + 1)) (fun xs => F (false :: xs))) +
        sumRange (r + 1) (fun m => sumList (sliceList r m) (fun xs => F (true :: xs))) := by
      rw [sumRange_succ r (fun m => sumList (sliceList (r + 1) (m + 1)) F)]
      have hlast : sumList (sliceList (r + 1) (r + 1)) F =
          sumList (sliceList r r) (fun xs => F (true :: xs)) := by
        simp only [sliceList, sumList_append, sumList_map]
        have hemp : sliceList r (r + 1) = [] := by
          have hl := sliceList_length r (r + 1)
          rw [binom_eq_zero_of_lt (by omega)] at hl
          exact List.eq_nil_of_length_eq_zero hl
        rw [hemp]; simp [sumList]
      rw [hlast, sumRange_succ r (fun m => sumList (sliceList r m) (fun xs => F (true :: xs)))]
      have hmid : sumRange r (fun m => sumList (sliceList (r + 1) (m + 1)) F) =
          sumRange r (fun m => sumList (sliceList r (m + 1)) (fun xs => F (false :: xs))) +
          sumRange r (fun m => sumList (sliceList r m) (fun xs => F (true :: xs))) := by
        rw [← sumRange_add]
        apply sumRange_congr; intro m _
        simp [sliceList, sumList_append, sumList_map]
      rw [hmid]; omega
    rw [htail]; omega

/-- Indicator of a sorted subset `U ⊆ {0, ..., k - 1}` evaluated on a Boolean list `xs` of length `k`. -/
def indBool (U : List Nat) (xs : List Bool) : Int :=
  if U.all (fun i => xs.getD i false) then 1 else 0

theorem indBool_nil (xs : List Bool) : indBool [] xs = 1 := rfl

theorem indBool_cons_shift (U : List Nat) (b : Bool) (xs : List Bool) :
    indBool (U.map (· + 1)) (b :: xs) = indBool U xs := by
  unfold indBool
  have hall : (U.map (· + 1)).all (fun i => (b :: xs).getD i false) =
      U.all (fun i => xs.getD i false) := by
    induction U with
    | nil => rfl
    | cons x rest ih =>
      simp only [List.map_cons, List.all_cons, ih]
      rfl
  rw [hall]

theorem indBool_zero_cons (U : List Nat) (b : Bool) (xs : List Bool) :
    indBool (0 :: U.map (· + 1)) (b :: xs) = if b then indBool U xs else 0 := by
  unfold indBool
  have hall : (U.map (· + 1)).all (fun i => (b :: xs).getD i false) =
      U.all (fun i => xs.getD i false) := by
    induction U with
    | nil => rfl
    | cons x rest ih =>
      simp only [List.map_cons, List.all_cons, ih]
      rfl
  cases b <;> simp [List.all_cons, List.getD]

/-- Strictly increasing list predicate. -/
def StrictInc : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b ∧ StrictInc (b :: rest)

theorem strictInc_tail {a : Nat} {xs : List Nat} (h : StrictInc (a :: xs)) : StrictInc xs := by
  cases xs with
  | nil => trivial
  | cons _ _ => exact h.2

theorem strictInc_head_lt_mem : ∀ {a : Nat} {xs : List Nat},
    StrictInc (a :: xs) → ∀ x ∈ xs, a < x
  | _, [], _, _, h => nomatch h
  | a, b :: rest, h, x, hx => by
    cases List.mem_cons.mp hx with
    | inl heq => subst heq; exact h.1
    | inr hmem =>
      have hab : a < b := h.1
      have hlt := strictInc_head_lt_mem h.2 x hmem
      omega

theorem strictInc_nodup : ∀ {xs : List Nat}, StrictInc xs → xs.Nodup
  | [], _ => List.nodup_nil
  | a :: xs, h =>
    List.nodup_cons.mpr ⟨fun hmem => by have := strictInc_head_lt_mem h a hmem; omega,
                         strictInc_nodup (strictInc_tail h)⟩

theorem strictInc_map_pred {xs : List Nat} (h : StrictInc xs) (hpos : ∀ x ∈ xs, 0 < x) :
    StrictInc (xs.map (· - 1)) ∧ (xs.map (· - 1)).map (· + 1) = xs := by
  induction xs with
  | nil => exact ⟨trivial, rfl⟩
  | cons a rest ih =>
    have ha : 0 < a := hpos a (List.mem_cons_self ..)
    have ⟨hsi_r, hmp_r⟩ := ih (strictInc_tail h) (fun x hx => hpos x (List.mem_cons_of_mem a hx))
    refine ⟨?_, ?_⟩
    · cases rest with
      | nil => trivial
      | cons b rest' =>
        simp only [List.map_cons, StrictInc] at hsi_r ⊢
        have hb : 0 < b := hpos b (List.mem_cons_of_mem a (List.mem_cons_self ..))
        exact ⟨by have := h.1; omega, hsi_r⟩
    · simp only [List.map_cons, hmp_r, Nat.sub_add_cancel ha]

/-- **EXACT SLICE SUM OF `indBool U`:**
    For any strictly increasing `U ⊆ {0, ..., k - 1}` of size `j = U.length`:
    `∑_{xs ∈ sliceList k m} indBool U xs = binom (k - j) (m - j)` (when `j ≤ m`, else `0`)! -/
theorem sumList_slice_indBool :
    ∀ (k m : Nat) (U : List Nat), StrictInc U → (∀ x ∈ U, x < k) →
      sumList (sliceList k m) (indBool U) =
      if U.length ≤ m then (binom (k - U.length) (m - U.length) : Int) else 0 := by
  intro k
  induction k with
  | zero =>
    intro m U _ hlt
    have hU : U = [] := by
      cases U with
      | nil => rfl
      | cons x _ => have := hlt x (List.mem_cons_self ..); omega
    subst hU
    cases m with
    | zero => simp [sliceList, sumList, indBool, binom_zero]
    | succ m' => simp [sliceList, sumList, binom]
  | succ r ih =>
    intro m U hsi hlt
    cases U with
    | nil =>
      simp only [List.length_nil, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
      rw [show indBool [] = (fun _ => 1) from rfl, sumList_const, sliceList_length, Int.mul_one]
    | cons a rest =>
      if ha0 : a = 0 then
        subst ha0
        have hpos : ∀ x ∈ rest, 0 < x := fun x hx => strictInc_head_lt_mem hsi x hx
        have ⟨hsi', hmp⟩ := strictInc_map_pred (strictInc_tail hsi) hpos
        let U' := rest.map (· - 1)
        have hU_eq : 0 :: rest = 0 :: U'.map (· + 1) := by dsimp only [U']; rw [hmp]
        have hlt' : ∀ x ∈ U', x < r := by
          intro x hx
          simp only [U', List.mem_map] at hx
          rcases hx with ⟨y, hy, rfl⟩
          have hyr := hlt y (List.mem_cons_of_mem 0 hy)
          have hyp := hpos y hy
          omega
        have hlen' : U'.length = rest.length := List.length_map ..
        rw [hU_eq]
        cases m with
        | zero =>
          simp [sliceList, sumList_map, indBool_zero_cons, sumList_zero]
        | succ m' =>
          simp only [sliceList, sumList_append, sumList_map, indBool_zero_cons, Bool.false_eq_true,
            ↓reduceIte, sumList_zero, Int.zero_add]
          rw [ih m' U' hsi' hlt']
          simp only [List.length_cons, List.length_map, hlen']
          have hle_iff : rest.length + 1 ≤ m' + 1 ↔ rest.length ≤ m' := by omega
          by_cases hlm : rest.length ≤ m'
          · have h1 : rest.length + 1 ≤ m' + 1 := by omega
            simp only [hlm, h1, ↓reduceIte]
            have s1 : r + 1 - (rest.length + 1) = r - rest.length := by omega
            have s2 : m' + 1 - (rest.length + 1) = m' - rest.length := by omega
            rw [s1, s2]
          · have h1 : ¬ (rest.length + 1 ≤ m' + 1) := by omega
            simp [hlm, h1]
      else
        have hpos : ∀ x ∈ (a :: rest), 0 < x := by
          intro x hx
          cases List.mem_cons.mp hx with
          | inl heq => subst heq; omega
          | inr hm => have := strictInc_head_lt_mem hsi x hm; omega
        have ⟨hsi', hmp⟩ := strictInc_map_pred hsi hpos
        let U' := (a :: rest).map (· - 1)
        have hlt' : ∀ x ∈ U', x < r := by
          intro x hx
          simp only [U', List.mem_map] at hx
          rcases hx with ⟨y, hy, rfl⟩
          have hyr := hlt y hy; have hyp := hpos y hy; omega
        have hlen' : U'.length = (a :: rest).length := List.length_map ..
        have hU_eq : a :: rest = U'.map (· + 1) := hmp.symm
        rw [hU_eq]
        cases m with
        | zero =>
          simp only [sliceList, sumList_map, indBool_cons_shift, List.length_map, hlen', List.length_cons]
          rw [ih 0 U' hsi' hlt', hlen']
          simp
        | succ m' =>
          simp only [sliceList, sumList_append, sumList_map, indBool_cons_shift, List.length_map, hlen']
          rw [ih (m' + 1) U' hsi' hlt', ih m' U' hsi' hlt', hlen']
          have hUlen_pos : 1 ≤ (a :: rest).length := by simp
          if h1 : (a :: rest).length ≤ m' then
            have h2 : (a :: rest).length ≤ m' + 1 := by omega
            simp only [h1, h2, ↓reduceIte]
            if hkr : (a :: rest).length ≤ r then
              have hs1 : r + 1 - (a :: rest).length = (r - (a :: rest).length) + 1 := by omega
              have hs2 : m' + 1 - (a :: rest).length = (m' - (a :: rest).length) + 1 := by omega
              rw [hs1, hs2, binom, Int.natCast_add]; omega
            else
              have hlen_gt : r < (a :: rest).length := by omega
              -- Actually `U' ⊆ [0, r)` has `U'.length ≤ r`! Even simpler: since `m' ≥ len`, `m' + 1 > r`,
              -- check `binom (r + 1 - len) (m' + 1 - len)`:
              have hsub0 : r - (a :: rest).length = 0 := by omega
              -- Wait: `r + 1 - len = 0` too if `len = r + 1`!
              -- Wait: `U' ⊆ [0, r)` with `StrictInc U'` ALWAYS has `U'.length ≤ r`!
              -- Let's check directly:
              have hbound_len : ∀ (n : Nat) (L : List Nat), StrictInc L → (∀ x ∈ L, x < n) → L.length ≤ n := by
                intro n
                induction n with
                | zero =>
                  intro L _ hl
                  cases L with | nil => exact Nat.le_refl 0 | cons x _ => have := hl x (List.mem_cons_self ..); omega
                | succ n' ihn =>
                  intro L hL hl
                  cases L with
                  | nil => exact Nat.zero_le _
                  | cons x xs =>
                    if hx0 : x = 0 then
                      subst hx0
                      have hp : ∀ y ∈ xs, 0 < y := fun y hy => strictInc_head_lt_mem hL y hy
                      have ⟨hL', _⟩ := strictInc_map_pred (strictInc_tail hL) hp
                      have hrec := ihn (xs.map (· - 1)) hL' (fun y hy => by
                        simp only [List.mem_map] at hy; rcases hy with ⟨z, hz, rfl⟩
                        have := hl z (List.mem_cons_of_mem 0 hz); have := hp z hz; omega)
                      simp only [List.length_map] at hrec; simp; omega
                    else
                      have hp : ∀ y ∈ (x :: xs), 0 < y := by
                        intro y hy; cases List.mem_cons.mp hy with
                        | inl e => subst e; omega | inr hm => have := strictInc_head_lt_mem hL y hm; omega
                      have ⟨hL', _⟩ := strictInc_map_pred hL hp
                      have hrec := ihn ((x :: xs).map (· - 1)) hL' (fun y hy => by
                        simp only [List.mem_map] at hy; rcases hy with ⟨z, hz, rfl⟩
                        have := hl z hz; have := hp z hz; omega)
                      simp only [List.length_map] at hrec; omega
              have hle_r := hbound_len r U' hsi' hlt'
              rw [hlen'] at hle_r
              omega
          else if h2 : (a :: rest).length ≤ m' + 1 then
            have hsub0 : m' + 1 - (a :: rest).length = 0 := by omega
            rw [ite_eq_left h2, ite_eq_left h2, ite_eq_right h1, Int.add_zero, hsub0, binom_zero, binom_zero]
          else
            rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right h1, Int.add_zero]

/-- Exact Bernoulli expectation of `indBool U` on `{0, 1}^k`: `p^|U| * q^(k - |U|)`. -/
theorem bernExpect_indBool (p q : Int) :
    ∀ (k : Nat) (U : List Nat), StrictInc U → (∀ x ∈ U, x < k) →
      bernExpect k p q (indBool U) = p ^ U.length * q ^ (k - U.length) := by
  intro k
  induction k with
  | zero =>
    intro U _ hlt
    have hU : U = [] := by
      cases U with | nil => rfl | cons x _ => have := hlt x (List.mem_cons_self ..); omega
    subst hU; simp [bernExpect, cubeSum, bernWeight, indBool]
  | succ r ih =>
    intro U hsi hlt
    cases U with
    | nil =>
      rw [show indBool [] = (fun _ => 1) from rfl, bernExpect_const]
      simp [Int.pow_zero]
    | cons a rest =>
      if ha0 : a = 0 then
        subst ha0
        have hpos : ∀ x ∈ rest, 0 < x := fun x hx => strictInc_head_lt_mem hsi x hx
        have ⟨hsi', hmp⟩ := strictInc_map_pred (strictInc_tail hsi) hpos
        let U' := rest.map (· - 1)
        have hU_eq : 0 :: rest = 0 :: U'.map (· + 1) := by dsimp only [U']; rw [hmp]
        have hlt' : ∀ x ∈ U', x < r := by
          intro x hx; simp only [U', List.mem_map] at hx
          rcases hx with ⟨y, hy, rfl⟩
          have := hlt y (List.mem_cons_of_mem 0 hy); have := hpos y hy; omega
        have hlen' : U'.length = rest.length := List.length_map ..
        rw [hU_eq, bernExpect_succ]
        rw [bernExpect_congr (fun xs _ => indBool_zero_cons U' false xs),
            bernExpect_congr (fun xs _ => indBool_zero_cons U' true xs)]
        simp only [Bool.false_eq_true, ↓reduceIte, bernExpect_const, Int.zero_mul, Int.mul_zero, Int.zero_add]
        have hlen2 : (U'.map (· + 1)).length = rest.length := by rw [List.length_map, hlen']
        rw [ih U' hsi' hlt', hlen', List.length_cons, hlen2, Int.pow_succ]
        have hsub : r + 1 - (rest.length + 1) = r - rest.length := by omega
        rw [hsub]; ac_rfl
      else
        have hpos : ∀ x ∈ (a :: rest), 0 < x := by
          intro x hx; cases List.mem_cons.mp hx with
          | inl e => subst e; omega | inr hm => have := strictInc_head_lt_mem hsi x hm; omega
        have ⟨hsi', hmp⟩ := strictInc_map_pred hsi hpos
        let U' := (a :: rest).map (· - 1)
        have hlt' : ∀ x ∈ U', x < r := by
          intro x hx; simp only [U', List.mem_map] at hx
          rcases hx with ⟨y, hy, rfl⟩; have := hlt y hy; have := hpos y hy; omega
        have hlen' : U'.length = (a :: rest).length := List.length_map ..
        have hU_eq : a :: rest = U'.map (· + 1) := hmp.symm
        rw [hU_eq, bernExpect_succ]
        rw [bernExpect_congr (fun xs _ => indBool_cons_shift U' false xs),
            bernExpect_congr (fun xs _ => indBool_cons_shift U' true xs)]
        have hlen2 : (U'.map (· + 1)).length = (a :: rest).length := by rw [List.length_map, hlen']
        rw [ih U' hsi' hlt', hlen', hlen2]
        have hbound_len : ∀ (n : Nat) (L : List Nat), StrictInc L → (∀ x ∈ L, x < n) → L.length ≤ n := by
          intro n
          induction n with
          | zero => intro L _ hl; cases L with | nil => exact Nat.le_refl 0 | cons x _ => have := hl x (List.mem_cons_self ..); omega
          | succ n' ihn =>
            intro L hL hl
            cases L with
            | nil => exact Nat.zero_le _
            | cons x xs =>
              if hx0 : x = 0 then
                subst hx0
                have hp : ∀ y ∈ xs, 0 < y := fun y hy => strictInc_head_lt_mem hL y hy
                have ⟨hL', _⟩ := strictInc_map_pred (strictInc_tail hL) hp
                have hrec := ihn (xs.map (· - 1)) hL' (fun y hy => by
                  simp only [List.mem_map] at hy; rcases hy with ⟨z, hz, rfl⟩
                  have := hl z (List.mem_cons_of_mem 0 hz); have := hp z hz; omega)
                simp only [List.length_map] at hrec; simp; omega
              else
                have hp : ∀ y ∈ (x :: xs), 0 < y := by
                  intro y hy; cases List.mem_cons.mp hy with
                  | inl e => subst e; omega | inr hm => have := strictInc_head_lt_mem hL y hm; omega
                have ⟨hL', _⟩ := strictInc_map_pred hL hp
                have hrec := ihn ((x :: xs).map (· - 1)) hL' (fun y hy => by
                  simp only [List.mem_map] at hy; rcases hy with ⟨z, hz, rfl⟩
                  have := hl z hz; have := hp z hz; omega)
                simp only [List.length_map] at hrec; omega
        have hler := hbound_len r U' hsi' hlt'
        rw [hlen'] at hler
        have hsub : r + 1 - (a :: rest).length = (r - (a :: rest).length) + 1 := by omega
        rw [hsub, Int.pow_succ, ← Int.add_mul]
        have hq : (q - p) + p = q := by omega
        rw [hq]; ac_rfl

/-- Product of `C(k, 0) * C(k, 1) * ... * C(k, t - 1)` for denominator-free slice averaging. -/
def binomProd (k : Nat) : Nat → Int
  | 0 => 1
  | j + 1 => binomProd k j * (binom k j : Int)

theorem binomProd_pos {k : Nat} : ∀ {t : Nat}, t ≤ k + 1 → 0 < binomProd k t
  | 0, _ => by simp [binomProd]
  | j + 1, ht => Int.mul_pos (binomProd_pos (by omega)) (Int.natCast_pos.mpr (binom_pos (by omega)))

/-- Cofactor `∏_{r < t, r ≠ j} C(k, r)`. -/
def binomCofac (k t j : Nat) : Int :=
  match t with
  | 0 => 1
  | r + 1 => binomCofac k r j * (if r = j then 1 else (binom k r : Int))

theorem binomCofac_mul (k : Nat) : ∀ (t j : Nat), j < t →
    binomCofac k t j * (binom k j : Int) = binomProd k t := by
  intro t
  induction t with
  | zero => intro j hj; omega
  | succ r ih =>
    intro j hj
    unfold binomCofac binomProd
    if hjr : r = j then
      subst hjr
      simp only [↓reduceIte, Int.mul_one]
      -- Need `binomCofac k r r = binomProd k r`
      have hge : ∀ n m, n ≤ m → binomCofac k n m = binomProd k n := by
        intro n m hnm
        induction n with
        | zero => rfl
        | succ d ihd =>
          unfold binomCofac binomProd
          have hne : d ≠ m := by omega
          simp only [hne, ↓reduceIte, ihd (by omega)]
      rw [hge r r (Nat.le_refl r)]
    else
      simp only [hjr, ↓reduceIte]
      have hrec := ih j (by omega)
      calc binomCofac k r j * (binom k r : Int) * (binom k j : Int)
          = (binomCofac k r j * (binom k j : Int)) * (binom k r : Int) := by ac_rfl
        _ = binomProd k r * (binom k r : Int) := by rw [hrec]

/-- **HEADLINE LOCALIZING PSD THEOREM ON `{0, 1}^k` (ALL `k > t ≥ 1`, ALL DEGREE-`≤ t - 1` POLYNOMIALS)**:
    For ANY `k > t ≥ 1`, ANY `0 ≤ p ≤ q` (`0 < q`) with `k * p ≤ (k - t) * q`, and ANY
    multilinear polynomial `F(xs) = ∑_{I ∈ L} c_I * indBool I xs` where every `I ∈ L` is strictly
    increasing in `{0, ..., k - 1}` of length `< t`:
      `bernExpect k p q (fun xs => ((k : Int) - 1 - hw xs) * (F xs * F xs)) ≥ 0`! -/
theorem localizing_on_cube_psd {k t : Nat} (ht : 1 ≤ t) (htk : t < k)
    {p q : Int} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : 0 < q)
    (hbound : (k : Int) * p ≤ ((k - t : Nat) : Int) * q)
    (L : List (List Nat)) (c : List Nat → Int)
    (hL : ∀ I ∈ L, StrictInc I ∧ (∀ x ∈ I, x < k) ∧ I.length < t) :
    0 ≤ bernExpect k p q (fun xs =>
      ((k : Int) - 1 - (hammingWeight xs : Int)) *
        (sumList L (fun I => c I * indBool I xs) * sumList L (fun I => c I * indBool I xs))) := by
  let F : List Bool → Int := fun xs => sumList L (fun I => c I * indBool I xs)
  let M : Int := binomProd k t
  have hM_pos : 0 < M := binomProd_pos (by omega)
  -- Define `A j = ∑_{I ∈ L, |I| = j} c I` and `b j = binomCofac k t j * A j`.
  let A (j : Nat) : Int := sumList L (fun I => if I.length = j then c I else 0)
  let b (j : Nat) : Int := binomCofac k t j * A j
  -- Define the symmetric polynomial `P xs = ∑_{j < t} b j * elemSym j xs` (depends only on `hw xs`!).
  let P (xs : List Bool) : Int := sumRange t (fun j => b j * elemSym j xs)
  -- Step 1: On EVERY Hamming slice `m ≤ k`, `∑_{xs ∈ sliceList k m} (M * F xs) = C(k, m) * P_val m`!
  let Pval (m : Nat) : Int := sumRange t (fun j => b j * (binom m j : Int))
  have hP_eq_Pval : ∀ m, ∀ xs ∈ sliceList k m, P xs = Pval m := by
    intro m xs hxs
    have ⟨_, hwm⟩ := sliceList_mem_spec hxs
    dsimp only [P, Pval]
    apply sumRange_congr; intro j _
    rw [elemSym_eq_binom, hwm]
  have hslice_sum : ∀ m, m ≤ k →
      sumList (sliceList k m) (fun xs => M * F xs) = (binom k m : Int) * Pval m := by
    intro m hmk
    rw [sumList_mul_left]
    dsimp only [F]
    rw [sumList_swap]
    have hinner : sumList L (fun I => sumList (sliceList k m) (fun xs => c I * indBool I xs)) =
        sumRange t (fun j => A j * (if j ≤ m then (binom (k - j) (m - j) : Int) else 0)) := by
      have h1 : sumList L (fun I => sumList (sliceList k m) (fun xs => c I * indBool I xs)) =
          sumList L (fun I => sumRange t (fun j =>
            if I.length = j then c I * (if j ≤ m then (binom (k - j) (m - j) : Int) else 0) else 0)) := by
        apply sumList_congr; intro I hI
        have ⟨hsi, hlt, hlen⟩ := hL I hI
        rw [sumList_mul_left, sumList_slice_indBool k m I hsi hlt]
        symm
        have hs := sumRange_single (n := t) (i0 := I.length) hlen
          (fun j => c I * (if j ≤ m then (binom (k - j) (m - j) : Int) else 0))
        have hcon : sumRange t (fun j => if I.length = j then
              c I * (if j ≤ m then (binom (k - j) (m - j) : Int) else 0) else 0) =
            sumRange t (fun j => if j = I.length then
              c I * (if j ≤ m then (binom (k - j) (m - j) : Int) else 0) else 0) :=
          sumRange_congr (fun j _ => by by_cases h : j = I.length <;> simp [h, Ne.symm])
        rw [hcon, hs]
      rw [h1]
      -- Swap `sumList L` and `sumRange t`
      have hswap : ∀ n (g : List Nat → Nat → Int),
          sumList L (fun I => sumRange n (fun j => g I j)) =
          sumRange n (fun j => sumList L (fun I => g I j)) := by
        intro n g
        induction n with
        | zero => simp [sumRange, sumList_zero]
        | succ d ihd => simp only [sumRange, sumList_add, ihd]
      rw [hswap]
      apply sumRange_congr; intro j _
      dsimp only [A]
      rw [← sumList_mul_right]
      apply sumList_congr; intro I _
      split <;> simp
    rw [hinner, ← sumRange_mul_left]
    dsimp only [Pval]
    rw [← sumRange_mul_left]
    apply sumRange_congr; intro j hj
    dsimp only [M, b]
    rw [← binomCofac_mul k t j hj]
    if hjm : j ≤ m then
      simp only [hjm, ↓reduceIte]
      have hbm : (binom k j : Int) * (binom (k - j) (m - j) : Int) =
          (binom k m : Int) * (binom m j : Int) := by
        exact_mod_cast binom_mul_binom k m j hjm hmk
      calc binomCofac k t j * (binom k j : Int) * (A j * (binom (k - j) (m - j) : Int))
          = binomCofac k t j * A j * ((binom k j : Int) * (binom (k - j) (m - j) : Int)) := by ac_rfl
        _ = binomCofac k t j * A j * ((binom k m : Int) * (binom m j : Int)) := by rw [hbm]
        _ = (binom k m : Int) * (binomCofac k t j * A j * (binom m j : Int)) := by ac_rfl
    else
      have hbm0 : binom m j = 0 := binom_eq_zero_of_lt (by omega)
      simp [hjm, hbm0]
  -- Step 2: Slice Cauchy-Schwarz shows `M^2 * bernExpect(g * F^2) ≥ bernExpect(g * P^2)`!
  have hcs_cube :
      bernExpect k p q (fun xs => ((k : Int) - 1 - (hammingWeight xs : Int)) * (P xs * P xs)) ≤
      (M * M) * bernExpect k p q (fun xs => ((k : Int) - 1 - (hammingWeight xs : Int)) * (F xs * F xs)) := by
    rw [← bernExpect_mul_left]
    unfold bernExpect
    rw [cubeSum_eq_sumRange_slices, cubeSum_eq_sumRange_slices]
    apply sumRange_le; intro m hm
    have hmk : m ≤ k := by omega
    have hwt : ∀ xs ∈ sliceList k m,
        bernWeight p q xs * (((k : Int) - 1 - (hammingWeight xs : Int)) * (P xs * P xs)) =
        p ^ m * (q - p) ^ (k - m) * ((k : Int) - 1 - (m : Int)) * (Pval m * Pval m) := by
      intro xs hxs
      have ⟨hl, hwm⟩ := sliceList_mem_spec hxs
      rw [bernWeight_eq_pow, hl, hwm, hP_eq_Pval m xs hxs]; ac_rfl
    have hwtF : ∀ xs ∈ sliceList k m,
        bernWeight p q xs * ((M * M) * (((k : Int) - 1 - (hammingWeight xs : Int)) * (F xs * F xs))) =
        p ^ m * (q - p) ^ (k - m) * ((k : Int) - 1 - (m : Int)) * ((M * F xs) * (M * F xs)) := by
      intro xs hxs
      have ⟨hl, hwm⟩ := sliceList_mem_spec hxs
      rw [bernWeight_eq_pow, hl, hwm]; ac_rfl
    rw [sumList_congr hwt, sumList_congr hwtF, sumList_const, sliceList_length, sumList_mul_left]
    have hcs := sumList_cauchy_schwarz (sliceList k m) (fun xs => M * F xs)
    rw [sliceList_length, hslice_sum m hmk] at hcs
    have hbm_pos : (0 : Int) < (binom k m : Int) := Int.natCast_pos.mpr (binom_pos hmk)
    have hcs_div : (binom k m : Int) * (Pval m * Pval m) ≤
        sumList (sliceList k m) (fun xs => (M * F xs) * (M * F xs)) := by
      have h1 : (binom k m : Int) * ((binom k m : Int) * (Pval m * Pval m)) ≤
          (binom k m : Int) * sumList (sliceList k m) (fun xs => (M * F xs) * (M * F xs)) := by
        have hre : (binom k m : Int) * ((binom k m : Int) * (Pval m * Pval m)) =
            ((binom k m : Int) * Pval m) * ((binom k m : Int) * Pval m) := by ac_rfl
        rw [hre]; exact hcs
      exact Int.le_of_mul_le_mul_left h1 hbm_pos
    have hpow_nn : 0 ≤ p ^ m * (q - p) ^ (k - m) :=
      Int.mul_nonneg (pow_nonneg hp m) (pow_nonneg (by omega) (k - m))
    if hmk1 : m < k then
      have hfac_nn : 0 ≤ p ^ m * (q - p) ^ (k - m) * ((k : Int) - 1 - (m : Int)) :=
        Int.mul_nonneg hpow_nn (by omega)
      have hmul := Int.mul_le_mul_of_nonneg_left hcs_div hfac_nn
      calc (binom k m : Int) * (p ^ m * (q - p) ^ (k - m) * ((k : Int) - 1 - (m : Int)) * (Pval m * Pval m))
          = p ^ m * (q - p) ^ (k - m) * ((k : Int) - 1 - (m : Int)) * ((binom k m : Int) * (Pval m * Pval m)) := by ac_rfl
        _ ≤ p ^ m * (q - p) ^ (k - m) * ((k : Int) - 1 - (m : Int)) *
              sumList (sliceList k m) (fun xs => (M * F xs) * (M * F xs)) := hmul
    else
      -- `m = k`: `sliceList k k` has length `1` (`C(k, k) = 1`), so Cauchy-Schwarz is EXACT EQUALITY!
      have hmeq : m = k := by omega
      rw [hmeq]
      have hlen1 : (sliceList k k).length = 1 := by rw [sliceList_length, binom_self]
      cases hsk : sliceList k k with
      | nil => simp [hsk] at hlen1
      | cons x0 rest0 =>
        have hrnil : rest0 = [] := by
          simp [hsk] at hlen1; exact hlen1
        subst hrnil
        have hsum_eq := hslice_sum k (Nat.le_refl k)
        rw [hsk, binom_self] at hsum_eq
        simp only [sumList, Int.add_zero, Int.ofNat_one, Int.one_mul] at hsum_eq ⊢
        rw [hsum_eq, binom_self]
        simp only [Int.ofNat_one, Int.one_mul]
        exact Int.le_refl _
  -- Step 3: Scale `P xs` by `q^(t - 1)` and expand in the integer Krawtchouk basis `K_0 .. K_{t - 1}`!
  let u (r : Nat) : Int :=
    sumRange t (fun j => if r ≤ j then
      b j * q ^ (t - 1 - j) * (binom (k - r) (j - r) : Int) * p ^ (j - r) else 0)
  have hP_kraw : ∀ xs : List Bool, xs.length = k →
      q ^ (t - 1) * P xs = sumRange t (fun r => u r * kraw p q r xs) := by
    intro xs hlen
    dsimp only [P]
    rw [← sumRange_mul_left]
    have h1 : sumRange t (fun j => q ^ (t - 1) * (b j * elemSym j xs)) =
        sumRange t (fun j => sumRange t (fun r => if r ≤ j then
          b j * q ^ (t - 1 - j) * (binom (k - r) (j - r) : Int) * p ^ (j - r) * kraw p q r xs else 0)) := by
      apply sumRange_congr; intro j hj
      have hpow : q ^ (t - 1) * (b j * elemSym j xs) = (b j * q ^ (t - 1 - j)) * (q ^ j * elemSym j xs) := by
        have hsum_e : (t - 1 - j) + j = t - 1 := by omega
        calc q ^ (t - 1) * (b j * elemSym j xs)
            = q ^ ((t - 1 - j) + j) * (b j * elemSym j xs) := by rw [hsum_e]
          _ = (q ^ (t - 1 - j) * q ^ j) * (b j * elemSym j xs) := by rw [Int.pow_add]
          _ = (b j * q ^ (t - 1 - j)) * (q ^ j * elemSym j xs) := by ac_rfl
      rw [hpow, pow_mul_elemSym_eq_kraw p q xs j, hlen, ← sumRange_mul_left]
      -- Pad `sumRange (j + 1)` to `sumRange t` with zeros for `r > j`
      have hpad : ∀ (n : Nat) (f : Nat → Int), j + 1 ≤ n →
          sumRange (j + 1) f = sumRange n (fun r => if r ≤ j then f r else 0) := by
        intro n f hjn
        induction n with
        | zero => omega
        | succ d ihd =>
          if hdj : j + 1 = d + 1 then
            have hd_eq : d = j := by omega
            subst hd_eq
            exact sumRange_congr (fun r hr => (ite_eq_left (by omega)).symm)
          else
            rw [sumRange_succ d, ← ihd (by omega)]
            have hnot : ¬ (d ≤ j) := by omega
            simp [hnot]
      rw [hpad t _ (by omega)]
      apply sumRange_congr; intro r _
      split
      · ac_rfl
      · rfl
    rw [h1, sumRange_swap]
    apply sumRange_congr; intro r _
    dsimp only [u]
    rw [← sumRange_mul_right]
    apply sumRange_congr; intro j _
    split
    · rfl
    · simp
  -- Step 4: Multiply `bernExpect(g * P^2)` by `q * (q^(t-1))^2 > 0` and apply `krawtchouk_jacobi_pos`!
  have hQ_nonneg : 0 ≤ q * (q ^ (t - 1) * q ^ (t - 1)) *
      bernExpect k p q (fun xs => ((k : Int) - 1 - (hammingWeight xs : Int)) * (P xs * P xs)) := by
    rw [← bernExpect_mul_left]
    have hre : bernExpect k p q (fun xs => q * (q ^ (t - 1) * q ^ (t - 1)) *
          (((k : Int) - 1 - (hammingWeight xs : Int)) * (P xs * P xs))) =
        bernExpect k p q (fun xs =>
          q * ((k : Int) - 1 - (hammingWeight xs : Int)) *
            (sumRange t (fun i => u i * kraw p q i xs) * sumRange t (fun j => u j * kraw p q j xs))) := by
      apply bernExpect_congr; intro xs hlen
      rw [← hP_kraw xs hlen]; ac_rfl
    rw [hre, bernExpect_kraw_localizing_eq_jacobi k t ht p q u]
    exact Int.mul_nonneg (pow_nonneg (by omega) k) (krawtchouk_jacobi_pos ht htk hp hpq hq hbound u)
  have hpos_scale : 0 < q * (q ^ (t - 1) * q ^ (t - 1)) :=
    Int.mul_pos hq (Int.mul_pos (pow_pos hq (t - 1)) (pow_pos hq (t - 1)))
  have hP_nonneg : 0 ≤ bernExpect k p q (fun xs => ((k : Int) - 1 - (hammingWeight xs : Int)) * (P xs * P xs)) := by
    have h0 : q * (q ^ (t - 1) * q ^ (t - 1)) * 0 ≤
        q * (q ^ (t - 1) * q ^ (t - 1)) *
          bernExpect k p q (fun xs => ((k : Int) - 1 - (hammingWeight xs : Int)) * (P xs * P xs)) := by
      rw [Int.mul_zero]; exact hQ_nonneg
    exact Int.le_of_mul_le_mul_left h0 hpos_scale
  have hM2_pos : 0 < M * M := Int.mul_pos hM_pos hM_pos
  have hF_scaled : (M * M) * 0 ≤ (M * M) *
      bernExpect k p q (fun xs => ((k : Int) - 1 - (hammingWeight xs : Int)) * (F xs * F xs)) := by
    rw [Int.mul_zero]; omega
  exact Int.le_of_mul_le_mul_left hF_scaled hM2_pos

/-! ## Section 4. Sorted Subsets, Exact Order-`t` Bernoulli Moment PSD, and All-`N` Localizing Lasserre Model -/

/-- Shared helper: `Nodup` subset cardinality bound `|A| ≤ |B|`. -/
theorem nodup_length_le_of_subset : ∀ {A B : List Nat},
    A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, B, hndA, hsub => by
    have hc := List.nodup_cons.mp hndA
    have haB : a ∈ B := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ as, x ∈ B.erase a := by
      intro x hx
      have hne : x ≠ a := fun e => hc.1 (by rw [← e]; exact hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hr := nodup_length_le_of_subset hc.2 hsub'
    have hpos : 0 < B.length := List.length_pos_of_mem haB
    rw [List.length_erase_of_mem haB] at hr
    simp only [List.length_cons]; omega

/-- Shared helper: two `StrictInc` lists with `A ⊆ B` and `|B| ≤ |A|` are identical. -/
theorem strictInc_eq_of_subset_le : ∀ {A B : List Nat},
    StrictInc A → StrictInc B → (∀ x ∈ A, x ∈ B) → B.length ≤ A.length → B = A
  | [], B, _, _, _, hle => by
    have h0 : B.length = 0 := by simp only [List.length_nil] at hle; omega
    exact List.eq_nil_of_length_eq_zero h0
  | a :: _, [], _, _, hsubB, _ => nomatch (hsubB a (List.mem_cons_self ..))
  | a :: as, b :: bs, hA, hB, hsubB, hlenB => by
    have haB := hsubB a (List.mem_cons_self ..)
    have hba : b ≤ a := by
      cases List.mem_cons.mp haB with
      | inl e => omega
      | inr hm => have := strictInc_head_lt_mem hB a hm; omega
    if hlt : b < a then
      have hsub_bs : ∀ x ∈ (a :: as), x ∈ bs := by
        intro x hx
        cases List.mem_cons.mp (hsubB x hx) with
        | inl e =>
          subst e
          cases List.mem_cons.mp hx with
          | inl e2 => omega
          | inr hm => have := strictInc_head_lt_mem hA x hm; omega
        | inr hm => exact hm
      have hcard := nodup_length_le_of_subset (strictInc_nodup hA) hsub_bs
      simp only [List.length_cons] at hlenB hcard; omega
    else
      have heq_ab : b = a := by omega
      subst heq_ab
      congr 1
      apply strictInc_eq_of_subset_le (strictInc_tail hA) (strictInc_tail hB)
      · intro x hx
        cases List.mem_cons.mp (hsubB x (List.mem_cons_of_mem b hx)) with
        | inl e => subst e; have := strictInc_head_lt_mem hA x hx; omega
        | inr hm => exact hm
      · simp only [List.length_cons] at hlenB; omega

/-- Shared helper: injective `map` preserves `Nodup`. -/
theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {L : List α}, L.Nodup → (L.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: as, h => by
    have hc := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨?_, nodup_map_of_inj hinj hc.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, heq⟩
    have hya : y = a := hinj y a heq
    subst hya; exact hc.1 hy

/-- Shared helper: `map` injective on elements of `L` preserves `Nodup`. -/
theorem nodup_map_on {α β : Type} {f : α → β} :
    ∀ {L : List α}, (∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) → L.Nodup → (L.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: as, hinj, h => by
    have hc := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨?_, nodup_map_on (fun x hx y hy =>
      hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)) hc.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, heq⟩
    have hya : y = a := hinj y (List.mem_cons_of_mem a hy) a (List.mem_cons_self ..) heq
    subst hya; exact hc.1 hy

/-- Shared helper: position of `x` in a list `L` (`< L.length` when `x ∈ L`). -/
def idxIn : List Nat → Nat → Nat
  | [], _ => 0
  | y :: ys, x => if x = y then 0 else 1 + idxIn ys x

/-- Sorted union of two strictly increasing lists. -/
def setUnion : List Nat → List Nat → List Nat
  | [], B => B
  | a :: as, [] => a :: as
  | a :: as, b :: bs =>
      if a < b then a :: setUnion as (b :: bs)
      else if b < a then b :: setUnion (a :: as) bs
      else a :: setUnion as bs

/-- Sorted intersection of two strictly increasing lists. -/
def setInter : List Nat → List Nat → List Nat
  | [], _ => []
  | _ :: _, [] => []
  | a :: as, b :: bs =>
      if a < b then setInter as (b :: bs)
      else if b < a then setInter (a :: as) bs
      else a :: setInter as bs

/-- Check whether sorted list `A` is a subset of sorted list `B`. -/
def isSubList : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
      if a < b then false
      else if b < a then isSubList (a :: as) bs
      else isSubList as bs

/-- All strictly increasing sublists of `L` (exact power set `2^L`). -/
def sublists : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => sublists xs ++ (sublists xs).map (x :: ·)

/-- All strictly increasing subsets of `L` of size `≤ t`. -/
def subsetsOfUpTo (L : List Nat) (t : Nat) : List (List Nat) :=
  (sublists L).filter (fun S => S.length ≤ t)

/-- Canonical row index set `R_t(N)` = all strictly increasing subsets of `{0, ..., N - 1}` of size `≤ t`. -/
def rowsUpTo (N t : Nat) : List (List Nat) :=
  subsetsOfUpTo (List.range N) t

theorem setUnion_nil_left (B : List Nat) : setUnion [] B = B := by simp [setUnion]
theorem setUnion_nil_right (A : List Nat) : setUnion A [] = A := by cases A <;> simp [setUnion]

theorem mem_setUnion : ∀ {A B : List Nat} {x : Nat},
    StrictInc A → StrictInc B → (x ∈ setUnion A B ↔ x ∈ A ∨ x ∈ B)
  | [], B, x, _, _ => by simp [setUnion]
  | a :: as, [], x, _, _ => by simp [setUnion]
  | a :: as, b :: bs, x, hA, hB => by
    unfold setUnion
    if hab : a < b then
      rw [ite_eq_left hab, List.mem_cons, mem_setUnion (strictInc_tail hA) hB]
      simp only [List.mem_cons]; grind
    else if hba : b < a then
      rw [ite_eq_right hab, ite_eq_left hba, List.mem_cons, mem_setUnion hA (strictInc_tail hB)]
      simp only [List.mem_cons]; grind
    else
      have heq : a = b := by omega
      subst heq
      rw [ite_eq_right hab, ite_eq_right hba, List.mem_cons, mem_setUnion (strictInc_tail hA) (strictInc_tail hB)]
      simp only [List.mem_cons]; grind

theorem strictInc_setUnion : ∀ {A B : List Nat},
    StrictInc A → StrictInc B → StrictInc (setUnion A B)
  | [], B, _, hB => by simp [setUnion, hB]
  | a :: as, [], hA, _ => by simp [setUnion, hA]
  | a :: as, b :: bs, hA, hB => by
    have hcons : ∀ {x : Nat} {L : List Nat}, StrictInc L → (∀ y ∈ L, x < y) → StrictInc (x :: L) := by
      intro x L hL hlt
      cases L with
      | nil => trivial
      | cons y ys => exact ⟨hlt y (List.mem_cons_self ..), hL⟩
    unfold setUnion
    if hab : a < b then
      rw [ite_eq_left hab]
      refine hcons (strictInc_setUnion (strictInc_tail hA) hB) (fun y hy => ?_)
      rcases (mem_setUnion (strictInc_tail hA) hB).mp hy with h1 | h2
      · exact strictInc_head_lt_mem hA y h1
      · cases List.mem_cons.mp h2 with
        | inl e => subst e; exact hab
        | inr hm => have := strictInc_head_lt_mem hB y hm; omega
    else if hba : b < a then
      rw [ite_eq_right hab, ite_eq_left hba]
      refine hcons (strictInc_setUnion hA (strictInc_tail hB)) (fun y hy => ?_)
      rcases (mem_setUnion hA (strictInc_tail hB)).mp hy with h1 | h2
      · cases List.mem_cons.mp h1 with
        | inl e => subst e; exact hba
        | inr hm => have := strictInc_head_lt_mem hA y hm; omega
      · exact strictInc_head_lt_mem hB y h2
    else
      have heq : a = b := by omega
      subst heq
      rw [ite_eq_right hab, ite_eq_right hba]
      refine hcons (strictInc_setUnion (strictInc_tail hA) (strictInc_tail hB)) (fun y hy => ?_)
      rcases (mem_setUnion (strictInc_tail hA) (strictInc_tail hB)).mp hy with h1 | h2
      · exact strictInc_head_lt_mem hA y h1
      · exact strictInc_head_lt_mem hB y h2

theorem mem_setInter : ∀ {A B : List Nat} {x : Nat},
    StrictInc A → StrictInc B → (x ∈ setInter A B ↔ x ∈ A ∧ x ∈ B)
  | [], _, _, _, _ => by simp [setInter]
  | _ :: _, [], _, _, _ => by simp [setInter]
  | a :: as, b :: bs, x, hA, hB => by
    unfold setInter
    if hab : a < b then
      rw [ite_eq_left hab, mem_setInter (strictInc_tail hA) hB]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨List.mem_cons_of_mem a h1, h2⟩
      · rintro ⟨h1, h2⟩
        cases List.mem_cons.mp h1 with
        | inl e =>
          subst e
          cases List.mem_cons.mp h2 with
          | inl e2 => omega
          | inr hm => have := strictInc_head_lt_mem hB x hm; omega
        | inr hm => exact ⟨hm, h2⟩
    else if hba : b < a then
      rw [ite_eq_right hab, ite_eq_left hba, mem_setInter hA (strictInc_tail hB)]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, List.mem_cons_of_mem b h2⟩
      · rintro ⟨h1, h2⟩
        cases List.mem_cons.mp h2 with
        | inl e =>
          subst e
          cases List.mem_cons.mp h1 with
          | inl e1 => omega
          | inr hm => have := strictInc_head_lt_mem hA x hm; omega
        | inr hm => exact ⟨h1, hm⟩
    else
      have heq : a = b := by omega
      subst heq
      rw [ite_eq_right hab, ite_eq_right hba, List.mem_cons, mem_setInter (strictInc_tail hA) (strictInc_tail hB)]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨List.mem_cons_self .., List.mem_cons_self ..⟩
        · exact ⟨List.mem_cons_of_mem a h1, List.mem_cons_of_mem a h2⟩
      · rintro ⟨h1, h2⟩
        cases List.mem_cons.mp h1 with
        | inl e => exact Or.inl e
        | inr hm1 =>
          cases List.mem_cons.mp h2 with
          | inl e => exact Or.inl e
          | inr hm2 => exact Or.inr ⟨hm1, hm2⟩

theorem strictInc_setInter : ∀ {A B : List Nat},
    StrictInc A → StrictInc B → StrictInc (setInter A B)
  | [], _, _, _ => by simp [setInter, StrictInc]
  | _ :: _, [], _, _ => by simp [setInter, StrictInc]
  | a :: as, b :: bs, hA, hB => by
    unfold setInter
    if hab : a < b then
      rw [ite_eq_left hab]; exact strictInc_setInter (strictInc_tail hA) hB
    else if hba : b < a then
      rw [ite_eq_right hab, ite_eq_left hba]; exact strictInc_setInter hA (strictInc_tail hB)
    else
      have heq : a = b := by omega
      subst heq
      rw [ite_eq_right hab, ite_eq_right hba]
      have hsi := strictInc_setInter (strictInc_tail hA) (strictInc_tail hB)
      cases hI : setInter as bs with
      | nil => trivial
      | cons y ys =>
        rw [hI] at hsi
        have hy : y ∈ setInter as bs := by rw [hI]; exact List.mem_cons_self ..
        have hyA := ((mem_setInter (strictInc_tail hA) (strictInc_tail hB)).mp hy).1
        exact ⟨strictInc_head_lt_mem hA y hyA, hsi⟩

/-- Exact cardinality law: `|A ∪ B| + |A ∩ B| = |A| + |B|` for sorted lists. -/
theorem length_setUnion_add_setInter : ∀ (A B : List Nat),
    (setUnion A B).length + (setInter A B).length = A.length + B.length
  | [], B => by simp [setUnion, setInter]
  | a :: as, [] => by simp [setUnion, setInter]
  | a :: as, b :: bs => by
    unfold setUnion setInter
    if hab : a < b then
      rw [ite_eq_left hab, ite_eq_left hab, List.length_cons]
      have ih := length_setUnion_add_setInter as (b :: bs)
      simp only [List.length_cons] at ih ⊢; omega
    else if hba : b < a then
      rw [ite_eq_right hab, ite_eq_left hba, ite_eq_right hab, ite_eq_left hba, List.length_cons]
      have ih := length_setUnion_add_setInter (a :: as) bs
      simp only [List.length_cons] at ih ⊢; omega
    else
      rw [ite_eq_right hab, ite_eq_right hba, ite_eq_right hab, ite_eq_right hba, List.length_cons, List.length_cons]
      have ih := length_setUnion_add_setInter as bs
      simp only [List.length_cons] at ih ⊢; omega

theorem length_setInter_le_left : ∀ (A B : List Nat), (setInter A B).length ≤ A.length
  | [], _ => by simp [setInter]
  | _ :: _, [] => by simp [setInter]
  | a :: as, b :: bs => by
    unfold setInter
    if hab : a < b then
      rw [ite_eq_left hab]; have := length_setInter_le_left as (b :: bs); simp; omega
    else if hba : b < a then
      rw [ite_eq_right hab, ite_eq_left hba]; exact length_setInter_le_left (a :: as) bs
    else
      rw [ite_eq_right hab, ite_eq_right hba, List.length_cons, List.length_cons]
      have := length_setInter_le_left as bs; omega

theorem length_setInter_le_right : ∀ (A B : List Nat), (setInter A B).length ≤ B.length
  | [], _ => by simp [setInter]
  | _ :: _, [] => by simp [setInter]
  | a :: as, b :: bs => by
    unfold setInter
    if hab : a < b then
      rw [ite_eq_left hab]; exact length_setInter_le_right as (b :: bs)
    else if hba : b < a then
      rw [ite_eq_right hab, ite_eq_left hba]; have := length_setInter_le_right (a :: as) bs; simp; omega
    else
      rw [ite_eq_right hab, ite_eq_right hba, List.length_cons, List.length_cons]
      have := length_setInter_le_right as bs; omega

theorem isSubList_iff : ∀ {A B : List Nat},
    StrictInc A → StrictInc B → (isSubList A B = true ↔ ∀ x ∈ A, x ∈ B)
  | [], _, _, _ => by simp [isSubList]
  | a :: as, [], _, _ => by
    simp only [isSubList]
    constructor
    · intro h; cases h
    · intro hall; exact nomatch (hall a (List.mem_cons_self ..))
  | a :: as, b :: bs, hA, hB => by
    unfold isSubList
    if hab : a < b then
      rw [ite_eq_left hab]
      constructor
      · intro h; cases h
      · intro hall
        have ha := hall a (List.mem_cons_self ..)
        cases List.mem_cons.mp ha with
        | inl e => omega
        | inr hm => have := strictInc_head_lt_mem hB a hm; omega
    else if hba : b < a then
      rw [ite_eq_right hab, ite_eq_left hba, isSubList_iff hA (strictInc_tail hB)]
      constructor
      · intro h x hx; exact List.mem_cons_of_mem b (h x hx)
      · intro hall x hx
        cases List.mem_cons.mp (hall x hx) with
        | inl e =>
          subst e
          cases List.mem_cons.mp hx with
          | inl e2 => omega
          | inr hm => have := strictInc_head_lt_mem hA x hm; omega
        | inr hm => exact hm
    else
      have heq : a = b := by omega
      subst heq
      rw [ite_eq_right hab, ite_eq_right hba, isSubList_iff (strictInc_tail hA) (strictInc_tail hB)]
      constructor
      · intro h x hx
        cases List.mem_cons.mp hx with
        | inl e => subst e; exact List.mem_cons_self ..
        | inr hm => exact List.mem_cons_of_mem a (h x hm)
      · intro hall x hx
        have hxB := hall x (List.mem_cons_of_mem a hx)
        cases List.mem_cons.mp hxB with
        | inl e =>
          subst e; have := strictInc_head_lt_mem hA x hx; omega
        | inr hm => exact hm

theorem mem_sublists_iff : ∀ {L S : List Nat},
    StrictInc L → (S ∈ sublists L ↔ StrictInc S ∧ ∀ x ∈ S, x ∈ L)
  | [], S, _ => by
    simp only [sublists, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨trivial, fun _ h => nomatch h⟩
    · rintro ⟨_, hsub⟩
      cases S with | nil => rfl | cons x _ => exact nomatch (hsub x (List.mem_cons_self ..))
  | a :: xs, S, hL => by
    simp only [sublists, List.mem_append, List.mem_map]
    rw [mem_sublists_iff (strictInc_tail hL)]
    constructor
    · rintro (⟨hS, hsub⟩ | ⟨T, hT, rfl⟩)
      · exact ⟨hS, fun x hx => List.mem_cons_of_mem a (hsub x hx)⟩
      · have ⟨hTsi, hTsub⟩ := (mem_sublists_iff (strictInc_tail hL)).mp hT
        have hcons : StrictInc (a :: T) := by
          cases T with
          | nil => trivial
          | cons y ys =>
            exact ⟨strictInc_head_lt_mem hL y (hTsub y (List.mem_cons_self ..)), hTsi⟩
        exact ⟨hcons, fun x hx => by
          cases List.mem_cons.mp hx with
          | inl e => subst e; exact List.mem_cons_self ..
          | inr hm => exact List.mem_cons_of_mem a (hTsub x hm)⟩
    · rintro ⟨hS, hsub⟩
      cases S with
      | nil => exact Or.inl ⟨trivial, fun _ h => nomatch h⟩
      | cons y ys =>
        have hy := hsub y (List.mem_cons_self ..)
        cases List.mem_cons.mp hy with
        | inl e =>
          subst e
          right
          refine ⟨ys, (mem_sublists_iff (strictInc_tail hL)).mpr ⟨strictInc_tail hS, ?_⟩, rfl⟩
          intro z hz
          have hzL := hsub z (List.mem_cons_of_mem y hz)
          cases List.mem_cons.mp hzL with
          | inl ez => subst ez; have := strictInc_head_lt_mem hS z hz; omega
          | inr hm => exact hm
        | inr hm =>
          left
          refine ⟨hS, fun z hz => ?_⟩
          have hzL := hsub z hz
          cases List.mem_cons.mp hzL with
          | inl ez =>
            subst ez
            cases List.mem_cons.mp hz with
            | inl e2 => subst e2; have := strictInc_head_lt_mem hL z hm; omega
            | inr hm2 =>
              have h1 := strictInc_head_lt_mem hL y hm
              have h2 := strictInc_head_lt_mem hS z hm2
              omega
          | inr hmz => exact hmz

theorem sublists_nodup : ∀ {L : List Nat}, StrictInc L → (sublists L).Nodup
  | [], _ => by simp [sublists]
  | a :: xs, hL => by
    simp only [sublists]
    have hnd := sublists_nodup (strictInc_tail hL)
    have hmap : ((sublists xs).map (a :: ·)).Nodup :=
      nodup_map_of_inj (fun _ _ h => (List.cons.inj h).2) hnd
    refine List.nodup_append.mpr ⟨hnd, hmap, ?_⟩
    intro S hS T hT
    simp only [List.mem_map] at hT
    rcases hT with ⟨U, _, rfl⟩
    intro heq
    subst heq
    have ⟨_, hsub⟩ := (mem_sublists_iff (strictInc_tail hL)).mp hS
    have ha := hsub a (List.mem_cons_self ..)
    have := strictInc_head_lt_mem hL a ha
    omega

theorem strictInc_range (N : Nat) : StrictInc (List.range N) := by
  have hgen : ∀ (m a : Nat), StrictInc (List.range' a m) := by
    intro m
    induction m with
    | zero => intro _; trivial
    | succ r ih =>
      intro a
      cases r with
      | zero => trivial
      | succ r' => exact ⟨by omega, ih (a + 1)⟩
  rw [List.range_eq_range']
  exact hgen N 0

theorem mem_rowsUpTo_iff {N t : Nat} {S : List Nat} :
    S ∈ rowsUpTo N t ↔ StrictInc S ∧ (∀ x ∈ S, x < N) ∧ S.length ≤ t := by
  unfold rowsUpTo subsetsOfUpTo
  simp only [List.mem_filter, decide_eq_true_eq, mem_sublists_iff (strictInc_range N), List.mem_range]
  grind

theorem rowsUpTo_nodup (N t : Nat) : (rowsUpTo N t).Nodup :=
  List.Nodup.sublist List.filter_sublist (sublists_nodup (strictInc_range N))

theorem sublists_length_le : ∀ {L T : List Nat}, T ∈ sublists L → T.length ≤ L.length
  | [], T, hT => by simp [sublists] at hT; subst hT; exact Nat.le_refl 0
  | _ :: r, T, hT => by
    simp only [sublists, List.mem_append, List.mem_map] at hT
    rcases hT with h | ⟨U, hU, rfl⟩
    · have := sublists_length_le h; simp only [List.length_cons]; omega
    · have := sublists_length_le hU; simp only [List.length_cons]; omega

/-- **EXACT SUBLIST BINOMIAL IDENTITY**:
    For ANY list `A` and integers `x, y`:
    `∑_{T ∈ sublists A} x^|T| * y^(|A| - |T|) = (x + y)^|A|`! -/
theorem sumList_sublists_binom (x y : Int) :
    ∀ A : List Nat,
      sumList (sublists A) (fun T => x ^ T.length * y ^ (A.length - T.length)) = (x + y) ^ A.length := by
  intro A
  induction A with
  | nil => simp [sublists, sumList]
  | cons a rest ih =>
    simp only [sublists, sumList_append, sumList_map, List.length_cons, Int.pow_succ]
    have h1 : sumList (sublists rest) (fun T => x ^ T.length * y ^ (rest.length + 1 - T.length)) =
        y * sumList (sublists rest) (fun T => x ^ T.length * y ^ (rest.length - T.length)) := by
      rw [← sumList_mul_left]
      apply sumList_congr; intro T hT
      have hTlen : T.length ≤ rest.length := sublists_length_le hT
      have hsub : rest.length + 1 - T.length = (rest.length - T.length) + 1 := by omega
      rw [hsub, Int.pow_succ]; ac_rfl
    have h2 : sumList (sublists rest) (fun T => x ^ T.length * x * y ^ (rest.length + 1 - (T.length + 1))) =
        x * sumList (sublists rest) (fun T => x ^ T.length * y ^ (rest.length - T.length)) := by
      rw [← sumList_mul_left]
      apply sumList_congr; intro T _
      have hsub : rest.length + 1 - (T.length + 1) = rest.length - T.length := by omega
      rw [hsub]; ac_rfl
    rw [h1, h2, ih, ← Int.add_mul]
    have hc : y + x = x + y := Int.add_comm y x
    rw [hc, Int.mul_comm]

/-- Helper: exact sum over `T ∈ rowsUpTo N t` with `T ⊆ I` and `T ⊆ J` equals the sum over `sublists (I ∩ J)`! -/
theorem sumList_rowsUpTo_sub_both {N t : Nat} {I J : List Nat}
    (hI : I ∈ rowsUpTo N t) (hJ : J ∈ rowsUpTo N t) (f : List Nat → Int) :
    sumList (rowsUpTo N t) (fun T => if isSubList T I && isSubList T J then f T else 0) =
    sumList (sublists (setInter I J)) f := by
  have ⟨hIsi, hIlt, hIlen⟩ := mem_rowsUpTo_iff.mp hI
  have ⟨hJsi, hJlt, _⟩ := mem_rowsUpTo_iff.mp hJ
  have hInt_si := strictInc_setInter hIsi hJsi
  -- Both filtered `rowsUpTo N t` and `sublists (setInter I J)` are `Nodup` with the exact same elements!
  rw [sumList_ite_filter]
  have hperm : ∀ {L1 L2 : List (List Nat)}, L1.Nodup → L2.Nodup →
      (∀ T, T ∈ L1 ↔ T ∈ L2) → sumList L1 f = sumList L2 f := by
    intro L1
    induction L1 with
    | nil =>
      intro L2 _ _ heq
      cases L2 with
      | nil => rfl
      | cons y _ => exact nomatch ((heq y).mpr (List.mem_cons_self ..))
    | cons x xs ih =>
      intro L2 hnd1 hnd2 heq
      have hcons := List.nodup_cons.mp hnd1
      have hx2 : x ∈ L2 := (heq x).mp (List.mem_cons_self ..)
      -- Split `L2` at `x` via `L2.erase x`
      have herase_sum : ∀ {M : List (List Nat)}, M.Nodup → x ∈ M →
          sumList M f = f x + sumList (M.erase x) f := by
        intro M
        induction M with
        | nil => intro _ hm; cases hm
        | cons y ys ihm =>
          intro hndM hm
          have hcm := List.nodup_cons.mp hndM
          if hxy : y = x then
            subst hxy; simp [List.erase_cons_head, sumList]
          else
            have hne : (y == x) = false := beq_false_of_ne hxy
            have hxm : x ∈ ys := by
              cases List.mem_cons.mp hm with
              | inl e => exact False.elim (hxy e.symm)
              | inr h => exact h
            simp only [List.erase_cons, hne, Bool.false_eq_true, ↓reduceIte, sumList]
            rw [ihm hcm.2 hxm]; omega
      rw [sumList_cons, herase_sum hnd2 hx2]
      congr 1
      apply ih hcons.2 (List.Nodup.erase x hnd2)
      intro y
      rw [List.Nodup.mem_erase_iff hnd2]
      constructor
      · intro hy
        have hne : y ≠ x := fun e => hcons.1 (e ▸ hy)
        exact ⟨hne, (heq y).mp (List.mem_cons_of_mem x hy)⟩
      · rintro ⟨hne, hy2⟩
        cases List.mem_cons.mp ((heq y).mpr hy2) with
        | inl e => exact False.elim (hne e)
        | inr hm => exact hm
  apply hperm (List.Nodup.sublist List.filter_sublist (rowsUpTo_nodup N t)) (sublists_nodup hInt_si)
  intro T
  rw [List.mem_filter, mem_rowsUpTo_iff, mem_sublists_iff hInt_si]
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨hTsi, _, _⟩, hTI, hTJ⟩
    refine ⟨hTsi, fun x hx => (mem_setInter hIsi hJsi).mpr
      ⟨(isSubList_iff hTsi hIsi).mp hTI x hx, (isSubList_iff hTsi hJsi).mp hTJ x hx⟩⟩
  · rintro ⟨hTsi, hTsub⟩
    have hTI : ∀ x ∈ T, x ∈ I := fun x hx => ((mem_setInter hIsi hJsi).mp (hTsub x hx)).1
    have hTJ : ∀ x ∈ T, x ∈ J := fun x hx => ((mem_setInter hIsi hJsi).mp (hTsub x hx)).2
    have hTlen : T.length ≤ I.length := nodup_length_le_of_subset (strictInc_nodup hTsi) hTI
    refine ⟨⟨hTsi, fun x hx => hIlt x (hTI x hx), by omega⟩,
            (isSubList_iff hTsi hIsi).mpr hTI, (isSubList_iff hTsi hJsi).mpr hTJ⟩

/-- Integer-scaled Bernoulli(`p/q`) moment vector at Order `t` (denominator `D = q^(2*t)`). -/
def muBern (p q : Int) (t : Nat) (S : List Nat) : Int :=
  p ^ S.length * q ^ (2 * t - S.length)

/-- Order-`t` moment matrix quadratic form `v^T M_t(μ) v`. -/
def quadMoment (N t : Nat) (μ : List Nat → Int) (v : List Nat → Int) : Int :=
  sumList (rowsUpTo N t) (fun I => sumList (rowsUpTo N t) (fun J =>
    v I * v J * μ (setUnion I J)))

/-- **HEADLINE THEOREM 1A — EXACT ORDER-`t` BERNOULLI SUM-OF-SQUARES DECOMPOSITION (ALL `N, t, p, q`)**:
    `quadMoment N t (muBern p q t) v = ∑_{T ∈ R_t(N)} p^|T| * (q - p)^|T| * (∑_{I ⊇ T} v(I) p^(|I|-|T|) q^(t-|I|))^2`. -/
theorem bernoulli_moment_sos_eq (N t : Nat) (p q : Int) (v : List Nat → Int) :
    quadMoment N t (muBern p q t) v =
    sumList (rowsUpTo N t) (fun T =>
      p ^ T.length * (q - p) ^ T.length *
        (sumList (rowsUpTo N t) (fun I => if isSubList T I then v I * p ^ (I.length - T.length) * q ^ (t - I.length) else 0) *
         sumList (rowsUpTo N t) (fun J => if isSubList T J then v J * p ^ (J.length - T.length) * q ^ (t - J.length) else 0))) := by
  -- Expand RHS squares and swap summation order `T` inside `(I, J)`!
  have hRHS :
      sumList (rowsUpTo N t) (fun T =>
        p ^ T.length * (q - p) ^ T.length *
          (sumList (rowsUpTo N t) (fun I => if isSubList T I then v I * p ^ (I.length - T.length) * q ^ (t - I.length) else 0) *
           sumList (rowsUpTo N t) (fun J => if isSubList T J then v J * p ^ (J.length - T.length) * q ^ (t - J.length) else 0))) =
      sumList (rowsUpTo N t) (fun I => sumList (rowsUpTo N t) (fun J =>
        v I * v J * sumList (rowsUpTo N t) (fun T =>
          if isSubList T I && isSubList T J then
            p ^ T.length * (q - p) ^ T.length * (p ^ (I.length - T.length) * q ^ (t - I.length)) *
              (p ^ (J.length - T.length) * q ^ (t - J.length))
          else 0))) := by
    have h1 : ∀ T,
        p ^ T.length * (q - p) ^ T.length *
          (sumList (rowsUpTo N t) (fun I => if isSubList T I then v I * p ^ (I.length - T.length) * q ^ (t - I.length) else 0) *
           sumList (rowsUpTo N t) (fun J => if isSubList T J then v J * p ^ (J.length - T.length) * q ^ (t - J.length) else 0)) =
        sumList (rowsUpTo N t) (fun I => sumList (rowsUpTo N t) (fun J =>
          v I * v J * (if isSubList T I && isSubList T J then
            p ^ T.length * (q - p) ^ T.length * (p ^ (I.length - T.length) * q ^ (t - I.length)) *
              (p ^ (J.length - T.length) * q ^ (t - J.length))
          else 0))) := by
      intro T
      rw [sumList_sq_eq, ← sumList_mul_left]
      apply sumList_congr; intro I _
      rw [← sumList_mul_left]
      apply sumList_congr; intro J _
      cases isSubList T I <;> cases isSubList T J <;> simp <;> ac_rfl
    rw [sumList_congr (fun T _ => h1 T), sumList_swap]
    apply sumList_congr; intro I _
    rw [sumList_swap]
    apply sumList_congr; intro J _
    rw [← sumList_mul_left]
  rw [hRHS]
  unfold quadMoment
  apply sumList_congr; intro I hI
  apply sumList_congr; intro J hJ
  congr 1
  rw [sumList_rowsUpTo_sub_both hI hJ]
  have ⟨_, _, hIlen⟩ := mem_rowsUpTo_iff.mp hI
  have ⟨_, _, hJlen⟩ := mem_rowsUpTo_iff.mp hJ
  have hcard := length_setUnion_add_setInter I J
  have hInt_I := length_setInter_le_left I J
  have hInt_J := length_setInter_le_right I J
  -- Factor out `p^(|I| + |J| - |I ∩ J|) * q^(2t - |I| - |J|)` from `sublists (I ∩ J)`!
  have hfact : sumList (sublists (setInter I J)) (fun T =>
        p ^ T.length * (q - p) ^ T.length * (p ^ (I.length - T.length) * q ^ (t - I.length)) *
          (p ^ (J.length - T.length) * q ^ (t - J.length))) =
      p ^ (setUnion I J).length * q ^ (2 * t - I.length - J.length) *
        sumList (sublists (setInter I J)) (fun T =>
          (q - p) ^ T.length * p ^ ((setInter I J).length - T.length)) := by
    rw [← sumList_mul_left]
    apply sumList_congr; intro T hT
    have hTlen : T.length ≤ (setInter I J).length := sublists_length_le hT
    have hq_exp : (t - I.length) + (t - J.length) = 2 * t - I.length - J.length := by omega
    have hp_exp : T.length + (I.length - T.length) + (J.length - T.length) =
        (setUnion I J).length + ((setInter I J).length - T.length) := by omega
    calc p ^ T.length * (q - p) ^ T.length * (p ^ (I.length - T.length) * q ^ (t - I.length)) *
          (p ^ (J.length - T.length) * q ^ (t - J.length))
        = (p ^ T.length * p ^ (I.length - T.length) * p ^ (J.length - T.length)) *
          (q ^ (t - I.length) * q ^ (t - J.length)) * (q - p) ^ T.length := by ac_rfl
      _ = p ^ (T.length + (I.length - T.length) + (J.length - T.length)) *
          q ^ ((t - I.length) + (t - J.length)) * (q - p) ^ T.length := by
            rw [← Int.pow_add, ← Int.pow_add, ← Int.pow_add]
      _ = p ^ ((setUnion I J).length + ((setInter I J).length - T.length)) *
          q ^ (2 * t - I.length - J.length) * (q - p) ^ T.length := by rw [hp_exp, hq_exp]
      _ = p ^ (setUnion I J).length * q ^ (2 * t - I.length - J.length) *
          ((q - p) ^ T.length * p ^ ((setInter I J).length - T.length)) := by
            rw [Int.pow_add]; ac_rfl
  rw [hfact, sumList_sublists_binom]
  have hqp : (q - p) + p = q := by omega
  rw [hqp]
  unfold muBern
  have hq2 : (2 * t - I.length - J.length) + (setInter I J).length = 2 * t - (setUnion I J).length := by omega
  calc p ^ (setUnion I J).length * q ^ (2 * t - (setUnion I J).length)
      = p ^ (setUnion I J).length * q ^ ((2 * t - I.length - J.length) + (setInter I J).length) := by rw [hq2]
    _ = p ^ (setUnion I J).length * (q ^ (2 * t - I.length - J.length) * q ^ (setInter I J).length) := by rw [Int.pow_add]
    _ = p ^ (setUnion I J).length * q ^ (2 * t - I.length - J.length) * q ^ (setInter I J).length := by ac_rfl

theorem bernoulli_moment_psd {N t : Nat} {p q : Int} (hp : 0 ≤ p) (hpq : p ≤ q) (v : List Nat → Int) :
    0 ≤ quadMoment N t (muBern p q t) v := by
  rw [bernoulli_moment_sos_eq]
  apply sumList_nonneg; intro T _
  exact Int.mul_nonneg (Int.mul_nonneg (pow_nonneg hp _) (pow_nonneg (by omega) _)) (sq_nonneg _)

/-- **HEADLINE THEOREM 1B — EXACT TOP-DEGREE DIAGONAL SLACK**:
    Pulling out the `|T| = t` terms in `bernoulli_moment_sos_eq` yields:
    `quadMoment N t (muBern p q t) v ≥ p^t * (q - p)^t * ∑_{|T| = t} v(T)^2`! -/
theorem bernoulli_moment_top_slack {N t : Nat} {p q : Int} (hp : 0 ≤ p) (hpq : p ≤ q)
    (v : List Nat → Int) :
    p ^ t * (q - p) ^ t * sumList (rowsUpTo N t) (fun T => if T.length = t then v T * v T else 0) ≤
    quadMoment N t (muBern p q t) v := by
  rw [bernoulli_moment_sos_eq, ← sumList_mul_left]
  apply sumList_le; intro T hT
  have ⟨hTsi, _, hTlen⟩ := mem_rowsUpTo_iff.mp hT
  if hteq : T.length = t then
    rw [ite_eq_left hteq, hteq]
    -- When `|T| = t`, the ONLY `I ∈ rowsUpTo N t` with `isSubList T I` is `I = T`!
    have honly : sumList (rowsUpTo N t) (fun I => if isSubList T I then v I * p ^ (I.length - t) * q ^ (t - I.length) else 0) =
        v T := by
      have hcon : sumList (rowsUpTo N t) (fun I => if isSubList T I then v I * p ^ (I.length - t) * q ^ (t - I.length) else 0) =
          sumList (rowsUpTo N t) (fun I => if I = T then v I else 0) := by
        apply sumList_congr; intro I hI
        have ⟨hIsi, _, hIlen⟩ := mem_rowsUpTo_iff.mp hI
        if hsub : isSubList T I = true then
          rw [ite_eq_left hsub]
          have hmem : ∀ x ∈ T, x ∈ I := (isSubList_iff hTsi hIsi).mp hsub
          have hIT : I = T := strictInc_eq_of_subset_le hTsi hIsi hmem (by omega)
          rw [ite_eq_left hIT, hIT, hteq, Nat.sub_self, Int.pow_zero, Int.mul_one, Int.pow_zero, Int.mul_one]
        else
          rw [ite_eq_right hsub]
          have hne : I ≠ T := by
            intro heq; subst heq
            exact hsub ((isSubList_iff hTsi hTsi).mpr (fun _ hx => hx))
          rw [ite_eq_right hne]
      rw [hcon, sumList_single (rowsUpTo_nodup N t) hT v]
    rw [honly]
    exact Int.le_refl _
  else
    rw [ite_eq_right hteq, Int.mul_zero]
    exact Int.mul_nonneg (Int.mul_nonneg (pow_nonneg hp _) (pow_nonneg (by omega) _)) (sq_nonneg _)

/-- Exact `k`-AP predicate on a sorted list `S` (true iff `S` contains a `k`-AP `a + i*d`, `d > 0`). -/
def ContainsKAP (k : Nat) (S : List Nat) : Prop :=
  ∃ a d : Nat, 0 < d ∧ ∀ i : Nat, i < k → a + i * d ∈ S

/-- Exact `k`-AP list `apList k a d = [a, a + d, ..., a + (k - 1)*d]`. -/
def apList (k a d : Nat) : List Nat :=
  (List.range k).map (fun i => a + i * d)

theorem strictInc_apList {k a d : Nat} (hd : 0 < d) : StrictInc (apList k a d) := by
  have hgen : ∀ (m s : Nat), StrictInc ((List.range' s m).map (fun i => a + i * d)) := by
    intro m
    induction m with
    | zero => intro _; trivial
    | succ r ih =>
      intro s
      cases r with
      | zero => trivial
      | succ r' =>
        simp only [List.range', List.map_cons, StrictInc]
        refine ⟨?_, ih (s + 1)⟩
        rw [Nat.add_mul, Nat.one_mul]; omega
  unfold apList
  rw [List.range_eq_range']
  exact hgen k 0

theorem apList_length (k a d : Nat) : (apList k a d).length = k := by
  unfold apList; rw [List.length_map, List.length_range]

theorem mem_apList_iff {k a d x : Nat} :
    x ∈ apList k a d ↔ ∃ i, i < k ∧ a + i * d = x := by
  unfold apList; simp [List.mem_map, List.mem_range]

/-- Order-`(t - 1)` `k`-AP localizing quadratic form for `P = apList k a d`:
    `∑_{I, J ∈ R_{t-1}(N)} v(I) v(J) * ((k - 1) * μ(I ∪ J) - ∑_{u ∈ P} μ(I ∪ J ∪ {u}))`. -/
def quadLocalizing (k t N : Nat) (P : List Nat) (μ : List Nat → Int) (v : List Nat → Int) : Int :=
  sumList (rowsUpTo N (t - 1)) (fun I => sumList (rowsUpTo N (t - 1)) (fun J =>
    v I * v J * (((k : Int) - 1) * μ (setUnion I J) -
      sumList P (fun u => μ (setUnion (setUnion I J) [u])))))

/-- **FULL LOCALIZING ORDER-`t` LASSERRE FEASIBILITY `FeasibleLocLasserre k t N D μ`**:
    Simultaneously requires:
    1. Positive scale `D > 0` and normalization `μ([]) = D`;
    2. Exact `k`-AP vanishing `μ(S) = 0` for every `k`-AP-containing subset `S` (`|S| ≤ 2t`);
    3. Full Order-`t` PSD moment matrix `M_t(μ) ⪰ 0`;
    4. Full Order-`(t - 1)` PSD localizing matrices `M_{t - 1}((k - 1 - ∑_{u ∈ P} x_u) · μ) ⪰ 0`
       for EVERY `k`-AP `P = apList k a d ⊆ [0, N)` (`d > 0`, `a + (k - 1) * d < N`)! -/
structure FeasibleLocLasserre (k t N : Nat) (D : Int) (μ : List Nat → Int) : Prop where
  D_pos : 0 < D
  norm : μ [] = D
  ap_zero : ∀ S : List Nat, StrictInc S → (∀ x ∈ S, x < N) → S.length ≤ 2 * t →
    ContainsKAP k S → μ S = 0
  moment_psd : ∀ v : List Nat → Int, 0 ≤ quadMoment N t μ v
  loc_psd : ∀ (a d : Nat), 0 < d → a + (k - 1) * d < N →
    ∀ v : List Nat → Int, 0 ≤ quadLocalizing k t N (apList k a d) μ v

/-- Linear objective `∑_{i < N} μ([i])`. -/
def sumObj (N : Nat) (μ : List Nat → Int) : Int :=
  sumRange N (fun i => μ [i])

/-- **ALL-`N` OUTER-VARIABLE FACTORIZATION + KRAWTCHOUK LOCALIZING PSD THEOREM**:
    For EVERY `k > t ≥ 1`, EVERY `N`, EVERY strictly increasing `k`-element subset `P ⊆ [0, N)`,
    and EVERY `0 ≤ p ≤ q` (`0 < q`) with `k * p ≤ (k - t) * q`:
      `0 ≤ quadLocalizing k t N P (muBern p q t) v` for EVERY `v : List Nat → Int`! -/
theorem localizing_bernoulli_psd_all_N {k t N : Nat} (ht : 1 ≤ t) (htk : t < k)
    {P : List Nat} (hPsi : StrictInc P) (hPlen : P.length = k) (_hPlt : ∀ u ∈ P, u < N)
    {p q : Int} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : 0 < q)
    (hbound : (k : Int) * p ≤ ((k - t : Nat) : Int) * q)
    (v : List Nat → Int) :
    0 ≤ quadLocalizing k t N P (muBern p q t) v := by
  -- Map each element `u ∈ P` to its 0-based index in `0 .. k - 1`, and split `I = I_in ∪ I_out`!
  let inP (x : Nat) : Bool := P.elem x
  let outList : List Nat := (List.range N).filter (fun x => !inP x)
  have hout_si : StrictInc outList := by
    have hfilt : ∀ {L : List Nat} (pred : Nat → Bool), StrictInc L → StrictInc (L.filter pred) := by
      intro L pred
      induction L with
      | nil => intro _; trivial
      | cons a as ih =>
        intro hL
        simp only [List.filter_cons]
        cases pred a with
        | false => exact ih (strictInc_tail hL)
        | true =>
          have hr := ih (strictInc_tail hL)
          cases hf : as.filter pred with
          | nil => trivial
          | cons b bs =>
            rw [hf] at hr
            have hb : b ∈ as.filter pred := by rw [hf]; exact List.mem_cons_self ..
            exact ⟨strictInc_head_lt_mem hL b (List.mem_filter.mp hb).1, hr⟩
    exact hfilt _ (strictInc_range N)
  let outRows : List (List Nat) := subsetsOfUpTo outList (t - 1)
  have houtRows_nd : outRows.Nodup := List.Nodup.sublist List.filter_sublist (sublists_nodup hout_si)
  -- Index map `idxIn P x`: returns position of `x` in `P` (`< k` when `x ∈ P`)
  have hidx_lt : ∀ {L : List Nat} {x : Nat}, x ∈ L → idxIn L x < L.length := by
    intro L x hx
    induction L with
    | nil => cases hx
    | cons y ys ih =>
      unfold idxIn
      if hxy : x = y then rw [ite_eq_left hxy]; simp
      else
        rw [ite_eq_right hxy]
        cases List.mem_cons.mp hx with
        | inl e => exact False.elim (hxy e)
        | inr hm => have := ih hm; simp; omega
  have hidx_mono : ∀ {L : List Nat} {x y : Nat}, StrictInc L → x ∈ L → y ∈ L → x < y →
      idxIn L x < idxIn L y := by
    intro L x y hL hx hy hxy
    induction L with
    | nil => cases hx
    | cons a as ih =>
      unfold idxIn
      if hxa : x = a then
        subst hxa
        have hya : y ≠ x := by omega
        rw [ite_eq_left rfl, ite_eq_right hya]; omega
      else
        have hya : y ≠ a := by
          intro e; subst e
          cases List.mem_cons.mp hx with
          | inl e2 => exact hxa e2
          | inr hm => have := strictInc_head_lt_mem hL x hm; omega
        rw [ite_eq_right hxa, ite_eq_right hya]
        have hx' : x ∈ as := by cases List.mem_cons.mp hx with | inl e => exact False.elim (hxa e) | inr hm => exact hm
        have hy' : y ∈ as := by cases List.mem_cons.mp hy with | inl e => exact False.elim (hya e) | inr hm => exact hm
        have := ih (strictInc_tail hL) hx' hy'; omega
  have hidx_inj : ∀ {L : List Nat} {x y : Nat}, StrictInc L → x ∈ L → y ∈ L →
      idxIn L x = idxIn L y → x = y := by
    intro L x y hL hx hy heq
    if hlt : x < y then have := hidx_mono hL hx hy hlt; omega
    else if hgt : y < x then have := hidx_mono hL hy hx hgt; omega
    else omega
  let projIn (I : List Nat) : List Nat := (I.filter inP).map (idxIn P)
  let projOut (I : List Nat) : List Nat := I.filter (fun x => !inP x)
  have hprojIn_si : ∀ {I : List Nat}, StrictInc I → StrictInc (projIn I) := by
    intro I hI
    have hgen : ∀ {A : List Nat}, StrictInc A → (∀ x ∈ A, x ∈ P) → StrictInc (A.map (idxIn P)) := by
      intro A
      induction A with
      | nil => intro _ _; trivial
      | cons a as ih =>
        intro hA hAP
        cases as with
        | nil => trivial
        | cons b bs =>
          simp only [List.map_cons, StrictInc]
          exact ⟨hidx_mono hPsi (hAP a (List.mem_cons_self ..))
                  (hAP b (List.mem_cons_of_mem a (List.mem_cons_self ..))) hA.1,
                 ih (strictInc_tail hA) (fun x hx => hAP x (List.mem_cons_of_mem a hx))⟩
    have hfilt_si : StrictInc (I.filter inP) := by
      induction I with
      | nil => trivial
      | cons a as ih =>
        simp only [List.filter_cons]
        cases inP a with
        | false => exact ih (strictInc_tail hI)
        | true =>
          have hr := ih (strictInc_tail hI)
          cases hf : as.filter inP with
          | nil => trivial
          | cons b bs =>
            rw [hf] at hr
            have hb : b ∈ as.filter inP := by rw [hf]; exact List.mem_cons_self ..
            exact ⟨strictInc_head_lt_mem hI b (List.mem_filter.mp hb).1, hr⟩
    exact hgen hfilt_si (fun x hx => List.elem_iff.mp (List.mem_filter.mp hx).2)
  have hprojIn_lt : ∀ I : List Nat, ∀ r ∈ projIn I, r < k := by
    intro I r hr
    simp only [projIn, List.mem_map, List.mem_filter] at hr
    rcases hr with ⟨x, ⟨_, hxP⟩, rfl⟩
    rw [← hPlen]; exact hidx_lt (List.elem_iff.mp hxP)
  have hprojIn_len : ∀ I : List Nat, (projIn I).length ≤ I.length := by
    intro I; dsimp only [projIn]; rw [List.length_map]; exact List.length_filter_le _ _
  have hsplit_len : ∀ I : List Nat, (projIn I).length + (projOut I).length = I.length := by
    intro I
    dsimp only [projIn, projOut]
    rw [List.length_map]
    induction I with
    | nil => rfl
    | cons a as ih =>
      cases hpa : inP a <;> simp [hpa] <;> omega
  -- Key factorization: for ANY `I, J ∈ rowsUpTo N (t - 1)`,
  --   `q^k * (((k - 1) * μ(I ∪ J) - ∑_{u ∈ P} μ(I ∪ J ∪ {u})))`
  -- splits cleanly into the outer-subset binomial sum over `T_out ∈ outRows` times
  -- `bernExpect k p q (fun xs => ((k - 1) - hw xs) * indBool (projIn I) xs * indBool (projIn J) xs)`!
  have hkey_factor : ∀ {I J : List Nat}, I ∈ rowsUpTo N (t - 1) → J ∈ rowsUpTo N (t - 1) →
      q ^ k * (((k : Int) - 1) * muBern p q t (setUnion I J) -
        sumList P (fun u => muBern p q t (setUnion (setUnion I J) [u]))) =
      sumList outRows (fun Tout =>
        if isSubList Tout (projOut I) && isSubList Tout (projOut J) then
          p ^ Tout.length * (q - p) ^ Tout.length *
            (p ^ ((projOut I).length - Tout.length) * q ^ (t - I.length)) *
            (p ^ ((projOut J).length - Tout.length) * q ^ (t - J.length)) *
            q ^ ((projIn I).length + (projIn J).length) *
            bernExpect k p q (fun xs =>
              ((k : Int) - 1 - (hammingWeight xs : Int)) *
                (indBool (projIn I) xs * indBool (projIn J) xs))
        else 0) := by
    intro I J hI hJ
    have ⟨hIsi, hIlt, hIlen⟩ := mem_rowsUpTo_iff.mp hI
    have ⟨hJsi, hJlt, hJlen⟩ := mem_rowsUpTo_iff.mp hJ
    -- Step A: `indBool A xs * indBool B xs = indBool (setUnion A B) xs`!
    have hind_mul : ∀ (A B : List Nat) (xs : List Bool), StrictInc A → StrictInc B →
        indBool A xs * indBool B xs = indBool (setUnion A B) xs := by
      intro A B xs hA hB
      unfold indBool
      have hall : (setUnion A B).all (fun i => xs.getD i false) =
          (A.all (fun i => xs.getD i false) && B.all (fun i => xs.getD i false)) := by
        cases h1 : (setUnion A B).all (fun i => xs.getD i false) with
        | true =>
          have hallU := List.all_eq_true.mp h1
          have ha : A.all (fun i => xs.getD i false) = true :=
            List.all_eq_true.mpr (fun x hx => hallU x ((mem_setUnion hA hB).mpr (Or.inl hx)))
          have hb : B.all (fun i => xs.getD i false) = true :=
            List.all_eq_true.mpr (fun x hx => hallU x ((mem_setUnion hA hB).mpr (Or.inr hx)))
          rw [ha, hb]; rfl
        | false =>
          cases hboth : (A.all (fun i => xs.getD i false) && B.all (fun i => xs.getD i false)) with
          | false => rfl
          | true =>
            have ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp hboth
            have hallU : (setUnion A B).all (fun i => xs.getD i false) = true :=
              List.all_eq_true.mpr (fun x hx => by
                rcases (mem_setUnion hA hB).mp hx with hxa | hxb
                · exact List.all_eq_true.mp ha x hxa
                · exact List.all_eq_true.mp hb x hxb)
            rw [hallU] at h1; cases h1
      rw [hall]
      cases A.all (fun i => xs.getD i false) <;> cases B.all (fun i => xs.getD i false) <;> rfl
    -- Step B: `hw xs = ∑_{r < k} indBool [r] xs`!
    have hhw_sum : ∀ (m : Nat) (xs : List Bool), xs.length = m →
        (hammingWeight xs : Int) = sumRange m (fun r => indBool [r] xs) := by
      intro m xs
      induction xs generalizing m with
      | nil => intro hm0; subst hm0; rfl
      | cons b rest ih =>
        intro hm1
        cases m with
        | zero => simp at hm1
        | succ m' =>
          have hlen : rest.length = m' := by simp at hm1; exact hm1
          have hsplit : sumRange (m' + 1) (fun r => indBool [r] (b :: rest)) =
              indBool [0] (b :: rest) + sumRange m' (fun r => indBool [r + 1] (b :: rest)) := by
            have h0 : ∀ (n : Nat) (g : Nat → Int), sumRange (n + 1) g = g 0 + sumRange n (fun r => g (r + 1)) := by
              intro n g; induction n with | zero => simp [sumRange] | succ d ihd => rw [sumRange_succ (d + 1), ihd, sumRange_succ d]; omega
            exact h0 m' _
          rw [hsplit]
          have hfirst : indBool [0] (b :: rest) = if b then 1 else 0 := by cases b <;> rfl
          have hrest : sumRange m' (fun r => indBool [r + 1] (b :: rest)) =
              sumRange m' (fun r => indBool [r] rest) :=
            sumRange_congr (fun r _ => indBool_cons_shift [r] b rest)
          rw [hfirst, hrest, ← ih m' hlen]
          cases b <;> simp [hammingWeight] <;> omega
    -- Step C: Evaluate `bernExpect k p q ((k - 1 - hw xs) * indBool U_in xs)`!
    let Uin := setUnion (projIn I) (projIn J)
    have hUin_si := strictInc_setUnion (hprojIn_si hIsi) (hprojIn_si hJsi)
    have hUin_lt : ∀ r ∈ Uin, r < k := by
      intro r hr
      rcases (mem_setUnion (hprojIn_si hIsi) (hprojIn_si hJsi)).mp hr with h1 | h2
      · exact hprojIn_lt I r h1
      · exact hprojIn_lt J r h2
    have hbern_eval :
        bernExpect k p q (fun xs => ((k : Int) - 1 - (hammingWeight xs : Int)) * (indBool (projIn I) xs * indBool (projIn J) xs)) =
        ((k : Int) - 1) * (p ^ Uin.length * q ^ (k - Uin.length)) -
        sumRange k (fun r => p ^ (setUnion Uin [r]).length * q ^ (k - (setUnion Uin [r]).length)) := by
      have hcon : ∀ xs, xs.length = k →
          ((k : Int) - 1 - (hammingWeight xs : Int)) * (indBool (projIn I) xs * indBool (projIn J) xs) =
          ((k : Int) - 1) * indBool Uin xs - sumRange k (fun r => indBool (setUnion Uin [r]) xs) := by
        intro xs hlen
        rw [hind_mul (projIn I) (projIn J) xs (hprojIn_si hIsi) (hprojIn_si hJsi)]
        rw [hhw_sum k xs hlen, Int.sub_mul, ← sumRange_mul_right]
        congr 1
        apply sumRange_congr; intro r _
        rw [Int.mul_comm, hind_mul Uin [r] xs hUin_si (show StrictInc [r] from trivial)]
      rw [bernExpect_congr hcon, bernExpect_sub, bernExpect_mul_left, bernExpect_sumRange,
          bernExpect_indBool p q k Uin hUin_si hUin_lt]
      congr 1
      apply sumRange_congr; intro r hr
      exact bernExpect_indBool p q k (setUnion Uin [r])
        (strictInc_setUnion hUin_si (show StrictInc [r] from trivial))
        (fun x hx => by
          rcases (mem_setUnion hUin_si (show StrictInc [r] from trivial)).mp hx with h1 | h2
          · exact hUin_lt x h1
          · simp at h2; subst h2; exact hr)
    -- Step D: Match `setUnion I J` cardinality split (`Uin` vs `Uout`) and `P`-sum with `sumRange k`!
    let Uout := setUnion (projOut I) (projOut J)
    have hprojOut_si : ∀ {A : List Nat}, StrictInc A → StrictInc (projOut A) := by
      intro A hA
      induction A with
      | nil => trivial
      | cons a as ih =>
        simp only [projOut, List.filter_cons]
        cases !inP a with
        | false => exact ih (strictInc_tail hA)
        | true =>
          have hr := ih (strictInc_tail hA)
          dsimp only [projOut] at hr
          cases hf : as.filter (fun x => !inP x) with
          | nil => trivial
          | cons b bs =>
            rw [hf] at hr
            have hb : b ∈ as.filter (fun x => !inP x) := by rw [hf]; exact List.mem_cons_self ..
            exact ⟨strictInc_head_lt_mem hA b (List.mem_filter.mp hb).1, hr⟩
    have hUout_si := strictInc_setUnion (hprojOut_si hIsi) (hprojOut_si hJsi)
    -- `|(I ∪ J)| = |Uin| + |Uout|` and `|(I ∪ J) ∪ {u}| = |Uin ∪ {idxIn P u}| + |Uout|` for every `u ∈ P`!
    have hcard_disj : ∀ {A : List Nat}, StrictInc A →
        A.length = ((A.filter inP).map (idxIn P)).length + (A.filter (fun x => !inP x)).length := by
      intro A _
      have h1 := hsplit_len A
      dsimp only [projIn, projOut] at h1
      exact h1.symm
    have hnodup_eq_len : ∀ {A B : List Nat}, A.Nodup → B.Nodup →
        (∀ x, x ∈ A ↔ x ∈ B) → A.length = B.length := by
      intro A B hA hB heq
      exact Nat.le_antisymm (nodup_length_le_of_subset hA (fun x hx => (heq x).mp hx))
        (nodup_length_le_of_subset hB (fun x hx => (heq x).mpr hx))
    have hUin_eq_filt : (((setUnion I J).filter inP).map (idxIn P)).length = Uin.length := by
      apply hnodup_eq_len
      · exact nodup_map_on (fun x hx y hy heq =>
          hidx_inj hPsi (List.elem_iff.mp (List.mem_filter.mp hx).2)
            (List.elem_iff.mp (List.mem_filter.mp hy).2) heq)
          (List.Nodup.sublist List.filter_sublist (strictInc_nodup (strictInc_setUnion hIsi hJsi)))
      · exact strictInc_nodup hUin_si
      · intro r
        simp only [List.mem_map, List.mem_filter, Uin, mem_setUnion (hprojIn_si hIsi) (hprojIn_si hJsi),
          projIn, mem_setUnion hIsi hJsi]
        constructor
        · rintro ⟨x, ⟨h1 | h2, hxP⟩, rfl⟩
          · exact Or.inl ⟨x, ⟨h1, hxP⟩, rfl⟩
          · exact Or.inr ⟨x, ⟨h2, hxP⟩, rfl⟩
        · rintro (⟨x, ⟨h1, hxP⟩, rfl⟩ | ⟨x, ⟨h2, hxP⟩, rfl⟩)
          · exact ⟨x, ⟨Or.inl h1, hxP⟩, rfl⟩
          · exact ⟨x, ⟨Or.inr h2, hxP⟩, rfl⟩
    have hUout_eq_filt : ((setUnion I J).filter (fun x => !inP x)).length = Uout.length := by
      apply hnodup_eq_len (List.Nodup.sublist List.filter_sublist (strictInc_nodup (strictInc_setUnion hIsi hJsi)))
        (strictInc_nodup hUout_si)
      intro x
      simp only [List.mem_filter, mem_setUnion (hprojOut_si hIsi) (hprojOut_si hJsi),
        projOut, mem_setUnion hIsi hJsi]
      grind
    have hIJ_len : (setUnion I J).length = Uin.length + Uout.length := by
      have h1 := hcard_disj (strictInc_setUnion hIsi hJsi)
      rw [hUin_eq_filt, hUout_eq_filt] at h1; exact h1
    have hIJu_len : ∀ u ∈ P, (setUnion (setUnion I J) [u]).length = (setUnion Uin [idxIn P u]).length + Uout.length := by
      intro u hu
      have h1 := hcard_disj (strictInc_setUnion (strictInc_setUnion hIsi hJsi) (show StrictInc [u] from trivial))
      have h1a : (((setUnion (setUnion I J) [u]).filter inP).map (idxIn P)).length =
          (setUnion Uin [idxIn P u]).length := by
        apply hnodup_eq_len
        · exact nodup_map_on (fun x hx y hy heq =>
            hidx_inj hPsi (List.elem_iff.mp (List.mem_filter.mp hx).2)
              (List.elem_iff.mp (List.mem_filter.mp hy).2) heq)
            (List.Nodup.sublist List.filter_sublist (strictInc_nodup (strictInc_setUnion (strictInc_setUnion hIsi hJsi) (show StrictInc [u] from trivial))))
        · exact strictInc_nodup (strictInc_setUnion hUin_si (show StrictInc [idxIn P u] from trivial))
        · intro r
          simp only [List.mem_map, List.mem_filter, mem_setUnion hUin_si (show StrictInc [idxIn P u] from trivial),
            mem_setUnion (strictInc_setUnion hIsi hJsi) (show StrictInc [u] from trivial), Uin,
            mem_setUnion (hprojIn_si hIsi) (hprojIn_si hJsi), projIn, mem_setUnion hIsi hJsi,
            List.mem_singleton]
          constructor
          · rintro ⟨x, ⟨(h1 | h2) | rfl, hxP⟩, rfl⟩
            · exact Or.inl (Or.inl ⟨x, ⟨h1, hxP⟩, rfl⟩)
            · exact Or.inl (Or.inr ⟨x, ⟨h2, hxP⟩, rfl⟩)
            · exact Or.inr rfl
          · rintro ((⟨x, ⟨h1, hxP⟩, rfl⟩ | ⟨x, ⟨h2, hxP⟩, rfl⟩) | rfl)
            · exact ⟨x, ⟨Or.inl (Or.inl h1), hxP⟩, rfl⟩
            · exact ⟨x, ⟨Or.inl (Or.inr h2), hxP⟩, rfl⟩
            · exact ⟨u, ⟨Or.inr rfl, List.elem_iff.mpr hu⟩, rfl⟩
      have h1b : ((setUnion (setUnion I J) [u]).filter (fun x => !inP x)).length = Uout.length := by
        apply hnodup_eq_len
          (List.Nodup.sublist List.filter_sublist (strictInc_nodup (strictInc_setUnion (strictInc_setUnion hIsi hJsi) (show StrictInc [u] from trivial))))
          (strictInc_nodup hUout_si)
        intro x
        simp only [List.mem_filter, mem_setUnion (strictInc_setUnion hIsi hJsi) (show StrictInc [u] from trivial),
          List.mem_singleton, mem_setUnion (hprojOut_si hIsi) (hprojOut_si hJsi),
          projOut, mem_setUnion hIsi hJsi, Bool.not_eq_true']
        constructor
        · rintro ⟨(h1 | h2) | rfl, hnotP⟩
          · exact Or.inl ⟨h1, hnotP⟩
          · exact Or.inr ⟨h2, hnotP⟩
          · have : inP x = true := List.elem_iff.mpr hu; rw [this] at hnotP; cases hnotP
        · rintro (⟨h1, hnotP⟩ | ⟨h2, hnotP⟩)
          · exact ⟨Or.inl (Or.inl h1), hnotP⟩
          · exact ⟨Or.inl (Or.inr h2), hnotP⟩
      rw [h1a, h1b] at h1; exact h1
    -- Step E: Evaluate the `outRows` sum via `sumList_sublists_binom` on `setInter (projOut I) (projOut J)`!
    have hOut_sum : sumList outRows (fun Tout =>
          if isSubList Tout (projOut I) && isSubList Tout (projOut J) then
            p ^ Tout.length * (q - p) ^ Tout.length *
              (p ^ ((projOut I).length - Tout.length) * q ^ (t - I.length)) *
              (p ^ ((projOut J).length - Tout.length) * q ^ (t - J.length))
          else 0) =
        p ^ Uout.length * q ^ (2 * t - I.length - J.length + (setInter (projOut I) (projOut J)).length) := by
      -- Exact same permutation argument as `sumList_rowsUpTo_sub_both` on `outList`
      let OI := projOut I; let OJ := projOut J
      have hOIsi := hprojOut_si hIsi; have hOJsi := hprojOut_si hJsi
      have hInt_si := strictInc_setInter hOIsi hOJsi
      have hperm_out : sumList outRows (fun Tout =>
            if isSubList Tout OI && isSubList Tout OJ then
              p ^ Tout.length * (q - p) ^ Tout.length *
                (p ^ (OI.length - Tout.length) * q ^ (t - I.length)) *
                (p ^ (OJ.length - Tout.length) * q ^ (t - J.length))
            else 0) =
          sumList (sublists (setInter OI OJ)) (fun Tout =>
            p ^ Tout.length * (q - p) ^ Tout.length *
              (p ^ (OI.length - Tout.length) * q ^ (t - I.length)) *
              (p ^ (OJ.length - Tout.length) * q ^ (t - J.length))) := by
        rw [sumList_ite_filter]
        have hperm : ∀ {L1 L2 : List (List Nat)} (g : List Nat → Int), L1.Nodup → L2.Nodup →
            (∀ T, T ∈ L1 ↔ T ∈ L2) → sumList L1 g = sumList L2 g := by
          intro L1
          induction L1 with
          | nil =>
            intro L2 _ _ _ heq
            cases L2 with | nil => rfl | cons y _ => exact nomatch ((heq y).mpr (List.mem_cons_self ..))
          | cons x xs ih =>
            intro L2 g hnd1 hnd2 heq
            have hcons := List.nodup_cons.mp hnd1
            have hx2 : x ∈ L2 := (heq x).mp (List.mem_cons_self ..)
            have herase_sum : ∀ {M : List (List Nat)}, M.Nodup → x ∈ M →
                sumList M g = g x + sumList (M.erase x) g := by
              intro M; induction M with
              | nil => intro _ hm; cases hm
              | cons y ys ihm =>
                intro hndM hm; have hcm := List.nodup_cons.mp hndM
                if hxy : y = x then subst hxy; simp [List.erase_cons_head, sumList]
                else
                  have hne : (y == x) = false := beq_false_of_ne hxy
                  have hxm : x ∈ ys := by cases List.mem_cons.mp hm with | inl e => exact False.elim (hxy e.symm) | inr h => exact h
                  simp only [List.erase_cons, hne, Bool.false_eq_true, ↓reduceIte, sumList]
                  rw [ihm hcm.2 hxm]; omega
            rw [sumList_cons, herase_sum hnd2 hx2]
            congr 1
            apply ih g hcons.2 (List.Nodup.erase x hnd2)
            intro y; rw [List.Nodup.mem_erase_iff hnd2]
            constructor
            · intro hy; exact ⟨fun e => hcons.1 (e ▸ hy), (heq y).mp (List.mem_cons_of_mem x hy)⟩
            · rintro ⟨hne, hy2⟩
              cases List.mem_cons.mp ((heq y).mpr hy2) with
              | inl e => exact False.elim (hne e) | inr hm => exact hm
        apply hperm _ (List.Nodup.sublist List.filter_sublist houtRows_nd) (sublists_nodup hInt_si)
        intro T
        simp only [List.mem_filter, outRows, subsetsOfUpTo, decide_eq_true_eq,
          mem_sublists_iff hout_si, mem_sublists_iff hInt_si, Bool.and_eq_true]
        constructor
        · rintro ⟨⟨⟨hTsi, _⟩, _⟩, hTI, hTJ⟩
          exact ⟨hTsi, fun x hx => (mem_setInter hOIsi hOJsi).mpr
            ⟨(isSubList_iff hTsi hOIsi).mp hTI x hx, (isSubList_iff hTsi hOJsi).mp hTJ x hx⟩⟩
        · rintro ⟨hTsi, hTsub⟩
          have hTI : ∀ x ∈ T, x ∈ OI := fun x hx => ((mem_setInter hOIsi hOJsi).mp (hTsub x hx)).1
          have hTJ : ∀ x ∈ T, x ∈ OJ := fun x hx => ((mem_setInter hOIsi hOJsi).mp (hTsub x hx)).2
          have hTlen : T.length ≤ OI.length := nodup_length_le_of_subset (strictInc_nodup hTsi) hTI
          have hOIlen : OI.length ≤ I.length := List.length_filter_le _ _
          refine ⟨⟨⟨hTsi, fun x hx => List.mem_filter.mpr
            ⟨List.mem_range.mpr (hIlt x (List.mem_filter.mp (hTI x hx)).1), (List.mem_filter.mp (hTI x hx)).2⟩⟩,
            by omega⟩, (isSubList_iff hTsi hOIsi).mpr hTI, (isSubList_iff hTsi hOJsi).mpr hTJ⟩
      rw [hperm_out]
      have hcardO := length_setUnion_add_setInter OI OJ
      have hfactO : sumList (sublists (setInter OI OJ)) (fun Tout =>
            p ^ Tout.length * (q - p) ^ Tout.length *
              (p ^ (OI.length - Tout.length) * q ^ (t - I.length)) *
              (p ^ (OJ.length - Tout.length) * q ^ (t - J.length))) =
          p ^ Uout.length * q ^ (2 * t - I.length - J.length) *
            sumList (sublists (setInter OI OJ)) (fun Tout =>
              (q - p) ^ Tout.length * p ^ ((setInter OI OJ).length - Tout.length)) := by
        rw [← sumList_mul_left]
        apply sumList_congr; intro Tout hT
        have hTlen : Tout.length ≤ (setInter OI OJ).length := sublists_length_le hT
        have hInt_OI := length_setInter_le_left OI OJ
        have hInt_OJ := length_setInter_le_right OI OJ
        have hq_exp : (t - I.length) + (t - J.length) = 2 * t - I.length - J.length := by omega
        have hp_exp : Tout.length + (OI.length - Tout.length) + (OJ.length - Tout.length) =
            Uout.length + ((setInter OI OJ).length - Tout.length) := by
          have hUdef : Uout = setUnion OI OJ := rfl
          rw [hUdef]; omega
        calc p ^ Tout.length * (q - p) ^ Tout.length * (p ^ (OI.length - Tout.length) * q ^ (t - I.length)) *
              (p ^ (OJ.length - Tout.length) * q ^ (t - J.length))
            = (p ^ Tout.length * p ^ (OI.length - Tout.length) * p ^ (OJ.length - Tout.length)) *
              (q ^ (t - I.length) * q ^ (t - J.length)) * (q - p) ^ Tout.length := by ac_rfl
          _ = p ^ (Tout.length + (OI.length - Tout.length) + (OJ.length - Tout.length)) *
              q ^ ((t - I.length) + (t - J.length)) * (q - p) ^ Tout.length := by
                rw [← Int.pow_add, ← Int.pow_add, ← Int.pow_add]
          _ = p ^ (Uout.length + ((setInter OI OJ).length - Tout.length)) *
              q ^ (2 * t - I.length - J.length) * (q - p) ^ Tout.length := by rw [hp_exp, hq_exp]
          _ = p ^ Uout.length * q ^ (2 * t - I.length - J.length) *
              ((q - p) ^ Tout.length * p ^ ((setInter OI OJ).length - Tout.length)) := by
                rw [Int.pow_add]; ac_rfl
      rw [hfactO, sumList_sublists_binom]
      have hqp : (q - p) + p = q := by omega
      rw [hqp, Int.mul_assoc, ← Int.pow_add]
    -- Step F: Pull the constant `q^(|projIn I| + |projIn J|) * bernExpect(...)` out of `sumList outRows` and match powers of `p, q`!
    have hpull : sumList outRows (fun Tout =>
          if isSubList Tout (projOut I) && isSubList Tout (projOut J) then
            p ^ Tout.length * (q - p) ^ Tout.length *
              (p ^ ((projOut I).length - Tout.length) * q ^ (t - I.length)) *
              (p ^ ((projOut J).length - Tout.length) * q ^ (t - J.length)) *
              q ^ ((projIn I).length + (projIn J).length) *
              bernExpect k p q (fun xs =>
                ((k : Int) - 1 - (hammingWeight xs : Int)) *
                  (indBool (projIn I) xs * indBool (projIn J) xs))
          else 0) =
        (sumList outRows (fun Tout =>
          if isSubList Tout (projOut I) && isSubList Tout (projOut J) then
            p ^ Tout.length * (q - p) ^ Tout.length *
              (p ^ ((projOut I).length - Tout.length) * q ^ (t - I.length)) *
              (p ^ ((projOut J).length - Tout.length) * q ^ (t - J.length))
          else 0)) *
        (q ^ ((projIn I).length + (projIn J).length) *
          bernExpect k p q (fun xs =>
            ((k : Int) - 1 - (hammingWeight xs : Int)) *
              (indBool (projIn I) xs * indBool (projIn J) xs))) := by
      rw [← sumList_mul_right]
      apply sumList_congr; intro Tout _
      split
      · ac_rfl
      · simp
    rw [hpull, hOut_sum, hbern_eval]
    -- Match `sumList P (fun u => ...)` with `sumRange k (fun r => ...)` via bijection `idxIn P : P → {0, ..., k - 1}`!
    have hP_idx_range : P.map (idxIn P) = List.range k := by
      have hgen : ∀ (L : List Nat), StrictInc L → L.map (idxIn L) = List.range L.length := by
        intro L
        induction L with
        | nil => intro _; rfl
        | cons a as ih =>
          intro hL
          have hstep : (a :: as).map (idxIn (a :: as)) = 0 :: (as.map (idxIn as)).map (· + 1) := by
            simp only [List.map_cons, idxIn, ↓reduceIte, List.map_map]
            congr 1
            apply List.map_congr_left; intro x hx
            have hne : x ≠ a := fun e => by have := strictInc_head_lt_mem hL x hx; omega
            dsimp only [Function.comp_def, idxIn]
            rw [ite_eq_right hne]; omega
          rw [hstep, ih (strictInc_tail hL), List.length_cons]
          have hrange_succ : ∀ n, 0 :: (List.range n).map (· + 1) = List.range (n + 1) := by
            intro n
            induction n with
            | zero => rfl
            | succ d ihd =>
              rw [List.range_succ (n := d), List.map_append, ← List.cons_append, ihd, List.range_succ (n := d + 1)]
              simp
          exact hrange_succ as.length
      rw [← hPlen]; exact hgen P hPsi
    have hUin_le_k : Uin.length ≤ k := by
      have hle : ∀ {n : Nat} {L : List Nat}, StrictInc L → (∀ x ∈ L, x < n) → L.length ≤ n := by
        intro n; induction n with
        | zero => intro L _ hl; cases L with | nil => exact Nat.le_refl 0 | cons x _ => have := hl x (List.mem_cons_self ..); omega
        | succ n' ihn =>
          intro L hL hl; cases L with | nil => exact Nat.zero_le _ | cons x xs =>
            if hx0 : x = 0 then
              subst hx0; have hp : ∀ y ∈ xs, 0 < y := fun y hy => strictInc_head_lt_mem hL y hy
              have ⟨hL', _⟩ := strictInc_map_pred (strictInc_tail hL) hp
              have hr := ihn hL' (fun y hy => by simp only [List.mem_map] at hy; rcases hy with ⟨z, hz, rfl⟩; have := hl z (List.mem_cons_of_mem 0 hz); have := hp z hz; omega)
              simp only [List.length_map] at hr; simp; omega
            else
              have hp : ∀ y ∈ (x :: xs), 0 < y := fun y hy => by cases List.mem_cons.mp hy with | inl e => subst e; omega | inr hm => have := strictInc_head_lt_mem hL y hm; omega
              have ⟨hL', _⟩ := strictInc_map_pred hL hp
              have hr := ihn hL' (fun y hy => by simp only [List.mem_map] at hy; rcases hy with ⟨z, hz, rfl⟩; have := hl z hz; have := hp z hz; omega)
              simp only [List.length_map] at hr; omega
      exact hle hUin_si hUin_lt
    have hspI := hsplit_len I; have hspJ := hsplit_len J
    have hcardO := length_setUnion_add_setInter (projOut I) (projOut J)
    have hq_base : (2 * t - I.length - J.length + (setInter (projOut I) (projOut J)).length) +
        ((projIn I).length + (projIn J).length) = 2 * t - Uout.length := by
      dsimp only [Uout] at *; omega
    have hcoef_re : p ^ Uout.length * q ^ (2 * t - I.length - J.length + (setInter (projOut I) (projOut J)).length) *
        (q ^ ((projIn I).length + (projIn J).length) *
          (((k : Int) - 1) * (p ^ Uin.length * q ^ (k - Uin.length)) -
           sumRange k (fun r => p ^ (setUnion Uin [r]).length * q ^ (k - (setUnion Uin [r]).length)))) =
        (p ^ Uout.length * q ^ (2 * t - Uout.length)) *
          (((k : Int) - 1) * (p ^ Uin.length * q ^ (k - Uin.length)) -
           sumRange k (fun r => p ^ (setUnion Uin [r]).length * q ^ (k - (setUnion Uin [r]).length))) := by
      have h1 : q ^ (2 * t - I.length - J.length + (setInter (projOut I) (projOut J)).length) *
          q ^ ((projIn I).length + (projIn J).length) = q ^ (2 * t - Uout.length) := by
        rw [← Int.pow_add, hq_base]
      calc p ^ Uout.length * q ^ (2 * t - I.length - J.length + (setInter (projOut I) (projOut J)).length) *
            (q ^ ((projIn I).length + (projIn J).length) *
              (((k : Int) - 1) * (p ^ Uin.length * q ^ (k - Uin.length)) -
               sumRange k (fun r => p ^ (setUnion Uin [r]).length * q ^ (k - (setUnion Uin [r]).length))))
          = p ^ Uout.length * (q ^ (2 * t - I.length - J.length + (setInter (projOut I) (projOut J)).length) *
              q ^ ((projIn I).length + (projIn J).length)) *
            (((k : Int) - 1) * (p ^ Uin.length * q ^ (k - Uin.length)) -
             sumRange k (fun r => p ^ (setUnion Uin [r]).length * q ^ (k - (setUnion Uin [r]).length))) := by ac_rfl
        _ = (p ^ Uout.length * q ^ (2 * t - Uout.length)) *
            (((k : Int) - 1) * (p ^ Uin.length * q ^ (k - Uin.length)) -
             sumRange k (fun r => p ^ (setUnion Uin [r]).length * q ^ (k - (setUnion Uin [r]).length))) := by rw [h1]
    rw [hcoef_re, Int.mul_sub, Int.mul_sub]
    congr 1
    · unfold muBern
      rw [hIJ_len]
      have hcard_in : Uin.length + Uout.length ≤ 2 * t := by
        have hcin := length_setUnion_add_setInter (projIn I) (projIn J)
        dsimp only [Uin, Uout] at hcin hcardO ⊢; omega
      have hq_e : k + (2 * t - (Uin.length + Uout.length)) = (2 * t - Uout.length) + (k - Uin.length) := by omega
      calc q ^ k * (((k : Int) - 1) * (p ^ (Uin.length + Uout.length) * q ^ (2 * t - (Uin.length + Uout.length))))
          = ((k : Int) - 1) * (p ^ Uout.length * p ^ Uin.length) * (q ^ k * q ^ (2 * t - (Uin.length + Uout.length))) := by
              rw [Int.pow_add]; ac_rfl
        _ = ((k : Int) - 1) * (p ^ Uout.length * p ^ Uin.length) * q ^ (k + (2 * t - (Uin.length + Uout.length))) := by
              rw [Int.pow_add]
        _ = ((k : Int) - 1) * (p ^ Uout.length * p ^ Uin.length) * q ^ ((2 * t - Uout.length) + (k - Uin.length)) := by
              rw [hq_e]
        _ = p ^ Uout.length * q ^ (2 * t - Uout.length) * (((k : Int) - 1) * (p ^ Uin.length * q ^ (k - Uin.length))) := by
              rw [Int.pow_add]; ac_rfl
    · rw [sumRange_eq_sumList_range, ← hP_idx_range, sumList_map, ← sumList_mul_left, ← sumList_mul_left]
      apply sumList_congr; intro u hu
      unfold muBern
      rw [hIJu_len u hu]
      have hr_lt : idxIn P u < k := by rw [← hPlen]; exact hidx_lt hu
      have hUin_u_len : (setUnion Uin [idxIn P u]).length ≤ Uin.length + 1 := by
        have := length_setUnion_add_setInter Uin [idxIn P u]; simp at this; omega
      have hUin_u_le_k : (setUnion Uin [idxIn P u]).length ≤ k := by
        have hle : ∀ {n : Nat} {L : List Nat}, StrictInc L → (∀ x ∈ L, x < n) → L.length ≤ n := by
          intro n; induction n with
          | zero => intro L _ hl; cases L with | nil => exact Nat.le_refl 0 | cons x _ => have := hl x (List.mem_cons_self ..); omega
          | succ n' ihn =>
            intro L hL hl; cases L with | nil => exact Nat.zero_le _ | cons x xs =>
              if hx0 : x = 0 then
                subst hx0; have hp : ∀ y ∈ xs, 0 < y := fun y hy => strictInc_head_lt_mem hL y hy
                have ⟨hL', _⟩ := strictInc_map_pred (strictInc_tail hL) hp
                have hr := ihn hL' (fun y hy => by simp only [List.mem_map] at hy; rcases hy with ⟨z, hz, rfl⟩; have := hl z (List.mem_cons_of_mem 0 hz); have := hp z hz; omega)
                simp only [List.length_map] at hr; simp; omega
              else
                have hp : ∀ y ∈ (x :: xs), 0 < y := fun y hy => by cases List.mem_cons.mp hy with | inl e => subst e; omega | inr hm => have := strictInc_head_lt_mem hL y hm; omega
                have ⟨hL', _⟩ := strictInc_map_pred hL hp
                have hr := ihn hL' (fun y hy => by simp only [List.mem_map] at hy; rcases hy with ⟨z, hz, rfl⟩; have := hl z hz; have := hp z hz; omega)
                simp only [List.length_map] at hr; omega
        exact hle (strictInc_setUnion hUin_si (show StrictInc [idxIn P u] from trivial)) (fun x hx => by
          rcases (mem_setUnion hUin_si (show StrictInc [idxIn P u] from trivial)).mp hx with h1 | h2
          · exact hUin_lt x h1
          · simp at h2; subst h2; exact hr_lt)
      have hcard_tot : (setUnion Uin [idxIn P u]).length + Uout.length ≤ 2 * t := by
        have hcin := length_setUnion_add_setInter (projIn I) (projIn J)
        dsimp only [Uin, Uout] at hcin hcardO hUin_u_len ⊢; omega
      have hq_e : k + (2 * t - ((setUnion Uin [idxIn P u]).length + Uout.length)) =
          (2 * t - Uout.length) + (k - (setUnion Uin [idxIn P u]).length) := by omega
      calc q ^ k * (p ^ ((setUnion Uin [idxIn P u]).length + Uout.length) *
              q ^ (2 * t - ((setUnion Uin [idxIn P u]).length + Uout.length)))
          = (p ^ Uout.length * p ^ (setUnion Uin [idxIn P u]).length) *
            (q ^ k * q ^ (2 * t - ((setUnion Uin [idxIn P u]).length + Uout.length))) := by
              rw [Int.pow_add]; ac_rfl
        _ = (p ^ Uout.length * p ^ (setUnion Uin [idxIn P u]).length) *
            q ^ (k + (2 * t - ((setUnion Uin [idxIn P u]).length + Uout.length))) := by rw [Int.pow_add]
        _ = (p ^ Uout.length * p ^ (setUnion Uin [idxIn P u]).length) *
            q ^ ((2 * t - Uout.length) + (k - (setUnion Uin [idxIn P u]).length)) := by rw [hq_e]
        _ = p ^ Uout.length * q ^ (2 * t - Uout.length) *
            (p ^ (setUnion Uin [idxIn P u]).length * q ^ (k - (setUnion Uin [idxIn P u]).length)) := by
              rw [Int.pow_add]; ac_rfl
  -- Now multiply `quadLocalizing` by `q^k > 0`, substitute `hkey_factor`, swap `outRows` outside,
  -- and apply `localizing_on_cube_psd` for EACH `Tout ∈ outRows`!
  have hscaled : 0 ≤ q ^ k * quadLocalizing k t N P (muBern p q t) v := by
    let inRows := rowsUpTo k (t - 1)
    let wTerm (Tout I : List Nat) : Int :=
      if isSubList Tout (projOut I) then
        v I * p ^ ((projOut I).length - Tout.length) * q ^ (t - I.length) * q ^ (projIn I).length
      else 0
    let cTout (Tout S : List Nat) : Int :=
      sumList (rowsUpTo N (t - 1)) (fun I => if projIn I = S then wTerm Tout I else 0)
    have hprojIn_mem : ∀ I ∈ rowsUpTo N (t - 1), projIn I ∈ inRows := by
      intro I hI
      have ⟨hIsi, _, hIlen⟩ := mem_rowsUpTo_iff.mp hI
      exact mem_rowsUpTo_iff.mpr ⟨hprojIn_si hIsi, hprojIn_lt I, Nat.le_trans (hprojIn_len I) hIlen⟩
    have hgroup : ∀ (Tout : List Nat) (xs : List Bool),
        sumList inRows (fun S => cTout Tout S * indBool S xs) =
        sumList (rowsUpTo N (t - 1)) (fun I => wTerm Tout I * indBool (projIn I) xs) := by
      intro Tout xs
      have h1 : sumList inRows (fun S => cTout Tout S * indBool S xs) =
          sumList inRows (fun S => sumList (rowsUpTo N (t - 1)) (fun I =>
            if projIn I = S then wTerm Tout I * indBool S xs else 0)) := by
        apply sumList_congr; intro S _
        dsimp only [cTout]; rw [← sumList_mul_right]
        apply sumList_congr; intro I _; split <;> simp
      rw [h1, sumList_swap]
      apply sumList_congr; intro I hI
      have hcon : sumList inRows (fun S => if projIn I = S then wTerm Tout I * indBool S xs else 0) =
          sumList inRows (fun S => if S = projIn I then wTerm Tout I * indBool S xs else 0) :=
        sumList_congr (fun S _ => by by_cases h : S = projIn I <;> simp [h, Ne.symm])
      rw [hcon, sumList_single (rowsUpTo_nodup k (t - 1)) (hprojIn_mem I hI)
            (fun S => wTerm Tout I * indBool S xs)]
    have hbern_sumList : ∀ {α : Type} (L : List α) (G : α → List Bool → Int),
        bernExpect k p q (fun xs => sumList L (fun a => G a xs)) =
        sumList L (fun a => bernExpect k p q (fun xs => G a xs)) := by
      intro α L G
      unfold bernExpect
      rw [← cubeSum_sumList]
      exact cubeSum_congr (fun xs _ => (sumList_mul_left (bernWeight p q xs) L (fun a => G a xs)).symm)
    have hmain_eq : q ^ k * quadLocalizing k t N P (muBern p q t) v =
        sumList outRows (fun Tout =>
          p ^ Tout.length * (q - p) ^ Tout.length *
            bernExpect k p q (fun xs =>
              ((k : Int) - 1 - (hammingWeight xs : Int)) *
                (sumList inRows (fun S => cTout Tout S * indBool S xs) *
                 sumList inRows (fun S => cTout Tout S * indBool S xs)))) := by
      -- Expand RHS via `hgroup`, `bernExpect`, and `sumList_swap`, then match `hkey_factor`!
      have hRHS_exp : ∀ Tout : List Nat,
          p ^ Tout.length * (q - p) ^ Tout.length *
            bernExpect k p q (fun xs =>
              ((k : Int) - 1 - (hammingWeight xs : Int)) *
                (sumList inRows (fun S => cTout Tout S * indBool S xs) *
                 sumList inRows (fun S => cTout Tout S * indBool S xs))) =
          sumList (rowsUpTo N (t - 1)) (fun I => sumList (rowsUpTo N (t - 1)) (fun J =>
            v I * v J *
              (if isSubList Tout (projOut I) && isSubList Tout (projOut J) then
                p ^ Tout.length * (q - p) ^ Tout.length *
                  (p ^ ((projOut I).length - Tout.length) * q ^ (t - I.length)) *
                  (p ^ ((projOut J).length - Tout.length) * q ^ (t - J.length)) *
                  q ^ ((projIn I).length + (projIn J).length) *
                  bernExpect k p q (fun xs =>
                    ((k : Int) - 1 - (hammingWeight xs : Int)) *
                      (indBool (projIn I) xs * indBool (projIn J) xs))
              else 0))) := by
        intro Tout
        have hcon_b : bernExpect k p q (fun xs =>
              ((k : Int) - 1 - (hammingWeight xs : Int)) *
                (sumList inRows (fun S => cTout Tout S * indBool S xs) *
                 sumList inRows (fun S => cTout Tout S * indBool S xs))) =
            sumList (rowsUpTo N (t - 1)) (fun I => sumList (rowsUpTo N (t - 1)) (fun J =>
              (wTerm Tout I * wTerm Tout J) *
                bernExpect k p q (fun xs =>
                  ((k : Int) - 1 - (hammingWeight xs : Int)) *
                    (indBool (projIn I) xs * indBool (projIn J) xs)))) := by
          have hc : ∀ xs, xs.length = k →
              ((k : Int) - 1 - (hammingWeight xs : Int)) *
                (sumList inRows (fun S => cTout Tout S * indBool S xs) *
                 sumList inRows (fun S => cTout Tout S * indBool S xs)) =
              sumList (rowsUpTo N (t - 1)) (fun I => sumList (rowsUpTo N (t - 1)) (fun J =>
                (wTerm Tout I * wTerm Tout J) *
                  (((k : Int) - 1 - (hammingWeight xs : Int)) *
                    (indBool (projIn I) xs * indBool (projIn J) xs)))) := by
            intro xs _
            rw [hgroup Tout xs, sumList_sq_eq, ← sumList_mul_left]
            apply sumList_congr; intro I _
            rw [← sumList_mul_left]
            apply sumList_congr; intro J _
            ac_rfl
          rw [bernExpect_congr hc, hbern_sumList]
          apply sumList_congr; intro I _
          rw [hbern_sumList]
          apply sumList_congr; intro J _
          rw [bernExpect_mul_left]
        rw [hcon_b, ← sumList_mul_left]
        apply sumList_congr; intro I _
        rw [← sumList_mul_left]
        apply sumList_congr; intro J _
        dsimp only [wTerm]
        cases isSubList Tout (projOut I) <;> cases isSubList Tout (projOut J)
        · simp
        · simp
        · simp
        · simp only [↓reduceIte, Bool.and_self]
          rw [Int.pow_add]; ac_rfl
      rw [sumList_congr (fun Tout _ => hRHS_exp Tout), sumList_swap]
      unfold quadLocalizing
      rw [← sumList_mul_left]
      apply sumList_congr; intro I hI
      rw [sumList_swap, ← sumList_mul_left]
      apply sumList_congr; intro J hJ
      rw [sumList_mul_left]
      have hkf := hkey_factor hI hJ
      calc q ^ k * (v I * v J * (((k : Int) - 1) * muBern p q t (setUnion I J) -
              sumList P (fun u => muBern p q t (setUnion (setUnion I J) [u]))))
          = v I * v J * (q ^ k * (((k : Int) - 1) * muBern p q t (setUnion I J) -
              sumList P (fun u => muBern p q t (setUnion (setUnion I J) [u])))) := by ac_rfl
        _ = v I * v J * sumList outRows (fun Tout =>
              if isSubList Tout (projOut I) && isSubList Tout (projOut J) then
                p ^ Tout.length * (q - p) ^ Tout.length *
                  (p ^ ((projOut I).length - Tout.length) * q ^ (t - I.length)) *
                  (p ^ ((projOut J).length - Tout.length) * q ^ (t - J.length)) *
                  q ^ ((projIn I).length + (projIn J).length) *
                  bernExpect k p q (fun xs =>
                    ((k : Int) - 1 - (hammingWeight xs : Int)) *
                      (indBool (projIn I) xs * indBool (projIn J) xs))
              else 0) := by rw [hkf]
    rw [hmain_eq]
    apply sumList_nonneg; intro Tout _
    apply Int.mul_nonneg (Int.mul_nonneg (pow_nonneg hp _) (pow_nonneg (by omega) _))
    exact localizing_on_cube_psd ht htk hp hpq hq hbound inRows (cTout Tout) (fun S hS => by
      have ⟨hSsi, hSlt, hSlen⟩ := mem_rowsUpTo_iff.mp hS
      exact ⟨hSsi, hSlt, by omega⟩)
  have hqk_pos : 0 < q ^ k := pow_pos hq k
  have h0 : q ^ k * 0 ≤ q ^ k * quadLocalizing k t N P (muBern p q t) v := by
    rw [Int.mul_zero]; exact hscaled
  exact Int.le_of_mul_le_mul_left h0 hqk_pos

/-! ## Section 5. Universal Super-Critical & Critical-Boundary (`k = 2t`) Linear Blindness Theorems -/

/-- Exact objective sum of `muBern p q t`: `q * sumObj N (muBern p q t) = p * N * q^(2*t)`. -/
theorem sumObj_muBern (N t : Nat) (ht : 1 ≤ t) (p q : Int) :
    q * sumObj N (muBern p q t) = p * (N : Int) * q ^ (2 * t) := by
  unfold sumObj
  have hconst : ∀ i, i < N → muBern p q t [i] = p * q ^ (2 * t - 1) := by
    intro i _; unfold muBern; simp [Int.pow_one]
  rw [sumRange_congr hconst, sumRange_const]
  have heq : 2 * t = (2 * t - 1) + 1 := by omega
  conv => rhs; rw [heq, Int.pow_succ]
  ac_rfl

/-- **HEADLINE THEOREM 2 — SUPER-CRITICAL UNIVERSAL FULL-LOCALIZING LASSERRE LINEAR BLINDNESS (`k ≥ 2t + 1`)**:
    For EVERY Lasserre level `t ≥ 1`, EVERY progression length `k ≥ 2 * t + 1`, and EVERY `N : Nat`:
    `muBern (k - t) k t` satisfies ALL Full Localizing Order-`t` Lasserre constraints
    (`M_t ⪰ 0`, `μ ≥ 0`, `μ(k-AP) = 0`, AND `M_{t-1}(g_P · μ) ⪰ 0` for EVERY `k`-AP `P ⊆ [0, N)`),
    achieving exact density `(k - t) / k`:
      `L_t^{\mathrm{loc}+}(H_k(N)) ≥ ((k - t) / k) * N`! -/
theorem lasserre_supercritical_linear_barrier {t k N : Nat} (ht : 1 ≤ t) (hk : 2 * t + 1 ≤ k) :
    ∃ D : Int, ∃ μ : List Nat → Int,
      FeasibleLocLasserre k t N D μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      (k : Int) * sumObj N μ = ((k - t : Nat) : Int) * (N : Int) * D := by
  let p : Int := ((k - t : Nat) : Int)
  let q : Int := (k : Int)
  refine ⟨q ^ (2 * t), muBern p q t, ?_, ?_, ?_⟩
  · refine ⟨pow_pos (by omega) (2 * t), ?_, ?_, ?_, ?_⟩
    · unfold muBern; simp
    · intro S hSsi _ hSlen hkap
      -- Impossible: a subset of size `≤ 2 * t < k` CANNOT contain a `k`-AP!
      rcases hkap with ⟨a, d, hd, hmem⟩
      have hsub : ∀ x ∈ apList k a d, x ∈ S := by
        intro x hx; rcases mem_apList_iff.mp hx with ⟨i, hi, rfl⟩; exact hmem i hi
      have hcard : (apList k a d).length ≤ S.length :=
        nodup_length_le_of_subset (strictInc_nodup (strictInc_apList hd)) hsub
      rw [apList_length] at hcard
      omega
    · intro v
      exact bernoulli_moment_psd (by omega) (by omega) v
    · intro a d hd hbound v
      exact localizing_bernoulli_psd_all_N ht (by omega) (strictInc_apList hd) (apList_length k a d)
        (fun u hu => by
          rcases mem_apList_iff.mp hu with ⟨i, hi, rfl⟩
          have : i * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega)
          omega)
        (by omega) (by omega) (by omega) (by dsimp [p, q]; rw [Int.mul_comm]; exact Int.le_refl _) v
  · intro S
    unfold muBern
    exact Int.mul_nonneg (pow_nonneg (by omega) _) (pow_nonneg (by omega) _)
  · exact sumObj_muBern N t ht p q

/-- Exact decidable check whether a sorted list `S` IS an exact `k`-AP (`|S| = k` with constant gap `d > 0`). -/
def isExactAP (k : Nat) (S : List Nat) : Bool :=
  match S with
  | a :: b :: _ =>
      if S.length == k && a < b then
        let d := b - a
        S == apList k a d
      else false
  | _ => false

theorem isExactAP_iff {k : Nat} (hk : 2 ≤ k) {S : List Nat} (hsi : StrictInc S) :
    isExactAP k S = true ↔ S.length = k ∧ ContainsKAP k S := by
  constructor
  · intro h
    cases S with
    | nil => simp [isExactAP] at h
    | cons a rest =>
      cases rest with
      | nil => simp [isExactAP] at h
      | cons b rest' =>
        unfold isExactAP at h
        dsimp only at h
        if hcond : ((a :: b :: rest').length == k && a < b) = true then
          rw [ite_eq_left hcond] at h
          have heq : a :: b :: rest' = apList k a (b - a) := beq_iff_eq.mp h
          have ⟨hlen, hab⟩ := Bool.and_eq_true_iff.mp hcond
          refine ⟨beq_iff_eq.mp hlen, a, b - a, by have := decide_eq_true_eq.mp hab; omega, ?_⟩
          intro i hi; rw [heq]; exact mem_apList_iff.mpr ⟨i, hi, rfl⟩
        else
          rw [ite_eq_right hcond] at h; cases h
  · rintro ⟨hlen, a, d, hd, hmem⟩
    -- Since `apList k a d ⊆ S`, both `StrictInc`, and same length `k`, we have `S = apList k a d`!
    have hsub : ∀ x ∈ apList k a d, x ∈ S := by
      intro x hx; rcases mem_apList_iff.mp hx with ⟨i, hi, rfl⟩; exact hmem i hi
    have hEq : S = apList k a d :=
      strictInc_eq_of_subset_le (strictInc_apList hd) hsi hsub (by rw [apList_length]; omega)
    rw [hEq]
    cases k with
    | zero => omega
    | succ k1 =>
      cases k1 with
      | zero => omega
      | succ k2 =>
        have hhead : apList (k2 + 2) a d = a :: (a + d) :: (List.range' 2 k2).map (fun i => a + i * d) := by
          unfold apList
          rw [List.range_eq_range']
          simp [List.range', Nat.zero_mul, Nat.one_mul]
        unfold isExactAP
        rw [hhead]
        have hlt : a < a + d := by omega
        have hsub : a + d - a = d := by omega
        simp [hlt, hsub, ← hhead, apList_length]

/-- Truncated Bernoulli moment vector at the critical boundary `k = 2 * t`:
    sets `μ(S) = 0` on exact `(2 * t)`-APs, preserving `muBern` on every smaller or non-AP subset! -/
def muTrunc2t (p q : Int) (t : Nat) (S : List Nat) : Int :=
  if isExactAP (2 * t) S then 0 else muBern p q t S

/-- **KEY QUADRATIC-DEGREE COMBINATORIAL LEMMA**:
    For ANY `t ≥ 2` and ANY fixed `t`-element sorted subset `I ∈ rowsUpTo N t` (`|I| = t`),
    at most `t * (2 * t - 1)` subsets `J ∈ rowsUpTo N t` satisfy `isExactAP (2 * t) (setUnion I J)`!
    (Proof: `I[0] < I[1]` must land in some pair of slots `0 ≤ s_0 < s_1 < 2 * t`, which UNIQUELY
    determines the step `d`, start `a`, full `(2 * t)`-AP `P`, and complement `J = P \ I`!) -/
theorem critical_ap2t_row_degree_le {N t : Nat} (ht : 2 ≤ t) {I : List Nat}
    (hI : I ∈ rowsUpTo N t) (hIlen : I.length = t) :
    sumList (rowsUpTo N t) (fun J => if isExactAP (2 * t) (setUnion I J) then 1 else 0) ≤
    ((t * (2 * t - 1) : Nat) : Int) := by
  have ⟨hIsi, _, _⟩ := mem_rowsUpTo_iff.mp hI
  cases I with
  | nil => simp at hIlen; omega
  | cons x0 rest0 =>
    cases rest0 with
    | nil => simp at hIlen; omega
    | cons x1 rest1 =>
      have hx01 : x0 < x1 := hIsi.1
      let I0 := x0 :: x1 :: rest1
      -- For every slot pair `(s0, s1)` with `0 ≤ s0 < s1 < 2 * t`, at most ONE `J ∈ rowsUpTo N t`
      -- can have `setUnion I0 J = apList (2*t) a d` with `x0 = a + s0*d` and `x1 = a + s1*d`!
      let hitsSlot (s0 s1 : Nat) (J : List Nat) : Prop :=
        isExactAP (2 * t) (setUnion I0 J) = true ∧
        ∃ a d : Nat, 0 < d ∧ setUnion I0 J = apList (2 * t) a d ∧
          x0 = a + s0 * d ∧ x1 = a + s1 * d
      -- Even simpler: compute the unique candidate `J_cand(s0, s1)` deterministically!
      let candJ (s0 s1 : Nat) : List Nat :=
        let g := s1 - s0
        if g > 0 && (x1 - x0) % g == 0 then
          let d := (x1 - x0) / g
          if s0 * d ≤ x0 then
            let a := x0 - s0 * d
            (apList (2 * t) a d).filter (fun x => !I0.elem x)
          else []
        else []
      -- Show EVERY `J ∈ rowsUpTo N t` with `isExactAP (2 * t) (setUnion I0 J) = true`
      -- equals `candJ s0 s1` for some `0 ≤ s0 < s1 < 2 * t`!
      have hexists_slot : ∀ J ∈ rowsUpTo N t, isExactAP (2 * t) (setUnion I0 J) = true →
          ∃ s0 s1 : Nat, s0 < s1 ∧ s1 < 2 * t ∧ J = candJ s0 s1 := by
        intro J hJ hap
        have ⟨hJsi, _, hJlen⟩ := mem_rowsUpTo_iff.mp hJ
        have hUsi := strictInc_setUnion hIsi hJsi
        have ⟨hUlen, hkap⟩ := (isExactAP_iff (by omega) hUsi).mp hap
        rcases hkap with ⟨a, d, hd, hmem⟩
        -- `setUnion I0 J = apList (2*t) a d` and `|I0| = t`, `|J| ≤ t`, `|I0 ∪ J| = 2*t` forces `|J| = t` and `I0 ∩ J = []`!
        have hcard := length_setUnion_add_setInter I0 J
        have hI0len : I0.length = t := hIlen
        have hInt0 : (setInter I0 J).length = 0 := by rw [hUlen, hI0len] at hcard; omega
        have hdisj : ∀ x, x ∈ I0 → x ∉ J := by
          intro x hxI hxJ
          have hxInt : x ∈ setInter I0 J := (mem_setInter hIsi hJsi).mpr ⟨hxI, hxJ⟩
          have hpos : 0 < (setInter I0 J).length := List.length_pos_of_mem hxInt
          omega
        have hU_eq : setUnion I0 J = apList (2 * t) a d := by
          have hsub : ∀ x ∈ apList (2 * t) a d, x ∈ setUnion I0 J := by
            intro x hx; rcases mem_apList_iff.mp hx with ⟨i, hi, rfl⟩; exact hmem i hi
          exact strictInc_eq_of_subset_le (strictInc_apList hd) hUsi hsub (by rw [apList_length]; omega)
        have hx0_in : x0 ∈ apList (2 * t) a d := by
          rw [← hU_eq]; exact (mem_setUnion hIsi hJsi).mpr (Or.inl (List.mem_cons_self ..))
        have hx1_in : x1 ∈ apList (2 * t) a d := by
          rw [← hU_eq]; exact (mem_setUnion hIsi hJsi).mpr (Or.inl (List.mem_cons_of_mem x0 (List.mem_cons_self ..)))
        rcases mem_apList_iff.mp hx0_in with ⟨s0, hs0, hx0_eq⟩
        rcases mem_apList_iff.mp hx1_in with ⟨s1, hs1, hx1_eq⟩
        have hs01 : s0 < s1 := by
          if hge : s1 ≤ s0 then
            have : s1 * d ≤ s0 * d := Nat.mul_le_mul_right d hge
            omega
          else omega
        refine ⟨s0, s1, hs01, hs1, ?_⟩
        -- Verify `candJ s0 s1 = (apList (2*t) a d).filter (!I0.elem ·) = J`!
        have hdiff : x1 - x0 = (s1 - s0) * d := by
          rw [← hx0_eq, ← hx1_eq, Nat.sub_mul]; omega
        have hg_pos : 0 < s1 - s0 := by omega
        have hmod0 : (x1 - x0) % (s1 - s0) = 0 := by rw [hdiff, Nat.mul_mod_right]
        have hdiv_d : (x1 - x0) / (s1 - s0) = d := by rw [hdiff, Nat.mul_div_cancel_left d hg_pos]
        have hs0d_le : s0 * d ≤ x0 := by omega
        have ha_eq : x0 - s0 * d = a := by omega
        have hcand_eq : candJ s0 s1 = (apList (2 * t) a d).filter (fun x => !I0.elem x) := by
          dsimp only [candJ]
          simp only [hg_pos, decide_true, hmod0, beq_self_eq_true, Bool.and_self, ↓reduceIte,
            hdiv_d, hs0d_le, ha_eq]
        rw [hcand_eq]
        -- Both `J` and `(apList (2*t) a d).filter (!I0.elem ·)` are `StrictInc` with exact same elements!
        have hfilt_si : StrictInc ((apList (2 * t) a d).filter (fun x => !I0.elem x)) := by
          have hfilt : ∀ {L : List Nat} (pred : Nat → Bool), StrictInc L → StrictInc (L.filter pred) := by
            intro L pred; induction L with
            | nil => intro _; trivial
            | cons u us ih =>
              intro hL; simp only [List.filter_cons]
              cases pred u with
              | false => exact ih (strictInc_tail hL)
              | true =>
                have hr := ih (strictInc_tail hL)
                cases hf : us.filter pred with
                | nil => trivial
                | cons b bs =>
                  rw [hf] at hr
                  have hb : b ∈ us.filter pred := by rw [hf]; exact List.mem_cons_self ..
                  exact ⟨strictInc_head_lt_mem hL b (List.mem_filter.mp hb).1, hr⟩
          exact hfilt _ (strictInc_apList hd)
        have heq_mem : ∀ x, x ∈ J ↔ x ∈ (apList (2 * t) a d).filter (fun y => !I0.elem y) := by
          intro x
          rw [List.mem_filter, ← hU_eq, mem_setUnion hIsi hJsi]
          simp only [Bool.not_eq_true']
          constructor
          · intro hxJ
            have hxnotI : x ∉ I0 := fun hxI => hdisj x hxI hxJ
            have helem : I0.elem x = false := by
              cases he : I0.elem x with
              | false => rfl
              | true => exact False.elim (hxnotI (List.elem_iff.mp he))
            exact ⟨Or.inr hxJ, helem⟩
          · rintro ⟨hxI | hxJ, hne⟩
            · have : I0.elem x = true := List.elem_iff.mpr hxI; rw [this] at hne; cases hne
            · exact hxJ
        -- StrictInc lists with identical membership are equal!
        have huniq_si : ∀ {A B : List Nat}, StrictInc A → StrictInc B → (∀ x, x ∈ A ↔ x ∈ B) → A = B := by
          intro A; induction A with
          | nil =>
            intro B _ _ hm
            cases B with | nil => rfl | cons y _ => exact nomatch ((hm y).mpr (List.mem_cons_self ..))
          | cons u us ihu =>
            intro B hA hB hm
            cases B with
            | nil => exact nomatch ((hm u).mp (List.mem_cons_self ..))
            | cons y ys =>
              have huB := (hm u).mp (List.mem_cons_self ..)
              have hyA := (hm y).mpr (List.mem_cons_self ..)
              have huy : u = y := by
                cases List.mem_cons.mp huB with
                | inl e => exact e
                | inr hmu =>
                  cases List.mem_cons.mp hyA with
                  | inl e => exact e.symm
                  | inr hmy =>
                    have h1 := strictInc_head_lt_mem hB u hmu
                    have h2 := strictInc_head_lt_mem hA y hmy
                    omega
              subst huy; congr 1
              apply ihu (strictInc_tail hA) (strictInc_tail hB)
              intro z
              have hzm := hm z
              simp only [List.mem_cons] at hzm
              constructor
              · intro hz
                have hne : z ≠ u := fun e => by subst e; have := strictInc_head_lt_mem hA z hz; omega
                cases hzm.mp (Or.inr hz) with | inl e => exact False.elim (hne e) | inr h => exact h
              · intro hz
                have hne : z ≠ u := fun e => by subst e; have := strictInc_head_lt_mem hB z hz; omega
                cases hzm.mpr (Or.inr hz) with | inl e => exact False.elim (hne e) | inr h => exact h
        exact huniq_si hJsi hfilt_si heq_mem
      -- Upper-bound indicator by double sum over `0 ≤ s0 < s1 < 2 * t` of `[J = candJ s0 s1]`!
      have hpoint : ∀ J ∈ rowsUpTo N t,
          (if isExactAP (2 * t) (setUnion I0 J) then (1 : Int) else 0) ≤
          sumRange (2 * t) (fun s1 => sumRange s1 (fun s0 => if J = candJ s0 s1 then 1 else 0)) := by
        intro J hJ
        if hap : isExactAP (2 * t) (setUnion I0 J) = true then
          rw [ite_eq_left hap]
          obtain ⟨s0, s1, hs01, hs1, hJeq⟩ := hexists_slot J hJ hap
          have h1 : (1 : Int) = sumRange (2 * t) (fun s => if s = s1 then 1 else 0) :=
            (sumRange_single hs1 (fun _ => (1 : Int))).symm
          calc (1 : Int)
              = sumRange (2 * t) (fun s => if s = s1 then 1 else 0) := h1
            _ ≤ sumRange (2 * t) (fun s => sumRange s (fun r => if J = candJ r s then 1 else 0)) := by
              apply sumRange_le; intro s hs
              if hss1 : s = s1 then
                subst hss1; rw [ite_eq_left rfl]
                have h2 : (1 : Int) = sumRange s (fun r => if r = s0 then 1 else 0) :=
                  (sumRange_single hs01 (fun _ => (1 : Int))).symm
                calc (1 : Int)
                    = sumRange s (fun r => if r = s0 then 1 else 0) := h2
                  _ ≤ sumRange s (fun r => if J = candJ r s then 1 else 0) := by
                    apply sumRange_le; intro r hr
                    if hrs0 : r = s0 then
                      subst hrs0; rw [ite_eq_left rfl, ite_eq_left hJeq]; exact Int.le_refl 1
                    else
                      rw [ite_eq_right hrs0]; split <;> omega
              else
                rw [ite_eq_right hss1]
                exact sumRange_nonneg (fun _ _ => by split <;> omega)
        else
          rw [ite_eq_right hap]
          exact sumRange_nonneg (fun _ _ => sumRange_nonneg (fun _ _ => by split <;> omega))
      have hle_sum := sumList_le hpoint
      -- Swap `sumList` inside `sumRange (2 * t)` and `sumRange s1`, bound each by `1` via `sumList_single_le`!
      have hswapL : ∀ (n : Nat) (f : List Nat → Nat → Int),
          sumList (rowsUpTo N t) (fun J => sumRange n (fun s => f J s)) =
          sumRange n (fun s => sumList (rowsUpTo N t) (fun J => f J s)) := by
        intro n f
        induction n with
        | zero => simp [sumRange, sumList_zero]
        | succ m ihm => simp only [sumRange, sumList_add, ihm]
      rw [hswapL] at hle_sum
      have hbound_outer :
          sumRange (2 * t) (fun s1 => sumList (rowsUpTo N t) (fun J => sumRange s1 (fun s0 => if J = candJ s0 s1 then 1 else 0))) ≤
          sumRange (2 * t) (fun s1 => (s1 : Int)) := by
        apply sumRange_le; intro s1 _
        rw [hswapL]
        have hinner := sumRange_le (n := s1)
          (f := fun s0 => sumList (rowsUpTo N t) (fun J => if J = candJ s0 s1 then 1 else 0))
          (g := fun _ => 1)
          (fun s0 _ => sumList_single_le (rowsUpTo_nodup N t) (candJ s0 s1) 1 (by decide))
        rw [sumRange_const, Int.mul_one] at hinner
        exact hinner
      have htri : ∀ m : Nat, 2 * sumRange m (fun i => (i : Int)) = (m : Int) * ((m : Int) - 1) := by
        intro m
        induction m with
        | zero => simp [sumRange]
        | succ r ihr =>
          rw [sumRange_succ, Int.mul_add, ihr, Int.natCast_succ]
          grind
      have h2t : sumRange (2 * t) (fun s1 => (s1 : Int)) = ((t * (2 * t - 1) : Nat) : Int) := by
        have ht2 := htri (2 * t)
        have hmul : ((2 * t : Nat) : Int) * (((2 * t : Nat) : Int) - 1) =
            2 * ((t * (2 * t - 1) : Nat) : Int) := by
          have hsub : ((2 * t - 1 : Nat) : Int) = 2 * (t : Int) - 1 := by omega
          rw [Int.natCast_mul, Int.natCast_mul, hsub]; grind
        rw [hmul] at ht2; omega
      exact Int.le_trans hle_sum (h2t ▸ hbound_outer)

/-- Arithmetic dominance for EVERY `t ≥ 2`: `t * (2 * t - 1) * 2^t ≤ 5^t`! -/
theorem quad_deg_le_pow5 : ∀ t : Nat, 2 ≤ t → t * (2 * t - 1) * 2 ^ t ≤ 5 ^ t := by
  intro t ht
  induction t with
  | zero => omega
  | succ m ih =>
    if hm : m = 1 then
      subst hm; decide
    else
      have hprev := ih (by omega)
      have hstep : (m + 1) * (2 * (m + 1) - 1) * 2 ≤ 5 * (m * (2 * m - 1)) := by
        have h1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
        rw [h1]
        have h2 : (m + 1) * (2 * m + 1) * 2 = 4 * (m * m) + 6 * m + 2 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          have : m * (2 * m) = 2 * (m * m) := by ac_rfl
          rw [this]; omega
        have h3 : 5 * (m * (2 * m - 1)) = 10 * (m * m) - 5 * m := by
          have hm1 : m * (2 * m - 1) + m = 2 * (m * m) := by
            have : m * (2 * m - 1) + m * 1 = m * (2 * m) := by
              rw [← Nat.mul_add]; congr 1; omega
            rw [Nat.mul_one] at this
            have hc : m * (2 * m) = 2 * (m * m) := by ac_rfl
            omega
          omega
        have hm2 : 4 ≤ m * m := by have : 2 * 2 ≤ m * m := Nat.mul_le_mul (by omega) (by omega); exact this
        have hm3 : 2 * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
        omega
      calc (m + 1) * (2 * (m + 1) - 1) * 2 ^ (m + 1)
          = ((m + 1) * (2 * (m + 1) - 1) * 2) * 2 ^ m := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ (5 * (m * (2 * m - 1))) * 2 ^ m := Nat.mul_le_mul_right _ hstep
        _ = 5 * (m * (2 * m - 1) * 2 ^ m) := by ac_rfl
        _ ≤ 5 * 5 ^ m := Nat.mul_le_mul_left 5 hprev
        _ = 5 ^ (m + 1) := by rw [Nat.pow_succ]; ac_rfl

/-- Helper: Cauchy–Schwarz for `-2 * x * y ≤ x^2 + y^2`. -/
private theorem neg_two_mul_le_sq_add_sq (x y : Int) : -(x * x + y * y) ≤ 2 * (x * y) := by
  have h := sq_nonneg (x + y)
  have hexp : (x + y) * (x + y) = x * x + y * y + 2 * (x * y) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]; omega
  omega

private theorem two_mul_le_sq_add_sq (x y : Int) : 2 * (x * y) ≤ x * x + y * y := by
  have h := sq_nonneg (x - y)
  have hexp : (x - y) * (x - y) = x * x + y * y - 2 * (x * y) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]; omega
  omega

/-- **HEADLINE THEOREM 3 — CRITICAL-BOUNDARY (`k = 2 * t`) UNIVERSAL FULL-LOCALIZING LASSERRE BARRIER**:
    For EVERY `t ≥ 2` and EVERY `N : Nat`, `muTrunc2t 2 7 t` satisfies ALL Full Localizing Order-`t`
    Lasserre constraints on `H_{2t}(N)` (including exact `(2t)`-AP vanishing, `M_t ⪰ 0`, `μ ≥ 0`,
    AND EVERY Order-`(t - 1)` `(2t)`-AP localizing matrix `M_{t - 1}(g_P · μ) ⪰ 0`!), achieving
    uniform linear density `2 / 7`:
      `L_t^{\mathrm{loc}+}(H_{2t}(N)) ≥ (2 / 7) * N`  (`∀ t ≥ 2, ∀ N : Nat`)! -/
theorem muTrunc2t_feasible {t N : Nat} (ht : 2 ≤ t) :
    FeasibleLocLasserre (2 * t) t N (7 ^ (2 * t)) (muTrunc2t 2 7 t) := by
  refine ⟨pow_pos (by decide) (2 * t), ?_, ?_, ?_, ?_⟩
  · unfold muTrunc2t isExactAP muBern; simp
  · intro S hSsi _ hSlen hkap
    -- Any `S` with `|S| ≤ 2 * t` containing a `(2 * t)`-AP MUST have `|S| = 2 * t`!
    rcases hkap with ⟨a, d, hd, hmem⟩
    have hsub : ∀ x ∈ apList (2 * t) a d, x ∈ S := by
      intro x hx; rcases mem_apList_iff.mp hx with ⟨i, hi, rfl⟩; exact hmem i hi
    have hcard : (apList (2 * t) a d).length ≤ S.length :=
      nodup_length_le_of_subset (strictInc_nodup (strictInc_apList hd)) hsub
    rw [apList_length] at hcard
    have hlen_eq : S.length = 2 * t := by omega
    have hEX : isExactAP (2 * t) S = true :=
      (isExactAP_iff (by omega) hSsi).mpr ⟨hlen_eq, a, d, hd, hmem⟩
    unfold muTrunc2t; rw [ite_eq_left hEX]
  · -- `moment_psd`: `M_t(muTrunc2t) = M_t(muBern) - 2^(2t) * A_{2t}` ≥ top slack - row_deg * 2^(2t) ≥ 0!
    intro v
    have hslack := bernoulli_moment_top_slack (N := N) (t := t) (p := 2) (q := 7) (by decide) (by decide) v
    have hdiff_eq : quadMoment N t (muBern 2 7 t) v - quadMoment N t (muTrunc2t 2 7 t) v =
        (2 : Int) ^ (2 * t) * sumList (rowsUpTo N t) (fun I => sumList (rowsUpTo N t) (fun J =>
          if isExactAP (2 * t) (setUnion I J) then v I * v J else 0)) := by
      unfold quadMoment
      rw [← sumList_sub, ← sumList_mul_left]
      apply sumList_congr; intro I hI
      rw [← sumList_sub, ← sumList_mul_left]
      apply sumList_congr; intro J hJ
      unfold muTrunc2t
      if hap : isExactAP (2 * t) (setUnion I J) = true then
        rw [ite_eq_left hap, ite_eq_left hap, Int.mul_zero, Int.sub_zero]
        have ⟨hIsi, _, _⟩ := mem_rowsUpTo_iff.mp hI
        have ⟨hJsi, _, _⟩ := mem_rowsUpTo_iff.mp hJ
        have ⟨hUlen, _⟩ := (isExactAP_iff (by omega) (strictInc_setUnion hIsi hJsi)).mp hap
        unfold muBern; rw [hUlen, Nat.sub_self, Int.pow_zero, Int.mul_one]; ac_rfl
      else
        rw [ite_eq_right hap, ite_eq_right hap]; omega
    -- Bound `2 * ∑_{I, J: exactAP} v I * v J ≤ ∑_{I, J: exactAP} (v I^2 + v J^2) = 2 * ∑_{|I|=t} deg(I) * v I^2`!
    have hpert : sumList (rowsUpTo N t) (fun I => sumList (rowsUpTo N t) (fun J =>
          if isExactAP (2 * t) (setUnion I J) then v I * v J else 0)) ≤
        ((t * (2 * t - 1) : Nat) : Int) *
          sumList (rowsUpTo N t) (fun I => if I.length = t then v I * v I else 0) := by
      have h2 : 2 * sumList (rowsUpTo N t) (fun I => sumList (rowsUpTo N t) (fun J =>
            if isExactAP (2 * t) (setUnion I J) then v I * v J else 0)) ≤
          sumList (rowsUpTo N t) (fun I => sumList (rowsUpTo N t) (fun J =>
            if isExactAP (2 * t) (setUnion I J) then v I * v I + v J * v J else 0)) := by
        rw [← sumList_mul_left]
        apply sumList_le; intro I _
        rw [← sumList_mul_left]
        apply sumList_le; intro J _
        split
        · exact two_mul_le_sq_add_sq (v I) (v J)
        · omega
      -- Symmetry `setUnion I J = setUnion J I` on `StrictInc` lists!
      have hunion_symm : ∀ {A B : List Nat}, StrictInc A → StrictInc B → setUnion A B = setUnion B A := by
        intro A B hA hB
        have hAB := strictInc_setUnion hA hB
        have hBA := strictInc_setUnion hB hA
        have hsub1 : ∀ x ∈ setUnion B A, x ∈ setUnion A B := fun x hx =>
          (mem_setUnion hA hB).mpr (((mem_setUnion hB hA).mp hx).symm)
        have hsub2 : ∀ x ∈ setUnion A B, x ∈ setUnion B A := fun x hx =>
          (mem_setUnion hB hA).mpr (((mem_setUnion hA hB).mp hx).symm)
        exact strictInc_eq_of_subset_le hBA hAB hsub1
          (nodup_length_le_of_subset (strictInc_nodup hAB) hsub2)
      have hsymm_split :
          sumList (rowsUpTo N t) (fun I => sumList (rowsUpTo N t) (fun J =>
            if isExactAP (2 * t) (setUnion I J) then v I * v I + v J * v J else 0)) =
          2 * sumList (rowsUpTo N t) (fun I =>
            sumList (rowsUpTo N t) (fun J => if isExactAP (2 * t) (setUnion I J) then 1 else 0) *
              (v I * v I)) := by
        have hadd : sumList (rowsUpTo N t) (fun I => sumList (rowsUpTo N t) (fun J =>
              if isExactAP (2 * t) (setUnion I J) then v I * v I + v J * v J else 0)) =
            sumList (rowsUpTo N t) (fun I => sumList (rowsUpTo N t) (fun J =>
              if isExactAP (2 * t) (setUnion I J) then v I * v I else 0)) +
            sumList (rowsUpTo N t) (fun I => sumList (rowsUpTo N t) (fun J =>
              if isExactAP (2 * t) (setUnion I J) then v J * v J else 0)) := by
          rw [← sumList_add]
          apply sumList_congr; intro I _
          rw [← sumList_add]
          apply sumList_congr; intro J _
          split <;> omega
        rw [hadd]
        have hfirst : sumList (rowsUpTo N t) (fun I => sumList (rowsUpTo N t) (fun J =>
              if isExactAP (2 * t) (setUnion I J) then v I * v I else 0)) =
            sumList (rowsUpTo N t) (fun I =>
              sumList (rowsUpTo N t) (fun J => if isExactAP (2 * t) (setUnion I J) then 1 else 0) * (v I * v I)) := by
          apply sumList_congr; intro I _
          rw [← sumList_mul_right]
          apply sumList_congr; intro J _; split <;> simp
        have hsec : sumList (rowsUpTo N t) (fun I => sumList (rowsUpTo N t) (fun J =>
              if isExactAP (2 * t) (setUnion I J) then v J * v J else 0)) =
            sumList (rowsUpTo N t) (fun I =>
              sumList (rowsUpTo N t) (fun J => if isExactAP (2 * t) (setUnion I J) then 1 else 0) * (v I * v I)) := by
          rw [sumList_swap]
          apply sumList_congr; intro J hJ
          rw [← sumList_mul_right]
          apply sumList_congr; intro I hI
          have ⟨hIsi, _, _⟩ := mem_rowsUpTo_iff.mp hI
          have ⟨hJsi, _, _⟩ := mem_rowsUpTo_iff.mp hJ
          rw [hunion_symm hIsi hJsi]; split <;> simp
        rw [hfirst, hsec]; omega
      have hdeg_le :
          sumList (rowsUpTo N t) (fun I =>
            sumList (rowsUpTo N t) (fun J => if isExactAP (2 * t) (setUnion I J) then 1 else 0) * (v I * v I)) ≤
          ((t * (2 * t - 1) : Nat) : Int) *
            sumList (rowsUpTo N t) (fun I => if I.length = t then v I * v I else 0) := by
        rw [← sumList_mul_left]
        apply sumList_le; intro I hI
        have ⟨hIsi, _, hIlen⟩ := mem_rowsUpTo_iff.mp hI
        if hteq : I.length = t then
          rw [ite_eq_left hteq]
          exact Int.mul_le_mul_of_nonneg_right (critical_ap2t_row_degree_le ht hI hteq) (sq_nonneg _)
        else
          rw [ite_eq_right hteq, Int.mul_zero]
          have hz : sumList (rowsUpTo N t) (fun J => if isExactAP (2 * t) (setUnion I J) then 1 else 0) = 0 := by
            apply sumList_eq_zero; intro J hJ
            have ⟨hJsi, _, hJlen⟩ := mem_rowsUpTo_iff.mp hJ
            if hap : isExactAP (2 * t) (setUnion I J) = true then
              have ⟨hUlen, _⟩ := (isExactAP_iff (by omega) (strictInc_setUnion hIsi hJsi)).mp hap
              have hcard := length_setUnion_add_setInter I J
              omega
            else rw [ite_eq_right hap]
          rw [hz, Int.zero_mul]; exact Int.le_refl 0
      rw [hsymm_split] at h2; omega
    -- Combine `hslack`, `hdiff_eq`, `hpert`, and `quad_deg_le_pow5`!
    have hpow_le : ((t * (2 * t - 1) : Nat) : Int) * (2 : Int) ^ (2 * t) ≤ (2 : Int) ^ t * (7 - 2) ^ t := by
      have hnat := quad_deg_le_pow5 t ht
      have hint : ((t * (2 * t - 1) : Nat) : Int) * (2 : Int) ^ t ≤ (5 : Int) ^ t := by
        exact_mod_cast hnat
      have h2t : (2 : Int) ^ (2 * t) = (2 : Int) ^ t * (2 : Int) ^ t := by
        have : 2 * t = t + t := by omega
        rw [this, Int.pow_add]
      have h5 : (7 - 2 : Int) = 5 := rfl
      rw [h2t, h5]
      have hmul := Int.mul_le_mul_of_nonneg_right hint (pow_nonneg (by decide : (0 : Int) ≤ 2) t)
      calc ((t * (2 * t - 1) : Nat) : Int) * ((2 : Int) ^ t * (2 : Int) ^ t)
          = ((t * (2 * t - 1) : Nat) : Int) * (2 : Int) ^ t * (2 : Int) ^ t := by ac_rfl
        _ ≤ (5 : Int) ^ t * (2 : Int) ^ t := hmul
        _ = (2 : Int) ^ t * (5 : Int) ^ t := by ac_rfl
    have hsum_nn : 0 ≤ sumList (rowsUpTo N t) (fun I => if I.length = t then v I * v I else 0) :=
      sumList_nonneg (fun _ _ => by split; exact sq_nonneg _; exact Int.le_refl 0)
    have hpert_scaled := Int.mul_le_mul_of_nonneg_left hpert (pow_nonneg (by decide : (0 : Int) ≤ 2) (2 * t))
    have hdom := Int.mul_le_mul_of_nonneg_right hpow_le hsum_nn
    have hre : (2 : Int) ^ (2 * t) * (((t * (2 * t - 1) : Nat) : Int) *
          sumList (rowsUpTo N t) (fun I => if I.length = t then v I * v I else 0)) =
        ((t * (2 * t - 1) : Nat) : Int) * (2 : Int) ^ (2 * t) *
          sumList (rowsUpTo N t) (fun I => if I.length = t then v I * v I else 0) := by ac_rfl
    rw [hre] at hpert_scaled
    omega
  · -- `loc_psd`: in `quadLocalizing`, `|I| ≤ t - 1`, `|J| ≤ t - 1`, so `|I ∪ J| ≤ 2t - 2 < 2t`
    -- and `|I ∪ J ∪ {u}| ≤ 2t - 1 < 2t`, so `muTrunc2t = muBern` on EVERY localizing entry!
    intro a d hd hbound v
    have heq_loc : quadLocalizing (2 * t) t N (apList (2 * t) a d) (muTrunc2t 2 7 t) v =
        quadLocalizing (2 * t) t N (apList (2 * t) a d) (muBern 2 7 t) v := by
      unfold quadLocalizing
      apply sumList_congr; intro I hI
      apply sumList_congr; intro J hJ
      have ⟨hIsi, _, hIlen⟩ := mem_rowsUpTo_iff.mp hI
      have ⟨hJsi, _, hJlen⟩ := mem_rowsUpTo_iff.mp hJ
      have hIJlen : (setUnion I J).length ≤ 2 * t - 2 := by
        have := length_setUnion_add_setInter I J; omega
      have hno1 : isExactAP (2 * t) (setUnion I J) = false := by
        cases h : isExactAP (2 * t) (setUnion I J) with
        | false => rfl
        | true =>
          have ⟨hlen, _⟩ := (isExactAP_iff (by omega) (strictInc_setUnion hIsi hJsi)).mp h
          omega
      have hno2 : ∀ u ∈ apList (2 * t) a d, isExactAP (2 * t) (setUnion (setUnion I J) [u]) = false := by
        intro u _
        cases h : isExactAP (2 * t) (setUnion (setUnion I J) [u]) with
        | false => rfl
        | true =>
          have ⟨hlen, _⟩ := (isExactAP_iff (by omega)
            (strictInc_setUnion (strictInc_setUnion hIsi hJsi) (show StrictInc [u] from trivial))).mp h
          have hc := length_setUnion_add_setInter (setUnion I J) [u]
          simp at hc; omega
      congr 1; congr 1
      · unfold muTrunc2t; rw [hno1]; rfl
      · apply sumList_congr; intro u hu; unfold muTrunc2t; rw [hno2 u hu]; rfl
    rw [heq_loc]
    exact localizing_bernoulli_psd_all_N (by omega) (by omega) (strictInc_apList hd)
      (apList_length (2 * t) a d)
      (fun u hu => by
        rcases mem_apList_iff.mp hu with ⟨i, hi, rfl⟩
        have : i * d ≤ (2 * t - 1) * d := Nat.mul_le_mul_right d (by omega)
        omega)
      (by decide) (by decide) (by decide) (by omega) v

theorem muTrunc2t_nonneg (t : Nat) (S : List Nat) : 0 ≤ muTrunc2t 2 7 t S := by
  unfold muTrunc2t muBern
  split
  · exact Int.le_refl 0
  · exact Int.mul_nonneg (pow_nonneg (by decide) _) (pow_nonneg (by decide) _)

theorem lasserre_critical_2t_barrier_all_t {t N : Nat} (ht : 2 ≤ t) :
    ∃ D : Int, ∃ μ : List Nat → Int,
      FeasibleLocLasserre (2 * t) t N D μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      7 * sumObj N μ = 2 * (N : Int) * D := by
  refine ⟨7 ^ (2 * t), muTrunc2t 2 7 t, muTrunc2t_feasible ht, muTrunc2t_nonneg t, ?_⟩
  have hobj : sumObj N (muTrunc2t 2 7 t) = sumObj N (muBern 2 7 t) := by
    unfold sumObj
    apply sumRange_congr; intro i _
    unfold muTrunc2t isExactAP; rfl
  rw [hobj]
  exact sumObj_muBern N t (by omega) 2 7

/-- **COROLLARY (`k = 4, t = 2`):** `L_2^{\mathrm{loc}+}(H_4(N)) ≥ (2 / 7) * N` for ALL `N : Nat`! -/
theorem lasserre_k4_t2_sharp_2_over_7 (N : Nat) :
    ∃ D : Int, ∃ μ : List Nat → Int,
      FeasibleLocLasserre 4 2 N D μ ∧
      (∀ S : List Nat, 0 ≤ μ S) ∧
      7 * sumObj N μ = 2 * (N : Int) * D :=
  lasserre_critical_2t_barrier_all_t (t := 2) (N := N) (by decide)

/-- **NEGATIVE SHARPNESS / TAMPER CONTROL 1 (`k = 4, t = 2, α = 51/100 > 1/2`):**
    Even slightly above the exact Krawtchouk threshold `1/2`, the localizing form becomes strictly negative! -/
theorem sharpness_control_k4_t2_fails :
    ∃ u : Nat → Int, jacobiForm 4 51 100 1 u < 0 :=
  krawtchouk_jacobi_neg (k := 4) (t := 2) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **NEGATIVE SHARPNESS / TAMPER CONTROL 2 (`k = 5, t = 2, α = 61/100 > 3/5`):** -/
theorem sharpness_control_k5_t2_fails :
    ∃ u : Nat → Int, jacobiForm 5 61 100 1 u < 0 :=
  krawtchouk_jacobi_neg (k := 5) (t := 2) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **NEGATIVE SHARPNESS / TAMPER CONTROL 3 (`k = 6, t = 3, α = 51/100 > 1/2`):** -/
theorem sharpness_control_k6_t3_fails :
    ∃ u : Nat → Int, jacobiForm 6 51 100 2 u < 0 :=
  krawtchouk_jacobi_neg (k := 6) (t := 3) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **NON-VACUITY WITNESS (`N = 100, k = 4, t = 2`):** -/
theorem lasserre_k4_t2_nonvacuity :
    FeasibleLocLasserre 4 2 100 2401 (muTrunc2t 2 7 2) ∧
    7 * sumObj 100 (muTrunc2t 2 7 2) = 2 * 100 * 2401 := by
  have hfeas : FeasibleLocLasserre (2 * 2) 2 100 (7 ^ (2 * 2)) (muTrunc2t 2 7 2) :=
    muTrunc2t_feasible (t := 2) (N := 100) (by decide)
  have hobj : sumObj 100 (muTrunc2t 2 7 2) = sumObj 100 (muBern 2 7 2) := by
    unfold sumObj; apply sumRange_congr; intro i _; unfold muTrunc2t isExactAP; rfl
  refine ⟨hfeas, ?_⟩
  rw [hobj, sumObj_muBern 100 2 (by decide) 2 7]; decide

end LasserreLocalizingExact
