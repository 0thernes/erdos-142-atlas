/-!
# Exact All-`k` Round-1 Sherali-Adams Limit and Sharp Universal Round-`r` Barrier on `k`-AP Hypergraphs

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, standard-axiom-only Lean 4.35.0 proof
of two general theorems advancing **Open Problem `Q7`** and generalizing **P1 Theorem 5.10** (`4/7`
at `k = 3`) to **every** arithmetic progression length `k ≥ 3` and **every** Sherali-Adams round `r ≥ 0`:

## Theorem 1 (`sa1_exact_limit_all_k`): Exact All-`k` Round-1 Sherali-Adams Asymptotic Limit

For EVERY `k ≥ 3`:
```
lim_{N → ∞} SA_1(H_k(N)) / N = (k - 1)^2 / (k^2 - k + 1).
```
Explicitly: `4/7` (`k=3`), `9/13` (`k=4`), `16/21` (`k=5`), `25/31` (`k=6`), ...
Proved unconditionally via an exact feasible symmetric witness for all `N` plus a 2-template
shift-invariant affine dual averaged over the `(k - 1)`-dimensional multiplicative Følner box
`ms = [2, 3, ..., k]`, with explicit threshold `N₀(k, m) = 3 * k^3 * (k!)^(2 * m)`.

## Theorem 2 (`sa_round_r_sharp_lower_all_k`): Strictly Sharper Universal Round-`r` SA Barrier

For EVERY `k ≥ 3`, EVERY Sherali-Adams round `r ≥ 0`, and EVERY `N : Nat`, the symmetric
pseudo-distribution with denominator `D(k, r) = (k - 1) * C(r + k - 1, k - 1) + 1` and moments
`Y(t) = (k - 1) * C(r + k - 1 - t, k - 1 - t)` (`1 ≤ t ≤ k - 1`), `Y(t) = 0` (`t ≥ k`),
satisfies FULL Round-`r` Sherali-Adams feasibility `SARoundFeasible k r N D y` with density:
```
SA_r(H_k(N)) / N  ≥  (k - 1) * C(r + k - 2, k - 2) / ((k - 1) * C(r + k - 1, k - 1) + 1).
```
- **Strictly dominates** `(k - 1) / (r + k)` for every `k ≥ 3, r ≥ 1` (`sa_round_r_strictly_beats_naive`).
- Specializes at `k = 3` to `2 * (r + 1) / (r^2 + 3 * r + 3)` (`2/3, 4/7, 6/13, 8/21, ...`).
- Matches the exact asymptotic limits at `r = 0`, `r = 1` (all `k ≥ 3`), and `r = 2, k = 3` (`6/13`).
-/

namespace SAHierarchyExact

/-! ## Section 1. Finite Integer Sums and Multiplicative Følner Boxes -/

def sumR : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumR n f + f n

private theorem sumR_congr {n : Nat} {f g : Nat → Int}
    (h : ∀ i, i < n → f i = g i) : sumR n f = sumR n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumR]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

private theorem sumR_add_fn (n : Nat) (f g : Nat → Int) :
    sumR n (fun i => f i + g i) = sumR n f + sumR n g := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumR, ih]; omega

private theorem sumR_sub_fn (n : Nat) (f g : Nat → Int) :
    sumR n (fun i => f i - g i) = sumR n f - sumR n g := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumR, ih]; omega

private theorem sumR_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumR n (fun i => c * f i) = c * sumR n f := by
  induction n with
  | zero => simp [sumR]
  | succ m ih => simp only [sumR, ih, Int.mul_add]

private theorem sumR_const_val (n : Nat) (c : Int) :
    sumR n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumR]
  | succ m ih =>
    simp only [sumR, ih, Int.natCast_add]
    have h1 : ((1 : Nat) : Int) = 1 := rfl
    rw [h1, Int.add_mul, Int.one_mul]

private theorem sumR_nonneg {n : Nat} {f : Nat → Int}
    (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ sumR n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    simp only [sumR]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h m (Nat.lt_succ_self m)
    omega

private theorem sumR_le_sumR {n : Nat} {f g : Nat → Int}
    (h : ∀ i, i < n → f i ≤ g i) : sumR n f ≤ sumR n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ m ih =>
    simp only [sumR]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h m (Nat.lt_succ_self m)
    omega

private theorem sumR_bounds_const {n : Nat} {f : Nat → Int} {lo hi : Int}
    (h : ∀ i, i < n → lo ≤ f i ∧ f i ≤ hi) :
    (n : Int) * lo ≤ sumR n f ∧ sumR n f ≤ (n : Int) * hi := by
  constructor
  · rw [← sumR_const_val n lo]
    exact sumR_le_sumR (fun i hlt => (h i hlt).1)
  · rw [← sumR_const_val n hi]
    exact sumR_le_sumR (fun i hlt => (h i hlt).2)

private theorem sumR_add (a b : Nat) (f : Nat → Int) :
    sumR (a + b) f = sumR a f + sumR b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumR]
  | succ m ih =>
    rw [Nat.add_succ]
    simp only [sumR, ih]
    omega

private theorem sumR_succ_shift (n : Nat) (f : Nat → Int) :
    sumR (n + 1) f = f 0 + sumR n (fun i => f (i + 1)) := by
  have h := sumR_add 1 n f
  rw [Nat.add_comm 1 n] at h
  rw [h]
  simp only [sumR, Int.zero_add]
  congr 1
  exact sumR_congr (fun i _ => by rw [Nat.add_comm])

private theorem sumR_rev (n : Nat) (f : Nat → Int) :
    sumR n (fun i => f (n - 1 - i)) = sumR n f := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [sumR_succ_shift m (fun i => f (m + 1 - 1 - i))]
    have h0 : f (m + 1 - 1 - 0) = f m := by congr 1
    have htail : sumR m (fun i => f (m + 1 - 1 - (i + 1))) = sumR m (fun i => f (m - 1 - i)) :=
      sumR_congr (fun i _ => by congr 1; omega)
    rw [h0, htail, ih]
    simp only [sumR]
    omega

private theorem sumR_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumR m (fun i => sumR n (fun j => f i j)) =
      sumR n (fun j => sumR m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumR]
    rw [sumR_const_val n 0, Int.mul_zero]
  | succ m ih =>
    simp only [sumR, ih, sumR_add_fn]

private theorem sumR_telescope_up (n : Nat) (g : Nat → Int) :
    sumR n (fun i => g (i + 1) - g i) = g n - g 0 := by
  induction n with
  | zero => simp [sumR]
  | succ m ih => simp only [sumR, ih]; omega

private theorem sumR_shift_window_bounds {N W off : Nat} {D : Int} {f : Nat → Int}
    (hW : W ≤ N) (hoff : off ≤ W)
    (hlo : ∀ i, 0 ≤ f i) (hhi : ∀ i, f i ≤ D) :
    sumR N f - (W : Int) * D ≤ sumR (N - W) (fun t => f (t + off)) ∧
    sumR (N - W) (fun t => f (t + off)) ≤ sumR N f := by
  have hsplit : N = off + (N - W) + (W - off) := by omega
  have h1 := sumR_add (off + (N - W)) (W - off) f
  rw [sumR_add off (N - W) f] at h1
  rw [← hsplit] at h1
  have hmid : sumR (N - W) (fun i => f (off + i)) = sumR (N - W) (fun t => f (t + off)) :=
    sumR_congr (fun t _ => by rw [Nat.add_comm])
  rw [hmid] at h1
  have hb_pre := sumR_bounds_const (n := off) (f := f) (lo := 0) (hi := D)
    (fun i _ => ⟨hlo i, hhi i⟩)
  have hb_post := sumR_bounds_const (n := W - off) (f := fun i => f (off + (N - W) + i))
    (lo := 0) (hi := D) (fun i _ => ⟨hlo _, hhi _⟩)
  have hsum_w : (off : Int) * D + ((W - off : Nat) : Int) * D = (W : Int) * D := by
    rw [← Int.add_mul]
    have : (off : Int) + ((W - off : Nat) : Int) = (W : Int) := by omega
    rw [this]
  rw [Int.mul_zero] at hb_pre hb_post
  omega

/-- Product of a list of natural numbers. -/
def listProd : List Nat → Nat
  | [] => 1
  | m :: ms => m * listProd ms

/-- Recursive multi-dimensional multiplicative Følner sum over step multipliers `ms`. -/
def folnerSum (L : Nat) : List Nat → Nat → (Nat → Int) → Int
  | [], s, f => f s
  | m :: ms, s, f => sumR L (fun e => folnerSum L ms (s * m ^ e) f)

private theorem folnerSum_congr (L : Nat) (ms : List Nat) (s : Nat) {f g : Nat → Int}
    (h : ∀ x, f x = g x) : folnerSum L ms s f = folnerSum L ms s g := by
  induction ms generalizing s with
  | nil => exact h s
  | cons m rest ih =>
    simp only [folnerSum]
    exact sumR_congr (fun e _ => ih (s * m ^ e))

private theorem folnerSum_add (L : Nat) (ms : List Nat) (s : Nat) (f g : Nat → Int) :
    folnerSum L ms s (fun x => f x + g x) = folnerSum L ms s f + folnerSum L ms s g := by
  induction ms generalizing s with
  | nil => rfl
  | cons m rest ih =>
    simp only [folnerSum]
    rw [sumR_congr (fun e _ => ih (s * m ^ e)), sumR_add_fn]

private theorem folnerSum_sub (L : Nat) (ms : List Nat) (s : Nat) (f g : Nat → Int) :
    folnerSum L ms s (fun x => f x - g x) = folnerSum L ms s f - folnerSum L ms s g := by
  induction ms generalizing s with
  | nil => rfl
  | cons m rest ih =>
    simp only [folnerSum]
    rw [sumR_congr (fun e _ => ih (s * m ^ e)), sumR_sub_fn]

private theorem folnerSum_mul_left (L : Nat) (ms : List Nat) (s : Nat) (c : Int) (f : Nat → Int) :
    folnerSum L ms s (fun x => c * f x) = c * folnerSum L ms s f := by
  induction ms generalizing s with
  | nil => rfl
  | cons m rest ih =>
    simp only [folnerSum]
    rw [sumR_congr (fun e _ => ih (s * m ^ e)), sumR_mul_left]

private theorem folnerSum_sumR (L : Nat) (ms : List Nat) (s n : Nat) (f : Nat → Nat → Int) :
    folnerSum L ms s (fun x => sumR n (fun i => f i x)) =
      sumR n (fun i => folnerSum L ms s (fun x => f i x)) := by
  induction n with
  | zero =>
    simp only [sumR]
    clear f
    induction ms generalizing s with
    | nil => rfl
    | cons m rest ih =>
      simp only [folnerSum]
      rw [sumR_congr (fun e _ => ih (s * m ^ e)), sumR_const_val, Int.mul_zero]
  | succ k ih =>
    simp only [sumR]
    rw [folnerSum_add, ih]

private theorem folnerSum_const (L : Nat) (ms : List Nat) (s : Nat) (c : Int) :
    folnerSum L ms s (fun _ => c) = ((L ^ ms.length : Nat) : Int) * c := by
  induction ms generalizing s with
  | nil => simp [folnerSum]
  | cons m rest ih =>
    simp only [folnerSum, List.length_cons, Nat.pow_succ]
    rw [sumR_congr (fun e _ => ih (s * m ^ e)), sumR_const_val, Int.natCast_mul]
    ac_rfl

private theorem folnerSum_shift_mul (L : Nat) (ms : List Nat) (a s : Nat) (f : Nat → Int) :
    folnerSum L ms s (fun x => f (a * x)) = folnerSum L ms (a * s) f := by
  induction ms generalizing s with
  | nil => rfl
  | cons m rest ih =>
    simp only [folnerSum]
    exact sumR_congr (fun e _ => by
      rw [ih (s * m ^ e)]
      congr 1
      ac_rfl)

private theorem folnerSum_bounds (L : Nat) (ms : List Nat) (s : Nat) {P : Nat → Int} {B : Int}
    (hP : ∀ x, 0 ≤ P x ∧ P x ≤ B) :
    0 ≤ folnerSum L ms s P ∧ folnerSum L ms s P ≤ ((L ^ ms.length : Nat) : Int) * B := by
  induction ms generalizing s with
  | nil =>
    simp only [folnerSum, List.length_nil, Nat.pow_zero]
    have h1 : ((1 : Nat) : Int) * B = B := Int.one_mul B
    rw [h1]
    exact hP s
  | cons m rest ih =>
    simp only [folnerSum, List.length_cons, Nat.pow_succ]
    have hb := sumR_bounds_const (n := L) (f := fun e => folnerSum L rest (s * m ^ e) P)
      (lo := 0) (hi := ((L ^ rest.length : Nat) : Int) * B) (fun e _ => ih (s * m ^ e))
    rw [Int.mul_zero] at hb
    refine ⟨hb.1, ?_⟩
    have heq : (L : Int) * (((L ^ rest.length : Nat) : Int) * B) =
        ((L ^ rest.length * L : Nat) : Int) * B := by
      rw [Int.natCast_mul]; ac_rfl
    omega

private theorem pow_pos_of_pos {m : Nat} (hm : 1 ≤ m) (e : Nat) : 1 ≤ m ^ e := by
  induction e with
  | zero => exact Nat.le_refl 1
  | succ n ih =>
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul ih hm

private theorem pow_mono_of_pos {m : Nat} (hm : 1 ≤ m) {a b : Nat} (hab : a ≤ b) :
    m ^ a ≤ m ^ b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [Nat.pow_succ]
    calc m ^ a ≤ m ^ _ := ih
      _ = m ^ _ * 1 := (Nat.mul_one _).symm
      _ ≤ m ^ _ * m := Nat.mul_le_mul_left _ hm

private theorem folnerSum_le_bounded (L : Nat) (ms : List Nat) (s : Nat)
    (hms : ∀ m ∈ ms, 1 ≤ m) (hs : 1 ≤ s) {f g : Nat → Int}
    (hfg : ∀ x, 1 ≤ x → x ≤ s * (listProd ms) ^ L → f x ≤ g x) :
    folnerSum L ms s f ≤ folnerSum L ms s g := by
  induction ms generalizing s with
  | nil =>
    simp only [folnerSum, listProd, Nat.one_pow, Nat.mul_one] at *
    exact hfg s hs (Nat.le_refl s)
  | cons m rest ih =>
    simp only [folnerSum]
    have hm : 1 ≤ m := hms m (List.mem_cons_self)
    have hrest : ∀ r ∈ rest, 1 ≤ r := fun r hr => hms r (List.mem_cons_of_mem m hr)
    exact sumR_le_sumR (fun e he => by
      have hs' : 1 ≤ s * m ^ e := Nat.mul_le_mul hs (pow_pos_of_pos hm e)
      refine ih (s * m ^ e) hrest hs' (fun x hx1 hx2 => hfg x hx1 ?_)
      have hme : m ^ e ≤ m ^ L := pow_mono_of_pos hm (Nat.le_of_lt he)
      have hmul : s * m ^ e * (listProd rest) ^ L ≤ s * m ^ L * (listProd rest) ^ L :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left s hme)
      have hprod : s * (listProd (m :: rest)) ^ L = s * m ^ L * (listProd rest) ^ L := by
        simp only [listProd, Nat.mul_pow]
        ac_rfl
      omega)

/-- **Exact Multi-Dimensional Telescoping Lemma**:
    If `m ∈ ms` and `0 ≤ P x ≤ B` for all `x`, summing `P(m * x) - P(x)` over the Følner box
    `folnerSum L ms s` collapses along coordinate `m` to at most `± L^(ms.length - 1) * B`. -/
private theorem folnerSum_telescope (L : Nat) (ms : List Nat) (s m : Nat) (hm : m ∈ ms)
    {P : Nat → Int} {B : Int} (hP : ∀ x, 0 ≤ P x ∧ P x ≤ B) :
    -(((L ^ (ms.length - 1) : Nat) : Int) * B) ≤ folnerSum L ms s (fun x => P (m * x) - P x) ∧
    folnerSum L ms s (fun x => P (m * x) - P x) ≤ ((L ^ (ms.length - 1) : Nat) : Int) * B := by
  induction ms generalizing s with
  | nil => cases hm
  | cons m' rest ih =>
    simp only [folnerSum]
    cases hm with
    | head =>
      have hstep : ∀ e, e < L →
          folnerSum L rest (s * m ^ e) (fun x => P (m * x) - P x) =
            folnerSum L rest (s * m ^ (e + 1)) P - folnerSum L rest (s * m ^ e) P := by
        intro e _
        rw [folnerSum_sub, folnerSum_shift_mul]
        have heq : m * (s * m ^ e) = s * m ^ (e + 1) := by
          rw [Nat.pow_succ]; ac_rfl
        rw [heq]
      rw [sumR_congr hstep, sumR_telescope_up L (fun e => folnerSum L rest (s * m ^ e) P)]
      have hbL := folnerSum_bounds L rest (s * m ^ L) hP
      have hb0 := folnerSum_bounds L rest (s * m ^ 0) hP
      simp only [List.length_cons, Nat.add_sub_cancel]
      omega
    | tail _ hmem =>
      have hlen_pos : 1 ≤ rest.length := by
        cases rest with
        | nil => cases hmem
        | cons _ _ => simp
      have hinner : ∀ e, e < L →
          -(((L ^ (rest.length - 1) : Nat) : Int) * B) ≤
            folnerSum L rest (s * m' ^ e) (fun x => P (m * x) - P x) ∧
          folnerSum L rest (s * m' ^ e) (fun x => P (m * x) - P x) ≤
            ((L ^ (rest.length - 1) : Nat) : Int) * B :=
        fun e _ => ih (s * m' ^ e) hmem
      have hb := sumR_bounds_const hinner
      have hpow_nat : L * L ^ (rest.length - 1) = L ^ ((m' :: rest).length - 1) := by
        simp only [List.length_cons, Nat.add_sub_cancel]
        have hlen : rest.length = (rest.length - 1) + 1 := by omega
        have h1 : L ^ ((rest.length - 1) + 1) = L ^ (rest.length - 1) * L := Nat.pow_succ L _
        rw [← hlen] at h1
        rw [h1, Nat.mul_comm]
      have hpow : (L : Int) * (((L ^ (rest.length - 1) : Nat) : Int) * B) =
          ((L ^ ((m' :: rest).length - 1) : Nat) : Int) * B := by
        rw [← Int.mul_assoc, ← Int.natCast_mul, hpow_nat]
      have hpow_neg : (L : Int) * (-(((L ^ (rest.length - 1) : Nat) : Int) * B)) =
          -(((L ^ ((m' :: rest).length - 1) : Nat) : Int) * B) := by
        rw [Int.mul_neg, hpow]
      rw [hpow_neg, hpow] at hb
      exact hb

private theorem sumR_pow_le {m : Nat} (hm : 2 ≤ m) (L : Nat) :
    sumR L (fun e => ((m ^ e : Nat) : Int)) ≤ ((m ^ L : Nat) : Int) := by
  induction L with
  | zero => simp [sumR]
  | succ n ih =>
    simp only [sumR, Nat.pow_succ, Int.natCast_mul]
    have hpos : (0 : Int) ≤ ((m ^ n : Nat) : Int) := Int.natCast_nonneg _
    have h2m : (2 : Int) ≤ (m : Int) := by omega
    have hmul : ((m ^ n : Nat) : Int) * 2 ≤ ((m ^ n : Nat) : Int) * (m : Int) :=
      Int.mul_le_mul_of_nonneg_left h2m hpos
    omega

private theorem folnerSum_id_le (L : Nat) (ms : List Nat) (s : Nat)
    (hms : ∀ m ∈ ms, 2 ≤ m) :
    folnerSum L ms s (fun x => (x : Int)) ≤ (s : Int) * ((listProd ms ^ L : Nat) : Int) := by
  induction ms generalizing s with
  | nil => simp [folnerSum, listProd]
  | cons m rest ih =>
    simp only [folnerSum]
    have hm : 2 ≤ m := hms m (List.mem_cons_self)
    have hrest : ∀ r ∈ rest, 2 ≤ r := fun r hr => hms r (List.mem_cons_of_mem m hr)
    have h1 : sumR L (fun e => folnerSum L rest (s * m ^ e) (fun x => (x : Int))) ≤
        sumR L (fun e => ((s * m ^ e : Nat) : Int) * ((listProd rest ^ L : Nat) : Int)) :=
      sumR_le_sumR (fun e _ => ih (s * m ^ e) hrest)
    have hfac : sumR L (fun e => ((s * m ^ e : Nat) : Int) * ((listProd rest ^ L : Nat) : Int)) =
        ((s : Int) * ((listProd rest ^ L : Nat) : Int)) * sumR L (fun e => ((m ^ e : Nat) : Int)) := by
      rw [← sumR_mul_left]
      exact sumR_congr (fun e _ => by rw [Int.natCast_mul]; ac_rfl)
    rw [hfac] at h1
    have hnn : 0 ≤ (s : Int) * ((listProd rest ^ L : Nat) : Int) :=
      Int.mul_nonneg (Int.natCast_nonneg s) (Int.natCast_nonneg _)
    have h2 := Int.mul_le_mul_of_nonneg_left (sumR_pow_le hm L) hnn
    have hprod : (s : Int) * ((listProd rest ^ L : Nat) : Int) * ((m ^ L : Nat) : Int) =
        (s : Int) * ((listProd (m :: rest) ^ L : Nat) : Int) := by
      simp only [listProd, Nat.mul_pow, Int.natCast_mul]
      ac_rfl
    omega

/-! ## Section 2. General-`k` Round-1 Sherali-Adams (`SA1Feasible`) and Exact Limit `(k-1)^2/(k^2-k+1)` -/

/-- Full Round-1 Sherali-Adams LP relaxation of the `k`-AP hypergraph `H_k(N)` scaled by `D > 0`. -/
structure SA1Feasible (k N D : Nat) (y1 : Nat → Int) (y2 : Nat → Nat → Int) : Prop where
  D_pos : 0 < D
  y1_bounds : ∀ i, i < N → 0 ≤ y1 i ∧ y1 i ≤ (D : Int)
  y2_bounds : ∀ i j, i < N → j < N → 0 ≤ y2 i j ∧ y2 i j ≤ y1 i ∧ y2 i j ≤ y1 j
  y2_symm : ∀ i j, i < N → j < N → y2 i j = y2 j i
  y2_diag : ∀ i, i < N → y2 i i = y1 i
  y2_pair_00 : ∀ i j, i < N → j < N → y1 i + y1 j - y2 i j ≤ (D : Int)
  ap_lift1 : ∀ a d v, 0 < d → a + (k - 1) * d < N → v < N →
    0 ≤ ((k - 1 : Nat) : Int) * y1 v - sumR k (fun j => y2 (a + j * d) v)
  ap_lift0 : ∀ a d v, 0 < d → a + (k - 1) * d < N → v < N →
    0 ≤ ((k - 1 : Nat) : Int) * (D : Int) - ((k - 1 : Nat) : Int) * y1 v
        - sumR k (fun j => y1 (a + j * d)) + sumR k (fun j => y2 (a + j * d) v)

def Y1 (N : Nat) (y1 : Nat → Int) (i : Nat) : Int :=
  if i < N then y1 i else 0

def Y2 (N : Nat) (y2 : Nat → Nat → Int) (i j : Nat) : Int :=
  if i < N ∧ j < N then y2 i j else 0

def sumY1 (N : Nat) (y1 : Nat → Int) : Int :=
  sumR N (Y1 N y1)

def Psum (N : Nat) (y2 : Nat → Nat → Int) (d : Nat) : Int :=
  sumR N (fun t => Y2 N y2 t (t + d))

/-! ### 2.1 Exact Lower Bound Witness for ALL `k ≥ 3` and ALL `N` -/

def sa1D (k : Nat) : Nat := k * k - k + 1
def sa1Y1 (k : Nat) (_ : Nat) : Int := (((k - 1) * (k - 1) : Nat) : Int)
def sa1Y2 (k : Nat) (i j : Nat) : Int :=
  if i = j then (((k - 1) * (k - 1) : Nat) : Int) else (((k - 1) * (k - 2) : Nat) : Int)

private def countHits (k a d v : Nat) : Nat :=
  match k with
  | 0 => 0
  | n + 1 => countHits n a d v + if a + n * d = v then 1 else 0

private theorem countHits_zero_below (a d n : Nat) (hd : 0 < d) :
    ∀ m, m ≤ n → countHits m a d (a + n * d) = 0 := by
  intro m hm
  induction m with
  | zero => rfl
  | succ j ih =>
    simp only [countHits, ih (Nat.le_of_lt hm)]
    have hlt : j * d < n * d := Nat.mul_lt_mul_of_pos_right hm hd
    have hne : j * d ≠ n * d := Nat.ne_of_lt hlt
    simp [hne]

private theorem countHits_le_one (k a d v : Nat) (hd : 0 < d) :
    countHits k a d v ≤ 1 := by
  induction k with
  | zero => exact Nat.zero_le 1
  | succ n ih =>
    simp only [countHits]
    by_cases hhit : a + n * d = v
    · rw [← hhit]
      simp only [↓reduceIte]
      rw [countHits_zero_below a d n hd n (Nat.le_refl n)]
      exact Nat.le_refl 1
    · simp only [hhit, ↓reduceIte, Nat.add_zero]
      exact ih

private theorem sumR_sa1Y2 (k a d v : Nat) (hk : 3 ≤ k) :
    sumR k (fun j => sa1Y2 k (a + j * d) v) =
      ((k : Int) * (((k - 1) * (k - 2) : Nat) : Int))
      + ((countHits k a d v : Nat) : Int) * ((k - 1 : Nat) : Int) := by
  have hdiff : (((k - 1) * (k - 1) : Nat) : Int) =
      (((k - 1) * (k - 2) : Nat) : Int) + ((k - 1 : Nat) : Int) := by
    have h1 : (k - 1) * (k - 1) = (k - 1) * (k - 2) + (k - 1) := by
      have hk1 : k - 1 = (k - 2) + 1 := by omega
      have hmul : (k - 1) * ((k - 2) + 1) = (k - 1) * (k - 2) + (k - 1) := by
        rw [Nat.mul_add, Nat.mul_one]
      rw [← hk1] at hmul
      exact hmul
    rw [h1, Int.natCast_add]
  have hstep : ∀ n, sumR n (fun j => sa1Y2 k (a + j * d) v) =
      ((n : Int) * (((k - 1) * (k - 2) : Nat) : Int))
      + ((countHits n a d v : Nat) : Int) * ((k - 1 : Nat) : Int) := by
    intro n
    induction n with
    | zero => simp [sumR, countHits]
    | succ m ih =>
      simp only [sumR, countHits, ih]
      simp only [sa1Y2]
      have h1 : ((1 : Nat) : Int) = 1 := rfl
      by_cases hhit : a + m * d = v
      · simp only [hhit, ↓reduceIte, Int.natCast_add, h1]
        rw [Int.add_mul, Int.one_mul, Int.add_mul, Int.one_mul, hdiff]
        omega
      · simp only [hhit, ↓reduceIte, Nat.add_zero, Int.natCast_add, h1]
        rw [Int.add_mul, Int.one_mul]
        omega
  exact hstep k

/-- **Exact Round-1 Lower Bound for ALL `k ≥ 3` and ALL `N`**:
    `SA_1(H_k(N)) ≥ ((k - 1)^2 / (k^2 - k + 1)) * N`. -/
theorem sa1_lower_all_k (k N : Nat) (hk : 3 ≤ k) :
    SA1Feasible k N (sa1D k) (sa1Y1 k) (sa1Y2 k) ∧
    sumY1 N (sa1Y1 k) = (((k - 1) * (k - 1) : Nat) : Int) * (N : Int) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  have hD : (sa1D (m + 3) : Int) = (m : Int) * (m : Int) + 5 * (m : Int) + 7 := by
    unfold sa1D
    have h1 : (m + 3) * (m + 3) - (m + 3) + 1 = m * m + 5 * m + 7 := by
      have : (m + 3) * (m + 3) = m * m + 6 * m + 9 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      omega
    rw [h1]
    simp only [Int.natCast_add, Int.natCast_mul]
    omega
  have hY1 : (((m + 3 - 1) * (m + 3 - 1) : Nat) : Int) = (m : Int) * (m : Int) + 4 * (m : Int) + 4 := by
    have h1 : (m + 3 - 1) * (m + 3 - 1) = m * m + 4 * m + 4 := by
      have : m + 3 - 1 = m + 2 := by omega
      rw [this, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    rw [h1]
    simp only [Int.natCast_add, Int.natCast_mul]
    omega
  have hY2 : (((m + 3 - 1) * (m + 3 - 2) : Nat) : Int) = (m : Int) * (m : Int) + 3 * (m : Int) + 2 := by
    have h1 : (m + 3 - 1) * (m + 3 - 2) = m * m + 3 * m + 2 := by
      have e1 : m + 3 - 1 = m + 2 := by omega
      have e2 : m + 3 - 2 = m + 1 := by omega
      rw [e1, e2, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    rw [h1]
    simp only [Int.natCast_add, Int.natCast_mul]
    omega
  have hm_nn : (0 : Int) ≤ (m : Int) * (m : Int) := Int.mul_nonneg (by omega) (by omega)
  have hcube : (m : Int) * ((m : Int) * (m : Int)) = (m : Int) * (m : Int) * (m : Int) := by ac_rfl
  constructor
  · refine {
      D_pos := by unfold sa1D; omega
      y1_bounds := fun i _ => by simp only [sa1Y1, hY1, hD]; omega
      y2_bounds := fun i j _ _ => by
        simp only [sa1Y1, sa1Y2]
        split <;> (rw [hY1]; try rw [hY2]) <;> omega
      y2_symm := fun i j _ _ => by
        simp only [sa1Y2]
        by_cases h : i = j
        · subst h; rfl
        · have h' : j ≠ i := fun heq => h heq.symm
          simp [h, h']
      y2_diag := fun i _ => by simp [sa1Y1, sa1Y2]
      y2_pair_00 := fun i j _ _ => by
        simp only [sa1Y1, sa1Y2]
        split <;> (rw [hY1, hD]; try rw [hY2]) <;> omega
      ap_lift1 := fun a d v hd _ _ => by
        rw [sumR_sa1Y2 (m + 3) a d v (by omega)]
        have hcnt := countHits_le_one (m + 3) a d v hd
        have hkm1 : ((m + 3 - 1 : Nat) : Int) = (m : Int) + 2 := by omega
        have hk_int : ((m + 3 : Nat) : Int) = (m : Int) + 3 := by omega
        simp only [sa1Y1]
        rw [hY1, hY2, hkm1, hk_int]
        have hmul1 : ((m : Int) + 2) * ((m : Int) * (m : Int) + 4 * (m : Int) + 4) =
            (m : Int) * (m : Int) * (m : Int) + 6 * ((m : Int) * (m : Int)) + 12 * (m : Int) + 8 := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, hcube]
          have a1 : (m : Int) * (4 * (m : Int)) = 4 * ((m : Int) * (m : Int)) := by ac_rfl
          rw [a1]; omega
        have hmul2 : ((m : Int) + 3) * ((m : Int) * (m : Int) + 3 * (m : Int) + 2) =
            (m : Int) * (m : Int) * (m : Int) + 6 * ((m : Int) * (m : Int)) + 11 * (m : Int) + 6 := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, hcube]
          have a1 : (m : Int) * (3 * (m : Int)) = 3 * ((m : Int) * (m : Int)) := by ac_rfl
          rw [a1]; omega
        have hcnt_cases : ((countHits (m + 3) a d v : Nat) : Int) = 0 ∨
            ((countHits (m + 3) a d v : Nat) : Int) = 1 := by omega
        rcases hcnt_cases with hc | hc <;> (rw [hc, hmul1, hmul2]; omega)
      ap_lift0 := fun a d v hd _ _ => by
        rw [sumR_sa1Y2 (m + 3) a d v (by omega)]
        have hsum1 : sumR (m + 3) (fun j => sa1Y1 (m + 3) (a + j * d)) =
            ((m + 3 : Nat) : Int) * (((m + 3 - 1) * (m + 3 - 1) : Nat) : Int) :=
          sumR_const_val (m + 3) _
        rw [hsum1]
        have hcnt_nn : (0 : Int) ≤ ((countHits (m + 3) a d v : Nat) : Int) := Int.natCast_nonneg _
        have hkm1 : ((m + 3 - 1 : Nat) : Int) = (m : Int) + 2 := by omega
        have hk_int : ((m + 3 : Nat) : Int) = (m : Int) + 3 := by omega
        simp only [sa1Y1]
        rw [hD, hY1, hY2, hkm1, hk_int]
        have h1 : ((m : Int) + 2) * ((m : Int) * (m : Int) + 5 * (m : Int) + 7) =
            (m : Int) * (m : Int) * (m : Int) + 7 * ((m : Int) * (m : Int)) + 17 * (m : Int) + 14 := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, hcube]
          have a1 : (m : Int) * (5 * (m : Int)) = 5 * ((m : Int) * (m : Int)) := by ac_rfl
          rw [a1]; omega
        have h2 : ((m : Int) + 2) * ((m : Int) * (m : Int) + 4 * (m : Int) + 4) =
            (m : Int) * (m : Int) * (m : Int) + 6 * ((m : Int) * (m : Int)) + 12 * (m : Int) + 8 := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, hcube]
          have a1 : (m : Int) * (4 * (m : Int)) = 4 * ((m : Int) * (m : Int)) := by ac_rfl
          rw [a1]; omega
        have h3 : ((m : Int) + 3) * ((m : Int) * (m : Int) + 4 * (m : Int) + 4) =
            (m : Int) * (m : Int) * (m : Int) + 7 * ((m : Int) * (m : Int)) + 16 * (m : Int) + 12 := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, hcube]
          have a1 : (m : Int) * (4 * (m : Int)) = 4 * ((m : Int) * (m : Int)) := by ac_rfl
          rw [a1]; omega
        have h4 : ((m : Int) + 3) * ((m : Int) * (m : Int) + 3 * (m : Int) + 2) =
            (m : Int) * (m : Int) * (m : Int) + 6 * ((m : Int) * (m : Int)) + 11 * (m : Int) + 6 := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, hcube]
          have a1 : (m : Int) * (3 * (m : Int)) = 3 * ((m : Int) * (m : Int)) := by ac_rfl
          rw [a1]; omega
        have hcnt_term : 0 ≤ ((countHits (m + 3) a d v : Nat) : Int) * ((m : Int) + 2) :=
          Int.mul_nonneg hcnt_nn (by omega)
        rw [h1, h2, h3, h4]
        omega
    }
  · unfold sumY1
    have hcongr : sumR N (Y1 N (sa1Y1 (m + 3))) =
        sumR N (fun _ => (((m + 3 - 1) * (m + 3 - 1) : Nat) : Int)) :=
      sumR_congr (fun i hi => by simp [Y1, sa1Y1, hi])
    rw [hcongr, sumR_const_val, Int.mul_comm]

/-! ### 2.2 Scale-`s` Affine Dual & `(k - 1)`-Dimensional Følner Upper Bound for ALL `k ≥ 3` -/

private theorem Y1_bounds {k N D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int}
    (h : SA1Feasible k N D y1 y2) (i : Nat) :
    0 ≤ Y1 N y1 i ∧ Y1 N y1 i ≤ (D : Int) := by
  unfold Y1
  split
  · next hi => exact h.y1_bounds i hi
  · exact ⟨Int.le_refl 0, by omega⟩

private theorem Y2_bounds {k N D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int}
    (h : SA1Feasible k N D y1 y2) (i j : Nat) :
    0 ≤ Y2 N y2 i j ∧ Y2 N y2 i j ≤ (D : Int) := by
  unfold Y2
  split
  · next hij =>
    have h1 := h.y1_bounds i hij.1
    have h2 := h.y2_bounds i j hij.1 hij.2
    omega
  · exact ⟨Int.le_refl 0, by omega⟩

private theorem Psum_bounds {k N D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int}
    (h : SA1Feasible k N D y1 y2) (d : Nat) :
    0 ≤ Psum N y2 d ∧ Psum N y2 d ≤ (N : Int) * (D : Int) := by
  unfold Psum
  have hb := sumR_bounds_const (n := N) (f := fun t => Y2 N y2 t (t + d)) (lo := 0) (hi := (D : Int))
    (fun t _ => Y2_bounds h t (t + d))
  rw [Int.mul_zero] at hb
  exact hb

private theorem doubleDistSum_id (k : Nat) (f : Nat → Int) :
    sumR k (fun u => sumR k (fun j => f (if j ≤ u then u - j else j - u))) =
      (k : Int) * f 0 + sumR k (fun i => 2 * ((k - (i + 1) : Nat) : Int) * f (i + 1)) := by
  induction k with
  | zero => simp [sumR]
  | succ n ih =>
    have hlhs : sumR (n + 1) (fun u => sumR (n + 1) (fun j => f (if j ≤ u then u - j else j - u))) =
        sumR n (fun u => sumR n (fun j => f (if j ≤ u then u - j else j - u)))
        + sumR n (fun u => f (n - u))
        + sumR n (fun j => f (n - j))
        + f 0 := by
      simp only [sumR]
      rw [sumR_add_fn]
      have hdiag : (if n ≤ n then n - n else n - n) = 0 := by simp
      have hcol : sumR n (fun u => f (if n ≤ u then u - n else n - u)) = sumR n (fun u => f (n - u)) :=
        sumR_congr (fun u hu => by
          have : ¬ n ≤ u := by omega
          simp [this])
      have hrow : sumR n (fun j => f (if j ≤ n then n - j else j - n)) = sumR n (fun j => f (n - j)) :=
        sumR_congr (fun j hj => by
          have : j ≤ n := by omega
          simp [this])
      rw [hdiag, hcol, hrow]
      omega
    have hrev : sumR n (fun j => f (n - j)) = sumR n (fun i => f (i + 1)) := by
      have h1 := sumR_rev n (fun i => f (i + 1))
      rw [← h1]
      exact sumR_congr (fun j hj => by congr 1; omega)
    rw [hlhs, ih, hrev]
    have hrhs_split :
        sumR (n + 1) (fun i => 2 * ((n + 1 - (i + 1) : Nat) : Int) * f (i + 1)) =
        sumR n (fun i => 2 * ((n - (i + 1) : Nat) : Int) * f (i + 1))
        + sumR n (fun i => 2 * f (i + 1)) := by
      simp only [sumR]
      have hlast : n + 1 - (n + 1) = 0 := by omega
      rw [hlast]
      have h0 : ((0 : Nat) : Int) = 0 := rfl
      rw [h0, Int.mul_zero, Int.zero_mul, Int.add_zero, ← sumR_add_fn]
      exact sumR_congr (fun i hi => by
        have hstep : ((n + 1 - (i + 1) : Nat) : Int) = ((n - (i + 1) : Nat) : Int) + 1 := by omega
        rw [hstep, Int.mul_add, Int.add_mul, Int.mul_one])
    have h1 : ((1 : Nat) : Int) = 1 := rfl
    rw [hrhs_split, sumR_mul_left, Int.natCast_add, h1, Int.add_mul, Int.one_mul]
    omega

private theorem sumR_lin_zero (k : Nat) :
    sumR k (fun i => 2 * (i : Int) + 1 - (k : Int)) = 0 := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp only [sumR]
    have hshift : sumR n (fun i => 2 * (i : Int) + 1 - ((n + 1 : Nat) : Int)) =
        sumR n (fun i => 2 * (i : Int) + 1 - (n : Int)) - (n : Int) := by
      have hsub : sumR n (fun i => 2 * (i : Int) + 1 - ((n + 1 : Nat) : Int)) =
          sumR n (fun i => (2 * (i : Int) + 1 - (n : Int)) - 1) :=
        sumR_congr (fun i _ => by omega)
      rw [hsub, sumR_sub_fn, sumR_const_val, Int.mul_one]
    rw [hshift, ih]
    omega

/-- **Scale-`s` Master Inequality for `SA1Feasible k N D y1 y2`** (all `k ≥ 3`, all `s ≥ 1` with `k * s ≤ N`). -/
theorem sa1_scale_s_master {k N D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int}
    (h : SA1Feasible k N D y1 y2) (hk : 3 ≤ k) {s : Nat} (hs : 0 < s) (hks : k * s ≤ N) :
    (((k * k - k + 1 : Nat) : Int)) * sumY1 N y1 ≤
      (((k - 1) * (k - 1) : Nat) : Int) * (N : Int) * (D : Int)
      + sumR (k - 1) (fun j =>
          (2 * ((j + 1 : Nat) : Int) + 1 - (k : Int)) * (Psum N y2 ((j + 2) * s) - Psum N y2 s))
      + ((3 * k * k * k : Nat) : Int) * ((s : Int) * (D : Int)) := by
  have hW_eq : ((k * s : Nat) : Int) * (D : Int) = (k : Int) * ((s : Int) * (D : Int)) := by
    rw [Int.natCast_mul, Int.mul_assoc]
  have hY1_win : ∀ off, off ≤ k * s →
      sumY1 N y1 - (k : Int) * ((s : Int) * (D : Int)) ≤ sumR (N - k * s) (fun t => Y1 N y1 (t + off)) ∧
      sumR (N - k * s) (fun t => Y1 N y1 (t + off)) ≤ sumY1 N y1 := by
    intro off hoff
    have hb := sumR_shift_window_bounds (N := N) (W := k * s) (off := off) (D := (D : Int))
      (f := Y1 N y1) hks hoff (fun i => (Y1_bounds h i).1) (fun i => (Y1_bounds h i).2)
    rw [hW_eq] at hb
    exact hb
  have hY2_win : ∀ u j, u < k → j < k →
      (if j = u then sumY1 N y1 else Psum N y2 ((if j ≤ u then u - j else j - u) * s))
        - (k : Int) * ((s : Int) * (D : Int)) ≤
      sumR (N - k * s) (fun t => Y2 N y2 (t + j * s) (t + u * s)) := by
    intro u j hu hj
    by_cases hju : j = u
    · subst hju
      have heq : sumR (N - k * s) (fun t => Y2 N y2 (t + j * s) (t + j * s)) =
          sumR (N - k * s) (fun t => Y1 N y1 (t + j * s)) :=
        sumR_congr (fun t ht => by
          have hlt : t + j * s < N := by
            have : j * s < k * s := Nat.mul_lt_mul_of_pos_right hu hs
            omega
          simp [Y1, Y2, hlt, h.y2_diag _ hlt])
      rw [heq]
      simp only [↓reduceIte]
      exact (hY1_win (j * s) (Nat.mul_le_mul_right s (Nat.le_of_lt hu))).1
    · simp only [hju, ↓reduceIte]
      by_cases hle : j ≤ u
      · simp only [hle, ↓reduceIte]
        have heq : sumR (N - k * s) (fun t => Y2 N y2 (t + j * s) (t + u * s)) =
            sumR (N - k * s) (fun t => Y2 N y2 (t + j * s) ((t + j * s) + (u - j) * s)) :=
          sumR_congr (fun t _ => by
            congr 1
            have : j * s + (u - j) * s = u * s := by rw [← Nat.add_mul]; congr 1; omega
            omega)
        rw [heq]
        have hb := sumR_shift_window_bounds (N := N) (W := k * s) (off := j * s) (D := (D : Int))
          (f := fun t => Y2 N y2 t (t + (u - j) * s)) hks
          (Nat.mul_le_mul_right s (Nat.le_of_lt hj))
          (fun i => (Y2_bounds h i _).1) (fun i => (Y2_bounds h i _).2)
        rw [hW_eq] at hb
        exact hb.1
      · simp only [hle, ↓reduceIte]
        have heq : sumR (N - k * s) (fun t => Y2 N y2 (t + j * s) (t + u * s)) =
            sumR (N - k * s) (fun t => Y2 N y2 (t + u * s) ((t + u * s) + (j - u) * s)) :=
          sumR_congr (fun t ht => by
            have h1 : t + j * s < N := by
              have : j * s < k * s := Nat.mul_lt_mul_of_pos_right hj hs
              omega
            have h2 : t + u * s < N := by
              have : u * s < k * s := Nat.mul_lt_mul_of_pos_right hu hs
              omega
            have hsum_eq : t + u * s + (j - u) * s = t + j * s := by
              have : u * s + (j - u) * s = j * s := by rw [← Nat.add_mul]; congr 1; omega
              omega
            rw [hsum_eq]
            simp only [Y2, h1, h2, and_self, ↓reduceIte]
            exact h.y2_symm _ _ h1 h2)
        rw [heq]
        have hb := sumR_shift_window_bounds (N := N) (W := k * s) (off := u * s) (D := (D : Int))
          (f := fun t => Y2 N y2 t (t + (j - u) * s)) hks
          (Nat.mul_le_mul_right s (Nat.le_of_lt hu))
          (fun i => (Y2_bounds h i _).1) (fun i => (Y2_bounds h i _).2)
        rw [hW_eq] at hb
        exact hb.1
  -- Template 1: sum_{u < k} sum_{t < N - k*s} ap_lift1(t, s, t + u*s) >= 0
  have hT1 : 0 ≤ (((k - 1 : Nat) : Int) * (k : Int) - (k : Int)) * sumY1 N y1
      - sumR k (fun i => 2 * ((k - (i + 1) : Nat) : Int) * Psum N y2 ((i + 1) * s))
      + ((k * k * k : Nat) : Int) * ((s : Int) * (D : Int)) := by
    have hpt : ∀ u, u < k →
        0 ≤ ((k - 1 : Nat) : Int) * sumY1 N y1
            - sumR k (fun j => if j = u then sumY1 N y1
                else Psum N y2 ((if j ≤ u then u - j else j - u) * s))
            + (k : Int) * ((k : Int) * ((s : Int) * (D : Int))) := by
      intro u hu
      have h0 : 0 ≤ sumR (N - k * s) (fun t =>
          ((k - 1 : Nat) : Int) * Y1 N y1 (t + u * s) -
          sumR k (fun j => Y2 N y2 (t + j * s) (t + u * s))) := by
        refine sumR_nonneg (fun t ht => ?_)
        have hlt_u : t + u * s < N := by
          have : u * s < k * s := Nat.mul_lt_mul_of_pos_right hu hs
          omega
        have hlt_end : t + (k - 1) * s < N := by
          have : (k - 1) * s < k * s := Nat.mul_lt_mul_of_pos_right (by omega) hs
          omega
        have hraw := h.ap_lift1 t s (t + u * s) hs hlt_end hlt_u
        have hY1_eq : Y1 N y1 (t + u * s) = y1 (t + u * s) := by simp [Y1, hlt_u]
        have hY2_eq : sumR k (fun j => Y2 N y2 (t + j * s) (t + u * s)) =
            sumR k (fun j => y2 (t + j * s) (t + u * s)) :=
          sumR_congr (fun j hj => by
            have hlt_j : t + j * s < N := by
              have : j * s < k * s := Nat.mul_lt_mul_of_pos_right hj hs
              omega
            simp [Y2, hlt_j, hlt_u])
        rw [hY1_eq, hY2_eq]
        exact hraw
      rw [sumR_sub_fn, sumR_mul_left, sumR_swap] at h0
      have htop : ((k - 1 : Nat) : Int) * sumR (N - k * s) (fun t => Y1 N y1 (t + u * s)) ≤
          ((k - 1 : Nat) : Int) * sumY1 N y1 :=
        Int.mul_le_mul_of_nonneg_left
          (hY1_win (u * s) (Nat.mul_le_mul_right s (Nat.le_of_lt hu))).2 (Int.natCast_nonneg _)
      have hbot : sumR k (fun j =>
            (if j = u then sumY1 N y1 else Psum N y2 ((if j ≤ u then u - j else j - u) * s))
              - (k : Int) * ((s : Int) * (D : Int))) ≤
          sumR k (fun j => sumR (N - k * s) (fun t => Y2 N y2 (t + j * s) (t + u * s))) :=
        sumR_le_sumR (fun j hj => hY2_win u j hu hj)
      rw [sumR_sub_fn, sumR_const_val] at hbot
      omega
    have hsum := sumR_nonneg hpt
    rw [sumR_add_fn, sumR_sub_fn, sumR_const_val, sumR_const_val] at hsum
    let F : Nat → Int := fun d => if d = 0 then sumY1 N y1 else Psum N y2 (d * s)
    have hd_eq : sumR k (fun u => sumR k (fun j =>
          if j = u then sumY1 N y1 else Psum N y2 ((if j ≤ u then u - j else j - u) * s))) =
        sumR k (fun u => sumR k (fun j => F (if j ≤ u then u - j else j - u))) :=
      sumR_congr (fun u _ => sumR_congr (fun j _ => by
        dsimp only [F]
        by_cases hju : j = u
        · subst hju; simp
        · by_cases hle : j ≤ u
          · have hne : u - j ≠ 0 := by omega
            simp [hju, hle, hne]
          · have hne : j - u ≠ 0 := by omega
            simp [hju, hle, hne]))
    rw [hd_eq, doubleDistSum_id k F] at hsum
    have hF0 : F 0 = sumY1 N y1 := rfl
    have hFsucc : ∀ i, F (i + 1) = Psum N y2 ((i + 1) * s) := fun i => by simp [F]
    rw [hF0] at hsum
    have hFsum : sumR k (fun i => 2 * ((k - (i + 1) : Nat) : Int) * F (i + 1)) =
        sumR k (fun i => 2 * ((k - (i + 1) : Nat) : Int) * Psum N y2 ((i + 1) * s)) :=
      sumR_congr (fun i _ => by rw [hFsucc i])
    rw [hFsum] at hsum
    have herr : (k : Int) * ((k : Int) * ((k : Int) * ((s : Int) * (D : Int)))) =
        ((k * k * k : Nat) : Int) * ((s : Int) * (D : Int)) := by
      simp only [Int.natCast_mul]; ac_rfl
    have hy1_eq : (k : Int) * (((k - 1 : Nat) : Int) * sumY1 N y1) - (k : Int) * sumY1 N y1 =
        (((k - 1 : Nat) : Int) * (k : Int) - (k : Int)) * sumY1 N y1 := by
      rw [Int.sub_mul]; ac_rfl
    rw [herr] at hsum
    omega
  -- Template 2: (k - 1) * sum_{t < N - k*s} ap_lift0(t, s, t + k*s) >= 0
  have hT2_raw : 0 ≤ ((k - 1 : Nat) : Int) * (N : Int) * (D : Int)
      - (((k - 1 : Nat) : Int) + (k : Int)) * sumY1 N y1
      + sumR k (fun i => Psum N y2 ((i + 1) * s))
      + (((k - 1 : Nat) : Int) + (k : Int)) * ((k : Int) * ((s : Int) * (D : Int))) := by
    have h0 : 0 ≤ sumR (N - k * s) (fun t =>
        ((k - 1 : Nat) : Int) * (D : Int)
        - ((k - 1 : Nat) : Int) * Y1 N y1 (t + k * s)
        - sumR k (fun j => Y1 N y1 (t + j * s))
        + sumR k (fun j => Y2 N y2 (t + j * s) (t + k * s))) := by
      refine sumR_nonneg (fun t ht => ?_)
      have hlt_k : t + k * s < N := by omega
      have hlt_end : t + (k - 1) * s < N := by
        have : (k - 1) * s < k * s := Nat.mul_lt_mul_of_pos_right (by omega) hs
        omega
      have hraw := h.ap_lift0 t s (t + k * s) hs hlt_end hlt_k
      have hY1k : Y1 N y1 (t + k * s) = y1 (t + k * s) := by simp [Y1, hlt_k]
      have hY1j : sumR k (fun j => Y1 N y1 (t + j * s)) =
          sumR k (fun j => y1 (t + j * s)) :=
        sumR_congr (fun j hj => by
          have hlt_j : t + j * s < N := by
            have : j * s < k * s := Nat.mul_lt_mul_of_pos_right hj hs
            omega
          simp [Y1, hlt_j])
      have hY2j : sumR k (fun j => Y2 N y2 (t + j * s) (t + k * s)) =
          sumR k (fun j => y2 (t + j * s) (t + k * s)) :=
        sumR_congr (fun j hj => by
          have hlt_j : t + j * s < N := by
            have : j * s < k * s := Nat.mul_lt_mul_of_pos_right hj hs
            omega
          simp [Y2, hlt_j, hlt_k])
      rw [hY1k, hY1j, hY2j]
      exact hraw
    rw [sumR_add_fn, sumR_sub_fn, sumR_sub_fn, sumR_const_val, sumR_mul_left] at h0
    have hsw1 := sumR_swap (N - k * s) k (fun t j => Y1 N y1 (t + j * s))
    have hsw2 := sumR_swap (N - k * s) k (fun t j => Y2 N y2 (t + j * s) (t + k * s))
    rw [hsw1, hsw2] at h0
    have hconst_le : ((N - k * s : Nat) : Int) * (((k - 1 : Nat) : Int) * (D : Int)) ≤
        ((k - 1 : Nat) : Int) * (N : Int) * (D : Int) := by
      have h1 : ((N - k * s : Nat) : Int) ≤ (N : Int) := by omega
      have hnn : (0 : Int) ≤ ((k - 1 : Nat) : Int) * (D : Int) :=
        Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      have h2 := Int.mul_le_mul_of_nonneg_right h1 hnn
      have h3 : (N : Int) * (((k - 1 : Nat) : Int) * (D : Int)) =
          ((k - 1 : Nat) : Int) * (N : Int) * (D : Int) := by ac_rfl
      omega
    have hv_lo := Int.mul_le_mul_of_nonneg_left (hY1_win (k * s) (Nat.le_refl _)).1
      (Int.natCast_nonneg (k - 1))
    have hj_lo : sumR k (fun _ => sumY1 N y1 - (k : Int) * ((s : Int) * (D : Int))) ≤
        sumR k (fun j => sumR (N - k * s) (fun t => Y1 N y1 (t + j * s))) :=
      sumR_le_sumR (fun j hj => (hY1_win (j * s) (Nat.mul_le_mul_right s (Nat.le_of_lt hj))).1)
    rw [sumR_const_val] at hj_lo
    have hp_hi : sumR k (fun j => sumR (N - k * s) (fun t => Y2 N y2 (t + j * s) (t + k * s))) ≤
        sumR k (fun j => Psum N y2 ((k - j) * s)) := by
      refine sumR_le_sumR (fun j hj => ?_)
      have heq : sumR (N - k * s) (fun t => Y2 N y2 (t + j * s) (t + k * s)) =
          sumR (N - k * s) (fun t => Y2 N y2 (t + j * s) ((t + j * s) + (k - j) * s)) :=
        sumR_congr (fun t _ => by
          congr 1
          have : j * s + (k - j) * s = k * s := by rw [← Nat.add_mul]; congr 1; omega
          omega)
      rw [heq]
      exact (sumR_shift_window_bounds (N := N) (W := k * s) (off := j * s) (D := (D : Int))
        (f := fun t => Y2 N y2 t (t + (k - j) * s)) hks
        (Nat.mul_le_mul_right s (Nat.le_of_lt hj))
        (fun i => (Y2_bounds h i _).1) (fun i => (Y2_bounds h i _).2)).2
    have hrevP : sumR k (fun j => Psum N y2 ((k - j) * s)) =
        sumR k (fun i => Psum N y2 ((i + 1) * s)) := by
      rw [← sumR_rev k (fun i => Psum N y2 ((i + 1) * s))]
      exact sumR_congr (fun j hj => by congr 2; omega)
    rw [hrevP] at hp_hi
    rw [Int.mul_sub] at hv_lo hj_lo
    rw [Int.add_mul, Int.add_mul]
    omega
  have hT2 := Int.mul_le_mul_of_nonneg_left hT2_raw (Int.natCast_nonneg (k - 1))
  rw [Int.mul_zero, Int.mul_add, Int.mul_add, Int.mul_sub] at hT2
  -- Combine hT1 + hT2!
  have hP_comb :
      ((k - 1 : Nat) : Int) * sumR k (fun i => Psum N y2 ((i + 1) * s))
      - sumR k (fun i => 2 * ((k - (i + 1) : Nat) : Int) * Psum N y2 ((i + 1) * s)) =
      sumR (k - 1) (fun j =>
        (2 * ((j + 1 : Nat) : Int) + 1 - (k : Int)) * (Psum N y2 ((j + 2) * s) - Psum N y2 s)) := by
    rw [← sumR_mul_left, ← sumR_sub_fn]
    have h1 : sumR k (fun i => ((k - 1 : Nat) : Int) * Psum N y2 ((i + 1) * s) -
          2 * ((k - (i + 1) : Nat) : Int) * Psum N y2 ((i + 1) * s)) =
        sumR k (fun i => (2 * (i : Int) + 1 - (k : Int)) * Psum N y2 ((i + 1) * s)) :=
      sumR_congr (fun i hi => by rw [← Int.sub_mul]; congr 1; omega)
    rw [h1]
    have hzero : sumR k (fun i => (2 * (i : Int) + 1 - (k : Int)) * Psum N y2 s) = 0 := by
      have hfac : sumR k (fun i => (2 * (i : Int) + 1 - (k : Int)) * Psum N y2 s) =
          Psum N y2 s * sumR k (fun i => 2 * (i : Int) + 1 - (k : Int)) := by
        rw [← sumR_mul_left]
        exact sumR_congr (fun i _ => Int.mul_comm _ _)
      rw [hfac, sumR_lin_zero, Int.mul_zero]
    have hsub : sumR k (fun i => (2 * (i : Int) + 1 - (k : Int)) * (Psum N y2 ((i + 1) * s) - Psum N y2 s)) =
        sumR k (fun i => (2 * (i : Int) + 1 - (k : Int)) * Psum N y2 ((i + 1) * s)) -
        sumR k (fun i => (2 * (i : Int) + 1 - (k : Int)) * Psum N y2 s) := by
      rw [← sumR_sub_fn]
      exact sumR_congr (fun i _ => Int.mul_sub _ _ _)
    rw [hzero, Int.sub_zero] at hsub
    rw [← hsub]
    have hk_eq : k = (k - 1) + 1 := by omega
    have hsh := sumR_succ_shift (k - 1) (fun i => (2 * (i : Int) + 1 - (k : Int)) * (Psum N y2 ((i + 1) * s) - Psum N y2 s))
    rw [← hk_eq] at hsh
    rw [hsh]
    have hz0 : (2 * ((0 : Nat) : Int) + 1 - (k : Int)) * (Psum N y2 ((0 + 1) * s) - Psum N y2 s) = 0 := by
      simp
    rw [hz0, Int.zero_add]
  have hy1_coeff :
      ((k - 1 : Nat) : Int) * ((((k - 1 : Nat) : Int) + (k : Int)) * sumY1 N y1)
      - (((k - 1 : Nat) : Int) * (k : Int) - (k : Int)) * sumY1 N y1 =
      ((k * k - k + 1 : Nat) : Int) * sumY1 N y1 := by
    have h1 : ((k - 1 : Nat) : Int) * ((((k - 1 : Nat) : Int) + (k : Int)) * sumY1 N y1) =
        (((k - 1 : Nat) : Int) * (((k - 1 : Nat) : Int) + (k : Int))) * sumY1 N y1 := by ac_rfl
    rw [h1, ← Int.sub_mul]
    congr 1
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
    have hkk : ((m + 3) * (m + 3) - (m + 3) + 1 : Nat) = m * m + 5 * m + 7 := by
      have : (m + 3) * (m + 3) = m * m + 6 * m + 9 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      omega
    rw [hkk]
    have e1 : ((m + 3 - 1 : Nat) : Int) = (m : Int) + 2 := by omega
    have e2 : ((m + 3 : Nat) : Int) = (m : Int) + 3 := by omega
    rw [e1, e2]
    have p1 : ((m : Int) + 2) * (((m : Int) + 2) + ((m : Int) + 3)) =
        2 * ((m : Int) * (m : Int)) + 9 * (m : Int) + 10 := by
      have : ((m : Int) + 2) + ((m : Int) + 3) = 2 * (m : Int) + 5 := by omega
      rw [this, Int.add_mul, Int.mul_add, Int.mul_add]
      have a1 : (m : Int) * (2 * (m : Int)) = 2 * ((m : Int) * (m : Int)) := by ac_rfl
      rw [a1]; omega
    have p2 : ((m : Int) + 2) * ((m : Int) + 3) = (m : Int) * (m : Int) + 5 * (m : Int) + 6 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    rw [p1, p2]
    simp only [Int.natCast_add, Int.natCast_mul]
    omega
  have hconst_coeff :
      ((k - 1 : Nat) : Int) * (((k - 1 : Nat) : Int) * (N : Int) * (D : Int)) =
      (((k - 1) * (k - 1) : Nat) : Int) * (N : Int) * (D : Int) := by
    rw [Int.natCast_mul]; ac_rfl
  have herr_le :
      ((k * k * k : Nat) : Int) * ((s : Int) * (D : Int))
      + ((k - 1 : Nat) : Int) * ((((k - 1 : Nat) : Int) + (k : Int)) * ((k : Int) * ((s : Int) * (D : Int)))) ≤
      ((3 * k * k * k : Nat) : Int) * ((s : Int) * (D : Int)) := by
    have hfac : ((k - 1 : Nat) : Int) * ((((k - 1 : Nat) : Int) + (k : Int)) * ((k : Int) * ((s : Int) * (D : Int)))) =
        (((k - 1 : Nat) : Int) * (((k - 1 : Nat) : Int) + (k : Int)) * (k : Int)) * ((s : Int) * (D : Int)) := by ac_rfl
    rw [hfac, ← Int.add_mul]
    have hsD : (0 : Int) ≤ (s : Int) * (D : Int) := Int.mul_nonneg (Int.natCast_nonneg s) (Int.natCast_nonneg D)
    refine Int.mul_le_mul_of_nonneg_right ?_ hsD
    have h1 : ((k - 1 : Nat) : Int) ≤ (k : Int) := by omega
    have h2 : ((k - 1 : Nat) : Int) + (k : Int) ≤ 2 * (k : Int) := by omega
    have h3 : ((k - 1 : Nat) : Int) * (((k - 1 : Nat) : Int) + (k : Int)) ≤ (k : Int) * (2 * (k : Int)) :=
      Int.mul_le_mul h1 h2 (by omega) (by omega)
    have h4 : ((k - 1 : Nat) : Int) * (((k - 1 : Nat) : Int) + (k : Int)) * (k : Int) ≤
        ((k : Int) * (2 * (k : Int))) * (k : Int) :=
      Int.mul_le_mul_of_nonneg_right h3 (by omega)
    have h5 : ((k * k * k : Nat) : Int) + ((k : Int) * (2 * (k : Int))) * (k : Int) =
        ((3 * k * k * k : Nat) : Int) := by
      simp only [Int.natCast_mul]
      have a1 : (k : Int) * (2 * (k : Int)) * (k : Int) = 2 * ((k : Int) * (k : Int) * (k : Int)) := by ac_rfl
      have a2 : ((3 : Nat) : Int) * (k : Int) * (k : Int) * (k : Int) = 3 * ((k : Int) * (k : Int) * (k : Int)) := by change 3 * (k : Int) * (k : Int) * (k : Int) = _; ac_rfl
      rw [a1, a2]; omega
    omega
  omega

/-- List `[2, 3, ..., k]` of multiplicative step ratios for `k ≥ 3`. -/
def multList (k : Nat) : List Nat :=
  (List.range (k - 1)).map (· + 2)

/-- Exact factorial `n!`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

private theorem multList_length (k : Nat) : (multList k).length = k - 1 := by
  simp [multList]

private theorem multList_ge2 (k : Nat) : ∀ m ∈ multList k, 2 ≤ m := by
  intro m hm
  simp only [multList, List.mem_map, List.mem_range] at hm
  rcases hm with ⟨j, _, rfl⟩
  omega

private theorem multList_mem {k j : Nat} (hj : j < k - 1) : j + 2 ∈ multList k := by
  simp only [multList, List.mem_map, List.mem_range]
  exact ⟨j, hj, rfl⟩

private theorem listProd_append (a b : List Nat) :
    listProd (a ++ b) = listProd a * listProd b := by
  induction a with
  | nil => simp [listProd]
  | cons x xs ih => simp only [List.cons_append, listProd, ih, Nat.mul_assoc]

private theorem multList_prod (k : Nat) (hk : 1 ≤ k) : listProd (multList k) = fact k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  induction m with
  | zero => rfl
  | succ n ih =>
    have hstep : multList (n + 2) = multList (n + 1) ++ [n + 2] := by
      unfold multList
      have e1 : n + 2 - 1 = n + 1 := by omega
      have e2 : n + 1 - 1 = n := by omega
      rw [e1, e2, List.range_succ, List.map_append]
      simp
    rw [hstep, listProd_append, ih (by omega)]
    simp only [listProd, Nat.mul_one, fact]
    exact Nat.mul_comm _ _

/-- **Explicit Multi-Dimensional Følner Upper Bound for `SA1Feasible k`** (all `k ≥ 3`). -/
theorem sa1_folner_upper {k N D : Nat} {y1 : Nat → Int} {y2 : Nat → Nat → Int}
    (h : SA1Feasible k N D y1 y2) (hk : 3 ≤ k) {L : Nat} (hN : k * (fact k) ^ L ≤ N) :
    ((k * k - k + 1 : Nat) : Int) * ((L ^ (k - 1) : Nat) : Int) * sumY1 N y1 ≤
      (((k - 1) * (k - 1) : Nat) : Int) * ((L ^ (k - 1) : Nat) : Int) * (N : Int) * (D : Int)
      + (((k - 1) * (k - 1) : Nat) : Int) * ((L ^ (k - 2) : Nat) : Int) * (N : Int) * (D : Int)
      + ((3 * k * k * k : Nat) : Int) * (((fact k) ^ L : Nat) : Int) * (D : Int) := by
  let ms := multList k
  have hms1 : ∀ m ∈ ms, 1 ≤ m := fun m hm => Nat.le_trans (by decide) (multList_ge2 k m hm)
  have hms2 : ∀ m ∈ ms, 2 ≤ m := multList_ge2 k
  have hlen : ms.length = k - 1 := multList_length k
  have hprod : listProd ms = fact k := multList_prod k (by omega)
  have hle := folnerSum_le_bounded L ms 1 hms1 (Nat.le_refl 1) (fun x hx1 hx2 => by
    rw [Nat.one_mul, hprod] at hx2
    have hkx : k * x ≤ N := Nat.le_trans (Nat.mul_le_mul_left k hx2) hN
    exact sa1_scale_s_master h hk hx1 hkx)
  rw [folnerSum_const, folnerSum_add, folnerSum_add, folnerSum_const, folnerSum_sumR] at hle
  rw [hlen] at hle
  have htele_j : ∀ j, j < k - 1 →
      folnerSum L ms 1 (fun x =>
        (2 * ((j + 1 : Nat) : Int) + 1 - (k : Int)) * (Psum N y2 ((j + 2) * x) - Psum N y2 x)) ≤
      ((k - 1 : Nat) : Int) * (((L ^ (k - 2) : Nat) : Int) * ((N : Int) * (D : Int))) := by
    intro j hj
    rw [folnerSum_mul_left]
    have hmem : j + 2 ∈ ms := multList_mem hj
    have ht := folnerSum_telescope L ms 1 (j + 2) hmem (Psum_bounds h)
    rw [hlen] at ht
    have hsub : k - 1 - 1 = k - 2 := by omega
    rw [hsub] at ht
    let c : Int := 2 * ((j + 1 : Nat) : Int) + 1 - (k : Int)
    let T : Int := folnerSum L ms 1 (fun x => Psum N y2 ((j + 2) * x) - Psum N y2 x)
    let M : Int := ((L ^ (k - 2) : Nat) : Int) * ((N : Int) * (D : Int))
    change c * T ≤ ((k - 1 : Nat) : Int) * M
    have ht' : -M ≤ T ∧ T ≤ M := ht
    have hc_lo : -((k - 1 : Nat) : Int) ≤ c := by dsimp only [c]; omega
    have hc_hi : c ≤ ((k - 1 : Nat) : Int) := by dsimp only [c]; omega
    have hM_nn : 0 ≤ M := Int.mul_nonneg (Int.natCast_nonneg _)
      (Int.mul_nonneg (Int.natCast_nonneg N) (Int.natCast_nonneg D))
    by_cases hc0 : 0 ≤ c
    · have h1 := Int.mul_le_mul_of_nonneg_left ht'.2 hc0
      have h2 := Int.mul_le_mul_of_nonneg_right hc_hi hM_nn
      omega
    · have hc_neg : 0 ≤ -c := by omega
      have h1 := Int.mul_le_mul_of_nonneg_left (by omega : -T ≤ M) hc_neg
      have h2 := Int.mul_le_mul_of_nonneg_right (by omega : -c ≤ ((k - 1 : Nat) : Int)) hM_nn
      have hneg : (-c) * (-T) = c * T := Int.neg_mul_neg c T
      omega
  have htele_sum : sumR (k - 1) (fun j =>
      folnerSum L ms 1 (fun x =>
        (2 * ((j + 1 : Nat) : Int) + 1 - (k : Int)) * (Psum N y2 ((j + 2) * x) - Psum N y2 x))) ≤
      (((k - 1) * (k - 1) : Nat) : Int) * ((L ^ (k - 2) : Nat) : Int) * (N : Int) * (D : Int) := by
    have h1 := sumR_le_sumR htele_j
    rw [sumR_const_val] at h1
    have heq : ((k - 1 : Nat) : Int) * (((k - 1 : Nat) : Int) * (((L ^ (k - 2) : Nat) : Int) * ((N : Int) * (D : Int)))) =
        (((k - 1) * (k - 1) : Nat) : Int) * ((L ^ (k - 2) : Nat) : Int) * (N : Int) * (D : Int) := by
      rw [Int.natCast_mul]; ac_rfl
    omega
  have herr_sum : folnerSum L ms 1 (fun x => ((3 * k * k * k : Nat) : Int) * ((x : Int) * (D : Int))) ≤
      ((3 * k * k * k : Nat) : Int) * (((fact k) ^ L : Nat) : Int) * (D : Int) := by
    have hfac : folnerSum L ms 1 (fun x => ((3 * k * k * k : Nat) : Int) * ((x : Int) * (D : Int))) =
        (((3 * k * k * k : Nat) : Int) * (D : Int)) * folnerSum L ms 1 (fun x => (x : Int)) := by
      rw [← folnerSum_mul_left]
      exact folnerSum_congr L ms 1 (fun x => by ac_rfl)
    rw [hfac]
    have hnn : 0 ≤ ((3 * k * k * k : Nat) : Int) * (D : Int) :=
      Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg D)
    have h1 := Int.mul_le_mul_of_nonneg_left (folnerSum_id_le L ms 1 hms2) hnn
    rw [hprod] at h1
    have heq : ((3 * k * k * k : Nat) : Int) * (D : Int) * (((1 : Nat) : Int) * (((fact k) ^ L : Nat) : Int)) =
        ((3 * k * k * k : Nat) : Int) * (((fact k) ^ L : Nat) : Int) * (D : Int) := by
      have h1 : ((1 : Nat) : Int) = 1 := rfl
      rw [h1, Int.one_mul]; ac_rfl
    omega
  have eLHS : ((L ^ (k - 1) : Nat) : Int) * (((k * k - k + 1 : Nat) : Int) * sumY1 N y1) =
      ((k * k - k + 1 : Nat) : Int) * ((L ^ (k - 1) : Nat) : Int) * sumY1 N y1 := by ac_rfl
  have eC : ((L ^ (k - 1) : Nat) : Int) * ((((k - 1) * (k - 1) : Nat) : Int) * (N : Int) * (D : Int)) =
      (((k - 1) * (k - 1) : Nat) : Int) * ((L ^ (k - 1) : Nat) : Int) * (N : Int) * (D : Int) := by ac_rfl
  omega

/-- **MAIN THEOREM 1 (EXACT ALL-`k` ROUND-1 SHERALI-ADAMS LIMIT)**:
    For EVERY `k ≥ 3`:
    `lim_{N → ∞} SA_1(H_k(N)) / N = (k - 1)^2 / (k^2 - k + 1)`. -/
theorem sa1_exact_limit_all_k (k : Nat) (hk : 3 ≤ k) :
    (∀ N : Nat, ∃ y1 y2, SA1Feasible k N (sa1D k) y1 y2 ∧
      sumY1 N y1 = (((k - 1) * (k - 1) : Nat) : Int) * (N : Int)) ∧
    (∀ m : Nat, 1 ≤ m →
      ∀ N : Nat, 3 * k * k * k * (fact k) ^ (2 * m) ≤ N →
        ∀ (D : Nat) (y1 : Nat → Int) (y2 : Nat → Nat → Int),
          SA1Feasible k N D y1 y2 →
            ((k * k - k + 1 : Nat) : Int) * (m : Int) * sumY1 N y1 ≤
              ((((k - 1) * (k - 1) : Nat) : Int) * (m : Int) + ((k * k - k + 1 : Nat) : Int))
                * (N : Int) * (D : Int)) := by
  refine ⟨fun N => ⟨sa1Y1 k, sa1Y2 k, sa1_lower_all_k k N hk⟩, ?_⟩
  intro m hm N hN D y1 y2 h
  let L := 2 * m
  have hL_pos : 1 ≤ L := by omega
  have hk_le_3k3 : k ≤ 3 * k * k * k := by
    have h1 : 1 ≤ k * k := Nat.mul_pos (by omega) (by omega)
    have h2 : k ≤ k * (k * k) := Nat.le_mul_of_pos_right k h1
    have h3 : 1 * (k * (k * k)) ≤ 3 * (k * (k * k)) := Nat.mul_le_mul_right _ (by decide)
    rw [Nat.one_mul] at h3
    have h4 : 3 * (k * (k * k)) = 3 * k * k * k := by ac_rfl
    omega
  have hNk : k * (fact k) ^ L ≤ N :=
    Nat.le_trans (Nat.mul_le_mul_right _ hk_le_3k3) hN
  have hfol := sa1_folner_upper h hk (L := L) hNk
  have hfol_m := Int.mul_le_mul_of_nonneg_left hfol (by omega : (0 : Int) ≤ (m : Int))
  rw [Int.mul_add, Int.mul_add] at hfol_m
  have hkm1_le : (((k - 1) * (k - 1) : Nat) : Int) ≤ ((k * k - k + 1 : Nat) : Int) := by
    obtain ⟨t, rfl⟩ : ∃ t, k = t + 3 := ⟨k - 3, by omega⟩
    have h1 : (t + 3 - 1) * (t + 3 - 1) = t * t + 4 * t + 4 := by
      have : t + 3 - 1 = t + 2 := by omega
      rw [this, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have h2 : (t + 3) * (t + 3) - (t + 3) + 1 = t * t + 5 * t + 7 := by
      have : (t + 3) * (t + 3) = t * t + 6 * t + 9 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      omega
    omega
  have hpow_pos : 1 ≤ L ^ (k - 2) := pow_pos_of_pos hL_pos (k - 2)
  have hkk_pos : 1 ≤ k * k - k + 1 := by omega
  have hprod_ge1 : (1 : Int) ≤ ((k * k - k + 1 : Nat) : Int) * ((L ^ (k - 2) : Nat) : Int) := by
    have : 1 ≤ (k * k - k + 1) * L ^ (k - 2) := Nat.mul_le_mul hkk_pos hpow_pos
    rw [← Int.natCast_mul]; omega
  have hND_nn : (0 : Int) ≤ (N : Int) * (D : Int) :=
    Int.mul_nonneg (Int.natCast_nonneg N) (Int.natCast_nonneg D)
  have herr1 : ((3 * k * k * k : Nat) : Int) * (((fact k) ^ L : Nat) : Int) * (D : Int) ≤
      (N : Int) * (D : Int) := by
    have hcast : ((3 * k * k * k : Nat) : Int) * (((fact k) ^ L : Nat) : Int) ≤ (N : Int) := by
      rw [← Int.natCast_mul]
      dsimp only [L]
      omega
    exact Int.mul_le_mul_of_nonneg_right hcast (Int.natCast_nonneg D)
  have herr2 : (N : Int) * (D : Int) ≤
      (((k * k - k + 1 : Nat) : Int) * ((L ^ (k - 2) : Nat) : Int)) * ((N : Int) * (D : Int)) := by
    have h1 := Int.mul_le_mul_of_nonneg_right hprod_ge1 hND_nn
    simpa [Int.one_mul] using h1
  have herr_tot : (m : Int) * (((3 * k * k * k : Nat) : Int) * (((fact k) ^ L : Nat) : Int) * (D : Int)) ≤
      (m : Int) * (((k * k - k + 1 : Nat) : Int) * ((L ^ (k - 2) : Nat) : Int) * (N : Int) * (D : Int)) := by
    have h1 := Int.le_trans herr1 herr2
    have h2 : (((k * k - k + 1 : Nat) : Int) * ((L ^ (k - 2) : Nat) : Int)) * ((N : Int) * (D : Int)) =
        ((k * k - k + 1 : Nat) : Int) * ((L ^ (k - 2) : Nat) : Int) * (N : Int) * (D : Int) := by ac_rfl
    rw [h2] at h1
    exact Int.mul_le_mul_of_nonneg_left h1 (by omega)
  have htele_tot : (m : Int) * ((((k - 1) * (k - 1) : Nat) : Int) * ((L ^ (k - 2) : Nat) : Int) * (N : Int) * (D : Int)) ≤
      (m : Int) * (((k * k - k + 1 : Nat) : Int) * ((L ^ (k - 2) : Nat) : Int) * (N : Int) * (D : Int)) := by
    have hLND_nn : (0 : Int) ≤ ((L ^ (k - 2) : Nat) : Int) * ((N : Int) * (D : Int)) :=
      Int.mul_nonneg (Int.natCast_nonneg _) hND_nn
    have h1 := Int.mul_le_mul_of_nonneg_right hkm1_le hLND_nn
    have h2 := Int.mul_le_mul_of_nonneg_left h1 (by omega : (0 : Int) ≤ (m : Int))
    simpa [Int.mul_assoc] using h2
  have hL_pow : 2 * (m : Int) * ((L ^ (k - 2) : Nat) : Int) = ((L ^ (k - 1) : Nat) : Int) := by
    have h1 : k - 1 = (k - 2) + 1 := by omega
    rw [h1, Nat.pow_succ, Int.natCast_mul]
    have hL_int : (L : Int) = 2 * (m : Int) := by
      dsimp only [L]; rw [Int.natCast_mul]; rfl
    rw [hL_int]; ac_rfl
  have hcombined :
      ((L ^ (k - 1) : Nat) : Int) * (((k * k - k + 1 : Nat) : Int) * (m : Int) * sumY1 N y1) ≤
      ((L ^ (k - 1) : Nat) : Int) *
        (((((k - 1) * (k - 1) : Nat) : Int) * (m : Int) + ((k * k - k + 1 : Nat) : Int))
          * (N : Int) * (D : Int)) := by
    have hLHS : (m : Int) * (((k * k - k + 1 : Nat) : Int) * ((L ^ (k - 1) : Nat) : Int) * sumY1 N y1) =
        ((L ^ (k - 1) : Nat) : Int) * (((k * k - k + 1 : Nat) : Int) * (m : Int) * sumY1 N y1) := by ac_rfl
    have hRHS1 : (m : Int) * ((((k - 1) * (k - 1) : Nat) : Int) * ((L ^ (k - 1) : Nat) : Int) * (N : Int) * (D : Int)) =
        ((L ^ (k - 1) : Nat) : Int) * ((((k - 1) * (k - 1) : Nat) : Int) * (m : Int) * (N : Int) * (D : Int)) := by ac_rfl
    have hRHS2 : (m : Int) * (((k * k - k + 1 : Nat) : Int) * ((L ^ (k - 2) : Nat) : Int) * (N : Int) * (D : Int))
        + (m : Int) * (((k * k - k + 1 : Nat) : Int) * ((L ^ (k - 2) : Nat) : Int) * (N : Int) * (D : Int)) =
        ((L ^ (k - 1) : Nat) : Int) * (((k * k - k + 1 : Nat) : Int) * (N : Int) * (D : Int)) := by
      have hdup : ∀ x : Int, x + x = 2 * x := fun x => by omega
      rw [hdup]
      have hre : 2 * ((m : Int) * (((k * k - k + 1 : Nat) : Int) * ((L ^ (k - 2) : Nat) : Int) * (N : Int) * (D : Int))) =
          (2 * (m : Int) * ((L ^ (k - 2) : Nat) : Int)) * (((k * k - k + 1 : Nat) : Int) * (N : Int) * (D : Int)) := by ac_rfl
      rw [hre, hL_pow]
    have hdist : ((L ^ (k - 1) : Nat) : Int) *
          (((((k - 1) * (k - 1) : Nat) : Int) * (m : Int) + ((k * k - k + 1 : Nat) : Int))
            * (N : Int) * (D : Int)) =
        ((L ^ (k - 1) : Nat) : Int) * ((((k - 1) * (k - 1) : Nat) : Int) * (m : Int) * (N : Int) * (D : Int))
        + ((L ^ (k - 1) : Nat) : Int) * (((k * k - k + 1 : Nat) : Int) * (N : Int) * (D : Int)) := by
      rw [Int.add_mul, Int.add_mul, Int.mul_add]
    omega
  have hL_pow_pos : (0 : Int) < ((L ^ (k - 1) : Nat) : Int) := by
    have := pow_pos_of_pos hL_pos (k - 1)
    omega
  exact Int.le_of_mul_le_mul_left hcombined hL_pow_pos

/-! ## Section 3. General Round-`r` Sherali-Adams (`SARoundFeasible`) and Sharp Universal Barrier -/

/-- Exact binomial coefficient `C(n, m)`. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, m + 1 => binom n m + binom n (m + 1)

private theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

private theorem binom_gt_zero {n m : Nat} (h : n < m) : binom n m = 0 := by
  induction n generalizing m with
  | zero => cases m with | zero => omega | succ _ => rfl
  | succ x ih =>
    cases m with
    | zero => omega
    | succ y =>
      simp only [binom]
      rw [ih (by omega), ih (by omega)]

private theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [binom, ih, binom_gt_zero (Nat.lt_succ_self m)]

private theorem binom_one_right (n : Nat) : binom n 1 = n := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [binom, binom_zero_right, ih]; omega

private theorem binom_succ_self (n : Nat) : binom (n + 1) n = n + 1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have hdef : binom (m + 1 + 1) (m + 1) = binom (m + 1) m + binom (m + 1) (m + 1) := rfl
    rw [hdef, ih, binom_self]

private theorem binom_succ_mul (n m : Nat) :
    (m + 1) * binom (n + 1) (m + 1) = (n + 1) * binom n m := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => rfl
    | succ k => simp [binom]
  | succ x ih =>
    cases m with
    | zero =>
      simp only [Nat.zero_add, Nat.one_mul, binom_one_right, binom_zero_right, Nat.mul_one]
    | succ k =>
      have hdef : binom (x + 1 + 1) (k + 1 + 1) = binom (x + 1) (k + 1) + binom (x + 1) (k + 1 + 1) := rfl
      rw [hdef, Nat.mul_add]
      have h1 := ih (k + 1)
      have h2 := ih k
      have hsplit : (k + 1 + 1) * binom (x + 1) (k + 1) =
          (k + 1) * binom (x + 1) (k + 1) + binom (x + 1) (k + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hsplit, h1, h2]
      have hpascal : binom (x + 1) (k + 1) = binom x k + binom x (k + 1) := rfl
      have hrhs : (x + 1 + 1) * binom (x + 1) (k + 1) =
          (x + 1) * binom (x + 1) (k + 1) + binom (x + 1) (k + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hrhs]
      have hexp : (x + 1) * binom (x + 1) (k + 1) =
          (x + 1) * binom x k + (x + 1) * binom x (k + 1) := by
        rw [hpascal, Nat.mul_add]
      omega

private theorem binom_mono_left {n1 n2 m : Nat} (h : n1 ≤ n2) :
    binom n1 m ≤ binom n2 m := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    cases m with
    | zero => simp [binom_zero_right]
    | succ k =>
      simp only [binom]
      omega

/-- Inclusion-exclusion Sherali-Adams atom `E[∏_{i ∈ I} x_i ∏_{j ∈ J} (1 - x_j)]`. -/
def saAtom (y : List Nat → Int) (I : List Nat) : List Nat → Int
  | [] => y I
  | j :: js => saAtom y I js - saAtom y (j :: I) js

/-- Multiply an atom by `x_e` using the Boolean idempotence laws `x_e^2 = x_e`, `x_e(1 - x_e) = 0`. -/
def saAtomMulX (y : List Nat → Int) (I J : List Nat) (e : Nat) : Int :=
  if e ∈ I then saAtom y I J
  else if e ∈ J then 0
  else saAtom y (e :: I) J

/-- Full Round-`r` Sherali-Adams LP relaxation of the `k`-AP hypergraph `H_k(N)` scaled by `D > 0`. -/
structure SARoundFeasible (k r N D : Nat) (y : List Nat → Int) : Prop where
  D_pos : 0 < D
  y_empty : y [] = (D : Int)
  atom_nonneg : ∀ I J : List Nat, I.Nodup → J.Nodup →
    (∀ x ∈ I, x < N) → (∀ x ∈ J, x < N) → (∀ x ∈ I, x ∉ J) →
    I.length + J.length ≤ r + 1 → 0 ≤ saAtom y I J
  ap_lift_nonneg : ∀ (a d : Nat) (I J : List Nat),
    0 < d → a + (k - 1) * d < N →
    I.Nodup → J.Nodup →
    (∀ x ∈ I, x < N) → (∀ x ∈ J, x < N) → (∀ x ∈ I, x ∉ J) →
    I.length + J.length ≤ r →
    0 ≤ ((k - 1 : Nat) : Int) * saAtom y I J - sumR k (fun t => saAtomMulX y I J (a + t * d))

def sharpD (k r : Nat) : Nat := (k - 1) * binom (r + k - 1) (k - 1) + 1
def sharpNum (k r : Nat) : Nat := (k - 1) * binom (r + k - 2) (k - 2)

def sharpMoment (k r : Nat) : Nat → Int
  | 0 => (sharpD k r : Int)
  | t + 1 =>
    if t + 1 ≤ k - 1 then
      (((k - 1) * binom (r + k - 1 - (t + 1)) (k - 1 - (t + 1)) : Nat) : Int)
    else 0

def sharpY (k r : Nat) (S : List Nat) : Int :=
  sharpMoment k r S.length

def diffIter (f : Nat → Int) : Nat → Nat → Int
  | a, 0 => f a
  | a, b + 1 => diffIter f a b - diffIter f (a + 1) b

private theorem saAtom_symm (f : Nat → Int) (I J : List Nat) :
    saAtom (fun S => f S.length) I J = diffIter f I.length J.length := by
  induction J generalizing I with
  | nil => rfl
  | cons j js ih =>
    simp only [saAtom, diffIter, List.length_cons]
    rw [ih I, ih (j :: I)]
    rfl

private theorem diffIter_add (f g : Nat → Int) (a b : Nat) :
    diffIter (fun t => f t + g t) a b = diffIter f a b + diffIter g a b := by
  induction b generalizing a with
  | zero => rfl
  | succ m ih =>
    simp only [diffIter, ih a, ih (a + 1)]
    omega

private theorem diffIter_mul_left (c : Int) (f : Nat → Int) (a b : Nat) :
    diffIter (fun t => c * f t) a b = c * diffIter f a b := by
  induction b generalizing a with
  | zero => rfl
  | succ m ih =>
    simp only [diffIter, ih a, ih (a + 1), Int.mul_sub]

private theorem diffIter_delta0 (a b : Nat) :
    diffIter (fun t => if t = 0 then (1 : Int) else 0) a b =
      if a = 0 then (1 : Int) else 0 := by
  induction b generalizing a with
  | zero => rfl
  | succ m ih =>
    simp only [diffIter, ih a, ih (a + 1)]
    simp

private theorem diffIter_binom (M K : Nat) :
    ∀ b a, a + b ≤ M →
      diffIter (fun t => if t ≤ K then (binom (M - t) (K - t) : Int) else 0) a b =
        if a ≤ K then (binom (M - a - b) (K - a) : Int) else 0 := by
  intro b
  induction b with
  | zero =>
    intro a _
    simp [diffIter]
  | succ m ih =>
    intro a hab
    simp only [diffIter]
    rw [ih a (by omega), ih (a + 1) (by omega)]
    by_cases ha : a ≤ K
    · simp only [ha, ↓reduceIte]
      by_cases ha1 : a + 1 ≤ K
      · simp only [ha1, ↓reduceIte]
        have hM : M - a - m = (M - a - (m + 1)) + 1 := by omega
        have hK : K - a = (K - (a + 1)) + 1 := by omega
        have hsub : M - (a + 1) - m = M - a - (m + 1) := by omega
        have hpas : binom (M - a - m) (K - a) =
            binom (M - a - (m + 1)) (K - (a + 1)) + binom (M - a - (m + 1)) (K - a) := by
          have h1 : binom ((M - a - (m + 1)) + 1) ((K - (a + 1)) + 1) =
              binom (M - a - (m + 1)) (K - (a + 1)) + binom (M - a - (m + 1)) ((K - (a + 1)) + 1) := rfl
          rw [← hM, ← hK] at h1
          exact h1
        rw [hsub, hpas, Int.natCast_add]
        omega
      · simp only [ha1, ↓reduceIte, Int.sub_zero]
        have hK0 : K - a = 0 := by omega
        rw [hK0, binom_zero_right, binom_zero_right]
    · have ha1 : ¬ a + 1 ≤ K := by omega
      simp [ha, ha1]

private theorem sharp_atom_formula (k r : Nat) (_hk : 3 ≤ k) (I J : List Nat)
    (hlen : I.length + J.length ≤ r + k - 1) :
    saAtom (sharpY k r) I J =
      (if I.length = 0 then (1 : Int) else 0)
      + if I.length ≤ k - 1 then
          ((k - 1 : Nat) : Int) * (binom (r + k - 1 - I.length - J.length) (k - 1 - I.length) : Int)
        else 0 := by
  unfold sharpY
  rw [saAtom_symm]
  have hdecomp : sharpMoment k r = fun t =>
      (if t = 0 then (1 : Int) else 0)
      + ((k - 1 : Nat) : Int) * (if t ≤ k - 1 then (binom (r + k - 1 - t) (k - 1 - t) : Int) else 0) := by
    funext t
    cases t with
    | zero =>
      simp only [sharpMoment, sharpD, ↓reduceIte, Nat.zero_le, Nat.sub_zero, Int.natCast_add,
        Int.natCast_mul]
      have h1 : ((1 : Nat) : Int) = 1 := rfl
      rw [h1]; omega
    | succ s =>
      simp only [sharpMoment, Nat.succ_ne_zero, ↓reduceIte, Int.zero_add]
      split
      · rw [Int.natCast_mul]
      · rw [Int.mul_zero]
  rw [hdecomp, diffIter_add, diffIter_delta0, diffIter_mul_left,
      diffIter_binom (r + k - 1) (k - 1) J.length I.length hlen]
  by_cases hle : I.length ≤ k - 1
  · simp [hle]
  · simp [hle]

private theorem count_mem_ap_le (a d : Nat) (hd : 0 < d) (L : List Nat) :
    ∀ n, (sumR n (fun t => if a + t * d ∈ L then (1 : Int) else 0)) ≤ (L.length : Int) := by
  intro n
  induction L with
  | nil =>
    have h0 : sumR n (fun t => if a + t * d ∈ ([] : List Nat) then (1 : Int) else 0) = 0 := by
      have h1 : sumR n (fun t => if a + t * d ∈ ([] : List Nat) then (1 : Int) else 0) =
          sumR n (fun _ => (0 : Int)) := sumR_congr (fun t _ => by simp)
      rw [h1, sumR_const_val, Int.mul_zero]
    rw [h0]; exact Int.le_refl 0
  | cons x xs ih =>
    simp only [List.length_cons, Int.natCast_add]
    have h1 : ((1 : Nat) : Int) = 1 := rfl
    rw [h1]
    have hle : sumR n (fun t => if a + t * d ∈ x :: xs then (1 : Int) else 0) ≤
        sumR n (fun t => (if a + t * d = x then (1 : Int) else 0) +
                         (if a + t * d ∈ xs then (1 : Int) else 0)) :=
      sumR_le_sumR (fun t _ => by
        simp only [List.mem_cons]
        by_cases ha : a + t * d = x
        · simp only [ha, true_or, ↓reduceIte]
          by_cases hb : x ∈ xs <;> simp [hb]
        · by_cases hb : a + t * d ∈ xs <;> simp [ha, hb])
    rw [sumR_add_fn] at hle
    have hx : sumR n (fun t => if a + t * d = x then (1 : Int) else 0) =
        ((countHits n a d x : Nat) : Int) := by
      clear ih hle
      induction n with
      | zero => rfl
      | succ m ihm =>
        simp only [sumR, countHits, ihm]
        by_cases ha : a + m * d = x
        · simp [ha, Int.natCast_add]
        · simp [ha]
    have hx1 := countHits_le_one n a d x hd
    omega

/-- **MAIN THEOREM 2 (STRICTLY SHARPER UNIVERSAL ROUND-`r` SHERALI-ADAMS BARRIER FOR ALL `k ≥ 3, r ≥ 0`)**:
    `SA_r(H_k(N)) / N ≥ (k - 1) * C(r + k - 2, k - 2) / ((k - 1) * C(r + k - 1, k - 1) + 1)`. -/
theorem sa_round_r_sharp_lower_all_k (k r N : Nat) (hk : 3 ≤ k) :
    SARoundFeasible k r N (sharpD k r) (sharpY k r) ∧
    sumR N (fun i => sharpY k r [i]) = (sharpNum k r : Int) * (N : Int) := by
  constructor
  · refine {
      D_pos := by unfold sharpD; omega
      y_empty := by simp [sharpY, sharpMoment]
      atom_nonneg := fun I J _ _ _ _ _ hlen => by
        have hlen' : I.length + J.length ≤ r + k - 1 := by omega
        rw [sharp_atom_formula k r hk I J hlen']
        have h1 : (0 : Int) ≤ if I.length = 0 then (1 : Int) else 0 := by split <;> omega
        have h2 : (0 : Int) ≤ if I.length ≤ k - 1 then
            ((k - 1 : Nat) : Int) * (binom (r + k - 1 - I.length - J.length) (k - 1 - I.length) : Int)
          else 0 := by
          split
          · exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
          · exact Int.le_refl 0
        omega
      ap_lift_nonneg := fun a d I J hd _ _ _ _ _ _ hlen => by
        have hlen' : I.length + J.length ≤ r + k - 1 := by omega
        let P0 : Int := saAtom (sharpY k r) I J
        let P1 : Int := saAtom (sharpY k r) (0 :: I) J
        have hP1_eq : ∀ e : Nat, saAtom (sharpY k r) (e :: I) J = P1 := by
          intro e
          dsimp only [P1]
          rw [sharp_atom_formula k r hk (e :: I) J (by simp; omega)]
          rw [sharp_atom_formula k r hk (0 :: I) J (by simp; omega)]
          simp
        have hsum_split :
            sumR k (fun t => saAtomMulX (sharpY k r) I J (a + t * d)) =
              sumR k (fun t => if a + t * d ∈ I then (1 : Int) else 0) * P0
              + sumR k (fun t => if a + t * d ∉ I ∧ a + t * d ∉ J then (1 : Int) else 0) * P1 := by
          have h1 : sumR k (fun t => P0 * if a + t * d ∈ I then (1 : Int) else 0) =
              sumR k (fun t => if a + t * d ∈ I then P0 else 0) :=
            sumR_congr (fun t _ => by split <;> simp)
          have h2 : sumR k (fun t => P1 * if a + t * d ∉ I ∧ a + t * d ∉ J then (1 : Int) else 0) =
              sumR k (fun t => if a + t * d ∉ I ∧ a + t * d ∉ J then P1 else 0) :=
            sumR_congr (fun t _ => by split <;> simp)
          have hcomm1 : sumR k (fun t => if a + t * d ∈ I then (1 : Int) else 0) * P0 =
              P0 * sumR k (fun t => if a + t * d ∈ I then (1 : Int) else 0) := Int.mul_comm _ _
          have hcomm2 : sumR k (fun t => if a + t * d ∉ I ∧ a + t * d ∉ J then (1 : Int) else 0) * P1 =
              P1 * sumR k (fun t => if a + t * d ∉ I ∧ a + t * d ∉ J then (1 : Int) else 0) := Int.mul_comm _ _
          rw [hcomm1, hcomm2, ← sumR_mul_left, ← sumR_mul_left, h1, h2, ← sumR_add_fn]
          exact sumR_congr (fun t _ => by
            unfold saAtomMulX
            by_cases hi : a + t * d ∈ I
            · simp [hi, P0]
            · by_cases hj : a + t * d ∈ J
              · simp [hi, hj]
              · simp [hi, hj, hP1_eq])
        change 0 ≤ ((k - 1 : Nat) : Int) * P0 - sumR k (fun t => saAtomMulX (sharpY k r) I J (a + t * d))
        rw [hsum_split]
        let s1 : Int := sumR k (fun t => if a + t * d ∈ I then (1 : Int) else 0)
        let su : Int := sumR k (fun t => if a + t * d ∉ I ∧ a + t * d ∉ J then (1 : Int) else 0)
        change 0 ≤ ((k - 1 : Nat) : Int) * P0 - (s1 * P0 + su * P1)
        have hs1_nn : 0 ≤ s1 := sumR_nonneg (fun t _ => by split <;> omega)
        have hsu_nn : 0 ≤ su := sumR_nonneg (fun t _ => by split <;> omega)
        have hs1_le_I : s1 ≤ (I.length : Int) := count_mem_ap_le a d hd I k
        have hsum_s : s1 + su ≤ (k : Int) := by
          dsimp only [s1, su]
          rw [← sumR_add_fn]
          have hle := sumR_le_sumR (n := k)
            (f := fun t => (if a + t * d ∈ I then (1 : Int) else 0) + (if a + t * d ∉ I ∧ a + t * d ∉ J then (1 : Int) else 0))
            (g := fun _ => (1 : Int)) (fun t _ => by
              by_cases hi : a + t * d ∈ I <;> by_cases hj : a + t * d ∈ J <;> simp [hi, hj])
          rw [sumR_const_val, Int.mul_one] at hle
          exact hle
        let R : Nat := r + k - 1 - I.length - J.length
        have hR_ge : k - 1 ≤ R := by dsimp only [R]; omega
        have hP0_form : P0 = (if I.length = 0 then (1 : Int) else 0) +
            if I.length ≤ k - 1 then
              ((k - 1 : Nat) : Int) * (binom R (k - 1 - I.length) : Int)
            else 0 := sharp_atom_formula k r hk I J hlen'
        have hP1_form : P1 = if I.length + 1 ≤ k - 1 then
            ((k - 1 : Nat) : Int) * (binom (R - 1) (k - 1 - (I.length + 1)) : Int)
          else 0 := by
          have hf := sharp_atom_formula k r hk (0 :: I) J (by simp; omega)
          simp only [List.length_cons, Nat.succ_ne_zero, ↓reduceIte, Int.zero_add] at hf
          have hsub : r + k - 1 - (I.length + 1) - J.length = R - 1 := by dsimp only [R]; omega
          rw [hsub] at hf
          exact hf
        have hP1_nn : 0 ≤ P1 := by
          rw [hP1_form]
          split
          · exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
          · exact Int.le_refl 0
        have hsu_le : su * P1 ≤ ((k : Int) - s1) * P1 :=
          Int.mul_le_mul_of_nonneg_right (by omega) hP1_nn
        suffices hgoal : 0 ≤ (((k - 1 : Nat) : Int) - s1) * P0 - ((k : Int) - s1) * P1 by
          rw [Int.sub_mul] at hgoal
          omega
        by_cases hI0 : I.length = 0
        · have hs1_0 : s1 = 0 := by omega
          rw [hs1_0, Int.sub_zero, Int.sub_zero, hP0_form, hP1_form, hI0]
          have h1_le : 1 ≤ k - 1 := by omega
          simp only [↓reduceIte, Nat.zero_le, Nat.sub_zero, Nat.zero_add, h1_le]
          have hR_eq : R = (R - 1) + 1 := by omega
          have hk_eq : k - 1 = (k - 2) + 1 := by omega
          have hrec : (k - 1) * binom R (k - 1) = R * binom (R - 1) (k - 2) := by
            have hsm := binom_succ_mul (R - 1) (k - 2)
            rw [← hR_eq, ← hk_eq] at hsm
            exact hsm
          have hrec_int : ((k - 1 : Nat) : Int) * (binom R (k - 1) : Int) =
              (R : Int) * (binom (R - 1) (k - 2) : Int) := by
            rw [← Int.natCast_mul, ← Int.natCast_mul, hrec]
          have hsub2 : k - 1 - 1 = k - 2 := by omega
          rw [hsub2, hrec_int]
          have hfac : ((k - 1 : Nat) : Int) * (1 + (R : Int) * (binom (R - 1) (k - 2) : Int)) -
              (k : Int) * (((k - 1 : Nat) : Int) * (binom (R - 1) (k - 2) : Int)) =
              ((k - 1 : Nat) : Int) * (1 + ((R : Int) - (k : Int)) * (binom (R - 1) (k - 2) : Int)) := by
            rw [Int.mul_add, Int.mul_add, Int.mul_one, Int.sub_mul, Int.mul_sub]
            have a1 : ((k - 1 : Nat) : Int) * ((R : Int) * (binom (R - 1) (k - 2) : Int)) =
                ((k - 1 : Nat) : Int) * (R : Int) * (binom (R - 1) (k - 2) : Int) := by ac_rfl
            have a2 : (k : Int) * (((k - 1 : Nat) : Int) * (binom (R - 1) (k - 2) : Int)) =
                ((k - 1 : Nat) : Int) * ((k : Int) * (binom (R - 1) (k - 2) : Int)) := by ac_rfl
            rw [a1, a2]; omega
          rw [hfac]
          refine Int.mul_nonneg (Int.natCast_nonneg _) ?_
          by_cases hRk : R = k - 1
          · rw [hRk]
            have hself : binom (k - 1 - 1) (k - 2) = 1 := by
              have : k - 1 - 1 = k - 2 := by omega
              rw [this, binom_self]
            rw [hself]
            omega
          · have hR_ge_k : k ≤ R := by omega
            have h1 : 0 ≤ ((R : Int) - (k : Int)) * (binom (R - 1) (k - 2) : Int) :=
              Int.mul_nonneg (by omega) (Int.natCast_nonneg _)
            omega
        · by_cases hI_mid : I.length + 1 ≤ k - 1
          · have hI_le : I.length ≤ k - 1 := by omega
            rw [hP0_form, hP1_form]
            simp only [hI0, ↓reduceIte, Int.zero_add, hI_le, hI_mid]
            have hR_eq : R = (R - 1) + 1 := by omega
            have hq_eq : k - 1 - I.length = (k - 1 - (I.length + 1)) + 1 := by omega
            have hrec : (k - 1 - I.length) * binom R (k - 1 - I.length) =
                R * binom (R - 1) (k - 1 - (I.length + 1)) := by
              have hsm := binom_succ_mul (R - 1) (k - 1 - (I.length + 1))
              rw [← hR_eq, ← hq_eq] at hsm
              exact hsm
            have hR_pos : (0 : Int) < (R : Int) := by omega
            suffices hmulR : 0 ≤ (R : Int) * ((((k - 1 : Nat) : Int) - s1) *
                (((k - 1 : Nat) : Int) * (binom R (k - 1 - I.length) : Int))
                - ((k : Int) - s1) * (((k - 1 : Nat) : Int) * (binom (R - 1) (k - 1 - (I.length + 1)) : Int))) by
              have hmulR' : (R : Int) * 0 ≤ (R : Int) * ((((k - 1 : Nat) : Int) - s1) *
                  (((k - 1 : Nat) : Int) * (binom R (k - 1 - I.length) : Int))
                  - ((k : Int) - s1) * (((k - 1 : Nat) : Int) * (binom (R - 1) (k - 1 - (I.length + 1)) : Int))) := by
                rw [Int.mul_zero]; exact hmulR
              exact Int.le_of_mul_le_mul_left hmulR' hR_pos
            have hrec_int : (R : Int) * (binom (R - 1) (k - 1 - (I.length + 1)) : Int) =
                ((k - 1 - I.length : Nat) : Int) * (binom R (k - 1 - I.length) : Int) := by
              rw [← Int.natCast_mul, ← Int.natCast_mul, hrec]
            have hrew : (R : Int) * ((((k - 1 : Nat) : Int) - s1) *
                  (((k - 1 : Nat) : Int) * (binom R (k - 1 - I.length) : Int))
                  - ((k : Int) - s1) * (((k - 1 : Nat) : Int) * (binom (R - 1) (k - 1 - (I.length + 1)) : Int))) =
                (((R : Int) * (((k - 1 : Nat) : Int) - s1) - ((k : Int) - s1) * ((k - 1 - I.length : Nat) : Int))
                  * ((k - 1 : Nat) : Int)) * (binom R (k - 1 - I.length) : Int) := by
              rw [Int.mul_sub]
              have e1 : (R : Int) * ((((k - 1 : Nat) : Int) - s1) *
                  (((k - 1 : Nat) : Int) * (binom R (k - 1 - I.length) : Int))) =
                  ((R : Int) * (((k - 1 : Nat) : Int) - s1) * ((k - 1 : Nat) : Int)) *
                    (binom R (k - 1 - I.length) : Int) := by ac_rfl
              have e2 : (R : Int) * (((k : Int) - s1) *
                  (((k - 1 : Nat) : Int) * (binom (R - 1) (k - 1 - (I.length + 1)) : Int))) =
                  (((k : Int) - s1) * ((k - 1 : Nat) : Int)) *
                    ((R : Int) * (binom (R - 1) (k - 1 - (I.length + 1)) : Int)) := by ac_rfl
              have e3 : (((k : Int) - s1) * ((k - 1 : Nat) : Int)) *
                    (((k - 1 - I.length : Nat) : Int) * (binom R (k - 1 - I.length) : Int)) =
                  (((k : Int) - s1) * ((k - 1 - I.length : Nat) : Int) * ((k - 1 : Nat) : Int)) *
                    (binom R (k - 1 - I.length) : Int) := by ac_rfl
              rw [e1, e2, hrec_int, e3, ← Int.sub_mul, ← Int.sub_mul]
            rw [hrew]
            refine Int.mul_nonneg (Int.mul_nonneg ?_ (Int.natCast_nonneg _)) (Int.natCast_nonneg _)
            have hkm1_s1_nn : 0 ≤ ((k - 1 : Nat) : Int) - s1 := by omega
            have hstep1 : ((k - 1 : Nat) : Int) * (((k - 1 : Nat) : Int) - s1) ≤
                (R : Int) * (((k - 1 : Nat) : Int) - s1) :=
              Int.mul_le_mul_of_nonneg_right (by omega) hkm1_s1_nn
            by_cases hs1_0 : s1 = 0
            · rw [hs1_0, Int.sub_zero] at hstep1
              rw [hs1_0, Int.sub_zero, Int.sub_zero]
              have hq_le : ((k - 1 - I.length : Nat) : Int) ≤ ((k - 2 : Nat) : Int) := by omega
              have hstep2 : (k : Int) * ((k - 1 - I.length : Nat) : Int) ≤ (k : Int) * ((k - 2 : Nat) : Int) :=
                Int.mul_le_mul_of_nonneg_left hq_le (by omega)
              have hid : ((k - 1 : Nat) : Int) * ((k - 1 : Nat) : Int) - (k : Int) * ((k - 2 : Nat) : Int) = 1 := by
                have e1 : ((k - 1 : Nat) : Int) = (k : Int) - 1 := by omega
                have e2 : ((k - 2 : Nat) : Int) = (k : Int) - 2 := by omega
                rw [e1, e2, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
                omega
              omega
            · have hq_le : ((k - 1 - I.length : Nat) : Int) ≤ ((k - 1 : Nat) : Int) - s1 := by omega
              have hstep2 : ((k : Int) - s1) * ((k - 1 - I.length : Nat) : Int) ≤
                  ((k : Int) - s1) * (((k - 1 : Nat) : Int) - s1) :=
                Int.mul_le_mul_of_nonneg_left hq_le (by omega)
              have hstep3 : ((k : Int) - s1) * (((k - 1 : Nat) : Int) - s1) ≤
                  ((k - 1 : Nat) : Int) * (((k - 1 : Nat) : Int) - s1) :=
                Int.mul_le_mul_of_nonneg_right (by omega) hkm1_s1_nn
              omega
          · rw [hP1_form]
            simp only [hI_mid, ↓reduceIte, Int.mul_zero, Int.sub_zero]
            by_cases hI_eq : I.length = k - 1
            · rw [hP0_form]
              simp only [hI0, ↓reduceIte, Int.zero_add]
              have hle' : I.length ≤ k - 1 := by omega
              simp only [hle', ↓reduceIte]
              have hP0_nn : 0 ≤ ((k - 1 : Nat) : Int) * (binom R (k - 1 - I.length) : Int) :=
                Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
              exact Int.mul_nonneg (by omega) hP0_nn
            · have hnot : ¬ I.length ≤ k - 1 := by omega
              rw [hP0_form]
              simp [hI0, hnot]
    }
  · have hcongr : sumR N (fun i => sharpY k r [i]) = sumR N (fun _ => (sharpNum k r : Int)) :=
      sumR_congr (fun i _ => by
        simp only [sharpY, List.length_singleton, sharpMoment, sharpNum]
        have h1 : 1 ≤ k - 1 := by omega
        simp only [h1, ↓reduceIte]
        have e1 : r + k - 1 - 1 = r + k - 2 := by omega
        have e2 : k - 1 - 1 = k - 2 := by omega
        rw [e1, e2])
    rw [hcongr, sumR_const_val, Int.mul_comm]

/-! ## Section 4. Strict Dominance Over `(k - 1)/(r + k)` and Exact Closed-Form Specializations -/

/-- **Strict Dominance Theorem**: For EVERY `k ≥ 3` and EVERY `r ≥ 1`, our universal barrier
    `sharpNum k r / sharpD k r` is **STRICTLY GREATER** than `(k - 1) / (r + k)`. -/
theorem sa_round_r_strictly_beats_naive (k r : Nat) (hk : 3 ≤ k) (hr : 1 ≤ r) :
    (k - 1) * sharpD k r < (r + k) * sharpNum k r := by
  unfold sharpD sharpNum
  have h1 : r + k - 1 = (r + k - 2) + 1 := by omega
  have h2 : k - 1 = (k - 2) + 1 := by omega
  have hrec : (k - 1) * binom (r + k - 1) (k - 1) = (r + k - 1) * binom (r + k - 2) (k - 2) := by
    have hsm := binom_succ_mul (r + k - 2) (k - 2)
    rw [← h1, ← h2] at hsm
    exact hsm
  rw [hrec]
  have hC_ge2 : 2 ≤ binom (r + k - 2) (k - 2) := by
    have hmono : binom (k - 1) (k - 2) ≤ binom (r + k - 2) (k - 2) :=
      binom_mono_left (by omega)
    have hval : binom (k - 1) (k - 2) = k - 1 := by
      have hss := binom_succ_self (k - 2)
      rw [← h2] at hss
      exact hss
    omega
  have hrk : r + k = (r + k - 1) + 1 := by omega
  let C := binom (r + k - 2) (k - 2)
  change (k - 1) * ((r + k - 1) * C + 1) < (r + k) * ((k - 1) * C)
  have hRHS : (r + k) * ((k - 1) * C) = (k - 1) * ((r + k - 1) * C) + (k - 1) * C := by
    have hstep : (r + k - 1 + 1) * ((k - 1) * C) = (k - 1) * ((r + k - 1) * C) + (k - 1) * C := by
      rw [Nat.add_mul, Nat.one_mul]; ac_rfl
    rw [← hrk] at hstep
    exact hstep
  have hLHS : (k - 1) * ((r + k - 1) * C + 1) = (k - 1) * ((r + k - 1) * C) + (k - 1) := by
    rw [Nat.mul_add, Nat.mul_one]
  rw [hRHS, hLHS]
  have hlt : k - 1 < (k - 1) * C := by
    calc k - 1 = (k - 1) * 1 := (Nat.mul_one _).symm
      _ < (k - 1) * 2 := by omega
      _ ≤ (k - 1) * C := Nat.mul_le_mul_left _ hC_ge2
  omega

/-- **Exact Closed Form at `k = 3` (all rounds `r ≥ 0`)**:
    `sharpNum 3 r = 2 * (r + 1)` and `sharpD 3 r = r^2 + 3 * r + 3`. -/
theorem sharp_k3_closed_form (r : Nat) :
    sharpNum 3 r = 2 * (r + 1) ∧ sharpD 3 r = r * r + 3 * r + 3 := by
  unfold sharpNum sharpD
  have h1 : r + 3 - 2 = r + 1 := by omega
  have h2 : r + 3 - 1 = r + 2 := by omega
  rw [h1, h2]
  constructor
  · simp [binom_one_right]
  · have htri : 2 * binom (r + 2) 2 = (r + 2) * (r + 1) := by
      have hsm := binom_succ_mul (r + 1) 1
      rw [binom_one_right] at hsm
      exact hsm
    rw [show 3 - 1 = 2 by rfl, htri]
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega

/-- **Exact Matching at `r = 1` for ALL `k ≥ 3`**:
    `sharpNum k 1 / sharpD k 1 = (k - 1)^2 / (k^2 - k + 1)` (matches Theorem 1 identically). -/
theorem sharp_r1_matches_sa1_exact (k : Nat) (hk : 3 ≤ k) :
    sharpNum k 1 = (k - 1) * (k - 1) ∧ sharpD k 1 = sa1D k := by
  unfold sharpNum sharpD sa1D
  have h1 : 1 + k - 2 = (k - 2) + 1 := by omega
  have h2 : 1 + k - 1 = (k - 1) + 1 := by omega
  constructor
  · rw [h1, binom_succ_self]; congr 1; omega
  · rw [h2, binom_succ_self]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
    have e1 : m + 3 - 1 = m + 2 := by omega
    rw [e1]
    have p1 : (m + 2) * (m + 2 + 1) + 1 = m * m + 5 * m + 7 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have p2 : (m + 3) * (m + 3) - (m + 3) + 1 = m * m + 5 * m + 7 := by
      have : (m + 3) * (m + 3) = m * m + 6 * m + 9 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      omega
    omega

/-- Concrete exact values at `(k, r) = (3,0), (3,1), (3,2), (3,3), (4,1), (4,2), (5,1)`. -/
theorem sharp_concrete_values :
    sharpNum 3 0 = 2 ∧ sharpD 3 0 = 3 ∧
    sharpNum 3 1 = 4 ∧ sharpD 3 1 = 7 ∧
    sharpNum 3 2 = 6 ∧ sharpD 3 2 = 13 ∧
    sharpNum 3 3 = 8 ∧ sharpD 3 3 = 21 ∧
    sharpNum 4 1 = 9 ∧ sharpD 4 1 = 13 ∧
    sharpNum 4 2 = 18 ∧ sharpD 4 2 = 31 ∧
    sharpNum 5 1 = 16 ∧ sharpD 5 1 = 21 := by
  decide

end SAHierarchyExact
