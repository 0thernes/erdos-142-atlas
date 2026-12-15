/-!
# Unconditional Rankin k = 17 Lower Bound and Collapse of the Adjacent-Length Ghost to [3, 16]

This standalone zero-Mathlib Lean 4.36.0 file proves two major results:

1. **General Rankin Sphere-Constant Theorem & Unconditional `k = 17` Lower Bound:**
   Using forward finite differences `diff`, the discrete Leibniz rule `diff_mul`,
   general order-`r` carry-free base-`q` digit peeling, and a four-layer iterated
   sum-of-squares construction (`m = 4`, `k = 2^4 + 1 = 17`), we prove completely
   unconditionally from scratch that for every `u ≥ 7` and every `N` with
   `2^(u^5) ≤ N ≤ 2^((u+1)^5)`:
     `N ≤ 2^(49 * u + 30) * r 17 N`.

2. **Collapse of the Adjacent-Length Ghost from `[3, 64]` to `[3, 16]`:**
   At the exact discrete scale `L11_50 n = floor((Nat.log2 n)^(11/50))` (note
   `1/5 < 11/50 < 1/4`, matching `c0ldzy17`'s `AllSubquarterBounds` at `s = 11/50`),
   we prove completely unconditionally `¬ Large L11_50 17`, together with `grow`
   and `scale`, and combine them with `AdjacentWindows.power_windows` (included
   verbatim) to prove:
     `Large L11_50 3 → ∃ j, 3 ≤ j ∧ j ≤ 16 ∧ ∃ P > 0, ∀ H ≥ 2, ∀ b, ∃ y ≥ b,
       ∀ n, n ≤ y → y ≤ n^H → 2^(L11_50 n / P) * r j n ≤ r (j + 1) n`.

Zero Mathlib, zero sorry, standard axioms only.
Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
-/

set_option autoImplicit false

namespace RankinK17Ghost16

/-! ## Section 1: Extremal k-AP-free function r(k, n) and AdjacentWindows core -/

def countAt (s : Nat → Nat) (A : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countAt s A n + if A (s n) then 1 else 0

def free (k n : Nat) (A : Nat → Bool) : Prop :=
  ∀ a d : Nat, 0 < d → (∀ i : Nat, i < k → a + i * d < n ∧ A (a + i * d) = true) → False

private theorem best (P : Nat → Prop) (h : P 0) (b : Nat) :
    ∃ x, P x ∧ x ≤ b ∧ ∀ y, P y → y ≤ b → y ≤ x := by
  induction b with
  | zero => exact ⟨0, h, Nat.le_refl _, fun _ _ hy => hy⟩
  | succ b ih =>
    by_cases hx : P (b + 1)
    · exact ⟨_, hx, Nat.le_refl _, fun _ _ hy => hy⟩
    · obtain ⟨x, hp, hb, hm⟩ := ih
      refine ⟨x, hp, by omega, fun y py hy => hm y py ?_⟩
      have : y ≠ b + 1 := fun eq => hx (eq ▸ py)
      omega

theorem countAt_le (s : Nat → Nat) (A : Nat → Bool) (n : Nat) : countAt s A n ≤ n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => rw [countAt]; split <;> omega

def optimal (k n x : Nat) : Prop :=
  (∃ A, free k n A ∧ countAt id A n = x) ∧ ∀ A, free k n A → countAt id A n ≤ x

theorem attained (k n : Nat) (hk : 0 < k) : ∃ x, optimal k n x := by
  have h0 : ∃ A, free k n A ∧ countAt id A n = 0 := by
    refine ⟨fun _ => false, ?_, ?_⟩
    · intro a d _ h
      exact Bool.false_ne_true (h 0 hk).2
    · induction n with
      | zero => rfl
      | succ n ih => simp [countAt, ih]
  obtain ⟨x, hx, _, hm⟩ := best (fun x => ∃ A, free k n A ∧ countAt id A n = x) h0 n
  exact ⟨x, hx, fun A hf => hm _ ⟨A, hf, rfl⟩ (countAt_le id A n)⟩

noncomputable def r (k n : Nat) : Nat :=
  if h : 0 < k then Classical.choose (attained k n h) else 0

theorem opt {k : Nat} (hk : 0 < k) (n : Nat) : optimal k n (r k n) := by
  simp only [r, hk, dite_true]
  exact Classical.choose_spec (attained k n hk)

theorem take_free {A : Nat → Bool} {k n x y : Nat} (hf : free k n A) (h : x + y ≤ n) :
    free k y (fun i => A (x + i)) := by
  intro a d hd hp
  apply hf (x + a) d hd
  intro i hi
  obtain ⟨hb, ha⟩ := hp i hi
  exact ⟨by omega, by simpa [Nat.add_assoc] using ha⟩

theorem split_count (A : Nat → Bool) (x y : Nat) :
    countAt id A (x + y) = countAt id A x + countAt id (fun i => A (x + i)) y := by
  induction y with
  | zero => simp [countAt]
  | succ y ih =>
    let B := fun i => A (x + i)
    change countAt id A (x + y) + (if A (x + y) then 1 else 0) =
      countAt id A x + (countAt id B y + (if A (x + y) then 1 else 0))
    rw [ih, Nat.add_assoc]

theorem positive {k n : Nat} (hk : 2 ≤ k) (hn : 0 < n) : 0 < r k n := by
  let A := fun i : Nat => decide (i = 0)
  have hf : free k n A := by
    intro a d hd hp
    have hv := (hp 1 (by omega)).2
    simp [A] at hv
    omega
  have hc := (opt (show 0 < k by omega) n).2 A hf
  have h := split_count A 1 (n - 1)
  rw [Nat.add_sub_of_le hn] at h
  have h1 : countAt id A 1 = 1 := rfl
  omega

theorem subadd (k x y : Nat) : r k (x + y) ≤ r k x + r k y := by
  by_cases hk : 0 < k
  · obtain ⟨A, hf, he⟩ := (opt hk (x + y)).1
    have hl : free k x A := by
      simpa using take_free (x := 0) (y := x) hf (by omega)
    rw [← he, split_count]
    exact Nat.add_le_add ((opt hk x).2 A hl) ((opt hk y).2 _ (take_free hf (Nat.le_refl _)))
  · simp [r, hk]

theorem mono (k x y : Nat) (h : x ≤ y) : r k x ≤ r k y := by
  by_cases hk : 0 < k
  · obtain ⟨A, hf, he⟩ := (opt hk x).1
    let B := fun i => if i < x then A i else false
    have hb : free k y B := by
      intro a d hd hp
      apply hf a d hd
      intro i hi
      have hbi := (hp i hi).2
      simp [B] at hbi
      exact hbi
    have same : ∀ t, t ≤ x → countAt id B t = countAt id A t := by
      intro t
      induction t with
      | zero => simp [countAt]
      | succ t ih =>
        intro ht
        rw [countAt, countAt, ih (by omega)]
        simp [B, show t < x by omega]
    have hxy := split_count B x (y - x)
    rw [Nat.add_sub_of_le h, same x (Nat.le_refl _), he] at hxy
    have := (opt hk y).2 B hb
    omega
  · simp [r, hk]

theorem blocks (k x y : Nat) (hx : 0 < x) :
    r k y * x ≤ r k x * (y + x) := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases h : y ≤ x
    · have hm := mono k y x h
      calc
        r k y * x ≤ r k x * x := Nat.mul_le_mul_right x hm
        _ ≤ r k x * (y + x) := Nat.mul_le_mul_left _ (by omega)
    · have hsub := subadd k x (y - x)
      rw [Nat.add_sub_of_le (by omega)] at hsub
      have hih := ih (y - x) (by omega)
      calc
        r k y * x ≤ (r k x + r k (y - x)) * x := Nat.mul_le_mul_right x hsub
        _ = r k x * x + r k (y - x) * x := Nat.add_mul _ _ _
        _ ≤ r k x * x + r k x * ((y - x) + x) := Nat.add_le_add_left hih _
        _ = r k x * (y + x) := by
            rw [Nat.sub_add_cancel (by omega), ← Nat.mul_add]; congr 1; omega

theorem density (k x y : Nat) (hx : 0 < x) (hxy : x ≤ y) :
    r k y * x ≤ 2 * r k x * y := by
  calc
    r k y * x ≤ r k x * (y + x) := blocks k x y hx
    _ ≤ r k x * (2 * y) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * r k x * y := by ac_rfl

def Large (L : Nat → Nat) (k : Nat) : Prop :=
  ∃ A, 0 < A ∧ ∃ B, ∀ n ≥ B, 2 ^ (L n / A) * r k n ≤ n

theorem boundary (P : Nat → Prop) (k : Nat) (lo : 3 ≤ k) (start : P 3) (stop : ¬ P k) :
    ∃ j, 3 ≤ j ∧ j < k ∧ P j ∧ ¬ P (j + 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hk : 3 ≤ k := by
      have : k + 1 ≠ 3 := fun he => stop (he.symm ▸ start)
      omega
    by_cases h : P k
    · exact ⟨k, hk, by omega, h, stop⟩
    · obtain ⟨j, hj, hlt, hp, hn⟩ := ih hk h
      exact ⟨j, hj, by omega, hp, hn⟩

theorem transfer {j n y u v w : Nat} (hn : 0 < n) (hy : n ≤ y)
    (num : 2 ^ u * r j n ≤ n) (den : y < 2 ^ v * r (j + 1) y)
    (budget : w + v + 1 ≤ u) : 2 ^ w * r j n ≤ r (j + 1) n := by
  have hp : 0 < 2 ^ v * 2 * y := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide))
    (by decide)) (by omega)
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    _ = (2 ^ (w + v + 1) * r j n) * y := by rw [Nat.pow_succ, Nat.pow_add]; ac_rfl
    _ ≤ (2 ^ u * r j n) * y := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) budget))
    _ ≤ n * y := Nat.mul_le_mul_right _ num
    _ ≤ n * (2 ^ v * r (j + 1) y) := Nat.mul_le_mul_left _ (Nat.le_of_lt den)
    _ = 2 ^ v * (r (j + 1) y * n) := by ac_rfl
    _ ≤ 2 ^ v * (2 * r (j + 1) n * y) := Nat.mul_le_mul_left _ (density _ _ _ hn hy)
    _ = _ := by ac_rfl

theorem power_windows (L : Nat → Nat) (k : Nat) (hk : 3 ≤ k)
    (grow : ∀ a, ∃ B, ∀ n ≥ B, a ≤ L n)
    (scale : ∀ H ≥ 2, ∃ C, 0 < C ∧ ∃ B, ∀ n ≥ B, ∀ y ≤ n ^ H, L y ≤ L n * C)
    (start : Large L 3) (stop : ¬ Large L k) :
    ∃ j, 3 ≤ j ∧ j < k ∧ ∃ P, 0 < P ∧ ∀ H ≥ 2, ∀ b, ∃ y ≥ b,
      ∀ n, n ≤ y → y ≤ n ^ H → 2 ^ (L n / P) * r j n ≤ r (j + 1) n := by
  obtain ⟨j, hj, hk', ⟨A, hA, B, hB⟩, hs⟩ := boundary (Large L) k hk start stop
  refine ⟨j, hj, hk', A * 4, by omega, ?_⟩
  intro H hH b
  obtain ⟨C, hC, M, hM⟩ := scale H hH
  obtain ⟨N, hN⟩ := grow A
  let T := B + M + N + 1
  let Q := A * 4 * C
  have hQ : 0 < Q := Nat.mul_pos (by omega) hC
  have ex : ∃ y ≥ b + T ^ H + 1, y < 2 ^ (L y / Q) * r (j + 1) y := by
    apply Classical.byContradiction
    intro no
    exact hs ⟨Q, hQ, b + T ^ H + 1, fun y hy => Nat.le_of_not_gt (fun h => no ⟨y, hy, h⟩)⟩
  obtain ⟨y, hy, hd⟩ := ex
  refine ⟨y, by omega, ?_⟩
  intro n hny hyn
  have ht : T < n := by
    apply Nat.lt_of_not_le
    intro h
    have := Nat.pow_le_pow_left h H
    omega
  unfold T at ht
  apply transfer (by omega) hny (hB n (by omega)) hd
  have hv : L y / Q ≤ L n / (A * 4) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < A * 4)).mpr
    apply Nat.le_of_mul_le_mul_right _ hC
    rw [Nat.mul_assoc]
    exact Nat.le_trans (Nat.div_mul_le_self (L y) Q) (hM n (by omega) y hyn)
  have hu : 1 ≤ L n / A := (Nat.le_div_iff_mul_le hA).mpr (by
    rw [Nat.one_mul]; exact hN n (by omega))
  rw [← Nat.div_div_eq_div_mul (L n) A 4] at hv ⊢
  omega

/-! ## Section 2: General Forward Finite Differences, Leibniz Rule & Sphere-Constant Theorem -/

/-- Forward finite difference operator of order `r`. -/
def diff : Nat → (Nat → Int) → Nat → Int
  | 0, f, j => f j
  | r + 1, f, j => diff r f (j + 1) - diff r f j

/-- Sum of `f 0 + ... + f (n - 1)` in `Int`. -/
def sumInt (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumInt f n + f n

/-- Pascal binomial coefficient. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_diag (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h0 : ∀ m k, m < k → binom m k = 0 := by
      intro m
      induction m with
      | zero => intro k hk; cases k with | zero => omega | succ k => rfl
      | succ m ihm =>
        intro k hk
        cases k with
        | zero => omega
        | succ k => simp only [binom, ihm k (by omega), ihm (k + 1) (by omega)]
    simp only [binom, ih, h0 n (n + 1) (by omega)]

theorem binom_gt {n k : Nat} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => simp only [binom, ih (k := k) (by omega), ih (k := k + 1) (by omega)]

theorem binom_pos {n k : Nat} (h : k ≤ n) : 0 < binom n k := by
  induction n generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    subst hk; decide
  | succ n ih =>
    cases k with
    | zero => exact Nat.zero_lt_one
    | succ k =>
      simp only [binom]
      have := ih (k := k) (by omega)
      omega

theorem diff_add (r : Nat) (f g : Nat → Int) (j : Nat) :
    diff r (fun x => f x + g x) j = diff r f j + diff r g j := by
  induction r generalizing j with
  | zero => rfl
  | succ r ih => simp only [diff, ih]; omega

theorem diff_sub (r : Nat) (f g : Nat → Int) (j : Nat) :
    diff r (fun x => f x - g x) j = diff r f j - diff r g j := by
  induction r generalizing j with
  | zero => rfl
  | succ r ih => simp only [diff, ih]; omega

theorem diff_const_mul (r : Nat) (c : Int) (f : Nat → Int) (j : Nat) :
    diff r (fun x => c * f x) j = c * diff r f j := by
  induction r generalizing j with
  | zero => rfl
  | succ r ih => simp only [diff, ih]; grind

theorem diff_zero_of_const (r : Nat) (c : Int) (hr : 0 < r) (j : Nat) :
    diff r (fun _ => c) j = 0 := by
  cases r with
  | zero => omega
  | succ r =>
    clear hr
    induction r generalizing j with
    | zero => simp [diff]
    | succ r ih =>
      rw [diff, ih (j + 1), ih j]; rfl

theorem diff_succ_eq_diff_step (r : Nat) (f : Nat → Int) (j : Nat) :
    diff (r + 1) f j = diff r (fun x => f (x + 1) - f x) j := by
  induction r generalizing j with
  | zero => rfl
  | succ r ih =>
    rw [diff, ih (j + 1), ih j, diff]

theorem diff_shift (r : Nat) (f : Nat → Int) (j : Nat) :
    diff r (fun x => f (x + 1)) j = diff r f (j + 1) := by
  induction r generalizing j with
  | zero => rfl
  | succ r ih => simp only [diff, ih]

theorem sumInt_congr {n : Nat} {f g : Nat → Int} (h : ∀ k, k < n → f k = g k) :
    sumInt f n = sumInt g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumInt, ih (fun k hk => h k (by omega)), h n (by omega)]

theorem sumInt_add (n : Nat) (f g : Nat → Int) :
    sumInt (fun k => f k + g k) n = sumInt f n + sumInt g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumInt, ih]; omega

theorem diff_sumInt (r n : Nat) (F : Nat → Nat → Int) (j : Nat) :
    diff r (fun x => sumInt (fun i => F i x) n) j =
    sumInt (fun i => diff r (F i) j) n := by
  induction n with
  | zero =>
    cases r with
    | zero => rfl
    | succ r => exact diff_zero_of_const (r + 1) 0 (by omega) j
  | succ n ih =>
    simp only [sumInt]
    rw [diff_add, ih]

/-- Discrete Leibniz rule for forward finite differences:
    `Δ^r (f * g)(j) = ∑_{k=0}^r binom(r, k) * Δ^k f(j) * Δ^{r-k} g(j + k)`. -/
theorem diff_mul (r : Nat) (f g : Nat → Int) (j : Nat) :
    diff r (fun x => f x * g x) j =
    sumInt (fun k => (binom r k : Int) * diff k f j * diff (r - k) g (j + k)) (r + 1) := by
  induction r generalizing f g j with
  | zero => simp [diff, sumInt, binom]
  | succ r ih =>
    have hstep : (fun x => f (x + 1) * g (x + 1) - f x * g x) =
        (fun x => f x * (g (x + 1) - g x) + (f (x + 1) - f x) * g (x + 1)) := by
      funext x; grind
    rw [diff_succ_eq_diff_step, hstep, diff_add]
    rw [ih f (fun x => g (x + 1) - g x) j]
    rw [ih (fun x => f (x + 1) - f x) (fun x => g (x + 1)) j]
    -- Re-index both sums cleanly and combine via Pascal's rule!
    let T (k : Nat) : Int := (binom r k : Int) * diff k f j * diff (r + 1 - k) g (j + k)
    let U (k : Nat) : Int := (binom r k : Int) * diff (k + 1) f j * diff (r - k) g (j + (k + 1))
    have h1 : sumInt (fun k => (binom r k : Int) * diff k f j *
        diff (r - k) (fun x => g (x + 1) - g x) (j + k)) (r + 1) = sumInt T (r + 1) := by
      apply sumInt_congr
      intro k hk
      dsimp only [T]
      have hsub : r + 1 - k = (r - k) + 1 := by omega
      rw [hsub, diff_succ_eq_diff_step]
    have h2 : sumInt (fun k => (binom r k : Int) * diff k (fun x => f (x + 1) - f x) j *
        diff (r - k) (fun x => g (x + 1)) (j + k)) (r + 1) = sumInt U (r + 1) := by
      apply sumInt_congr
      intro k _
      dsimp only [U]
      rw [← diff_succ_eq_diff_step, diff_shift]
      have : j + k + 1 = j + (k + 1) := by omega
      rw [this]
    rw [h1, h2]
    let R (k : Nat) : Int := (binom (r + 1) k : Int) * diff k f j * diff (r + 1 - k) g (j + k)
    change sumInt T (r + 1) + sumInt U (r + 1) = sumInt R (r + 2)
    have hcomb : ∀ m : Nat, m ≤ r →
        sumInt T (m + 1) + sumInt U m = sumInt R (m + 1) := by
      intro m hm
      induction m with
      | zero =>
        simp only [sumInt, T, R, binom]; omega
      | succ m ihm =>
        have hprev := ihm (by omega)
        change sumInt T (m + 1) + T (m + 1) + (sumInt U m + U m) = sumInt R (m + 1) + R (m + 1)
        have hUm : U m = (binom r m : Int) * diff (m + 1) f j * diff (r + 1 - (m + 1)) g (j + (m + 1)) := by
          dsimp only [U]; rw [show r + 1 - (m + 1) = r - m by omega]
        have hRm : R (m + 1) = ((binom r m : Int) + (binom r (m + 1) : Int)) *
            diff (m + 1) f j * diff (r + 1 - (m + 1)) g (j + (m + 1)) := by
          dsimp only [R]; rw [binom, Int.natCast_add]
        have hTm : T (m + 1) = (binom r (m + 1) : Int) *
            diff (m + 1) f j * diff (r + 1 - (m + 1)) g (j + (m + 1)) := rfl
        rw [hRm, hUm, hTm]
        grind
    have htop := hcomb r (Nat.le_refl r)
    change sumInt T (r + 1) + (sumInt U r + U r) = sumInt R (r + 1) + R (r + 1)
    have hlast : U r = R (r + 1) := by
      dsimp only [U, R]
      rw [binom_diag r, binom_diag (r + 1), Nat.sub_self, Nat.sub_self]
    rw [hlast]
    omega

/-- Bounded-length polynomial vanishing: `diff deg f j = 0` for all `j` with `j + deg < len`. -/
def Vanishes (deg len : Nat) (f : Nat → Int) : Prop :=
  ∀ j : Nat, j + deg < len → diff deg f j = 0

theorem vanishes_higher {deg r len : Nat} {f : Nat → Int}
    (hr : deg ≤ r) (hv : Vanishes deg len f) : Vanishes r len f := by
  induction r with
  | zero =>
    have h0 : deg = 0 := by omega
    subst h0; exact hv
  | succ r ih =>
    by_cases h : deg = r + 1
    · subst h; exact hv
    · intro j hj
      have h1 := ih (by omega)
      rw [diff, h1 (j + 1) (by omega), h1 j (by omega)]; rfl

theorem vanishes_shift_eq {deg len : Nat} {f : Nat → Int}
    (hv : Vanishes (deg + 1) len f) :
    ∀ j, j + deg < len → diff deg f j = diff deg f 0 := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    have h0 := hv j (by omega)
    rw [diff] at h0
    have h1 := ih (by omega)
    omega

theorem vanishes_const {len : Nat} {f : Nat → Int} (hv : Vanishes 1 len f) :
    ∀ j, j < len → f j = f 0 := by
  have h := vanishes_shift_eq (deg := 0) hv
  intro j hj
  simpa [diff] using h j (by omega)

/-- Squaring a degree-≤M sequence gives a degree-≤2M sequence! -/
theorem vanishes_sq {M len : Nat} {f : Nat → Int}
    (hv : Vanishes (M + 1) len f) : Vanishes (2 * M + 1) len (fun x => f x * f x) := by
  intro j hj
  rw [diff_mul]
  have hzero : ∀ m : Nat, m ≤ 2 * M + 2 →
      sumInt (fun k => (binom (2 * M + 1) k : Int) * diff k f j *
        diff (2 * M + 1 - k) f (j + k)) m = 0 := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ihm =>
      rw [sumInt, ihm (by omega)]
      by_cases hkm : M + 1 ≤ m
      · have h0 := vanishes_higher hkm hv j (by omega)
        rw [h0]; simp
      · have h0 := vanishes_higher (show M + 1 ≤ 2 * M + 1 - m by omega) hv (j + m) (by omega)
        rw [h0]; simp
  exact hzero (2 * M + 2) (Nat.le_refl _)

/-- Top difference of a square: `Δ^{2M}(f^2)(0) = binom(2M, M) * (Δ^M f(0))^2`. -/
theorem diff_sq_top {M len : Nat} {f : Nat → Int} (hlen : 2 * M < len)
    (hv : Vanishes (M + 1) len f) :
    diff (2 * M) (fun x => f x * f x) 0 =
    (binom (2 * M) M : Int) * (diff M f 0 * diff M f 0) := by
  rw [diff_mul]
  let term (k : Nat) : Int := (binom (2 * M) k : Int) * diff k f 0 * diff (2 * M - k) f (0 + k)
  have hzero : ∀ k, k ≤ 2 * M → k ≠ M → term k = 0 := by
    intro k hk hne
    dsimp only [term]
    by_cases hgt : M < k
    · have h0 := vanishes_higher (show M + 1 ≤ k by omega) hv 0 (by omega)
      rw [h0]; simp
    · have h0 := vanishes_higher (show M + 1 ≤ 2 * M - k by omega) hv (0 + k) (by omega)
      rw [h0]; simp
  have hsum : ∀ m : Nat, m ≤ 2 * M + 1 →
      sumInt term m = if M < m then term M else 0 := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ihm =>
      rw [sumInt, ihm (by omega)]
      by_cases hMm : m = M
      · subst hMm
        simp only [Nat.lt_irrefl, ite_false, Nat.lt_succ_self, ite_true, Int.zero_add]
      · have hz := hzero m (by omega) hMm
        rw [hz, Int.add_zero]
        by_cases hlt : M < m
        · simp [hlt, show M < m + 1 by omega]
        · simp [hlt, show ¬ M < m + 1 by omega]
  have hres := hsum (2 * M + 1) (Nat.le_refl _)
  simp only [show M < 2 * M + 1 by omega, ite_true] at hres
  rw [hres]
  dsimp only [term]
  have hshift := vanishes_shift_eq hv M (by omega)
  simp only [Nat.zero_add, show 2 * M - M = M by omega]
  rw [hshift]
  grind

/-- Sum of squares (energy) of `d` coordinates at index `j`. -/
def energy (d : Nat) (a : Nat → Int) : Int :=
  sumInt (fun i => a i * a i) d

theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total x 0 with h | h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  · exact Int.mul_nonneg h h

theorem energy_nonneg (d : Nat) (a : Nat → Int) : 0 ≤ energy d a := by
  induction d with
  | zero => exact Int.le_refl 0
  | succ d ih =>
    simp only [energy, sumInt] at ih ⊢
    have := sq_nonneg (a d)
    omega

theorem energy_zero {d : Nat} {a : Nat → Int} (hz : energy d a = 0) :
    ∀ i, i < d → a i = 0 := by
  induction d with
  | zero => intros; omega
  | succ n ih =>
    have hstep : energy (n + 1) a = energy n a + a n * a n := rfl
    rw [hstep] at hz
    have hp := energy_nonneg n a
    have hs := sq_nonneg (a n)
    intro i hi
    by_cases hid : i = n
    · rw [hid]
      have hsq : a n * a n = 0 := by omega
      exact (Int.mul_eq_zero.mp hsq).elim id id
    · exact ih (by omega) i (by omega)

/-- **General Rankin Sphere-Constant Theorem (all degrees `M ≥ 0`):**
    If `a i` has vanishing `(M+1)`-th differences on `[0, 2M]` for all `i < d`
    and the energy `∑_{i<d} (a i j)^2` is constant on `[0, 2M]`, then every
    coordinate `a i` is constant on `[0, 2M]`! -/
theorem rankin_sphere_constant : ∀ M : Nat, ∀ {d len : Nat} {a : Nat → Nat → Int},
    2 * M < len →
    (∀ i, i < d → Vanishes (M + 1) len (a i)) →
    (∀ j, j < len → energy d (fun i => a i j) = energy d (fun i => a i 0)) →
    ∀ i, i < d → ∀ j, j < len → a i j = a i 0 := by
  intro M
  induction M with
  | zero =>
    intro d len a _ hv _ i hi j hj
    exact vanishes_const (hv i hi) j hj
  | succ M ih =>
    intro d len a hlen hv hconst
    -- First show Vanishes (M + 1) len (a i) for every i < d!
    have hdrop : ∀ i, i < d → Vanishes (M + 1) len (a i) := by
      -- Since energy is constant on [0, len), its (2*(M+1))-th difference at 0 is 0!
      have hE_const : diff (2 * (M + 1)) (fun x => energy d (fun i => a i x)) 0 = 0 := by
        have hagree : ∀ r j, j + r < len →
            diff r (fun x => energy d (fun i => a i x)) j =
            diff r (fun _ => energy d (fun i => a i 0)) j := by
          intro r
          induction r with
          | zero => intro j hj; exact hconst j hj
          | succ r ihr =>
            intro j hj
            simp only [diff, ihr (j + 1) (by omega), ihr j (by omega)]
        rw [hagree (2 * (M + 1)) 0 (by omega)]
        exact diff_zero_of_const (2 * (M + 1)) _ (by omega) 0
      -- On the other hand, diff (2*(M+1)) energy 0 = binom(2M+2, M+1) * energy d (diff (M+1) (a ·) 0)
      have hE_top : diff (2 * (M + 1)) (fun x => energy d (fun i => a i x)) 0 =
          (binom (2 * (M + 1)) (M + 1) : Int) * energy d (fun i => diff (M + 1) (a i) 0) := by
        unfold energy
        rw [diff_sumInt]
        have hcongr : sumInt (fun i => diff (2 * (M + 1)) (fun x => a i x * a i x) 0) d =
            sumInt (fun i => (binom (2 * (M + 1)) (M + 1) : Int) *
              (diff (M + 1) (a i) 0 * diff (M + 1) (a i) 0)) d := by
          apply sumInt_congr
          intro i hi
          exact diff_sq_top hlen (hv i hi)
        rw [hcongr]
        clear hcongr
        have hpull : ∀ (c : Int) (F : Nat → Int) (n : Nat),
            sumInt (fun i => c * F i) n = c * sumInt F n := by
          intro c F n
          induction n with
          | zero => simp [sumInt]
          | succ n ihn => simp only [sumInt, ihn]; grind
        exact hpull _ _ d
      rw [hE_top] at hE_const
      have hbin : (0 : Int) < (binom (2 * (M + 1)) (M + 1) : Int) := by
        have := binom_pos (n := 2 * (M + 1)) (k := M + 1) (by omega)
        omega
      have hE0 : energy d (fun i => diff (M + 1) (a i) 0) = 0 := by
        rcases Int.mul_eq_zero.mp hE_const with h | h
        · omega
        · exact h
      intro i hi j hj
      have h0 := energy_zero hE0 i hi
      have hsh := vanishes_shift_eq (hv i hi) j hj
      omega
    exact ih (by omega) hdrop hconst

/-! ## Section 3: General Order-r Carry-Free Digit Peeling -/

/-- General bound on `|diff r f 0|` for `0 ≤ f j < B` (`r ≥ 1`):
    `-(2^(r-1) * B) < diff r f 0 < 2^(r-1) * B`. -/
theorem diff_abs_bound : ∀ r : Nat, 1 ≤ r → ∀ {f : Nat → Int} {B : Int} {j : Nat},
    0 < B → (∀ t, t ≤ r → 0 ≤ f (j + t) ∧ f (j + t) < B) →
    -((2 ^ (r - 1) : Nat) : Int) * B < diff r f j ∧
    diff r f j < ((2 ^ (r - 1) : Nat) : Int) * B := by
  intro r
  induction r with
  | zero => intro h; omega
  | succ r ih =>
    intro _ f B j hB hf
    cases r with
    | zero =>
      simp only [diff, Nat.sub_self, Nat.pow_zero, Int.natCast_one]
      have h0 := hf 0 (by omega)
      have h1 := hf 1 (by omega)
      simp only [Nat.add_zero] at h0
      omega
    | succ r =>
      have hleft := ih (by omega) (j := j + 1) hB (fun t ht => by
        have := hf (t + 1) (by omega)
        have heq : j + 1 + t = j + (t + 1) := by omega
        rw [heq]; exact this)
      have hright := ih (by omega) (j := j) hB (fun t ht => hf t (by omega))
      rw [diff]
      have hpow : (((2 ^ (r + 1) : Nat) : Int)) = 2 * (((2 ^ r : Nat) : Int)) := by
        rw [Nat.pow_succ, Int.natCast_mul]; grind
      simp only [Nat.succ_sub_one] at hleft hright ⊢
      rw [hpow]
      grind

/-- Base-`q` digit evaluation of `d` digits. -/
def digitSum (q : Int) : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | d + 1, a => a 0 + q * digitSum q d (fun i => a (i + 1))

theorem digitSum_congr {q : Int} {d : Nat} {a b : Nat → Int}
    (h : ∀ i, i < d → a i = b i) : digitSum q d a = digitSum q d b := by
  induction d generalizing a b with
  | zero => rfl
  | succ d ih =>
    simp only [digitSum, h 0 (by omega)]
    rw [ih (fun i hi => h (i + 1) (by omega))]

def SmallDigits (B : Int) (d : Nat) (a : Nat → Int) : Prop :=
  ∀ i, i < d → 0 ≤ a i ∧ a i < B

theorem digitSum_nonneg {q B : Int} {d : Nat} {a : Nat → Int}
    (hq : 0 ≤ q) (ha : SmallDigits B d a) : 0 ≤ digitSum q d a := by
  induction d generalizing a with
  | zero => exact Int.le_refl 0
  | succ d ih =>
    simp only [digitSum]
    have h0 := (ha 0 (by omega)).1
    have h1 := ih (fun i hi => ha (i + 1) (by omega))
    have h2 := Int.mul_nonneg hq h1
    omega

theorem digitSum_lt {q B : Int} {d : Nat} {a : Nat → Int}
    (hq : 0 < q) (hBq : B ≤ q) (ha : SmallDigits B d a) : digitSum q d a < q ^ d := by
  induction d generalizing a with
  | zero => simp [digitSum]
  | succ d ih =>
    simp only [digitSum, Int.pow_succ]
    have h0 := (ha 0 (by omega)).2
    have h1 := ih (fun i hi => ha (i + 1) (by omega))
    have h2 : q * digitSum q d (fun i => a (i + 1)) ≤ q * (q ^ d - 1) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt hq)
    grind

/-- Single-digit carry-free peel at arbitrary difference order `r ≥ 1`. -/
theorem peel_one {r : Nat} (hr : 1 ≤ r) {q B : Int} (hq : 0 < q) (hB : 0 < B)
    (hnocarry : ((2 ^ (r - 1) : Nat) : Int) * B ≤ q)
    {c C : Nat → Int} {j : Nat}
    (hc : ∀ t, t ≤ r → 0 ≤ c (j + t) ∧ c (j + t) < B)
    (hz : diff r (fun x => c x + q * C x) j = 0) :
    diff r c j = 0 ∧ diff r C j = 0 := by
  rw [diff_add, diff_const_mul] at hz
  have hb := diff_abs_bound r hr hB hc
  have hlt1 : -q < diff r c j := by
    have hneg : -q ≤ -(((2 ^ (r - 1) : Nat) : Int) * B) := by omega
    have h1 : -(((2 ^ (r - 1) : Nat) : Int) * B) = -((2 ^ (r - 1) : Nat) : Int) * B := by grind
    omega
  have hlt2 : diff r c j < q := by omega
  rcases Int.lt_trichotomy (diff r C j) 0 with h | h | h
  · have := Int.mul_le_mul_of_nonneg_left (show diff r C j ≤ -1 by omega) (Int.le_of_lt hq)
    grind
  · rw [h] at hz; omega
  · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ diff r C j by omega) (Int.le_of_lt hq)
    grind

/-- Multi-digit carry-free peel: vanishing `r`-th differences of `digitSum q d a`
    lift to every digit `a i` (`i < d`) whenever `2^(r-1) * B ≤ q`! -/
theorem digit_peel {r len : Nat} (hr : 1 ≤ r) {q B : Int} (hq : 0 < q) (hB : 0 < B)
    (hnocarry : ((2 ^ (r - 1) : Nat) : Int) * B ≤ q) :
    ∀ {d : Nat} {a : Nat → Nat → Int},
      (∀ x, x < len → SmallDigits B d (fun i => a i x)) →
      Vanishes r len (fun x => digitSum q d (fun i => a i x)) →
      ∀ i, i < d → Vanishes r len (a i) := by
  intro d
  induction d with
  | zero => intro _ _ _ i hi; omega
  | succ d ih =>
    intro a ha hv
    have hsplit : ∀ j, j + r < len →
        diff r (a 0) j = 0 ∧ diff r (fun x => digitSum q d (fun i => a (i + 1) x)) j = 0 := by
      intro j hj
      apply peel_one hr hq hB hnocarry (c := a 0) (C := fun x => digitSum q d (fun i => a (i + 1) x))
      · intro t ht
        exact ha (j + t) (by omega) 0 (by omega)
      · exact hv j hj
    intro i hi
    cases i with
    | zero => intro j hj; exact (hsplit j hj).1
    | succ i =>
      exact ih (a := fun k x => a (k + 1) x)
        (fun x hx k hk => ha x hx (k + 1) (by omega))
        (fun j hj => (hsplit j hj).2)
        i (by omega)

/-! ## Section 4: Four-Layer Rankin k = 17 Family & Exact Exclusion -/

/-- Four-layer Rankin family for `k = 17`:
    Layer 1: base `q1`, `d1` digits `< B1`, `2*B1 ≤ q1` (order 2 -> deg 1)
    Layer 2: base `q2`, `d2` digits `< B2`, `4*B2 ≤ q2` (order 3 -> deg 2)
    Layer 3: base `q3`, `d3` digits `< B3`, `16*B3 ≤ q3` (order 5 -> deg 4)
    Layer 4: base `q4`, `d4` digits `< B4`, `256*B4 ≤ q4` (order 9 -> deg 8)
    Fixed final energy `R4` (sphere radius) and layer shifts `(z1, z2, z3)`. -/
def Rankin17 (q1 B1 q2 B2 q3 B3 q4 B4 : Int) (d1 d2 d3 d4 : Nat)
    (z1 z2 z3 R4 x : Int) : Prop :=
  ∃ (a1 a2 a3 a4 : Nat → Int),
    SmallDigits B1 d1 a1 ∧ SmallDigits B2 d2 a2 ∧ SmallDigits B3 d3 a3 ∧ SmallDigits B4 d4 a4 ∧
    x = digitSum q1 d1 a1 ∧
    energy d1 a1 = digitSum q2 d2 a2 + z1 ∧
    energy d2 a2 = digitSum q3 d3 a3 + z2 ∧
    energy d3 a3 = digitSum q4 d4 a4 + z3 ∧
    energy d4 a4 = R4

/-- Every 17-term arithmetic progression inside a fixed Rankin17 slice is constant! -/
theorem rankin17_no_ap {q1 B1 q2 B2 q3 B3 q4 B4 : Int} {d1 d2 d3 d4 : Nat}
    {z1 z2 z3 R4 : Int}
    (hq1 : 0 < q1) (hB1 : 0 < B1) (hc1 : 2 * B1 ≤ q1)
    (hq2 : 0 < q2) (hB2 : 0 < B2) (hc2 : 4 * B2 ≤ q2)
    (hq3 : 0 < q3) (hB3 : 0 < B3) (hc3 : 16 * B3 ≤ q3)
    (hq4 : 0 < q4) (hB4 : 0 < B4) (hc4 : 256 * B4 ≤ q4)
    {x : Nat → Int}
    (hap : Vanishes 2 17 x)
    (hmem : ∀ j, j < 17 → Rankin17 q1 B1 q2 B2 q3 B3 q4 B4 d1 d2 d3 d4 z1 z2 z3 R4 (x j)) :
    x 1 = x 0 := by
  -- Extract witness digits for each j < 17 via Classical.choose
  let w (j : Nat) := if h : j < 17 then Classical.choose (hmem j h) else fun _ => 0
  -- Cleaner: choose all four digit arrays simultaneously
  have h4 : ∀ j, j < 17 →
      ∃ p : (Nat → Int) × (Nat → Int) × (Nat → Int) × (Nat → Int),
        SmallDigits B1 d1 p.1 ∧ SmallDigits B2 d2 p.2.1 ∧
        SmallDigits B3 d3 p.2.2.1 ∧ SmallDigits B4 d4 p.2.2.2 ∧
        x j = digitSum q1 d1 p.1 ∧
        energy d1 p.1 = digitSum q2 d2 p.2.1 + z1 ∧
        energy d2 p.2.1 = digitSum q3 d3 p.2.2.1 + z2 ∧
        energy d3 p.2.2.1 = digitSum q4 d4 p.2.2.2 + z3 ∧
        energy d4 p.2.2.2 = R4 := by
    intro j hj
    obtain ⟨a1, a2, a3, a4, h⟩ := hmem j hj
    exact ⟨⟨a1, a2, a3, a4⟩, h⟩
  let P (j : Nat) : (Nat → Int) × (Nat → Int) × (Nat → Int) × (Nat → Int) :=
    if h : j < 17 then Classical.choose (h4 j h) else (fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0)
  have hP : ∀ j, j < 17 →
      SmallDigits B1 d1 (P j).1 ∧ SmallDigits B2 d2 (P j).2.1 ∧
      SmallDigits B3 d3 (P j).2.2.1 ∧ SmallDigits B4 d4 (P j).2.2.2 ∧
      x j = digitSum q1 d1 (P j).1 ∧
      energy d1 (P j).1 = digitSum q2 d2 (P j).2.1 + z1 ∧
      energy d2 (P j).2.1 = digitSum q3 d3 (P j).2.2.1 + z2 ∧
      energy d3 (P j).2.2.1 = digitSum q4 d4 (P j).2.2.2 + z3 ∧
      energy d4 (P j).2.2.2 = R4 := by
    intro j hj
    simp only [P, hj, dite_true]
    exact Classical.choose_spec (h4 j hj)
  let A1 (i j : Nat) : Int := (P j).1 i
  let A2 (i j : Nat) : Int := (P j).2.1 i
  let A3 (i j : Nat) : Int := (P j).2.2.1 i
  let A4 (i j : Nat) : Int := (P j).2.2.2 i
  -- Helper: vanishing transfers across functions agreeing on [0, 17)
  have hvan_eq : ∀ {r : Nat} {f g : Nat → Int}, (∀ j, j < 17 → f j = g j) →
      Vanishes r 17 f → Vanishes r 17 g := by
    intro r f g hfg hv j hj
    have hd_eq : ∀ k t, t + k < 17 → diff k f t = diff k g t := by
      intro k; induction k with
      | zero => intro t ht; exact hfg t ht
      | succ k ihk => intro t ht; simp only [diff, ihk (t + 1) (by omega), ihk t (by omega)]
    rw [← hd_eq r j hj]; exact hv j hj
  -- Helper: Vanishes r 17 (f + z) → Vanishes r 17 f (for r ≥ 1)
  have hvan_shift : ∀ {r : Nat} {f : Nat → Int} {z : Int}, 0 < r →
      Vanishes r 17 (fun j => f j + z) → Vanishes r 17 f := by
    intro r f z hr hv j hj
    have h0 := hv j hj
    rw [diff_add, diff_zero_of_const r z hr j] at h0
    omega
  -- Helper: energy of degree-≤M family has Vanishes (2M+1)
  have hvan_energy : ∀ {M d : Nat} {A : Nat → Nat → Int},
      (∀ i, i < d → Vanishes (M + 1) 17 (A i)) →
      Vanishes (2 * M + 1) 17 (fun j => energy d (fun i => A i j)) := by
    intro M d A hA j hj
    unfold energy
    rw [diff_sumInt]
    have h0 : ∀ m, m ≤ d → sumInt (fun i => diff (2 * M + 1) (fun x => A i x * A i x) j) m = 0 := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [sumInt, ihm (by omega), vanishes_sq (hA m (by omega)) j hj]; rfl
    exact h0 d (Nat.le_refl d)
  -- Forward pass (degree 1 -> 2 -> 4 -> 8):
  have hv1 : ∀ i, i < d1 → Vanishes 2 17 (A1 i) :=
    digit_peel (r := 2) (len := 17) (by omega) hq1 hB1 (by simpa using hc1)
      (fun j hj => (hP j hj).1)
      (hvan_eq (fun j hj => (hP j hj).2.2.2.2.1) hap)
  have hvE1 : Vanishes 3 17 (fun j => energy d1 (fun i => A1 i j)) := hvan_energy (M := 1) hv1
  have hv2 : ∀ i, i < d2 → Vanishes 3 17 (A2 i) :=
    digit_peel (r := 3) (len := 17) (by omega) hq2 hB2 (by simpa using hc2)
      (fun j hj => (hP j hj).2.1)
      (hvan_shift (by omega) (hvan_eq (fun j hj => (hP j hj).2.2.2.2.2.1) hvE1))
  have hvE2 : Vanishes 5 17 (fun j => energy d2 (fun i => A2 i j)) := hvan_energy (M := 2) hv2
  have hv3 : ∀ i, i < d3 → Vanishes 5 17 (A3 i) :=
    digit_peel (r := 5) (len := 17) (by omega) hq3 hB3 (by simpa using hc3)
      (fun j hj => (hP j hj).2.2.1)
      (hvan_shift (by omega) (hvan_eq (fun j hj => (hP j hj).2.2.2.2.2.2.1) hvE2))
  have hvE3 : Vanishes 9 17 (fun j => energy d3 (fun i => A3 i j)) := hvan_energy (M := 4) hv3
  have hv4 : ∀ i, i < d4 → Vanishes 9 17 (A4 i) :=
    digit_peel (r := 9) (len := 17) (by omega) hq4 hB4 (by simpa using hc4)
      (fun j hj => (hP j hj).2.2.2.1)
      (hvan_shift (by omega) (hvan_eq (fun j hj => (hP j hj).2.2.2.2.2.2.2.1) hvE3))
  -- Backward cascade via Rankin Sphere-Constant Theorem (8 -> 4 -> 2 -> 1 -> const)!
  have hconst4 : ∀ i, i < d4 → ∀ j, j < 17 → A4 i j = A4 i 0 :=
    rankin_sphere_constant 8 (by omega) hv4 (fun j hj => by
      rw [(hP j hj).2.2.2.2.2.2.2.2, (hP 0 (by omega)).2.2.2.2.2.2.2.2])
  have hE3_const : ∀ j, j < 17 → energy d3 (fun i => A3 i j) = energy d3 (fun i => A3 i 0) := by
    intro j hj
    have h1 := (hP j hj).2.2.2.2.2.2.2.1
    have h2 := (hP 0 (by omega)).2.2.2.2.2.2.2.1
    have h3 : digitSum q4 d4 (P j).2.2.2 = digitSum q4 d4 (P 0).2.2.2 :=
      digitSum_congr (fun i hi => hconst4 i hi j hj)
    change energy d3 (P j).2.2.1 = energy d3 (P 0).2.2.1
    omega
  have hconst3 : ∀ i, i < d3 → ∀ j, j < 17 → A3 i j = A3 i 0 :=
    rankin_sphere_constant 4 (by omega) hv3 hE3_const
  have hE2_const : ∀ j, j < 17 → energy d2 (fun i => A2 i j) = energy d2 (fun i => A2 i 0) := by
    intro j hj
    have h1 := (hP j hj).2.2.2.2.2.2.1
    have h2 := (hP 0 (by omega)).2.2.2.2.2.2.1
    have h3 : digitSum q3 d3 (P j).2.2.1 = digitSum q3 d3 (P 0).2.2.1 :=
      digitSum_congr (fun i hi => hconst3 i hi j hj)
    change energy d2 (P j).2.1 = energy d2 (P 0).2.1
    omega
  have hconst2 : ∀ i, i < d2 → ∀ j, j < 17 → A2 i j = A2 i 0 :=
    rankin_sphere_constant 2 (by omega) hv2 hE2_const
  have hE1_const : ∀ j, j < 17 → energy d1 (fun i => A1 i j) = energy d1 (fun i => A1 i 0) := by
    intro j hj
    have h1 := (hP j hj).2.2.2.2.2.1
    have h2 := (hP 0 (by omega)).2.2.2.2.2.1
    have h3 : digitSum q2 d2 (P j).2.1 = digitSum q2 d2 (P 0).2.1 :=
      digitSum_congr (fun i hi => hconst2 i hi j hj)
    change energy d1 (P j).1 = energy d1 (P 0).1
    omega
  have hconst1 : ∀ i, i < d1 → ∀ j, j < 17 → A1 i j = A1 i 0 :=
    rankin_sphere_constant 1 (by omega) hv1 hE1_const
  rw [(hP 1 (by omega)).2.2.2.2.1, (hP 0 (by omega)).2.2.2.2.1]
  exact digitSum_congr (fun i hi => hconst1 i hi 1 (by omega))

/-! ## Section 5: Finite Pigeonhole Counting -> Exact Finite Lower Bound on r 17 N -/

/-- Injectivity of finite maps into `[0, M)` forces cardinality bound `I ≤ M`. -/
private theorem card_inj {I M : Nat} (f : Nat → Nat)
    (hb : ∀ i, i < I → f i < M)
    (hi : ∀ i j, i < I → j < I → f i = f j → i = j) : I ≤ M := by
  induction I generalizing M f with
  | zero => exact Nat.zero_le M
  | succ I ih =>
    cases M with
    | zero => exact False.elim (Nat.not_lt_zero _ (hb 0 (by omega)))
    | succ M =>
      -- Swap f I to M if needed, then apply IH on [0, I) -> [0, M)
      let g (i : Nat) : Nat := if f i = M then f I else f i
      have hgb : ∀ i, i < I → g i < M := by
        intro i hi'
        dsimp only [g]
        have hlt := hb i (by omega)
        have hltI := hb I (by omega)
        by_cases hM : f i = M
        · rw [ite_eq_left hM]
          have hne : f I ≠ M := fun heq => by
            have := hi i I (by omega) (by omega) (hM.trans heq.symm)
            omega
          omega
        · rw [ite_eq_right hM]; omega
      have hgi : ∀ i j, i < I → j < I → g i = g j → i = j := by
        intro i j hi' hj' heq
        dsimp only [g] at heq
        by_cases h1 : f i = M <;> by_cases h2 : f j = M
        · exact hi i j (by omega) (by omega) (h1.trans h2.symm)
        · rw [ite_eq_left h1, ite_eq_right h2] at heq
          have := hi I j (by omega) (by omega) heq; omega
        · rw [ite_eq_right h1, ite_eq_left h2] at heq
          have := hi i I (by omega) (by omega) heq; omega
        · rw [ite_eq_right h1, ite_eq_right h2] at heq
          exact hi i j (by omega) (by omega) heq
      have := ih g hgb hgi
      omega

private def pair (B a b : Nat) : Nat := a + B * b

private theorem pair_lt {A B a b : Nat} (ha : a < A) (hb : b < B) :
    pair A a b < A * B := by
  unfold pair
  have h1 : A * b + A ≤ A * B := by
    have : b + 1 ≤ B := hb
    calc A * b + A = A * (b + 1) := by rw [Nat.mul_add, Nat.mul_one]
    _ ≤ A * B := Nat.mul_le_mul_left A this
  omega

private theorem pair_inj {A a b c d : Nat} (ha : a < A) (hc : c < A)
    (heq : pair A a b = pair A c d) : a = c ∧ b = d := by
  unfold pair at heq
  have hA : 0 < A := by omega
  have hmod : a = c := by
    have h1 := congrArg (· % A) heq
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] at h1
    exact h1
  subst hmod
  have hmul : A * b = A * d := by omega
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hA hmul⟩

/-- Ranking of an element inside a 17-AP-free set gives an injective map into `[0, r 17 N)`. -/
private theorem rank_lt {A : Nat → Bool} {N x : Nat}
    (hf : free 17 N A) (hx : x < N) (hAx : A x = true) :
    countAt id A x < r 17 N := by
  have hle : countAt id A (x + 1) ≤ countAt id A N := by
    have h := split_count A (x + 1) (N - (x + 1))
    rw [Nat.add_sub_of_le (by omega)] at h
    omega
  have hstep : countAt id A (x + 1) = countAt id A x + 1 := by
    rw [countAt]; simp [hAx]
  have hr := (opt (k := 17) (by decide) N).2 A hf
  omega

private theorem rank_inj {A : Nat → Bool} {x y : Nat}
    (hx : A x = true) (hy : A y = true) (heq : countAt id A x = countAt id A y) : x = y := by
  have hlt : ∀ a b, a < b → A a = true → countAt id A a < countAt id A b := by
    intro a b hab hAa
    have h := split_count A (a + 1) (b - (a + 1))
    rw [Nat.add_sub_of_le (by omega)] at h
    have hstep : countAt id A (a + 1) = countAt id A a + 1 := by rw [countAt]; simp [hAa]
    omega
  rcases Nat.lt_trichotomy x y with h | h | h
  · exact False.elim (Nat.ne_of_lt (hlt x y h hx) heq)
  · exact h
  · exact False.elim (Nat.ne_of_lt (hlt y x h hy) heq.symm)

/-- Base-`B` digits of a natural number `n < B^d`. -/
def natDigits (B : Nat) (n i : Nat) : Int :=
  ((n / B ^ i) % B : Nat)

theorem natDigits_small {B : Nat} (hB : 0 < B) (d n : Nat) :
    SmallDigits (B : Int) d (natDigits B n) := by
  intro i _
  dsimp only [natDigits]
  constructor
  · exact Int.natCast_nonneg _
  · exact Int.ofNat_lt.mpr (Nat.mod_lt _ hB)

theorem natDigits_inj {B : Nat} (_hB : 0 < B) :
    ∀ {d x y : Nat}, x < B ^ d → y < B ^ d →
      (∀ i, i < d → natDigits B x i = natDigits B y i) → x = y := by
  intro d
  induction d with
  | zero => intro x y hx hy _; simp at hx hy; omega
  | succ d ih =>
    intro x y hx hy hdig
    have h0 := hdig 0 (by omega)
    dsimp only [natDigits] at h0
    simp only [Nat.pow_zero, Nat.div_one, Int.natCast_inj] at h0
    have hqx : x / B < B ^ d := by
      apply Nat.div_lt_of_lt_mul
      rw [Nat.pow_succ] at hx; grind
    have hqy : y / B < B ^ d := by
      apply Nat.div_lt_of_lt_mul
      rw [Nat.pow_succ] at hy; grind
    have hq : x / B = y / B := ih hqx hqy (fun i hi => by
      have hi' := hdig (i + 1) (by omega)
      dsimp only [natDigits] at hi' ⊢
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hi'
      exact hi')
    have hdx := Nat.div_add_mod x B
    have hdy := Nat.div_add_mod y B
    rw [hq, h0] at hdx
    omega

theorem digitSum_nat_inj {q B : Int} (hq : 0 < q) (hBq : B ≤ q) :
    ∀ {d : Nat} {a b : Nat → Int},
      SmallDigits B d a → SmallDigits B d b →
      digitSum q d a = digitSum q d b → ∀ i, i < d → a i = b i := by
  intro d
  induction d with
  | zero => intro _ _ _ _ _ i hi; omega
  | succ d ih =>
    intro a b ha hb heq
    simp only [digitSum] at heq
    have ha0 := ha 0 (by omega)
    have hb0 := hb 0 (by omega)
    have hrest : digitSum q d (fun i => a (i + 1)) = digitSum q d (fun i => b (i + 1)) := by
      have hdiff : q * (digitSum q d (fun i => a (i + 1)) - digitSum q d (fun i => b (i + 1))) = b 0 - a 0 := by
        grind
      rcases Int.lt_trichotomy (digitSum q d (fun i => a (i + 1))) (digitSum q d (fun i => b (i + 1))) with h | h | h
      · have := Int.mul_le_mul_of_nonneg_left (show digitSum q d (fun i => a (i + 1)) - digitSum q d (fun i => b (i + 1)) ≤ -1 by omega) (Int.le_of_lt hq)
        grind
      · exact h
      · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ digitSum q d (fun i => a (i + 1)) - digitSum q d (fun i => b (i + 1)) by omega) (Int.le_of_lt hq)
        grind
    intro i hi
    cases i with
    | zero => rw [hrest] at heq; omega
    | succ i =>
      exact ih (fun k hk => ha (k + 1) (by omega)) (fun k hk => hb (k + 1) (by omega)) hrest i (by omega)

theorem energy_le_bound {B : Int} {d : Nat} {a : Nat → Int}
    (ha : SmallDigits B d a) : energy d a ≤ (d : Int) * B * B := by
  induction d with
  | zero => simp [energy, sumInt]
  | succ n ih =>
    simp only [energy, sumInt] at ih ⊢
    have hprev := ih (fun i hi => ha i (by omega))
    have hlast := ha n (by omega)
    have hsq : a n * a n ≤ B * B := Int.mul_le_mul (Int.le_of_lt hlast.2) (Int.le_of_lt hlast.2) hlast.1 (by omega)
    have hcast : ((n + 1 : Nat) : Int) * B * B = (n : Int) * B * B + B * B := by
      rw [Int.natCast_add, Int.natCast_one]; grind
    omega

/-- Exact finite cardinality inequality for the 4-layer Rankin `k = 17` construction! -/
theorem rankin17_finite_bound
    (q1 B1 q2 B2 q3 B3 q4 B4 d1 d2 d3 d4 N : Nat)
    (hB1 : 0 < B1) (hc1 : 2 * B1 ≤ q1)
    (hB2 : 0 < B2) (hc2 : 4 * B2 ≤ q2)
    (hB3 : 0 < B3) (hc3 : 16 * B3 ≤ q3)
    (hB4 : 0 < B4) (hc4 : 256 * B4 ≤ q4)
    (hN : q1 ^ d1 ≤ N) :
    B1 ^ d1 * B2 ^ d2 * B3 ^ d3 * B4 ^ d4 ≤
      (d1 * B1 * B1 + q2 ^ d2 + 1) *
      (d2 * B2 * B2 + q3 ^ d3 + 1) *
      (d3 * B3 * B3 + q4 ^ d4 + 1) *
      (d4 * B4 * B4 + 1) * r 17 N := by
  let I1 := B1 ^ d1
  let I2 := B2 ^ d2
  let I3 := B3 ^ d3
  let I4 := B4 ^ d4
  let Z1 := d1 * B1 * B1 + q2 ^ d2 + 1
  let Z2 := d2 * B2 * B2 + q3 ^ d3 + 1
  let Z3 := d3 * B3 * B3 + q4 ^ d4 + 1
  let R4B := d4 * B4 * B4 + 1
  have hI1 : 0 < I1 := Nat.pow_pos hB1
  have hI2 : 0 < I2 := Nat.pow_pos hB2
  have hI3 : 0 < I3 := Nat.pow_pos hB3
  have hI4 : 0 < I4 := Nat.pow_pos hB4
  -- Decode an index `idx < I1 * I2 * I3 * I4` into `(i1, i2, i3, i4)`
  let i1 (idx : Nat) : Nat := idx % I1
  let i2 (idx : Nat) : Nat := (idx / I1) % I2
  let i3 (idx : Nat) : Nat := (idx / (I1 * I2)) % I3
  let i4 (idx : Nat) : Nat := idx / (I1 * I2 * I3)
  have hdec_lt : ∀ idx, idx < I1 * I2 * I3 * I4 →
      i1 idx < I1 ∧ i2 idx < I2 ∧ i3 idx < I3 ∧ i4 idx < I4 := by
    intro idx hidx
    refine ⟨Nat.mod_lt _ hI1, Nat.mod_lt _ hI2, Nat.mod_lt _ hI3, ?_⟩
    exact Nat.div_lt_of_lt_mul (by simpa [Nat.mul_assoc] using hidx)
  have hdec_inj : ∀ a b, i1 a = i1 b → i2 a = i2 b → i3 a = i3 b → i4 a = i4 b → a = b := by
    intro a b e1 e2 e3 e4
    have h12 : a / (I1 * I2) = b / (I1 * I2) := by
      have ha := Nat.div_add_mod (a / (I1 * I2)) I3
      have hb := Nat.div_add_mod (b / (I1 * I2)) I3
      rw [Nat.div_div_eq_div_mul] at ha hb
      change I3 * i4 a + i3 a = a / (I1 * I2) at ha
      change I3 * i4 b + i3 b = b / (I1 * I2) at hb
      rw [e4, e3] at ha; omega
    have h1 : a / I1 = b / I1 := by
      have ha := Nat.div_add_mod (a / I1) I2
      have hb := Nat.div_add_mod (b / I1) I2
      rw [Nat.div_div_eq_div_mul] at ha hb
      change I2 * (a / (I1 * I2)) + i2 a = a / I1 at ha
      change I2 * (b / (I1 * I2)) + i2 b = b / I1 at hb
      rw [h12, e2] at ha; omega
    have ha := Nat.div_add_mod a I1
    have hb := Nat.div_add_mod b I1
    change I1 * (a / I1) + i1 a = a at ha
    change I1 * (b / I1) + i1 b = b at hb
    rw [h1, e1] at ha; omega
  -- Map each 4-tuple to its integer `x`, shifts `(c1, c2, c3)`, radius `c4`, and rank in the slice!
  let xVal (k1 : Nat) : Nat := (digitSum (q1 : Int) d1 (natDigits B1 k1)).toNat
  let e1Val (k1 : Nat) : Int := energy d1 (natDigits B1 k1)
  let e2Val (k2 : Nat) : Int := energy d2 (natDigits B2 k2)
  let e3Val (k3 : Nat) : Int := energy d3 (natDigits B3 k3)
  let e4Val (k4 : Nat) : Int := energy d4 (natDigits B4 k4)
  let y2Val (k2 : Nat) : Int := digitSum (q2 : Int) d2 (natDigits B2 k2)
  let y3Val (k3 : Nat) : Int := digitSum (q3 : Int) d3 (natDigits B3 k3)
  let y4Val (k4 : Nat) : Int := digitSum (q4 : Int) d4 (natDigits B4 k4)
  let c1 (idx : Nat) : Nat := (e1Val (i1 idx) - y2Val (i2 idx) + ((q2 ^ d2 : Nat) : Int)).toNat
  let c2 (idx : Nat) : Nat := (e2Val (i2 idx) - y3Val (i3 idx) + ((q3 ^ d3 : Nat) : Int)).toNat
  let c3 (idx : Nat) : Nat := (e3Val (i3 idx) - y4Val (i4 idx) + ((q4 ^ d4 : Nat) : Int)).toNat
  let c4 (idx : Nat) : Nat := (e4Val (i4 idx)).toNat
  let slice (s1 s2 s3 s4 : Nat) : Nat → Bool := fun x =>
    @decide (Rankin17 q1 B1 q2 B2 q3 B3 q4 B4 d1 d2 d3 d4
      ((s1 : Int) - ((q2 ^ d2 : Nat) : Int))
      ((s2 : Int) - ((q3 ^ d3 : Nat) : Int))
      ((s3 : Int) - ((q4 ^ d4 : Nat) : Int))
      (s4 : Int) (x : Int)) (Classical.propDecidable _)
  have hslice_free : ∀ s1 s2 s3 s4, free 17 N (slice s1 s2 s3 s4) := by
    intro s1 s2 s3 s4 a d hd hp
    have hap : Vanishes 2 17 (fun j => ((a + j * d : Nat) : Int)) := by
      intro j _; simp only [diff]; grind
    have hmem : ∀ j, j < 17 → Rankin17 q1 B1 q2 B2 q3 B3 q4 B4 d1 d2 d3 d4
        ((s1 : Int) - ((q2 ^ d2 : Nat) : Int))
        ((s2 : Int) - ((q3 ^ d3 : Nat) : Int))
        ((s3 : Int) - ((q4 ^ d4 : Nat) : Int))
        (s4 : Int) ((a + j * d : Nat) : Int) := by
      intro j hj
      have := (hp j hj).2
      simp only [slice] at this
      exact (@of_decide_eq_true _ (Classical.propDecidable _) this)
    have heq := rankin17_no_ap (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) hap hmem
    simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero] at heq
    omega
  -- Bounds on xVal, c1, c2, c3, c4
  have hx_eq : ∀ k1, (xVal k1 : Int) = digitSum (q1 : Int) d1 (natDigits B1 k1) := by
    intro k1
    have hnn := digitSum_nonneg (q := (q1 : Int)) (by omega) (natDigits_small hB1 d1 k1)
    exact Int.toNat_of_nonneg hnn
  have hx_lt : ∀ k1, xVal k1 < N := by
    intro k1
    have hlt := digitSum_lt (q := (q1 : Int)) (B := (B1 : Int)) (by omega) (by omega) (natDigits_small hB1 d1 k1)
    rw [← hx_eq k1, ← Int.natCast_pow] at hlt
    have : xVal k1 < q1 ^ d1 := Int.ofNat_lt.mp hlt
    omega
  have hc1_eq : ∀ idx, (c1 idx : Int) = e1Val (i1 idx) - y2Val (i2 idx) + ((q2 ^ d2 : Nat) : Int) := by
    intro idx
    have hnn := energy_nonneg d1 (natDigits B1 (i1 idx))
    have hlt := digitSum_lt (q := (q2 : Int)) (B := (B2 : Int)) (by omega) (by omega) (natDigits_small hB2 d2 (i2 idx))
    rw [← Int.natCast_pow] at hlt
    exact Int.toNat_of_nonneg (by dsimp only [e1Val, y2Val]; omega)
  have hc2_eq : ∀ idx, (c2 idx : Int) = e2Val (i2 idx) - y3Val (i3 idx) + ((q3 ^ d3 : Nat) : Int) := by
    intro idx
    have hnn := energy_nonneg d2 (natDigits B2 (i2 idx))
    have hlt := digitSum_lt (q := (q3 : Int)) (B := (B3 : Int)) (by omega) (by omega) (natDigits_small hB3 d3 (i3 idx))
    rw [← Int.natCast_pow] at hlt
    exact Int.toNat_of_nonneg (by dsimp only [e2Val, y3Val]; omega)
  have hc3_eq : ∀ idx, (c3 idx : Int) = e3Val (i3 idx) - y4Val (i4 idx) + ((q4 ^ d4 : Nat) : Int) := by
    intro idx
    have hnn := energy_nonneg d3 (natDigits B3 (i3 idx))
    have hlt := digitSum_lt (q := (q4 : Int)) (B := (B4 : Int)) (by omega) (by omega) (natDigits_small hB4 d4 (i4 idx))
    rw [← Int.natCast_pow] at hlt
    exact Int.toNat_of_nonneg (by dsimp only [e3Val, y4Val]; omega)
  have hc4_eq : ∀ idx, (c4 idx : Int) = e4Val (i4 idx) := by
    intro idx
    exact Int.toNat_of_nonneg (energy_nonneg d4 (natDigits B4 (i4 idx)))
  have hc1_lt : ∀ idx, c1 idx < Z1 := by
    intro idx
    have he := energy_le_bound (natDigits_small hB1 d1 (i1 idx))
    have hy := digitSum_nonneg (q := (q2 : Int)) (by omega) (natDigits_small hB2 d2 (i2 idx))
    have h1 := hc1_eq idx
    rw [← Int.natCast_mul, ← Int.natCast_mul] at he
    dsimp only [e1Val, y2Val, Z1] at h1 ⊢
    omega
  have hc2_lt : ∀ idx, c2 idx < Z2 := by
    intro idx
    have he := energy_le_bound (natDigits_small hB2 d2 (i2 idx))
    have hy := digitSum_nonneg (q := (q3 : Int)) (by omega) (natDigits_small hB3 d3 (i3 idx))
    have h1 := hc2_eq idx
    rw [← Int.natCast_mul, ← Int.natCast_mul] at he
    dsimp only [e2Val, y3Val, Z2] at h1 ⊢
    omega
  have hc3_lt : ∀ idx, c3 idx < Z3 := by
    intro idx
    have he := energy_le_bound (natDigits_small hB3 d3 (i3 idx))
    have hy := digitSum_nonneg (q := (q4 : Int)) (by omega) (natDigits_small hB4 d4 (i4 idx))
    have h1 := hc3_eq idx
    rw [← Int.natCast_mul, ← Int.natCast_mul] at he
    dsimp only [e3Val, y4Val, Z3] at h1 ⊢
    omega
  have hc4_lt : ∀ idx, c4 idx < R4B := by
    intro idx
    have he := energy_le_bound (natDigits_small hB4 d4 (i4 idx))
    have h1 := hc4_eq idx
    rw [← Int.natCast_mul, ← Int.natCast_mul] at he
    dsimp only [e4Val, R4B] at h1 ⊢
    omega
  have hmem_slice : ∀ idx, slice (c1 idx) (c2 idx) (c3 idx) (c4 idx) (xVal (i1 idx)) = true := by
    intro idx
    simp only [slice]
    apply @decide_eq_true _ (Classical.propDecidable _)
    refine ⟨natDigits B1 (i1 idx), natDigits B2 (i2 idx), natDigits B3 (i3 idx), natDigits B4 (i4 idx),
      natDigits_small hB1 d1 _, natDigits_small hB2 d2 _, natDigits_small hB3 d3 _, natDigits_small hB4 d4 _,
      hx_eq _, ?_, ?_, ?_, ?_⟩
    · rw [hc1_eq]; dsimp only [e1Val, y2Val]; omega
    · rw [hc2_eq]; dsimp only [e2Val, y3Val]; omega
    · rw [hc3_eq]; dsimp only [e3Val, y4Val]; omega
    · rw [hc4_eq]
  -- Pack (c1, c2, c3, c4, rank) into `[0, Z1 * (Z2 * (Z3 * (R4B * r 17 N))))`!
  let F (idx : Nat) : Nat :=
    pair Z1 (c1 idx) (pair Z2 (c2 idx) (pair Z3 (c3 idx) (pair R4B (c4 idx)
      (countAt id (slice (c1 idx) (c2 idx) (c3 idx) (c4 idx)) (xVal (i1 idx))))))
  have hcard : I1 * I2 * I3 * I4 ≤ Z1 * (Z2 * (Z3 * (R4B * r 17 N))) := by
    apply card_inj F
    · intro idx _
      exact pair_lt (hc1_lt idx) (pair_lt (hc2_lt idx) (pair_lt (hc3_lt idx) (pair_lt (hc4_lt idx)
        (rank_lt (hslice_free _ _ _ _) (hx_lt _) (hmem_slice idx)))))
    · intro a b ha hb hF
      obtain ⟨e1, hF1⟩ := pair_inj (hc1_lt a) (hc1_lt b) hF
      obtain ⟨e2, hF2⟩ := pair_inj (hc2_lt a) (hc2_lt b) hF1
      obtain ⟨e3, hF3⟩ := pair_inj (hc3_lt a) (hc3_lt b) hF2
      obtain ⟨e4, hrank⟩ := pair_inj (hc4_lt a) (hc4_lt b) hF3
      have hma := hmem_slice a
      rw [e1, e2, e3, e4] at hma hrank
      have hx_eq_ab : xVal (i1 a) = xVal (i1 b) := rank_inj hma (hmem_slice b) hrank
      have hds1 : digitSum (q1 : Int) d1 (natDigits B1 (i1 a)) = digitSum (q1 : Int) d1 (natDigits B1 (i1 b)) := by
        rw [← hx_eq, ← hx_eq, hx_eq_ab]
      have hda := hdec_lt a ha
      have hdb := hdec_lt b hb
      have hi1 : i1 a = i1 b :=
        natDigits_inj hB1 hda.1 hdb.1 (digitSum_nat_inj (by omega) (by omega)
          (natDigits_small hB1 d1 _) (natDigits_small hB1 d1 _) hds1)
      have hds2 : y2Val (i2 a) = y2Val (i2 b) := by
        have h1a := hc1_eq a; have h1b := hc1_eq b
        rw [e1, hi1] at h1a; omega
      have hi2 : i2 a = i2 b :=
        natDigits_inj hB2 hda.2.1 hdb.2.1 (digitSum_nat_inj (by omega) (by omega)
          (natDigits_small hB2 d2 _) (natDigits_small hB2 d2 _) hds2)
      have hds3 : y3Val (i3 a) = y3Val (i3 b) := by
        have h2a := hc2_eq a; have h2b := hc2_eq b
        rw [e2, hi2] at h2a; omega
      have hi3 : i3 a = i3 b :=
        natDigits_inj hB3 hda.2.2.1 hdb.2.2.1 (digitSum_nat_inj (by omega) (by omega)
          (natDigits_small hB3 d3 _) (natDigits_small hB3 d3 _) hds3)
      have hds4 : y4Val (i4 a) = y4Val (i4 b) := by
        have h3a := hc3_eq a; have h3b := hc3_eq b
        rw [e3, hi3] at h3a; omega
      have hi4 : i4 a = i4 b :=
        natDigits_inj hB4 hda.2.2.2 hdb.2.2.2 (digitSum_nat_inj (by omega) (by omega)
          (natDigits_small hB4 d4 _) (natDigits_small hB4 d4 _) hds4)
      exact hdec_inj a b hi1 hi2 hi3 hi4
  have hassoc : Z1 * (Z2 * (Z3 * (R4B * r 17 N))) = Z1 * Z2 * Z3 * R4B * r 17 N := by ac_rfl
  rw [hassoc] at hcard
  exact hcard

/-! ## Section 6: Explicit Asymptotic Bound `N ≤ 2^(49*u + 30) * r 17 N` -/

private theorem bernoulli_one (s : Nat) : ∀ d : Nat, d ≤ s →
    (s - d) * (s + 1) ^ d ≤ s * s ^ d := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro h
    have hmul : (s - (d + 1)) * (s + 1) ≤ s * (s - d) := by
      let x := s - d - 1
      have h1 : s - (d + 1) = x := by omega
      have h2 : s - d = x + 1 := by omega
      have h3 : s = x + d + 1 := by omega
      rw [h1, h2, h3]; grind
    calc
      (s - (d + 1)) * (s + 1) ^ (d + 1)
          = ((s - (d + 1)) * (s + 1)) * (s + 1) ^ d := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ (s * (s - d)) * (s + 1) ^ d := Nat.mul_le_mul_right _ hmul
      _ = s * ((s - d) * (s + 1) ^ d) := by ac_rfl
      _ ≤ s * (s * s ^ d) := Nat.mul_le_mul_left _ (ih (by omega))
      _ = s * s ^ (d + 1) := by rw [Nat.pow_succ]; ac_rfl

private theorem pow_shift_one_le {s d : Nat} (h : 2 * d ≤ s) : (s + 1) ^ d ≤ 2 * s ^ d := by
  by_cases hs : s = 0
  · subst hs; have hd : d = 0 := by omega
    rw [hd]; decide
  · have hpos : 0 < s := by omega
    have h1 : s ≤ 2 * (s - d) := by omega
    have h2 : s * (s + 1) ^ d ≤ s * (2 * s ^ d) := by
      calc
        s * (s + 1) ^ d ≤ (2 * (s - d)) * (s + 1) ^ d := Nat.mul_le_mul_right _ h1
        _ = 2 * ((s - d) * (s + 1) ^ d) := by ac_rfl
        _ ≤ 2 * (s * s ^ d) := Nat.mul_le_mul_left 2 (bernoulli_one s d (by omega))
        _ = s * (2 * s ^ d) := by ac_rfl
    exact Nat.le_of_mul_le_mul_left h2 hpos

private theorem exists_max_le (P : Nat → Prop) (M : Nat) (h0 : P 0) :
    ∃ k, k ≤ M ∧ P k ∧ ∀ j, k < j → j ≤ M → ¬ P j := by
  induction M with
  | zero => exact ⟨0, Nat.le_refl 0, h0, fun _ h1 h2 => by omega⟩
  | succ M ih =>
    by_cases hM : P (M + 1)
    · exact ⟨M + 1, Nat.le_refl _, hM, fun _ h1 h2 => by omega⟩
    · obtain ⟨k, hk, hPk, hmax⟩ := ih
      refine ⟨k, by omega, hPk, fun j h1 h2 => ?_⟩
      by_cases hj : j = M + 1
      · subst hj; exact hM
      · exact hmax j h1 (by omega)

private theorem lt_of_pow_lt_pow {x y d : Nat} (h : x ^ d < y ^ d) : x < y := by
  apply Classical.byContradiction
  intro hge
  have := Nat.pow_le_pow_left (Nat.le_of_not_gt hge) d
  omega

private theorem le_of_pow_le_pow {x y d : Nat} (hd : 0 < d) (h : x ^ d ≤ y ^ d) : x ≤ y := by
  apply Classical.byContradiction
  intro hgt
  have hlt : y < x := Nat.lt_of_not_ge hgt
  have hp : y ^ d < x ^ d := by
    cases d with
    | zero => omega
    | succ d' =>
      clear hd h hgt
      induction d' with
      | zero => simpa using hlt
      | succ k ih =>
        rw [Nat.pow_succ, Nat.pow_succ]
        calc
          y ^ (k + 1) * y ≤ y ^ (k + 1) * x := Nat.mul_le_mul_left _ (Nat.le_of_lt hlt)
          _ < x ^ (k + 1) * x := Nat.mul_lt_mul_of_pos_right ih (by omega)
  omega

private theorem choose_even_B1 {N d : Nat} (hd : 0 < d) (hN : (4 * d + 2) ^ d ≤ N) :
    ∃ B1 : Nat, 0 < B1 ∧ (2 * B1) ^ d ≤ N ∧ N ≤ 2 * (2 * B1) ^ d := by
  have h0 : (2 * 1) ^ d ≤ N :=
    Nat.le_trans (Nat.pow_le_pow_left (by omega) d) hN
  obtain ⟨B1, _, hB1, hmax⟩ := exists_max_le (fun k => (2 * k) ^ d ≤ N) N (by
    have : 2 * 0 = 0 := rfl
    rw [this, Nat.zero_pow hd]; exact Nat.zero_le N)
  have hlt_next : N < (2 * (B1 + 1)) ^ d := by
    by_cases hle : B1 + 1 ≤ N
    · have := hmax (B1 + 1) (by omega) hle; omega
    · have h1 : N < 2 * (B1 + 1) := by omega
      have h2 : 2 * (B1 + 1) ≤ (2 * (B1 + 1)) ^ d := by
        calc 2 * (B1 + 1) = (2 * (B1 + 1)) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (2 * (B1 + 1)) ^ d := Nat.pow_le_pow_right (by omega) hd
      omega
  have hge : 2 * d ≤ B1 := by
    have hp : (4 * d + 2) ^ d < (2 * (B1 + 1)) ^ d := Nat.lt_of_le_of_lt hN hlt_next
    have hl := lt_of_pow_lt_pow hp
    omega
  have hup : N ≤ 2 * (2 * B1) ^ d := by
    calc
      N ≤ (2 * (B1 + 1)) ^ d := Nat.le_of_lt hlt_next
      _ = 2 ^ d * (B1 + 1) ^ d := Nat.mul_pow 2 (B1 + 1) d
      _ ≤ 2 ^ d * (2 * B1 ^ d) := Nat.mul_le_mul_left _ (pow_shift_one_le hge)
      _ = 2 * (2 ^ d * B1 ^ d) := by ac_rfl
      _ = 2 * (2 * B1) ^ d := by rw [Nat.mul_pow]
  exact ⟨B1, by omega, hB1, hup⟩

private theorem lin_le_pow2 (n : Nat) : n ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    rw [Nat.pow_succ]; omega

/-- **Unconditional Rankin `k = 17` Asymptotic Lower Bound:**
    For EVERY `u ≥ 7` and EVERY `N` with `2^(u^5) ≤ N ≤ 2^((u+1)^5)`:
      `N ≤ 2^(49 * u + 30) * r 17 N`. -/
theorem rankin17_asymptotic {u N : Nat} (hu : 7 ≤ u)
    (hN_lo : 2 ^ (u ^ 5) ≤ N) (hN_hi : N ≤ 2 ^ ((u + 1) ^ 5)) :
    N ≤ 2 ^ (49 * u + 30) * r 17 N := by
  -- Check (4*u + 2)^u ≤ 2^(u^5) since 4*u + 2 ≤ 2^(u^4)
  have h4u_le : 4 * u + 2 ≤ 2 ^ (u ^ 4) := by
    have h1 : 4 * u + 2 ≤ u ^ 4 := by
      have hu2 : u * u ≥ 49 := Nat.mul_le_mul hu hu
      have hpow : u ^ 4 = (u * u) * (u * u) := by simp only [Nat.pow_succ, Nat.pow_zero]; grind
      have h2 : 49 * (u * u) ≤ (u * u) * (u * u) := Nat.mul_le_mul_right _ hu2
      have h3 : 7 * u ≤ u * u := Nat.mul_le_mul_right u hu
      omega
    exact Nat.le_trans h1 (lin_le_pow2 (u ^ 4))
  have hthresh : (4 * u + 2) ^ u ≤ N := by
    have h1 : (4 * u + 2) ^ u ≤ 2 ^ (u ^ 5) := by
      calc
        (4 * u + 2) ^ u ≤ (2 ^ (u ^ 4)) ^ u := Nat.pow_le_pow_left h4u_le u
        _ = 2 ^ (u ^ 4 * u) := (Nat.pow_mul 2 (u ^ 4) u).symm
        _ = 2 ^ (u ^ 5) := by congr 1
    exact Nat.le_trans h1 hN_lo
  obtain ⟨B1, hB1_pos, hq1_le, hN_up⟩ := choose_even_B1 (by omega : 0 < u) hthresh
  let q1 := 2 * B1
  let e2 := 4 * u ^ 3 + 2 * u ^ 2
  let e3 := 8 * u ^ 2 + 4 * u + 1
  let e4 := 16 * u + 10
  let q2 := 2 ^ e2
  let q3 := 2 ^ e3
  let q4 := 2 ^ e4
  let B2 := 2 ^ (e2 - 2)
  let B3 := 2 ^ (e3 - 4)
  let B4 := 2 ^ (e4 - 8)
  have he2 : 2 ≤ e2 := by
    have : 7 ≤ u ^ 2 := by
      have : 7 * 7 ≤ u * u := Nat.mul_le_mul hu hu
      have hsq : u ^ 2 = u * u := by simp [Nat.pow_succ]
      omega
    dsimp only [e2]; omega
  have he3 : 4 ≤ e3 := by dsimp only [e3]; omega
  have he4 : 8 ≤ e4 := by dsimp only [e4]; omega
  have h4B2 : 4 * B2 = q2 := by
    change 2 ^ 2 * 2 ^ (e2 - 2) = 2 ^ e2
    rw [← Nat.pow_add]; congr 1; omega
  have h16B3 : 16 * B3 = q3 := by
    change 2 ^ 4 * 2 ^ (e3 - 4) = 2 ^ e3
    rw [← Nat.pow_add]; congr 1; omega
  have h256B4 : 256 * B4 = q4 := by
    change 2 ^ 8 * 2 ^ (e4 - 8) = 2 ^ e4
    rw [← Nat.pow_add]; congr 1; omega
  have hfb := rankin17_finite_bound q1 B1 q2 B2 q3 B3 q4 B4 u u u u N
    hB1_pos (Nat.le_refl _) (Nat.pow_pos (by decide)) (Nat.le_of_eq h4B2)
    (Nat.pow_pos (by decide)) (Nat.le_of_eq h16B3)
    (Nat.pow_pos (by decide)) (Nat.le_of_eq h256B4) hq1_le
  -- Check the 3 telescoping dominance bounds!
  -- (1) u * B1 * B1 ≤ q2^u
  have hdom1 : u * B1 * B1 ≤ q2 ^ u := by
    apply le_of_pow_le_pow (by omega : 0 < u)
    have hB1_q1 : B1 ^ u ≤ 2 ^ ((u + 1) ^ 5) :=
      Nat.le_trans (Nat.pow_le_pow_left (by omega : B1 ≤ q1) u) (Nat.le_trans hq1_le hN_hi)
    have hexp1 : u * u + 2 * (u + 1) ^ 5 ≤ (4 * u ^ 3 + 2 * u ^ 2) * (u * u) := by
      have h5 : (u + 1) ^ 5 = u ^ 5 + 5 * u ^ 4 + 10 * u ^ 3 + 10 * u ^ 2 + 5 * u + 1 := by
        simp only [Nat.pow_succ, Nat.pow_zero]; grind
      have hr : (4 * u ^ 3 + 2 * u ^ 2) * (u * u) = 4 * u ^ 5 + 2 * u ^ 4 := by
        simp only [Nat.pow_succ, Nat.pow_zero]; grind
      rw [h5, hr]
      -- Need 8*u^4 + 20*u^3 + 21*u^2 + 10*u + 2 ≤ 2*u^5 for u ≥ 7
      have hu2_eq : u ^ 2 = u * u := by simp [Nat.pow_succ]
      have hu2 : 7 * u ≤ u ^ 2 := by
        have := Nat.mul_le_mul_right u hu; omega
      have hu3 : 7 * u ^ 2 ≤ u ^ 3 := by
        have h := Nat.mul_le_mul_right (u ^ 2) hu
        have hp : u ^ 3 = u * u ^ 2 := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hp]; exact h
      have hu4 : 7 * u ^ 3 ≤ u ^ 4 := by
        have h := Nat.mul_le_mul_right (u ^ 3) hu
        have hp : u ^ 4 = u * u ^ 3 := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hp]; exact h
      have hu5 : 7 * u ^ 4 ≤ u ^ 5 := by
        have h := Nat.mul_le_mul_right (u ^ 4) hu
        have hp : u ^ 5 = u * u ^ 4 := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hp]; exact h
      have h20 : 20 * u ^ 3 ≤ 3 * u ^ 4 := by omega
      have h21 : 21 * u ^ 2 ≤ 3 * u ^ 3 := by omega
      have h10 : 10 * u + 2 ≤ 2 * u ^ 2 := by omega
      omega
    calc
      (u * B1 * B1) ^ u = u ^ u * (B1 ^ u * B1 ^ u) := by rw [Nat.mul_pow, Nat.mul_pow]; ac_rfl
      _ ≤ (2 ^ u) ^ u * (2 ^ ((u + 1) ^ 5) * 2 ^ ((u + 1) ^ 5)) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (lin_le_pow2 u) u) (Nat.mul_le_mul hB1_q1 hB1_q1)
      _ = 2 ^ (u * u + 2 * (u + 1) ^ 5) := by rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]; congr 1; grind
      _ ≤ 2 ^ ((4 * u ^ 3 + 2 * u ^ 2) * (u * u)) := Nat.pow_le_pow_right (by decide) hexp1
      _ = (q2 ^ u) ^ u := by dsimp only [q2, e2]; rw [← Nat.pow_mul, ← Nat.pow_mul]
  -- (2) u * B2 * B2 ≤ q3^u
  have hdom2 : u * B2 * B2 ≤ q3 ^ u := by
    have hB2_q2 : B2 ≤ q2 := by dsimp only [B2, q2]; exact Nat.pow_le_pow_right (by decide) (by omega)
    calc
      u * B2 * B2 ≤ 2 ^ u * (q2 * q2) := by
        have h1 := Nat.mul_le_mul hB2_q2 hB2_q2
        have h2 := Nat.mul_le_mul (lin_le_pow2 u) h1
        simpa [Nat.mul_assoc] using h2
      _ = 2 ^ (u + e2 + e2) := by dsimp only [q2]; rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      _ ≤ 2 ^ (e3 * u) := by
        apply Nat.pow_le_pow_right (by decide)
        dsimp only [e2, e3]
        simp only [Nat.pow_succ, Nat.pow_zero]; grind
      _ = q3 ^ u := by dsimp only [q3]; rw [← Nat.pow_mul]
  -- (3) u * B3 * B3 ≤ q4^u
  have hdom3 : u * B3 * B3 ≤ q4 ^ u := by
    have hB3_q3 : B3 ≤ q3 := by dsimp only [B3, q3]; exact Nat.pow_le_pow_right (by decide) (by omega)
    calc
      u * B3 * B3 ≤ 2 ^ u * (q3 * q3) := by
        have h1 := Nat.mul_le_mul hB3_q3 hB3_q3
        have h2 := Nat.mul_le_mul (lin_le_pow2 u) h1
        simpa [Nat.mul_assoc] using h2
      _ = 2 ^ (u + e3 + e3) := by dsimp only [q3]; rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      _ ≤ 2 ^ (e4 * u) := by
        apply Nat.pow_le_pow_right (by decide)
        dsimp only [e3, e4]
        have hu2 : u ^ 2 = u * u := by simp [Nat.pow_succ]
        have hmul : (16 * u + 10) * u = 16 * (u * u) + 10 * u := by grind
        rw [hu2, hmul]; omega
      _ = q4 ^ u := by dsimp only [q4]; rw [← Nat.pow_mul]
  -- (4) u * B4 * B4 + 1 ≤ 2^(33*u + 21)
  have hdom4 : u * B4 * B4 + 1 ≤ 2 ^ (33 * u + 21) := by
    have hB4_q4 : B4 ≤ q4 := by dsimp only [B4, q4]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have h1 : u * B4 * B4 ≤ 2 ^ (33 * u + 20) := by
      calc
        u * B4 * B4 ≤ 2 ^ u * (q4 * q4) := by
          have ha := Nat.mul_le_mul hB4_q4 hB4_q4
          have hb := Nat.mul_le_mul (lin_le_pow2 u) ha
          simpa [Nat.mul_assoc] using hb
        _ = 2 ^ (u + e4 + e4) := by dsimp only [q4]; rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
        _ = 2 ^ (33 * u + 20) := by dsimp only [e4]; congr 1; omega
    have h2 : 1 ≤ 2 ^ (33 * u + 20) := Nat.one_le_pow _ 2 (by decide)
    rw [Nat.pow_succ]; omega
  -- Telescope! Multiply hfb by 2^u * 4^u * 16^u * 256^u = 2^(15*u) and cancel q2^u * q3^u * q4^u!
  have hq2p : 1 ≤ q2 ^ u := Nat.one_le_pow u q2 (Nat.pow_pos (by decide))
  have hq3p : 1 ≤ q3 ^ u := Nat.one_le_pow u q3 (Nat.pow_pos (by decide))
  have hq4p : 1 ≤ q4 ^ u := Nat.one_le_pow u q4 (Nat.pow_pos (by decide))
  have hP1 : u * B1 * B1 + q2 ^ u + 1 ≤ 3 * q2 ^ u := by omega
  have hP2 : u * B2 * B2 + q3 ^ u + 1 ≤ 3 * q3 ^ u := by omega
  have hP3 : u * B3 * B3 + q4 ^ u + 1 ≤ 3 * q4 ^ u := by omega
  have hscale_lhs : (2 ^ u * 4 ^ u * 16 ^ u * 256 ^ u) * (B1 ^ u * B2 ^ u * B3 ^ u * B4 ^ u) =
      q1 ^ u * (q2 ^ u * q3 ^ u * q4 ^ u) := by
    have s1 : 2 ^ u * B1 ^ u = q1 ^ u := (Nat.mul_pow 2 B1 u).symm
    have s2 : 4 ^ u * B2 ^ u = q2 ^ u := by rw [← Nat.mul_pow, h4B2]
    have s3 : 16 ^ u * B3 ^ u = q3 ^ u := by rw [← Nat.mul_pow, h16B3]
    have s4 : 256 ^ u * B4 ^ u = q4 ^ u := by rw [← Nat.mul_pow, h256B4]
    calc
      (2 ^ u * 4 ^ u * 16 ^ u * 256 ^ u) * (B1 ^ u * B2 ^ u * B3 ^ u * B4 ^ u)
          = (2 ^ u * B1 ^ u) * ((4 ^ u * B2 ^ u) * (16 ^ u * B3 ^ u) * (256 ^ u * B4 ^ u)) := by ac_rfl
      _ = q1 ^ u * (q2 ^ u * q3 ^ u * q4 ^ u) := by rw [s1, s2, s3, s4]
  have h15u : 2 ^ u * 4 ^ u * 16 ^ u * 256 ^ u = 2 ^ (15 * u) := by
    have f4 : 4 ^ u = 2 ^ (2 * u) := by rw [show (4:Nat) = 2^2 by decide, ← Nat.pow_mul]
    have f16 : 16 ^ u = 2 ^ (4 * u) := by rw [show (16:Nat) = 2^4 by decide, ← Nat.pow_mul]
    have f256 : 256 ^ u = 2 ^ (8 * u) := by rw [show (256:Nat) = 2^8 by decide, ← Nat.pow_mul]
    rw [f4, f16, f256, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
    congr 1; omega
  have hmul : q1 ^ u * (q2 ^ u * q3 ^ u * q4 ^ u) ≤
      (2 ^ (15 * u) * 27 * 2 ^ (33 * u + 21) * r 17 N) * (q2 ^ u * q3 ^ u * q4 ^ u) := by
    calc
      q1 ^ u * (q2 ^ u * q3 ^ u * q4 ^ u)
          = (2 ^ u * 4 ^ u * 16 ^ u * 256 ^ u) * (B1 ^ u * B2 ^ u * B3 ^ u * B4 ^ u) := hscale_lhs.symm
      _ = 2 ^ (15 * u) * (B1 ^ u * B2 ^ u * B3 ^ u * B4 ^ u) := by rw [h15u]
      _ ≤ 2 ^ (15 * u) * ((u * B1 * B1 + q2 ^ u + 1) * (u * B2 * B2 + q3 ^ u + 1) *
            (u * B3 * B3 + q4 ^ u + 1) * (u * B4 * B4 + 1) * r 17 N) :=
          Nat.mul_le_mul_left _ hfb
      _ ≤ 2 ^ (15 * u) * ((3 * q2 ^ u) * (3 * q3 ^ u) * (3 * q4 ^ u) * 2 ^ (33 * u + 21) * r 17 N) := by
          apply Nat.mul_le_mul_left
          apply Nat.mul_le_mul_right
          apply Nat.mul_le_mul
          · exact Nat.mul_le_mul (Nat.mul_le_mul hP1 hP2) hP3
          · exact hdom4
      _ = (2 ^ (15 * u) * 27 * 2 ^ (33 * u + 21) * r 17 N) * (q2 ^ u * q3 ^ u * q4 ^ u) := by grind
  have hq234_pos : 0 < q2 ^ u * q3 ^ u * q4 ^ u := Nat.mul_pos (Nat.mul_pos hq2p hq3p) hq4p
  have hq1_bound : q1 ^ u ≤ 2 ^ (15 * u) * 27 * 2 ^ (33 * u + 21) * r 17 N :=
    Nat.le_of_mul_le_mul_right hmul hq234_pos
  -- Finally N ≤ 2 * q1^u ≤ 54 * 2^(48*u + 21) * r 17 N ≤ 2^(49*u + 30) * r 17 N!
  have h54 : 2 * 27 ≤ 2 ^ 6 := by decide
  calc
    N ≤ 2 * q1 ^ u := hN_up
    _ ≤ 2 * (2 ^ (15 * u) * 27 * 2 ^ (33 * u + 21) * r 17 N) := Nat.mul_le_mul_left 2 hq1_bound
    _ = (2 * 27) * (2 ^ (15 * u) * 2 ^ (33 * u + 21)) * r 17 N := by grind
    _ ≤ 2 ^ 6 * 2 ^ (15 * u + (33 * u + 21)) * r 17 N := by
        rw [← Nat.pow_add]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h54)
    _ = 2 ^ (6 + (15 * u + (33 * u + 21))) * r 17 N := by rw [← Nat.pow_add]
    _ ≤ 2 ^ (49 * u + 30) * r 17 N :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

/-! ## Section 7: Discrete Scale `L11_50(n) = floor((log2 n)^(11/50))` and Ghost Collapse to `[3, 16]` -/

/-- Largest `k ≤ M` with `k^50 ≤ X`, giving exact integer 50th root! -/
def root50Aux (X : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if (k + 1) ^ 50 ≤ X then k + 1 else root50Aux X k

def root50 (X : Nat) : Nat := root50Aux X X

theorem root50Aux_pow_le (X : Nat) : ∀ m, (root50Aux X m) ^ 50 ≤ X := by
  intro m
  induction m with
  | zero => simp [root50Aux]
  | succ m ih =>
    simp only [root50Aux]
    split
    · assumption
    · exact ih

theorem root50Aux_ge (X k : Nat) : ∀ m, k ≤ m → k ^ 50 ≤ X → k ≤ root50Aux X m := by
  intro m
  induction m with
  | zero => intro h _; omega
  | succ m ih =>
    intro hkm hkX
    simp only [root50Aux]
    split
    · exact hkm
    · rename_i hnot
      have hne : k ≠ m + 1 := fun heq => hnot (heq ▸ hkX)
      exact ih (by omega) hkX

theorem root50_pow_le (X : Nat) : (root50 X) ^ 50 ≤ X := root50Aux_pow_le X X

theorem le_root50 {k X : Nat} (h : k ^ 50 ≤ X) : k ≤ root50 X := by
  have hkX : k ≤ X := by
    by_cases hk0 : k = 0
    · omega
    · calc k = k ^ 1 := (Nat.pow_one k).symm
      _ ≤ k ^ 50 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ X := h
  exact root50Aux_ge X k X hkX h

/-- Exact discrete scale `L11_50 n = floor((Nat.log2 n)^(11/50))`.
    Note `1/5 = 10/50 < 11/50 < 1/4`! -/
def L11_50 (n : Nat) : Nat := root50 ((Nat.log2 n) ^ 11)

theorem log2_pow2 (e : Nat) : Nat.log2 (2 ^ e) = e := by
  have hpos : 2 ^ e ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
  have h1 := Nat.log2_self_le hpos
  have h2 := Nat.lt_log2_self (n := 2 ^ e)
  have hle : Nat.log2 (2 ^ e) ≤ e := by
    apply Classical.byContradiction; intro hgt
    have : 2 ^ (e + 1) ≤ 2 ^ Nat.log2 (2 ^ e) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_succ] at this
    have : 0 < 2 ^ e := Nat.pow_pos (by decide)
    omega
  have hge : e ≤ Nat.log2 (2 ^ e) := by
    apply Classical.byContradiction; intro hlt
    have : 2 ^ (Nat.log2 (2 ^ e) + 1) ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  omega

theorem log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; exact Nat.zero_le _
  · have hb : b ≠ 0 := by omega
    have h1 := Nat.log2_self_le ha
    have h2 := Nat.lt_log2_self (n := b)
    apply Classical.byContradiction; intro hgt
    have hpow : 2 ^ (Nat.log2 b + 1) ≤ 2 ^ Nat.log2 a := Nat.pow_le_pow_right (by decide) (by omega)
    omega

theorem log2_pow_le (n H : Nat) : Nat.log2 (n ^ H) ≤ H * (Nat.log2 n + 1) := by
  by_cases hn : n = 0
  · subst hn
    cases H with
    | zero => decide
    | succ H =>
      rw [Nat.zero_pow (Nat.succ_pos H)]
      have h0 : Nat.log2 0 = 0 := by decide
      rw [h0]; omega
  · have hlt : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
    have hpow : n ^ H ≤ 2 ^ (H * (Nat.log2 n + 1)) := by
      calc
        n ^ H ≤ (2 ^ (Nat.log2 n + 1)) ^ H := Nat.pow_le_pow_left (Nat.le_of_lt hlt) H
        _ = 2 ^ ((Nat.log2 n + 1) * H) := (Nat.pow_mul 2 _ H).symm
        _ = 2 ^ (H * (Nat.log2 n + 1)) := by rw [Nat.mul_comm]
    calc
      Nat.log2 (n ^ H) ≤ Nat.log2 (2 ^ (H * (Nat.log2 n + 1))) := log2_mono hpow
      _ = H * (Nat.log2 n + 1) := log2_pow2 _

/-- `L11_50` grows unboundedly (`grow` hypothesis of `power_windows`). -/
theorem grow_L11_50 : ∀ a, ∃ B, ∀ n ≥ B, a ≤ L11_50 n := by
  intro a
  refine ⟨2 ^ (a ^ 5), fun n hn => ?_⟩
  apply le_root50
  have hlog : a ^ 5 ≤ Nat.log2 n := by
    calc a ^ 5 = Nat.log2 (2 ^ (a ^ 5)) := (log2_pow2 _).symm
    _ ≤ Nat.log2 n := log2_mono hn
  calc
    a ^ 50 ≤ a ^ 55 := by
      by_cases ha : a = 0
      · subst ha; decide
      · exact Nat.pow_le_pow_right (by omega) (by decide)
    _ = (a ^ 5) ^ 11 := by rw [← Nat.pow_mul]
    _ ≤ (Nat.log2 n) ^ 11 := Nat.pow_le_pow_left hlog 11

/-- `L11_50` satisfies polynomial scaling (`scale` hypothesis of `power_windows`). -/
theorem scale_L11_50 :
    ∀ H ≥ 2, ∃ C, 0 < C ∧ ∃ B, ∀ n ≥ B, ∀ y ≤ n ^ H, L11_50 y ≤ L11_50 n * C := by
  intro H hH
  refine ⟨4 * H, by omega, 2 ^ 32, fun n hn y hy => ?_⟩
  have hlogn : 32 ≤ Nat.log2 n := by
    calc 32 = Nat.log2 (2 ^ 32) := (log2_pow2 32).symm
    _ ≤ Nat.log2 n := log2_mono hn
  have hLn_pos : 1 ≤ L11_50 n := by
    apply le_root50
    have : 1 ≤ Nat.log2 n := by omega
    simpa using Nat.one_le_pow 11 (Nat.log2 n) this
  have hlogy : Nat.log2 y ≤ 2 * H * Nat.log2 n := by
    have h1 := log2_mono hy
    have h2 := log2_pow_le n H
    have h3 : H * (Nat.log2 n + 1) ≤ 2 * H * Nat.log2 n := by
      have : Nat.log2 n + 1 ≤ 2 * Nat.log2 n := by omega
      calc H * (Nat.log2 n + 1) ≤ H * (2 * Nat.log2 n) := Nat.mul_le_mul_left H this
      _ = 2 * H * Nat.log2 n := by ac_rfl
    omega
  -- Prove (L11_50 y)^50 ≤ (L11_50 n * (4*H))^50, then cancel ^50!
  apply le_of_pow_le_pow (by decide : 0 < 50)
  have hL1 : (Nat.log2 n) ^ 11 < (L11_50 n + 1) ^ 50 := by
    apply Classical.byContradiction; intro hle
    have h1 := le_root50 (k := L11_50 n + 1) (Nat.le_of_not_gt hle)
    change L11_50 n + 1 ≤ L11_50 n at h1
    omega
  have hL2 : (L11_50 n + 1) ^ 50 ≤ (2 * L11_50 n) ^ 50 :=
    Nat.pow_le_pow_left (by omega) 50
  calc
    (L11_50 y) ^ 50 ≤ (Nat.log2 y) ^ 11 := root50_pow_le _
    _ ≤ (2 * H * Nat.log2 n) ^ 11 := Nat.pow_le_pow_left hlogy 11
    _ = (2 * H) ^ 11 * (Nat.log2 n) ^ 11 := Nat.mul_pow (2 * H) (Nat.log2 n) 11
    _ ≤ (2 * H) ^ 50 * (2 * L11_50 n) ^ 50 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by decide)) (Nat.le_trans (Nat.le_of_lt hL1) hL2)
    _ = ((2 * H) * (2 * L11_50 n)) ^ 50 := (Nat.mul_pow _ _ 50).symm
    _ = (L11_50 n * (4 * H)) ^ 50 := by congr 1; grind

/-- **UNCONDITIONAL NEGATION AT `k = 17`:** `¬ Large L11_50 17`!
    Evaluated along the exact 50th-power tower `n = 2^(v^50)` where
    `L11_50 n = v^11` while Rankin gives `n ≤ 2^(49 * v^10 + 30) * r 17 n`. -/
theorem not_large_L11_50_17 : ¬ Large L11_50 17 := by
  rintro ⟨A, hA, B, hB⟩
  let v := B + 50 * A + 38
  let u := v ^ 10
  let n := 2 ^ (u ^ 5)
  have hv_ge : 7 ≤ v := by dsimp only [v]; omega
  have hu_ge : 7 ≤ u := by
    dsimp only [u]
    calc 7 ≤ v := hv_ge
    _ = v ^ 1 := (Nat.pow_one v).symm
    _ ≤ v ^ 10 := Nat.pow_le_pow_right (by omega) (by decide)
  have hn_ge_B : B ≤ n := by
    have h1 : B ≤ u ^ 5 := by
      have : v ≤ u := by
        dsimp only [u]
        calc v = v ^ 1 := (Nat.pow_one v).symm
        _ ≤ v ^ 10 := Nat.pow_le_pow_right (by omega) (by decide)
      have : u ≤ u ^ 5 := by
        calc u = u ^ 1 := (Nat.pow_one u).symm
        _ ≤ u ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
      dsimp only [v] at *; omega
    exact Nat.le_trans h1 (lin_le_pow2 (u ^ 5))
  have hrankin : n ≤ 2 ^ (49 * u + 30) * r 17 n :=
    rankin17_asymptotic hu_ge (Nat.le_refl n)
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left (by omega) 5))
  have hlarge : 2 ^ (L11_50 n / A) * r 17 n ≤ n := hB n hn_ge_B
  -- Compute L11_50 n ≥ v^11!
  have hLn : v ^ 11 ≤ L11_50 n := by
    apply le_root50
    have hlog : Nat.log2 n = v ^ 50 := by
      dsimp only [n, u]
      rw [log2_pow2, ← Nat.pow_mul]
    rw [hlog, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm 11 50]
    exact Nat.le_refl _
  -- Compare exponents: 49 * v^10 + 30 < v^11 / A!
  have hexp_lt : 49 * u + 30 < L11_50 n / A := by
    have hv11 : v ^ 11 = v * u := by dsimp only [u]; rw [Nat.pow_succ, Nat.mul_comm]
    have hmul : A * (49 * u + 31) ≤ L11_50 n := by
      have h1 : 50 * A ≤ v := by dsimp only [v]; omega
      have h2 : A * (49 * u + 31) ≤ (50 * A) * u := by
        have h31 : 31 ≤ u := by
          have hv2 : 49 ≤ v * v := Nat.mul_le_mul hv_ge hv_ge
          have h2v : v ^ 2 ≤ v ^ 10 := Nat.pow_le_pow_right (by omega) (by decide)
          have hsq : v ^ 2 = v * v := by simp [Nat.pow_succ]
          dsimp only [u]; omega
        have h49 : 49 * u + 31 ≤ 50 * u := by omega
        calc A * (49 * u + 31) ≤ A * (50 * u) := Nat.mul_le_mul_left A h49
        _ = (50 * A) * u := by ac_rfl
      have h3 : (50 * A) * u ≤ v * u := Nat.mul_le_mul_right u h1
      rw [← hv11] at h3
      exact Nat.le_trans (Nat.le_trans h2 h3) hLn
    have hdiv := (Nat.le_div_iff_mul_le hA).mpr (by simpa [Nat.mul_comm] using hmul)
    omega
  have hpow_lt : 2 ^ (49 * u + 30) < 2 ^ (L11_50 n / A) :=
    Nat.pow_lt_pow_right (by decide) hexp_lt
  have hn_pos : 0 < n := Nat.pow_pos (by decide)
  have hr_pos : 0 < r 17 n := positive (by decide) hn_pos
  have hcontra : 2 ^ (49 * u + 30) * r 17 n < 2 ^ (L11_50 n / A) * r 17 n :=
    Nat.mul_lt_mul_of_pos_right hpow_lt hr_pos
  omega

/-- **MAIN THEOREM (Collapse of the Adjacent-Length Ghost from `[3, 64]` to `[3, 16]`):**
    Given ANY subquarter Kelley–Meka / `c0ldzy17` 3-AP upper bound at `s = 11/50 < 1/4`
    (`Large L11_50 3`), there exists a fixed progression length **`j ∈ [3, 16]`** and
    `P > 0` such that on arbitrarily large polynomial windows `[y^(1/H), y]`,
      `2^(L11_50 n / P) * r j n ≤ r (j + 1) n`. -/
theorem ghost_collapses_to_3_16 (start : Large L11_50 3) :
    ∃ j, 3 ≤ j ∧ j ≤ 16 ∧ ∃ P, 0 < P ∧ ∀ H ≥ 2, ∀ b, ∃ y ≥ b,
      ∀ n, n ≤ y → y ≤ n ^ H → 2 ^ (L11_50 n / P) * r j n ≤ r (j + 1) n := by
  obtain ⟨j, hj3, hj17, rest⟩ :=
    power_windows L11_50 17 (by decide) grow_L11_50 scale_L11_50 start not_large_L11_50_17
  exact ⟨j, hj3, by omega, rest⟩

#print axioms diff_mul
#print axioms rankin_sphere_constant
#print axioms digit_peel
#print axioms rankin17_no_ap
#print axioms rankin17_finite_bound
#print axioms rankin17_asymptotic
#print axioms grow_L11_50
#print axioms scale_L11_50
#print axioms not_large_L11_50_17
#print axioms ghost_collapses_to_3_16
end RankinK17Ghost16
