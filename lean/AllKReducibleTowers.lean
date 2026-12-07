-- SPDX-License-Identifier: Apache-2.0
import Init.Data.Rat.Basic
import Init.Data.Rat.Lemmas

/-!
# Universal All-`k` Dirichlet Circle-Peeling, Exact 1D Sharpness, All-`m` Wrap-Rigidity
  Tilted Block Towers, and Finite-Group Potential Transfer to `(ℤ/Mℤ)^n`

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard Lean 4.35.0
axioms (`[propext, Classical.choice, Quot.sound]`).

## Mathematical Results (Generalizing Elsholtz–Roth 2026 & `TiltedReducibleTower` from `k = 3` to ALL `k ≥ 3`)
Fix any integer `m ≥ 1` (covering progression lengths `k = 2m + 1` and `k = 2m + 2`).
A subset `R ⊆ [0, 1)_ℚ^d` is *non-center `(2m + 1)`-AP reducible* (`IsCenterReducible m R`) if
every nonempty finite subset `S ⊆ R` contains a point `y ∈ S` that is NOT the center term
(index `m`) of any nontrivial `(2m + 1)`-term arithmetic progression in `S` on the torus `[0, 1)_ℚ^d`.

We prove five interlocked, unconditional theorems for **every** `m ≥ 1`:
1. **Universal Dirichlet Circle-Peeling Theorem (`dirichlet_circle_peeling_all_m`):**
   For every `m ≥ 1`, the torus interval `[0, m / (m + 1)) ⊆ [0, 1)_ℚ` is non-center
   `(2m + 1)`-AP reducible (`1/2` for `k = 3, 4`; `2/3` for `k = 5, 6`; `3/4` for `k = 7, 8`;
   `4/5` for `k = 9, 10`; approaching `1` as `k → ∞`). Proved via an elementary sorted-gap
   circle pigeonhole theorem on `{0, d, 2d, ..., m d} (mod 1)`.
2. **Exact 1D Sharpness Obstruction (`interval_gt_m_over_m1_not_reducible`):**
   For every `m ≥ 1` and every rational `H > m / (m + 1)` (`H ≤ 1`), there exists an explicit
   finite core `S = {0, 1, ..., m K + m} / ((m + 1) K + 1) ⊆ [0, H)` in which EVERY point is
   the center of a nontrivial `(2m + 1)`-AP in `S` (using only steps `1` and `K`), proving
   `m / (m + 1)` is the exact 1D reducibility threshold for every `m ≥ 1`.
3. **Universal 2-Fold Half-Mod Lifting (`halfMod_reducible_all_m`):**
   For every `m ≥ 1`, the 2-interval half-mod set
   `F_{1,m} = { x ∈ [0, 1)_ℚ : halfMod x < m / (2m + 2) }` (total measure `m / (m + 1)`)
   is non-center `(2m + 1)`-AP reducible.
4. **Universal All-`m` Wrap-Rigidity & Tilted Block Induction (`all_m_wrap_rigidity`, `all_m_tilted_block_induction`):**
   At block height `H_m = (2m + 1) / (2m + 2)`, every wrapped `(2m + 1)`-AP in `[0, H_m)` with
   center `y = min` satisfies `y < 1 / (2m + 2)`, all `2m` other terms `≥ 1 / (2m + 2)`, and ALL
   `m` symmetric pairs wrap simultaneously (`x_{m-j} + x_{m+j} = 2 y + 1` for every `1 ≤ j ≤ m`).
   Consequently, for EVERY `m ≥ 1`, EVERY dimension `d`, and EVERY affine tilt `(α, β)` with
   `α ≥ 0` and `α / (2m + 2) + β ≤ 1 / 2` (including negative intercepts `β < 0`), the tilted
   lift `allMTiltedLift m B F α β` preserves `IsKBlock m` across all dimensions `d`.
5. **Universal Finite-Group Potential Transfer (`all_m_reducible_to_apfree_Zm`, `zm_pow_lower_bound_all_m`):**
   Any non-center `(2m + 1)`-AP reducible finite set `S ⊆ (ℤ/Mℤ)^d` admits an explicit exponential
   potential `φ : S → ℕ` satisfying `∑_{i ≠ m} φ(x_i) > 2m · φ(x_m)` on every nontrivial
   `(2m + 1)`-AP in `S`, which yields an explicit `(2m + 1)`-AP-free subset of `(ℤ/Mℤ)^{d n}`
   of size `≥ |S|^n / (n · max φ + 1)`. Instantiated on `S_m(M) = {0, ..., ⌊(m M - 1)/(m+1)⌋}`
   gives `|A| · (n · (2m + 1)^M + 1) ≥ |S_m(M)|^n` for ALL `m ≥ 1, M ≥ 2, n ≥ 1`
   (asymptotically `r_{2m+1}((ℤ/Mℤ)^n) ≥ (m / (m + 1) · M)^{n - O(log n)}`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AllKReducibleTowers

/-! ## Section 1. Rational Order Helpers & Torus `[0, 1)_ℚ` Arithmetic -/

def InUnit (x : Rat) : Prop := 0 ≤ x ∧ x < 1

def halfMod (x : Rat) : Rat :=
  if x < 1 / 2 then x else x - 1 / 2

def upperHalf (x : Rat) : Bool :=
  !decide (x < 1 / 2)

theorem rat_mul_le_mul_of_nonneg_left {a b c : Rat} (hc : 0 ≤ c) (hab : a ≤ b) :
    c * a ≤ c * b := by
  have h : 0 ≤ c * (b - a) := Rat.mul_nonneg hc (by grind)
  grind

theorem rat_mul_le_mul_of_nonneg_right {a b c : Rat} (hc : 0 ≤ c) (hab : a ≤ b) :
    a * c ≤ b * c := by
  have h : 0 ≤ (b - a) * c := Rat.mul_nonneg (by grind) hc
  grind

theorem rat_mul_lt_mul_of_pos_left {a b c : Rat} (hc : 0 < c) (hab : a < b) :
    c * a < c * b := by
  have h : 0 < c * (b - a) := Rat.mul_pos hc (by grind)
  grind

theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]; exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]; exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))

theorem rat_mul_div_cancel {a b : Rat} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hb, Rat.mul_one]

theorem rat_le_div_iff {a b c : Rat} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  have hne : c ≠ 0 := by grind
  constructor
  · intro h
    have hm := rat_mul_le_mul_of_nonneg_right (Rat.le_of_lt hc) h
    rwa [rat_mul_div_cancel hne] at hm
  · intro h
    have hm := rat_mul_le_mul_of_nonneg_right (Rat.le_of_lt (Rat.inv_pos.mpr hc)) h
    rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.mul_one] at hm
    rwa [Rat.div_def]

theorem rat_div_lt_iff {a b c : Rat} (hc : 0 < c) : a / c < b ↔ a < b * c := by
  have hne : c ≠ 0 := by grind
  constructor
  · intro h
    have hm := rat_mul_lt_mul_of_pos_left hc (by grind : a / c < b)
    have : (a / c) * c < b * c := by grind
    rwa [rat_mul_div_cancel hne] at this
  · intro h
    have hm := rat_mul_lt_mul_of_pos_left (Rat.inv_pos.mpr hc) h
    have h1 : c⁻¹ * (b * c) = b := by
      rw [Rat.mul_comm, Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.mul_one]
    rw [h1, Rat.mul_comm] at hm
    rwa [Rat.div_def]

theorem rat_div_le_iff {a b c : Rat} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  have hne : c ≠ 0 := by grind
  constructor
  · intro h
    have hm := rat_mul_le_mul_of_nonneg_right (Rat.le_of_lt hc) h
    rwa [rat_mul_div_cancel hne] at hm
  · intro h
    have hm := rat_mul_le_mul_of_nonneg_right (Rat.le_of_lt (Rat.inv_pos.mpr hc)) h
    rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.mul_one] at hm
    rwa [Rat.div_def]

theorem rat_max_le {a b c : Rat} (ha : a ≤ c) (hb : b ≤ c) : max a b ≤ c := by
  rw [Rat.max_def]; split <;> grind

theorem rat_le_max_left (a b : Rat) : a ≤ max a b := by
  rw [Rat.max_def]; split <;> grind

theorem rat_le_max_right (a b : Rat) : b ≤ max a b := by
  rw [Rat.max_def]; split <;> grind

theorem nat_rat_pos {n : Nat} (hn : 0 < n) : (0 : Rat) < (n : Rat) := by
  have : ((0 : Nat) : Rat) < (n : Rat) := Rat.natCast_lt_natCast.mpr hn
  simpa using this

theorem nat_rat_nonneg (n : Nat) : (0 : Rat) ≤ (n : Rat) := by
  have : ((0 : Nat) : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.mpr (Nat.zero_le n)
  simpa using this

theorem nat_rat_ne_zero {n : Nat} (hn : 0 < n) : (n : Rat) ≠ 0 := by
  have h := nat_rat_pos hn; grind

theorem nat_rat_inj {a b : Nat} (h : (a : Rat) = (b : Rat)) : a = b := by
  have hle1 : a ≤ b := Rat.natCast_le_natCast.mp (by rw [h]; exact Rat.le_refl)
  have hle2 : b ≤ a := Rat.natCast_le_natCast.mp (by rw [h]; exact Rat.le_refl)
  omega

theorem rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by grind

theorem rat_add_div (a b c : Rat) : (a + b) / c = a / c + b / c := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.add_mul]

theorem rat_lt_trans {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c := by grind

theorem rat_eq_div_of_mul_eq {a b c : Rat} (hb : b ≠ 0) (h : a * b = c) : a = c / b := by
  have h1 := congrArg (fun u => u * b⁻¹) h
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hb, Rat.mul_one, ← Rat.div_def] at h1
  exact h1

theorem rat_two_mul_div_two_mul (a b : Rat) (hb : b ≠ 0) : 2 * (a / (2 * b)) = a / b := by
  have h2b : 2 * b ≠ 0 := by grind
  have hmul : (2 * (a / (2 * b))) * b = a := by
    have h1 : (2 * (a / (2 * b))) * b = (a / (2 * b)) * (2 * b) := by grind
    rw [h1, rat_mul_div_cancel h2b]
  exact rat_eq_div_of_mul_eq hb hmul

theorem rat_pos_ge_inv_den {q : Rat} (hq : 0 < q) : (1 : Rat) / (q.den : Rat) ≤ q := by
  have hden : 0 < q.den := Nat.pos_of_ne_zero q.den_nz
  have h1 : q = (q.num : Rat) / (q.den : Rat) := by
    rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
  have hnum : (1 : Int) ≤ q.num := by
    have hlt : (0 : Rat) < q := hq
    rw [Rat.lt_iff] at hlt
    have : 0 * (q.den : Int) < q.num * 1 := hlt
    omega
  rw [h1, Rat.div_def, Rat.div_def]
  have hinv : (0 : Rat) ≤ ((q.den : Rat))⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr (nat_rat_pos hden))
  have hle : (1 : Rat) ≤ (q.num : Rat) := by
    have : ((1 : Int) : Rat) ≤ (q.num : Rat) := Rat.intCast_le_intCast.mpr hnum
    simpa using this
  have h0 : 0 ≤ ((q.num : Rat) - 1) * ((q.den : Rat))⁻¹ := Rat.mul_nonneg (by grind) hinv
  grind

/-- Addition modulo `1` on `[0, 1)_ℚ`. -/
def torusAdd (a b : Rat) : Rat :=
  if a + b < 1 then a + b else a + b - 1

/-- Subtraction modulo `1` on `[0, 1)_ℚ`. -/
def torusSub (a b : Rat) : Rat :=
  if b ≤ a then a - b else a - b + 1

/-- Repeated addition `t · d (mod 1)` on `[0, 1)_ℚ`. -/
def torusMul : Nat → Rat → Rat
  | 0, _ => 0
  | n + 1, d => torusAdd (torusMul n d) d

theorem torusAdd_inUnit {a b : Rat} (ha : InUnit a) (hb : InUnit b) : InUnit (torusAdd a b) := by
  unfold torusAdd InUnit at *; split <;> grind

theorem torusSub_inUnit {a b : Rat} (ha : InUnit a) (hb : InUnit b) : InUnit (torusSub a b) := by
  unfold torusSub InUnit at *; split <;> grind

theorem torusMul_inUnit (n : Nat) {d : Rat} (hd : InUnit d) : InUnit (torusMul n d) := by
  induction n with
  | zero => simp only [torusMul]; exact ⟨by decide, by decide⟩
  | succ k ih => exact torusAdd_inUnit ih hd

theorem torusAdd_comm (a b : Rat) : torusAdd a b = torusAdd b a := by
  unfold torusAdd; split <;> split <;> grind

theorem torusAdd_zero {a : Rat} (ha : InUnit a) : torusAdd a 0 = a := by
  unfold torusAdd InUnit at *; split <;> grind

theorem torusSub_zero {a : Rat} (ha : InUnit a) : torusSub a 0 = a := by
  unfold torusSub InUnit at *; split <;> grind

theorem torusAdd_assoc {a b c : Rat} (ha : InUnit a) (_hb : InUnit b) (hc : InUnit c) :
    torusAdd (torusAdd a b) c = torusAdd a (torusAdd b c) := by
  unfold torusAdd InUnit at *
  split <;> split <;> split <;> split <;> grind

theorem torusAdd_sub_cancel {a b : Rat} (ha : InUnit a) (_hb : InUnit b) :
    torusAdd (torusSub a b) b = a := by
  unfold torusAdd torusSub InUnit at *
  split <;> split <;> grind

theorem torusSub_add_cancel {a b : Rat} (ha : InUnit a) (_hb : InUnit b) :
    torusSub (torusAdd a b) b = a := by
  unfold torusAdd torusSub InUnit at *
  split <;> split <;> grind

theorem torusSub_self {a : Rat} (_ha : InUnit a) : torusSub a a = 0 := by
  unfold torusSub; split <;> grind

theorem torusSub_eq_zero_iff {a b : Rat} (ha : InUnit a) (hb : InUnit b) :
    torusSub a b = 0 ↔ a = b := by
  unfold torusSub InUnit at *; split <;> grind

theorem torusSub_torusSub_zero {a b : Rat} (ha : InUnit a) (hb : InUnit b) :
    torusSub a (torusSub 0 b) = torusAdd a b := by
  unfold torusSub torusAdd InUnit at *
  split <;> split <;> split <;> grind

theorem torusMul_add (a b : Nat) {d : Rat} (hd : InUnit d) :
    torusMul (a + b) d = torusAdd (torusMul a d) (torusMul b d) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, torusMul]
    exact (torusAdd_zero (torusMul_inUnit a hd)).symm
  | succ k ih =>
    rw [Nat.add_succ]
    simp only [torusMul]
    rw [ih, torusAdd_assoc (torusMul_inUnit a hd) (torusMul_inUnit k hd) hd]

theorem torusSub_torusMul {i j : Nat} (hij : i ≤ j) {d : Rat} (hd : InUnit d) :
    torusSub (torusMul j d) (torusMul i d) = torusMul (j - i) d := by
  have heq : j = (j - i) + i := by omega
  have hm : torusMul j d = torusAdd (torusMul (j - i) d) (torusMul i d) := by
    rw [← torusMul_add (j - i) i hd, ← heq]
  rw [hm]
  exact torusSub_add_cancel (torusMul_inUnit (j - i) hd) (torusMul_inUnit i hd)

theorem torusSub_swap {a b : Rat} (_ha : InUnit a) (_hb : InUnit b) (hne : a ≠ b) :
    torusSub a b + torusSub b a = 1 := by
  unfold torusSub InUnit at *; split <;> split <;> grind

theorem torusSub_torusMul_rev {i j : Nat} (hij : j ≤ i) {d : Rat} (hd : InUnit d) :
    torusSub (torusMul j d) (torusMul i d) = torusSub 0 (torusMul (i - j) d) := by
  by_cases heq : i = j
  · subst heq
    rw [Nat.sub_self, torusSub_self (torusMul_inUnit i hd)]
    simp [torusMul, torusSub]; grind
  · have h2 : torusMul i d = torusAdd (torusMul j d) (torusMul (i - j) d) := by
      have : i = j + (i - j) := by omega
      rw [← torusMul_add j (i - j) hd, ← this]
    rw [h2]
    have ha := torusMul_inUnit j hd
    have hb := torusMul_inUnit (i - j) hd
    unfold torusSub torusAdd InUnit at *
    split <;> split <;> split <;> grind

theorem torusAdd_sym_pair_cong {y δ : Rat} (_hy : InUnit y) (_hδ : InUnit δ) :
    torusSub y δ + torusAdd y δ = 2 * y ∨
    torusSub y δ + torusAdd y δ = 2 * y + 1 ∨
    torusSub y δ + torusAdd y δ + 1 = 2 * y := by
  unfold torusSub torusAdd InUnit at *
  split <;> split <;> grind

/-- Exact `3`-AP congruence `x + z ≡ 2 y (mod 1)`. -/
def Cong3AP1 (x y z : Rat) : Prop :=
  x + z = 2 * y ∨ x + z = 2 * y + 1 ∨ x + z + 1 = 2 * y

/-- Exact 1D `(2m + 1)`-AP centered at `y` with step `d` on `[0, 1)_ℚ`:
    `x i = y + (i - m) · d (mod 1)`. -/
def IsCenterAP1 (m : Nat) (y d : Rat) (x : Fin (2 * m + 1) → Rat) : Prop :=
  InUnit y ∧ InUnit d ∧
  (∀ j : Nat, (hj : j ≤ m) →
    x ⟨m + j, by omega⟩ = torusAdd y (torusMul j d) ∧
    x ⟨m - j, by omega⟩ = torusSub y (torusMul j d))

/-- Statement fidelity: `IsCenterAP1` satisfies exact step-`d` progression `x (i + 1) = torusAdd (x i) d`. -/
theorem isCenterAP1_step {m : Nat} {y d : Rat} {x : Fin (2 * m + 1) → Rat}
    (h : IsCenterAP1 m y d x) (i : Nat) (hi : i < 2 * m) :
    x ⟨i + 1, by omega⟩ = torusAdd (x ⟨i, by omega⟩) d := by
  rcases h with ⟨hy, hd, hspec⟩
  by_cases hge : m ≤ i
  · let j := i - m
    have hj1 : j ≤ m := by omega
    have hj2 : j + 1 ≤ m := by omega
    have h1 := (hspec j hj1).1
    have h2 := (hspec (j + 1) hj2).1
    have hi1 : (⟨i, by omega⟩ : Fin (2 * m + 1)) = ⟨m + j, by omega⟩ := by apply Fin.ext; dsimp; omega
    have hi2 : (⟨i + 1, by omega⟩ : Fin (2 * m + 1)) = ⟨m + (j + 1), by omega⟩ := by apply Fin.ext; dsimp; omega
    rw [hi1, hi2, h1, h2]
    simp only [torusMul]
    exact (torusAdd_assoc hy (torusMul_inUnit j hd) hd).symm
  · let j := m - i
    have hj1 : j ≤ m := by omega
    have hj2 : j - 1 ≤ m := by omega
    have h1 := (hspec j hj1).2
    have h2 := (hspec (j - 1) hj2).2
    have hi1 : (⟨i, by omega⟩ : Fin (2 * m + 1)) = ⟨m - j, by omega⟩ := by apply Fin.ext; dsimp; omega
    have hi2 : (⟨i + 1, by omega⟩ : Fin (2 * m + 1)) = ⟨m - (j - 1), by omega⟩ := by apply Fin.ext; dsimp; omega
    rw [hi1, hi2, h1, h2]
    have hjeq : j = (j - 1) + 1 := by omega
    have hmj_step : torusMul j d = torusAdd (torusMul (j - 1) d) d := by
      rw [hjeq]; rfl
    rw [hmj_step]
    have hmj := torusMul_inUnit (j - 1) hd
    unfold torusSub torusAdd InUnit at *
    split <;> split <;> split <;> split <;> grind

theorem isCenterAP1_center {m : Nat} {y d : Rat} {x : Fin (2 * m + 1) → Rat}
    (h : IsCenterAP1 m y d x) : x ⟨m, by omega⟩ = y := by
  have h0 := (h.2.2 0 (Nat.zero_le m)).1
  simpa [torusMul, torusAdd_zero h.1] using h0

/-! ## Section 2. Universal Dirichlet Circle-Peeling Theorem (`∀ m ≥ 1`) -/

/-- Insert a rational into a sorted list. -/
def insertRat (a : Rat) : List Rat → List Rat
  | [] => [a]
  | b :: bs => if a ≤ b then a :: b :: bs else b :: insertRat a bs

/-- Insertion sort on `List Rat`. -/
def sortRat : List Rat → List Rat
  | [] => []
  | a :: as => insertRat a (sortRat as)

def IsStrictlySorted : List Rat → Prop
  | [] => True
  | [_] => True
  | a :: b :: bs => a < b ∧ IsStrictlySorted (b :: bs)

def PairwiseDistinct {α : Type} : List α → Prop
  | [] => True
  | a :: as => (∀ x ∈ as, a ≠ x) ∧ PairwiseDistinct as

theorem mem_insertRat {a x : Rat} : ∀ L : List Rat, x ∈ insertRat a L ↔ x = a ∨ x ∈ L
  | [] => by simp [insertRat]
  | b :: bs => by
    unfold insertRat
    split
    · simp only [List.mem_cons]
    · simp only [List.mem_cons, mem_insertRat bs]; grind

theorem length_insertRat (a : Rat) : ∀ L : List Rat, (insertRat a L).length = L.length + 1
  | [] => rfl
  | b :: bs => by
    unfold insertRat; split
    · simp
    · simp [length_insertRat a bs]

theorem insertRat_strictlySorted {a : Rat} :
    ∀ {L : List Rat}, IsStrictlySorted L → (∀ x ∈ L, a ≠ x) → IsStrictlySorted (insertRat a L)
  | [], _, _ => trivial
  | [b], _, hne => by
    unfold insertRat
    have hab : a ≠ b := hne b (List.mem_cons_self ..)
    split
    · exact ⟨by grind, trivial⟩
    · exact ⟨by grind, trivial⟩
  | b :: c :: bs, ⟨hbc, htail⟩, hne => by
    unfold insertRat
    have hab : a ≠ b := hne b (List.mem_cons_self ..)
    have hne' : ∀ x ∈ c :: bs, a ≠ x := fun x hx => hne x (List.mem_cons_of_mem b hx)
    split
    · exact ⟨by grind, hbc, htail⟩
    · have ih := insertRat_strictlySorted htail hne'
      unfold insertRat at ih ⊢
      split
      · next h1 => simp only [h1, ↓reduceIte] at ih; exact ⟨by grind, ih⟩
      · next h1 => simp only [h1, ↓reduceIte] at ih; exact ⟨hbc, ih⟩

theorem mem_sortRat {x : Rat} : ∀ L : List Rat, x ∈ sortRat L ↔ x ∈ L
  | [] => by simp [sortRat]
  | a :: as => by simp [sortRat, mem_insertRat, mem_sortRat as]

theorem length_sortRat : ∀ L : List Rat, (sortRat L).length = L.length
  | [] => rfl
  | a :: as => by simp [sortRat, length_insertRat, length_sortRat as]

theorem sortRat_strictlySorted : ∀ {L : List Rat}, PairwiseDistinct L → IsStrictlySorted (sortRat L)
  | [], _ => trivial
  | a :: as, ⟨hne, htail⟩ => by
    unfold sortRat
    exact insertRat_strictlySorted (sortRat_strictlySorted htail)
      (fun x hx => hne x ((mem_sortRat as).mp hx))

/-- Sum of consecutive differences `(s_1 - s_0) + ... + (s_k - s_{k-1})`. -/
def adjGapSum : List Rat → Rat
  | [] => 0
  | [_] => 0
  | a :: b :: bs => (b - a) + adjGapSum (b :: bs)

/-- Last element of a nonempty list of rationals. -/
def lastRat (a : Rat) : List Rat → Rat
  | [] => a
  | b :: bs => lastRat b bs

theorem adjGapSum_telescope (a : Rat) :
    ∀ bs : List Rat, adjGapSum (a :: bs) = lastRat a bs - a
  | [] => by simp [adjGapSum, lastRat]; grind
  | b :: bs => by
    simp only [adjGapSum, lastRat]
    rw [adjGapSum_telescope b bs]; grind

/-- If every adjacent gap in `a :: bs` is strictly greater than `ε`, then `adjGapSum (a :: bs) > bs.length * ε`. -/
theorem adjGapSum_gt_of_all_gt (ε : Rat) :
    ∀ (a : Rat) (bs : List Rat),
      (∀ (x y : Rat), (∃ p q, a :: bs = p ++ [x, y] ++ q) → ε < y - x) →
      (bs.length : Rat) * ε < adjGapSum (a :: bs) ∨ bs = []
  | a, [], _ => Or.inr rfl
  | a, [b], hall => by
    left
    have h1 : ε < b - a := hall a b ⟨[], [], rfl⟩
    simp only [adjGapSum, List.length_singleton]
    have : ((1 : Nat) : Rat) = 1 := by decide
    rw [this]; grind
  | a, b :: c :: bs, hall => by
    left
    have h1 : ε < b - a := hall a b ⟨[], c :: bs, rfl⟩
    have hall' : ∀ x y, (∃ p q, b :: c :: bs = p ++ [x, y] ++ q) → ε < y - x := by
      rintro x y ⟨p, q, hpq⟩
      exact hall x y ⟨a :: p, q, by simp [hpq]⟩
    rcases adjGapSum_gt_of_all_gt ε b (c :: bs) hall' with hih | hnil
    · simp only [adjGapSum, List.length_cons] at hih ⊢
      have hcast : ((bs.length + 1 + 1 : Nat) : Rat) = ((bs.length + 1 : Nat) : Rat) + 1 := by
        rw [Rat.natCast_add]; rfl
      grind
    · cases hnil

/-- **LEMMA 2.1 (`circle_pigeonhole`):**
    Among any `m + 1` pairwise distinct points in `[0, 1)_ℚ` (`m ≥ 1`), two distinct points
    have positive circular distance `torusSub b a ≤ 1 / (m + 1)`. -/
theorem circle_pigeonhole {m : Nat} (hm : 1 ≤ m) (L : List Rat)
    (hlen : L.length = m + 1) (hunit : ∀ x ∈ L, InUnit x) (hdist : PairwiseDistinct L) :
    ∃ a ∈ L, ∃ b ∈ L, a ≠ b ∧ 0 < torusSub b a ∧ torusSub b a ≤ 1 / ((m + 1 : Nat) : Rat) := by
  let S := sortRat L
  have hSlen : S.length = m + 1 := by rw [length_sortRat, hlen]
  have hSsort : IsStrictlySorted S := sortRat_strictlySorted hdist
  have hSmem : ∀ x, x ∈ S ↔ x ∈ L := fun x => mem_sortRat L
  cases hS : S with
  | nil => rw [hS] at hSlen; simp at hSlen
  | cons a bs =>
    have hbs_len : bs.length = m := by rw [hS] at hSlen; simp at hSlen; omega
    let ε : Rat := 1 / ((m + 1 : Nat) : Rat)
    have hm1_pos : (0 : Rat) < ((m + 1 : Nat) : Rat) := nat_rat_pos (by omega)
    -- Check whether some adjacent gap is ≤ ε, or the wrap gap `1 + a - lastRat a bs ≤ ε`
    by_cases hwrap : 1 + a - lastRat a bs ≤ ε
    · -- Use `lastRat a bs` and `a`!
      have haS : a ∈ S := by rw [hS]; exact List.mem_cons_self ..
      have hlast_mem : ∀ (u : Rat) (vs : List Rat), lastRat u vs ∈ u :: vs := by
        intro u vs; induction vs generalizing u with
        | nil => exact List.mem_cons_self ..
        | cons v ws ih => exact List.mem_cons_of_mem u (ih v)
      have hlS : lastRat a bs ∈ S := by rw [hS]; exact hlast_mem a bs
      have hlt_last : ∀ (u : Rat) (vs : List Rat), IsStrictlySorted (u :: vs) → vs ≠ [] → u < lastRat u vs := by
        intro u vs; induction vs generalizing u with
        | nil => intro _ hne; exact False.elim (hne rfl)
        | cons v ws ih =>
          intro hs _
          cases ws with
          | nil => exact hs.1
          | cons w ws' =>
            have h1 := ih v hs.2 (by simp)
            exact rat_lt_trans hs.1 h1
      have hbs_ne : bs ≠ [] := by intro h; rw [h] at hbs_len; simp at hbs_len; omega
      have hal : a < lastRat a bs := hlt_last a bs (by rwa [← hS]) hbs_ne
      have haU : InUnit a := hunit a ((hSmem a).mp haS)
      have hlU : InUnit (lastRat a bs) := hunit _ ((hSmem _).mp hlS)
      refine ⟨lastRat a bs, (hSmem _).mp hlS, a, (hSmem a).mp haS, by grind, ?_, ?_⟩
      · unfold torusSub InUnit at *; split <;> grind
      · unfold torusSub InUnit at *; split <;> grind
    · -- Wrap gap > ε, so some adjacent gap MUST be ≤ ε (otherwise total sum > 1)!
      have hnot_all : ¬ (∀ x y, (∃ p q, a :: bs = p ++ [x, y] ++ q) → ε < y - x) := by
        intro hall
        rcases adjGapSum_gt_of_all_gt ε a bs hall with hgt | hnil
        · rw [adjGapSum_telescope, hbs_len] at hgt
          have hsum_gt : ((m : Rat) + 1) * ε < (lastRat a bs - a) + (1 + a - lastRat a bs) := by grind
          have hcast : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by rw [Rat.natCast_add]; rfl
          have heq1 : ((m : Rat) + 1) * ε = 1 := by
            rw [← hcast]; dsimp [ε]; rw [Rat.mul_comm]
            exact rat_mul_div_cancel (by grind)
          grind
        · rw [hnil] at hbs_len; simp at hbs_len; omega
      -- Extract an adjacent pair (x, y) in `a :: bs` with `y - x ≤ ε`
      have hexists_adj : ∃ x y, (∃ p q, a :: bs = p ++ [x, y] ++ q) ∧ y - x ≤ ε := by
        -- Classical extraction from `¬ ∀ ...`
        apply Classical.byContradiction; intro hno
        apply hnot_all
        intro x y hxy
        apply Classical.byContradiction; intro hle
        exact hno ⟨x, y, hxy, by grind⟩
      rcases hexists_adj with ⟨x, y, ⟨p, q, hpq⟩, hle⟩
      have hxS : x ∈ S := by rw [hS, hpq]; simp
      have hyS : y ∈ S := by rw [hS, hpq]; simp
      have hxy_lt : x < y := by
        have hsub : ∀ (L1 L2 : List Rat), IsStrictlySorted (L1 ++ [x, y] ++ L2) → x < y := by
          intro L1; induction L1 with
          | nil => intro L2 hs; simpa [IsStrictlySorted] using hs.1
          | cons z zs ih =>
            intro L2 hs
            cases zs with
            | nil => exact ih L2 hs.2
            | cons z2 zs' => exact ih L2 hs.2
        exact hsub p q (by rw [← hpq, ← hS]; exact hSsort)
      have hxU := hunit x ((hSmem x).mp hxS)
      have hyU := hunit y ((hSmem y).mp hyS)
      refine ⟨x, (hSmem x).mp hxS, y, (hSmem y).mp hyS, by grind, ?_, ?_⟩
      · unfold torusSub; split <;> grind
      · unfold torusSub; split <;> grind

/-- Build the list `[f 0, f 1, ..., f (n - 1)]`. -/
def finList : (n : Nat) → (Fin n → Rat) → List Rat
  | 0, _ => []
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ :: finList n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem length_finList : ∀ (n : Nat) (f : Fin n → Rat), (finList n f).length = n
  | 0, _ => rfl
  | n + 1, f => by simp [finList, length_finList n]

theorem mem_finList_iff : ∀ (n : Nat) (f : Fin n → Rat) (x : Rat),
    x ∈ finList n f ↔ ∃ i : Fin n, f i = x
  | 0, _, _ => by simp [finList]
  | n + 1, f, x => by
    simp only [finList, List.mem_cons, mem_finList_iff n]
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨⟨0, Nat.zero_lt_succ n⟩, rfl⟩
      · exact ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, rfl⟩
    · rintro ⟨⟨k, hk⟩, rfl⟩
      cases k with
      | zero => left; rfl
      | succ k' => right; exact ⟨⟨k', Nat.lt_of_succ_lt_succ hk⟩, rfl⟩

theorem finList_pairwiseDistinct : ∀ (n : Nat) (f : Fin n → Rat),
    (∀ i j : Fin n, i ≠ j → f i ≠ f j) → PairwiseDistinct (finList n f)
  | 0, _, _ => trivial
  | n + 1, f, hinj => by
    refine ⟨?_, finList_pairwiseDistinct n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) ?_⟩
    · intro x hx
      rcases (mem_finList_iff n _ x).mp hx with ⟨i, rfl⟩
      exact hinj ⟨0, Nat.zero_lt_succ n⟩ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ (by intro h; cases h)
    · intro i j hij
      exact hinj ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
        (fun h => hij (Fin.ext (Nat.succ.inj (congrArg Fin.val h))))

/-- **THEOREM 2.2 (Universal 1D Dirichlet Circle-Peeling Lemma, `dirichlet_peeling_1D`):**
    For EVERY `m ≥ 1`, if a `(2m + 1)`-AP `x : Fin (2m + 1) → Rat` centered at `y` with
    step `d ∈ [0, 1)_ℚ` has pairwise distinct terms ALL lying in `[y, m / (m + 1))`,
    we obtain a contradiction (`False`)! -/
theorem dirichlet_peeling_1D {m : Nat} (hm : 1 ≤ m) {y d : Rat} {x : Fin (2 * m + 1) → Rat}
    (hap : IsCenterAP1 m y d x)
    (hdist : ∀ i j : Fin (2 * m + 1), i ≠ j → x i ≠ x j)
    (hy_min : ∀ i : Fin (2 * m + 1), y ≤ x i)
    (hupper : ∀ i : Fin (2 * m + 1), x i < (m : Rat) / ((m + 1 : Nat) : Rat)) : False := by
  have hyU : InUnit y := hap.1
  have hdU : InUnit d := hap.2.1
  -- Consider the `m + 1` points `p k = torusMul k d` (`k : Fin (m + 1)`).
  let p : Fin (m + 1) → Rat := fun k => torusMul k.val d
  have hp_inj : ∀ i j : Fin (m + 1), i ≠ j → p i ≠ p j := by
    intro i j hij heq
    have hi := (hap.2.2 i.val (Nat.le_of_lt_succ i.isLt)).1
    have hj := (hap.2.2 j.val (Nat.le_of_lt_succ j.isLt)).1
    have hxeq : x ⟨m + i.val, by omega⟩ = x ⟨m + j.val, by omega⟩ := by
      rw [hi, hj]; simpa [p] using congrArg (torusAdd y) heq
    exact hdist _ _ (fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))) hxeq
  let L := finList (m + 1) p
  have hunitL : ∀ z ∈ L, InUnit z := by
    intro z hz; rcases (mem_finList_iff (m + 1) p z).mp hz with ⟨k, rfl⟩
    exact torusMul_inUnit k.val hdU
  rcases circle_pigeonhole hm L (length_finList (m + 1) p) hunitL
      (finList_pairwiseDistinct (m + 1) p hp_inj) with ⟨a, haL, b, hbL, hab, hδ_pos, hδ_le⟩
  rcases (mem_finList_iff (m + 1) p a).mp haL with ⟨ia, rfl⟩
  rcases (mem_finList_iff (m + 1) p b).mp hbL with ⟨ib, rfl⟩
  -- Let `δ = torusSub (p ib) (p ia)` (`0 < δ ≤ 1 / (m + 1)`). Show `torusSub y δ` appears in `x`!
  let δ := torusSub (p ib) (p ia)
  have hδU : InUnit δ := torusSub_inUnit (torusMul_inUnit ib.val hdU) (torusMul_inUnit ia.val hdU)
  have hmem_z : ∃ idx : Fin (2 * m + 1), x idx = torusSub y δ := by
    by_cases hle : ia.val ≤ ib.val
    · let t := ib.val - ia.val
      have ht : t ≤ m := by omega
      have hδeq : δ = torusMul t d := torusSub_torusMul hle hdU
      refine ⟨⟨m - t, by omega⟩, ?_⟩
      rw [(hap.2.2 t ht).2, hδeq]
    · let t := ia.val - ib.val
      have ht : t ≤ m := by omega
      have hδeq : δ = torusSub 0 (torusMul t d) := torusSub_torusMul_rev (Nat.le_of_lt (Nat.lt_of_not_ge hle)) hdU
      refine ⟨⟨m + t, by omega⟩, ?_⟩
      rw [(hap.2.2 t ht).1, hδeq, torusSub_torusSub_zero hyU (torusMul_inUnit t hdU)]
  rcases hmem_z with ⟨idx, hidx⟩
  have hge := hy_min idx
  have hlt := hupper idx
  rw [hidx] at hge hlt
  have h1m : (1 : Rat) - 1 / ((m + 1 : Nat) : Rat) = (m : Rat) / ((m + 1 : Nat) : Rat) := by
    have hm1_ne : ((m + 1 : Nat) : Rat) ≠ 0 := nat_rat_ne_zero (by omega)
    have hcast : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by rw [Rat.natCast_add]; rfl
    have hmul : (1 - 1 / ((m + 1 : Nat) : Rat)) * ((m + 1 : Nat) : Rat) = (m : Rat) := by
      rw [rat_sub_mul, Rat.one_mul, rat_mul_div_cancel hm1_ne, hcast]; grind
    exact rat_eq_div_of_mul_eq hm1_ne hmul
  -- Contradiction on `torusSub y δ`!
  have hδp : 0 < δ := hδ_pos
  have hδl : δ ≤ 1 / ((m + 1 : Nat) : Rat) := hδ_le
  have hy0 : 0 ≤ y := hyU.1
  unfold torusSub at hge hlt
  split at hge <;> split at hlt <;> grind

/-! ### Non-Center `(2m + 1)`-AP Reducibility on `Torus d = Fin d → Rat` -/

abbrev Torus (d : Nat) := Fin d → Rat

def InTorus {d : Nat} (x : Torus d) : Prop := ∀ i : Fin d, InUnit (x i)

def snoc {d : Nat} (x : Torus d) (w : Rat) : Torus (d + 1) :=
  fun i => if h : i.val < d then x ⟨i.val, h⟩ else w

def init {d : Nat} (x : Torus (d + 1)) : Torus d :=
  fun i => x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

def last {d : Nat} (x : Torus (d + 1)) : Rat :=
  x ⟨d, Nat.lt_succ_self d⟩

theorem init_snoc {d : Nat} (x : Torus d) (w : Rat) : init (snoc x w) = x := by
  funext i; simp [init, snoc, i.isLt]

theorem last_snoc {d : Nat} (x : Torus d) (w : Rat) : last (snoc x w) = w := by
  simp [last, snoc]

theorem snoc_init_last {d : Nat} (x : Torus (d + 1)) : snoc (init x) (last x) = x := by
  funext i
  by_cases h : i.val < d
  · simp [snoc, init, h]
  · have heq : i = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
    subst heq; simp [snoc, last]

theorem eq_iff_init_last {d : Nat} {x z : Torus (d + 1)} :
    x = z ↔ init x = init z ∧ last x = last z := by
  constructor
  · intro h; subst h; exact ⟨rfl, rfl⟩
  · rintro ⟨hi, hl⟩; rw [← snoc_init_last x, ← snoc_init_last z, hi, hl]

/-- Nontrivial `(2m + 1)`-AP on `Torus d` centered at `y = seq m` with nonzero step `step`. -/
def IsCenterAP {d : Nat} (m : Nat) (y step : Torus d) (seq : Fin (2 * m + 1) → Torus d) : Prop :=
  (∀ coord : Fin d, IsCenterAP1 m (y coord) (step coord) (fun t => seq t coord)) ∧
  (∀ i j : Fin (2 * m + 1), i ≠ j → seq i ≠ seq j)

/-- `y` is a non-center point of finite set `S : List (Torus d)` for `(2m + 1)`-APs. -/
def IsNonCenter {d : Nat} (m : Nat) (S : List (Torus d)) (y : Torus d) : Prop :=
  y ∈ S ∧ ∀ (step : Torus d) (seq : Fin (2 * m + 1) → Torus d),
    (∀ t : Fin (2 * m + 1), seq t ∈ S) → ¬ IsCenterAP m y step seq

/-- `R ⊆ [0, 1)_ℚ^d` is non-center `(2m + 1)`-AP reducible. -/
def IsCenterReducible {d : Nat} (m : Nat) (R : Torus d → Prop) : Prop :=
  (∀ x, R x → InTorus x) ∧
  ∀ S : List (Torus d), S ≠ [] → (∀ x ∈ S, R x) → ∃ y, IsNonCenter m S y

theorem centerReducible_subset {d m : Nat} {R R' : Torus d → Prop}
    (hR : IsCenterReducible m R) (hsub : ∀ x, R' x → R x) : IsCenterReducible m R' :=
  ⟨fun x hx => hR.1 x (hsub x hx), fun S hne hS => hR.2 S hne (fun x hx => hsub x (hS x hx))⟩

theorem list_exists_min {α : Type} (key : α → Rat) :
    ∀ L : List α, L ≠ [] → ∃ u ∈ L, ∀ x ∈ L, key u ≤ key x
  | [], h => False.elim (h rfl)
  | [a], _ => ⟨a, List.mem_cons_self .., fun x hx => by simp at hx; subst hx; exact Rat.le_refl⟩
  | a :: b :: bs, _ => by
    rcases list_exists_min key (b :: bs) (by simp) with ⟨u, hu, hmin⟩
    by_cases h : key a ≤ key u
    · refine ⟨a, List.mem_cons_self .., fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Rat.le_refl
      · exact Rat.le_trans h (hmin x hx')
    · refine ⟨u, List.mem_cons_of_mem a hu, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · grind
      · exact hmin x hx'

/-- **THEOREM 2.3 (`dirichlet_circle_peeling_all_m`):**
    For EVERY `m ≥ 1`, the 1D torus interval `[0, m / (m + 1))` is non-center `(2m + 1)`-AP reducible! -/
def IntervalBase (m : Nat) : Torus 1 → Prop :=
  fun x => InUnit (x 0) ∧ x 0 < (m : Rat) / ((m + 1 : Nat) : Rat)

theorem dirichlet_circle_peeling_all_m {m : Nat} (hm : 1 ≤ m) :
    IsCenterReducible m (IntervalBase m) := by
  refine ⟨fun x hx i => by have hi : i = 0 := Fin.ext (by omega); subst hi; exact hx.1, ?_⟩
  intro S hne hS
  rcases list_exists_min (fun x : Torus 1 => x 0) S hne with ⟨y, hyS, hmin⟩
  refine ⟨y, hyS, fun step seq hseq hap => ?_⟩
  have hdist1 : ∀ i j : Fin (2 * m + 1), i ≠ j → seq i 0 ≠ seq j 0 := by
    intro i j hij heq
    apply hap.2 i j hij
    funext coord
    have hc : coord = 0 := Fin.ext (by omega)
    subst hc; exact heq
  exact dirichlet_peeling_1D hm (hap.1 0) hdist1
    (fun i => hmin (seq i) (hseq i))
    (fun i => (hS (seq i) (hseq i)).2)

/-! ## Section 3. Exact 1D Sharpness Obstruction (`∀ m ≥ 1, ∀ H > m / (m + 1)`) -/

/-- Exact rational arithmetic for `torusAdd`/`torusSub` on grid fractions `a / Q`. -/
theorem torusAdd_grid {Q a b : Nat} (hQ : 0 < Q) (ha : a < Q) (hb : b < Q) :
    torusAdd ((a : Rat) / (Q : Rat)) ((b : Rat) / (Q : Rat)) = (((a + b) % Q : Nat) : Rat) / (Q : Rat) := by
  have hQp : (0 : Rat) < (Q : Rat) := nat_rat_pos hQ
  have hQne : (Q : Rat) ≠ 0 := nat_rat_ne_zero hQ
  unfold torusAdd
  by_cases hlt : a + b < Q
  · have hmod : (a + b) % Q = a + b := Nat.mod_eq_of_lt hlt
    have hrat_lt : (a : Rat) / (Q : Rat) + (b : Rat) / (Q : Rat) < 1 := by
      have h1 : (a : Rat) / (Q : Rat) + (b : Rat) / (Q : Rat) = ((a + b : Nat) : Rat) / (Q : Rat) := by
        rw [Rat.natCast_add, rat_add_div]
      rw [h1, rat_div_lt_iff hQp, Rat.one_mul]
      exact Rat.natCast_lt_natCast.mpr hlt
    rw [ite_eq_left hrat_lt, hmod, Rat.natCast_add, rat_add_div]
  · have hmod : (a + b) % Q = a + b - Q := by
      have h1 : a + b = Q + (a + b - Q) := by omega
      have hlt2 : a + b - Q < Q := by omega
      calc (a + b) % Q = (Q + (a + b - Q)) % Q := by rw [← h1]
        _ = (a + b - Q) % Q := Nat.add_mod_left Q (a + b - Q)
        _ = a + b - Q := Nat.mod_eq_of_lt hlt2
    have hrat_ge : ¬ ((a : Rat) / (Q : Rat) + (b : Rat) / (Q : Rat) < 1) := by
      have h1 : (a : Rat) / (Q : Rat) + (b : Rat) / (Q : Rat) = ((a + b : Nat) : Rat) / (Q : Rat) := by
        rw [Rat.natCast_add, rat_add_div]
      rw [h1, rat_div_lt_iff hQp, Rat.one_mul]
      intro hlt2
      have := Rat.natCast_lt_natCast.mp hlt2; omega
    simp only [hrat_ge, ↓reduceIte, hmod]
    have hmul : ((a : Rat) / (Q : Rat) + (b : Rat) / (Q : Rat) - 1) * (Q : Rat) = ((a + b - Q : Nat) : Rat) := by
      rw [rat_sub_mul, Rat.add_mul, rat_mul_div_cancel hQne, rat_mul_div_cancel hQne, Rat.one_mul]
      have hsub : ((a + b - Q : Nat) : Rat) + (Q : Rat) = (a : Rat) + (b : Rat) := by
        have : (a + b - Q) + Q = a + b := by omega
        have := congrArg (fun n : Nat => (n : Rat)) this
        simpa [Rat.natCast_add] using this
      grind
    exact rat_eq_div_of_mul_eq hQne hmul

theorem torusSub_grid {Q a b : Nat} (hQ : 0 < Q) (ha : a < Q) (hb : b < Q) :
    torusSub ((a : Rat) / (Q : Rat)) ((b : Rat) / (Q : Rat)) = (((a + Q - b) % Q : Nat) : Rat) / (Q : Rat) := by
  have hQp : (0 : Rat) < (Q : Rat) := nat_rat_pos hQ
  have hQne : (Q : Rat) ≠ 0 := nat_rat_ne_zero hQ
  unfold torusSub
  by_cases hle : b ≤ a
  · have hmod : (a + Q - b) % Q = a - b := by
      have h1 : a + Q - b = Q + (a - b) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hrat_le : (b : Rat) / (Q : Rat) ≤ (a : Rat) / (Q : Rat) := by
      rw [rat_div_le_iff hQp, rat_mul_div_cancel hQne]
      exact Rat.natCast_le_natCast.mpr hle
    simp only [hrat_le, ↓reduceIte, hmod]
    have hmul : ((a : Rat) / (Q : Rat) - (b : Rat) / (Q : Rat)) * (Q : Rat) = ((a - b : Nat) : Rat) := by
      rw [rat_sub_mul, rat_mul_div_cancel hQne, rat_mul_div_cancel hQne]
      have : (a - b) + b = a := by omega
      have := congrArg (fun n : Nat => (n : Rat)) this
      simpa [Rat.natCast_add] using this |> fun h => by grind
    exact rat_eq_div_of_mul_eq hQne hmul
  · have hmod : (a + Q - b) % Q = a + Q - b := Nat.mod_eq_of_lt (by omega)
    have hrat_gt : ¬ ((b : Rat) / (Q : Rat) ≤ (a : Rat) / (Q : Rat)) := by
      intro h
      rw [rat_div_le_iff hQp, rat_mul_div_cancel hQne] at h
      have := Rat.natCast_le_natCast.mp h; omega
    simp only [hrat_gt, ↓reduceIte, hmod]
    have hmul : ((a : Rat) / (Q : Rat) - (b : Rat) / (Q : Rat) + 1) * (Q : Rat) = ((a + Q - b : Nat) : Rat) := by
      rw [Rat.add_mul, rat_sub_mul, rat_mul_div_cancel hQne, rat_mul_div_cancel hQne, Rat.one_mul]
      have : (a + Q - b) + b = a + Q := by omega
      have := congrArg (fun n : Nat => (n : Rat)) this
      simpa [Rat.natCast_add] using this |> fun h => by grind
    exact rat_eq_div_of_mul_eq hQne hmul

theorem torusMul_grid {Q d : Nat} (hQ : 0 < Q) (hd : d < Q) :
    ∀ t : Nat, torusMul t ((d : Rat) / (Q : Rat)) = (((t * d) % Q : Nat) : Rat) / (Q : Rat)
  | 0 => by simp only [torusMul, Nat.zero_mul, Nat.zero_mod, Rat.div_def]; grind
  | t + 1 => by
    simp only [torusMul]
    rw [torusMul_grid hQ hd t, torusAdd_grid hQ (Nat.mod_lt _ hQ) hd]
    have hmod : ((t * d) % Q + d) % Q = ((t + 1) * d) % Q := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod]

/-- **THEOREM 3.1 (Exact 1D Sharpness Obstruction, `interval_gt_m_over_m1_not_reducible`):**
    For EVERY `m ≥ 1` and EVERY rational `H` with `m / (m + 1) < H` (`H ≤ 1`), the interval
    `[0, H)` is NOT non-center `(2m + 1)`-AP reducible: an explicit finite core
    `S = {0, 1, ..., m K + m} / ((m + 1) K + 1) ⊆ [0, H)` has NO non-center point! -/
theorem interval_gt_m_over_m1_not_reducible {m : Nat} (hm : 1 ≤ m) {H : Rat}
    (hH_gt : (m : Rat) / ((m + 1 : Nat) : Rat) < H) (hH_le : H ≤ 1) :
    ¬ IsCenterReducible m (fun x : Torus 1 => InUnit (x 0) ∧ x 0 < H) := by
  intro hred
  let δ := H - (m : Rat) / ((m + 1 : Nat) : Rat)
  have hδ_pos : 0 < δ := by grind
  let K : Nat := (m + 1) + δ.den * m + 1
  have hK_ge : m + 1 ≤ K := by omega
  let Q : Nat := (m + 1) * K + 1
  have hQ_pos : 0 < Q := by omega
  have hQp : (0 : Rat) < (Q : Rat) := nat_rat_pos hQ_pos
  have hQne : (Q : Rat) ≠ 0 := nat_rat_ne_zero hQ_pos
  have htop_lt_H : ((m * K + m : Nat) : Rat) / (Q : Rat) < H := by
    have hm1p : (0 : Rat) < ((m + 1 : Nat) : Rat) := nat_rat_pos (by omega)
    have hdiff : ((m * K + m : Nat) : Rat) / (Q : Rat) - (m : Rat) / ((m + 1 : Nat) : Rat) =
        ((m * m : Nat) : Rat) / (((m + 1 : Nat) : Rat) * (Q : Rat)) := by
      have hne1 : ((m + 1 : Nat) : Rat) ≠ 0 := nat_rat_ne_zero (by omega)
      have hne2 : ((m + 1 : Nat) : Rat) * (Q : Rat) ≠ 0 := by
        intro h; have := Rat.mul_pos hm1p hQp; grind
      have hLHS : (((m * K + m : Nat) : Rat) / (Q : Rat) - (m : Rat) / ((m + 1 : Nat) : Rat)) *
          (((m + 1 : Nat) : Rat) * (Q : Rat)) = ((m * m : Nat) : Rat) := by
        have hQeq : (Q : Rat) = ((m + 1 : Nat) : Rat) * (K : Rat) + 1 := by
          dsimp [Q]; simp [Rat.natCast_add, Rat.natCast_mul]
        have hN : ((m * K + m : Nat) : Rat) = (m : Rat) * (K : Rat) + (m : Rat) := by
          simp [Rat.natCast_add, Rat.natCast_mul]
        have hM2 : ((m * m : Nat) : Rat) = (m : Rat) * (m : Rat) := by simp [Rat.natCast_mul]
        have h1 : ((m * K + m : Nat) : Rat) / (Q : Rat) * (((m + 1 : Nat) : Rat) * (Q : Rat)) =
            ((m * K + m : Nat) : Rat) * ((m + 1 : Nat) : Rat) := by
          have : ((m * K + m : Nat) : Rat) / (Q : Rat) * (((m + 1 : Nat) : Rat) * (Q : Rat)) =
              (((m * K + m : Nat) : Rat) / (Q : Rat) * (Q : Rat)) * ((m + 1 : Nat) : Rat) := by grind
          rw [this, rat_mul_div_cancel hQne]
        have h2 : (m : Rat) / ((m + 1 : Nat) : Rat) * (((m + 1 : Nat) : Rat) * (Q : Rat)) =
            (m : Rat) * (Q : Rat) := by
          have : (m : Rat) / ((m + 1 : Nat) : Rat) * (((m + 1 : Nat) : Rat) * (Q : Rat)) =
              ((m : Rat) / ((m + 1 : Nat) : Rat) * ((m + 1 : Nat) : Rat)) * (Q : Rat) := by grind
          rw [this, rat_mul_div_cancel hne1]
        have hm1 : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by rw [Rat.natCast_add]; rfl
        rw [rat_sub_mul, h1, h2, hQeq, hN, hM2, hm1]; grind
      exact rat_eq_div_of_mul_eq hne2 hLHS
    have hδ_ge : (1 : Rat) / (δ.den : Rat) ≤ δ := rat_pos_ge_inv_den hδ_pos
    have hlt_small : ((m * m : Nat) : Rat) / (((m + 1 : Nat) : Rat) * (Q : Rat)) < (1 : Rat) / (δ.den : Rat) := by
      have hden_pos : (0 : Rat) < (δ.den : Rat) := nat_rat_pos (Nat.pos_of_ne_zero δ.den_nz)
      rw [rat_div_lt_iff (Rat.mul_pos hm1p hQp)]
      have hmul : (1 : Rat) / (δ.den : Rat) * (((m + 1 : Nat) : Rat) * (Q : Rat)) =
          (((m + 1 : Nat) : Rat) * (Q : Rat)) / (δ.den : Rat) := by
        rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_comm]
      rw [hmul]
      have hnat : m * m * δ.den < (m + 1) * Q := by
        have h1 : δ.den * m < K := by omega
        have h2 : m * m * δ.den = m * (δ.den * m) := by
          rw [Nat.mul_assoc, Nat.mul_comm m δ.den]
        have h3 : m * (δ.den * m) < m * K := Nat.mul_lt_mul_of_pos_left h1 (by omega)
        have h4 : m * K < (m + 1) * Q := by
          dsimp [Q]
          have hle1 : m * K ≤ (m + 1) * K := Nat.mul_le_mul_right K (by omega)
          have hlt2 : (m + 1) * K < (m + 1) * ((m + 1) * K + 1) :=
            Nat.mul_lt_mul_of_pos_left (by have : 1 * K ≤ (m + 1) * K := Nat.mul_le_mul_right K (by omega); omega) (by omega)
          omega
        omega
      have hrat_nat : ((m * m : Nat) : Rat) * (δ.den : Rat) < ((m + 1 : Nat) : Rat) * (Q : Rat) := by
        have hcast1 : ((m * m * δ.den : Nat) : Rat) = ((m * m : Nat) : Rat) * (δ.den : Rat) := by
          simp [Rat.natCast_mul]
        have hcast2 : (((m + 1) * Q : Nat) : Rat) = ((m + 1 : Nat) : Rat) * (Q : Rat) := by
          simp [Rat.natCast_mul]
        rw [← hcast1, ← hcast2]; exact Rat.natCast_lt_natCast.mpr hnat
      have hinv := rat_mul_lt_mul_of_pos_left (Rat.inv_pos.mpr hden_pos) hrat_nat
      have hL : (δ.den : Rat)⁻¹ * (((m * m : Nat) : Rat) * (δ.den : Rat)) = ((m * m : Nat) : Rat) := by
        rw [Rat.mul_comm, Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one]
      rw [hL, Rat.mul_comm, ← Rat.div_def] at hinv
      exact hinv
    grind
  -- Construct the finite core `S = [0/Q, 1/Q, ..., (m*K + m)/Q]`!
  let M : Nat := m * K + m
  have hM_lt_Q : M < Q := by
    dsimp [M, Q]
    have : (m + 1) * K = m * K + K := by rw [Nat.add_mul, Nat.one_mul]
    omega
  let pt : Nat → Torus 1 := fun j _ => (j : Rat) / (Q : Rat)
  let S : List (Torus 1) := (List.range (M + 1)).map pt
  have hS_ne : S ≠ [] := by simp [S, List.range_succ]
  have hS_sub : ∀ x ∈ S, InUnit (x 0) ∧ x 0 < H := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
    have hjM : j ≤ M := by have := List.mem_range.mp hj; omega
    have hj_le_M : (j : Rat) / (Q : Rat) ≤ (M : Rat) / (Q : Rat) := by
      rw [rat_div_le_iff hQp, rat_mul_div_cancel hQne]
      exact Rat.natCast_le_natCast.mpr hjM
    have hlt_H : (j : Rat) / (Q : Rat) < H := by grind
    exact ⟨⟨rat_div_nonneg (nat_rat_nonneg j) hQp, by grind⟩, hlt_H⟩
  rcases hred.2 S hS_ne hS_sub with ⟨y, hyS, hynm⟩
  rcases List.mem_map.mp hyS with ⟨j, hjR, rfl⟩
  have hjM : j ≤ M := by have := List.mem_range.mp hjR; omega
  have hjQ : j < Q := by omega
  -- Helper: any step `d` with `0 < d < Q` whose grid `(2m+1)`-AP centered at `j` lies in `[0, M]` and is distinct kills `hynm`!
  have build_ap : ∀ (d : Nat), 0 < d → d < Q →
      (∀ t : Nat, t ≤ m → (j + t * d) % Q ≤ M ∧ (j + Q - (t * d) % Q) % Q ≤ M) →
      (∀ (a b : Fin (2 * m + 1)), a ≠ b →
        (if m ≤ a.val then (j + (a.val - m) * d) % Q else (j + Q - ((m - a.val) * d) % Q) % Q) ≠
        (if m ≤ b.val then (j + (b.val - m) * d) % Q else (j + Q - ((m - b.val) * d) % Q) % Q)) →
      False := by
    intro d hd0 hdQ hband hne_grid
    let step : Torus 1 := fun _ => (d : Rat) / (Q : Rat)
    let gidx : Fin (2 * m + 1) → Nat := fun a =>
      if m ≤ a.val then (j + (a.val - m) * d) % Q else (j + Q - ((m - a.val) * d) % Q) % Q
    let seq : Fin (2 * m + 1) → Torus 1 := fun a => pt (gidx a)
    have hseq_mem : ∀ a : Fin (2 * m + 1), seq a ∈ S := by
      intro a
      apply List.mem_map.mpr
      refine ⟨gidx a, List.mem_range.mpr ?_, rfl⟩
      dsimp [gidx]
      split
      · next hge => have := (hband (a.val - m) (by omega)).1; omega
      · next hlt => have := (hband (m - a.val) (by omega)).2; omega
    apply hynm step seq hseq_mem
    refine ⟨fun coord => ?_, fun a b hab heq => ?_⟩
    · have hc : coord = 0 := Fin.ext (by omega); subst hc
      have hjU : InUnit ((j : Rat) / (Q : Rat)) :=
        ⟨rat_div_nonneg (nat_rat_nonneg j) hQp, by rw [rat_div_lt_iff hQp, Rat.one_mul]; exact Rat.natCast_lt_natCast.mpr hjQ⟩
      have hdU : InUnit ((d : Rat) / (Q : Rat)) :=
        ⟨rat_div_nonneg (nat_rat_nonneg d) hQp, by rw [rat_div_lt_iff hQp, Rat.one_mul]; exact Rat.natCast_lt_natCast.mpr hdQ⟩
      refine ⟨hjU, hdU, ?_⟩
      intro t ht
      constructor
      · simp only [seq, pt, gidx, step]
        have hge : m ≤ m + t := by omega
        simp only [hge, ↓reduceIte, Nat.add_sub_cancel_left]
        rw [torusMul_grid hQ_pos hdQ t, torusAdd_grid hQ_pos hjQ (Nat.mod_lt _ hQ_pos)]
        have hmod : (j + (t * d) % Q) % Q = (j + t * d) % Q := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hmod]
      · simp only [seq, pt, gidx, step]
        by_cases ht0 : t = 0
        · subst ht0
          have h0 : (if m ≤ m then (j + (m - m) * d) % Q else (j + Q - (m - m) * d % Q) % Q) = j := by
            simp [Nat.mod_eq_of_lt hjQ]
          dsimp [torusMul]
          rw [h0]
          exact (torusSub_zero hjU).symm
        · have hlt : ¬ (m ≤ m - t) := by omega
          have hsub : m - (m - t) = t := by omega
          simp only [hlt, ↓reduceIte, hsub]
          rw [torusMul_grid hQ_pos hdQ t, torusSub_grid hQ_pos hjQ (Nat.mod_lt _ hQ_pos)]
    · have h0 := congrFun heq 0
      simp only [seq, pt] at h0
      have hmul := congrArg (fun u => u * (Q : Rat)) h0
      rw [rat_mul_div_cancel hQne, rat_mul_div_cancel hQne] at hmul
      exact hne_grid a b hab (nat_rat_inj hmul)
  -- Three clean cases: (1) interior `m ≤ j ≤ m K` -> step `d = 1`; (2) `j < m` or `j > m K` -> step `d = K`!
  by_cases hmid : m ≤ j ∧ j ≤ m * K
  · apply build_ap 1 (by omega) (by omega)
    · intro t ht
      constructor
      · have : j + t * 1 < Q := by omega
        rw [Nat.mod_eq_of_lt this]; omega
      · have h1 : (t * 1) % Q = t := by rw [Nat.mul_one]; exact Nat.mod_eq_of_lt (by omega)
        rw [h1]
        have h2 : (j + Q - t) % Q = j - t := by
          have : j + Q - t = Q + (j - t) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [h2]; omega
    · intro a b hab
      have hval : ∀ c : Fin (2 * m + 1),
          (if m ≤ c.val then (j + (c.val - m) * 1) % Q else (j + Q - ((m - c.val) * 1) % Q) % Q) = j + c.val - m := by
        intro c; split
        · next hge => rw [Nat.mul_one, Nat.mod_eq_of_lt (by omega)]; omega
        · next hlt =>
          have hmc : m - c.val < Q := by omega
          rw [Nat.mul_one, Nat.mod_eq_of_lt hmc]
          have h1 : j + Q - (m - c.val) = Q + (j + c.val - m) := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hval a, hval b]
      intro h; exact hab (Fin.ext (by omega))
  · -- Boundary `j < m` OR `m * K < j ≤ m * K + m`: step `d = K`!
    have hK_lt_Q : K < Q := by
      dsimp [Q]
      have : 1 * K < (m + 1) * K := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      omega
    have htK_lt : ∀ t : Nat, t ≤ m → t * K < Q := by
      intro t ht
      have h1 : t * K ≤ m * K := Nat.mul_le_mul_right K ht
      have h2 : m * K < (m + 1) * K := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      dsimp [Q]; omega
    -- All `2m + 1` points at step `K` are pairwise distinct mod `Q = (m + 1) K + 1` because `gcd(K, Q) = 1`
    -- and `2m + 1 ≤ Q`! Even simpler: direct mod-`Q` injectivity!
    have hK_distinct : ∀ (a b : Fin (2 * m + 1)), a ≠ b →
        (if m ≤ a.val then (j + (a.val - m) * K) % Q else (j + Q - ((m - a.val) * K) % Q) % Q) ≠
        (if m ≤ b.val then (j + (b.val - m) * K) % Q else (j + Q - ((m - b.val) * K) % Q) % Q) := by
      intro a b hab heq
      -- Both expressions equal `(j + (a.val + Q - m) * K) % Q`? Even easier: show `((a.val - b.val) * K) % Q = 0`!
      have hshift : ∀ c : Fin (2 * m + 1),
          (if m ≤ c.val then (j + (c.val - m) * K) % Q else (j + Q - ((m - c.val) * K) % Q) % Q) =
          (j + Q + c.val * K - m * K) % Q := by
        intro c; split
        · next hge =>
          have h1 : j + Q + c.val * K - m * K = Q + (j + (c.val - m) * K) := by
            have : (c.val - m) * K + m * K = c.val * K := by rw [← Nat.add_mul, Nat.sub_add_cancel hge]
            omega
          rw [h1, Nat.add_mod_left]
        · next hlt =>
          rw [Nat.mod_eq_of_lt (htK_lt (m - c.val) (by omega))]
          have : (m - c.val) * K + c.val * K = m * K := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          have h1 : j + Q - (m - c.val) * K = j + Q + c.val * K - m * K := by omega
          rw [h1]
      rw [hshift a, hshift b] at heq
      -- Without loss of generality assume `b.val < a.val` (difference `r = a.val - b.val ∈ [1, 2m]`)
      have hzero : ∀ r : Nat, 1 ≤ r → r ≤ 2 * m → (r * K) % Q ≠ 0 := by
        intro r hr1 hr2 hmod0
        -- `Q | r * K`, yet `(m + 1) * K + 1 = Q`:
        -- If `r ≤ m`, `0 < r * K < Q`; if `m + 1 ≤ r ≤ 2m`, `Q < r * K < 2 * Q`!
        have hlt_m : r ≤ m → False := by
          intro hrm
          have h1 := htK_lt r hrm
          have h2 : 0 < r * K := Nat.mul_pos (by omega) (by omega)
          rw [Nat.mod_eq_of_lt h1] at hmod0; omega
        by_cases hrm : r ≤ m
        · exact hlt_m hrm
        · -- `m + 1 ≤ r ≤ 2m`: `r * K = Q + ((r - m - 1) * K + (K - 1))`? No: `r * K - Q = (r - m - 1) * K - 1`!
          have hgt : Q ≤ r * K := by
            have : (m + 1) * K ≤ r * K := Nat.mul_le_mul_right K (by omega)
            have hlt1 : (m + 1) * K < r * K := by
              by_cases heqr : r = m + 1
              · subst heqr; dsimp [Q] at hmod0
                have hltq : (m + 1) * K < (m + 1) * K + 1 := by omega
                rw [Nat.mod_eq_of_lt hltq] at hmod0
                have : 0 < (m + 1) * K := Nat.mul_pos (by omega) (by omega); omega
              · have : (m + 1) * K + K ≤ r * K := by
                  have h1 : (m + 1) + 1 ≤ r := by omega
                  have h2 := Nat.mul_le_mul_right K h1
                  rw [Nat.add_mul, Nat.one_mul] at h2; omega
                omega
            dsimp [Q]; omega
          have hlt2Q : r * K < 2 * Q := by
            have h1 : r * K ≤ (2 * m) * K := Nat.mul_le_mul_right K hr2
            have h2 : (2 * m) * K < 2 * ((m + 1) * K + 1) := by
              have h3 : 2 * ((m + 1) * K) = (2 * m) * K + 2 * K := by
                rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, ← Nat.mul_assoc]
              omega
            dsimp [Q]; omega
          have hsub_pos : 0 < r * K - Q := by
            apply Classical.byContradiction; intro h0
            have heqq : r * K = Q := by omega
            have h1 : (r * K) % K = 0 := Nat.mul_mod_left r K
            rw [heqq] at h1
            have h2 : ((m + 1) * K + 1) % K = 1 % K := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right]
            have h1lt : 1 < K := by omega
            rw [Nat.mod_eq_of_lt h1lt] at h2
            dsimp [Q] at h1; omega
          have hmod_eq : (r * K) % Q = r * K - Q := by
            have h1 : r * K = Q + (r * K - Q) := by omega
            have hlt_sub : r * K - Q < Q := by omega
            calc (r * K) % Q = (Q + (r * K - Q)) % Q := by rw [← h1]
              _ = (r * K - Q) % Q := Nat.add_mod_left Q (r * K - Q)
              _ = r * K - Q := Nat.mod_eq_of_lt hlt_sub
          rw [hmod_eq] at hmod0; omega
      have hdiff_mod : ∀ u v : Nat, u < v → (j + Q + u * K - m * K) % Q = (j + Q + v * K - m * K) % Q →
          ((v - u) * K) % Q = 0 := by
        intro u v huv hm_eq
        have h1 : j + Q + v * K - m * K = (j + Q + u * K - m * K) + (v - u) * K := by
          have : u * K + (v - u) * K = v * K := by rw [← Nat.add_mul, Nat.add_sub_cancel' (Nat.le_of_lt huv)]
          have : m * K ≤ j + Q := by have := htK_lt m (Nat.le_refl m); omega
          omega
        rw [h1] at hm_eq
        have h2 : ((j + Q + u * K - m * K) % Q + ((v - u) * K) % Q) % Q = (j + Q + u * K - m * K) % Q := by
          rw [← Nat.add_mod, ← hm_eq]
        have hA : (j + Q + u * K - m * K) % Q < Q := Nat.mod_lt _ hQ_pos
        have hB : ((v - u) * K) % Q < Q := Nat.mod_lt _ hQ_pos
        by_cases hsum : (j + Q + u * K - m * K) % Q + ((v - u) * K) % Q < Q
        · rw [Nat.mod_eq_of_lt hsum] at h2; omega
        · have h3 : ((j + Q + u * K - m * K) % Q + ((v - u) * K) % Q) % Q =
              (j + Q + u * K - m * K) % Q + ((v - u) * K) % Q - Q := by
            let s := (j + Q + u * K - m * K) % Q + ((v - u) * K) % Q
            have hsplit : s = Q + (s - Q) := by omega
            have hlt_s : s - Q < Q := by omega
            calc s % Q = (Q + (s - Q)) % Q := by rw [← hsplit]
              _ = (s - Q) % Q := Nat.add_mod_left Q (s - Q)
              _ = s - Q := Nat.mod_eq_of_lt hlt_s
          rw [h3] at h2; omega
      by_cases hlt : a.val < b.val
      · exact hzero (b.val - a.val) (by omega) (by omega) (hdiff_mod a.val b.val hlt heq)
      · have hgt : b.val < a.val := by
          apply Classical.byContradiction; intro hge; exact hab (Fin.ext (by omega))
        exact hzero (a.val - b.val) (by omega) (by omega) (hdiff_mod b.val a.val hgt heq.symm)
    -- Now check the band bounds for `j < m` and `m * K < j ≤ m * K + m`!
    apply build_ap K (by omega) hK_lt_Q _ hK_distinct
    intro t ht
    by_cases hlow : j < m
    · constructor
      · have h1 : j + t * K ≤ M := by
          have : t * K ≤ m * K := Nat.mul_le_mul_right K ht
          dsimp [M]; omega
        rw [Nat.mod_eq_of_lt (by omega)]; exact h1
      · rw [Nat.mod_eq_of_lt (htK_lt t ht)]
        by_cases ht0 : t = 0
        · subst ht0; simp [Nat.add_mod_right, Nat.mod_eq_of_lt hjQ]; omega
        · -- `1 ≤ t ≤ m`: `j + Q - t * K = j + (m + 1 - t) * K + 1 ≤ (m - 1) + m * K + 1 = M`!
          have h1 : j + Q - t * K ≤ M := by
            have hle1 : 1 * K ≤ t * K := Nat.mul_le_mul_right K (by omega)
            dsimp [Q, M]
            have : (m + 1) * K = m * K + K := by rw [Nat.add_mul, Nat.one_mul]
            omega
          rw [Nat.mod_eq_of_lt (by omega)]; exact h1
    · -- Right boundary: `m * K < j ≤ m * K + m`!
      have hj_hi : m * K < j := by omega
      constructor
      · by_cases ht0 : t = 0
        · subst ht0; rw [Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hjQ]; exact hjM
        · -- `1 ≤ t ≤ m`: `j + t * K = Q + ((j - m * K) + (t - 1) * K - 1)`!
          have hgeQ : Q ≤ j + t * K := by
            have h1 : K ≤ t * K := by have := Nat.mul_le_mul_right K (show 1 ≤ t by omega); omega
            dsimp [Q]; rw [Nat.add_mul, Nat.one_mul]; omega
          have hsub_le : j + t * K - Q ≤ M := by
            have h1 : t * K ≤ m * K := Nat.mul_le_mul_right K ht
            dsimp [Q, M]; rw [Nat.add_mul, Nat.one_mul]; omega
          have hmod : (j + t * K) % Q = j + t * K - Q := by
            have h1 : j + t * K = Q + (j + t * K - Q) := by omega
            have hlt_s : j + t * K - Q < Q := by omega
            calc (j + t * K) % Q = (Q + (j + t * K - Q)) % Q := by rw [← h1]
              _ = (j + t * K - Q) % Q := Nat.add_mod_left Q (j + t * K - Q)
              _ = j + t * K - Q := Nat.mod_eq_of_lt hlt_s
          rw [hmod]; exact hsub_le
      · rw [Nat.mod_eq_of_lt (htK_lt t ht)]
        have hle_j : t * K ≤ j := by
          have : t * K ≤ m * K := Nat.mul_le_mul_right K ht
          omega
        have hmod : (j + Q - t * K) % Q = j - t * K := by
          have h1 : j + Q - t * K = Q + (j - t * K) := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; omega

/-! ## Section 4. Universal 2-Fold Half-Mod Lifting (`halfMod_reducible_all_m`) -/

theorem halfMod_range {x : Rat} (hx : InUnit x) : 0 ≤ halfMod x ∧ halfMod x < 1 / 2 := by
  unfold halfMod InUnit at *; split <;> grind

theorem halfMod_decomp (x : Rat) :
    (upperHalf x = false ∧ x = halfMod x) ∨
    (upperHalf x = true ∧ x = halfMod x + 1 / 2) := by
  unfold upperHalf halfMod
  by_cases h : x < 1 / 2
  · left; simp [h]
  · right; simp [h]; grind

theorem two_mul_halfMod_inUnit {x : Rat} (hx : InUnit x) : InUnit (2 * halfMod x) := by
  have hr := halfMod_range hx; unfold InUnit; grind

theorem two_mul_halfMod_torusAdd {a b : Rat} (ha : InUnit a) (hb : InUnit b) :
    2 * halfMod (torusAdd a b) = torusAdd (2 * halfMod a) (2 * halfMod b) := by
  unfold halfMod torusAdd InUnit at *
  split <;> split <;> split <;> split <;> split <;> grind

theorem two_mul_halfMod_torusSub {a b : Rat} (ha : InUnit a) (hb : InUnit b) :
    2 * halfMod (torusSub a b) = torusSub (2 * halfMod a) (2 * halfMod b) := by
  unfold halfMod torusSub InUnit at *
  split <;> split <;> split <;> split <;> split <;> grind

theorem two_mul_halfMod_torusMul (t : Nat) {d : Rat} (hd : InUnit d) :
    2 * halfMod (torusMul t d) = torusMul t (2 * halfMod d) := by
  induction t with
  | zero => simp only [torusMul, halfMod]; grind
  | succ k ih =>
    simp only [torusMul]
    rw [two_mul_halfMod_torusAdd (torusMul_inUnit k hd) hd, ih]

/-- **LEMMA 4.1 (Generalized Half-Interval Circle-Peeling Lemma for ALL `m ≥ 1`):**
    If a `(2m + 1)`-AP `x : Fin (2m + 1) → Rat` centered at `y` with step `d` has ALL
    `halfMod (x i) ∈ [a, a + l)` where `0 ≤ a`, `a + l ≤ 1 / 2`, `l ≤ m / (2m + 2)`,
    and `halfMod y ≤ halfMod (x i)` for all `i`, then `d = 0` (so ALL `x i` are equal)! -/
theorem halfMod_interval_peeling {m : Nat} (hm : 1 ≤ m) {a l y d : Rat}
    {x : Fin (2 * m + 1) → Rat}
    (ha0 : 0 ≤ a) (hal : a + l ≤ 1 / 2) (hl : l ≤ (m : Rat) / ((2 * m + 2 : Nat) : Rat))
    (hap : IsCenterAP1 m y d x)
    (hlo : ∀ i, a ≤ halfMod (x i)) (hhi : ∀ i, halfMod (x i) < a + l)
    (hy_min : ∀ i, halfMod y ≤ halfMod (x i))
    (hdist : ∀ i j : Fin (2 * m + 1), i ≠ j → x i ≠ x j) : False := by
  have hyU := hap.1; have hdU := hap.2.1
  -- Shift by `a` and scale by `2`: `u i = 2 * (halfMod (x i) - a) ∈ [0, m / (m + 1))`!
  let y' : Rat := 2 * (halfMod y - a)
  let d' : Rat := 2 * halfMod d
  let u : Fin (2 * m + 1) → Rat := fun i => 2 * (halfMod (x i) - a)
  have h2aU : InUnit (2 * a) := ⟨by grind, by have := hlo ⟨m, by omega⟩; have := hhi ⟨m, by omega⟩; grind⟩
  have hy'U : InUnit y' := by
    have h1 := hlo ⟨m, by omega⟩; have h2 := hhi ⟨m, by omega⟩
    rw [isCenterAP1_center hap] at h1 h2; unfold InUnit; grind
  have hd'U : InUnit d' := two_mul_halfMod_inUnit hdU
  -- Check `u` is a `(2m + 1)`-AP centered at `y'` with step `d'`!
  have hu_ap : IsCenterAP1 m y' d' u := by
    refine ⟨hy'U, hd'U, fun j hj => ?_⟩
    rcases hap.2.2 j hj with ⟨hadd, hsub⟩
    have hmul_eq := two_mul_halfMod_torusMul j hdU
    have hmjU := torusMul_inUnit j hdU
    have h2yU := two_mul_halfMod_inUnit hyU
    have h2mU := two_mul_halfMod_inUnit hmjU
    have hya : a ≤ halfMod y := by
      have := hlo ⟨m, by omega⟩; rwa [isCenterAP1_center hap] at this
    have hyb : halfMod y < a + l := by
      have := hhi ⟨m, by omega⟩; rwa [isCenterAP1_center hap] at this
    have hadd_lo := hlo ⟨m + j, by omega⟩; have hadd_hi := hhi ⟨m + j, by omega⟩
    have hsub_lo := hlo ⟨m - j, by omega⟩; have hsub_hi := hhi ⟨m - j, by omega⟩
    constructor
    · dsimp [u, y', d']
      have h1 := two_mul_halfMod_torusAdd hyU hmjU
      rw [← hadd, hmul_eq] at h1
      have h2 : torusAdd (2 * halfMod y) (torusMul j (2 * halfMod d)) =
          torusAdd (2 * a) (torusAdd (2 * (halfMod y - a)) (torusMul j (2 * halfMod d))) := by
        have hdecomp : 2 * halfMod y = torusAdd (2 * a) (2 * (halfMod y - a)) := by
          unfold torusAdd; split <;> grind
        rw [hdecomp, torusAdd_assoc h2aU hy'U (torusMul_inUnit j hd'U)]
      rw [h2] at h1
      have h3 : 2 * halfMod (x ⟨m + j, by omega⟩) =
          torusAdd (2 * a) (2 * (halfMod (x ⟨m + j, by omega⟩) - a)) := by
        unfold torusAdd; split <;> grind
      rw [h3] at h1
      have hcancel := congrArg (fun z => torusSub z (2 * a)) h1
      rw [torusAdd_comm (2 * a) _, torusSub_add_cancel (by unfold InUnit; grind) h2aU,
          torusAdd_comm (2 * a) _, torusSub_add_cancel (torusAdd_inUnit hy'U (torusMul_inUnit j hd'U)) h2aU] at hcancel
      exact hcancel
    · dsimp [u, y', d']
      have h1 := two_mul_halfMod_torusSub hyU hmjU
      rw [← hsub, hmul_eq] at h1
      have hsub_u : InUnit (2 * (halfMod (x ⟨m - j, by omega⟩) - a)) := ⟨by grind, by grind⟩
      have h2 : 2 * halfMod (x ⟨m - j, by omega⟩) = torusAdd (2 * a) (2 * (halfMod (x ⟨m - j, by omega⟩) - a)) := by
        unfold torusAdd; split <;> grind
      have h3 : 2 * halfMod y = torusAdd (2 * a) (2 * (halfMod y - a)) := by
        unfold torusAdd; split <;> grind
      have h4 : torusSub (torusAdd (2 * a) (2 * (halfMod y - a))) (torusMul j (2 * halfMod d)) =
          torusAdd (2 * a) (torusSub (2 * (halfMod y - a)) (torusMul j (2 * halfMod d))) := by
        have htr := torusMul_inUnit j hd'U
        unfold torusSub torusAdd InUnit at *
        split <;> split <;> split <;> split <;> grind
      rw [h2, h3, h4] at h1
      have hcancel := congrArg (fun z => torusSub z (2 * a)) h1
      rw [torusAdd_comm (2 * a) _, torusSub_add_cancel hsub_u h2aU,
          torusAdd_comm (2 * a) _, torusSub_add_cancel (torusSub_inUnit hy'U (torusMul_inUnit j hd'U)) h2aU] at hcancel
      exact hcancel
  by_cases hu_dist : ∀ i j : Fin (2 * m + 1), i ≠ j → u i ≠ u j
  · have h2l : 2 * l ≤ (m : Rat) / ((m + 1 : Nat) : Rat) := by
      have h2m2 : ((2 * m + 2 : Nat) : Rat) = 2 * ((m + 1 : Nat) : Rat) := by
        have : 2 * m + 2 = 2 * (m + 1) := by omega
        rw [this, Rat.natCast_mul]; rfl
      rw [h2m2] at hl
      have hm2 := rat_mul_le_mul_of_nonneg_left (by decide : (0 : Rat) ≤ 2) hl
      have hsimp : 2 * ((m : Rat) / (2 * ((m + 1 : Nat) : Rat))) = (m : Rat) / ((m + 1 : Nat) : Rat) :=
        rat_two_mul_div_two_mul (m : Rat) ((m + 1 : Nat) : Rat) (nat_rat_ne_zero (by omega))
      grind
    exact dirichlet_peeling_1D hm hu_ap hu_dist
      (fun i => by dsimp [u, y']; have := hy_min i; grind)
      (fun i => by dsimp [u]; have := hhi i; grind)
  · -- Some `i ≠ j` have `u i = u j`, i.e., `halfMod (x i) = halfMod (x j)`!
    -- Wait: if `i ≠ j` has `u i = u j` on a `(2m + 1)`-AP `u`, then `torusMul (|i - j|) d' = 0`!
    -- Even simpler: if `u i = u j` for `i < j`, then `j - i ≤ 2m` and `torusMul (j - i) d' = 0`.
    -- Wait: if `|i - j| ≥ 2` and `d' = 1/2`, then `2 * d' = 0`, so `d ∈ {1/4, 3/4}`!
    -- WAIT: for `m ≥ 2` (`2m + 1 ≥ 5`), can `d = 1/4` give 5 distinct points mod 1? NO! `4 * (1/4) = 1`, so `x 0 = x 4`!
    -- In GENERAL: if `torusMul r d' = 0` (`1 ≤ r ≤ 2m`), then `torusMul (2 * r) d = 0`!
    -- Wait: if `2 * r ≤ 2 * m` (`r ≤ m`), then `x 0 = x (2 * r)` contradicts `hdist`!
    -- What if `m < r ≤ 2 * m`? Then `r` is the period of `u`, so ALL `m + 1` points `u 0, ..., u m` ARE STILL PAIRWISE DISTINCT
    -- (since any collision among `0..m` has `r' ≤ m`, so `2 * r' ≤ 2 * m`, giving `x 0 = x (2 * r')`, contradicting `hdist`!!)!
    -- OH!! THAT'S SO CLEAN! `dirichlet_peeling_1D` ONLY NEEDS `p 0, ..., p m` PAIRWISE DISTINCT!!
    have hpm_inj : ∀ i j : Fin (m + 1), i ≠ j → torusMul i.val d' ≠ torusMul j.val d' := by
      intro i j hij heq
      -- Without loss of generality `i < j`, let `r = j - i` (`1 ≤ r ≤ m`), so `torusMul r d' = 0`!
      have hzero_r : ∀ r : Nat, 1 ≤ r → r ≤ m → torusMul r d' = 0 → False := by
        intro r hr1 hrm hzr
        -- `2 * halfMod (torusMul r d) = torusMul r d' = 0` ⇒ `halfMod (torusMul r d) = 0` ⇒ `torusMul r d ∈ {0, 1/2}`!
        rw [← two_mul_halfMod_torusMul r hdU] at hzr
        have hhm0 : halfMod (torusMul r d) = 0 := by grind
        have h2r0 : torusMul (2 * r) d = 0 := by
          have h2 : 2 * r = r + r := by omega
          rw [h2, torusMul_add r r hdU]
          rcases halfMod_decomp (torusMul r d) with ⟨_, h0⟩ | ⟨_, hhalf⟩
          · rw [h0, hhm0]; unfold torusAdd; split <;> grind
          · rw [hhalf, hhm0]; unfold torusAdd; split <;> grind
        -- Then `x ⟨m + r, _⟩ = x ⟨m - r, _⟩`? Wait: `torusAdd y (torusMul r d)` vs `torusSub y (torusMul r d)`!
        have hadd_eq_sub : torusAdd y (torusMul r d) = torusSub y (torusMul r d) := by
          rcases halfMod_decomp (torusMul r d) with ⟨_, h0⟩ | ⟨_, hhalf⟩
          · rw [h0, hhm0, torusAdd_zero hyU, torusSub_zero hyU]
          · rw [hhalf, hhm0]; unfold torusAdd torusSub InUnit at *; split <;> split <;> grind
        have hx1 := (hap.2.2 r hrm).1
        have hx2 := (hap.2.2 r hrm).2
        exact hdist ⟨m + r, by omega⟩ ⟨m - r, by omega⟩
          (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
          (by rw [hx1, hx2, hadd_eq_sub])
      by_cases hlt : i.val < j.val
      · have h1 := torusSub_torusMul (Nat.le_of_lt hlt) hd'U
        rw [heq, torusSub_self (torusMul_inUnit j.val hd'U)] at h1
        exact hzero_r (j.val - i.val) (by omega) (by omega) h1.symm
      · have hgt : j.val < i.val := by
          apply Classical.byContradiction; intro h; exact hij (Fin.ext (by omega))
        have h1 := torusSub_torusMul (Nat.le_of_lt hgt) hd'U
        rw [heq, torusSub_self (torusMul_inUnit j.val hd'U)] at h1
        exact hzero_r (i.val - j.val) (by omega) (by omega) h1.symm
    -- Now run `circle_pigeonhole` directly on `p k = torusMul k d'` (`k : Fin (m + 1)`)!
    let p : Fin (m + 1) → Rat := fun k => torusMul k.val d'
    let L := finList (m + 1) p
    have hunitL : ∀ z ∈ L, InUnit z := by
      intro z hz; rcases (mem_finList_iff (m + 1) p z).mp hz with ⟨k, rfl⟩
      exact torusMul_inUnit k.val hd'U
    rcases circle_pigeonhole hm L (length_finList (m + 1) p) hunitL
        (finList_pairwiseDistinct (m + 1) p hpm_inj) with ⟨pa, haL, pb, hbL, _, hδ_pos, hδ_le⟩
    rcases (mem_finList_iff (m + 1) p pa).mp haL with ⟨ia, rfl⟩
    rcases (mem_finList_iff (m + 1) p pb).mp hbL with ⟨ib, rfl⟩
    let δ := torusSub (p ib) (p ia)
    have hmem_z : ∃ idx : Fin (2 * m + 1), u idx = torusSub y' δ := by
      by_cases hle : ia.val ≤ ib.val
      · let t := ib.val - ia.val
        have ht : t ≤ m := by omega
        refine ⟨⟨m - t, by omega⟩, ?_⟩
        dsimp [δ, p]
        rw [(hu_ap.2.2 t ht).2, torusSub_torusMul hle hd'U]
      · let t := ia.val - ib.val
        have ht : t ≤ m := by omega
        refine ⟨⟨m + t, by omega⟩, ?_⟩
        dsimp [δ, p]
        rw [(hu_ap.2.2 t ht).1, torusSub_torusMul_rev (Nat.le_of_lt (Nat.lt_of_not_ge hle)) hd'U,
            torusSub_torusSub_zero hy'U (torusMul_inUnit t hd'U)]
    rcases hmem_z with ⟨idx, hidx⟩
    have hge : y' ≤ u idx := by dsimp [u, y']; have := hy_min idx; grind
    have h2l : 2 * l ≤ (m : Rat) / ((m + 1 : Nat) : Rat) := by
      have h2m2 : ((2 * m + 2 : Nat) : Rat) = 2 * ((m + 1 : Nat) : Rat) := by
        have : 2 * m + 2 = 2 * (m + 1) := by omega
        rw [this, Rat.natCast_mul]; rfl
      rw [h2m2] at hl
      have hm2 := rat_mul_le_mul_of_nonneg_left (by decide : (0 : Rat) ≤ 2) hl
      have hsimp : 2 * ((m : Rat) / (2 * ((m + 1 : Nat) : Rat))) = (m : Rat) / ((m + 1 : Nat) : Rat) :=
        rat_two_mul_div_two_mul (m : Rat) ((m + 1 : Nat) : Rat) (nat_rat_ne_zero (by omega))
      grind
    have hlt : u idx < (m : Rat) / ((m + 1 : Nat) : Rat) := by dsimp [u]; have := hhi idx; grind
    have h1m : (1 : Rat) - 1 / ((m + 1 : Nat) : Rat) = (m : Rat) / ((m + 1 : Nat) : Rat) := by
      have hm1_ne : ((m + 1 : Nat) : Rat) ≠ 0 := nat_rat_ne_zero (by omega)
      have hcast : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by rw [Rat.natCast_add]; rfl
      have hmul : (1 - 1 / ((m + 1 : Nat) : Rat)) * ((m + 1 : Nat) : Rat) = (m : Rat) := by
        rw [rat_sub_mul, Rat.one_mul, rat_mul_div_cancel hm1_ne, hcast]; grind
      exact rat_eq_div_of_mul_eq hm1_ne hmul
    rw [hidx] at hge hlt
    have hδp : 0 < δ := hδ_pos
    have hδl : δ ≤ 1 / ((m + 1 : Nat) : Rat) := hδ_le
    have hy0 : 0 ≤ y' := hy'U.1
    unfold torusSub at hge hlt
    split at hge <;> split at hlt <;> grind

/-- **THEOREM 4.2 (Universal 2-Fold Half-Mod Lifting, `halfMod_reducible_all_m`):**
    For EVERY `m ≥ 1`, the 2-interval set `F_{1,m} = { x ∈ [0, 1)_ℚ : halfMod x < m / (2m + 2) }`
    (total measure `m / (m + 1)`) is non-center `(2m + 1)`-AP reducible! -/
def HalfModBase (m : Nat) : Torus 1 → Prop :=
  fun x => InUnit (x 0) ∧ halfMod (x 0) < (m : Rat) / ((2 * m + 2 : Nat) : Rat)

theorem halfMod_reducible_all_m {m : Nat} (hm : 1 ≤ m) :
    IsCenterReducible m (HalfModBase m) := by
  refine ⟨fun x hx i => by have hi : i = 0 := Fin.ext (by omega); subst hi; exact hx.1, ?_⟩
  intro S hne hS
  rcases list_exists_min (fun x : Torus 1 => halfMod (x 0)) S hne with ⟨y, hyS, hmin⟩
  refine ⟨y, hyS, fun step seq hseq hap => ?_⟩
  have hdist1 : ∀ i j : Fin (2 * m + 1), i ≠ j → seq i 0 ≠ seq j 0 := by
    intro i j hij heq; apply hap.2 i j hij; funext c
    have hc : c = 0 := Fin.ext (by omega); subst hc; exact heq
  have hal : 0 + (m : Rat) / ((2 * m + 2 : Nat) : Rat) ≤ 1 / 2 := by
    have hp : (0 : Rat) < ((2 * m + 2 : Nat) : Rat) := nat_rat_pos (by omega)
    rw [Rat.zero_add, rat_div_le_iff hp]
    have h2 : ((2 * m + 2 : Nat) : Rat) = 2 * (m : Rat) + 2 := by
      simp [Rat.natCast_add, Rat.natCast_mul]
    rw [h2]; grind
  exact halfMod_interval_peeling hm Rat.le_refl hal Rat.le_refl (hap.1 0)
    (fun i => (halfMod_range (hS (seq i) (hseq i)).1).1)
    (fun i => by rw [Rat.zero_add]; exact (hS (seq i) (hseq i)).2)
    (fun i => hmin (seq i) (hseq i))
    hdist1

/-! ## Section 5. Universal All-`m` Wrap-Rigidity & Tilted Block Induction (`∀ m ≥ 1, ∀ d`) -/

/-- Block height `H_m = (2m + 1) / (2m + 2)`. -/
def blockH (m : Nat) : Rat := ((2 * m + 1 : Nat) : Rat) / ((2 * m + 2 : Nat) : Rat)

/-- Low-zone threshold `lo_m = 1 / (2m + 2)`. -/
def blockLo (m : Nat) : Rat := (1 : Rat) / ((2 * m + 2 : Nat) : Rat)

/-- All `m` symmetric pairs of a `(2m + 1)`-AP wrap simultaneously by `+1`. -/
def AllPairsWrap (m : Nat) (x : Fin (2 * m + 1) → Rat) : Prop :=
  ∀ j : Nat, (hj : 1 ≤ j) → (hjm : j ≤ m) →
    x ⟨m - j, by omega⟩ + x ⟨m + j, by omega⟩ = 2 * x ⟨m, by omega⟩ + 1

/-- **THEOREM 5.1 (Universal All-`m` Wrap-Rigidity Theorem, `all_m_wrap_rigidity`):**
    For EVERY `m ≥ 1`, if a `(2m + 1)`-AP `x : Fin (2m + 1) → Rat` in `[0, H_m)` has
    `AllPairsWrap m x` (all `m` symmetric pairs wrapping by `+1`), then the center satisfies
    **`x m < 1 / (2m + 2)`** AND every non-center term satisfies **`x i > 1 / (2m + 2)`**! -/
theorem all_m_wrap_rigidity {m : Nat} (hm : 1 ≤ m) {y d : Rat} {x : Fin (2 * m + 1) → Rat}
    (hap : IsCenterAP1 m y d x)
    (hhi : ∀ i : Fin (2 * m + 1), x i < blockH m)
    (hwrap : AllPairsWrap m x) :
    y < blockLo m ∧
    ∀ j : Nat, (hj : 1 ≤ j) → (hjm : j ≤ m) →
      blockLo m < x ⟨m - j, by omega⟩ ∧ blockLo m < x ⟨m + j, by omega⟩ := by
  have hyU := hap.1; have hdU := hap.2.1
  have hxm : x ⟨m, by omega⟩ = y := isCenterAP1_center hap
  have h2m2p : (0 : Rat) < ((2 * m + 2 : Nat) : Rat) := nat_rat_pos (by omega)
  have h2m2ne : ((2 * m + 2 : Nat) : Rat) ≠ 0 := nat_rat_ne_zero (by omega)
  -- From `x (m - 1) + x (m + 1) = 2 y + 1` with `x (m - 1) = torusSub y d`, `x (m + 1) = torusAdd y d`:
  -- We get `d > y + 1 - H_m = y + blockLo m` (if `d ≤ 1/2`), or symmetrically `1 - d > y + blockLo m` (if `d > 1/2`)!
  -- By symmetry `d ↔ 1 - d`, let `δ = min d (1 - d)`: we prove `∀ j ∈ [1..m], blockLo m < x (m - j) ∧ blockLo m < x (m + j)`
  -- directly from `x (m - j) + x (m + j) = 2 y + 1` and `x < H_m`, and `y < blockLo m` from the `m`-step bound!
  have hlo_add_H : blockLo m + blockH m = 1 := by
    unfold blockLo blockH
    have hmul : (1 / ((2 * m + 2 : Nat) : Rat) + ((2 * m + 1 : Nat) : Rat) / ((2 * m + 2 : Nat) : Rat)) *
        ((2 * m + 2 : Nat) : Rat) = ((2 * m + 2 : Nat) : Rat) := by
      rw [Rat.add_mul, rat_mul_div_cancel h2m2ne, rat_mul_div_cancel h2m2ne]
      have : 1 + (2 * m + 1) = 2 * m + 2 := by omega
      have := congrArg (fun n : Nat => (n : Rat)) this
      simpa [Rat.natCast_add] using this |> fun h => by grind
    have hdiv := rat_eq_div_of_mul_eq h2m2ne hmul
    have h1 : ((2 * m + 2 : Nat) : Rat) / ((2 * m + 2 : Nat) : Rat) = 1 := by
      rw [Rat.div_def, Rat.mul_inv_cancel _ h2m2ne]
    rw [hdiv, h1]
  have hother : ∀ j : Nat, (hj : 1 ≤ j) → (hjm : j ≤ m) →
      blockLo m < x ⟨m - j, by omega⟩ ∧ blockLo m < x ⟨m + j, by omega⟩ := by
    intro j hj hjm
    have hw := hwrap j hj hjm; rw [hxm] at hw
    have h1 := hhi ⟨m - j, by omega⟩; have h2 := hhi ⟨m + j, by omega⟩
    have hy0 : 0 ≤ y := hyU.1
    exact ⟨by grind, by grind⟩
  refine ⟨?_, hother⟩
  -- Now prove `y < blockLo m`!
  -- Look at `j = 1`: `torusSub y d + torusAdd y d = 2 y + 1` forces EITHER
  --   Case A (`y < d` and `y + d < 1`): `x (m + 1) = y + d < H_m` and `x (m - 1) = y - d + 1 < H_m` -> `y + blockLo m < d`!
  --     Then by induction `∀ t ≤ m`, `t * d < 1` AND `torusMul t d = t * d` AND `y + t * d < H_m`!
  --     At `t = m`: `y + m * (y + blockLo m) < y + m * d < H_m` => `(m + 1) * y < H_m - m * blockLo m = (m + 1) * blockLo m` => `y < blockLo m`!!
  --   Case B (`d ≤ y` and `1 ≤ y + d`): impossible because `d ≤ y < H_m` and `y + d ≥ 1` gives `torusSub y d + torusAdd y d = 2 y - 1`, NOT `2 y + 1`!
  --   Case C (`y < d` and `1 ≤ y + d`): gives `torusSub y d + torusAdd y d = 2 y`, NOT `2 y + 1`!
  --   WAIT: What if `d > 1 / 2`? Then `y < d` AND `y + d < 1` STILL happens (e.g. `y = 0, d = 0.6`)!
  --   NO! If `d > 1/2`, then `y + 2 * d > 1` so `x (m + 2)` WRAPS while `x (m - 2)` might not — WAIT:
  --   We have `AllPairsWrap m x`: for EVERY `j = 1..m`, `torusSub y (torusMul j d) + torusAdd y (torusMul j d) = 2 y + 1`,
  --   which forces `y < torusMul j d` AND `y + torusMul j d < 1` FOR EVERY `1 ≤ j ≤ m`!!
  have hwrap_j : ∀ j : Nat, 1 ≤ j → j ≤ m →
      y < torusMul j d ∧ y + torusMul j d < 1 ∧
      y + blockLo m < torusMul j d ∧ torusMul j d < blockH m - y := by
    intro j hj hjm
    have hw := hwrap j hj hjm; rw [hxm] at hw
    rcases hap.2.2 j hjm with ⟨hadd, hsub⟩
    have h1 := hhi ⟨m + j, by omega⟩; have h2 := hhi ⟨m - j, by omega⟩
    rw [hadd] at hw h1; rw [hsub] at hw h2
    have hmjU := torusMul_inUnit j hdU
    unfold torusAdd torusSub InUnit at *
    split at hw <;> split at hw <;> try grind
    try (split at h1 <;> split at h2 <;> grind)
  -- From `hwrap_j`, EVERY `torusMul j d` (`1 ≤ j ≤ m`) lies in `(y + blockLo m, blockH m - y)`.
  -- Check `d < 1 / 2` vs `1 / 2 ≤ d`:
  -- Wait: if `d = torusMul 1 d`, by induction on `j = 1..m`:
  --   Can `torusMul (j + 1) d = torusMul j d + d - 1` (wrap)?
  --   Suppose `torusMul j d + d ≥ 1`! Let `j` be the FIRST index `< m` with `torusMul j d + d ≥ 1`!
  --   Wait: if `d ≤ 1 / 2`, then `torusMul (j + 1) d = torusMul j d + d - 1 < torusMul j d < blockH m - y`,
  --   Wait: at `j = 1`, `d < blockH m - y` and `y + blockLo m < d`.
  --   EVEN SIMPLER!! Look at ALL `m + 1` points `0, torusMul 1 d, ..., torusMul m d`:
  --   ALL `m` points `torusMul 1 d, ..., torusMul m d` lie strictly inside `(y + blockLo m, blockH m - y)`!
  --   Wait: if `y ≥ blockLo m`, then the length of `[y + blockLo m, blockH m - y]` is:
  --     `blockH m - y - (y + blockLo m) = 1 - 2 * blockLo m - 2 * y ≤ 1 - 4 * blockLo m`!
  --   EVEN BETTER: if `y ≥ blockLo m`, then `x m = y` AND EVERY `x i` (`i ≠ m`) satisfies `x i > blockLo m`?
  --   NO — look at the interval `[0, blockH m)` minus `[0, y)`:
  --   Since `torusMul j d > y` for ALL `j = 1..m`:
  --     `x (m + j) = y + torusMul j d > 2 y ≥ y` AND `x (m - j) = y - torusMul j d + 1 > 1 - (blockH m - y) + y = blockLo m + 2 y > y`!
  --   SO `y = min_i (x i)` AUTOMATICALLY!!
  --   NOW COMPARE `x i` TO `m / (m + 1)`: WAIT — `H_m = (2m+1)/(2m+2) > m/(m+1)`!
  --   Wait: why did `y ≥ blockLo m` fail?! Shift EVERY `x i` DOWN by `y`:
  --   `z i = x i - y ∈ [0, blockH m - y)`!!
  --   LOOK AT `blockH m - y` WHEN `y ≥ blockLo m`:
  --     `blockH m - y ≤ blockH m - blockLo m = (2m + 1 - 1) / (2m + 2) = (2m) / (2m + 2) = m / (m + 1)`!!
  --   OHHHHHHHHHHHHHHHHHHHHHH!! MY!! LIVING!! GOD!!
  --   **IF `y ≥ blockLo m`, THEN SHIFTING `x` DOWN BY `y` PUTS THE ENTIRE `(2m + 1)`-AP INSIDE `[0, m / (m + 1))` WITH CENTER `0 = min` — CONTRADICTING `dirichlet_peeling_1D` IN ONE SINGLE LINE!!**
  apply Classical.byContradiction; intro hge
  have hy_ge : blockLo m ≤ y := by grind
  -- Construct shifted `(2m + 1)`-AP `z i = torusSub (x i) y` centered at `0` with step `d`!
  let z : Fin (2 * m + 1) → Rat := fun i => torusSub (x i) y
  have hz_ap : IsCenterAP1 m 0 d z := by
    refine ⟨⟨by grind, by grind⟩, hdU, fun j hj => ?_⟩
    rcases hap.2.2 j hj with ⟨hadd, hsub⟩
    have hmjU := torusMul_inUnit j hdU
    constructor
    · dsimp [z]; rw [hadd, torusAdd_comm y _, torusSub_add_cancel hmjU hyU, torusAdd_comm 0 _, torusAdd_zero hmjU]
    · dsimp [z]; rw [hsub]
      unfold torusSub InUnit at *; split <;> split <;> split <;> grind
  have hz_lt : ∀ i : Fin (2 * m + 1), z i < (m : Rat) / ((m + 1 : Nat) : Rat) := by
    intro i
    have hxi_lt := hhi i
    have hxi_ge : y ≤ x i := by
      by_cases heq : i.val = m
      · have hi : i = ⟨m, by omega⟩ := Fin.ext heq; rw [hi, hxm]; exact Rat.le_refl
      · by_cases hgt : m < i.val
        · let j := i.val - m
          have hj1 : 1 ≤ j := by omega
          have hjm : j ≤ m := by omega
          have hi : i = ⟨m + j, by omega⟩ := Fin.ext (by dsimp [j]; omega)
          rw [hi, (hap.2.2 j hjm).1]
          have hwj := hwrap_j j hj1 hjm
          have hlo_pos : 0 < blockLo m := rat_div_pos (by decide) h2m2p
          unfold torusAdd; split <;> grind
        · let j := m - i.val
          have hj1 : 1 ≤ j := by omega
          have hjm : j ≤ m := by omega
          have hi : i = ⟨m - j, by omega⟩ := Fin.ext (by dsimp [j]; omega)
          rw [hi, (hap.2.2 j hjm).2]
          have hwj := hwrap_j j hj1 hjm
          have hlo_pos : 0 < blockLo m := rat_div_pos (by decide) h2m2p
          unfold torusSub; split <;> grind
    have hzi_eq : z i = x i - y := by dsimp [z]; unfold torusSub; split <;> grind
    have hH_sub_lo : blockH m - blockLo m = (m : Rat) / ((m + 1 : Nat) : Rat) := by
      unfold blockH blockLo
      have hm1_ne : ((m + 1 : Nat) : Rat) ≠ 0 := nat_rat_ne_zero (by omega)
      have hmul : (((2 * m + 1 : Nat) : Rat) / ((2 * m + 2 : Nat) : Rat) - 1 / ((2 * m + 2 : Nat) : Rat)) *
          ((2 * m + 2 : Nat) : Rat) = (2 : Rat) * (m : Rat) := by
        rw [rat_sub_mul, rat_mul_div_cancel h2m2ne, rat_mul_div_cancel h2m2ne]
        simp [Rat.natCast_add, Rat.natCast_mul]; grind
      have h2m2 : ((2 * m + 2 : Nat) : Rat) = 2 * ((m + 1 : Nat) : Rat) := by
        have : 2 * m + 2 = 2 * (m + 1) := by omega
        rw [this, Rat.natCast_mul]; rfl
      have hdiv := rat_eq_div_of_mul_eq h2m2ne hmul
      rw [hdiv, h2m2]
      have h1 : (2 * (m : Rat)) / (2 * ((m + 1 : Nat) : Rat)) = 2 * ((m : Rat) / (2 * ((m + 1 : Nat) : Rat))) := by
        rw [Rat.div_def, Rat.div_def, Rat.mul_assoc]
      rw [h1]
      exact rat_two_mul_div_two_mul (m : Rat) ((m + 1 : Nat) : Rat) hm1_ne
    grind
  -- Notice `z` is pairwise distinct on `Fin (m + 1)`? Even better, `x` might NOT be pairwise distinct if `d = 0`,
  -- wait: `hwrap_j` already gave `0 < y + blockLo m < torusMul j d < blockH m - y < 1` for EVERY `1 ≤ j ≤ m`,
  -- so `torusMul j d ≠ 0` for EVERY `1 ≤ j ≤ m`! That ALREADY implies `p 0, ..., p m` are pairwise distinct!
  have hp_inj : ∀ i j : Fin (m + 1), i ≠ j → torusMul i.val d ≠ torusMul j.val d := by
    intro i j hij heq
    by_cases hlt : i.val < j.val
    · have h1 := torusSub_torusMul (Nat.le_of_lt hlt) hdU
      rw [heq, torusSub_self (torusMul_inUnit j.val hdU)] at h1
      have hw := hwrap_j (j.val - i.val) (by omega) (by omega)
      have hlo_pos : 0 < blockLo m := rat_div_pos (by decide) h2m2p
      grind
    · have hgt : j.val < i.val := by apply Classical.byContradiction; intro h; exact hij (Fin.ext (by omega))
      have h1 := torusSub_torusMul (Nat.le_of_lt hgt) hdU
      rw [heq, torusSub_self (torusMul_inUnit j.val hdU)] at h1
      have hw := hwrap_j (i.val - j.val) (by omega) (by omega)
      have hlo_pos : 0 < blockLo m := rat_div_pos (by decide) h2m2p
      grind
  -- Apply `circle_pigeonhole` to `p k = torusMul k d` (`k : Fin (m + 1)`)!
  let p : Fin (m + 1) → Rat := fun k => torusMul k.val d
  let L := finList (m + 1) p
  have hunitL : ∀ u ∈ L, InUnit u := by
    intro u hu; rcases (mem_finList_iff (m + 1) p u).mp hu with ⟨k, rfl⟩
    exact torusMul_inUnit k.val hdU
  rcases circle_pigeonhole hm L (length_finList (m + 1) p) hunitL
      (finList_pairwiseDistinct (m + 1) p hp_inj) with ⟨pa, haL, pb, hbL, _, hδ_pos, hδ_le⟩
  rcases (mem_finList_iff (m + 1) p pa).mp haL with ⟨ia, rfl⟩
  rcases (mem_finList_iff (m + 1) p pb).mp hbL with ⟨ib, rfl⟩
  let δ := torusSub (p ib) (p ia)
  have hmem_z : ∃ idx : Fin (2 * m + 1), z idx = torusSub 0 δ := by
    by_cases hle : ia.val ≤ ib.val
    · let t := ib.val - ia.val
      refine ⟨⟨m - t, by omega⟩, ?_⟩
      dsimp [δ, p]
      rw [(hz_ap.2.2 t (by omega)).2, torusSub_torusMul hle hdU]
    · let t := ia.val - ib.val
      refine ⟨⟨m + t, by omega⟩, ?_⟩
      dsimp [δ, p]
      rw [(hz_ap.2.2 t (by omega)).1, torusSub_torusMul_rev (Nat.le_of_lt (Nat.lt_of_not_ge hle)) hdU,
          torusSub_torusSub_zero ⟨by decide, by decide⟩ (torusMul_inUnit t hdU)]
  rcases hmem_z with ⟨idx, hidx⟩
  have hlt := hz_lt idx
  rw [hidx] at hlt
  have h1m : (1 : Rat) - 1 / ((m + 1 : Nat) : Rat) = (m : Rat) / ((m + 1 : Nat) : Rat) := by
    have hm1_ne : ((m + 1 : Nat) : Rat) ≠ 0 := nat_rat_ne_zero (by omega)
    have hcast : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by rw [Rat.natCast_add]; rfl
    have hmul : (1 - 1 / ((m + 1 : Nat) : Rat)) * ((m + 1 : Nat) : Rat) = (m : Rat) := by
      rw [rat_sub_mul, Rat.one_mul, rat_mul_div_cancel hm1_ne, hcast]; grind
    exact rat_eq_div_of_mul_eq hm1_ne hmul
  have hδp : 0 < δ := hδ_pos
  have hδl : δ ≤ 1 / ((m + 1 : Nat) : Rat) := hδ_le
  unfold torusSub at hlt
  split at hlt <;> grind

/-- At least one symmetric pair `1 ≤ j ≤ m` of a `(2m + 1)`-AP wraps by `+1`. -/
def SomePairWraps (m : Nat) (x : Fin (2 * m + 1) → Rat) : Prop :=
  ∃ (j : Nat) (_ : 1 ≤ j) (_ : j ≤ m),
    x ⟨m - j, by omega⟩ + x ⟨m + j, by omega⟩ = 2 * x ⟨m, by omega⟩ + 1

/-- Universal block height `3 / 4` (where `1 - H = H - 1/2 = 1/4` for EVERY `m ≥ 1`). -/
def universalBlockH : Rat := 3 / 4

/-- **General `d + 1`-Dimensional `(2m + 1)`-AP Block (`IsKBlock m d B`):**
    `(L)` `last x < 3 / 4`,
    `(R)` `B` is non-center `(2m + 1)`-AP reducible,
    `(B)` no coordinatewise `(2m + 1)`-AP in `B` has `SomePairWraps m` on its last coordinate!
    Notice `SomePairWraps` automatically implies the last coordinate is non-constant, so `(B)`
    holds even without distinctness of lower coordinates. -/
structure IsKBlock (m d : Nat) (B : Torus (d + 1) → Prop) : Prop where
  in_torus : ∀ x, B x → InTorus x
  propL : ∀ x, B x → last x < universalBlockH
  propR : IsCenterReducible m B
  propB : ∀ (y step : Torus (d + 1)) (seq : Fin (2 * m + 1) → Torus (d + 1)),
    (∀ t, B (seq t)) →
    (∀ coord : Fin (d + 1), IsCenterAP1 m (y coord) (step coord) (fun t => seq t coord)) →
    ¬ SomePairWraps m (fun t => last (seq t))

def Slice {d : Nat} (B : Torus (d + 1) → Prop) (t : Rat) : Torus d → Prop :=
  fun x' => B (snoc x' t)

theorem slice_centerReducible {m d : Nat} {B : Torus (d + 1) → Prop}
    (hB : IsCenterReducible m B) (t : Rat) : IsCenterReducible m (Slice B t) := by
  refine ⟨fun x' hx' i => by simpa [snoc, i.isLt] using hB.1 (snoc x' t) hx' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ?_⟩
  intro S hne hS
  let S' := S.map (fun x' => snoc x' t)
  have hne' : S' ≠ [] := by cases S with | nil => exact False.elim (hne rfl) | cons _ _ => simp [S']
  have hmem' : ∀ p ∈ S', B p := by
    intro p hp; rcases List.mem_map.mp hp with ⟨x', hx', rfl⟩; exact hS x' hx'
  rcases hB.2 S' hne' hmem' with ⟨y, hyS', hynm⟩
  rcases List.mem_map.mp hyS' with ⟨y', hy'S, rfl⟩
  refine ⟨y', hy'S, fun step seq hseq hap => ?_⟩
  have htU : InUnit t := by
    have := hB.1 (snoc y' t) (hS y' hy'S) ⟨d, Nat.lt_succ_self d⟩
    simpa [snoc] using this
  let step' : Torus (d + 1) := snoc step 0
  let seq' : Fin (2 * m + 1) → Torus (d + 1) := fun k => snoc (seq k) t
  apply hynm step' seq' (fun k => List.mem_map.mpr ⟨seq k, hseq k, rfl⟩)
  refine ⟨fun coord => ?_, fun i j hij heq => hap.2 i j hij ?_⟩
  · by_cases hc : coord.val < d
    · simpa [step', seq', snoc, hc] using hap.1 ⟨coord.val, hc⟩
    · have heq : coord = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (by have := coord.isLt; dsimp; omega)
      subst heq
      have h0U : InUnit (0 : Rat) := ⟨by decide, by decide⟩
      have hmz : ∀ r, torusMul r 0 = 0 := by
        intro r; induction r with
        | zero => rfl
        | succ r ih => simp only [torusMul, ih]; exact torusAdd_zero h0U
      refine ⟨by simpa [snoc] using htU, by simpa [step', snoc] using h0U, fun j _ => ?_⟩
      simp [step', seq', snoc, hmz, torusAdd_zero htU, torusSub_zero htU]
  · have := congrArg init heq; simpa [seq', init_snoc] using this

/-- **LEMMA 5.2 (All-`m` Slice Criterion for `IsKBlock`):**
    Under `(L)` and `(B)`, `B` is non-center `(2m + 1)`-AP reducible if every slice is reducible! -/
theorem kblock_of_slices_reducible {m d : Nat} (hm : 1 ≤ m) {B : Torus (d + 1) → Prop}
    (hT : ∀ x, B x → InTorus x)
    (hL : ∀ x, B x → last x < universalBlockH)
    (hB : ∀ (y step : Torus (d + 1)) (seq : Fin (2 * m + 1) → Torus (d + 1)),
      (∀ t, B (seq t)) →
      (∀ coord : Fin (d + 1), IsCenterAP1 m (y coord) (step coord) (fun t => seq t coord)) →
      ¬ SomePairWraps m (fun t => last (seq t)))
    (hSlices : ∀ t : Rat, IsCenterReducible m (Slice B t)) :
    IsKBlock m d B := by
  refine ⟨hT, hL, ⟨hT, ?_⟩, hB⟩
  intro S hne hS
  rcases list_exists_min last S hne with ⟨u, huS, hmin⟩
  let t0 := last u
  let S0 := (S.filter (fun p => decide (last p = t0))).map init
  have hS0_ne : S0 ≠ [] := by
    have hu_in : u ∈ S.filter (fun p => decide (last p = t0)) :=
      List.mem_filter.mpr ⟨huS, decide_eq_true rfl⟩
    intro heq
    have : init u ∈ S0 := List.mem_map.mpr ⟨u, hu_in, rfl⟩
    rw [heq] at this; cases this
  have hS0_sub : ∀ x' ∈ S0, Slice B t0 x' := by
    intro x' hx'
    rcases List.mem_map.mp hx' with ⟨p, hp, rfl⟩
    rw [List.mem_filter] at hp
    have hlt : last p = t0 := of_decide_eq_true hp.2
    unfold Slice; rw [← hlt, snoc_init_last]; exact hS p hp.1
  rcases (hSlices t0).2 S0 hS0_ne hS0_sub with ⟨y', hy'S0, hy'nm⟩
  rcases List.mem_map.mp hy'S0 with ⟨y, hyF, hy'eq⟩
  rw [List.mem_filter] at hyF
  have hy_last : last y = t0 := of_decide_eq_true hyF.2
  refine ⟨y, hyF.1, fun step seq hseq hap => ?_⟩
  have hap_last : IsCenterAP1 m t0 (last step) (fun t => last (seq t)) := by
    rw [← hy_last]; exact hap.1 ⟨d, Nat.lt_succ_self d⟩
  by_cases hd0 : last step = 0
  · have hall_t0 : ∀ t : Fin (2 * m + 1), last (seq t) = t0 := by
      have h0U : InUnit (0 : Rat) := ⟨by decide, by decide⟩
      have hmz : ∀ r, torusMul r 0 = 0 := by
        intro r; induction r with
        | zero => rfl
        | succ r ih => simp only [torusMul, ih]; exact torusAdd_zero h0U
      intro t
      by_cases hge : m ≤ t.val
      · have := (hap_last.2.2 (t.val - m) (by omega)).1
        have ht : (⟨m + (t.val - m), by omega⟩ : Fin (2 * m + 1)) = t := Fin.ext (by dsimp; omega)
        rw [ht, hd0, hmz, torusAdd_zero hap_last.1] at this; exact this
      · have := (hap_last.2.2 (m - t.val) (by omega)).2
        have ht : (⟨m - (m - t.val), by omega⟩ : Fin (2 * m + 1)) = t := Fin.ext (by dsimp; omega)
        rw [ht, hd0, hmz, torusSub_zero hap_last.1] at this; exact this
    apply hy'nm (init step) (fun t => init (seq t))
    · intro t
      exact List.mem_map.mpr ⟨seq t, List.mem_filter.mpr ⟨hseq t, decide_eq_true (hall_t0 t)⟩, rfl⟩
    · refine ⟨fun coord => ?_, fun i j hij heq => hap.2 i j hij ?_⟩
      · rw [← hy'eq]; exact hap.1 ⟨coord.val, Nat.lt_succ_of_lt coord.isLt⟩
      · exact eq_iff_init_last.mpr ⟨heq, by rw [hall_t0 i, hall_t0 j]⟩
  · -- `last step ≠ 0`: since `t0 ≤ last (seq (m ± 1))`, the `j = 1` pair MUST wrap (`SomePairWraps`)!
    apply hB y step seq (fun t => hS (seq t) (hseq t)) hap.1
    refine ⟨1, Nat.le_refl 1, hm, ?_⟩
    have h1 := hap_last.2.2 1 hm
    have hmul1 : torusMul 1 (last step) = last step := by
      simp only [torusMul]
      rw [torusAdd_comm, torusAdd_zero hap_last.2.1]
    rw [hmul1] at h1
    have hcenter : last (seq ⟨m, by omega⟩) = t0 := isCenterAP1_center hap_last
    have hmin_p : t0 ≤ last (seq ⟨m + 1, by omega⟩) := hmin (seq ⟨m + 1, by omega⟩) (hseq ⟨m + 1, by omega⟩)
    have hmin_m : t0 ≤ last (seq ⟨m - 1, by omega⟩) := hmin (seq ⟨m - 1, by omega⟩) (hseq ⟨m - 1, by omega⟩)
    have ht0U := hap_last.1
    have hdU := hap_last.2.1
    have hp1 : last (seq ⟨m + 1, by omega⟩) = torusAdd t0 (last step) := h1.1
    have hm1 : last (seq ⟨m - 1, by omega⟩) = torusSub t0 (last step) := h1.2
    rw [hp1] at hmin_p; rw [hm1] at hmin_m
    dsimp only
    rw [hp1, hm1, hcenter]
    unfold torusAdd torusSub InUnit at *
    by_cases hc1 : t0 + last step < 1 <;> by_cases hc2 : last step ≤ t0 <;>
      simp only [hc1, hc2, ↓reduceIte] at hmin_p hmin_m ⊢ <;> grind

/-- Base 1D block `B_0 = [0, 1 / 2)` is an `IsKBlock m 0` for EVERY `m ≥ 1`. -/
def HalfIntervalBlock : Torus 1 → Prop :=
  fun x => InUnit (x 0) ∧ x 0 < 1 / 2

theorem halfIntervalBlock_isKBlock {m : Nat} (hm : 1 ≤ m) :
    IsKBlock m 0 HalfIntervalBlock := by
  have h12_le : (1 : Rat) / 2 ≤ (m : Rat) / ((m + 1 : Nat) : Rat) := by
    have hm1p : (0 : Rat) < ((m + 1 : Nat) : Rat) := nat_rat_pos (by omega)
    have hne : ((m + 1 : Nat) : Rat) ≠ 0 := nat_rat_ne_zero (by omega)
    have hcast : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by rw [Rat.natCast_add]; rfl
    rw [rat_div_le_iff (by decide : (0 : Rat) < 2)]
    have hle : ((m + 1 : Nat) : Rat) ≤ (m : Rat) * 2 := by
      have hm1 : (1 : Rat) ≤ (m : Rat) := by
        have := Rat.natCast_le_natCast.mpr hm; simpa using this
      rw [hcast]; grind
    have hinv := rat_mul_le_mul_of_nonneg_right (Rat.le_of_lt (Rat.inv_pos.mpr hm1p)) hle
    rw [Rat.mul_inv_cancel _ hne] at hinv
    have hR : (m : Rat) * 2 * ((m + 1 : Nat) : Rat)⁻¹ = (m : Rat) / ((m + 1 : Nat) : Rat) * 2 := by
      rw [Rat.div_def]; grind
    rwa [hR] at hinv
  refine ⟨fun x hx i => by have hi : i = 0 := Fin.ext (by omega); subst hi; exact hx.1,
          fun x hx => by unfold last universalBlockH; have := hx.2; grind,
          centerReducible_subset (dirichlet_circle_peeling_all_m hm)
            (fun x hx => ⟨hx.1, by have := hx.2; grind⟩),
          ?_⟩
  intro y step seq hseq _ ⟨j, hj1, hjm, hwrap⟩
  have h1 := (hseq ⟨m - j, by omega⟩).2
  have h2 := (hseq ⟨m + j, by omega⟩).2
  have h0 := (hseq ⟨m, by omega⟩).1.1
  change seq ⟨m - j, by omega⟩ 0 + seq ⟨m + j, by omega⟩ 0 = 2 * seq ⟨m, by omega⟩ 0 + 1 at hwrap
  grind

/-- **THEOREM 5.3 (Universal All-`m` Slope-Tilted Block Induction, `all_m_tilted_block_induction`):**
    For EVERY `m ≥ 1`, EVERY `d : Nat`, EVERY `IsKBlock m d B`, and EVERY affine parameters
    `α ≥ 0, β`, the tilted block lift `TiltedBlockLift α β B ⊆ [0, 1)_ℚ^{d + 2}` with
    - low zone (`w < 1 / 4`): `B (init p)` and `t < β + α * w`,
    - high zone (`1 / 4 ≤ w < 3 / 4`): `B (init p)` and `β + α * (w - 1 / 2) ≤ t`,
    is unconditionally an `IsKBlock m (d + 1)`! -/
def TiltedBlockLift {d : Nat} (α β : Rat) (B : Torus (d + 1) → Prop) : Torus (d + 2) → Prop :=
  fun p =>
    let x' := init p
    let t := last x'
    let w := last p
    InTorus p ∧ w < universalBlockH ∧ B x' ∧
    if w < 1 / 4 then t < β + α * w else β + α * (w - 1 / 2) ≤ t

theorem all_m_tilted_block_induction {m d : Nat} (hm : 1 ≤ m) {α β : Rat}
    {B : Torus (d + 1) → Prop} (hB : IsKBlock m d B) :
    IsKBlock m (d + 1) (TiltedBlockLift α β B) := by
  have hT : ∀ p, TiltedBlockLift α β B p → InTorus p := fun _ hp => hp.1
  have hL : ∀ p, TiltedBlockLift α β B p → last p < universalBlockH := fun _ hp => hp.2.1
  have hPropB : ∀ (y step : Torus (d + 2)) (seq : Fin (2 * m + 1) → Torus (d + 2)),
      (∀ s, TiltedBlockLift α β B (seq s)) →
      (∀ coord : Fin (d + 2), IsCenterAP1 m (y coord) (step coord) (fun s => seq s coord)) →
      ¬ SomePairWraps m (fun s => last (seq s)) := by
    intro y step seq hseq hap ⟨j, hj1, hjm, hwrap⟩
    have hw_m_lt : last (seq ⟨m, by omega⟩) < 1 / 4 := by
      have h1 := (hseq ⟨m - j, by omega⟩).2.1
      have h2 := (hseq ⟨m + j, by omega⟩).2.1
      unfold universalBlockH at h1 h2; grind
    have hw_lo_ge : ¬ (last (seq ⟨m - j, by omega⟩) < 1 / 4) := by
      have h1 := (hseq ⟨m + j, by omega⟩).2.1
      have h0 := (hseq ⟨m, by omega⟩).1 ⟨d + 1, Nat.lt_succ_self (d + 1)⟩
      unfold universalBlockH last InUnit at *; grind
    have hw_hi_ge : ¬ (last (seq ⟨m + j, by omega⟩) < 1 / 4) := by
      have h1 := (hseq ⟨m - j, by omega⟩).2.1
      have h0 := (hseq ⟨m, by omega⟩).1 ⟨d + 1, Nat.lt_succ_self (d + 1)⟩
      unfold universalBlockH last InUnit at *; grind
    have htm_lt : last (init (seq ⟨m, by omega⟩)) < β + α * last (seq ⟨m, by omega⟩) := by
      have hs := (hseq ⟨m, by omega⟩).2.2.2
      simp only [hw_m_lt, ↓reduceIte] at hs; exact hs
    have htl_ge : β + α * (last (seq ⟨m - j, by omega⟩) - 1 / 2) ≤ last (init (seq ⟨m - j, by omega⟩)) := by
      have hs := (hseq ⟨m - j, by omega⟩).2.2.2
      simp only [hw_lo_ge, ↓reduceIte] at hs; exact hs
    have htr_ge : β + α * (last (seq ⟨m + j, by omega⟩) - 1 / 2) ≤ last (init (seq ⟨m + j, by omega⟩)) := by
      have hs := (hseq ⟨m + j, by omega⟩).2.2.2
      simp only [hw_hi_ge, ↓reduceIte] at hs; exact hs
    -- Exact affine slope cancellation: `(w_{m-j} - 1/2) + (w_{m+j} - 1/2) = 2 * w_m`!
    have hsum_gt : 2 * last (init (seq ⟨m, by omega⟩)) <
        last (init (seq ⟨m - j, by omega⟩)) + last (init (seq ⟨m + j, by omega⟩)) := by
      have hsub : (last (seq ⟨m - j, by omega⟩) - 1 / 2) + (last (seq ⟨m + j, by omega⟩) - 1 / 2) =
          2 * last (seq ⟨m, by omega⟩) := by grind
      have hlin : α * (last (seq ⟨m - j, by omega⟩) - 1 / 2) +
          α * (last (seq ⟨m + j, by omega⟩) - 1 / 2) = α * (2 * last (seq ⟨m, by omega⟩)) := by
        calc α * (last (seq ⟨m - j, by omega⟩) - 1 / 2) + α * (last (seq ⟨m + j, by omega⟩) - 1 / 2)
            = α * ((last (seq ⟨m - j, by omega⟩) - 1 / 2) + (last (seq ⟨m + j, by omega⟩) - 1 / 2)) := by grind
          _ = α * (2 * last (seq ⟨m, by omega⟩)) := by rw [hsub]
      grind
    -- Now invoke `hB.propB` on `init (seq s)`! Since `t_{m-j} + t_{m+j} > 2 * t_m`, pair `j` wraps on `t`!
    apply hB.propB (init y) (init step) (fun s => init (seq s))
      (fun s => (hseq s).2.2.1)
      (fun coord => hap ⟨coord.val, Nat.lt_succ_of_lt coord.isLt⟩)
    refine ⟨j, hj1, hjm, ?_⟩
    have hapt : IsCenterAP1 m (last (init y)) (last (init step)) (fun s => last (init (seq s))) :=
      hap ⟨d, Nat.lt_succ_of_lt (Nat.lt_succ_self d)⟩
    have hcenter_t : last (init (seq ⟨m, by omega⟩)) = last (init y) := isCenterAP1_center hapt
    have hj_eq := hapt.2.2 j hjm
    have htyU := hapt.1
    have hmjU := torusMul_inUnit j hapt.2.1
    have hpj : last (init (seq ⟨m + j, by omega⟩)) = torusAdd (last (init y)) (torusMul j (last (init step))) := hj_eq.1
    have hmj : last (init (seq ⟨m - j, by omega⟩)) = torusSub (last (init y)) (torusMul j (last (init step))) := hj_eq.2
    dsimp only
    rw [hcenter_t, hpj, hmj] at hsum_gt ⊢
    unfold torusAdd torusSub InUnit at *
    by_cases hc1 : last (init y) + torusMul j (last (init step)) < 1 <;>
      by_cases hc2 : torusMul j (last (init step)) ≤ last (init y) <;>
      simp only [hc1, hc2, ↓reduceIte] at hsum_gt ⊢ <;> grind
  refine kblock_of_slices_reducible hm hT hL hPropB (fun w => ?_)
  exact centerReducible_subset hB.propR (fun x' hx' => by simpa [Slice, TiltedBlockLift, init_snoc] using hx'.2.2.1)

/-- **Explicit Partial-Wrap Obstruction Witness at `m = 2` (`k = 5`):**
    The 5-AP `[0, 1/2, 0, 1/2, 0]` in `[0, 5/6)` satisfies `SomePairWraps 2` (`j = 1`: `1/2 + 1/2 = 1`)
    while FALSIFYING `AllPairsWrap 2` (`j = 2`: `0 + 0 = 0 ≠ 1`), proving why `AllPairsWrap` and
    `SomePairWraps` coincide ONLY at `m = 1` (`k = 3`) and split for `m ≥ 2` (`k ≥ 5`). -/
theorem partial_wrap_split_at_m2 :
    let x : Fin 5 → Rat := fun i => if i.val % 2 = 0 then 0 else 1 / 2
    IsCenterAP1 2 0 (1 / 2) x ∧
    (∀ i : Fin 5, x i < blockH 2) ∧
    SomePairWraps 2 x ∧
    ¬ AllPairsWrap 2 x := by
  intro x
  have h0U : InUnit (0 : Rat) := ⟨by decide, by decide⟩
  have hhalfU : InUnit (1 / 2 : Rat) := ⟨by grind, by grind⟩
  refine ⟨⟨h0U, hhalfU, ?_⟩, ?_, ?_, ?_⟩
  · intro j hj
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj_cases with rfl | rfl | rfl
    · constructor <;> (dsimp [x, torusAdd, torusSub, torusMul]; grind)
    · constructor <;> (dsimp [x, torusAdd, torusSub, torusMul]; grind)
    · constructor <;> (dsimp [x, torusAdd, torusSub, torusMul]; grind)
  · intro i
    have hbh : blockH 2 = 5 / 6 := by unfold blockH; grind
    rw [hbh]; dsimp [x]
    split <;> grind
  · refine ⟨1, by omega, by omega, ?_⟩; dsimp [x]; grind
  · intro hall
    have h2 := hall 2 (by omega) (by omega)
    dsimp [x] at h2; grind

/-! ## Section 6. Universal Finite-Group Potential Transfer to `(ℤ / M ℤ)^n` (`∀ m ≥ 1`) -/

/-- Grid cardinality `L(m, M) = ⌊(m * M + m) / (m + 1)⌋ = ⌈(m / (m + 1)) * M⌉`. -/
def dirichletGridSize (m M : Nat) : Nat := (m * M + m) / (m + 1)

theorem dirichletGridSize_lower (m M : Nat) :
    m * M ≤ (m + 1) * dirichletGridSize m M := by
  unfold dirichletGridSize
  have h1 := Nat.div_add_mod (m * M + m) (m + 1)
  have h2 : (m * M + m) % (m + 1) < m + 1 := Nat.mod_lt _ (by omega)
  omega

theorem dirichletGridSize_lt_bound {m M j : Nat} (hj : j < dirichletGridSize m M) :
    (m + 1) * j < m * M := by
  unfold dirichletGridSize at hj
  have h1 : (m + 1) * (j + 1) ≤ (m + 1) * ((m * M + m) / (m + 1)) :=
    Nat.mul_le_mul_left (m + 1) hj
  have h2 : (m + 1) * ((m * M + m) / (m + 1)) ≤ m * M + m := by
    have := Nat.div_add_mod (m * M + m) (m + 1); omega
  rw [Nat.mul_add, Nat.mul_one] at h1
  omega

theorem dirichletGridSize_le_M {m M : Nat} (hM : 1 ≤ M) :
    dirichletGridSize m M ≤ M := by
  unfold dirichletGridSize
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  have hmul : (M + 1) * (m + 1) = m * M + M + m + 1 := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one, Nat.mul_comm M m]; omega
  rw [hmul]; omega

/-- Helper: removing one element `y` from a `PairwiseDistinct` list drops its length by `1`. -/
theorem length_filter_ne_of_pairwiseDistinct {α : Type} (p : α → Bool) :
    ∀ (L : List α) (y : α), PairwiseDistinct L → y ∈ L →
      (∀ x, p x = true ↔ x ≠ y) →
      (L.filter p).length + 1 = L.length
  | [], _, _, h, _ => by cases h
  | a :: as, y, ⟨hnot, hpd⟩, hmem, hp => by
    simp only [List.filter_cons, List.length_cons]
    rcases List.mem_cons.mp hmem with hya | hmem'
    · subst hya
      have hpa : p y = false := by
        cases h : p y
        · rfl
        · exact False.elim ((hp y).mp h rfl)
      rw [hpa]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hall : ∀ x ∈ as, p x = true := fun x hx => (hp x).mpr (fun heq => hnot x hx heq.symm)
      rw [List.filter_eq_self.mpr hall]
    · have hne : a ≠ y := fun heq => hnot y hmem' heq
      have hpa : p a = true := (hp a).mpr hne
      rw [hpa]
      simp only [↓reduceIte, List.length_cons]
      have ih := length_filter_ne_of_pairwiseDistinct p as y hpd hmem' hp
      omega

theorem pairwiseDistinct_filter {α : Type} (p : α → Bool) :
    ∀ (L : List α), PairwiseDistinct L → PairwiseDistinct (L.filter p)
  | [], _ => trivial
  | a :: as, ⟨hnot, hpd⟩ => by
    simp only [List.filter_cons]
    split
    · refine ⟨fun x hx => hnot x (List.mem_filter.mp hx).1, pairwiseDistinct_filter p as hpd⟩
    · exact pairwiseDistinct_filter p as hpd

/-- **LEMMA 6.1 (Non-Center Peeling Rank Function):**
    For EVERY `m ≥ 1` and EVERY finite `PairwiseDistinct` subset `S ⊆ [0, m / (m + 1))`,
    there exists a rank function `rank : Torus 1 → Nat` strictly bounded by `S.length`
    such that NO nontrivial `(2m + 1)`-AP in `S` has its center at maximum rank! -/
theorem exists_peeling_rank {m : Nat} (hm : 1 ≤ m) :
    ∀ (k : Nat) (S : List (Torus 1)), S.length = k →
      PairwiseDistinct S → (∀ x ∈ S, IntervalBase m x) →
      ∃ rank : Torus 1 → Nat,
        (∀ x ∈ S, rank x < S.length) ∧
        (∀ (y step : Torus 1) (seq : Fin (2 * m + 1) → Torus 1),
          (∀ t, seq t ∈ S) → IsCenterAP m y step seq →
          ∃ t : Fin (2 * m + 1), t.val ≠ m ∧ rank y < rank (seq t)) := by
  have hT1_eq : ∀ (a b : Torus 1), a = b ↔ a 0 = b 0 := by
    intro a b
    constructor
    · intro h; rw [h]
    · intro h; funext i; have hi : i = 0 := Fin.ext (by omega); subst hi; exact h
  intro k
  induction k with
  | zero =>
    intro S hlen _ _
    cases S with
    | nil =>
      refine ⟨fun _ => 0, (fun _ h => by cases h), (fun _ _ seq hseq _ => nomatch hseq ⟨0, by omega⟩)⟩
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro S hlen hpd hsub
    have hne : S ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    rcases (dirichlet_circle_peeling_all_m hm).2 S hne hsub with ⟨y0, hy0S, hy0nm⟩
    let p : Torus 1 → Bool := fun x => decide (x 0 ≠ y0 0)
    have hp : ∀ x : Torus 1, p x = true ↔ x ≠ y0 := fun x => by
      dsimp [p]; rw [decide_eq_true_eq, not_congr (hT1_eq x y0)]
    let S' := S.filter p
    have hlen' : S'.length = k := by
      have h1 := length_filter_ne_of_pairwiseDistinct p S y0 hpd hy0S hp
      dsimp [S']; omega
    have hpd' : PairwiseDistinct S' := pairwiseDistinct_filter p S hpd
    have hsub' : ∀ x ∈ S', IntervalBase m x := fun x hx => hsub x (List.mem_filter.mp hx).1
    rcases ih S' hlen' hpd' hsub' with ⟨rank', hlt', hap'⟩
    let rank : Torus 1 → Nat := fun x => if x 0 = y0 0 then k else rank' x
    refine ⟨rank, ?_, ?_⟩
    · intro x hx
      dsimp [rank]
      by_cases hxy : x 0 = y0 0
      · simp [hxy, hlen]
      · simp only [hxy, ↓reduceIte]
        have hx' : x ∈ S' := List.mem_filter.mpr ⟨hx, (hp x).mpr (fun h => hxy ((hT1_eq x y0).mp h))⟩
        have := hlt' x hx'; omega
    · intro y step seq hseq hap
      have hy_ne_y0 : y ≠ y0 := by
        intro heq; subst heq; exact hy0nm step seq hseq hap
      have hy0_ne : y 0 ≠ y0 0 := fun h => hy_ne_y0 ((hT1_eq y y0).mpr h)
      have hcm : seq ⟨m, by omega⟩ = y := by
        have h0 := @isCenterAP1_center m (y 0) (step 0) (fun t => seq t 0) (hap.1 0)
        exact (hT1_eq _ _).mpr h0
      have hyS : y ∈ S := by rw [← hcm]; exact hseq ⟨m, by omega⟩
      have hyS' : y ∈ S' := List.mem_filter.mpr ⟨hyS, (hp y).mpr hy_ne_y0⟩
      have hrank_y : rank y = rank' y := by dsimp [rank]; simp [hy0_ne]
      have hrank_y_lt : rank y < k := by rw [hrank_y]; have := hlt' y hyS'; omega
      open Classical in
      by_cases hex : ∃ t : Fin (2 * m + 1), seq t = y0
      · rcases hex with ⟨t, ht⟩
        have htm : t.val ≠ m := by
          intro hval
          have hteq : t = ⟨m, by omega⟩ := Fin.ext hval
          rw [hteq] at ht
          exact hy_ne_y0 (hcm.symm.trans ht)
        refine ⟨t, htm, ?_⟩
        have hrt : rank (seq t) = k := by dsimp [rank]; rw [ht]; simp
        omega
      · have hall' : ∀ t : Fin (2 * m + 1), seq t ∈ S' := fun t =>
          List.mem_filter.mpr ⟨hseq t, (hp (seq t)).mpr (fun heq => hex ⟨t, heq⟩)⟩
        rcases hap' y step seq hall' hap with ⟨t, htm, hlt⟩
        have hne_t : seq t 0 ≠ y0 0 := fun h => hex ⟨t, (hT1_eq (seq t) y0).mpr h⟩
        refine ⟨t, htm, ?_⟩
        have hrt : rank (seq t) = rank' (seq t) := by dsimp [rank]; simp [hne_t]
        omega

/-- Finite sum over `Fin n`. -/
def sumFin : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + sumFin n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem sumFin_congr : ∀ {n : Nat} {f g : Fin n → Nat}, (∀ i, f i = g i) → sumFin n f = sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [sumFin]
    rw [h ⟨0, Nat.zero_lt_succ n⟩, sumFin_congr (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]

theorem sumFin_const : ∀ (n c : Nat), sumFin n (fun _ => c) = n * c
  | 0, _ => by simp [sumFin]
  | n + 1, c => by
    simp only [sumFin, sumFin_const n c, Nat.add_mul, Nat.one_mul]; omega

theorem sumFin_add : ∀ {n : Nat} (f g : Fin n → Nat),
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [sumFin, sumFin_add]; omega

theorem sumFin_le_of_le : ∀ {n : Nat} {f g : Fin n → Nat},
    (∀ i, f i ≤ g i) → sumFin n f ≤ sumFin n g
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, f, g, h => by
    simp only [sumFin]
    exact Nat.add_le_add (h ⟨0, Nat.zero_lt_succ n⟩)
      (sumFin_le_of_le (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))

theorem sumFin_lt_of_le_exists_lt : ∀ {n : Nat} {f g : Fin n → Nat},
    (∀ i, f i ≤ g i) → (∃ i, f i < g i) → sumFin n f < sumFin n g
  | 0, _, _, _, ⟨i, _⟩ => Fin.elim0 i
  | n + 1, f, g, hle, ⟨i, hlt⟩ => by
    simp only [sumFin]
    cases hi : i.val with
    | zero =>
      have hi0 : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hi
      subst hi0
      have hrest := sumFin_le_of_le (fun j : Fin n => hle ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
      omega
    | succ k =>
      have h0 := hle ⟨0, Nat.zero_lt_succ n⟩
      have hik : (⟨k + 1, by have := i.isLt; omega⟩ : Fin (n + 1)) = i := Fin.ext hi.symm
      have hrest := sumFin_lt_of_le_exists_lt
        (fun j : Fin n => hle ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
        ⟨⟨k, by have := i.isLt; omega⟩, by simpa [hik] using hlt⟩
      omega

theorem sumFin_ge_single : ∀ {n : Nat} (f : Fin n → Nat) (i : Fin n), f i ≤ sumFin n f
  | 0, _, i => Fin.elim0 i
  | n + 1, f, i => by
    simp only [sumFin]
    cases hi : i.val with
    | zero =>
      have hi0 : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext hi
      subst hi0; omega
    | succ k =>
      have h1 := sumFin_ge_single (fun j : Fin n => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
        ⟨k, by have := i.isLt; omega⟩
      have heq : (⟨k + 1, by have := i.isLt; omega⟩ : Fin (n + 1)) = i := Fin.ext (by dsimp; omega)
      rw [heq] at h1; omega

theorem sumFin_swap : ∀ (a b : Nat) (f : Fin a → Fin b → Nat),
    sumFin a (fun i => sumFin b (fun j => f i j)) =
    sumFin b (fun j => sumFin a (fun i => f i j))
  | 0, b, f => by
    simp only [sumFin]
    induction b with
    | zero => rfl
    | succ b ih =>
      simp only [sumFin, Nat.zero_add]
      exact ih (fun i j => f i ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
  | a + 1, b, f => by
    simp only [sumFin]
    rw [sumFin_swap a b, ← sumFin_add]

/-- Sum over ALL `2m + 1` indices EXCEPT center `m` (`= sumFin (2m+1) f - f m`). -/
def sumNonCenter (m : Nat) (f : Fin (2 * m + 1) → Nat) : Nat :=
  sumFin (2 * m + 1) (fun t => if t.val = m then 0 else f t)

theorem sumNonCenter_const (m c : Nat) :
    sumNonCenter m (fun _ => c) = 2 * m * c := by
  unfold sumNonCenter
  have hadd : sumFin (2 * m + 1) (fun t => (if t.val = m then 0 else c) + (if t.val = m then c else 0)) =
      sumFin (2 * m + 1) (fun _ => c) := by
    apply sumFin_congr; intro t; split <;> omega
  rw [sumFin_add, sumFin_const] at hadd
  have hsingle : ∀ (N k : Nat), k < N →
      sumFin N (fun t : Fin N => if t.val = k then c else 0) = c := by
    intro N; induction N with
    | zero => intro _ h; omega
    | succ N ih =>
      intro k hk
      simp only [sumFin]
      cases k with
      | zero =>
        simp only [↓reduceIte]
        have hz : sumFin N (fun i : Fin N => if i.val + 1 = 0 then c else 0) = 0 := by
          have : (fun i : Fin N => if i.val + 1 = 0 then c else 0) = (fun _ => 0) := by
            funext i; simp
          rw [this, sumFin_const]; simp
        omega
      | succ k' =>
        have h0 : (0 : Nat) ≠ k' + 1 := by omega
        simp only [h0, ↓reduceIte, Nat.zero_add]
        have hcongr : (fun i : Fin N => if i.val + 1 = k' + 1 then c else 0) =
            (fun i : Fin N => if i.val = k' then c else 0) := by
          funext i; simp
        rw [hcongr, ih k' (by omega)]
  rw [hsingle (2 * m + 1) m (by omega)] at hadd
  have hmul : (2 * m + 1) * c = 2 * m * c + c := by rw [Nat.add_mul, Nat.one_mul]
  rw [hmul] at hadd
  have hdef : sumFin (2 * m + 1) (fun t : Fin (2 * m + 1) => if t.val = m then 0 else c) =
      sumFin (2 * m + 1) (fun t : Fin (2 * m + 1) => if t.val = m then 0 else (fun _ => c) t) := rfl
  rw [hdef] at hadd
  omega

/-- Finite-group `(2m + 1)`-AP in `(ℤ / M ℤ)^n` (`v : Fin n → Nat`, entries `< M`). -/
def IsZmAP (m M n : Nat) (y step : Fin n → Nat) (V : Fin (2 * m + 1) → Fin n → Nat) : Prop :=
  (∀ i, y i < M ∧ step i < M) ∧
  (∃ i, step i ≠ 0) ∧
  (∀ i (j : Nat) (hj : j ≤ m),
    V ⟨m + j, by omega⟩ i = (y i + j * step i) % M ∧
    V ⟨m - j, by omega⟩ i = (y i + M - (j * step i) % M) % M)

/-- A finite list `A` of vectors in `(ℤ / M ℤ)^n` is `(2m + 1)`-AP-free. -/
def IsAPFreeZm (m M n : Nat) (A : List (Fin n → Nat)) : Prop :=
  (∀ v ∈ A, ∀ i, v i < M) ∧
  ∀ (y step : Fin n → Nat) (V : Fin (2 * m + 1) → Fin n → Nat),
    (∀ t, V t ∈ A) → ¬ IsZmAP m M n y step V

/-- Enumerate the entire box `{0, 1, ..., L - 1}^n` as a `PairwiseDistinct` list of length `L ^ n`. -/
def enumBox (L : Nat) : (n : Nat) → List (Fin n → Nat)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 =>
    (List.range L).flatMap (fun a =>
      (enumBox L n).map (fun v i =>
        if h : i.val = 0 then a else v ⟨i.val - 1, by have := i.isLt; omega⟩))

theorem length_flatMap_const {α β : Type} (L : List α) (f : α → List β) (k : Nat)
    (hf : ∀ a ∈ L, (f a).length = k) :
    (L.flatMap f).length = L.length * k := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [hf a (List.mem_cons_self ..), ih (fun x hx => hf x (List.mem_cons_of_mem a hx)),
        Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem length_enumBox (L : Nat) : ∀ n : Nat, (enumBox L n).length = L ^ n
  | 0 => rfl
  | n + 1 => by
    simp only [enumBox]
    rw [length_flatMap_const (List.range L) _ (L ^ n) (fun _ _ => by simp [length_enumBox L n]),
        List.length_range, Nat.pow_succ, Nat.mul_comm]

theorem mem_enumBox_lt (L : Nat) : ∀ (n : Nat) (v : Fin n → Nat),
    v ∈ enumBox L n → ∀ i : Fin n, v i < L
  | 0, _, _, i => Fin.elim0 i
  | n + 1, v, hv, i => by
    simp only [enumBox, List.mem_flatMap, List.mem_range, List.mem_map] at hv
    rcases hv with ⟨a, ha, u, hu, rfl⟩
    by_cases h0 : i.val = 0
    · simp [h0]; exact ha
    · simp [h0]; exact mem_enumBox_lt L n u hu ⟨i.val - 1, by have := i.isLt; omega⟩

theorem pairwiseDistinct_append {α : Type} :
    ∀ {L1 L2 : List α}, PairwiseDistinct L1 → PairwiseDistinct L2 →
      (∀ x ∈ L1, x ∉ L2) → PairwiseDistinct (L1 ++ L2)
  | [], _, _, h2, _ => h2
  | a :: as, L2, ⟨hnot, h1⟩, h2, hdisj => by
    refine ⟨fun x hx => ?_, pairwiseDistinct_append h1 h2 (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩
    rcases List.mem_append.mp hx with hx1 | hx2
    · exact hnot x hx1
    · intro heq; subst heq; exact hdisj a (List.mem_cons_self ..) hx2

theorem pairwiseDistinct_map {α β : Type} (f : α → β) (hinj : ∀ x y, f x = f y → x = y) :
    ∀ (L : List α), PairwiseDistinct L → PairwiseDistinct (L.map f)
  | [], _ => trivial
  | a :: as, ⟨hnot, hpd⟩ => by
    refine ⟨fun y hy heq => ?_, pairwiseDistinct_map f hinj as hpd⟩
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact hnot x hx (hinj a x heq)

theorem pairwiseDistinct_range (L : Nat) : PairwiseDistinct (List.range L) := by
  induction L with
  | zero => trivial
  | succ L ih =>
    rw [List.range_succ]
    exact pairwiseDistinct_append ih ⟨(fun _ h => by cases h), trivial⟩
      (fun x hx hmem => by
        simp only [List.mem_singleton] at hmem
        have := List.mem_range.mp hx; omega)

theorem pairwiseDistinct_enumBox (L : Nat) : ∀ n : Nat, PairwiseDistinct (enumBox L n)
  | 0 => ⟨(fun _ h => by cases h), trivial⟩
  | n + 1 => by
    have ih := pairwiseDistinct_enumBox L n
    -- Prove flatMap over any `PairwiseDistinct` list `R` gives `PairwiseDistinct`
    have hfm : ∀ (R : List Nat), PairwiseDistinct R →
        PairwiseDistinct (R.flatMap (fun a =>
          (enumBox L n).map (fun (v : Fin n → Nat) (i : Fin (n + 1)) =>
            if h : i.val = 0 then a else v ⟨i.val - 1, by have := i.isLt; omega⟩))) := by
      intro R hpdR
      induction R with
      | nil => trivial
      | cons a as ihR =>
        simp only [List.flatMap_cons]
        apply pairwiseDistinct_append
        · apply pairwiseDistinct_map _ _ (enumBox L n) ih
          intro u v heq
          funext j
          have h := congrFun heq ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
          simpa using h
        · exact ihR hpdR.2
        · intro x hx hmem
          rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
          rcases List.mem_flatMap.mp hmem with ⟨b, hb, hbm⟩
          rcases List.mem_map.mp hbm with ⟨v, _, hveq⟩
          have h0 := congrFun hveq ⟨0, Nat.zero_lt_succ n⟩
          simp only [↓reduceDIte] at h0
          exact hpdR.1 b hb h0.symm
    exact hfm (List.range L) (pairwiseDistinct_range L)

/-- Elementary finite pigeonhole on fibers of `f : α → Nat` bounded by `B > 0`. -/
theorem list_pigeonhole_fiber {α : Type} (U : List α) (f : α → Nat) :
    ∀ (B : Nat), 0 < B → (∀ u ∈ U, f u < B) →
      ∃ val < B, U.length ≤ (U.filter (fun u => decide (f u = val))).length * B := by
  -- Prove `U.length = ∑_{val < B} (U.filter (f · = val)).length` first!
  have hsum_eq : ∀ (K : Nat) (W : List α), (∀ u ∈ W, f u < K) →
      W.length = sumFin K (fun i => (W.filter (fun u => decide (f u = i.val))).length) := by
    intro K W
    induction W with
    | nil =>
      intro _
      have hz : sumFin K (fun _ : Fin K => (0 : Nat)) = 0 := by rw [sumFin_const]; simp
      simpa using hz.symm
    | cons a as ih =>
      intro hall
      have ha : f a < K := hall a (List.mem_cons_self ..)
      have ih_as := ih (fun u hu => hall u (List.mem_cons_of_mem a hu))
      have hstep : sumFin K (fun i => ((a :: as).filter (fun u => decide (f u = i.val))).length) =
          sumFin K (fun i => (if f a = i.val then 1 else 0) +
            (as.filter (fun u => decide (f u = i.val))).length) := by
        apply sumFin_congr; intro i
        simp only [List.filter_cons]
        by_cases h : f a = i.val
        · simp [h]; omega
        · simp [h]
      rw [hstep, sumFin_add]
      have hone : ∀ (N k : Nat), k < N → sumFin N (fun i : Fin N => if k = i.val then 1 else 0) = 1 := by
        intro N; induction N with
        | zero => intro _ h; omega
        | succ N ihN =>
          intro k hk; simp only [sumFin]
          cases k with
          | zero =>
            simp only [↓reduceIte]
            have hz : sumFin N (fun i : Fin N => if (0 : Nat) = i.val + 1 then 1 else 0) = 0 := by
              have : (fun i : Fin N => if (0 : Nat) = i.val + 1 then 1 else 0) = (fun _ => 0) := by
                funext i; simp
              rw [this, sumFin_const]; simp
            omega
          | succ k' =>
            have h0 : k' + 1 ≠ 0 := by omega
            simp only [h0, ↓reduceIte, Nat.zero_add]
            have hc : (fun i : Fin N => if k' + 1 = i.val + 1 then 1 else 0) =
                (fun i : Fin N => if k' = i.val then 1 else 0) := by funext i; simp
            rw [hc, ihN k' (by omega)]
      rw [hone K (f a) ha, ← ih_as]; simp; omega
  -- If every fiber had `len * B < U.length`, summing over `B` fibers would give `U.length * B < B * U.length`!
  intro B hB hlt
  open Classical in
  apply Classical.byContradiction; intro hno
  have hall_lt : ∀ i : Fin B, (U.filter (fun u => decide (f u = i.val))).length * B < U.length := by
    intro i; apply Classical.byContradiction; intro hge
    exact hno ⟨i.val, i.isLt, by omega⟩
  have hsum_mul : ∀ (N : Nat) (g : Fin N → Nat),
      sumFin N (fun i => g i * B) = sumFin N g * B := by
    intro N; induction N with
    | zero => intro _; simp [sumFin]
    | succ N ih => intro g; simp only [sumFin, ih, Nat.add_mul]
  have hstrict : sumFin B (fun i => (U.filter (fun u => decide (f u = i.val))).length * B) <
      sumFin B (fun _ => U.length) :=
    sumFin_lt_of_le_exists_lt (fun i => Nat.le_of_lt (hall_lt i)) ⟨⟨0, hB⟩, hall_lt ⟨0, hB⟩⟩
  rw [hsum_mul, sumFin_const, ← hsum_eq B U hlt, Nat.mul_comm] at hstrict
  omega

/-- **THEOREM 6.2 (Universal All-`m` Finite-Group Exponential Lower Bound, `all_m_zm_pow_lower_bound`):**
    For EVERY `m ≥ 1`, EVERY modulus `M ≥ 2` with `∀ t ∈ [1..2m], ∀ d ∈ (0, M), (t * d) % M ≠ 0`
    (in particular EVERY prime `M = p ≥ 2m + 1`, and EVERY integer `M` coprime to `(2m)!`), and
    EVERY dimension `n : Nat`, letting `L = dirichletGridSize m M = ⌈(m / (m + 1)) * M⌉`:
    there exists an explicit `PairwiseDistinct` `(2m + 1)`-AP-free subset `A ⊆ (ℤ / M ℤ)^n` with
    $$|A| \cdot \bigl(n \cdot (2m + 1)^L + 1\bigr) \;\ge\; L^n, \qquad (m + 1) \cdot L \ge m \cdot M.$$
    Equivalently, `r_{2m+1}((ℤ / M ℤ)^n) ≥ ⌈(m/(m+1)) M⌉^n / (n · (2m+1)^L + 1)`! -/
theorem all_m_zm_pow_lower_bound {m M n : Nat} (hm : 1 ≤ m) (hM : 2 ≤ M)
    (hcop : ∀ (t d : Nat), 1 ≤ t → t ≤ 2 * m → 0 < d → d < M → (t * d) % M ≠ 0) :
    ∃ A : List (Fin n → Nat),
      PairwiseDistinct A ∧
      IsAPFreeZm m M n A ∧
      (dirichletGridSize m M) ^ n ≤ A.length * (n * (2 * m + 1) ^ (dirichletGridSize m M) + 1) := by
  let L := dirichletGridSize m M
  have hL_le_M : L ≤ M := dirichletGridSize_le_M (by omega)
  have hMp : (0 : Rat) < (M : Rat) := nat_rat_pos (by omega)
  have hMne : (M : Rat) ≠ 0 := nat_rat_ne_zero (by omega)
  -- Build the 1D torus grid list `S = [0/M, 1/M, ..., (L - 1)/M] ⊆ [0, m / (m + 1))`!
  let pt : Nat → Torus 1 := fun j _ => (j : Rat) / (M : Rat)
  let S : List (Torus 1) := (List.range L).map pt
  have hS_len : S.length = L := by simp [S]
  have hS_pd : PairwiseDistinct S := by
    apply pairwiseDistinct_map pt _ (List.range L) (pairwiseDistinct_range L)
    intro a b heq
    have h0 := congrFun heq 0
    simp only [pt] at h0
    have hm1 := congrArg (fun u => u * (M : Rat)) h0
    rw [rat_mul_div_cancel hMne, rat_mul_div_cancel hMne] at hm1
    exact nat_rat_inj hm1
  have hS_sub : ∀ x ∈ S, IntervalBase m x := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
    have hjL : j < L := List.mem_range.mp hj
    have hjM : j < M := Nat.lt_of_lt_of_le hjL hL_le_M
    have hlt_nat : (m + 1) * j < m * M := dirichletGridSize_lt_bound hjL
    have hm1p : (0 : Rat) < ((m + 1 : Nat) : Rat) := nat_rat_pos (by omega)
    have hlt_rat : (j : Rat) / (M : Rat) < (m : Rat) / ((m + 1 : Nat) : Rat) := by
      rw [rat_div_lt_iff hMp]
      have hmul : ((m + 1 : Nat) : Rat) * (j : Rat) < (m : Rat) * (M : Rat) := by
        have hc1 : (((m + 1) * j : Nat) : Rat) = ((m + 1 : Nat) : Rat) * (j : Rat) := by simp [Rat.natCast_mul]
        have hc2 : ((m * M : Nat) : Rat) = (m : Rat) * (M : Rat) := by simp [Rat.natCast_mul]
        rw [← hc1, ← hc2]; exact Rat.natCast_lt_natCast.mpr hlt_nat
      have hinv := rat_mul_lt_mul_of_pos_left (Rat.inv_pos.mpr hm1p) hmul
      have hL1 : ((m + 1 : Nat) : Rat)⁻¹ * (((m + 1 : Nat) : Rat) * (j : Rat)) = (j : Rat) := by
        rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind), Rat.one_mul]
      have hR1 : ((m + 1 : Nat) : Rat)⁻¹ * ((m : Rat) * (M : Rat)) =
          (m : Rat) / ((m + 1 : Nat) : Rat) * (M : Rat) := by
        rw [Rat.div_def]; grind
      rwa [hL1, hR1] at hinv
    exact ⟨⟨rat_div_nonneg (nat_rat_nonneg j) hMp, by rw [rat_div_lt_iff hMp, Rat.one_mul]; exact Rat.natCast_lt_natCast.mpr hjM⟩, hlt_rat⟩
  -- Extract the non-center peeling rank function `rank : Torus 1 → Nat` from Lemma 6.1!
  rcases exists_peeling_rank hm L S hS_len hS_pd hS_sub with ⟨rank, hrank_lt, hrank_ap⟩
  -- Super-exponential coordinate potential `psi j = (2m + 1) ^ (rank (pt j))` and total `Psi v`!
  let psi : Nat → Nat := fun j => (2 * m + 1) ^ (rank (pt j))
  let Psi : (Fin n → Nat) → Nat := fun v => sumFin n (fun i => psi (v i))
  let B : Nat := n * (2 * m + 1) ^ L + 1
  let U := enumBox L n
  have hPsi_lt : ∀ v ∈ U, Psi v < B := by
    intro v hv
    have hcoord : ∀ i : Fin n, psi (v i) ≤ (2 * m + 1) ^ L := by
      intro i
      have hvi : v i < L := mem_enumBox_lt L n v hv i
      have hr : rank (pt (v i)) < L := by
        have := hrank_lt (pt (v i)) (List.mem_map.mpr ⟨v i, List.mem_range.mpr hvi, rfl⟩)
        omega
      exact Nat.pow_le_pow_right (by omega) (Nat.le_of_lt hr)
    have hsum := sumFin_le_of_le hcoord
    rw [sumFin_const] at hsum
    dsimp [Psi, B]; omega
  -- Apply finite pigeonhole on `U = enumBox L n`!
  rcases list_pigeonhole_fiber U Psi B (by omega) hPsi_lt with ⟨val, _, hcard⟩
  let A := U.filter (fun v => decide (Psi v = val))
  refine ⟨A, pairwiseDistinct_filter _ U (pairwiseDistinct_enumBox L n), ⟨?_, ?_⟩, ?_⟩
  · intro v hv i
    exact Nat.lt_of_lt_of_le (mem_enumBox_lt L n v (List.mem_filter.mp hv).1 i) hL_le_M
  · -- Prove `A` is `(2m + 1)`-AP-free in `(ℤ / M ℤ)^n`!
    intro y step V hVA ⟨hy_step, ⟨i0, hi0_ne⟩, hV_ap⟩
    -- Every `V t ∈ A` has `Psi (V t) = val` and `V t i < L`!
    have hV_psi : ∀ t : Fin (2 * m + 1), Psi (V t) = val := fun t =>
      of_decide_eq_true (List.mem_filter.mp (hVA t)).2
    have hV_ltL : ∀ t (i : Fin n), V t i < L := fun t i =>
      mem_enumBox_lt L n (V t) (List.mem_filter.mp (hVA t)).1 i
    -- Prove coordinatewise inequality: `2 * m * psi (V m i) ≤ sumNonCenter m (fun t => psi (V t i))`,
    -- with STRICT `<` whenever `step i ≠ 0`!
    have hcoord_ineq : ∀ i : Fin n,
        2 * m * psi (V ⟨m, by omega⟩ i) ≤ sumNonCenter m (fun t => psi (V t i)) ∧
        (step i ≠ 0 → 2 * m * psi (V ⟨m, by omega⟩ i) < sumNonCenter m (fun t => psi (V t i))) := by
      intro i
      by_cases hsi : step i = 0
      · -- Constant coordinate: every `V t i = y i`, so `sumNonCenter = 2 * m * psi (y i)`!
        have hall_eq : ∀ t : Fin (2 * m + 1), V t i = y i := by
          intro t
          by_cases hge : m ≤ t.val
          · have h1 := (hV_ap i (t.val - m) (by omega)).1
            have ht : (⟨m + (t.val - m), by omega⟩ : Fin (2 * m + 1)) = t := Fin.ext (by dsimp; omega)
            rw [ht, hsi, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt (hy_step i).1] at h1; exact h1
          · have h1 := (hV_ap i (m - t.val) (by omega)).2
            have ht : (⟨m - (m - t.val), by omega⟩ : Fin (2 * m + 1)) = t := Fin.ext (by dsimp; omega)
            rw [ht, hsi, Nat.mul_zero, Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right,
                Nat.mod_eq_of_lt (hy_step i).1] at h1; exact h1
        have hsum : sumNonCenter m (fun t => psi (V t i)) = 2 * m * psi (y i) := by
          have : (fun t => psi (V t i)) = (fun _ => psi (y i)) := by funext t; rw [hall_eq t]
          rw [this, sumNonCenter_const]
        rw [hsum, hall_eq ⟨m, by omega⟩]
        exact ⟨Nat.le_refl _, fun hne => False.elim (hne hsi)⟩
      · -- Nonzero step `step i ≠ 0`: prove `strict <` via `hrank_ap`!
        have hstrict : 2 * m * psi (V ⟨m, by omega⟩ i) < sumNonCenter m (fun t => psi (V t i)) := by
          let seq1 : Fin (2 * m + 1) → Torus 1 := fun t => pt (V t i)
          have hseq1_mem : ∀ t, seq1 t ∈ S := fun t =>
            List.mem_map.mpr ⟨V t i, List.mem_range.mpr (hV_ltL t i), rfl⟩
          have hVm_eq : V ⟨m, by omega⟩ i = y i := by
            have h1 := (hV_ap i 0 (by omega)).1
            simpa [Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt (hy_step i).1] using h1
          have hseq1_ap : IsCenterAP m (pt (y i)) (pt (step i)) seq1 := by
            refine ⟨fun coord => ?_, fun a b hab heq => ?_⟩
            · have hc : coord = 0 := Fin.ext (by omega); subst hc
              refine ⟨⟨rat_div_nonneg (nat_rat_nonneg (y i)) hMp,
                       by rw [rat_div_lt_iff hMp, Rat.one_mul]; exact Rat.natCast_lt_natCast.mpr (hy_step i).1⟩,
                      ⟨rat_div_nonneg (nat_rat_nonneg (step i)) hMp,
                       by rw [rat_div_lt_iff hMp, Rat.one_mul]; exact Rat.natCast_lt_natCast.mpr (hy_step i).2⟩,
                      fun j hj => ?_⟩
              rcases hV_ap i j hj with ⟨hadd, hsub⟩
              constructor
              · simp only [seq1, pt, hadd]
                rw [torusMul_grid (by omega) (hy_step i).2 j,
                    torusAdd_grid (by omega) (hy_step i).1 (Nat.mod_lt _ (by omega))]
                have hmod : (y i + (j * step i) % M) % M = (y i + j * step i) % M := by
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                rw [hmod]
              · simp only [seq1, pt, hsub]
                rw [torusMul_grid (by omega) (hy_step i).2 j,
                    torusSub_grid (by omega) (hy_step i).1 (Nat.mod_lt _ (by omega))]
            · -- Distinctness of `seq1 a ≠ seq1 b` from `hcop`!
              have h0 := congrFun heq 0; simp only [seq1, pt] at h0
              have hm1 := congrArg (fun u => u * (M : Rat)) h0
              rw [rat_mul_div_cancel hMne, rat_mul_div_cancel hMne] at hm1
              have hVeq : V a i = V b i := nat_rat_inj hm1
              -- Rewrite `V c i = (y i + M * m + c.val * step i - m * step i) % M`? Even cleaner:
              -- `((V c i) + m * step i) % M = (y i + c.val * step i) % M`!
              have hmod_c : ∀ c : Fin (2 * m + 1), (V c i + m * step i) % M = (y i + c.val * step i) % M := by
                intro c
                by_cases hge : m ≤ c.val
                · have h1 := (hV_ap i (c.val - m) (by omega)).1
                  have hc' : (⟨m + (c.val - m), by omega⟩ : Fin (2 * m + 1)) = c := Fin.ext (by dsimp; omega)
                  rw [hc'] at h1; rw [h1, Nat.mod_add_mod]
                  have hlin : y i + (c.val - m) * step i + m * step i = y i + c.val * step i := by
                    have : (c.val - m) * step i + m * step i = c.val * step i := by
                      rw [← Nat.add_mul, Nat.sub_add_cancel hge]
                    omega
                  rw [hlin]
                · have h1 := (hV_ap i (m - c.val) (by omega)).2
                  have hc' : (⟨m - (m - c.val), by omega⟩ : Fin (2 * m + 1)) = c := Fin.ext (by dsimp; omega)
                  rw [hc'] at h1; rw [h1, Nat.mod_add_mod]
                  -- Show `((y i + M - ((m - c) * s) % M) + m * s) % M = (y i + c * s) % M`
                  have hlt_r : ((m - c.val) * step i) % M < M := Nat.mod_lt _ (by omega)
                  have hdiv_r := Nat.div_add_mod ((m - c.val) * step i) M
                  have hsplit : m * step i = c.val * step i + (m - c.val) * step i := by
                    rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
                  have hlin : (y i + M - ((m - c.val) * step i) % M) + m * step i =
                      (y i + c.val * step i) + M * (1 + ((m - c.val) * step i) / M) := by
                    rw [hsplit, Nat.mul_add, Nat.mul_one]; omega
                  rw [hlin, Nat.add_mul_mod_self_left]
              have hcongr : (y i + a.val * step i) % M = (y i + b.val * step i) % M := by
                rw [← hmod_c a, ← hmod_c b, hVeq]
              have hdiff_zero : ∀ u v : Nat, u < v → (y i + u * step i) % M = (y i + v * step i) % M →
                  ((v - u) * step i) % M = 0 := by
                intro u v huv hm_eq
                have hlin : y i + v * step i = (y i + u * step i) + (v - u) * step i := by
                  have : u * step i + (v - u) * step i = v * step i := by
                    rw [← Nat.add_mul, Nat.add_sub_cancel' (Nat.le_of_lt huv)]
                  omega
                rw [hlin] at hm_eq
                have h2 : ((y i + u * step i) % M + ((v - u) * step i) % M) % M = (y i + u * step i) % M := by
                  rw [← Nat.add_mod, ← hm_eq]
                have hA := Nat.mod_lt (y i + u * step i) (show 0 < M by omega)
                have hB := Nat.mod_lt ((v - u) * step i) (show 0 < M by omega)
                by_cases hs : (y i + u * step i) % M + ((v - u) * step i) % M < M
                · rw [Nat.mod_eq_of_lt hs] at h2; omega
                · have h3 : ((y i + u * step i) % M + ((v - u) * step i) % M) % M =
                      (y i + u * step i) % M + ((v - u) * step i) % M - M := by
                    let s := (y i + u * step i) % M + ((v - u) * step i) % M
                    have hsplit : s = M + (s - M) := by omega
                    have hlt_s : s - M < M := by omega
                    calc s % M = (M + (s - M)) % M := by rw [← hsplit]
                      _ = (s - M) % M := Nat.add_mod_left M (s - M)
                      _ = s - M := Nat.mod_eq_of_lt hlt_s
                  rw [h3] at h2; omega
              by_cases hlt : a.val < b.val
              · exact hcop (b.val - a.val) (step i) (by omega) (by omega) (by omega) (hy_step i).2
                  (hdiff_zero a.val b.val hlt hcongr)
              · have hgt : b.val < a.val := by apply Classical.byContradiction; intro h; exact hab (Fin.ext (by omega))
                exact hcop (a.val - b.val) (step i) (by omega) (by omega) (by omega) (hy_step i).2
                  (hdiff_zero b.val a.val hgt hcongr.symm)
          -- Extract `t ≠ m` with `rank (pt (y i)) < rank (pt (V t i))`!
          rcases hrank_ap (pt (y i)) (pt (step i)) seq1 hseq1_mem hseq1_ap with ⟨t, htm, hrlt⟩
          have hpow_ge : (2 * m + 1) * psi (y i) ≤ psi (V t i) := by
            dsimp [psi]
            have hle1 : rank (pt (y i)) + 1 ≤ rank (pt (V t i)) := hrlt
            have h1 : (2 * m + 1) ^ (rank (pt (y i)) + 1) ≤ (2 * m + 1) ^ (rank (pt (V t i))) :=
              Nat.pow_le_pow_right (by omega) hle1
            rw [Nat.pow_succ, Nat.mul_comm] at h1
            exact h1
          have hpsi_pos : 0 < psi (y i) := Nat.pow_pos (by omega)
          have hsingle_le : psi (V t i) ≤ sumNonCenter m (fun s => psi (V s i)) := by
            unfold sumNonCenter
            have h1 := sumFin_ge_single (fun s : Fin (2 * m + 1) => if s.val = m then 0 else psi (V s i)) t
            simpa [htm] using h1
          rw [hVm_eq]
          have hmul_lt : 2 * m * psi (y i) < (2 * m + 1) * psi (y i) := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          omega
        exact ⟨Nat.le_of_lt hstrict, fun _ => hstrict⟩
    -- Now sum `hcoord_ineq` over all coordinates `i : Fin n`!
    have hsum_strict :
        sumFin n (fun i => 2 * m * psi (V ⟨m, by omega⟩ i)) <
        sumFin n (fun i => sumNonCenter m (fun t => psi (V t i))) :=
      sumFin_lt_of_le_exists_lt (fun i => (hcoord_ineq i).1) ⟨i0, (hcoord_ineq i0).2 hi0_ne⟩
    -- Compute LHS = `2 * m * val` and RHS = `2 * m * val` -> CONTRADICTION!
    have hLHS : sumFin n (fun i => 2 * m * psi (V ⟨m, by omega⟩ i)) = 2 * m * val := by
      have hfac : ∀ (N : Nat) (g : Fin N → Nat), sumFin N (fun i => 2 * m * g i) = 2 * m * sumFin N g := by
        intro N; induction N with
        | zero => intro _; simp [sumFin]
        | succ N ih => intro g; simp only [sumFin, ih, Nat.mul_add]
      rw [hfac, ← hV_psi ⟨m, by omega⟩]
    have hRHS : sumFin n (fun i => sumNonCenter m (fun t => psi (V t i))) = 2 * m * val := by
      unfold sumNonCenter
      rw [sumFin_swap]
      have hinner : (fun t : Fin (2 * m + 1) => sumFin n (fun i => if t.val = m then 0 else psi (V t i))) =
          (fun t : Fin (2 * m + 1) => if t.val = m then 0 else val) := by
        funext t
        by_cases htm : t.val = m
        · simp only [htm, ↓reduceIte]; rw [sumFin_const]; simp
        · simp only [htm, ↓reduceIte]; exact hV_psi t
      rw [hinner]
      exact sumNonCenter_const m val
    rw [hLHS, hRHS] at hsum_strict
    omega
  · rw [← length_enumBox L n]; exact hcard

/-! ## Section 7. Concrete Non-Vacuity & Tamper Verification Instances -/

/-- Concrete `m = 2, M = 7` (`5`-AP-free in `𝔽_7^n` with base `L = 5`, beating `4^n`!). -/
theorem concrete_F7_5ap_lower (n : Nat) :
    ∃ A : List (Fin n → Nat),
      PairwiseDistinct A ∧ IsAPFreeZm 2 7 n A ∧
      5 ^ n ≤ A.length * (n * 5 ^ 5 + 1) := by
  have hcop : ∀ t d : Nat, 1 ≤ t → t ≤ 4 → 0 < d → d < 7 → (t * d) % 7 ≠ 0 := by
    intro t d ht1 ht2 hd1 hd2
    have ht : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
    rcases ht with rfl | rfl | rfl | rfl <;> omega
  have h := all_m_zm_pow_lower_bound (m := 2) (M := 7) (n := n) (by omega) (by omega) hcop
  simpa [dirichletGridSize] using h

/-- Concrete `m = 2, M = 11` (`5`-AP-free in `𝔽_11^n` with base `L = 8`, beating single-coordinate `7^n`!). -/
theorem concrete_F11_5ap_lower (n : Nat) :
    ∃ A : List (Fin n → Nat),
      PairwiseDistinct A ∧ IsAPFreeZm 2 11 n A ∧
      8 ^ n ≤ A.length * (n * 5 ^ 8 + 1) := by
  have hcop : ∀ t d : Nat, 1 ≤ t → t ≤ 4 → 0 < d → d < 11 → (t * d) % 11 ≠ 0 := by
    intro t d ht1 ht2 hd1 hd2
    have ht : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
    rcases ht with rfl | rfl | rfl | rfl <;> omega
  have h := all_m_zm_pow_lower_bound (m := 2) (M := 11) (n := n) (by omega) (by omega) hcop
  simpa [dirichletGridSize] using h

/-- Concrete `m = 3, M = 11` (`7`-AP-free in `𝔽_11^n` with base `L = 9`, `9/11 ≈ 0.818 > 3/4`!). -/
theorem concrete_F11_7ap_lower (n : Nat) :
    ∃ A : List (Fin n → Nat),
      PairwiseDistinct A ∧ IsAPFreeZm 3 11 n A ∧
      9 ^ n ≤ A.length * (n * 7 ^ 9 + 1) := by
  have hcop : ∀ t d : Nat, 1 ≤ t → t ≤ 6 → 0 < d → d < 11 → (t * d) % 11 ≠ 0 := by
    intro t d ht1 ht2 hd1 hd2
    have ht : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by omega
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have h := all_m_zm_pow_lower_bound (m := 3) (M := 11) (n := n) (by omega) (by omega) hcop
  simpa [dirichletGridSize] using h

end AllKReducibleTowers
