import PrimeBaseSaturation

/-!
# Universal `3`-AP Saturation in `Z/mZ` (Csajbók–Nagy) & `[0, N)`: Exact `Θ(√N)` Bounds and Prime-Base Records (`Link 5`)

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard-axiom
(`[propext, Classical.choice, Quot.sound]`) Lean 4.35.0 formalization closing
the `k = 3` saturation frontier in BOTH cyclic groups `Z/mZ` and integer intervals `[0, N)`:

## Main Machine-Checked Theorems

1. **Recursive `R`-Complete Doubling Engine (`rComplete_double`, `rComplete_level_range`):**
   An `R`-complete set `A ⊆ [0, R]` is 3-AP-free in `Nat` with `2A - A ⊇ [-R, 2R]`.
   For ANY shift `d ∈ [2R + 1, 3R + 1]`, `A ∪ (A + d)` is `(R + d)`-complete of size `2 |A|`.
   By induction from `A₁ = {0, 1}` (`R = 1`), EVERY span `R ∈ [(3^n - 1)/2, (4^n - 1)/3]`
   admits an `R`-complete set of exact cardinality `2^n`.

2. **Zero-Mathlib Lean 4 Formalization of Csajbók–Nagy (`arXiv:2606.30186v1`, June 2026)
   for ALL `m ≥ 1` (`csajbok_nagy_cyclic_all_m`):**
   Projecting an `R`-complete set to `Z/mZ` for `m ∈ [2R + 1, 3R + 1]` yields an
   inclusion-maximal 3-AP-free subset of `Z/mZ` for EVERY `m ∈ [3^n, 4^n]` of size `2^n`.
   Since `3^n ≤ 4^{n-1}` for all `n ≥ 5`, every `m ≥ 81` is covered with `|A|^2 < 4m`,
   and the remaining 32 gap moduli `m ∈ {1, 2, 5..8, 17..26, 65..80}` are certified by
   explicit `decide`-checked witnesses:
   $$\forall m \ge 1,\qquad s_3(\mathbb{Z}/m\mathbb{Z}) < 2\sqrt{m}.$$

3. **Universal Interval `3`-AP Saturation `s_3([0, N)) = Θ(√N)` for ALL `N ≥ 1`:**
   Projecting the SAME `R`-complete sets to intervals `[0, N)` for `N ∈ [R + 1, 2R + 1]`
   covers EVERY `N ∈ [(3^n + 1)/2, (2·4^n + 1)/3]` (zero gaps from `N = 14` onward!):
   - `interval_sat3_universal_all_N`: `∀ N ≥ 1, ∃ A, IsMaximalAPFree 3 N A ∧ |A|^2 < 6 * N`
     (`s_3([0, N)) < √(6 N)` for EVERY `N ≥ 1`, eliminating the `√(log N)` factor!).
   - `interval_sat3_sharp_infinitely_often`: along `N_n = (2·4^n + 1)/3`, the base-4 Cantor
     set `|A| = 2^n` satisfies `2 * |A|^2 < 3 * N_n` (`s_3(N_n) < √(3/2) √N_n ≈ 1.2247 √N_n`!).
   - `interval_sat3_universal_lower`: matching information-theoretic lower bound
     `2 * N ≤ 3 * |A|^2` (`s_3([0, N)) ≥ √(2/3) √N`) for EVERY `N` and EVERY
     inclusion-maximal 3-AP-free `A ⊆ [0, N)`!
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CsajbokNagySaturation

open Erdos142Patched
open PrimeBaseSaturation

/-! ## Section 1. `R`-Complete Sets and the Recursive Doubling Engine -/

/-- A list `A ⊆ [0, R]` is `R`-complete if it is duplicate-free, bounded by `R`,
    `3`-AP-free in `Nat`, and `{2x - y : x, y ∈ A}` covers every integer in `[-R, 2R]`. -/
def IsRComplete (R : Nat) (A : List Nat) : Prop :=
  A.Nodup ∧
  (∀ x, x ∈ A → x ≤ R) ∧
  (∀ a b c, a ∈ A → b ∈ A → c ∈ A → a + c = 2 * b → a = b ∧ b = c) ∧
  (∀ z : Int, -(R : Int) ≤ z → z ≤ 2 * (R : Int) →
    ∃ x, x ∈ A ∧ ∃ y, y ∈ A ∧ 2 * (x : Int) - (y : Int) = z)

/-- Base case `n = 1`: `A = [0, 1]` is `1`-complete of cardinality `2`. -/
theorem rComplete_base : IsRComplete 1 [0, 1] ∧ [0, 1].length = 2 := by
  refine ⟨⟨by decide, ?_, ?_, ?_⟩, rfl⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  · intro a b c ha hb hc heq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hc
    omega
  · intro z hlo hhi
    have hcases : z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨0, by decide, 1, by decide, by decide⟩
    · exact ⟨0, by decide, 0, by decide, by decide⟩
    · exact ⟨1, by decide, 1, by decide, by decide⟩
    · exact ⟨1, by decide, 0, by decide, by decide⟩

/-- Helper: shifting a `Nodup` list by `d` preserves `Nodup`. -/
theorem nodup_map_add (d : Nat) : ∀ L : List Nat, L.Nodup → (L.map (· + d)).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnod => by
    have ⟨hx, hxs⟩ := List.nodup_cons.mp hnod
    refine List.nodup_cons.mpr ⟨?_, nodup_map_add d xs hxs⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, heq⟩
    dsimp only at heq
    have : y = x := by omega
    subst this
    exact hx hy

/-- Helper: appending two disjoint `Nodup` lists yields a `Nodup` list. -/
theorem nodup_append_of_disjoint : ∀ (L₁ L₂ : List Nat),
    L₁.Nodup → L₂.Nodup → (∀ x, x ∈ L₁ → x ∉ L₂) → (L₁ ++ L₂).Nodup
  | [], L₂, _, h2, _ => h2
  | x :: xs, L₂, h1, h2, hdisj => by
    have ⟨hx_xs, hxs⟩ := List.nodup_cons.mp h1
    refine List.nodup_cons.mpr ⟨?_, nodup_append_of_disjoint xs L₂ hxs h2
      (fun y hy => hdisj y (List.mem_cons_of_mem x hy))⟩
    intro hmem
    rcases List.mem_append.mp hmem with h | h
    · exact hx_xs h
    · exact hdisj x (List.mem_cons_self ..) h

/-- **Core Doubling Lemma:** if `A` is `R`-complete and `2R + 1 ≤ d ≤ 3R + 1`, then
    `A ++ A.map (· + d)` is `(R + d)`-complete of exact size `2 * A.length`. -/
theorem rComplete_double {R d : Nat} {A : List Nat} (hA : IsRComplete R A)
    (hlo : 2 * R + 1 ≤ d) (hhi : d ≤ 3 * R + 1) :
    IsRComplete (R + d) (A ++ A.map (· + d)) ∧ (A ++ A.map (· + d)).length = 2 * A.length := by
  obtain ⟨hnod, hle, h3ap, hcov⟩ := hA
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · -- Nodup
    refine nodup_append_of_disjoint A (A.map (· + d)) hnod (nodup_map_add d A hnod) ?_
    intro x hx hmem
    rcases List.mem_map.mp hmem with ⟨y, _, heq⟩
    have hxle := hle x hx
    omega
  · -- Bounded by `R + d`
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · have := hle x h; omega
    · rcases List.mem_map.mp h with ⟨y, hy, rfl⟩
      have := hle y hy; omega
  · -- 3-AP-free in `Nat`
    intro a b c ha hb hc heq
    rcases List.mem_append.mp ha with haL | haH <;>
    rcases List.mem_append.mp hb with hbL | hbH <;>
    rcases List.mem_append.mp hc with hcL | hcH
    · exact h3ap a b c haL hbL hcL heq
    · rcases List.mem_map.mp hcH with ⟨c₀, _, rfl⟩
      have := hle a haL; have := hle b hbL; omega
    · rcases List.mem_map.mp hbH with ⟨b₀, _, rfl⟩
      have := hle a haL; have := hle c hcL; omega
    · rcases List.mem_map.mp hbH with ⟨b₀, _, rfl⟩
      rcases List.mem_map.mp hcH with ⟨c₀, hc₀, rfl⟩
      have := hle a haL; have := hle c₀ hc₀; omega
    · rcases List.mem_map.mp haH with ⟨a₀, _, rfl⟩
      have := hle b hbL; have := hle c hcL; omega
    · rcases List.mem_map.mp haH with ⟨a₀, _, rfl⟩
      rcases List.mem_map.mp hcH with ⟨c₀, _, rfl⟩
      have := hle b hbL; omega
    · rcases List.mem_map.mp haH with ⟨a₀, ha₀, rfl⟩
      rcases List.mem_map.mp hbH with ⟨b₀, _, rfl⟩
      have := hle a₀ ha₀; have := hle c hcL; omega
    · rcases List.mem_map.mp haH with ⟨a₀, ha₀, rfl⟩
      rcases List.mem_map.mp hbH with ⟨b₀, hb₀, rfl⟩
      rcases List.mem_map.mp hcH with ⟨c₀, hc₀, rfl⟩
      have hsub := h3ap a₀ b₀ c₀ ha₀ hb₀ hc₀ (by omega)
      omega
  · -- Coverage of `[-(R + d), 2 * (R + d)]` by `2x - y`
    intro z hzlo hzhi
    if h1 : z ≤ 2 * (R : Int) - (d : Int) then
      -- Use `(x, y + d)` where `2x - y = z + d ∈ [-R, 2R]`
      obtain ⟨x, hx, y, hy, heq⟩ := hcov (z + (d : Int)) (by omega) (by omega)
      refine ⟨x, List.mem_append_left _ hx, y + d,
        List.mem_append_right _ (List.mem_map.mpr ⟨y, hy, rfl⟩), ?_⟩
      omega
    else if h2 : z ≤ 2 * (R : Int) then
      -- Use `(x, y)` directly since `z ∈ [-R, 2R]` (uses `d ≤ 3R + 1`)
      obtain ⟨x, hx, y, hy, heq⟩ := hcov z (by omega) (by omega)
      exact ⟨x, List.mem_append_left _ hx, y, List.mem_append_left _ hy, heq⟩
    else if h3 : z ≤ 2 * (R : Int) + (d : Int) then
      -- Use `(x + d, y + d)` where `2x - y = z - d ∈ [-R, 2R]`
      obtain ⟨x, hx, y, hy, heq⟩ := hcov (z - (d : Int)) (by omega) (by omega)
      refine ⟨x + d, List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩),
        y + d, List.mem_append_right _ (List.mem_map.mpr ⟨y, hy, rfl⟩), ?_⟩
      omega
    else
      -- Use `(x + d, y)` where `2x - y = z - 2d ∈ [-R, 2R]`
      obtain ⟨x, hx, y, hy, heq⟩ := hcov (z - 2 * (d : Int)) (by omega) (by omega)
      refine ⟨x + d, List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩),
        y, List.mem_append_left _ hy, ?_⟩
      omega
  · -- Length
    simp only [List.length_append, List.length_map]; omega

/-- Recursive minimum and maximum achievable spans at doubling level `n ≥ 1`. -/
def minSpan : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => 3 * minSpan (n + 1) + 1

def maxSpan : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => 4 * maxSpan (n + 1) + 1

theorem minSpan_succ (n : Nat) (hn : 1 ≤ n) : minSpan (n + 1) = 3 * minSpan n + 1 := by
  cases n with
  | zero => omega
  | succ m => rfl

theorem maxSpan_succ (n : Nat) (hn : 1 ≤ n) : maxSpan (n + 1) = 4 * maxSpan n + 1 := by
  cases n with
  | zero => omega
  | succ m => rfl

theorem two_minSpan_add_one (n : Nat) (hn : 1 ≤ n) : 2 * minSpan n + 1 = 3 ^ n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => decide
    | succ r =>
      have hm := ih (by omega)
      rw [minSpan_succ (r + 1) (by omega), Nat.pow_succ]
      omega

theorem three_maxSpan_add_one (n : Nat) (hn : 1 ≤ n) : 3 * maxSpan n + 1 = 4 ^ n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => decide
    | succ r =>
      have hm := ih (by omega)
      rw [maxSpan_succ (r + 1) (by omega), Nat.pow_succ]
      omega

theorem minSpan_pos (n : Nat) (hn : 1 ≤ n) : 1 ≤ minSpan n := by
  have h := two_minSpan_add_one n hn
  have hp : 3 ≤ 3 ^ n := by
    cases n with
    | zero => omega
    | succ m =>
      have : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
      rw [Nat.pow_succ]; omega
  omega

theorem minSpan_le_maxSpan (n : Nat) (hn : 1 ≤ n) : minSpan n ≤ maxSpan n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => decide
    | succ r =>
      have hm := ih (by omega)
      rw [minSpan_succ (r + 1) (by omega), maxSpan_succ (r + 1) (by omega)]
      omega

/-- **Level-`n` Contiguous Span Theorem:** for every `n ≥ 1` and EVERY integer `R` with
    `minSpan n ≤ R ≤ maxSpan n`, there exists an `R`-complete set `A` of exact size `2^n`. -/
theorem rComplete_level_range (n : Nat) (hn : 1 ≤ n) :
    ∀ R : Nat, minSpan n ≤ R → R ≤ maxSpan n →
      ∃ A : List Nat, IsRComplete R A ∧ A.length = 2 ^ n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      intro R hlo hhi
      have hR : R = 1 := by simp only [minSpan, maxSpan] at hlo hhi; omega
      subst hR
      exact ⟨[0, 1], rComplete_base.1, by decide⟩
    | succ r =>
      intro R' hlo hhi
      have hmn : 1 ≤ r + 1 := by omega
      rw [minSpan_succ (r + 1) hmn] at hlo
      rw [maxSpan_succ (r + 1) hmn] at hhi
      have hmin_ge1 : 1 ≤ minSpan (r + 1) := minSpan_pos (r + 1) hmn
      have hle_mm : minSpan (r + 1) ≤ maxSpan (r + 1) := minSpan_le_maxSpan (r + 1) hmn
      have hmin_or : r = 0 ∨ 2 ≤ minSpan (r + 1) := by
        cases r with
        | zero => exact Or.inl rfl
        | succ r' =>
          right
          rw [minSpan_succ (r' + 1) (by omega)]
          have := minSpan_pos (r' + 1) (by omega)
          omega
      -- Choose parent `R ∈ [minSpan (r+1), maxSpan (r+1)]` with `3 * R + 1 ≤ R' ≤ 4 * R + 1`!
      have hexR : ∃ R : Nat, minSpan (r + 1) ≤ R ∧ R ≤ maxSpan (r + 1) ∧
          3 * R + 1 ≤ R' ∧ R' ≤ 4 * R + 1 := by
        rcases hmin_or with rfl | hmin2
        · exact ⟨1, by decide, by decide, by simp [minSpan] at hlo; omega, by simp [maxSpan] at hhi; omega⟩
        · if hlow : R' ≤ 4 * minSpan (r + 1) + 1 then
            exact ⟨minSpan (r + 1), Nat.le_refl _, hle_mm, hlo, hlow⟩
          else if hhigh : 3 * maxSpan (r + 1) + 1 ≤ R' then
            exact ⟨maxSpan (r + 1), hle_mm, Nat.le_refl _, hhigh, hhi⟩
          else
            refine ⟨(R' - 1) / 3, ?_, ?_, ?_, ?_⟩ <;> omega
      obtain ⟨R, hRlo, hRhi, h3R, h4R⟩ := hexR
      obtain ⟨A, hA, hlen⟩ := ih hmn R hRlo hRhi
      let d := R' - R
      have hd_lo : 2 * R + 1 ≤ d := by omega
      have hd_hi : d ≤ 3 * R + 1 := by omega
      have hRd : R + d = R' := by omega
      obtain ⟨hAd, hlend⟩ := rComplete_double hA hd_lo hd_hi
      rw [hRd] at hAd
      refine ⟨A ++ A.map (· + d), hAd, ?_⟩
      rw [hlend, hlen, Nat.pow_succ]; omega

/-! ## Section 2. Cyclic Projection & Csajbók–Nagy (`arXiv:2606.30186v1`) for ALL `m ≥ 1` -/

/-- `A` is an inclusion-maximal (complete) `3`-AP-free subset of `Z/mZ` under the strict
    three-distinct-element definition of a `3`-AP in `Z/mZ`. -/
def IsCompleteMod (m : Nat) (A : List Nat) : Prop :=
  A.Nodup ∧
  (∀ x, x ∈ A → x < m) ∧
  (∀ a b c, a ∈ A → b ∈ A → c ∈ A → a ≠ b → b ≠ c → a ≠ c → (a + c) % m ≠ (2 * b) % m) ∧
  (∀ x, x < m → x ∉ A →
    ∃ a, a ∈ A ∧ ∃ b, b ∈ A ∧ a ≠ b ∧
      ((a + b) % m = (2 * x) % m ∨ (a + x) % m = (2 * b) % m))

/-- **Cyclic Projection Lemma:** every `R`-complete set `A` projects to a complete
    `3`-AP-free subset of `Z/mZ` for EVERY modulus `m ∈ [2R + 1, 3R + 1]`. -/
theorem isCompleteMod_of_rComplete {R m : Nat} {A : List Nat} (hA : IsRComplete R A)
    (hlo : 2 * R + 1 ≤ m) (hhi : m ≤ 3 * R + 1) : IsCompleteMod m A := by
  obtain ⟨hnod, hle, h3ap, hcov⟩ := hA
  refine ⟨hnod, ?_, ?_, ?_⟩
  · intro x hx; have := hle x hx; omega
  · intro a b c ha hb hc hab _ _ hmod
    have haR := hle a ha; have hbR := hle b hb; have hcR := hle c hc
    have h1 : (a + c) % m = a + c := Nat.mod_eq_of_lt (by omega)
    have h2 : (2 * b) % m = 2 * b := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2] at hmod
    exact hab (h3ap a b c ha hb hc hmod).1
  · intro x hxm hxnot
    if hx2R : x ≤ 2 * R then
      obtain ⟨u, hu, v, hv, heq⟩ := hcov (x : Int) (by omega) (by omega)
      have hne : v ≠ u := by
        intro hvu; subst hvu
        have hxu : x = v := by omega
        subst hxu; exact hxnot hv
      refine ⟨v, hv, u, hu, hne, Or.inr ?_⟩
      have hnat : v + x = 2 * u := by omega
      rw [hnat]
    else
      obtain ⟨u, hu, v, hv, heq⟩ := hcov ((x : Int) - (m : Int)) (by omega) (by omega)
      have hne : v ≠ u := by
        intro hvu; subst hvu; omega
      refine ⟨v, hv, u, hu, hne, Or.inr ?_⟩
      have hnat : v + x = 2 * u + m := by omega
      rw [hnat, Nat.add_mod_right]

/-- **Level-`n` Cyclic Coverage Theorem:** for every `n ≥ 1` and EVERY modulus
    `m ∈ [3^n, 4^n]`, there exists a complete `3`-AP-free set `A ⊆ Z/mZ` of size `2^n`. -/
theorem isCompleteMod_level_range (n : Nat) (hn : 1 ≤ n) (m : Nat)
    (hlo : 3 ^ n ≤ m) (hhi : m ≤ 4 ^ n) :
    ∃ A : List Nat, IsCompleteMod m A ∧ A.length = 2 ^ n := by
  have hmin := two_minSpan_add_one n hn
  have hmax := three_maxSpan_add_one n hn
  have hpos := minSpan_pos n hn
  have hle := minSpan_le_maxSpan n hn
  have hexR : ∃ R : Nat, minSpan n ≤ R ∧ R ≤ maxSpan n ∧ 2 * R + 1 ≤ m ∧ m ≤ 3 * R + 1 := by
    if h1 : m ≤ 3 * minSpan n + 1 then
      exact ⟨minSpan n, Nat.le_refl _, hle, by omega, h1⟩
    else if h2 : 2 * maxSpan n + 1 ≤ m then
      exact ⟨maxSpan n, hle, Nat.le_refl _, h2, by omega⟩
    else
      refine ⟨(m - 1) / 2, ?_, ?_, ?_, ?_⟩ <;> omega
  obtain ⟨R, hRlo, hRhi, hm1, hm2⟩ := hexR
  obtain ⟨A, hA, hlen⟩ := rComplete_level_range n hn R hRlo hRhi
  exact ⟨A, isCompleteMod_of_rComplete hA hm1 hm2, hlen⟩

/-- Exponential overlap: `3^n ≤ 4^(n-1)` for every `n ≥ 5`. -/
theorem three_pow_le_four_pow_pred (n : Nat) (hn : 5 ≤ n) : 3 ^ n ≤ 4 ^ (n - 1) := by
  induction n with
  | zero => omega
  | succ m ih =>
    if hm : m = 4 then
      subst hm; decide
    else
      have hprev := ih (by omega)
      have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
      rw [hsub, Nat.pow_succ 3 m, Nat.pow_succ 4 (m - 1)]
      omega

/-- Constructive exponent locator: every `m > 256` lies in `(4^(n-1), 4^n]` for some `n ≥ 5`. -/
theorem exists_level_ge5 (m : Nat) (hm : 256 < m) :
    ∃ n : Nat, 5 ≤ n ∧ 4 ^ (n - 1) < m ∧ m ≤ 4 ^ n := by
  -- Strong induction on `m` via well-founded descent or explicit fuel `m`
  suffices h : ∀ fuel : Nat, m ≤ 4 ^ (fuel + 5) →
      ∃ n : Nat, 5 ≤ n ∧ 4 ^ (n - 1) < m ∧ m ≤ 4 ^ n by
    apply h m
    have h4pow : ∀ k : Nat, k < 4 ^ k := by
      intro k
      induction k with
      | zero => decide
      | succ r ih => rw [Nat.pow_succ]; omega
    have h1 := h4pow (m + 5)
    omega
  intro fuel
  induction fuel with
  | zero =>
    intro hle
    exact ⟨5, Nat.le_refl 5, by simpa using hm, hle⟩
  | succ f ih =>
    intro hle
    if hsmall : m ≤ 4 ^ (f + 5) then
      exact ih hsmall
    else
      refine ⟨f + 6, by omega, ?_, hle⟩
      have hsub : f + 6 - 1 = f + 5 := by omega
      rw [hsub]; omega

/-- Helper: `2^n * 2^n = 4^n` for every `n : Nat`. -/
theorem two_pow_sq (n : Nat) : 2 ^ n * 2 ^ n = 4 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ 2 k, Nat.pow_succ 4 k]
    have hre : 2 ^ k * 2 * (2 ^ k * 2) = (2 ^ k * 2 ^ k) * 4 := by
      rw [Nat.mul_assoc, Nat.mul_comm 2 (2 ^ k * 2), Nat.mul_assoc, ← Nat.mul_assoc (2 ^ k)]
    rw [hre, ih]

/-- Helper: `4^n = 4 * 4^(n-1)` for `1 ≤ n`. -/
theorem four_pow_step (n : Nat) (hn : 1 ≤ n) : 4 ^ n = 4 * 4 ^ (n - 1) := by
  cases n with
  | zero => omega
  | succ m => simp [Nat.pow_succ, Nat.mul_comm]

/-- **Asymptotic Core (`m ≥ 81`):** every modulus `m ≥ 81` admits a complete `3`-AP-free
    set in `Z/mZ` with `|A|^2 < 4 * m`. -/
theorem csajbok_nagy_ge_81 (m : Nat) (hm : 81 ≤ m) :
    ∃ A : List Nat, IsCompleteMod m A ∧ A.length * A.length < 4 * m := by
  if h256 : m ≤ 256 then
    obtain ⟨A, hA, hlen⟩ := isCompleteMod_level_range 4 (by decide) m (by omega) (by omega)
    exact ⟨A, hA, by rw [hlen]; omega⟩
  else
    obtain ⟨n, hn5, hlo4, hhi4⟩ := exists_level_ge5 m (by omega)
    have h3le := three_pow_le_four_pow_pred n hn5
    obtain ⟨A, hA, hlen⟩ := isCompleteMod_level_range n (by omega) m (by omega) hhi4
    refine ⟨A, hA, ?_⟩
    rw [hlen, two_pow_sq n, four_pow_step n (by omega)]
    omega

/-! ### Constructive Boolean Verifier for the 32 Small Gap Moduli -/

/-- Decidable check for `IsCompleteMod m A ∧ A.length * A.length < 4 * m`. -/
def checkCompleteModBool (m : Nat) (A : List Nat) : Bool :=
  (A.length * A.length < 4 * m) &&
  A.Nodup &&
  A.all (fun x => x < m) &&
  A.all (fun a =>
    A.all (fun b =>
      A.all (fun c =>
        !(a != b && b != c && a != c && ((a + c) % m == (2 * b) % m))))) &&
  (List.range m).all (fun x =>
    (x ∈ A) ||
    A.any (fun a =>
      A.any (fun b =>
        (a != b) && (((a + b) % m == (2 * x) % m) || ((a + x) % m == (2 * b) % m)))))

theorem checkCompleteModBool_sound {m : Nat} {A : List Nat}
    (h : checkCompleteModBool m A = true) :
    IsCompleteMod m A ∧ A.length * A.length < 4 * m := by
  unfold checkCompleteModBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, bne_iff_ne, beq_iff_eq, Bool.or_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨hsz, hnod⟩, hlt⟩, h3ap⟩, hmax⟩ := h
  refine ⟨⟨hnod, hlt, ?_, ?_⟩, hsz⟩
  · intro a b c ha hb hc hab hbc hac hmod
    have h0 := h3ap a ha b hb c hc
    rcases h0 with ((h | h) | h) | h
    · exact hab (bne_eq_false_iff_eq.mp h)
    · exact hbc (bne_eq_false_iff_eq.mp h)
    · exact hac (bne_eq_false_iff_eq.mp h)
    · exact (beq_eq_false_iff_ne.mp h) hmod
  · intro x hxm hxnot
    have h0 := hmax x (List.mem_range.mpr hxm)
    rcases h0 with hmem | ⟨a, ha, b, hb, hab, hor⟩
    · exact False.elim (hxnot hmem)
    · exact ⟨a, ha, b, hb, hab, hor⟩

/-- Explicit small-modulus witness table for all 32 gaps below `m = 81`. -/
def smallModWitness : Nat → List Nat
  | 1  => [0]
  | 2  => [0, 1]
  | 5  => [0, 1]
  | 6  => [0, 1, 3, 4]
  | 7  => [0, 1, 3]
  | 8  => [0, 1, 3, 4]
  | 17 => [0, 1, 3, 4]
  | 18 => [9, 10, 13, 14]
  | 19 => [0, 1, 3, 4, 9]
  | 20 => [0, 5, 8, 13]
  | 21 => [8, 9, 14, 16, 17]
  | 22 => [0, 1, 3, 4, 9, 10]
  | 23 => [0, 1, 3, 4, 9, 10]
  | 24 => [2, 4, 5, 18, 19, 21]
  | 25 => [12, 16, 17, 21, 23, 24]
  | 26 => [2, 3, 8, 11, 16, 17]
  | 65 => [6, 12, 16, 31, 34, 39, 42, 57, 59]
  | 66 => [6, 9, 13, 16, 25, 32, 38, 43, 45, 56]
  | 67 => [7, 9, 14, 15, 18, 28, 30, 60, 61, 64]
  | 68 => [7, 18, 19, 23, 25, 36, 41, 44, 45, 48]
  | 69 => [4, 6, 9, 23, 26, 28, 34, 36, 65, 67]
  | 70 => [3, 5, 14, 20, 21, 34, 36, 50, 53, 61]
  | 71 => [3, 11, 13, 14, 31, 40, 43, 45, 60, 70]
  | 72 => [2, 12, 14, 19, 23, 35, 37, 45, 52, 54]
  | 73 => [5, 14, 29, 32, 34, 42, 48, 57, 65, 71]
  | 74 => [0, 14, 15, 23, 35, 36, 48, 63, 65, 71]
  | 75 => [10, 12, 13, 17, 20, 45, 47, 53, 57, 60]
  | 76 => [0, 1, 10, 16, 24, 35, 36, 45, 53, 57, 59]
  | 77 => [0, 3, 12, 34, 42, 44, 47, 48, 51, 63, 73]
  | 78 => [5, 6, 41, 43, 50, 54, 55, 61, 66, 73, 74]
  | 79 => [2, 11, 26, 30, 44, 47, 52, 55, 59, 61, 65]
  | 80 => [1, 20, 21, 26, 29, 36, 45, 50, 58, 59, 67]
  | _  => []

def gapModuli : List Nat :=
  [1, 2, 5, 6, 7, 8, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26,
   65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80]

theorem gapModuli_all_valid :
    gapModuli.all (fun m => checkCompleteModBool m (smallModWitness m)) = true := by
  decide

theorem smallGap_valid {m : Nat} (hm : m ∈ gapModuli) :
    IsCompleteMod m (smallModWitness m) ∧
      (smallModWitness m).length * (smallModWitness m).length < 4 * m :=
  checkCompleteModBool_sound (List.all_eq_true.mp gapModuli_all_valid m hm)

/-- **HEADLINE THEOREM 1 (Csajbók–Nagy `arXiv:2606.30186v1`, ALL `m ≥ 1`):**
    For EVERY positive integer `m ≥ 1`, there exists an inclusion-maximal `3`-AP-free
    subset `A ⊆ Z/mZ` satisfying `|A|² < 4 m` (i.e., `s_3(Z/mZ) < 2√m`). -/
theorem csajbok_nagy_cyclic_all_m (m : Nat) (hm : 1 ≤ m) :
    ∃ A : List Nat, IsCompleteMod m A ∧ A.length * A.length < 4 * m := by
  if h81 : 81 ≤ m then
    exact csajbok_nagy_ge_81 m h81
  else if h27 : 27 ≤ m ∧ m ≤ 64 then
    obtain ⟨A, hA, hlen⟩ := isCompleteMod_level_range 3 (by decide) m (by omega) (by omega)
    exact ⟨A, hA, by rw [hlen]; omega⟩
  else if h9 : 9 ≤ m ∧ m ≤ 16 then
    obtain ⟨A, hA, hlen⟩ := isCompleteMod_level_range 2 (by decide) m (by omega) (by omega)
    exact ⟨A, hA, by rw [hlen]; omega⟩
  else if h3 : 3 ≤ m ∧ m ≤ 4 then
    obtain ⟨A, hA, hlen⟩ := isCompleteMod_level_range 1 (by decide) m (by omega) (by omega)
    exact ⟨A, hA, by rw [hlen]; omega⟩
  else
    have hmem : m ∈ gapModuli := by
      have : m = 1 ∨ m = 2 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨
             m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 20 ∨ m = 21 ∨ m = 22 ∨ m = 23 ∨ m = 24 ∨ m = 25 ∨ m = 26 ∨
             m = 65 ∨ m = 66 ∨ m = 67 ∨ m = 68 ∨ m = 69 ∨ m = 70 ∨ m = 71 ∨ m = 72 ∨ m = 73 ∨ m = 74 ∨
             m = 75 ∨ m = 76 ∨ m = 77 ∨ m = 78 ∨ m = 79 ∨ m = 80 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact ⟨smallModWitness m, smallGap_valid hmem⟩

/-! ## Section 3. Universal Interval `3`-AP Saturation `s_3([0, N)) = Θ(√N)` for ALL `N ≥ 1` -/

/-- **Interval Projection Lemma:** every `R`-complete set `A` is an inclusion-maximal
    `3`-AP-free subset of the integer interval `[0, N)` for EVERY `N ∈ [R + 1, 2R + 1]`. -/
theorem isMaximalAP3_of_rComplete {R N : Nat} {A : List Nat} (hA : IsRComplete R A)
    (hlo : R + 1 ≤ N) (hhi : N ≤ 2 * R + 1) : IsMaximalAPFree 3 N A := by
  obtain ⟨hnod, hle, h3ap, hcov⟩ := hA
  refine ⟨⟨hnod, ?_, ?_⟩, ?_⟩
  · intro x hx; have := hle x hx; omega
  · intro a d hd hterms
    have h0 := hterms 0 (by decide)
    have h1 := hterms 1 (by decide)
    have h2 := hterms 2 (by decide)
    simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at h0 h1 h2
    have heq := h3ap a (a + d) (a + 2 * d) h0 h1 h2 (by omega)
    omega
  · intro x hxN hxnot
    obtain ⟨u, hu, v, hv, heq⟩ := hcov (x : Int) (by omega) (by omega)
    have hvu_ne : v ≠ u := by
      intro h; subst h; have hxv : x = v := by omega
      rw [hxv] at hxnot; exact hxnot hv
    if hlt : v < u then
      refine ⟨v, u - v, by omega, fun i hi => ?_⟩
      have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi3 with rfl | rfl | rfl
      · simpa using List.mem_cons_of_mem x hv
      · have : v + 1 * (u - v) = u := by omega
        rw [this]; exact List.mem_cons_of_mem x hu
      · have : v + 2 * (u - v) = x := by omega
        rw [this]; exact List.mem_cons_self ..
    else
      refine ⟨x, u - x, by omega, fun i hi => ?_⟩
      have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi3 with rfl | rfl | rfl
      · simp
      · have : x + 1 * (u - x) = u := by omega
        rw [this]; exact List.mem_cons_of_mem x hu
      · have : x + 2 * (u - x) = v := by omega
        rw [this]; exact List.mem_cons_of_mem x hv

/-- **Level-`n` Interval Coverage Theorem:** for every `n ≥ 1` and EVERY `N` with
    `minSpan n + 1 ≤ N ≤ 2 * maxSpan n + 1`, there exists an inclusion-maximal `3`-AP-free
    set `A ⊆ [0, N)` of exact size `2^n`. -/
theorem interval_sat3_level_range (n : Nat) (hn : 1 ≤ n) (N : Nat)
    (hlo : minSpan n + 1 ≤ N) (hhi : N ≤ 2 * maxSpan n + 1) :
    ∃ A : List Nat, IsMaximalAPFree 3 N A ∧ A.length = 2 ^ n := by
  have hpos := minSpan_pos n hn
  have hle := minSpan_le_maxSpan n hn
  have hexR : ∃ R : Nat, minSpan n ≤ R ∧ R ≤ maxSpan n ∧ R + 1 ≤ N ∧ N ≤ 2 * R + 1 := by
    if h1 : N ≤ 2 * minSpan n + 1 then
      exact ⟨minSpan n, Nat.le_refl _, hle, hlo, h1⟩
    else if h2 : maxSpan n + 1 ≤ N then
      exact ⟨maxSpan n, hle, Nat.le_refl _, h2, hhi⟩
    else
      refine ⟨N - 1, ?_, ?_, ?_, ?_⟩ <;> omega
  obtain ⟨R, hRlo, hRhi, hN1, hN2⟩ := hexR
  obtain ⟨A, hA, hlen⟩ := rComplete_level_range n hn R hRlo hRhi
  exact ⟨A, isMaximalAP3_of_rComplete hA hN1 hN2, hlen⟩

/-- Helper: `3 * 3^n + 1 ≤ 4 * 4^(n-1)` for all `n ≥ 4`. -/
theorem three_pow_succ_le_four_pow (n : Nat) (hn : 4 ≤ n) :
    3 * 3 ^ n + 1 ≤ 4 * 4 ^ (n - 1) := by
  induction n with
  | zero => omega
  | succ m ih =>
    if hm : m = 3 then
      subst hm; decide
    else
      have hp := ih (by omega)
      have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
      rw [hsub, Nat.pow_succ 3 m, Nat.pow_succ 4 (m - 1)]
      omega

/-- Interval overlap: `minSpan n ≤ 2 * maxSpan (n - 1)` for every `n ≥ 4`. -/
theorem minSpan_le_two_maxSpan_pred (n : Nat) (hn : 4 ≤ n) :
    minSpan n ≤ 2 * maxSpan (n - 1) := by
  have h1 := two_minSpan_add_one n (by omega)
  have h2 := three_maxSpan_add_one (n - 1) (by omega)
  have hpow := three_pow_succ_le_four_pow n hn
  omega

/-- Constructive interval level locator: every `N > 171` lies in
    `(2 * maxSpan (n - 1) + 1, 2 * maxSpan n + 1]` for some `n ≥ 5`. -/
theorem exists_interval_level_ge5 (N : Nat) (hN : 171 < N) :
    ∃ n : Nat, 5 ≤ n ∧ 2 * maxSpan (n - 1) + 1 < N ∧ N ≤ 2 * maxSpan n + 1 := by
  suffices h : ∀ fuel : Nat, N ≤ 2 * maxSpan (fuel + 5) + 1 →
      ∃ n : Nat, 5 ≤ n ∧ 2 * maxSpan (n - 1) + 1 < N ∧ N ≤ 2 * maxSpan n + 1 by
    apply h N
    have hgrow : ∀ k : Nat, k ≤ maxSpan (k + 1) := by
      intro k
      induction k with
      | zero => decide
      | succ r ih => rw [maxSpan_succ (r + 1) (by omega)]; omega
    have hN4 := hgrow (N + 4)
    rw [show N + 4 + 1 = N + 5 by omega] at hN4
    omega
  intro fuel
  induction fuel with
  | zero =>
    intro hle
    exact ⟨5, Nat.le_refl 5, by simpa [maxSpan] using hN, hle⟩
  | succ f ih =>
    intro hle
    if hsmall : N ≤ 2 * maxSpan (f + 5) + 1 then
      exact ih hsmall
    else
      refine ⟨f + 6, by omega, ?_, hle⟩
      have hsub : f + 6 - 1 = f + 5 := by omega
      rw [hsub]; omega

/-- Decidable verifier for `IsMaximalAPFree 3 N A ∧ A.length * A.length < 6 * N` on tiny gaps. -/
def checkIntervalAP3Bool (N : Nat) (A : List Nat) : Bool :=
  (A.length * A.length < 6 * N) &&
  A.Nodup &&
  A.all (fun x => x < N) &&
  A.all (fun a =>
    A.all (fun b =>
      !(a < b && ((2 * b - a) ∈ A)))) &&
  (List.range N).all (fun x =>
    (x ∈ A) ||
    A.any (fun a =>
      A.any (fun b =>
        (a < b && (a + b == 2 * x || 2 * b == a + x || 2 * a == x + b)))))

theorem checkIntervalAP3Bool_sound {N : Nat} {A : List Nat}
    (h : checkIntervalAP3Bool N A = true) :
    IsMaximalAPFree 3 N A ∧ A.length * A.length < 6 * N := by
  unfold checkIntervalAP3Bool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hsz, hnod⟩, hlt⟩, h3ap⟩, hmax⟩ := h
  refine ⟨⟨⟨hnod, hlt, ?_⟩, ?_⟩, hsz⟩
  · intro a d hd hterms
    have h0 := hterms 0 (by decide)
    have h1 := hterms 1 (by decide)
    have h2 := hterms 2 (by decide)
    simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at h0 h1 h2
    have hbad := h3ap a h0 (a + d) h1
    have hlt1 : a < a + d := by omega
    have hmem2 : 2 * (a + d) - a ∈ A := by
      have : 2 * (a + d) - a = a + 2 * d := by omega
      rw [this]; exact h2
    simp only [hlt1, hmem2, decide_true, Bool.true_eq_false, or_self] at hbad
  · intro x hxN hxnot
    have h0 := hmax x (List.mem_range.mpr hxN)
    rcases h0 with hmem | ⟨a, ha, b, hb, hab, hcases⟩
    · exact False.elim (hxnot hmem)
    · rcases hcases with (hmid | hright) | hleft
      · refine ⟨a, x - a, by omega, fun i hi => ?_⟩
        have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl | rfl
        · simpa using List.mem_cons_of_mem x ha
        · rw [show a + 1 * (x - a) = x by omega]; exact List.mem_cons_self ..
        · rw [show a + 2 * (x - a) = b by omega]; exact List.mem_cons_of_mem x hb
      · refine ⟨a, b - a, by omega, fun i hi => ?_⟩
        have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl | rfl
        · simpa using List.mem_cons_of_mem x ha
        · rw [show a + 1 * (b - a) = b by omega]; exact List.mem_cons_of_mem x hb
        · rw [show a + 2 * (b - a) = x by omega]; exact List.mem_cons_self ..
      · refine ⟨x, a - x, by omega, fun i hi => ?_⟩
        have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl | rfl
        · simp
        · rw [show x + 1 * (a - x) = a by omega]; exact List.mem_cons_of_mem x ha
        · rw [show x + 2 * (a - x) = b by omega]; exact List.mem_cons_of_mem x hb

/-- **HEADLINE THEOREM 2 (Universal Interval `3`-AP Saturation for ALL `N ≥ 1`):**
    For EVERY `N ≥ 1`, there exists an inclusion-maximal `3`-AP-free subset `A ⊆ [0, N)`
    satisfying `|A|² < 6 N` (i.e., `s_3([0, N)) < √(6 N)` with zero `log N` loss!). -/
theorem interval_sat3_universal_all_N (N : Nat) (hN : 1 ≤ N) :
    ∃ A : List Nat, IsMaximalAPFree 3 N A ∧ A.length * A.length < 6 * N := by
  if h171 : 171 < N then
    obtain ⟨n, hn5, hloN, hhiN⟩ := exists_interval_level_ge5 N h171
    have hov := minSpan_le_two_maxSpan_pred n (by omega)
    obtain ⟨A, hA, hlen⟩ := interval_sat3_level_range n (by omega) N (by omega) hhiN
    refine ⟨A, hA, ?_⟩
    have h3m := three_maxSpan_add_one (n - 1) (by omega)
    rw [hlen, two_pow_sq n, four_pow_step n (by omega)]
    omega
  else if h44 : 44 ≤ N then
    obtain ⟨A, hA, hlen⟩ := interval_sat3_level_range 4 (by decide) N (by simp [minSpan]; omega) (by simp [maxSpan]; omega)
    exact ⟨A, hA, by rw [hlen]; omega⟩
  else if h14 : 14 ≤ N then
    obtain ⟨A, hA, hlen⟩ := interval_sat3_level_range 3 (by decide) N (by simp [minSpan]; omega) (by simp [maxSpan]; omega)
    exact ⟨A, hA, by rw [hlen]; omega⟩
  else if h5 : 5 ≤ N ∧ N ≤ 11 then
    obtain ⟨A, hA, hlen⟩ := interval_sat3_level_range 2 (by decide) N (by simp [minSpan]; omega) (by simp [maxSpan]; omega)
    exact ⟨A, hA, by rw [hlen]; omega⟩
  else if h2 : 2 ≤ N ∧ N ≤ 3 then
    obtain ⟨A, hA, hlen⟩ := interval_sat3_level_range 1 (by decide) N (by simp [minSpan]; omega) (by simp [maxSpan]; omega)
    exact ⟨A, hA, by rw [hlen]; omega⟩
  else
    have h4cases : N = 1 ∨ N = 4 ∨ N = 12 ∨ N = 13 := by omega
    rcases h4cases with rfl | rfl | rfl | rfl
    · exact ⟨[0], checkIntervalAP3Bool_sound (N := 1) (A := [0]) (by decide)⟩
    · exact ⟨[0, 1, 3], checkIntervalAP3Bool_sound (N := 4) (A := [0, 1, 3]) (by decide)⟩
    · exact ⟨[0, 1, 3, 4, 9, 10], checkIntervalAP3Bool_sound (N := 12) (A := [0, 1, 3, 4, 9, 10]) (by decide)⟩
    · exact ⟨[0, 1, 3, 4, 9, 10, 12], checkIntervalAP3Bool_sound (N := 13) (A := [0, 1, 3, 4, 9, 10, 12]) (by decide)⟩

/-- **HEADLINE THEOREM 3 (Sharp `√(3/2) √N` Infinitely Often via Base-4 Cantor Sets):**
    For EVERY `n ≥ 1`, letting `N_n = 2 * maxSpan n + 1 = (2 * 4^n + 1) / 3`, there exists
    an inclusion-maximal `3`-AP-free set `A ⊆ [0, N_n)` of size `2^n` satisfying
    `2 * |A|² < 3 * N_n` (i.e., `s_3(N_n) < √(3/2) √N_n ≈ 1.2247 √N_n`). -/
theorem interval_sat3_sharp_infinitely_often (n : Nat) (hn : 1 ≤ n) :
    ∃ A : List Nat, IsMaximalAPFree 3 (2 * maxSpan n + 1) A ∧
      A.length = 2 ^ n ∧ 2 * (A.length * A.length) < 3 * (2 * maxSpan n + 1) := by
  have hle := minSpan_le_maxSpan n hn
  obtain ⟨A, hA, hlen⟩ := rComplete_level_range n hn (maxSpan n) hle (Nat.le_refl _)
  refine ⟨A, isMaximalAP3_of_rComplete hA (by omega) (Nat.le_refl _), hlen, ?_⟩
  have h3m := three_maxSpan_add_one n hn
  rw [hlen, two_pow_sq n]; omega

/-- **HEADLINE THEOREM 4 (Matching Universal Information-Theoretic Lower Bound):**
    For EVERY `N` and EVERY inclusion-maximal `3`-AP-free subset `A ⊆ [0, N)`:
    `2 * N ≤ 3 * |A|²` (so `s_3([0, N)) ≥ √(2/3) √N` with ZERO lower-order loss!).
    Together with Theorem 2, this gives a complete machine-checked proof of `s_3([0, N)) = Θ(√N)`! -/
theorem interval_sat3_universal_lower (N : Nat) (A : List Nat) (hA : IsMaximalAPFree 3 N A) :
    2 * N ≤ 3 * (A.length * A.length) := by
  obtain ⟨⟨hnod, _, hap⟩, hmax⟩ := hA
  let pairs : List (Nat × Nat) :=
    A.flatMap (fun a => (A.filter (fun b => a < b)).map (fun b => (a, b)))
  let forb : List Nat :=
    A ++ pairs.flatMap (fun p => [2 * p.2 - p.1, 2 * p.1 - p.2, (p.1 + p.2) / 2])
  have hsub : ∀ x, x ∈ List.range N → x ∈ forb := by
    intro x hx
    have hxN : x < N := List.mem_range.mp hx
    if hxA : x ∈ A then
      exact List.mem_append_left _ hxA
    else
      obtain ⟨a, d, hd, hterms⟩ := hmax x hxN hxA
      have h0 := hterms 0 (by decide)
      have h1 := hterms 1 (by decide)
      have h2 := hterms 2 (by decide)
      simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul, List.mem_cons] at h0 h1 h2
      have hmem_pair : ∀ u v, u ∈ A → v ∈ A → u < v → (u, v) ∈ pairs := by
        intro u v hu hv huv
        dsimp only [pairs]
        exact List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨hv, decide_eq_true huv⟩, rfl⟩⟩
      rcases h0 with hax | haA
      · -- `a = x`, so `a + d, a + 2d ∈ A`
        have hbA : a + d ∈ A := h1.resolve_left (by omega)
        have hcA : a + 2 * d ∈ A := h2.resolve_left (by omega)
        refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(a + d, a + 2 * d), hmem_pair _ _ hbA hcA (by omega), ?_⟩)
        have : 2 * (a + d) - (a + 2 * d) = x := by omega
        simp [this]
      · rcases h1 with hbx | hbA
        · -- `a + d = x`, so `a, a + 2d ∈ A`
          have hcA : a + 2 * d ∈ A := h2.resolve_left (by omega)
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(a, a + 2 * d), hmem_pair _ _ haA hcA (by omega), ?_⟩)
          have : (a + (a + 2 * d)) / 2 = x := by omega
          simp [this]
        · -- `a + 2d = x`, so `a, a + d ∈ A`
          have hx2 : a + 2 * d = x := h2.resolve_right (fun h => by
            exact hap a d hd (fun i hi => by
              have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
              rcases this with rfl | rfl | rfl
              · simpa using haA
              · simpa using hbA
              · exact h))
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(a, a + d), hmem_pair _ _ haA hbA (by omega), ?_⟩)
          have : 2 * (a + d) - a = x := by omega
          simp [this]
  have hlen_le := nodup_length_le_of_subset (List.range N) forb List.nodup_range hsub
  rw [List.length_range] at hlen_le
  have hflat3 : ∀ L : List (Nat × Nat),
      (L.flatMap (fun p => [2 * p.2 - p.1, 2 * p.1 - p.2, (p.1 + p.2) / 2])).length = 3 * L.length := by
    intro L
    induction L with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
      omega
  have hforb_len : forb.length = A.length + 3 * pairs.length := by
    dsimp only [forb]; rw [List.length_append, hflat3]
  have hpairs_bound : ∀ L : List Nat,
      2 * (L.flatMap (fun a => (L.filter (fun b => a < b)).map (fun b => (a, b)))).length + L.length ≤
      L.length * L.length := by
    intro L
    have hfilt_cons : ∀ x : Nat, ∀ xs Y : List Nat,
        (Y.flatMap (fun b => (x :: xs).filter (fun a => a < b))).length =
        (Y.filter (fun b => x < b)).length +
        (Y.flatMap (fun b => xs.filter (fun a => a < b))).length := by
      intro x xs Y
      induction Y with
      | nil => simp
      | cons y ys ihy =>
        rw [List.flatMap_cons, List.length_append, ihy, List.filter_cons, List.filter_cons,
            List.flatMap_cons, List.length_append]
        cases decide (x < y)
        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [↓reduceIte, List.length_cons]; omega
    have hsum_eq : ∀ X Y : List Nat,
        (X.flatMap (fun a => Y.filter (fun b => a < b))).length =
        (Y.flatMap (fun b => X.filter (fun a => a < b))).length := by
      intro X Y
      induction X with
      | nil =>
        induction Y with
        | nil => rfl
        | cons y ys ihy =>
          simp only [List.flatMap_nil, List.flatMap_cons, List.filter_nil,
            List.length_append, List.length_nil] at ihy ⊢
          omega
      | cons x xs ihx =>
        rw [List.flatMap_cons, List.length_append, hfilt_cons, ihx]
    have hflat_map : ∀ X : List Nat,
        (X.flatMap (fun a => (X.filter (fun b => a < b)).map (fun b => (a, b)))).length =
        (X.flatMap (fun a => X.filter (fun b => a < b))).length := by
      intro X
      suffices ∀ Y : List Nat,
          (Y.flatMap (fun a => (X.filter (fun b => a < b)).map (fun b => (a, b)))).length =
          (Y.flatMap (fun a => X.filter (fun b => a < b))).length from this X
      intro Y
      induction Y with
      | nil => rfl
      | cons y ys ihy => simp only [List.flatMap_cons, List.length_append, List.length_map, ihy]
    have hfilt_add_mem : ∀ a : Nat, ∀ Y : List Nat, a ∈ Y →
        (Y.filter (fun b => a < b)).length + (Y.filter (fun b => b < a)).length + 1 ≤ Y.length := by
      intro a Y hmem
      have hle_any : ∀ Z : List Nat,
          (Z.filter (fun b => a < b)).length + (Z.filter (fun b => b < a)).length ≤ Z.length := by
        intro Z
        induction Z with
        | nil => simp
        | cons z zs ihz =>
          simp only [List.filter_cons, List.length_cons]
          by_cases h1 : a < z
          · have h2 : ¬ (z < a) := by omega
            simp only [decide_eq_true h1, decide_eq_false h2, ↓reduceIte, Bool.false_eq_true, List.length_cons]
            omega
          · by_cases h2 : z < a
            · simp only [decide_eq_false h1, decide_eq_true h2, ↓reduceIte, Bool.false_eq_true, List.length_cons]
              omega
            · simp only [decide_eq_false h1, decide_eq_false h2, Bool.false_eq_true, ↓reduceIte]
              omega
      induction Y with
      | nil => cases hmem
      | cons y ys ihy =>
        simp only [List.filter_cons, List.length_cons]
        rcases List.mem_cons.mp hmem with rfl | htail
        · have h1 : ¬ (a < a) := by omega
          simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte]
          have := hle_any ys; omega
        · have hrec := ihy htail
          by_cases h1 : a < y
          · have h2 : ¬ (y < a) := by omega
            simp only [decide_eq_true h1, decide_eq_false h2, ↓reduceIte, Bool.false_eq_true, List.length_cons]
            omega
          · by_cases h2 : y < a
            · simp only [decide_eq_false h1, decide_eq_true h2, ↓reduceIte, Bool.false_eq_true, List.length_cons]
              omega
            · simp only [decide_eq_false h1, decide_eq_false h2, Bool.false_eq_true, ↓reduceIte]
              omega
    have htot : ∀ X Y : List Nat, (∀ x, x ∈ X → x ∈ Y) →
        (X.flatMap (fun a => Y.filter (fun b => a < b))).length +
        (X.flatMap (fun a => Y.filter (fun b => b < a))).length + X.length ≤ X.length * Y.length := by
      intro X Y hsubXY
      induction X with
      | nil => simp
      | cons x xs ihx =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        have h1 := hfilt_add_mem x Y (hsubXY x (List.mem_cons_self ..))
        have h2 := ihx (fun y hy => hsubXY y (List.mem_cons_of_mem x hy))
        rw [Nat.add_mul, Nat.one_mul]
        omega
    rw [hflat_map L]
    have h1 := htot L L (fun _ h => h)
    have h2 := hsum_eq L L
    omega
  have hp2 := hpairs_bound A
  dsimp only [pairs] at hforb_len
  have _ := hnod
  omega

end CsajbokNagySaturation
