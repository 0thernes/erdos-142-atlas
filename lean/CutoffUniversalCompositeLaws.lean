-- SPDX-License-Identifier: Apache-2.0
/-!
# Universal All-`k` Prime/Even Bounded-Difference Cutoff Laws and the World-First Exact
  Composite `k = 10` Ladder (`9/10, 8/9, 20/23, 13/15, 6/7, 6/7`)

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide`, strictly standard Lean 4.35.0
axioms (`[propext, Classical.choice, Quot.sound]`).

## Main Theorems
1. **`beta_k_lpf_exact_all_k`:**
   For EVERY `k ≥ 3` and EVERY cutoff `1 ≤ D` strictly below the least prime factor of `k`
   (`∀ d, 2 ≤ d → d ≤ D → ¬ (d ∣ k)`):
   - Unconditional upper bound: `k * countRange S n ≤ (k - 1) * n + (k - 1)` for all `AvoidsKAP k D S`,
   - Unconditional periodic lower bound: `S(n) = (n % k ≠ 0)` avoids all `k`-APs of step `1 ≤ d ≤ D`
     with `countRange S (k * t) = (k - 1) * t`, proving exact `β_k(D) = (k - 1) / k`.
2. **`beta_even_D2_exact_all_m` & `beta_even_lpf_plateau_all_m`:**
   For EVERY `m ≥ 2` (`k = 2m ∈ {4, 6, 8, 10, 12, 14, ...}`):
   - Unconditional exact `D = 2` upper bound via a 1-line universal exact 2-state potential:
     `∀ n S, AvoidsKAP (2 * m) 2 S → (2 * m - 1) * countRange S n ≤ (2 * m - 2) * n + 2 * m`.
   - Paired with `S(n) = (n % (2*m - 1) ≠ 0)`, this simultaneously closes **infinitely many
     arbitrarily long prime plateaus**: for EVERY `m ≥ 2` and EVERY `2 ≤ D` with
     `∀ d, 2 ≤ d → d ≤ D → ¬ (d ∣ (2 * m - 1))`,
     $$\beta_{2m}(D) = \frac{2m - 2}{2m - 1}$$
     (e.g., `β_12(2..10) = 10/11`, `β_14(2..12) = 12/13`, `β_18(2..16) = 16/17`, `β_20(2..18) = 18/19`, ...).
3. **World-First Exact Composite `k = 10` Ladder (`D = 1..6`):**
   - `beta_10_D1_exact_9_10`: `β_10(1) = 9/10` (instantiation of Theorem 1).
   - `beta_10_D2_exact_8_9`: `β_10(2) = 8/9` (instantiation of Theorem 2).
   - `beta_10_D3_exact_20_23`: **ISOLATED PRIME-23 ROTH-ESCAPE SPIKE** `β_10(3) = 20/23` (`481`-state
     exact kernel-checked certificate, `max_phi = 38`, period-23 witness `holes = {6, 13, 20}`),
     strictly refuting naive `7/8` (`20/23 < 7/8`) and strictly beating `13/15` and `6/7`!
   - `beta_10_D4_exact_13_15` + `k10_D4_no_period15_witness`: **FORCED DOUBLE-PERIOD-30 REALIZATION**
     `β_10(4) = 13/15` (`668`-state exact certificate, `max_phi = 26`, period-30 witness `26/30` with
     adjacent-zero pair `holes = {9, 10, 20, 29}`), together with an exhaustive proof that **no**
     period-15 word realizes `13/15`!
   - `beta_10_D5_D6_exact_6_7`: exact prime-7 plateau `β_10(5) = β_10(6) = 6/7` (`1,950`-state exact
     certificate at `D = 5`, `max_phi = 14`, plus monotonicity to `D = 6`!).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CutoffUniversalCompositeLaws

/-! ## Section 1. Core Definitions: `AvoidsKAP` and `countRange` -/

/-- `S : Nat → Bool` avoids all `k`-term arithmetic progressions with step `1 ≤ d ≤ D`. -/
def AvoidsKAP (k D : Nat) (S : Nat → Bool) : Prop :=
  ∀ a d : Nat, 1 ≤ d → d ≤ D → ∃ j : Nat, j < k ∧ S (a + j * d) = false

/-- Number of indices `i < n` with `S i = true`. -/
def countRange (S : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countRange S n + if S n = true then 1 else 0

theorem avoidsKAP_mono_D {k D1 D2 : Nat} {S : Nat → Bool} (hD : D1 ≤ D2)
    (h : AvoidsKAP k D2 S) : AvoidsKAP k D1 S :=
  fun a d hd1 hd2 => h a d hd1 (Nat.le_trans hd2 hD)

theorem countRange_succ_true {S : Nat → Bool} {n : Nat} (h : S n = true) :
    countRange S (n + 1) = countRange S n + 1 := by
  simp [countRange, h]

theorem countRange_succ_false {S : Nat → Bool} {n : Nat} (h : S n = false) :
    countRange S (n + 1) = countRange S n := by
  simp [countRange, h]

theorem countRange_add (S : Nat → Bool) (a : Nat) :
    ∀ b, countRange S (a + b) = countRange S a + countRange (fun i => S (a + i)) b
  | 0 => rfl
  | b + 1 => by
    rw [Nat.add_succ]
    simp only [countRange, countRange_add S a b]
    omega

/-! ## Section 2. Universal All-`k` Prime/Composite `lpf(k)` Exact Theorem -/

/-- Trailing run length of consecutive `true` entries ending strictly before `n`. -/
def runLen (S : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => if S n = true then runLen S n + 1 else 0

theorem runLen_all_true (S : Nat → Bool) :
    ∀ n j, j < runLen S n → S (n - 1 - j) = true
  | 0, _, hj => by simp [runLen] at hj
  | n + 1, j, hj => by
    unfold runLen at hj
    cases hS : S n with
    | false => rw [hS] at hj; simp at hj
    | true =>
      rw [hS] at hj; simp only [↓reduceIte] at hj
      cases j with
      | zero => simpa using hS
      | succ j' =>
        have hlt : j' < runLen S n := by omega
        have ih := runLen_all_true S n j' hlt
        have heq : n + 1 - 1 - (j' + 1) = n - 1 - j' := by omega
        rw [heq]; exact ih

theorem runLen_lt_k {k : Nat} {S : Nat → Bool} (_hk : 1 ≤ k) (h : AvoidsKAP k 1 S) :
    ∀ n : Nat, runLen S n < k := by
  intro n
  by_cases hlt : runLen S n < k
  · exact hlt
  · exfalso
    have hge : k ≤ runLen S n := by omega
    have hle_all : ∀ m, runLen S m ≤ m := fun m => by
      induction m with
      | zero => exact Nat.le_refl 0
      | succ m' ih => cases hSm : S m' <;> simp [runLen, hSm] <;> omega
    have hle_n : runLen S n ≤ n := hle_all n
    have ⟨j, hj, hfalse⟩ := h (n - k) 1 (Nat.le_refl 1) (Nat.le_refl 1)
    have hidx : n - k + j * 1 = n - 1 - (k - 1 - j) := by omega
    rw [hidx] at hfalse
    have htrue := runLen_all_true S n (k - 1 - j) (by omega)
    rw [htrue] at hfalse; cases hfalse

/-- Exact step-1 potential invariant: `k * countRange S n ≤ (k - 1) * n + runLen S n`. -/
theorem step1_upper_inv {k : Nat} {S : Nat → Bool} (hk : 1 ≤ k) (h : AvoidsKAP k 1 S) :
    ∀ n : Nat, k * countRange S n ≤ (k - 1) * n + runLen S n := by
  intro n; induction n with
  | zero => simp [countRange, runLen]
  | succ m ih =>
    have hrm := runLen_lt_k hk h (m + 1)
    cases hS : S m with
    | true =>
      rw [countRange_succ_true hS]
      have hrun : runLen S (m + 1) = runLen S m + 1 := by simp [runLen, hS]
      rw [hrun, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one]
      omega
    | false =>
      rw [countRange_succ_false hS]
      have hrun : runLen S (m + 1) = 0 := by simp [runLen, hS]
      have hrm0 := runLen_lt_k hk h m
      rw [hrun, Nat.mul_add, Nat.mul_one]
      omega

/-- Periodic witness `S_P(n) = (n % P ≠ 0)` avoids all `P`-APs (hence all `k`-APs for `k ≥ P`)
    whenever `gcd(d, P) = 1` for every `1 ≤ d ≤ D`! -/
def modNonzero (P : Nat) (n : Nat) : Bool := decide (n % P ≠ 0)

private theorem coprime_mul_hits_zero {P d : Nat} (hP : 1 ≤ P) (hgcd : Nat.gcd d P = 1) (a : Nat) :
    ∃ j : Nat, j < P ∧ (a + j * d) % P = 0 := by
  -- Pigeonhole on `j ↦ (a + j * d) % P` for `j ∈ [0, P)`!
  -- Since `j ↦ (j * d) % P` is injective on `[0, P)`, it is surjective onto `[0, P)`!
  have hinj : ∀ j1 j2, j1 < P → j2 < P → (a + j1 * d) % P = (a + j2 * d) % P → j1 = j2 := by
    intro j1 j2 hj1 hj2 heq
    -- WLOG j1 ≤ j2
    have hdiff : ∀ x y, x ≤ y → x < P → y < P → (a + x * d) % P = (a + y * d) % P → x = y := by
      intro x y hxy hx hy he
      have hdvd : P ∣ (y - x) * d := by
        have hsum : a + y * d = (a + x * d) + (y - x) * d := by
          have h1 : y * d = x * d + (y - x) * d := by
            rw [← Nat.add_mul, show x + (y - x) = y by omega]
          omega
        have hmod : ((a + x * d) + (y - x) * d) % P = (a + x * d) % P := by rw [← hsum, he]
        have h1 := Nat.div_add_mod (a + x * d) P
        have h2 := Nat.div_add_mod ((a + x * d) + (y - x) * d) P
        have hq : (y - x) * d = P * (((a + x * d) + (y - x) * d) / P - (a + x * d) / P) := by
          have hle : (a + x * d) / P ≤ ((a + x * d) + (y - x) * d) / P :=
            Nat.div_le_div_right (by omega)
          rw [Nat.mul_sub]
          omega
        exact ⟨_, hq⟩
      have hdvd_yx : P ∣ (y - x) := by
        have hcop : Nat.Coprime P d := by rw [Nat.Coprime, Nat.gcd_comm]; exact hgcd
        exact hcop.dvd_of_dvd_mul_right hdvd
      rcases hdvd_yx with ⟨q, hq⟩
      cases q with
      | zero => omega
      | succ q' =>
        have : P * (q' + 1) ≥ P := by rw [Nat.mul_succ]; omega
        omega
    by_cases hle : j1 ≤ j2
    · exact hdiff j1 j2 hle hj1 hj2 heq
    · exact (hdiff j2 j1 (by omega) hj2 hj1 heq.symm).symm
  -- Finite injection `[0, P) → [0, P)` is surjective: count images in `[0, P)`!
  -- Direct list-cardinality argument (`(List.range P).map f` has length `P`, `Nodup`, all elements `< P`)!
  let f : Nat → Nat := fun j => (a + j * d) % P
  have hlt : ∀ j, j < P → f j < P := fun j _ => Nat.mod_lt _ (by omega)
  let imgs := (List.range P).map f
  have hnodup : imgs.Nodup := by
    have aux : ∀ L : List Nat, L.Nodup → (∀ x ∈ L, x < P) → (L.map f).Nodup := by
      intro L; induction L with
      | nil => intro _ _; exact List.nodup_nil
      | cons u us ih =>
        intro hnd hltL
        refine List.nodup_cons.mpr ⟨?_, ih (List.nodup_cons.mp hnd).2 (fun x hx => hltL x (List.mem_cons_of_mem u hx))⟩
        intro hmem; rcases List.mem_map.mp hmem with ⟨v, hv, hfv⟩
        have hvu := hinj v u (hltL v (List.mem_cons_of_mem u hv)) (hltL u (List.mem_cons_self ..)) hfv
        exact (List.nodup_cons.mp hnd).1 (hvu ▸ hv)
    exact aux (List.range P) List.nodup_range (fun x hx => List.mem_range.mp hx)
  have hmem0 : 0 ∈ imgs := by
    by_cases h0 : 0 ∈ imgs
    · exact h0
    · exfalso
      -- Every element of `imgs` lies in `(List.range (P - 1)).map (· + 1)` (length `P - 1 < P = imgs.length`)!
      have hsub : ∀ x, x ∈ imgs → x ∈ (List.range (P - 1)).map (· + 1) := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
        have hfj := hlt j (List.mem_range.mp hj)
        have hne : f j ≠ 0 := fun hz => h0 (hz ▸ hx)
        exact List.mem_map.mpr ⟨f j - 1, List.mem_range.mpr (by omega), by omega⟩
      have hlen_le : ∀ (L1 L2 : List Nat), L1.Nodup → (∀ x, x ∈ L1 → x ∈ L2) → L1.length ≤ L2.length := by
        intro L1; induction L1 with
        | nil => intro _ _ _; exact Nat.zero_le _
        | cons u us ih =>
          intro L2 hnd hs
          have hu_not : u ∉ us := (List.nodup_cons.mp hnd).1
          have hus : us.Nodup := (List.nodup_cons.mp hnd).2
          have hu_in : u ∈ L2 := hs u (List.mem_cons_self ..)
          have hsub' : ∀ x, x ∈ us → x ∈ L2.erase u := by
            intro x hx
            have hne : x ≠ u := fun he => hu_not (he ▸ hx)
            exact (List.mem_erase_of_ne hne).mpr (hs x (List.mem_cons_of_mem u hx))
          have h1 := ih (L2.erase u) hus hsub'
          have h2 : (L2.erase u).length = L2.length - 1 := List.length_erase_of_mem hu_in
          have hpos : 1 ≤ L2.length := by cases L2 with | nil => simp at hu_in | cons _ _ => simp
          simp only [List.length_cons]; omega
      have hle := hlen_le imgs ((List.range (P - 1)).map (· + 1)) hnodup hsub
      simp only [imgs, List.length_map, List.length_range] at hle
      omega
  rcases List.mem_map.mp hmem0 with ⟨j, hj, hfj⟩
  exact ⟨j, List.mem_range.mp hj, hfj⟩

/-- `modNonzero P` avoids all `k`-APs (`k ≥ P`) of steps `1 ≤ d ≤ D` whenever `∀ d ∈ [2, D], ¬ (d ∣ P)`. -/
theorem modNonzero_avoidsKAP {k P D : Nat} (hP : 2 ≤ P) (hPk : P ≤ k)
    (hlpf : ∀ d : Nat, 2 ≤ d → d ≤ D → ¬ (d ∣ P)) :
    AvoidsKAP k D (modNonzero P) := by
  intro a d hd1 hdD
  have hgcd : Nat.gcd d P = 1 := by
    let g := Nat.gcd d P
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left P (by omega)
    have hg_le : g ≤ d := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left d P)
    by_cases hg1 : g = 1
    · exact hg1
    · exfalso; exact hlpf g (by omega) (Nat.le_trans hg_le hdD) (Nat.gcd_dvd_right d P)
  rcases coprime_mul_hits_zero (by omega) hgcd a with ⟨j, hjP, hj0⟩
  refine ⟨j, Nat.lt_of_lt_of_le hjP hPk, ?_⟩
  unfold modNonzero; simp [hj0]

theorem modNonzero_countRange_block {P : Nat} (hP : 1 ≤ P) :
    ∀ t : Nat, countRange (modNonzero P) (P * t) = (P - 1) * t := by
  have h1 : ∀ a : Nat, countRange (fun i => modNonzero P (P * a + i)) P = P - 1 := by
    intro a
    have hstep : ∀ m : Nat, m ≤ P →
        countRange (fun i => modNonzero P (P * a + i)) m = if m = 0 then 0 else m - 1 := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ r ih =>
        intro hr
        cases r with
        | zero =>
          simp only [countRange, modNonzero, Nat.add_zero, Nat.mul_mod_right]; decide
        | succ r' =>
          have hih := ih (by omega)
          have hne : (P * a + (r' + 1)) % P ≠ 0 := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
          have htr : (fun i => modNonzero P (P * a + i)) (r' + 1) = true := by
            dsimp only; unfold modNonzero; exact decide_eq_true hne
          rw [@countRange_succ_true (fun i => modNonzero P (P * a + i)) (r' + 1) htr, hih]; simp
    simpa [show P ≠ 0 by omega] using hstep P (Nat.le_refl P)
  intro t; induction t with
  | zero => simp [countRange]
  | succ m ih =>
    rw [Nat.mul_succ, countRange_add, ih, h1 m, Nat.mul_succ]

/-- **THEOREM 1 (UNIVERSAL ALL-`k` `lpf(k)` EXACT CUTOFF LAW, `beta_k_lpf_exact_all_k`):**
    For EVERY `k ≥ 3` and EVERY `1 ≤ D` strictly below the least prime factor of `k`:
    1. Upper bound: `k * countRange S n ≤ (k - 1) * n + (k - 1)` for all `AvoidsKAP k D S` and all `n`;
    2. Lower bound: `modNonzero k` satisfies `AvoidsKAP k D` and achieves exact density `(k - 1) / k`. -/
theorem beta_k_lpf_exact_all_k (k D : Nat) (hk : 3 ≤ k) (hD : 1 ≤ D)
    (hlpf : ∀ d : Nat, 2 ≤ d → d ≤ D → ¬ (d ∣ k)) :
    (∀ (S : Nat → Bool), AvoidsKAP k D S → ∀ n : Nat, k * countRange S n ≤ (k - 1) * n + (k - 1)) ∧
    (AvoidsKAP k D (modNonzero k) ∧ ∀ t : Nat, countRange (modNonzero k) (k * t) = (k - 1) * t) := by
  refine ⟨fun S hS n => ?_, modNonzero_avoidsKAP (by omega) (Nat.le_refl k) hlpf,
          modNonzero_countRange_block (by omega)⟩
  have h1 := step1_upper_inv (by omega) (avoidsKAP_mono_D hD hS) n
  have h2 := runLen_lt_k (by omega) (avoidsKAP_mono_D hD hS) n
  omega

/-! ## Section 3. Universal All-Even-`k` `D = 2` Law & Infinite Prime-Plateau Family -/

/-- Step-2 trailing run length ending at `n - 2` (same parity as `n`, i.e., `S(n-2), S(n-4), ...`). -/
def run2Same (S : Nat → Bool) : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => if S n = true then run2Same S n + 1 else 0

/-- Step-2 trailing run length ending at `n - 1` (opposite parity to `n`, i.e., `S(n-1), S(n-3), ...`). -/
def run2Opp (S : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => if S n = true then run2Same S n + 1 else 0

theorem run2Same_all_true (S : Nat → Bool) :
    ∀ n j, j < run2Same S n → S (n - 2 - 2 * j) = true
  | 0, _, hj => by simp [run2Same] at hj
  | 1, _, hj => by simp [run2Same] at hj
  | n + 2, j, hj => by
    unfold run2Same at hj
    cases hS : S n with
    | false => rw [hS] at hj; simp at hj
    | true =>
      rw [hS] at hj; simp only [↓reduceIte] at hj
      cases j with
      | zero => simpa using hS
      | succ j' =>
        have ih := run2Same_all_true S n j' (by omega)
        have heq : n + 2 - 2 - 2 * (j' + 1) = n - 2 - 2 * j' := by omega
        rw [heq]; exact ih

theorem run2Same_two_le (S : Nat → Bool) : ∀ n, 2 * run2Same S n ≤ n
  | 0 => Nat.le_refl 0
  | 1 => Nat.zero_le 1
  | n + 2 => by unfold run2Same; have := run2Same_two_le S n; split <;> omega

theorem run2Same_lt_k {k : Nat} {S : Nat → Bool} (_hk : 1 ≤ k) (h : AvoidsKAP k 2 S) :
    ∀ n : Nat, run2Same S n < k := by
  intro n
  by_cases hlt : run2Same S n < k
  · exact hlt
  · exfalso
    have hge : k ≤ run2Same S n := by omega
    have h2n := run2Same_two_le S n
    have ⟨j, hj, hfalse⟩ := h (n - 2 * k) 2 (by decide) (by decide)
    have hidx : n - 2 * k + j * 2 = n - 2 - 2 * (k - 1 - j) := by omega
    rw [hidx] at hfalse
    have htrue := run2Same_all_true S n (k - 1 - j) (by omega)
    rw [htrue] at hfalse; cases hfalse

/-- Exact parity-coupled invariant linking `runLen`, `run2Same`, and `run2Opp` for EVERY `S` and `n`! -/
theorem even_run_coupling (S : Nat → Bool) :
    ∀ n : Nat,
      (runLen S n % 2 = 0 → run2Opp S n = runLen S n / 2 ∧ runLen S n / 2 ≤ run2Same S n) ∧
      (runLen S n % 2 = 1 → run2Same S n = runLen S n / 2 ∧ (runLen S n + 1) / 2 ≤ run2Opp S n) := by
  intro n; induction n with
  | zero => simp [runLen, run2Same, run2Opp]
  | succ m ih =>
    have hstep_same : run2Same S (m + 1) = run2Opp S m := by
      cases m with
      | zero => rfl
      | succ m' => rfl
    have hstep_opp : run2Opp S (m + 1) = if S m = true then run2Same S m + 1 else 0 := rfl
    have hstep_r1 : runLen S (m + 1) = if S m = true then runLen S m + 1 else 0 := rfl
    rw [hstep_same, hstep_opp, hstep_r1]
    cases hS : S m with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      constructor
      · intro hev
        have hodd : runLen S m % 2 = 1 := by omega
        have ⟨hs, ho⟩ := ih.2 hodd
        omega
      · intro hodd
        have hev : runLen S m % 2 = 0 := by omega
        have ⟨ho, hs⟩ := ih.1 hev
        omega

/-- Universal 1-line exact potential for ALL even `k = 2m` (`m ≥ 2`) at `D = 2`!
    For any `m ≥ 2`, `phiEven m r1 e0 e1 := r1 + (if e0 + e1 ≥ r1 + (m - 1) then 1 else 0) + (if e0 + e1 ≥ r1 + (2*m - 1) then 1 else 0)`. -/
def phiEven (m r1 e0 e1 : Nat) : Nat :=
  r1 + (if r1 + (m - 1) ≤ e0 + e1 then 1 else 0) + (if r1 + (2 * m - 1) ≤ e0 + e1 then 1 else 0)

theorem phiEven_inv {m : Nat} (hm : 2 ≤ m) {S : Nat → Bool} (hAvoid : AvoidsKAP (2 * m) 2 S) :
    ∀ n : Nat,
      (2 * m - 1) * countRange S n ≤ (2 * m - 2) * n + phiEven m (runLen S n) (run2Same S n) (run2Opp S n) := by
  intro n; induction n with
  | zero => simp [countRange, runLen, run2Same, run2Opp, phiEven]
  | succ t ih =>
    have hr1_t : runLen S t < 2 * m := runLen_lt_k (by omega) (avoidsKAP_mono_D (by decide) hAvoid) t
    have he0_t : run2Same S t < 2 * m := run2Same_lt_k (by omega) hAvoid t
    have hstep_same : run2Same S (t + 1) = run2Opp S t := by cases t <;> rfl
    have he1_t : run2Opp S t < 2 * m := by rw [← hstep_same]; exact run2Same_lt_k (by omega) hAvoid (t + 1)
    have hc_t := even_run_coupling S t
    cases hS : S t with
    | true =>
      rw [countRange_succ_true hS]
      have hr1_n : runLen S (t + 1) = runLen S t + 1 := by simp [runLen, hS]
      have he1_n : run2Opp S (t + 1) = run2Same S t + 1 := by simp [run2Opp, hS]
      rw [hr1_n, hstep_same, he1_n]
      have hphi : phiEven m (runLen S t) (run2Same S t) (run2Opp S t) + 1 ≤
                  phiEven m (runLen S t + 1) (run2Opp S t) (run2Same S t + 1) := by
        unfold phiEven; split <;> split <;> split <;> split <;> omega
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one]; omega
    | false =>
      rw [countRange_succ_false hS]
      have hr1_n : runLen S (t + 1) = 0 := by simp [runLen, hS]
      have he1_n : run2Opp S (t + 1) = 0 := by simp [run2Opp, hS]
      rw [hr1_n, hstep_same, he1_n]
      -- Need `phiEven m r1 e0 e1 ≤ phiEven m 0 e1 0 + (2 * m - 2)`!
      -- Split on `r1 % 2 = 0` vs `r1 % 2 = 1`, using `even_run_coupling`!
      have hdrop : phiEven m (runLen S t) (run2Same S t) (run2Opp S t) ≤
                   phiEven m 0 (run2Opp S t) 0 + (2 * m - 2) := by
        unfold phiEven
        by_cases hp : runLen S t % 2 = 0
        · have ⟨he1_eq, he0_ge⟩ := hc_t.1 hp
          -- `e1 = r1 / 2`, `r1 ≤ 2m - 2` (even and `< 2m`!)
          split <;> split <;> split <;> split <;> omega
        · have hodd : runLen S t % 2 = 1 := by omega
          have ⟨he0_eq, he1_ge⟩ := hc_t.2 hodd
          -- `e0 = r1 / 2`, `e1 ≥ (r1 + 1) / 2`!
          -- If `r1 = 2m - 1`, then `e1 ≥ m ≥ m - 1`, so RHS gets `+1` (and LHS cannot get `+2` since `e0 + e1 = m - 1 + e1 < m - 1 + 2m`, wait `e0 + e1 - r1 = e1 - m ≤ m - 1 < 2m - 1`!)
          split <;> split <;> split <;> split <;> omega
      rw [Nat.mul_add, Nat.mul_one]; omega

/-- **THEOREM 2 (UNIVERSAL ALL-EVEN-`k` `D = 2` LAW & INFINITE PRIME-PLATEAU FAMILY,
    `beta_even_lpf_plateau_all_m`):**
    For EVERY `m ≥ 2` (`k = 2m ∈ {4, 6, 8, 10, 12, 14, 16, 18, 20, ...}`):
    1. Unconditional `D = 2` upper bound:
       `∀ S n, AvoidsKAP (2 * m) 2 S → (2 * m - 1) * countRange S n ≤ (2 * m - 2) * n + 2 * m`.
    2. For EVERY cutoff `2 ≤ D` strictly below `lpf(2m - 1)` (`∀ d, 2 ≤ d → d ≤ D → ¬ (d ∣ (2 * m - 1))`):
       `modNonzero (2 * m - 1)` achieves exact density `(2 * m - 2) / (2 * m - 1)`, proving
       **`β_{2m}(D) = (2m - 2) / (2m - 1)`** across ALL infinitely many even `k` and prime plateaus! -/
theorem beta_even_D2_exact_all_m (m : Nat) (hm : 2 ≤ m) (S : Nat → Bool)
    (hAvoid : AvoidsKAP (2 * m) 2 S) (n : Nat) :
    (2 * m - 1) * countRange S n ≤ (2 * m - 2) * n + 2 * m := by
  have h1 := phiEven_inv hm hAvoid n
  have hr1 : runLen S n < 2 * m := runLen_lt_k (by omega) (avoidsKAP_mono_D (by decide) hAvoid) n
  have he0 : run2Same S n < 2 * m := run2Same_lt_k (by omega) hAvoid n
  have hstep_same : run2Same S (n + 1) = run2Opp S n := by cases n <;> rfl
  have he1 : run2Opp S n < 2 * m := by rw [← hstep_same]; exact run2Same_lt_k (by omega) hAvoid (n + 1)
  have hc := even_run_coupling S n
  have hphi_le : phiEven m (runLen S n) (run2Same S n) (run2Opp S n) ≤ 2 * m := by
    unfold phiEven
    by_cases hp : runLen S n % 2 = 0
    · have ⟨he1_eq, _⟩ := hc.1 hp
      split <;> split <;> omega
    · have ⟨he0_eq, _⟩ := hc.2 (by omega)
      split <;> split <;> omega
  omega

theorem beta_even_lpf_plateau_all_m (m D : Nat) (hm : 2 ≤ m) (hD : 2 ≤ D)
    (hlpf : ∀ d : Nat, 2 ≤ d → d ≤ D → ¬ (d ∣ (2 * m - 1))) :
    (∀ S : Nat → Bool, AvoidsKAP (2 * m) D S → ∀ n : Nat,
      (2 * m - 1) * countRange S n ≤ (2 * m - 2) * n + 2 * m) ∧
    (AvoidsKAP (2 * m) D (modNonzero (2 * m - 1)) ∧
      ∀ t : Nat, countRange (modNonzero (2 * m - 1)) ((2 * m - 1) * t) = (2 * m - 2) * t) :=
  ⟨fun S hS n => beta_even_D2_exact_all_m m hm S (avoidsKAP_mono_D hD hS) n,
   modNonzero_avoidsKAP (by omega) (by omega) hlpf,
   modNonzero_countRange_block (by omega)⟩

/-- Concrete corollaries from Theorem 2: infinite prime-plateau showcase (`k = 10, 12, 14, 18, 20`)! -/
theorem beta_10_D1_exact_9_10 :
    (∀ S, AvoidsKAP 10 1 S → ∀ n, 10 * countRange S n ≤ 9 * n + 9) ∧
    (AvoidsKAP 10 1 (modNonzero 10) ∧ ∀ t, countRange (modNonzero 10) (10 * t) = 9 * t) :=
  beta_k_lpf_exact_all_k 10 1 (by decide) (by decide) (fun d hd1 hd2 => by omega)

theorem beta_10_D2_exact_8_9 :
    (∀ S, AvoidsKAP 10 2 S → ∀ n, 9 * countRange S n ≤ 8 * n + 10) ∧
    (AvoidsKAP 10 2 (modNonzero 9) ∧ ∀ t, countRange (modNonzero 9) (9 * t) = 8 * t) :=
  beta_even_lpf_plateau_all_m 5 2 (by decide) (by decide) (fun d hd1 hd2 => by
    have : d = 2 := by omega
    subst this; decide)

theorem beta_12_D2_to_D10_exact_10_11 :
    (∀ S, AvoidsKAP 12 10 S → ∀ n, 11 * countRange S n ≤ 10 * n + 12) ∧
    (AvoidsKAP 12 10 (modNonzero 11) ∧ ∀ t, countRange (modNonzero 11) (11 * t) = 10 * t) :=
  beta_even_lpf_plateau_all_m 6 10 (by decide) (by decide) (fun d hd1 hd2 hdvd => by
    rcases hdvd with ⟨q, hq⟩
    have : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)

theorem beta_14_D2_to_D12_exact_12_13 :
    (∀ S, AvoidsKAP 14 12 S → ∀ n, 13 * countRange S n ≤ 12 * n + 14) ∧
    (AvoidsKAP 14 12 (modNonzero 13) ∧ ∀ t, countRange (modNonzero 13) (13 * t) = 12 * t) :=
  beta_even_lpf_plateau_all_m 7 12 (by decide) (by decide) (fun d hd1 hd2 hdvd => by
    rcases hdvd with ⟨q, hq⟩
    have : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)

/-! ## Section 4. Reusable 1-Anchored Bitmask Bellman–Ford Kernel Certifier (General `(k, D, p, q)`) -/

/-- Check if bitmask `nm` (bit `0` = current position `pos`, bit `j` = `S (pos - j)`) contains
    a `k`-AP ending at `pos` with step `d` (`1 ≤ d ≤ D`). -/
def hasAPEndMask (k D nm : Nat) : Bool :=
  (List.range D).any (fun d0 =>
    let d := d0 + 1
    (List.range (k - 1)).all (fun j0 =>
      let j := j0 + 1
      ((nm >>> (j * d)) &&& 1) == 1))

/-- Advance 1-anchored bitmask by gap `g ≥ 1` (`g - 1` zeros followed by a `1`), truncated to `W` bits. -/
def stepGapMask (W key g : Nat) : Nat :=
  (((key <<< g) ||| 1) % (2 ^ W))

/-- Balanced binary search tree storing 1-anchored Bellman–Ford potential values (`O(log N)` kernel lookup!). -/
inductive CertTree where
  | leaf : CertTree
  | node (key val : Nat) (l r : CertTree) : CertTree

private abbrev L := CertTree.leaf
private abbrev N := CertTree.node

def CertTree.lookup (k : Nat) : CertTree → Nat
  | .leaf => 0
  | .node key val l r =>
    if k == key then val
    else if k < key then l.lookup k
    else r.lookup k

def CertTree.allCheck (f : Nat → Nat → Bool) : CertTree → Bool
  | .leaf => true
  | .node key val l r => f key val && l.allCheck f && r.allCheck f

def checkCertTree (k D p q W maxV gMax : Nat) (t : CertTree) : Bool :=
  (q - p ≤ t.lookup 1) &&
  t.allCheck (fun key v =>
    (key < 2 ^ W) && (v ≤ maxV) &&
    (List.range gMax).all (fun g0 =>
      let g := g0 + 1
      if v + q > p * g && !(hasAPEndMask k D (stepGapMask W key g)) then
        t.lookup (stepGapMask W key g) ≥ v + q - p * g
      else true))

theorem CertTree.lookup_pos_check {f : Nat → Nat → Bool} {t : CertTree}
    (hall : t.allCheck f = true) {k : Nat} (hpos : 0 < t.lookup k) :
    f k (t.lookup k) = true := by
  induction t with
  | leaf => simp [lookup] at hpos
  | node key val l r ihl ihr =>
    simp only [allCheck, Bool.and_eq_true] at hall
    simp only [lookup] at hpos ⊢
    by_cases heq : k = key
    · subst heq; simp only [beq_self_eq_true, ↓reduceIte] at hpos ⊢; exact hall.1.1
    · have hbeq : (k == key) = false := beq_false_of_ne heq
      rw [hbeq] at hpos ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hpos ⊢
      split at hpos
      · rename_i hlt; simp only [hlt, ↓reduceIte]; exact ihl hall.1.2 hpos
      · rename_i hlt; simp only [hlt, ↓reduceIte]; exact ihr hall.2 hpos

/-- Bitmask soundness: `maskSound W S pos key` asserts that `key < 2^W` and every bit `j < W` set
    in `key` corresponds to a true entry `S (pos - j) = true` with `j ≤ pos`. -/
def maskSound (W : Nat) (S : Nat → Bool) (pos key : Nat) : Prop :=
  key < 2 ^ W ∧ ∀ j : Nat, j < W → ((key >>> j) &&& 1) = 1 → j ≤ pos ∧ S (pos - j) = true

private theorem bit_shift_and1 (x j : Nat) : ((x >>> j) &&& 1) = (x / 2 ^ j) % 2 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]

private theorem maskSound_root {W : Nat} (hW : 1 ≤ W) {S : Nat → Bool} {pos : Nat}
    (hS : S pos = true) : maskSound W S pos 1 := by
  refine ⟨Nat.one_lt_two_pow (by omega), fun j _ hbit => ?_⟩
  rw [bit_shift_and1] at hbit
  cases j with
  | zero => exact ⟨Nat.zero_le _, by simpa using hS⟩
  | succ j' =>
    have h2 : 2 ≤ 2 ^ (j' + 1) := by
      rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_left 2 (Nat.pow_pos (by decide))
    have hz : 1 / 2 ^ (j' + 1) = 0 := Nat.div_eq_of_lt (by omega)
    rw [hz] at hbit; omega

private theorem maskSound_step {W : Nat} (_hW : 1 ≤ W) {S : Nat → Bool} {pos key g : Nat}
    (hg : 1 ≤ g) (hms : maskSound W S pos key) (hS : S (pos + g) = true) :
    maskSound W S (pos + g) (stepGapMask W key g) := by
  refine ⟨Nat.mod_lt _ (Nat.pow_pos (by decide)), fun j hj hbit => ?_⟩
  unfold stepGapMask at hbit
  rw [bit_shift_and1] at hbit
  have hmod_div : (((key <<< g) ||| 1) % 2 ^ W) / 2 ^ j % 2 = (((key <<< g) ||| 1) / 2 ^ j) % 2 := by
    have hsplit : 2 ^ W = 2 ^ j * 2 ^ (W - j) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    have hpow_pos : 0 < 2 ^ (W - j) := Nat.pow_pos (by decide)
    have h2dvd : 2 ∣ 2 ^ (W - j) := by
      have : W - j = (W - j - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
    have hdiv_mod : (((key <<< g) ||| 1) % (2 ^ j * 2 ^ (W - j))) / 2 ^ j =
        (((key <<< g) ||| 1) / 2 ^ j) % 2 ^ (W - j) := by
      rw [Nat.mod_mul_right_div_self]
    rw [hsplit, hdiv_mod]
    rcases h2dvd with ⟨c, hc⟩
    rw [hc, Nat.mod_mul_right_mod]
  rw [hmod_div] at hbit
  have hsh : ((key <<< g) ||| 1) = key * 2 ^ g + 1 := by
    rw [Nat.shiftLeft_eq]
    have heven : (key * 2 ^ g) % 2 = 0 := by
      have : g = (g - 1) + 1 := by omega
      rw [this, Nat.pow_succ, ← Nat.mul_assoc]; exact Nat.mul_mod_left _ 2
    have h1 : (key * 2 ^ g) ||| 1 = key * 2 ^ g + 1 := by
      have hdiv := Nat.div_add_mod (key * 2 ^ g) 2
      have h2k : key * 2 ^ g = 2 * ((key * 2 ^ g) / 2) := by omega
      rw [h2k]
      have hor : (2 * ((key * 2 ^ g) / 2)) ||| 1 = 2 * ((key * 2 ^ g) / 2) + 1 := by
        -- Bitwise OR with 1 on an even Nat `2*q` equals `2*q + 1`!
        rw [Nat.or_comm]
        have : ∀ q : Nat, 1 ||| (2 * q) = 2 * q + 1 := fun q => by
          apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.testBit_or]
          cases i with
          | zero => simp [Nat.testBit_zero]
          | succ i' =>
            have h1z : (1 : Nat).testBit (i' + 1) = false := by
              rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
              have h2 : 2 ≤ 2 ^ (i' + 1) := by
                rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_left 2 (Nat.pow_pos (by decide))
              rw [Nat.div_eq_of_lt (by omega)]; rfl
            rw [h1z, Bool.false_or]
            simp only [Nat.testBit_succ]
            have hd1 : (2 * q) / 2 = q := Nat.mul_div_right q (by decide)
            have hd2 : (2 * q + 1) / 2 = q := by omega
            rw [hd1, hd2]
        exact this _
      exact hor
    exact h1
  rw [hsh] at hbit
  cases j with
  | zero => exact ⟨Nat.zero_le _, by simpa using hS⟩
  | succ j' =>
    by_cases hge : g ≤ j' + 1
    · have hpow : 2 ^ (j' + 1) = 2 ^ g * 2 ^ (j' + 1 - g) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le hge]
      have hdiv : (key * 2 ^ g + 1) / 2 ^ (j' + 1) = key / 2 ^ (j' + 1 - g) := by
        rw [hpow, ← Nat.div_div_eq_div_mul]
        have h1 : (key * 2 ^ g + 1) / 2 ^ g = key := by
          rw [Nat.mul_comm, Nat.mul_add_div (Nat.pow_pos (by decide)),
              Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega)), Nat.add_zero]
        rw [h1]
      rw [hdiv] at hbit
      have hbit' : ((key >>> (j' + 1 - g)) &&& 1) = 1 := by rw [bit_shift_and1]; exact hbit
      have ⟨hle, hSp⟩ := hms.2 (j' + 1 - g) (by omega) hbit'
      refine ⟨by omega, ?_⟩
      have hidx : pos + g - (j' + 1) = pos - (j' + 1 - g) := by omega
      rw [hidx]; exact hSp
    · have hpow : 2 ^ g = 2 ^ (j' + 1) * 2 ^ (g - (j' + 1)) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      have hdiv : (key * 2 ^ g + 1) / 2 ^ (j' + 1) = key * 2 ^ (g - (j' + 1)) := by
        rw [hpow, ← Nat.mul_assoc, Nat.mul_comm key (2 ^ (j' + 1)), Nat.mul_assoc,
            Nat.mul_add_div (Nat.pow_pos (by decide)),
            Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega)), Nat.add_zero]
      rw [hdiv] at hbit
      have heven : (key * 2 ^ (g - (j' + 1))) % 2 = 0 := by
        have : g - (j' + 1) = (g - (j' + 1) - 1) + 1 := by omega
        rw [this, Nat.pow_succ, ← Nat.mul_assoc]; exact Nat.mul_mod_left _ 2
      rw [heven] at hbit; omega

private theorem maskSound_unblocked {k D W : Nat} (hW : D * (k - 1) + 1 ≤ W) (hk : 1 ≤ k)
    {S : Nat → Bool} {pos nm : Nat}
    (hAvoid : AvoidsKAP k D S) (hms : maskSound W S pos nm) (hS : S pos = true) :
    hasAPEndMask k D nm = false := by
  by_cases hb : hasAPEndMask k D nm = true
  · exfalso
    unfold hasAPEndMask at hb
    simp only [List.any_eq_true, List.mem_range, List.all_eq_true, beq_iff_eq] at hb
    rcases hb with ⟨d0, hd0, hall⟩
    let d := d0 + 1
    have hd_pos : 1 ≤ d := by omega
    have hd_le : d ≤ D := by omega
    have hall_true : ∀ j : Nat, j < k → j * d ≤ pos ∧ S (pos - j * d) = true := by
      intro j hj
      cases j with
      | zero => exact ⟨by simp, by simpa using hS⟩
      | succ j' =>
        have hbit := hall j' (by omega)
        have hjd_lt : (j' + 1) * d < W := by
          have : (j' + 1) * d ≤ (k - 1) * D := Nat.mul_le_mul (by omega) hd_le
          rw [Nat.mul_comm] at hW; omega
        exact hms.2 ((j' + 1) * d) hjd_lt hbit
    have hkd_le : (k - 1) * d ≤ pos := (hall_true (k - 1) (by omega)).1
    rcases hAvoid (pos - (k - 1) * d) d hd_pos hd_le with ⟨j, hj, hfalse⟩
    have hidx : pos - (k - 1) * d + j * d = pos - (k - 1 - j) * d := by
      have h1 : j * d + (k - 1 - j) * d = (k - 1) * d := by
        rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
      omega
    rw [hidx] at hfalse
    have htr := (hall_true (k - 1 - j) (by omega)).2
    rw [htr] at hfalse; cases hfalse
  · cases h : hasAPEndMask k D nm
    · rfl
    · exact False.elim (hb h)

/-- Master soundness theorem for ANY verified 1-anchored Bellman–Ford `CertTree`!
    Proves `q * countRange S n ≤ p * n + maxV` unconditionally for EVERY `S` avoiding `k`-APs
    of step `≤ D` and EVERY `n : Nat`! -/
theorem certTree_sound {k D p q W maxV gMax : Nat}
    (hk : 1 ≤ k) (hp : 1 ≤ p) (hpq : p < q) (hW : D * (k - 1) + 1 ≤ W)
    (hgMax : maxV + q ≤ p * (gMax + 1))
    (t : CertTree)
    (hchk : checkCertTree k D p q W maxV gMax t = true)
    (S : Nat → Bool) (hAvoid : AvoidsKAP k D S) :
    ∀ n : Nat, q * countRange S n ≤ p * n + maxV := by
  have hW1 : 1 ≤ W := by omega
  unfold checkCertTree at hchk
  have hchk' := Bool.and_eq_true _ _ |>.mp hchk
  have hroot : q - p ≤ t.lookup 1 := of_decide_eq_true hchk'.1
  have hall := hchk'.2
  have hphi_le : ∀ key, t.lookup key ≤ maxV := by
    intro key
    by_cases hpos : 0 < t.lookup key
    · have hf := CertTree.lookup_pos_check hall hpos
      have hf1 := (Bool.and_eq_true _ _ |>.mp hf).1
      exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hf1).2
    · omega
  have hinv : ∀ n : Nat,
      q * countRange S n ≤ p * n ∨
      ∃ pos key, pos < n ∧ S pos = true ∧ maskSound W S pos key ∧
        1 ≤ t.lookup key ∧
        q * countRange S n + p * (n - 1 - pos) ≤ p * n + t.lookup key := by
    intro n; induction n with
    | zero => left; simp [countRange]
    | succ m ih =>
      cases hSm : S m with
      | false =>
        rw [countRange_succ_false hSm]
        rcases ih with h0 | ⟨pos, key, hpos, hSp, hms, hphi_pos, hineq⟩
        · left; rw [Nat.mul_succ]; omega
        · right; refine ⟨pos, key, by omega, hSp, hms, hphi_pos, ?_⟩
          have hd : m + 1 - 1 - pos = (m - 1 - pos) + 1 := by omega
          rw [hd, Nat.mul_succ, Nat.mul_succ]; omega
      | true =>
        rw [countRange_succ_true hSm]
        rcases ih with h0 | ⟨pos, key, hpos, hSp, hms, hphi_pos, hineq⟩
        · right
          refine ⟨m, 1, Nat.lt_succ_self m, hSm, maskSound_root hW1 hSm, by omega, ?_⟩
          have hz : m + 1 - 1 - m = 0 := by omega
          rw [hz, Nat.mul_zero, Nat.add_zero, Nat.mul_succ, Nat.mul_succ]; omega
        · let g := m - pos
          have hg : 1 ≤ g := by omega
          have hmg : pos + g = m := by omega
          by_cases hgt : t.lookup key + q > p * g
          · let nkey := stepGapMask W key g
            have hms' : maskSound W S m nkey := by
              rw [← hmg]; exact maskSound_step hW1 hg hms (by rwa [hmg])
            have hunb : hasAPEndMask k D nkey = false := maskSound_unblocked hW hk hAvoid hms' hSm
            have hphi_next : t.lookup nkey ≥ t.lookup key + q - p * g := by
              have hf := CertTree.lookup_pos_check hall (by omega : 0 < t.lookup key)
              have hf1 := (Bool.and_eq_true _ _ |>.mp hf).1
              have hf2 := (Bool.and_eq_true _ _ |>.mp hf).2
              have hv_le : t.lookup key ≤ maxV := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hf1).2
              have hg_lt : g - 1 < gMax := by
                by_cases hlt : g - 1 < gMax
                · exact hlt
                · have hge : gMax + 1 ≤ g := by omega
                  have : p * (gMax + 1) ≤ p * g := Nat.mul_le_mul_left p hge
                  omega
              have hent := List.all_eq_true.mp hf2 (g - 1) (List.mem_range.mpr hg_lt)
              have hgm : g - 1 + 1 = g := by omega
              dsimp only at hent
              rw [hgm] at hent
              have hcond : (decide (t.lookup key + q > p * g) && !hasAPEndMask k D (stepGapMask W key g)) = true := by
                simp [hgt, hunb, nkey]
              rw [hcond] at hent
              simpa [nkey] using hent
            right
            refine ⟨m, nkey, Nat.lt_succ_self m, hSm, hms', by omega, ?_⟩
            have hz : m + 1 - 1 - m = 0 := by omega
            have hpg : p * g = p * (m - 1 - pos) + p := by
              have : g = (m - 1 - pos) + 1 := by omega
              rw [this, Nat.mul_succ]
            rw [hz, Nat.mul_zero, Nat.add_zero, Nat.mul_succ, Nat.mul_succ]
            omega
          · left
            have hpg : p * g = p * (m - 1 - pos) + p := by
              have : g = (m - 1 - pos) + 1 := by omega
              rw [this, Nat.mul_succ]
            rw [Nat.mul_succ, Nat.mul_succ]
            omega
  intro n
  rcases hinv n with h0 | ⟨pos, key, _, _, _, _, hineq⟩
  · omega
  · have hle := hphi_le key; omega

/-! ## Section 5. Reusable Periodic Witness Checker `avoidsKAPModP` -/

def periodicSet (P mask : Nat) (n : Nat) : Bool :=
  ((mask >>> (n % P)) &&& 1) == 1

def avoidsKAPModP (k P mask D : Nat) : Bool :=
  (List.range D).all (fun d0 =>
    let d := d0 + 1
    (List.range P).all (fun r =>
      (List.range k).any (fun j =>
        periodicSet P mask (r + j * d) == false)))

theorem avoidsKAPModP_sound {k P mask D : Nat} (hP : 0 < P)
    (h : avoidsKAPModP k P mask D = true) : AvoidsKAP k D (periodicSet P mask) := by
  unfold avoidsKAPModP at h
  simp only [List.all_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq] at h
  intro a d hd1 hdD
  have hr := h (d - 1) (by omega) (a % P) (Nat.mod_lt a hP)
  rcases hr with ⟨j, hj, hfalse⟩
  refine ⟨j, hj, ?_⟩
  have hmod : (a + j * d) % P = (a % P + j * (d - 1 + 1)) % P := by
    have : d - 1 + 1 = d := by omega
    rw [this, Nat.mod_add_mod]
  unfold periodicSet at hfalse ⊢
  rw [hmod]; exact hfalse

theorem countRange_periodic_block {P mask c : Nat} (_hP : 0 < P)
    (hblk : countRange (periodicSet P mask) P = c) :
    ∀ t : Nat, countRange (periodicSet P mask) (P * t) = c * t := by
  have hshift : ∀ a i : Nat, periodicSet P mask (P * a + i) = periodicSet P mask i := by
    intro a i; unfold periodicSet; rw [Nat.mul_add_mod]
  have hcongr : ∀ a m : Nat, countRange (fun i => periodicSet P mask (P * a + i)) m = countRange (periodicSet P mask) m := by
    intro a m; induction m with
    | zero => rfl
    | succ r ih => simp only [countRange, hshift a r, ih]
  intro t; induction t with
  | zero => simp [countRange]
  | succ m ih =>
    rw [Nat.mul_succ, countRange_add, ih, hcongr m P, hblk, Nat.mul_succ]

/-! ## Section 6. World-First Exact Composite `k = 10` Ladder (`D = 3, 4, 5, 6`) -/

/-- Exact 481-state 1-anchored BST certificate for `β_10(3) ≤ 20 / 23` (`max_phi = 38`, `W = 28`). -/
def cert481K10D3 : CertTree := (N 199221183 16 (N 16744383 26 (N 261623 8 (N 16367 19 (N 2031 10 (N 253 1 (N 15 12 (N 3 6 (N 1 3 L L) (N 7 9 L L)) (N 63 18 (N 31 15 L L) (N 127 21 L L))) (N 511 27 (N 507 4 (N 255 24 L L) (N 509 4 L L)) (N 1019 7 (N 1015 7 L L) (N 1021 7 L L)))) (N 8127 16 (N 4063 13 (N 2043 10 (N 2039 10 L L) (N 2045 10 L L)) (N 4087 13 (N 4079 13 L L) (N 4091 13 L L))) (N 16255 19 (N 8175 16 (N 8159 16 L L) (N 8183 16 L L)) (N 16351 19 (N 16319 19 L L) L)))) (N 130555 5 (N 65279 25 (N 32735 22 (N 32639 22 (N 32511 22 L L) (N 32703 22 L L)) (N 65023 25 (N 65021 2 L L) (N 65277 2 L L))) (N 65471 25 (N 65407 25 (N 65405 2 L L) (N 65469 2 L L)) (N 130045 5 (N 130043 5 L L) L))) (N 130943 28 (N 130813 5 (N 130559 28 (N 130557 5 L L) (N 130811 5 L L)) (N 130939 5 (N 130815 28 L L) (N 130941 5 L L))) (N 261111 8 (N 260091 8 (N 260087 8 L L) (N 260093 8 L L)) (N 261117 8 (N 261115 8 L L) L))))) (N 2093023 17 (N 523259 11 (N 520175 11 (N 261879 8 (N 261629 8 (N 261627 8 L L) (N 261631 31 L L)) (N 261885 8 (N 261883 8 L L) (N 261887 31 L L))) (N 522235 11 (N 520187 11 (N 520183 11 L L) (N 522223 11 L L)) (N 523255 11 (N 523247 11 L L) L))) (N 1046523 14 (N 1040367 14 (N 523759 11 (N 523261 11 L L) (N 523771 11 L L)) (N 1044471 14 (N 1044447 14 L L) (N 1046511 14 L L))) (N 2080735 17 (N 1047543 14 (N 1047519 14 L L) (N 1047549 14 L L)) (N 2088943 17 (N 2088895 17 L L) L)))) (N 8355775 23 (N 4186047 20 (N 2095099 17 (N 2095039 17 (N 2093047 17 L L) (N 2095087 17 L L)) (N 4177791 20 (N 4161471 20 L L) (N 4177887 20 L L))) (N 4190199 20 (N 4190079 20 (N 4186095 20 L L) (N 4190175 20 L L)) (N 8355583 23 (N 8322943 23 L L) L))) (N 16711165 3 (N 8380351 23 (N 8372191 23 (N 8372095 23 L L) (N 8380159 23 L L)) (N 16645885 3 (N 8380399 23 L L) (N 16645887 26 L L))) (N 16744189 3 (N 16711549 3 (N 16711167 26 L L) (N 16711551 26 L L)) (N 16744381 3 (N 16744191 26 L L) L)))))) (N 125812607 21 (N 66583547 9 (N 33488379 6 (N 33291773 6 (N 16760703 26 (N 16760319 26 (N 16760317 3 L L) (N 16760701 3 L L)) (N 16760799 26 (N 16760797 3 L L) (N 33291771 6 L L))) (N 33423099 6 (N 33422331 6 (N 33291775 29 L L) (N 33422333 6 L L)) (N 33423103 29 (N 33423101 6 L L) L))) (N 33521403 6 (N 33488765 6 (N 33488383 29 (N 33488381 6 L L) (N 33488763 6 L L)) (N 33520635 6 (N 33488767 29 L L) (N 33520637 6 L L))) (N 33521597 6 (N 33521407 29 (N 33521405 6 L L) (N 33521595 6 L L)) (N 66583543 9 (N 33521599 29 L L) L)))) (N 66977535 32 (N 66846207 32 (N 66844669 9 (N 66844663 9 (N 66583549 9 L L) (N 66844667 9 L L)) (N 66846203 9 (N 66846199 9 L L) (N 66846205 9 L L))) (N 66977527 9 (N 66976763 9 (N 66976759 9 L L) (N 66976765 9 L L)) (N 66977533 9 (N 66977531 9 L L) L))) (N 67043191 9 (N 67042807 9 (N 67041275 9 (N 67041271 9 L L) (N 67041277 9 L L)) (N 67042813 9 (N 67042811 9 L L) (N 67042815 32 L L))) (N 117423997 1 (N 67043197 9 (N 67043195 9 L L) (N 67043199 32 L L)) (N 125763455 23 (N 117423999 24 L L) L))))) (N 133955071 35 (N 133689339 12 (N 133167099 12 (N 133160895 19 (N 133103487 23 (N 130006911 19 L L) (N 133152639 19 L L)) (N 133164927 19 (N 133160943 19 L L) (N 133167087 17 L L))) (N 133677039 17 (N 133676991 17 (N 133167999 19 L L) (N 133677023 17 L L)) (N 133689335 12 (N 133689327 12 L L) L))) (N 133953527 12 (N 133692413 12 (N 133692407 12 (N 133692399 12 L L) (N 133692411 12 L L)) (N 133953407 19 (N 133939071 19 L L) (N 133953519 15 L L))) (N 133955063 12 (N 133953533 12 (N 133953531 12 L L) (N 133955055 12 L L)) (N 133955069 12 (N 133955067 12 L L) L)))) (N 134086395 12 (N 134082555 12 (N 134021055 23 (N 134020863 23 (N 133955199 19 L L) (N 134020991 23 L L)) (N 134082543 12 (N 134070255 17 L L) (N 134082551 12 L L))) (N 134085629 12 (N 134085623 12 (N 134085615 12 L L) (N 134085627 12 L L)) (N 134086391 12 (N 134086383 12 L L) L))) (N 167739135 27 (N 167706109 4 (N 134086399 35 (N 134086397 12 L L) (N 167706107 4 L L)) (N 167739131 4 (N 167706111 27 L L) (N 167739133 4 L L))) (N 192929727 21 (N 167739325 4 (N 167739323 4 L L) (N 167739327 27 L L)) (N 197124031 18 (N 197099455 20 L L) L))))))) (N 260013051 5 (N 234831807 17 (N 218087295 24 (N 201187263 16 (N 200800191 16 (N 200798175 16 (N 200794047 16 (N 200769471 20 L L) (N 200798143 16 L L)) (N 200798199 16 (N 200798191 16 L L) (N 200798203 16 L L))) (N 201056223 14 (N 200801271 14 (N 200801215 16 L L) (N 200801727 16 L L)) (N 201056247 14 (N 201056239 14 L L) (N 201062397 8 L L)))) (N 201260535 7 (N 201228159 20 (N 201194487 12 (N 201194431 16 L L) (N 201195327 16 L L)) (N 201228255 20 (N 201228223 20 L L) (N 201252855 14 L L))) (N 218070781 1 (N 201260541 7 (N 201260539 7 L L) (N 201260543 30 L L)) (N 218087293 1 (N 218070783 24 L L) L)))) (N 234617823 13 (N 234602463 17 (N 232767455 17 (N 218087391 24 (N 218087389 1 L L) (N 230682591 18 L L)) (N 233828319 13 (N 232779743 15 L L) (N 234352635 11 L L))) (N 234616823 13 (N 234616799 13 (N 234614751 13 L L) (N 234616815 13 L L)) (N 234616829 13 (N 234616827 13 L L) L))) (N 234745851 11 (N 234618367 29 (N 234618363 11 (N 234618335 13 L L) (N 234618365 6 L L)) (N 234745839 11 (N 234618591 13 L L) (N 234745847 11 L L))) (N 234814973 4 (N 234814943 13 (N 234811359 13 L L) (N 234814971 9 L L)) (N 234815391 13 (N 234814975 27 L L) L))))) (N 251592189 2 (N 251394045 8 (N 243261375 21 (N 234847995 4 (N 234831855 17 (N 234831839 17 L L) (N 234844155 11 L L)) (N 234847999 27 (N 234847997 4 L L) (N 243253119 21 L L))) (N 250607599 12 (N 249559023 15 (N 243261423 21 L L) (N 250601455 14 L L)) (N 251132923 9 (N 251131887 10 L L) L))) (N 251526895 10 (N 251526135 10 (N 251525103 10 (N 251518959 14 L L) (N 251526127 10 L L)) (N 251526141 10 (N 251526139 10 L L) (N 251526639 10 L L))) (N 251590647 8 (N 251526911 26 (N 251526909 8 L L) (N 251527023 10 L L)) (N 251590653 8 (N 251590651 8 L L) L)))) (N 259518447 11 (N 251633647 14 (N 251625213 6 (N 251623407 10 (N 251592191 25 L L) (N 251625199 10 L L)) (N 251625423 10 (N 251625215 24 L L) (N 251633631 14 L L))) (N 255848415 18 (N 251639805 8 (N 251633655 14 L L) (N 255844287 18 L L)) (N 258997239 12 (N 255848439 18 L L) L))) (N 259980791 7 (N 259783671 7 (N 259518459 11 (N 259518455 11 L L) (N 259521527 9 L L)) (N 259977207 11 (N 259784189 6 L L) (N 259980279 7 L L))) (N 259981047 7 (N 259980797 7 (N 259980795 7 L L) (N 259980799 30 L L)) (N 259981239 7 (N 259981175 7 L L) L)))))) (N 266321887 22 (N 264208319 25 (N 263976957 8 (N 260034555 11 (N 260030327 7 (N 260013823 22 (N 260013053 5 L L) (N 260029431 7 L L)) (N 260034543 11 (N 260030439 7 L L) (N 260034551 11 L L))) (N 263716347 9 (N 262141935 15 (N 262139871 15 L L) (N 262141947 15 L L)) (N 263976955 8 (N 263976951 8 L L) L))) (N 264207867 4 (N 264109563 4 (N 263978493 6 (N 263978491 6 L L) (N 263978495 29 L L)) (N 264175103 25 (N 264175101 2 L L) (N 264206331 8 L L))) (N 264208251 4 (N 264208125 4 (N 264208123 4 L L) (N 264208127 27 L L)) (N 264208317 2 (N 264208315 4 L L) L)))) (N 265288701 12 (N 264234999 8 (N 264232443 4 (N 264224253 2 (N 264208347 4 L L) (N 264224255 25 L L)) (N 264232895 23 (N 264232891 4 L L) (N 264232947 4 L L))) (N 264236543 25 (N 264235005 8 (N 264235003 8 L L) (N 264236541 2 L L)) (N 265288695 12 (N 265287663 12 L L) L))) (N 266305279 22 (N 266206973 3 (N 266206203 5 (N 266075901 6 L L) (N 266206205 5 L L)) (N 266272509 1 (N 266206975 26 L L) (N 266272639 23 L L))) (N 266321791 24 (N 266321661 1 (N 266320893 5 L L) (N 266321789 1 L L)) (N 266321885 1 (N 266321853 1 L L) L))))) (N 267906815 22 (N 267354047 20 (N 266335227 5 (N 266334173 1 (N 266329855 22 (N 266321901 1 L L) (N 266333949 1 L L)) (N 266334199 15 (N 266334175 20 L L) (N 266334201 1 L L))) (N 266862075 9 (N 266335999 22 (N 266335229 5 L L) (N 266861559 9 L L)) (N 267320831 25 (N 267320829 2 L L) L))) (N 267648511 29 (N 267647995 6 (N 267385341 2 (N 267378623 21 L L) (N 267385343 25 L L)) (N 267648507 6 (N 267647997 6 L L) (N 267648509 6 L L))) (N 267845567 23 (N 267648765 6 (N 267648763 6 L L) (N 267648767 29 L L)) (N 267894719 18 (N 267878143 22 L L) L)))) (N 268140511 20 (N 267910399 22 (N 267907063 18 (N 267907039 18 (N 267907007 18 L L) (N 267907055 18 L L)) (N 267910079 18 (N 267907067 18 L L) (N 267910135 18 L L))) (N 268041983 26 (N 268041727 26 (N 268041725 3 L L) (N 268041981 3 L L)) (N 268042111 26 (N 268042109 3 L L) L))) (N 268171261 15 (N 268171231 15 (N 268165103 15 (N 268165087 15 L L) (N 268165111 15 L L)) (N 268171255 15 (N 268171247 15 L L) (N 268171259 15 L L))) (N 268172795 15 (N 268172783 15 (N 268172767 15 L L) (N 268172791 15 L L)) (N 268172799 38 (N 268172797 15 L L) L))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem cert481_ok :
    checkCertTree 10 3 20 23 28 38 3 cert481K10D3 = true := by decide

private theorem witness23_ok : avoidsKAPModP 10 23 7331775 3 = true := by decide
private theorem witness23_cnt : countRange (periodicSet 23 7331775) 23 = 20 := by decide
private theorem witness23_fails_D4 : avoidsKAPModP 10 23 7331775 4 = false := by decide

/-- **THEOREM 3 (FIRST-REPORTED ISOLATED PRIME-23 ROTH-ESCAPE SPIKE: `β_10(3) = 20 / 23`):**
    1. Unconditional upper bound: `23 * countRange S n ≤ 20 * n + 38` for EVERY `AvoidsKAP 10 3 S`
       (strictly refuting naive `7/8`, since `20/23 < 7/8`!).
    2. Exact period-23 lower witness (`holes = {6, 13, 20} mod 23`, `20/23` strictly above `13/15`
       and `6/7`, breaking sharply at `D = 4`). -/
theorem beta_10_D3_exact_20_23 :
    (∀ S, AvoidsKAP 10 3 S → ∀ n, 23 * countRange S n ≤ 20 * n + 38) ∧
    (AvoidsKAP 10 3 (periodicSet 23 7331775) ∧
      ∀ t, countRange (periodicSet 23 7331775) (23 * t) = 20 * t) ∧
    (avoidsKAPModP 10 23 7331775 4 = false) :=
  ⟨fun S hS n => certTree_sound (by decide) (by decide) (by decide) (by decide) (by decide) cert481K10D3 cert481_ok S hS n,
   ⟨avoidsKAPModP_sound (by decide) witness23_ok, countRange_periodic_block (by decide) witness23_cnt⟩,
   witness23_fails_D4⟩

/-- Exact 668-state 1-anchored BST certificate for `β_10(4) ≤ 13 / 15` (`max_phi = 26`, `W = 37`). -/
def cert668K10D4 : CertTree := (N 8581282807 6 (N 33521405 5 (N 1046523 10 (N 65469 2 (N 4079 9 (N 509 3 (N 63 12 (N 7 6 (N 3 4 (N 1 2 L L) L) (N 31 10 (N 15 8 L L) L)) (N 255 16 (N 253 1 (N 127 14 L L) L) (N 507 3 L L))) (N 2031 7 (N 1019 5 (N 1015 5 (N 511 18 L L) L) (N 1021 5 L L)) (N 2045 7 (N 2043 7 (N 2039 7 L L) L) (N 4063 9 L L)))) (N 32511 15 (N 8183 11 (N 8127 11 (N 4091 9 (N 4087 9 L L) L) (N 8175 11 (N 8159 11 L L) L)) (N 16351 13 (N 16319 13 (N 16255 13 L L) L) (N 16367 13 L L))) (N 65023 17 (N 32735 15 (N 32703 15 (N 32639 15 L L) L) (N 65021 2 L L)) (N 65405 2 (N 65279 17 (N 65277 2 L L) L) (N 65407 17 L L))))) (N 261629 6 (N 130941 4 (N 130559 19 (N 130045 4 (N 130043 4 (N 65471 17 L L) L) (N 130557 4 (N 130555 4 L L) L)) (N 130815 19 (N 130813 4 (N 130811 4 L L) L) (N 130939 4 L L))) (N 261111 6 (N 260091 6 (N 260087 6 (N 130943 19 L L) L) (N 260093 6 L L)) (N 261623 6 (N 261117 6 (N 261115 6 L L) L) (N 261627 6 L L)))) (N 523247 8 (N 520175 8 (N 261883 6 (N 261879 6 (N 261631 21 L L) L) (N 261887 21 (N 261885 6 L L) L)) (N 522223 8 (N 520187 8 (N 520183 8 L L) L) (N 522235 8 L L))) (N 523771 8 (N 523261 8 (N 523259 8 (N 523255 8 L L) L) (N 523759 8 L L)) (N 1044471 10 (N 1044447 10 (N 1040367 10 L L) L) (N 1046511 10 L L)))))) (N 16711547 3 (N 8322943 16 (N 2095099 12 (N 2088943 12 (N 1047549 10 (N 1047543 10 (N 1047519 10 L L) L) (N 2088895 12 (N 2080735 12 L L) L)) (N 2095039 12 (N 2093047 12 (N 2093023 12 L L) L) (N 2095087 12 L L))) (N 4186095 14 (N 4177887 14 (N 4177791 14 (N 4161471 14 L L) L) (N 4186047 14 L L)) (N 4190199 14 (N 4190175 14 (N 4190079 14 L L) L) (N 8322941 1 L L)))) (N 8380349 1 (N 8372095 16 (N 8355773 1 (N 8355583 16 (N 8355581 1 L L) L) (N 8372093 1 (N 8355775 16 L L) L)) (N 8380157 1 (N 8372191 16 (N 8372189 1 L L) L) (N 8380159 16 L L))) (N 16645885 3 (N 8380399 16 (N 8380397 1 (N 8380351 16 L L) L) (N 16645883 3 L L)) (N 16711165 3 (N 16711163 3 (N 16645887 18 L L) L) (N 16711167 18 L L))))) (N 33291775 20 (N 16760319 18 (N 16744379 3 (N 16744187 3 (N 16711551 18 (N 16711549 3 L L) L) (N 16744191 18 (N 16744189 3 L L) L)) (N 16760315 3 (N 16744383 18 (N 16744381 3 L L) L) (N 16760317 3 L L))) (N 16760797 3 (N 16760703 18 (N 16760701 3 (N 16760699 3 L L) L) (N 16760795 3 L L)) (N 33291771 5 (N 33291767 5 (N 16760799 18 L L) L) (N 33291773 5 L L)))) (N 33488383 20 (N 33423101 5 (N 33422333 5 (N 33422331 5 (N 33422327 5 L L) L) (N 33423099 5 (N 33423095 5 L L) L)) (N 33488379 5 (N 33488375 5 (N 33423103 20 L L) L) (N 33488381 5 L L))) (N 33520631 5 (N 33488765 5 (N 33488763 5 (N 33488759 5 L L) L) (N 33488767 20 L L)) (N 33521399 5 (N 33520637 5 (N 33520635 5 L L) L) (N 33521403 5 L L))))))) (N 267907039 11 (N 133167087 9 (N 66976763 7 (N 66844663 7 (N 66583535 7 (N 33521595 5 (N 33521591 5 (N 33521407 20 L L) L) (N 33521599 20 (N 33521597 5 L L) L)) (N 66583549 7 (N 66583547 7 (N 66583543 7 L L) L) (N 66844655 7 L L))) (N 66846203 7 (N 66846191 7 (N 66844669 7 (N 66844667 7 L L) L) (N 66846199 7 L L)) (N 66976751 7 (N 66846207 22 (N 66846205 7 L L) L) (N 66976759 7 L L)))) (N 67042799 7 (N 66977535 22 (N 66977527 7 (N 66977519 7 (N 66976765 7 L L) L) (N 66977533 7 (N 66977531 7 L L) L)) (N 67041275 7 (N 67041271 7 (N 67041263 7 L L) L) (N 67041277 7 L L))) (N 67043183 7 (N 67042813 7 (N 67042811 7 (N 67042807 7 L L) L) (N 67042815 22 L L)) (N 67043197 7 (N 67043195 7 (N 67043191 7 L L) L) (N 67043199 22 L L))))) (N 133955071 24 (N 133953503 9 (N 133692383 9 (N 133689327 9 (N 133689311 9 (N 133167099 9 L L) L) (N 133689339 9 (N 133689335 9 L L) L)) (N 133692411 9 (N 133692407 9 (N 133692399 9 L L) L) (N 133692413 9 L L))) (N 133955039 9 (N 133953531 9 (N 133953527 9 (N 133953519 9 L L) L) (N 133953533 9 L L)) (N 133955067 9 (N 133955063 9 (N 133955055 9 L L) L) (N 133955069 9 L L)))) (N 134086383 9 (N 134085615 9 (N 134082551 9 (N 134082543 9 (N 134082527 9 L L) L) (N 134085599 9 (N 134082555 9 L L) L)) (N 134085629 9 (N 134085627 9 (N 134085623 9 L L) L) (N 134086367 9 L L))) (N 266334175 11 (N 134086397 9 (N 134086395 9 (N 134086391 9 L L) L) (N 134086399 24 L L)) (N 267384767 11 (N 267378623 11 (N 266334199 11 L L) L) (N 267907007 11 L L)))))) (N 2139078141 2 (N 268172797 11 (N 268171231 11 (N 268165055 11 (N 267907067 11 (N 267907063 11 (N 267907055 11 L L) L) (N 267910135 11 (N 267910079 11 L L) L)) (N 268165111 11 (N 268165103 11 (N 268165087 11 L L) L) (N 268171199 11 L L))) (N 268172735 11 (N 268171259 11 (N 268171255 11 (N 268171247 11 L L) L) (N 268171261 11 L L)) (N 268172791 11 (N 268172783 11 (N 268172767 11 L L) L) (N 268172795 11 L L)))) (N 536342519 13 (N 536330175 13 (N 534757247 13 (N 532668351 13 (N 268172799 26 L L) L) (N 535814079 13 (N 534769535 13 L L) L)) (N 536342495 13 (N 536342463 13 (N 536342399 13 L L) L) (N 536342511 13 L L))) (N 1071628159 15 (N 536345591 13 (N 536345535 13 (N 536342523 13 L L) L) (N 1069514495 15 L L)) (N 2139028989 2 (N 2130673405 2 (N 1072684991 15 L L) L) (N 2139028991 17 L L))))) (N 4290641403 4 (N 2145382141 2 (N 2145369981 2 (N 2145320701 2 (N 2143256319 17 (N 2143256317 2 L L) L) (N 2145369853 2 (N 2145369597 2 L L) L)) (N 2145370077 2 (N 2145370045 2 (N 2145369983 17 L L) L) (N 2145370093 2 L L))) (N 4278057981 4 (N 4261346811 4 (N 2145382393 2 (N 2145382365 2 L L) L) (N 4278057979 4 L L)) (N 4286512637 4 (N 4286512635 4 (N 4278156283 4 L L) L) (N 4286512639 19 L L)))) (N 4290764731 4 (N 4290739967 19 (N 4290739963 4 (N 4290739707 4 (N 4290739195 4 L L) L) (N 4290739965 4 L L)) (N 4290740187 4 (N 4290740155 4 (N 4290740091 4 L L) L) (N 4290764283 4 L L))) (N 8556115965 6 (N 8556115959 6 (N 8522693623 6 (N 4290764787 4 L L) L) (N 8556115963 6 L L)) (N 8573025275 6 (N 8573025271 6 (N 8556312567 6 L L) L) (N 8573025277 6 L L)))))))) (N 128781836279 11 (N 68650262463 12 (N 34325131231 10 (N 17146050557 8 (N 8581529463 6 (N 8581479935 21 (N 8581479927 6 (N 8581479415 6 (N 8581478391 6 L L) L) (N 8581479933 6 (N 8581479931 6 L L) L)) (N 8581480375 6 (N 8581480311 6 (N 8581480183 6 L L) L) (N 8581528567 6 L L))) (N 17112231931 8 (N 17112231919 8 (N 17045387247 8 (N 8581529575 6 L L) L) (N 17112231927 8 L L)) (N 17146050551 8 (N 17146050543 8 (N 17112625135 8 L L) L) (N 17146050555 8 L L)))) (N 17163057135 8 (N 17162959867 8 (N 17162958831 8 (N 17162956783 8 (N 17162565615 8 L L) L) (N 17162959863 8 (N 17162959855 8 L L) L)) (N 17162960623 8 (N 17162960367 8 (N 17162959869 8 L L) L) (N 17162960751 8 L L))) (N 34225250271 10 (N 34090774495 10 (N 17163059151 8 (N 17163058927 8 L L) L) (N 34224463855 10 L L)) (N 34292101111 10 (N 34292101103 10 (N 34292101087 10 L L) L) (N 34292101115 10 L L))))) (N 68182015933 2 (N 34326114271 10 (N 34325919739 10 (N 34325919711 10 (N 34325917663 10 (N 34325913567 10 L L) L) (N 34325919735 10 (N 34325919727 10 L L) L)) (N 34325921247 10 (N 34325920735 10 (N 34325919741 10 L L) L) (N 34325921503 10 L L))) (N 68178378493 2 (N 60121086967 6 (N 34326118303 10 (N 34326117855 10 L L) L) (N 60121087927 6 L L)) (N 68178378687 17 (N 68178378685 2 (N 68178378495 17 L L) L) (N 68181548991 12 L L)))) (N 68618780407 5 (N 68585062333 2 (N 68450500543 12 (N 68448927711 12 (N 68182015935 17 L L) L) (N 68584202223 12 (N 68584202175 12 L L) L)) (N 68618779643 5 (N 68618779639 5 (N 68585062335 17 L L) L) (N 68618779645 5 L L))) (N 68618780603 5 (N 68618780415 20 (N 68618780413 5 (N 68618780411 5 L L) L) (N 68618780599 5 L L)) (N 68643971005 1 (N 68618780607 20 (N 68618780605 5 L L) L) (N 68643971007 16 L L)))))) (N 103045398239 10 (N 85882437359 8 (N 68652228543 12 (N 68651839479 12 (N 68651839423 12 (N 68651835327 12 (N 68651827135 12 L L) L) (N 68651839471 12 (N 68651839455 12 L L) L)) (N 68651842495 12 (N 68651841471 12 (N 68651839483 12 L L) L) (N 68651843007 12 L L))) (N 85882436591 8 (N 85882433519 8 (N 68652236607 12 (N 68652235711 12 L L) L) (N 85882435567 8 L L)) (N 85882436605 8 (N 85882436603 8 (N 85882436599 8 L L) L) (N 85882437103 8 L L)))) (N 103028866557 3 (N 102808666079 15 (N 98780020219 4 (N 85882535887 8 (N 85882437487 8 L L) L) (N 102808665983 15 (N 98780020699 4 L L) L)) (N 103012007903 15 (N 103011577823 9 (N 102810484703 15 L L) L) (N 103028866555 3 L L))) (N 103028867035 3 (N 103028866941 3 (N 103028866939 3 (N 103028866559 18 L L) L) (N 103028866943 18 L L)) (N 103041462239 14 (N 103028867039 18 (N 103028867037 3 L L) L) (N 103045394399 10 L L))))) (N 120233910207 16 (N 118109486845 2 (N 111660695039 21 (N 111660695031 6 (N 111660694519 6 (N 111660693495 6 L L) L) (N 111660695037 6 (N 111660695035 6 L L) L)) (N 111660695479 6 (N 111660695415 6 (N 111660695287 6 L L) L) (N 111660744679 6 L L))) (N 120225265647 7 (N 120123809775 13 (N 120123809727 13 (N 118109487085 2 L L) L) (N 120124719087 13 L L)) (N 120233910015 16 (N 120233910013 1 (N 120225480687 13 L L) L) (N 120233910205 1 L L)))) (N 124549824255 19 (N 120242175855 8 (N 120240207855 12 (N 120233910255 16 (N 120233910253 1 L L) L) (N 120242173935 8 L L)) (N 124549824251 4 (N 124549823995 4 (N 124549823483 4 L L) L) (N 124549824253 4 L L))) (N 128781381567 11 (N 124549824475 4 (N 124549824443 4 (N 124549824379 4 L L) L) (N 124549849075 4 L L)) (N 128781381623 11 (N 128781381615 11 (N 128781381599 11 L L) L) (N 128781381627 11 L L))))))) (N 136897822203 3 (N 135287269373 7 (N 133110167547 9 (N 130994388925 2 (N 128839580663 10 (N 128836431743 14 (N 128832217079 11 (N 128832109559 5 L L) L) (N 128836431863 14 (N 128836431839 14 L L) L)) (N 130994388861 2 (N 130994388733 2 (N 130994388477 2 L L) L) (N 130994388863 17 L L))) (N 132606586875 13 (N 130994401273 2 (N 130994388973 2 (N 130994388957 2 L L) L) (N 132606586815 13 L L)) (N 133110167535 9 (N 133110167519 9 (N 133109903355 9 L L) L) (N 133110167543 9 L L)))) (N 135022770143 11 (N 133137692607 12 (N 133110394875 9 (N 133110169083 8 (N 133110167549 9 L L) L) (N 133135585275 9 (N 133135531515 3 L L) L)) (N 133139267067 8 (N 133137692667 12 (N 133137692655 12 L L) L) (N 134216671167 15 L L))) (N 135274560507 7 (N 135274560495 7 (N 135274428413 7 (N 135022770173 11 L L) L) (N 135274560503 7 L L)) (N 135274674173 7 (N 135274561277 6 (N 135274560509 7 L L) L) (N 135287242493 1 L L))))) (N 136633376751 11 (N 136230861807 9 (N 135827812287 13 (N 135288323069 10 (N 135288323063 10 (N 135288323039 10 L L) L) (N 135827812223 13 (N 135289110269 6 L L) L)) (N 135827812343 13 (N 135827812335 13 (N 135827812319 13 L L) L) (N 135827812347 13 L L))) (N 136363048701 1 (N 136356756989 5 (N 136356756987 5 (N 136356756983 5 L L) L) (N 136356756991 20 L L)) (N 136633376703 11 (N 136363638267 8 (N 136363638255 8 L L) L) (N 136633376735 11 L L)))) (N 136633384439 11 (N 136633382907 11 (N 136633382879 11 (N 136633382847 11 (N 136633376759 11 L L) L) (N 136633382903 11 (N 136633382895 11 L L) L)) (N 136633384415 11 (N 136633384383 11 (N 136633382909 11 L L) L) (N 136633384431 11 L L))) (N 136834907639 7 (N 136633384447 26 (N 136633384445 11 (N 136633384443 11 L L) L) (N 136834907631 7 L L)) (N 136834907647 22 (N 136834907645 7 (N 136834907643 7 L L) L) (N 136885239291 3 L L)))))) (N 137168404349 1 (N 137036165115 9 (N 136901032443 3 (N 136897883643 3 (N 136897855227 3 (N 136897822207 18 (N 136897822205 3 L L) L) (N 136897855231 18 (N 136897855229 3 L L) L)) (N 136900967931 3 (N 136897883647 18 (N 136897883645 3 L L) L) (N 136901025275 3 L L))) (N 136901295869 6 (N 136901295863 6 (N 136901032447 18 (N 136901032445 3 L L) L) (N 136901295867 6 L L)) (N 137036165103 9 (N 137036165087 9 (N 136901295871 21 L L) L) (N 137036165111 9 L L)))) (N 137036168959 24 (N 137036168927 9 (N 137036168183 9 (N 137036168175 9 (N 137036168159 9 L L) L) (N 137036168189 9 (N 137036168187 9 L L) L)) (N 137036168955 9 (N 137036168951 9 (N 137036168943 9 L L) L) (N 137036168957 9 L L))) (N 137162096381 1 (N 137136930557 5 (N 137136930555 5 (N 137136930551 5 L L) L) (N 137136930559 20 L L)) (N 137168387839 16 (N 137168387837 1 (N 137168355069 1 L L) L) (N 137168404221 1 L L))))) (N 137237559293 7 (N 137169960701 1 (N 137168412413 1 (N 137168404445 1 (N 137168404413 1 (N 137168404351 16 L L) L) (N 137168404461 1 (N 137168404447 16 L L) L)) (N 137168418557 1 (N 137168416509 1 (N 137168412415 16 L L) L) (N 137168418559 16 L L))) (N 137170124669 4 (N 137169992959 16 (N 137169992957 1 (N 137169989373 1 L L) L) (N 137170124667 4 L L)) (N 137237559287 7 (N 137237559279 7 (N 137170124671 19 L L) L) (N 137237559291 7 L L)))) (N 137237561215 22 (N 137237560831 22 (N 137237560827 7 (N 137237560823 7 (N 137237560815 7 L L) L) (N 137237560829 7 L L)) (N 137237561211 7 (N 137237561207 7 (N 137237561199 7 L L) L) (N 137237561213 7 L L))) (N 137303678911 14 (N 137287942015 18 (N 137287942013 3 (N 137287942011 3 L L) L) (N 137303670655 14 L L)) (N 137303686015 14 (N 137303682943 14 (N 137303678959 14 L L) L) (N 137304473215 14 L L)))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
private theorem cert668_ok :
    checkCertTree 10 4 13 15 37 26 3 cert668K10D4 = true := by decide

private theorem witness30_ok : avoidsKAPModP 10 30 535820799 4 = true := by decide
private theorem witness30_cnt : countRange (periodicSet 30 535820799) 30 = 26 := by decide
private theorem witness30_fails_D5 : avoidsKAPModP 10 30 535820799 5 = false := by decide

/-- Exhaustive check proving NO period-15 word with `≤ 2` holes (density `≥ 13/15`) avoids 10-APs at `D = 4`! -/
def noPeriod15Realizes13_15 : Bool :=
  (List.range 15).all (fun h1 =>
    (List.range 15).all (fun h2 =>
      let m := 32767 - (1 <<< h1) - (if h1 == h2 then 0 else 1 <<< h2)
      !(avoidsKAPModP 10 15 m 4)))

private theorem k10_D4_no_period15_check : noPeriod15Realizes13_15 = true := by decide

/-- **THEOREM 4 (FIRST-REPORTED FORCED DOUBLE-PERIOD-30 REALIZATION: `β_10(4) = 13 / 15`):**
    1. Unconditional upper bound: `15 * countRange S n ≤ 13 * n + 26` for EVERY `AvoidsKAP 10 4 S`.
    2. Exact period-30 lower witness (`26/30 = 13/15`, adjacent-zero pair `holes = {9, 10, 20, 29} mod 30`,
       breaking sharply at `D = 5`).
    3. Exhaustive impossibility at period `15`: **no** period-15 word achieves density `≥ 13/15`! -/
theorem beta_10_D4_exact_13_15 :
    (∀ S, AvoidsKAP 10 4 S → ∀ n, 15 * countRange S n ≤ 13 * n + 26) ∧
    (AvoidsKAP 10 4 (periodicSet 30 535820799) ∧
      ∀ t, countRange (periodicSet 30 535820799) (30 * t) = 26 * t) ∧
    (avoidsKAPModP 10 30 535820799 5 = false ∧ noPeriod15Realizes13_15 = true) :=
  ⟨fun S hS n => certTree_sound (by decide) (by decide) (by decide) (by decide) (by decide) cert668K10D4 cert668_ok S hS n,
   ⟨avoidsKAPModP_sound (by decide) witness30_ok, countRange_periodic_block (by decide) witness30_cnt⟩,
   ⟨witness30_fails_D5, k10_D4_no_period15_check⟩⟩

/-- Exact 1,950-state 1-anchored BST certificate for `β_10(5) ≤ 6 / 7` (`max_phi = 14`, `W = 46`). -/
def cert1950K10D5 : CertTree := (N 273795710459 3 (N 2139077623 3 (N 33521403 4 (N 4177789 1 (N 130813 3 (N 16367 7 (N 2031 4 (N 253 1 (N 15 4 (N 3 2 (N 1 1 L L) (N 7 3 L L)) (N 63 6 (N 31 5 L L) (N 127 7 L L))) (N 511 9 (N 507 2 (N 255 8 L L) (N 509 2 L L)) (N 1019 3 (N 1015 3 L L) (N 1021 3 L L)))) (N 8127 6 (N 4063 5 (N 2043 4 (N 2039 4 L L) (N 2045 4 L L)) (N 4087 5 (N 4079 5 L L) (N 4091 5 L L))) (N 16255 7 (N 8175 6 (N 8159 6 L L) (N 8183 6 L L)) (N 16351 7 (N 16319 7 L L) L)))) (N 65403 2 (N 32735 8 (N 32639 8 (N 32511 8 (N 32509 1 L L) (N 32637 1 L L)) (N 32703 8 (N 32701 1 L L) (N 32733 1 L L))) (N 65275 2 (N 65021 2 (N 65019 2 L L) (N 65023 9 L L)) (N 65279 9 (N 65277 2 L L) L))) (N 130045 3 (N 65469 2 (N 65407 9 (N 65405 2 L L) (N 65467 2 L L)) (N 130039 3 (N 65471 9 L L) (N 130043 3 L L))) (N 130559 10 (N 130555 3 (N 130551 3 L L) (N 130557 3 L L)) (N 130811 3 (N 130807 3 L L) L))))) (N 523247 5 (N 261627 4 (N 260091 4 (N 130941 3 (N 130935 3 (N 130815 10 L L) (N 130939 3 L L)) (N 260079 4 (N 130943 10 L L) (N 260087 4 L L))) (N 261115 4 (N 261103 4 (N 260093 4 L L) (N 261111 4 L L)) (N 261615 4 (N 261117 4 L L) (N 261623 4 L L)))) (N 520159 5 (N 261879 4 (N 261631 11 (N 261629 4 L L) (N 261871 4 L L)) (N 261885 4 (N 261883 4 L L) (N 261887 11 L L))) (N 522223 5 (N 520183 5 (N 520175 5 L L) (N 520187 5 L L)) (N 523231 5 (N 522235 5 L L) L)))) (N 1047549 6 (N 1044447 6 (N 523759 5 (N 523259 5 (N 523255 5 L L) (N 523261 5 L L)) (N 1040319 6 (N 523771 5 L L) (N 1040367 6 L L))) (N 1046523 6 (N 1046463 6 (N 1044471 6 L L) (N 1046511 6 L L)) (N 1047543 6 (N 1047519 6 L L) L))) (N 2095039 7 (N 2088943 7 (N 2080735 7 (N 2080639 7 L L) (N 2088895 7 L L)) (N 2093023 7 (N 2092927 7 L L) (N 2093047 7 L L))) (N 4161279 8 (N 2095099 7 (N 2095087 7 L L) (N 4161277 1 L L)) (N 4161471 8 (N 4161469 1 L L) L)))))) (N 16743415 3 (N 8372091 2 (N 8322555 2 (N 4186093 1 (N 4185853 1 (N 4177885 1 (N 4177791 8 L L) (N 4177887 8 L L)) (N 4186045 1 (N 4185855 8 L L) (N 4186047 8 L L))) (N 4190173 1 (N 4190077 1 (N 4186095 8 L L) (N 4190079 8 L L)) (N 4190197 1 (N 4190175 8 L L) (N 4190199 8 L L)))) (N 8355583 9 (N 8322941 2 (N 8322559 9 (N 8322557 2 L L) (N 8322939 2 L L)) (N 8355579 2 (N 8322943 9 L L) (N 8355581 2 L L))) (N 8371707 2 (N 8355773 2 (N 8355771 2 L L) (N 8355775 9 L L)) (N 8371711 9 (N 8371709 2 L L) L)))) (N 16645111 3 (N 8380159 9 (N 8372189 2 (N 8372095 9 (N 8372093 2 L L) (N 8372187 2 L L)) (N 8380155 2 (N 8372191 9 L L) (N 8380157 2 L L))) (N 8380395 2 (N 8380349 2 (N 8380347 2 L L) (N 8380351 9 L L)) (N 8380399 9 (N 8380397 2 L L) L))) (N 16711163 3 (N 16645883 3 (N 16645117 3 (N 16645115 3 L L) (N 16645879 3 L L)) (N 16645887 10 (N 16645885 3 L L) (N 16711159 3 L L))) (N 16711547 3 (N 16711167 10 (N 16711165 3 L L) (N 16711543 3 L L)) (N 16711551 10 (N 16711549 3 L L) L))))) (N 33291775 11 (N 16760699 3 (N 16744379 3 (N 16744187 3 (N 16743421 3 (N 16743419 3 L L) (N 16744183 3 L L)) (N 16744191 10 (N 16744189 3 L L) (N 16744375 3 L L))) (N 16760315 3 (N 16744383 10 (N 16744381 3 L L) (N 16760311 3 L L)) (N 16760319 10 (N 16760317 3 L L) (N 16760695 3 L L)))) (N 33290231 4 (N 16760795 3 (N 16760703 10 (N 16760701 3 L L) (N 16760791 3 L L)) (N 16760799 10 (N 16760797 3 L L) (N 33290223 4 L L))) (N 33291767 4 (N 33290237 4 (N 33290235 4 L L) (N 33291759 4 L L)) (N 33291773 4 (N 33291771 4 L L) L)))) (N 33488375 4 (N 33423101 4 (N 33422333 4 (N 33422327 4 (N 33422319 4 L L) (N 33422331 4 L L)) (N 33423095 4 (N 33423087 4 L L) (N 33423099 4 L L))) (N 33486843 4 (N 33486831 4 (N 33423103 11 L L) (N 33486839 4 L L)) (N 33488367 4 (N 33486845 4 L L) L))) (N 33488767 11 (N 33488751 4 (N 33488381 4 (N 33488379 4 L L) (N 33488383 11 L L)) (N 33488763 4 (N 33488759 4 L L) (N 33488765 4 L L))) (N 33520637 4 (N 33520631 4 (N 33520623 4 L L) (N 33520635 4 L L)) (N 33521399 4 (N 33521391 4 L L) L))))))) (N 267907055 7 (N 133160943 6 (N 66973691 5 (N 66583549 5 (N 66580447 5 (N 33521591 4 (N 33521407 11 (N 33521405 4 L L) (N 33521583 4 L L)) (N 33521597 4 (N 33521595 4 L L) (N 33521599 11 L L))) (N 66583519 5 (N 66580471 5 (N 66580463 5 L L) (N 66580475 5 L L)) (N 66583543 5 (N 66583535 5 L L) (N 66583547 5 L L)))) (N 66846199 5 (N 66844667 5 (N 66844655 5 (N 66844639 5 L L) (N 66844663 5 L L)) (N 66846175 5 (N 66844669 5 L L) (N 66846191 5 L L))) (N 66973663 5 (N 66846205 5 (N 66846203 5 L L) (N 66846207 12 L L)) (N 66973687 5 (N 66973679 5 L L) L)))) (N 67041275 5 (N 66977527 5 (N 66976763 5 (N 66976751 5 (N 66976735 5 L L) (N 66976759 5 L L)) (N 66977503 5 (N 66976765 5 L L) (N 66977519 5 L L))) (N 67041247 5 (N 66977533 5 (N 66977531 5 L L) (N 66977535 12 L L)) (N 67041271 5 (N 67041263 5 L L) L))) (N 67043167 5 (N 67042807 5 (N 67042783 5 (N 67041277 5 L L) (N 67042799 5 L L)) (N 67042813 5 (N 67042811 5 L L) (N 67042815 12 L L))) (N 67043197 5 (N 67043191 5 (N 67043183 5 L L) (N 67043195 5 L L)) (N 133160895 6 (N 67043199 12 L L) L))))) (N 133955071 13 (N 133947359 6 (N 133689339 6 (N 133689279 6 (N 133167087 6 (N 133167039 6 L L) (N 133167099 6 L L)) (N 133689327 6 (N 133689311 6 L L) (N 133689335 6 L L))) (N 133692407 6 (N 133692383 6 (N 133692351 6 L L) (N 133692399 6 L L)) (N 133692413 6 (N 133692411 6 L L) (N 133947327 6 L L)))) (N 133953533 6 (N 133953503 6 (N 133947383 6 (N 133947375 6 L L) (N 133953471 6 L L)) (N 133953527 6 (N 133953519 6 L L) (N 133953531 6 L L))) (N 133955063 6 (N 133955039 6 (N 133955007 6 L L) (N 133955055 6 L L)) (N 133955069 6 (N 133955067 6 L L) L)))) (N 134086391 6 (N 134085615 6 (N 134082551 6 (N 134082527 6 (N 134082495 6 L L) (N 134082543 6 L L)) (N 134085567 6 (N 134082555 6 L L) (N 134085599 6 L L))) (N 134086335 6 (N 134085627 6 (N 134085623 6 L L) (N 134085629 6 L L)) (N 134086383 6 (N 134086367 6 L L) L))) (N 266334199 7 (N 266321791 7 (N 134086397 6 (N 134086395 6 L L) (N 134086399 13 L L)) (N 266334079 7 (N 266321887 7 L L) (N 266334175 7 L L))) (N 267906943 7 (N 267384767 7 (N 267378623 7 L L) (N 267894719 7 L L)) (N 267907039 7 (N 267907007 7 L L) L)))))) (N 536342511 8 (N 534757117 1 (N 268171261 7 (N 268165103 7 (N 267910135 7 (N 267907067 7 (N 267907063 7 L L) (N 267910079 7 L L)) (N 268165055 7 (N 268164991 7 L L) (N 268165087 7 L L))) (N 268171231 7 (N 268171135 7 (N 268165111 7 L L) (N 268171199 7 L L)) (N 268171255 7 (N 268171247 7 L L) (N 268171259 7 L L)))) (N 268172799 14 (N 268172783 7 (N 268172735 7 (N 268172671 7 L L) (N 268172767 7 L L)) (N 268172795 7 (N 268172791 7 L L) (N 268172797 7 L L))) (N 532643775 8 (N 532643583 8 (N 532643581 1 L L) (N 532643773 1 L L)) (N 532668351 8 (N 532668349 1 L L) L)))) (N 535789501 1 (N 534769535 8 (N 534757341 1 (N 534757247 8 (N 534757245 1 L L) (N 534757309 1 L L)) (N 534769405 1 (N 534757357 1 L L) (N 534769533 1 L L))) (N 534769653 1 (N 534769629 1 (N 534769597 1 L L) (N 534769645 1 L L)) (N 535789309 1 (N 534769657 1 L L) L))) (N 536342397 1 (N 536330173 1 (N 535814079 8 (N 535814077 1 L L) (N 535820221 1 L L)) (N 536342269 1 (N 536330175 8 L L) (N 536342271 8 L L))) (N 536342493 1 (N 536342461 1 (N 536342399 8 L L) (N 536342463 8 L L)) (N 536342509 1 (N 536342495 8 L L) L))))) (N 1071628221 2 (N 1069514495 9 (N 536345591 8 (N 536342523 8 (N 536342519 8 (N 536342517 1 L L) (N 536342521 1 L L)) (N 536345535 8 (N 536345533 1 L L) (N 536345589 1 L L))) (N 1065336317 2 (N 1065287165 2 (N 1065287163 2 L L) (N 1065287167 9 L L)) (N 1069514491 2 (N 1069514235 2 L L) (N 1069514493 2 L L)))) (N 1071578877 2 (N 1069538811 2 (N 1069514683 2 (N 1069514619 2 L L) (N 1069514715 2 L L)) (N 1069539315 2 (N 1069539259 2 L L) (N 1071578619 2 L L))) (N 1071628155 2 (N 1071627773 2 (N 1071579003 2 L L) (N 1071628029 2 L L)) (N 1071628159 9 (N 1071628157 2 L L) L)))) (N 1072691133 2 (N 1072660347 2 (N 1071640443 2 (N 1071628269 2 (N 1071628253 2 L L) (N 1071640317 2 L L)) (N 1071640569 2 (N 1071640541 2 L L) (N 1072660221 2 L L))) (N 1072684989 2 (N 1072684539 2 (N 1072660413 2 L L) (N 1072684987 2 L L)) (N 1072685043 2 (N 1072684991 9 L L) L))) (N 2139028983 3 (N 2130575101 3 (N 2130574331 3 (N 2130574327 3 L L) (N 2130574333 3 L L)) (N 2130673405 3 (N 2130672635 3 L L) (N 2139028471 3 L L))) (N 2139029239 3 (N 2139028989 3 (N 2139028987 3 L L) (N 2139028991 10 L L)) (N 2139029431 3 (N 2139029367 3 L L) L)))))))) (N 34292497343 7 (N 8573025247 5 (N 4286316015 4 (N 2145369983 10 (N 2143280635 3 (N 2143256059 3 (N 2143157239 3 (N 2139078519 3 (N 2139078141 3 L L) (N 2139078631 3 L L)) (N 2143158007 3 (N 2143157755 3 L L) (N 2143255547 3 L L))) (N 2143256319 10 (N 2143256315 3 (N 2143256311 3 L L) (N 2143256317 3 L L)) (N 2143256507 3 (N 2143256443 3 L L) (N 2143256539 3 L L)))) (N 2145369079 3 (N 2145320443 3 (N 2143281083 3 (N 2143280887 3 L L) (N 2143281139 3 L L)) (N 2145320701 3 (N 2145320695 3 L L) (N 2145320827 3 L L))) (N 2145369975 3 (N 2145369597 3 (N 2145369085 3 L L) (N 2145369853 3 L L)) (N 2145369981 3 (N 2145369979 3 L L) L)))) (N 4261346811 4 (N 2145382393 3 (N 2145370093 3 (N 2145370077 3 (N 2145370045 3 L L) (N 2145370087 3 L L)) (N 2145382267 3 (N 2145382141 3 L L) (N 2145382365 3 L L))) (N 4261148669 4 (N 4261148663 4 (N 4261148655 4 L L) (N 4261148667 4 L L)) (N 4261345271 4 (N 4261150203 4 L L) L))) (N 4278058863 4 (N 4278057979 4 (N 4278057967 4 (N 4278056943 4 L L) (N 4278057975 4 L L)) (N 4278058479 4 (N 4278057981 4 L L) (N 4278058735 4 L L))) (N 4278157263 4 (N 4278156283 4 (N 4278155247 4 L L) (N 4278157039 4 L L)) (N 4286315511 4 (N 4286314479 4 L L) L))))) (N 4290740187 4 (N 4290641391 4 (N 4286512887 4 (N 4286512631 4 (N 4286512119 4 (N 4286511095 4 L L) (N 4286512623 4 L L)) (N 4286512637 4 (N 4286512635 4 L L) (N 4286512639 11 L L))) (N 4286561775 4 (N 4286513079 4 (N 4286513015 4 L L) (N 4286561271 4 L L)) (N 4286562279 4 (N 4286562167 4 L L) (N 4290640887 4 L L)))) (N 4290739959 4 (N 4290738171 4 (N 4290641655 4 (N 4290641403 4 L L) (N 4290738159 4 L L)) (N 4290739707 4 (N 4290739195 4 L L) (N 4290739951 4 L L))) (N 4290740091 4 (N 4290739965 4 (N 4290739963 4 L L) (N 4290739967 11 L L)) (N 4290740175 4 (N 4290740155 4 L L) L)))) (N 8556115959 5 (N 8522297339 5 (N 4290764787 4 (N 4290764535 4 (N 4290764283 4 L L) (N 4290764731 4 L L)) (N 8522297327 5 (N 8522297311 5 L L) (N 8522297335 5 L L))) (N 8556113887 5 (N 8522690543 5 (N 8522300407 5 L L) (N 8522693623 5 L L)) (N 8556115951 5 (N 8556115935 5 L L) L))) (N 8556314079 5 (N 8556117471 5 (N 8556115965 5 (N 8556115963 5 L L) (N 8556116959 5 L L)) (N 8556310495 5 (N 8556117727 5 L L) (N 8556312567 5 L L))) (N 8572632031 5 (N 8572628959 5 (N 8556314527 5 L L) (N 8572631023 5 L L)) (N 8573024239 5 (N 8573022191 5 L L) L)))))) (N 17146050555 6 (N 8581529071 5 (N 8581476319 5 (N 8573122543 5 (N 8573025277 5 (N 8573025271 5 (N 8573025263 5 L L) (N 8573025275 5 L L)) (N 8573026031 5 (N 8573025775 5 L L) (N 8573026159 5 L L))) (N 8581281775 5 (N 8573124335 5 (N 8573123551 5 L L) (N 8573124559 5 L L)) (N 8581282807 5 (N 8581282783 5 L L) (N 8581283311 5 L L)))) (N 8581479933 5 (N 8581479903 5 (N 8581478391 5 (N 8581476343 5 L L) (N 8581479415 5 L L)) (N 8581479927 5 (N 8581479919 5 L L) (N 8581479931 5 L L))) (N 8581480351 5 (N 8581480183 5 (N 8581479935 12 L L) (N 8581480311 5 L L)) (N 8581528567 5 (N 8581480375 5 L L) L)))) (N 17112234943 6 (N 17112227775 6 (N 17044594671 6 (N 8581529575 5 (N 8581529463 5 L L) (N 17044594623 6 L L)) (N 17045381087 6 (N 17044600815 6 L L) (N 17045387247 6 L L))) (N 17112231927 6 (N 17112231903 6 (N 17112231871 6 L L) (N 17112231919 6 L L)) (N 17112233919 6 (N 17112231931 6 L L) L))) (N 17145264063 6 (N 17112628159 6 (N 17112620991 6 (N 17112235455 6 L L) (N 17112625135 6 L L)) (N 17145257919 6 (N 17112629055 6 L L) (N 17145262047 6 L L))) (N 17146050527 6 (N 17146048479 6 (N 17146044383 6 L L) (N 17146050495 6 L L)) (N 17146050551 6 (N 17146050543 6 L L) L))))) (N 34089189247 7 (N 17162958831 6 (N 17146249119 6 (N 17146052319 6 (N 17146051551 6 (N 17146050557 6 L L) (N 17146052063 6 L L)) (N 17146247103 6 (N 17146245087 6 L L) (N 17146248671 6 L L))) (N 17162566623 6 (N 17162565567 6 (N 17162563551 6 L L) (N 17162565615 6 L L)) (N 17162952687 6 (N 17162952639 6 L L) (N 17162956783 6 L L)))) (N 17162960623 6 (N 17162959863 6 (N 17162959839 6 (N 17162959807 6 L L) (N 17162959855 6 L L)) (N 17162959869 6 (N 17162959867 6 L L) (N 17162960367 6 L L))) (N 17163058143 6 (N 17162960751 6 (N 17162960703 6 L L) (N 17163057135 6 L L)) (N 17163059151 6 (N 17163058927 6 L L) L)))) (N 34290524095 7 (N 34224467839 7 (N 34090774495 7 (N 34089201631 7 (N 34089189343 7 L L) (N 34090762175 7 L L)) (N 34224463807 7 (N 34224455551 7 L L) (N 34224463855 7 L L))) (N 34225256319 7 (N 34225241983 7 (N 34224470911 7 L L) (N 34225250271 7 L L)) (N 34290515839 7 (N 34225258111 7 L L) L))) (N 34292101111 7 (N 34292100991 7 (N 34292088767 7 (N 34290528127 7 L L) (N 34292096959 7 L L)) (N 34292101087 7 (N 34292101055 7 L L) (N 34292101103 7 L L))) (N 34292104639 7 (N 34292103103 7 (N 34292101115 7 L L) (N 34292104127 7 L L)) (N 34292494207 7 (N 34292490175 7 L L) L))))))) (N 68652232575 8 (N 68584193917 1 (N 68181548989 1 (N 34325919741 7 (N 34325913567 7 (N 34325131231 7 (N 34325127103 7 (N 34292498239 7 L L) (N 34325131135 7 L L)) (N 34325905279 7 (N 34325133247 7 L L) (N 34325905375 7 L L))) (N 34325919711 7 (N 34325919615 7 (N 34325917663 7 L L) (N 34325919679 7 L L)) (N 34325919735 7 (N 34325919727 7 L L) (N 34325919739 7 L L)))) (N 34326118303 7 (N 34325921503 7 (N 34325921247 7 (N 34325920735 7 L L) (N 34325921407 7 L L)) (N 34326116287 7 (N 34326114271 7 L L) (N 34326117855 7 L L))) (N 68178378687 8 (N 68178378495 8 (N 68178378493 1 L L) (N 68178378685 1 L L)) (N 68178403263 8 (N 68178403261 1 L L) L)))) (N 68448941823 8 (N 68448927709 1 (N 68448927485 1 (N 68448911101 1 (N 68181548991 8 L L) (N 68448911103 8 L L)) (N 68448927615 8 (N 68448927613 1 L L) (N 68448927677 1 L L))) (N 68448935679 8 (N 68448927725 1 (N 68448927711 8 L L) (N 68448935677 1 L L)) (N 68448941821 1 (N 68448939773 1 L L) L))) (N 68450516223 8 (N 68450500543 8 (N 68450483967 8 (N 68450483965 1 L L) (N 68450500541 1 L L)) (N 68450512639 8 (N 68450512637 1 L L) (N 68450516221 1 L L))) (N 68581048191 8 (N 68581031679 8 (N 68581031677 1 L L) (N 68581048189 1 L L)) (N 68581056255 8 (N 68581056253 1 L L) L))))) (N 68651810751 8 (N 68584994685 1 (N 68584206205 1 (N 68584202173 1 (N 68584201981 1 (N 68584193919 8 L L) (N 68584201983 8 L L)) (N 68584202221 1 (N 68584202175 8 L L) (N 68584202223 8 L L))) (N 68584980349 1 (N 68584209277 1 (N 68584206207 8 L L) (N 68584209279 8 L L)) (N 68584988413 1 (N 68584980351 8 L L) (N 68584988415 8 L L)))) (N 68650262461 1 (N 68650254205 1 (N 68584996477 1 (N 68584994687 8 L L) (N 68584996479 8 L L)) (N 68650262269 1 (N 68650254207 8 L L) (N 68650262271 8 L L))) (N 68651810557 1 (N 68650266493 1 (N 68650262463 8 L L) (N 68650266495 8 L L)) (N 68651810749 1 (N 68651810559 8 L L) L)))) (N 68651839477 1 (N 68651839359 8 (N 68651835327 8 (N 68651827135 8 (N 68651827133 1 L L) (N 68651835325 1 L L)) (N 68651839231 8 (N 68651839229 1 L L) (N 68651839357 1 L L))) (N 68651839455 8 (N 68651839423 8 (N 68651839421 1 L L) (N 68651839453 1 L L)) (N 68651839471 8 (N 68651839469 1 L L) L))) (N 68651842813 1 (N 68651841469 1 (N 68651839481 1 (N 68651839479 8 L L) (N 68651839483 8 L L)) (N 68651842493 1 (N 68651841471 8 L L) (N 68651842495 8 L L))) (N 68652228541 1 (N 68651843005 1 (N 68651842815 8 L L) (N 68651843007 8 L L)) (N 68652232573 1 (N 68652228543 8 L L) L)))))) (N 137169976827 2 (N 137162096383 9 (N 136897883645 2 (N 136363048701 2 (N 68652236607 8 (N 68652235711 8 (N 68652235709 1 L L) (N 68652236605 1 L L)) (N 136356756989 2 (N 136356756987 2 L L) (N 136356756991 9 L L))) (N 136897855227 2 (N 136897822205 2 (N 136897822203 2 L L) (N 136897822207 9 L L)) (N 136897855231 9 (N 136897855229 2 L L) (N 136897883643 2 L L)))) (N 136901032445 2 (N 136900967935 9 (N 136900967931 2 (N 136897883647 9 L L) (N 136900967933 2 L L)) (N 136901025275 2 (N 136901001083 2 L L) (N 136901032443 2 L L))) (N 137162063359 9 (N 137162063355 2 (N 136901032447 9 L L) (N 137162063357 2 L L)) (N 137162096381 2 (N 137162096379 2 L L) L)))) (N 137168404413 2 (N 137168403963 2 (N 137168355069 2 (N 137162112509 2 (N 137162112507 2 L L) (N 137162112511 9 L L)) (N 137168387837 2 (N 137168387835 2 L L) (N 137168387839 9 L L))) (N 137168404347 2 (N 137168403967 9 (N 137168403965 2 L L) (N 137168404221 2 L L)) (N 137168404351 9 (N 137168404349 2 L L) L))) (N 137168416509 2 (N 137168404461 2 (N 137168404445 2 (N 137168404443 2 L L) (N 137168404447 9 L L)) (N 137168412413 2 (N 137168412411 2 L L) (N 137168412415 9 L L))) (N 137169960699 2 (N 137168418557 2 (N 137168418555 2 L L) (N 137168418559 9 L L)) (N 137169960703 9 (N 137169960701 2 L L) L))))) (N 137303678909 2 (N 137303621117 2 (N 137169992959 9 (N 137169989373 2 (N 137169976831 9 (N 137169976829 2 L L) (N 137169989371 2 L L)) (N 137169992955 2 (N 137169989375 9 L L) (N 137169992957 2 L L))) (N 137300532987 2 (N 137300508413 2 (N 137300508411 2 L L) (N 137300508415 9 L L)) (N 137300532991 9 (N 137300532989 2 L L) (N 137303621115 2 L L)))) (N 137303670655 9 (N 137303621503 9 (N 137303621499 2 (N 137303621119 9 L L) (N 137303621501 2 L L)) (N 137303670651 2 (N 137303654267 2 L L) (N 137303670653 2 L L))) (N 137303678719 9 (N 137303678715 2 (N 137303678459 2 L L) (N 137303678717 2 L L)) (N 137303678907 2 (N 137303678843 2 L L) L)))) (N 137303686013 2 (N 137303682941 2 (N 137303678957 2 (N 137303678939 2 (N 137303678911 9 L L) (N 137303678955 2 L L)) (N 137303678963 2 (N 137303678959 9 L L) (N 137303682939 2 L L))) (N 137303685629 2 (N 137303684987 2 (N 137303682943 9 L L) (N 137303685627 2 L L)) (N 137303686011 2 (N 137303685631 9 L L) L))) (N 272713513975 3 (N 137304465151 9 (N 137304465147 2 (N 137303686015 9 L L) (N 137304465149 2 L L)) (N 137304473213 2 (N 137304473211 2 L L) (N 137304473215 9 L L))) (N 272713613053 3 (N 272713513981 3 (N 272713513979 3 L L) (N 272713514749 3 L L)) (N 273795710455 3 (N 272726195965 3 L L) L))))))))) (N 17574468222843 2 (N 2190416017343 6 (N 548673617391 4 (N 274607341311 10 (N 274339953655 3 (N 274336775675 3 (N 274324192759 3 (N 273802002173 3 (N 273795710463 10 (N 273795710461 3 L L) (N 273802002167 3 L L)) (N 274324126715 3 (N 274324126711 3 L L) (N 274324126717 3 L L))) (N 274324225015 3 (N 274324192765 3 (N 274324192763 3 L L) (N 274324192767 10 L L)) (N 274324225021 3 (N 274324225019 3 L L) (N 274336775671 3 L L)))) (N 274336837115 3 (N 274336808699 3 (N 274336775679 10 (N 274336775677 3 L L) (N 274336808695 3 L L)) (N 274336808703 10 (N 274336808701 3 L L) (N 274336837111 3 L L))) (N 274339921403 3 (N 274336837119 10 (N 274336837117 3 L L) (N 274339921399 3 L L)) (N 274339921407 10 (N 274339921405 3 L L) L)))) (N 274601065979 3 (N 274601016823 3 (N 274339985911 3 (N 274339953661 3 (N 274339953659 3 L L) (N 274339978747 3 L L)) (N 274339985917 3 (N 274339985915 3 L L) (N 274339985919 10 L L))) (N 274601049085 3 (N 274601016829 3 (N 274601016827 3 L L) (N 274601016831 10 L L)) (N 274601065975 3 (N 274601049853 3 L L) L))) (N 274607243005 3 (N 274607242235 3 (N 274601065983 10 (N 274601065981 3 L L) (N 274607242231 3 L L)) (N 274607242999 3 (N 274607242237 3 L L) (N 274607243003 3 L L))) (N 274607341303 3 (N 274607308535 3 (N 274607243007 10 L L) (N 274607308541 3 L L)) (N 274607341309 3 (N 274607341307 3 L L) L))))) (N 274607372027 3 (N 274607357915 3 (N 274607357693 3 (N 274607357435 3 (N 274607356925 3 (N 274607356919 3 L L) (N 274607357431 3 L L)) (N 274607357439 10 (N 274607357437 3 L L) (N 274607357687 3 L L))) (N 274607357823 10 (N 274607357819 3 (N 274607357815 3 L L) (N 274607357821 3 L L)) (N 274607357885 3 (N 274607357879 3 L L) (N 274607357911 3 L L)))) (N 274607365887 10 (N 274607357933 3 (N 274607357919 10 (N 274607357917 3 L L) (N 274607357927 3 L L)) (N 274607365883 3 (N 274607365879 3 L L) (N 274607365885 3 L L))) (N 274607371259 3 (N 274607369981 3 (N 274607369975 3 L L) (N 274607371255 3 L L)) (N 274607372023 3 (N 274607371261 3 L L) L)))) (N 545427027963 4 (N 274608942845 3 (N 274608930295 3 (N 274607372031 10 (N 274607372029 3 L L) (N 274608914173 3 L L)) (N 274608930301 3 (N 274608930299 3 L L) (N 274608930303 10 L L))) (N 274608946431 10 (N 274608946427 3 (N 274608946423 3 L L) (N 274608946429 3 L L)) (N 545427027959 4 (N 545427027951 4 L L) L))) (N 547591420923 4 (N 545452391931 4 (N 545427029499 4 (N 545427027965 4 L L) (N 545427226107 4 L L)) (N 547591420911 4 (N 547591288829 4 L L) (N 547591420919 4 L L))) (N 547604129789 4 (N 547591534589 4 (N 547591420925 4 L L) (N 547604004335 4 L L)) (N 548648450039 4 (N 548648253423 4 L L) L)))))) (N 549217892863 11 (N 549214715375 4 (N 549202099707 4 (N 548679907323 4 (N 548673617407 11 (N 548673617403 4 (N 548673617399 4 L L) (N 548673617405 4 L L)) (N 548679907311 4 (N 548679842799 4 L L) (N 548679907319 4 L L))) (N 549202033655 4 (N 548679971823 4 (N 548679907325 4 L L) (N 549202033647 4 L L)) (N 549202033661 4 (N 549202033659 4 L L) (N 549202098171 4 L L)))) (N 549214682607 4 (N 549202131965 4 (N 549202131959 4 (N 549202131951 4 L L) (N 549202131963 4 L L)) (N 549214485999 4 (N 549214484463 4 L L) (N 549214617071 4 L L))) (N 549214682623 11 (N 549214682619 4 (N 549214682615 4 L L) (N 549214682621 4 L L)) (N 549214714863 4 (N 549214713839 4 L L) L)))) (N 549214744047 4 (N 549214715855 4 (N 549214715645 4 (N 549214715639 4 (N 549214715631 4 L L) (N 549214715643 4 L L)) (N 549214715759 4 (N 549214715647 11 L L) (N 549214715823 4 L L))) (N 549214742519 4 (N 549214739951 4 (N 549214731759 4 L L) (N 549214742511 4 L L)) (N 549214742525 4 (N 549214742523 4 L L) L))) (N 549217860603 4 (N 549214744063 11 (N 549214744059 4 (N 549214744055 4 L L) (N 549214744061 4 L L)) (N 549217860591 4 (N 549217828347 4 L L) (N 549217860599 4 L L))) (N 549217892855 4 (N 549217885691 4 (N 549217860605 4 L L) (N 549217892847 4 L L)) (N 549217892861 4 (N 549217892859 4 L L) L))))) (N 1098404196343 5 (N 1097296900079 5 (N 1095182841839 5 (N 1090854055931 5 (N 1090854055919 5 (N 1090854055903 5 L L) (N 1090854055927 5 L L)) (N 1095182577659 5 (N 1090904783863 5 L L) (N 1095182841823 5 L L))) (N 1095183069179 5 (N 1095182841851 5 (N 1095182841847 5 L L) (N 1095182841853 5 L L)) (N 1095208259579 5 (N 1095208008671 5 L L) (N 1097296506847 5 L L)))) (N 1097359814623 5 (N 1097347234807 5 (N 1097347234783 5 (N 1097347102717 5 L L) (N 1097347234799 5 L L)) (N 1097347234813 5 (N 1097347234811 5 L L) (N 1097347348477 5 L L))) (N 1097359943647 5 (N 1097359814647 5 (N 1097359814639 5 L L) (N 1097359814651 5 L L)) (N 1098404067311 5 (N 1097359943677 5 L L) L)))) (N 1098435721183 5 (N 1098429431293 5 (N 1098429431263 5 (N 1098428968927 5 (N 1098404263927 5 L L) (N 1098429427679 5 L L)) (N 1098429431287 5 (N 1098429431279 5 L L) (N 1098429431291 5 L L))) (N 1098429485039 5 (N 1098429431711 5 (N 1098429431295 12 L L) (N 1098429485023 5 L L)) (N 1098429485051 5 (N 1098429485047 5 L L) L))) (N 2181809567727 6 (N 1098435721213 5 (N 1098435721207 5 (N 1098435721199 5 L L) (N 1098435721211 5 L L)) (N 2181708111807 6 (N 1098435785711 5 L L) (N 2181708111855 6 L L))) (N 2190365683703 6 (N 2190365683679 6 (N 2190365683647 6 L L) (N 2190365683695 6 L L)) (N 2190366138359 6 (N 2190365683707 6 L L) L))))))) (N 8778878516989 1 (N 4389439258559 7 (N 2196858970047 6 (N 2194719887295 6 (N 2194694469623 6 (N 2194694205435 6 (N 2194593013695 6 (N 2190416519159 6 L L) (N 2194593800159 6 L L)) (N 2194694469599 6 (N 2194694469567 6 L L) (N 2194694469615 6 L L))) (N 2194719629247 6 (N 2194694469629 6 (N 2194694469627 6 L L) (N 2194694696955 6 L L)) (N 2194719629295 6 (N 2194719629279 6 L L) (N 2194719629303 6 L L)))) (N 2196858862527 6 (N 2196808527855 6 (N 2196808134623 6 (N 2194719887355 6 L L) (N 2196808392687 6 L L)) (N 2196858730493 6 (N 2196857937855 6 L L) (N 2196858855359 6 L L))) (N 2196858862587 6 (N 2196858862575 6 (N 2196858862559 6 L L) (N 2196858862583 6 L L)) (N 2196858863423 6 (N 2196858862589 6 L L) L)))) (N 4380731367359 7 (N 2196871442423 6 (N 2196858976253 6 (N 2196858970095 6 (N 2196858970079 6 L L) (N 2196858970103 6 L L)) (N 2196871442399 6 (N 2196871442367 6 L L) (N 2196871442415 6 L L))) (N 4363416223615 7 (N 2196871571423 6 (N 2196871442427 6 L L) (N 2196871571453 6 L L)) (N 4363619135455 7 (N 4363416223711 7 L L) L))) (N 4389388939199 7 (N 4380833038319 7 (N 4380732276719 7 (N 4380731367407 7 L L) (N 4380832034687 7 L L)) (N 4389187600319 7 (N 4389186027391 7 L L) (N 4389388939135 7 L L))) (N 4389388939259 7 (N 4389388939247 7 (N 4389388939231 7 L L) (N 4389388939255 7 L L)) (N 4389439258495 7 (N 4389389393911 7 L L) L))))) (N 8726832447229 1 (N 4393717725179 7 (N 4393715875711 7 (N 4389439774711 7 (N 4389439258607 7 (N 4389439258591 7 L L) (N 4389439774591 7 L L)) (N 4393616785375 7 (N 4393616269247 7 L L) (N 4393617055711 7 L L))) (N 4393717725119 7 (N 4393717710719 7 (N 4393717460987 7 L L) (N 4393717725055 7 L L)) (N 4393717725167 7 (N 4393717725151 7 L L) (N 4393717725175 7 L L)))) (N 4393742884735 7 (N 4393717940159 7 (N 4393717726847 7 (N 4393717725181 7 L L) (N 4393717940095 7 L L)) (N 4393717940207 7 (N 4393717940191 7 L L) (N 4393717952507 7 L L))) (N 4393742884855 7 (N 4393742884831 7 (N 4393742884799 7 L L) (N 4393742884847 7 L L)) (N 4393743142907 7 (N 4393743142847 7 L L) L)))) (N 8761664069373 1 (N 8761462734719 8 (N 8727238270909 1 (N 8726832447421 1 (N 8726832447231 8 L L) (N 8726832447423 8 L L)) (N 8761462734589 1 (N 8727238270911 8 L L) (N 8761462734717 1 L L))) (N 8761462734829 1 (N 8761462734813 1 (N 8761462734781 1 L L) (N 8761462734815 8 L L)) (N 8761464553439 8 (N 8761464553437 1 L L) L))) (N 8778777878271 8 (N 8778372054781 1 (N 8761666076637 1 (N 8761664069375 8 L L) (N 8761666076639 8 L L)) (N 8778776821741 1 (N 8778372054783 8 L L) (N 8778777878269 1 L L))) (N 8778777878511 8 (N 8778777878463 8 (N 8778777878461 1 L L) (N 8778777878509 1 L L)) (N 8778778787823 8 (N 8778778787821 1 L L) L)))))) (N 17454476541819 2 (N 8787435450363 8 (N 8787435421437 1 (N 8787232538493 1 (N 8778879549181 1 (N 8778878517181 1 (N 8778878516991 8 L L) (N 8778878517183 8 L L)) (N 8778879549421 1 (N 8778879549183 8 L L) (N 8778879549423 8 L L))) (N 8787234111421 1 (N 8787233570749 1 (N 8787232538495 8 L L) (N 8787233570751 8 L L)) (N 8787431751421 1 (N 8787234111423 8 L L) (N 8787431751423 8 L L)))) (N 8787435450333 1 (N 8787435450237 1 (N 8787435450109 1 (N 8787435421439 8 L L) (N 8787435450111 8 L L)) (N 8787435450301 1 (N 8787435450239 8 L L) (N 8787435450303 8 L L))) (N 8787435450357 1 (N 8787435450349 1 (N 8787435450335 8 L L) (N 8787435450351 8 L L)) (N 8787435450361 1 (N 8787435450359 8 L L) L)))) (N 8787485769597 1 (N 8787435880383 8 (N 8787435880191 8 (N 8787435453695 8 (N 8787435453693 1 L L) (N 8787435880189 1 L L)) (N 8787435880319 8 (N 8787435880317 1 L L) (N 8787435880381 1 L L))) (N 8787435905015 8 (N 8787435880415 8 (N 8787435880413 1 L L) (N 8787435905013 1 L L)) (N 8787485769471 8 (N 8787485769469 1 L L) L))) (N 8787486285693 1 (N 8787485769693 1 (N 8787485769661 1 (N 8787485769599 8 L L) (N 8787485769663 8 L L)) (N 8787485769709 1 (N 8787485769695 8 L L) (N 8787485769711 8 L L))) (N 17453664894459 2 (N 8787486285813 1 (N 8787486285695 8 L L) (N 8787486285815 8 L L)) (N 17453664894463 9 (N 17453664894461 2 L L) L))))) (N 17557555756925 2 (N 17523328138749 2 (N 17522925469627 2 (N 17522925469435 2 (N 17454476541823 9 (N 17454476541821 2 L L) (N 17522925469179 2 L L)) (N 17522925469439 9 (N 17522925469437 2 L L) (N 17522925469563 2 L L))) (N 17522929106875 2 (N 17522925469631 9 (N 17522925469629 2 L L) (N 17522925469659 2 L L)) (N 17522929106879 9 (N 17522929106877 2 L L) (N 17523328138747 2 L L)))) (N 17556750401277 2 (N 17523332153279 9 (N 17523332153275 2 (N 17523328138751 9 L L) (N 17523332153277 2 L L)) (N 17556744109565 2 (N 17556744109563 2 L L) (N 17556744109567 9 L L))) (N 17557555756543 9 (N 17557555756539 2 (N 17557553643483 2 L L) (N 17557555756541 2 L L)) (N 17557555756923 2 (N 17557555756797 2 L L) L)))) (N 17557757034365 2 (N 17557557575645 2 (N 17557555757021 2 (N 17557555756989 2 (N 17557555756927 9 L L) (N 17557555757019 2 L L)) (N 17557555757037 2 (N 17557555757023 9 L L) (N 17557557575643 2 L L))) (N 17557757033983 9 (N 17557757033979 2 (N 17557557575647 9 L L) (N 17557757033981 2 L L)) (N 17557757034363 2 (N 17557757034237 2 L L) L))) (N 17557759098847 9 (N 17557759098365 2 (N 17557757034429 2 (N 17557757034367 9 L L) (N 17557759098363 2 L L)) (N 17557759098843 2 (N 17557759098367 9 L L) (N 17557759098845 2 L L))) (N 17574467141499 2 (N 17574465076989 2 (N 17574465076987 2 L L) (N 17574465076991 9 L L)) (N 17574467141503 9 (N 17574467141501 2 L L) L)))))))) (N 61018566555643 4 (N 35115514068475 3 (N 34892179038143 6 (N 17574871760765 2 (N 17574870900699 2 (N 17574870900219 2 (N 17574869843949 2 (N 17574863502845 2 (N 17574863502843 2 L L) (N 17574863502847 9 L L)) (N 17574870842877 2 (N 17574870842875 2 L L) (N 17574870842879 9 L L))) (N 17574870900603 2 (N 17574870900477 2 (N 17574870900475 2 L L) (N 17574870900479 9 L L)) (N 17574870900669 2 (N 17574870900667 2 L L) (N 17574870900671 9 L L)))) (N 17574871760379 2 (N 17574870900723 2 (N 17574870900717 2 (N 17574870900715 2 L L) (N 17574870900719 9 L L)) (N 17574870907389 2 (N 17574870907387 2 L L) (N 17574870907391 9 L L))) (N 17574871760637 2 (N 17574871760383 9 (N 17574871760381 2 L L) (N 17574871760635 2 L L)) (N 17574871760763 2 (N 17574871760639 9 L L) L)))) (N 17574971539391 9 (N 17574971538939 2 (N 17574871760831 9 (N 17574871760827 2 (N 17574871760767 9 L L) (N 17574871760829 2 L L)) (N 17574871810029 2 (N 17574871810027 2 L L) (N 17574871810031 9 L L))) (N 17574971539323 2 (N 17574971539197 2 (N 17574971539195 2 L L) (N 17574971539199 9 L L)) (N 17574971539389 2 (N 17574971539387 2 L L) L))) (N 32968033689535 6 (N 17574972571391 9 (N 17574972571387 2 (N 17574971539419 2 L L) (N 17574972571389 2 L L)) (N 17574972571629 2 (N 17574972571627 2 L L) (N 17574972571631 9 L L))) (N 34076202889199 6 (N 34076202889151 6 (N 32968033689583 6 L L) (N 34076202889183 6 L L)) (N 34076202889211 6 (N 34076202889207 6 L L) L))))) (N 35046664306551 3 (N 34908953083639 3 (N 34907329788919 6 (N 34907329787887 6 (N 34907329781743 6 (N 34907329781695 6 L L) (N 34907329785839 6 L L)) (N 34907329788895 6 (N 34907329788863 6 L L) (N 34907329788911 6 L L))) (N 34907329789679 6 (N 34907329788925 6 (N 34907329788923 6 L L) (N 34907329789423 6 L L)) (N 34907329789759 6 (N 34907329789693 6 L L) (N 34907329789807 6 L L)))) (N 35045850938879 10 (N 35045850938359 3 (N 34908953083645 3 (N 34908953083643 3 L L) (N 34908953083647 10 L L)) (N 35045850938875 3 (N 35045850938871 3 L L) (N 35045850938877 3 L L))) (N 35046656277495 3 (N 35045850939255 3 (N 35045850939127 3 L L) (N 35045850939319 3 L L)) (N 35046656277501 3 (N 35046656277499 3 L L) L)))) (N 35115111513853 3 (N 35115107286967 3 (N 35113488219127 3 (N 35046664306557 3 (N 35046664306555 3 L L) (N 35046664306559 10 L L)) (N 35113488219133 3 (N 35113488219131 3 L L) (N 35113500802555 3 L L))) (N 35115111513595 3 (N 35115111513083 3 (N 35115111513079 3 L L) (N 35115111513085 3 L L)) (N 35115111513851 3 (N 35115111513847 3 L L) L))) (N 35115115151287 3 (N 35115111514043 3 (N 35115111513979 3 (N 35115111513855 10 L L) (N 35115111514039 3 L L)) (N 35115111514047 10 (N 35115111514045 3 L L) (N 35115111514075 3 L L))) (N 35115514067959 3 (N 35115115151293 3 (N 35115115151291 3 L L) (N 35115115151295 10 L L)) (N 35115514067965 3 (N 35115514067963 3 L L) L)))))) (N 35149743521655 3 (N 35149741800957 3 (N 35148930153983 10 (N 35115518196733 3 (N 35115514068735 10 (N 35115514068731 3 (N 35115514068727 3 L L) (N 35115514068733 3 L L)) (N 35115518196727 3 (N 35115514068859 3 L L) (N 35115518196731 3 L L))) (N 35115518197695 10 (N 35115518197691 3 (N 35115518197687 3 L L) (N 35115518197693 3 L L)) (N 35148930153979 3 (N 35148930153975 3 L L) (N 35148930153981 3 L L)))) (N 35149741685751 3 (N 35149727005687 3 (N 35148936445687 3 (N 35148934282999 3 L L) (N 35148936445693 3 L L)) (N 35149727005693 3 (N 35149727005691 3 L L) (N 35149739687899 3 L L))) (N 35149741800445 3 (N 35149741685757 3 (N 35149741685755 3 L L) (N 35149741800439 3 L L)) (N 35149741800955 3 (N 35149741800951 3 L L) L)))) (N 35149741801453 3 (N 35149741801399 3 (N 35149741801335 3 (N 35149741801207 3 (N 35149741800959 10 L L) (N 35149741801213 3 L L)) (N 35149741801341 3 (N 35149741801339 3 L L) (N 35149741801343 10 L L))) (N 35149741801437 3 (N 35149741801431 3 (N 35149741801405 3 L L) (N 35149741801435 3 L L)) (N 35149741801447 3 (N 35149741801439 10 L L) L))) (N 35149743521275 3 (N 35149743520759 3 (N 35149741814779 3 (N 35149741814775 3 L L) (N 35149741814781 3 L L)) (N 35149743520765 3 (N 35149743520763 3 L L) (N 35149743521271 3 L L))) (N 35149743521531 3 (N 35149743521279 10 (N 35149743521277 3 L L) (N 35149743521527 3 L L)) (N 35149743521535 10 (N 35149743521533 3 L L) L))))) (N 51668388933615 5 (N 35149943078775 3 (N 35149943077879 3 (N 35149743620055 3 (N 35149743521661 3 (N 35149743521659 3 L L) (N 35149743521663 10 L L)) (N 35149743620061 3 (N 35149743620059 3 L L) (N 35149743620063 10 L L))) (N 35149943078397 3 (N 35149943078391 3 (N 35149943077885 3 L L) (N 35149943078395 3 L L)) (N 35149943078647 3 (N 35149943078399 10 L L) (N 35149943078653 3 L L)))) (N 35149945142781 3 (N 35149943078839 3 (N 35149943078781 3 (N 35149943078779 3 L L) (N 35149943078783 10 L L)) (N 35149945142775 3 (N 35149943078845 3 L L) (N 35149945142779 3 L L))) (N 35149945143261 3 (N 35149945143255 3 (N 35149945142783 10 L L) (N 35149945143259 3 L L)) (N 51668388933599 5 (N 35149945143263 10 L L) L)))) (N 52638036983287 5 (N 52630461607903 5 (N 52222473533423 5 (N 51668388933627 5 (N 51668388933623 5 L L) (N 52222473533407 5 L L)) (N 52222473533435 5 (N 52222473533431 5 L L) (N 52222473533437 5 L L))) (N 52638036982775 5 (N 52638036979703 5 (N 52638036979679 5 L L) (N 52638036981751 5 L L)) (N 52638036983279 5 (N 52638036983263 5 L L) L))) (N 52741927845371 2 (N 52638036983543 5 (N 52638036983293 5 (N 52638036983291 5 L L) (N 52638036983295 12 L L)) (N 52638036983711 5 (N 52638036983671 5 L L) (N 52638036983735 5 L L))) (N 52741927845851 2 (N 52741927845757 2 (N 52741927845755 2 L L) (N 52741927845759 9 L L)) (N 61018566555639 4 (N 61018566555631 4 L L) L))))))) (N 69260574977983 8 (N 65936067379163 3 (N 61555336011711 8 (N 61503390580471 4 (N 61503390578683 4 (N 61295608855547 4 (N 61295608855535 4 (N 61018566555645 4 L L) (N 61295608855543 4 L L)) (N 61499602892783 4 (N 61295608855549 4 L L) (N 61503390578671 4 L L))) (N 61503390579709 4 (N 61503390579703 4 (N 61503390579695 4 L L) (N 61503390579707 4 L L)) (N 61503390580219 4 (N 61503390580207 4 L L) (N 61503390580463 4 L L)))) (N 61503390580667 4 (N 61503390580591 4 (N 61503390580477 4 (N 61503390580475 4 L L) (N 61503390580479 11 L L)) (N 61503390580655 4 (N 61503390580603 4 L L) (N 61503390580663 4 L L))) (N 61503390580699 4 (N 61503390580671 11 (N 61503390580669 4 L L) (N 61503390580687 4 L L)) (N 61555336011709 1 (N 61555336011517 1 L L) L)))) (N 65936067378167 3 (N 65832176516607 10 (N 65693655366653 3 (N 65693655366647 3 (N 61555336011757 1 L L) (N 65693655366651 3 L L)) (N 65832176516603 3 (N 65832176516599 3 L L) (N 65832176516605 3 L L))) (N 65936067263485 3 (N 65936067263479 3 (N 65934173535223 3 L L) (N 65936067263483 3 L L)) (N 65936067362555 3 (N 65936067264251 3 L L) L))) (N 65936067379063 3 (N 65936067378685 3 (N 65936067378679 3 (N 65936067378173 3 L L) (N 65936067378683 3 L L)) (N 65936067378935 3 (N 65936067378687 10 L L) (N 65936067378941 3 L L))) (N 65936067379127 3 (N 65936067379069 3 (N 65936067379067 3 L L) (N 65936067379071 10 L L)) (N 65936067379159 3 (N 65936067379133 3 L L) L))))) (N 68152405778367 9 (N 68100460347133 2 (N 65936067392507 3 (N 65936067379181 3 (N 65936067379167 10 (N 65936067379165 3 L L) (N 65936067379175 3 L L)) (N 65936067391451 3 (N 65936067387131 3 L L) (N 65936067392503 3 L L))) (N 68031199772155 2 (N 65936067393275 3 (N 65936067392509 3 L L) (N 65962040094687 7 L L)) (N 68031199772159 9 (N 68031199772157 2 L L) (N 68100460347131 2 L L)))) (N 68152405777915 2 (N 68152405720573 2 (N 68151458856443 2 (N 68100460347135 9 L L) (N 68152405720571 2 L L)) (N 68152405720957 2 (N 68152405720575 9 L L) (N 68152405770109 2 L L))) (N 68152405778299 2 (N 68152405778173 2 (N 68152405778171 2 L L) (N 68152405778175 9 L L)) (N 68152405778365 2 (N 68152405778363 2 L L) L)))) (N 68165392136183 6 (N 68152405785083 2 (N 68152405778415 9 (N 68152405778411 2 (N 68152405778395 2 L L) (N 68152405778413 2 L L)) (N 68152405782397 2 (N 68152405778419 2 L L) (N 68152405784557 2 L L))) (N 68165392136127 6 (N 68152405785087 9 (N 68152405785085 2 L L) (N 68152405785469 2 L L)) (N 68165392136175 6 (N 68165392136159 6 L L) L))) (N 69260574949117 1 (N 69199971974911 8 (N 68165392136189 6 (N 68165392136187 6 L L) (N 69199971974909 1 L L)) (N 69234602262399 8 (N 69234602262397 1 L L) (N 69260101517053 1 L L))) (N 69260574977917 1 (N 69260574977789 1 (N 69260574949119 8 L L) (N 69260574977791 8 L L)) (N 69260574977981 1 (N 69260574977919 8 L L) L)))))) (N 70230214573935 4 (N 69814659579359 7 (N 69784358076287 7 (N 69260574978043 8 (N 69260574978031 8 (N 69260574978015 8 (N 69260574978013 1 L L) (N 69260574978029 1 L L)) (N 69260574978039 8 (N 69260574978037 1 L L) (N 69260574978041 1 L L))) (N 69267068156911 5 (N 69260574981375 8 (N 69260574981373 1 L L) (N 69267068156895 5 L L)) (N 69267068156923 5 (N 69267068156919 5 L L) (N 69267068156925 5 L L)))) (N 69814659577791 7 (N 69814659563487 7 (N 69814422847455 7 (N 69801673220031 7 L L) (N 69814659563391 7 L L)) (N 69814659575775 7 (N 69814659571679 7 L L) (N 69814659577727 7 L L))) (N 69814659577851 7 (N 69814659577839 7 (N 69814659577823 7 L L) (N 69814659577847 7 L L)) (N 69814659578847 7 (N 69814659577853 7 L L) L)))) (N 70091701877743 6 (N 69817906167295 11 (N 69817906167279 4 (N 69814659579519 7 (N 69814659579387 7 L L) (N 69814659579615 7 L L)) (N 69817906167291 4 (N 69817906167287 4 L L) (N 69817906167293 4 L L))) (N 70091684970207 5 (N 70091583512511 6 (N 70085208698847 6 L L) (N 70091583512559 6 L L)) (N 70091701877727 6 (N 70091701877695 6 L L) L))) (N 70226976438267 5 (N 70093312097277 5 (N 70091701877755 6 (N 70091701877751 6 L L) (N 70091701877757 6 L L)) (N 70226976438255 5 (N 70226976438239 5 L L) (N 70226976438263 5 L L))) (N 70230163845103 5 (N 70227001605111 4 (N 70226976438269 5 L L) (N 70230163845087 5 L L)) (N 70230163845115 5 (N 70230163845111 5 L L) L))))) (N 70299483601915 4 (N 70231028135903 5 (N 70230223027707 5 (N 70230223027191 5 (N 70230223024119 5 (N 70230223024095 5 L L) (N 70230223026167 5 L L)) (N 70230223027695 5 (N 70230223027679 5 L L) (N 70230223027703 5 L L))) (N 70230223028087 5 (N 70230223027711 12 (N 70230223027709 5 L L) (N 70230223027959 5 L L)) (N 70230223028151 5 (N 70230223028127 5 L L) L))) (N 70299454011383 4 (N 70297860307959 4 (N 70231036393439 5 (N 70231028136951 4 L L) (N 70297860307951 4 L L)) (N 70297860307965 4 (N 70297860307963 4 L L) (N 70299454011375 4 L L))) (N 70299483600891 4 (N 70299454011389 4 (N 70299454011387 4 L L) (N 70299483600879 4 L L)) (N 70299483601911 4 (N 70299483601903 4 L L) L)))) (N 70299483602879 11 (N 70299483602687 11 (N 70299483602671 4 (N 70299483602415 4 (N 70299483601917 4 L L) (N 70299483602427 4 L L)) (N 70299483602683 4 (N 70299483602679 4 L L) (N 70299483602685 4 L L))) (N 70299483602871 4 (N 70299483602811 4 (N 70299483602799 4 L L) (N 70299483602863 4 L L)) (N 70299483602877 4 (N 70299483602875 4 L L) L))) (N 70299886156791 4 (N 70299487042551 4 (N 70299483602907 4 (N 70299483602895 4 L L) (N 70299487042543 4 L L)) (N 70299487042557 4 (N 70299487042555 4 L L) (N 70299886156783 4 L L))) (N 70299890285559 4 (N 70299886156797 4 (N 70299886156795 4 L L) (N 70299890285551 4 L L)) (N 70299890285565 4 (N 70299890285563 4 L L) L))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem cert1950_ok :
    checkCertTree 10 5 6 7 46 14 3 cert1950K10D5 = true := by decide

/-- **THEOREM 5 (EXACT `k = 10, D = 5..6` PRIME-7 PLATEAU: `β_10(5) = β_10(6) = 6 / 7`):**
    Completes the entire continuous 6-cutoff composite ladder `β_10(1..6) = (9/10, 8/9, 20/23, 13/15, 6/7, 6/7)`! -/
theorem beta_10_D5_D6_exact_6_7 :
    (∀ S, AvoidsKAP 10 5 S → ∀ n, 7 * countRange S n ≤ 6 * n + 14) ∧
    (∀ S, AvoidsKAP 10 6 S → ∀ n, 7 * countRange S n ≤ 6 * n + 14) ∧
    (AvoidsKAP 10 6 (modNonzero 7) ∧ ∀ t, countRange (modNonzero 7) (7 * t) = 6 * t) :=
  ⟨fun S hS n => certTree_sound (by decide) (by decide) (by decide) (by decide) (by decide) cert1950K10D5 cert1950_ok S hS n,
   fun S hS n => certTree_sound (by decide) (by decide) (by decide) (by decide) (by decide) cert1950K10D5 cert1950_ok S (avoidsKAP_mono_D (by decide) hS) n,
   modNonzero_avoidsKAP (by decide) (by decide) (fun d hd1 hd2 hdvd => by
     rcases hdvd with ⟨q, hq⟩
     have : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
     rcases this with rfl | rfl | rfl | rfl | rfl <;> omega),
   modNonzero_countRange_block (by decide)⟩

/-! ## Section 7. Live Negative Tamper Controls -/

theorem tamper_k10_D3_tighter_rejected :
    checkCertTree 10 3 19 22 28 38 3 cert481K10D3 = false := by decide

theorem tamper_k10_D4_tighter_rejected :
    checkCertTree 10 4 6 7 37 26 3 cert668K10D4 = false := by decide

end CutoffUniversalCompositeLaws
