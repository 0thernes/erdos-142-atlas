/-
Copyright (c) 2026 Alexander Stephen Donahue (Independent Researcher, 0thernes).
Licensed under Apache-2.0.

COMPLETE THEOREM 5.17 & ERRATUM E21 PACKAGING (SATURATION NUMBERS s_3(N) AND s_4(N)):
Zero-Mathlib Lean 4.35.0 kernel proof (standard axioms `[propext, Classical.choice, Quot.sound]`)
defining the exact saturation numbers `sat3 N = s_3(N)` and `sat4 N = s_4(N)` (minimum size of
an inclusion-maximal k-AP-free subset of `[0, N)`) and proving:
  1. Attainment and extremal characterization (`sat3_attained`, `sat3_le_of_maximal`,
     `le_sat3_of_all_maximal`, and the matching `sat4` lemmas for all `N : Nat`).
  2. Exact universal quadratic sandwich for all `N ≥ 1`:
       `2 * N ≤ 2 * sat3 N + 3 * sat3 N * (sat3 N - 1)`,
       `2 * N ≤ 3 * (sat3 N) ^ 2`  (so `s_3(N) ≥ √(2N/3)` for EVERY `N ≥ 1`),
       `(sat3 N) ^ 2 ≤ 4 * N`      (so `s_3(N) ≤ 2√N` for EVERY `N ≥ 1` — Erratum E21),
     and along powers of four: `sat3 (4 ^ t) ≤ 2 ^ t`.
  3. Exact rational ε–N asymptotic packaging:
       for every rational `p / q < √(2/3)` (`q > 0 ∧ 3*p^2 < 2*q^2`),
       `∀ N ≥ 1, p^2 * N < q^2 * (sat3 N)^2`,
     together with `∀ N ≥ 1, (sat3 N)^2 ≤ 4 * N`.
  4. Exact `k = 4` saturation bounds:
       `∀ N, N ≤ (sat4 N) ^ 2` (in particular `5 ^ t ≤ (sat4 (5 ^ t)) ^ 2`) and
       `∀ t, sat4 (5 ^ t) ≤ 3 ^ t`.
  5. Master theorem `thm_5_17` and `erratum_E21_constant_two`.
-/

import Neon4Erdos142.Core
import Neon4Erdos142.Saturation
import Neon4Erdos142.Base4Saturation
import Neon4Erdos142.Base5Saturation4

namespace Neon4Erdos142

/-! ### 1. Core bounded-minimum helper and cardinality bound -/

private theorem nodup_sub_len_le :
    ∀ (L B : List Nat), L.Nodup → (∀ x, x ∈ L → x ∈ B) → L.length ≤ B.length := by
  intro L
  induction L with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a xs ih =>
    intro B hnod hsub
    rw [List.nodup_cons] at hnod
    have haB : a ∈ B := hsub a List.mem_cons_self
    have hsub' : ∀ x, x ∈ xs → x ∈ B.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => hnod.1 (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hlen := ih (B.erase a) hnod.2 hsub'
    have her := List.length_erase_of_mem haB
    have hpos : 0 < B.length := List.length_pos_of_mem haB
    simp only [List.length_cons]
    omega

private theorem validSubset_length_le {k N : Nat} {A : List Nat}
    (h : ValidSubset k N A) : A.length ≤ N := by
  have hlen := nodup_sub_len_le A (List.range N) h.1
    (fun x hx => List.mem_range.mpr (h.2.1 x hx))
  simpa [List.length_range] using hlen

/-- Least `m ≥ cur` satisfying `P` within `[cur, cur + fuel)`. -/
private noncomputable def leastFrom (P : Nat → Prop) : Nat → Nat → Nat
  | cur, 0 => cur
  | cur, fuel + 1 =>
    @ite Nat (P cur) (Classical.propDecidable _) cur (leastFrom P (cur + 1) fuel)

private theorem leastFrom_spec (P : Nat → Prop) :
    ∀ fuel cur, (∃ m, cur ≤ m ∧ m < cur + fuel ∧ P m) →
      P (leastFrom P cur fuel) ∧
      (∀ m, cur ≤ m → P m → leastFrom P cur fuel ≤ m) := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur ⟨m, hlo, hhi, _⟩
    omega
  | succ k ih =>
    intro cur ⟨m, hlo, hhi, hm⟩
    unfold leastFrom
    split
    · rename_i hPc
      exact ⟨hPc, fun n hn _ => hn⟩
    · rename_i hnotP
      have hm_gt : cur + 1 ≤ m := by
        by_cases heq : m = cur
        · subst heq; exact False.elim (hnotP hm)
        · omega
      obtain ⟨hspec, hmin⟩ := ih (cur + 1) ⟨m, hm_gt, by omega, hm⟩
      refine ⟨hspec, fun n hn hPn => ?_⟩
      by_cases heq : n = cur
      · subst heq; exact False.elim (hnotP hPn)
      · exact hmin n (by omega) hPn

/-! ### 2. Existence of inclusion-maximal 3-AP-free and 4-AP-free subsets for every `N` -/

theorem exists_maximal3 (N : Nat) :
    ∃ m : Nat, m < N + 1 ∧ ∃ A : List Nat, IsMaximal3APFree N A ∧ A.length = m := by
  cases N with
  | zero =>
    refine ⟨0, by omega, [], ⟨⟨by simp, by simp, ?_⟩, ?_⟩, rfl⟩
    · intro ⟨a, d, _, hprog⟩
      exact List.not_mem_nil (hprog 0 (by decide))
    · intro x hx
      omega
  | succ n =>
    obtain ⟨⟨A, hmax, _⟩, _⟩ := opposite_erdos_142_theta_sqrt_all_N (n + 1) (by omega)
    have hle := validSubset_length_le hmax.1
    exact ⟨A.length, by omega, A, hmax, rfl⟩

/-- Constructive greedy extension: every valid 4-AP-free subset of `[0, N)` extends to an
    inclusion-maximal 4-AP-free subset of `[0, N)`. -/
private theorem extend_to_maximal4 (N : Nat) :
    ∀ fuel (A : List Nat), ValidSubset 4 N A → N - A.length ≤ fuel →
      ∃ M : List Nat, IsMaximal4APFree N M := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro A hval hfuel
    have hle := validSubset_length_le hval
    have hfull : A.length = N := by omega
    refine ⟨A, hval, ?_⟩
    intro x hx hxnot
    exfalso
    have hnod : (x :: A).Nodup := List.nodup_cons.mpr ⟨hxnot, hval.1⟩
    have hbound : ∀ y, y ∈ x :: A → y ∈ List.range N := by
      intro y hy
      rw [List.mem_range]
      cases List.mem_cons.mp hy with
      | inl heq => subst heq; exact hx
      | inr hmem => exact hval.2.1 y hmem
    have hlt := nodup_sub_len_le (x :: A) (List.range N) hnod hbound
    simp only [List.length_cons, List.length_range] at hlt
    omega
  | succ k ih =>
    intro A hval hfuel
    by_cases hmax : ∀ x : Nat, x < N → x ∉ A → HasAP (listMem (x :: A)) 4
    · exact ⟨A, hval, hmax⟩
    · have hex : ∃ x : Nat, x < N ∧ x ∉ A ∧ ¬ HasAP (listMem (x :: A)) 4 := by
        apply Classical.byContradiction
        intro hno
        apply hmax
        intro x hx hxnot
        apply Classical.byContradiction
        intro hnotap
        exact hno ⟨x, hx, hxnot, hnotap⟩
      obtain ⟨x, hx, hxnot, hfree⟩ := hex
      have hval' : ValidSubset 4 N (x :: A) := by
        refine ⟨List.nodup_cons.mpr ⟨hxnot, hval.1⟩, ?_, hfree⟩
        intro y hy
        cases List.mem_cons.mp hy with
        | inl h => subst h; exact hx
        | inr h => exact hval.2.1 y h
      have hlen_le := validSubset_length_le hval'
      simp only [List.length_cons] at hlen_le
      exact ih (x :: A) hval' (by simp only [List.length_cons]; omega)

theorem exists_maximal4 (N : Nat) :
    ∃ m : Nat, m < N + 1 ∧ ∃ A : List Nat, IsMaximal4APFree N A ∧ A.length = m := by
  have hnil : ValidSubset 4 N [] := by
    refine ⟨by simp, by simp, ?_⟩
    intro ⟨a, d, _, hprog⟩
    exact List.not_mem_nil (hprog 0 (by decide))
  obtain ⟨M, hmax⟩ := extend_to_maximal4 N N [] hnil (by simp)
  have hle := validSubset_length_le hmax.1
  exact ⟨M.length, by omega, M, hmax, rfl⟩

/-! ### 3. Canonical saturation numbers `sat3` (`s_3(N)`) and `sat4` (`s_4(N)`) -/

/-- Exact 3-AP saturation number `s_3(N)`: the minimum size of an inclusion-maximal
    3-AP-free subset of `[0, N)`. -/
noncomputable def sat3 (N : Nat) : Nat :=
  leastFrom (fun m => ∃ A : List Nat, IsMaximal3APFree N A ∧ A.length = m) 0 (N + 1)

/-- Exact 4-AP saturation number `s_4(N)`: the minimum size of an inclusion-maximal
    4-AP-free subset of `[0, N)`. -/
noncomputable def sat4 (N : Nat) : Nat :=
  leastFrom (fun m => ∃ A : List Nat, IsMaximal4APFree N A ∧ A.length = m) 0 (N + 1)

private theorem sat3_pair (N : Nat) :
    (∃ A : List Nat, IsMaximal3APFree N A ∧ A.length = sat3 N) ∧
    (∀ m, (∃ A : List Nat, IsMaximal3APFree N A ∧ A.length = m) → sat3 N ≤ m) := by
  obtain ⟨m, hlt, hm⟩ := exists_maximal3 N
  have h := leastFrom_spec (fun m => ∃ A : List Nat, IsMaximal3APFree N A ∧ A.length = m)
    (N + 1) 0 ⟨m, Nat.zero_le m, by omega, hm⟩
  exact ⟨h.1, fun n hn => h.2 n (Nat.zero_le n) hn⟩

theorem sat3_attained (N : Nat) :
    ∃ A : List Nat, IsMaximal3APFree N A ∧ A.length = sat3 N :=
  (sat3_pair N).1

theorem sat3_le_of_maximal {N : Nat} {A : List Nat} (h : IsMaximal3APFree N A) :
    sat3 N ≤ A.length :=
  (sat3_pair N).2 A.length ⟨A, h, rfl⟩

theorem le_sat3_of_all_maximal {N b : Nat}
    (h : ∀ A : List Nat, IsMaximal3APFree N A → b ≤ A.length) : b ≤ sat3 N := by
  obtain ⟨A, hmax, hlen⟩ := sat3_attained N
  exact hlen ▸ h A hmax

private theorem sat4_pair (N : Nat) :
    (∃ A : List Nat, IsMaximal4APFree N A ∧ A.length = sat4 N) ∧
    (∀ m, (∃ A : List Nat, IsMaximal4APFree N A ∧ A.length = m) → sat4 N ≤ m) := by
  obtain ⟨m, hlt, hm⟩ := exists_maximal4 N
  have h := leastFrom_spec (fun m => ∃ A : List Nat, IsMaximal4APFree N A ∧ A.length = m)
    (N + 1) 0 ⟨m, Nat.zero_le m, by omega, hm⟩
  exact ⟨h.1, fun n hn => h.2 n (Nat.zero_le n) hn⟩

theorem sat4_attained (N : Nat) :
    ∃ A : List Nat, IsMaximal4APFree N A ∧ A.length = sat4 N :=
  (sat4_pair N).1

theorem sat4_le_of_maximal {N : Nat} {A : List Nat} (h : IsMaximal4APFree N A) :
    sat4 N ≤ A.length :=
  (sat4_pair N).2 A.length ⟨A, h, rfl⟩

theorem le_sat4_of_all_maximal {N b : Nat}
    (h : ∀ A : List Nat, IsMaximal4APFree N A → b ≤ A.length) : b ≤ sat4 N := by
  obtain ⟨A, hmax, hlen⟩ := sat4_attained N
  exact hlen ▸ h A hmax

/-! ### 4. Universal bounds, asymptotic packaging, Theorem 5.17, and Erratum E21 -/

theorem sat3_exact_quadratic_lower (N : Nat) :
    2 * N ≤ 2 * sat3 N + 3 * sat3 N * (sat3 N - 1) := by
  obtain ⟨A, hmax, hlen⟩ := sat3_attained N
  have hq := saturation_quadratic_bound hmax
  rw [hlen] at hq
  exact hq

/-- Sharp universal quadratic lower bound `2 * N ≤ 3 * s_3(N)^2` (so `s_3(N) ≥ √(2N/3)`
    for EVERY `N : Nat` with zero asymptotic error term). -/
theorem sat3_sq_lower (N : Nat) : 2 * N ≤ 3 * (sat3 N * sat3 N) := by
  have hq := sat3_exact_quadratic_lower N
  cases hs : sat3 N with
  | zero =>
    rw [hs] at hq
    omega
  | succ m =>
    rw [hs] at hq
    have hmul : 3 * (m + 1) * ((m + 1) - 1) = 3 * (m + 1) * m := by simp
    rw [hmul] at hq
    have hexp : 3 * ((m + 1) * (m + 1)) = 3 * (m + 1) * m + 3 * (m + 1) := by
      rw [Nat.mul_succ, Nat.mul_add, Nat.mul_assoc]
    omega

/-- Sharp universal upper bound `s_3(N)^2 ≤ 4 * N` (`s_3(N) ≤ 2 √N` for EVERY `N ≥ 1`),
    formally closing Erratum E21 (the constant is 2, not 4). -/
theorem sat3_sq_upper (N : Nat) (hN : 1 ≤ N) : sat3 N * sat3 N ≤ 4 * N := by
  obtain ⟨⟨A, hmax, hsq⟩, _⟩ := opposite_erdos_142_theta_sqrt_all_N N hN
  have hle : sat3 N ≤ A.length := sat3_le_of_maximal hmax
  exact Nat.le_trans (Nat.mul_le_mul hle hle) hsq

/-- Exact power-of-four upper bound `s_3(4^t) ≤ 2^t`. -/
theorem sat3_pow4_upper (t : Nat) : sat3 (4 ^ t) ≤ 2 ^ t := by
  obtain ⟨⟨A, hmax, hlen⟩, _⟩ := opposite_erdos_142_pow4_exact t
  exact hlen ▸ sat3_le_of_maximal hmax

/-- Exact rational ε–N asymptotic packaging for `s_3(N) = Θ(√N)`:
    1. For EVERY rational `p / q < √(2/3)` (`q > 0` and `3 * p^2 < 2 * q^2`),
       `p^2 * N < q^2 * s_3(N)^2` for all `N ≥ 1` (hence `liminf s_3(N)/√N ≥ √(2/3)`).
    2. For EVERY `N ≥ 1`, `s_3(N)^2 ≤ 4 * N` (hence `limsup s_3(N)/√N ≤ 2`). -/
theorem sat3_theta_sqrt_asymptotic :
    (∀ p q : Nat, 0 < q → 3 * (p * p) < 2 * (q * q) →
      ∀ N : Nat, 1 ≤ N → p * p * N < q * q * (sat3 N * sat3 N)) ∧
    (∀ N : Nat, 1 ≤ N → sat3 N * sat3 N ≤ 4 * N) := by
  refine ⟨?_, sat3_sq_upper⟩
  intro p q _ hpq N hN
  have hlow := sat3_sq_lower N
  have h1 : 3 * (p * p * N) < 2 * (q * q) * N := by
    have hmul : (3 * (p * p)) * N < (2 * (q * q)) * N := Nat.mul_lt_mul_of_pos_right hpq hN
    simpa [Nat.mul_assoc] using hmul
  have h2 : 2 * (q * q) * N ≤ q * q * (3 * (sat3 N * sat3 N)) := by
    have hmul : q * q * (2 * N) ≤ q * q * (3 * (sat3 N * sat3 N)) := Nat.mul_le_mul_left _ hlow
    have hcomm : 2 * (q * q) * N = q * q * (2 * N) := by ac_rfl
    simpa [hcomm] using hmul
  have h3 : q * q * (3 * (sat3 N * sat3 N)) = 3 * (q * q * (sat3 N * sat3 N)) := by ac_rfl
  omega

/-- Erratum E21 kernel theorem: `s_3(N) ≤ 2 √N` (`s_3(N)^2 ≤ 4N`) for every `N ≥ 1`,
    strictly sharpening the earlier `4 √N` (`16N`) prose statement. -/
theorem erratum_E21_constant_two (N : Nat) (hN : 1 ≤ N) :
    sat3 N * sat3 N ≤ 4 * N ∧ 4 * N < 16 * N :=
  ⟨sat3_sq_upper N hN, by omega⟩

/-- Universal sharp `k = 4` quadratic lower bound `N ≤ s_4(N)^2` (`√N ≤ s_4(N)`). -/
theorem sat4_sq_lower (N : Nat) : N ≤ sat4 N * sat4 N := by
  obtain ⟨A, hmax, hlen⟩ := sat4_attained N
  have hq := saturation4_quadratic_lower_bound hmax
  rw [hlen] at hq
  exact hq

/-- Infinite base-5 upper bound `s_4(5^t) ≤ 3^t`. -/
theorem sat4_pow5_upper (t : Nat) : sat4 (5 ^ t) ≤ 3 ^ t := by
  obtain ⟨⟨A, hmax, hlen⟩, _⟩ := opposite_erdos_142_k4_pow5_sandwich t
  exact hlen ▸ sat4_le_of_maximal hmax

/-- **Master Theorem 5.17 (P1 §5):**
    Complete kernel-checked saturation theorem for `k = 3` and `k = 4`:
    (a) Exact quadratic lower bound, `2N ≤ 3 s_3(N)^2`, `s_3(N)^2 ≤ 4N`, `s_3(4^t) ≤ 2^t`,
        and rational ε–N asymptotic sandwich `√(2/3) ≤ s_3(N)/√N ≤ 2` for all `N ≥ 1`.
    (b) Exact `k = 4` lower bound `N ≤ s_4(N)^2` for all `N` (in particular `5^t ≤ s_4(5^t)^2`)
        and base-5 upper bound `s_4(5^t) ≤ 3^t` for all `t`. -/
theorem thm_5_17 :
    (∀ N : Nat, 2 * N ≤ 2 * sat3 N + 3 * sat3 N * (sat3 N - 1)) ∧
    (∀ N : Nat, 2 * N ≤ 3 * (sat3 N * sat3 N)) ∧
    (∀ N : Nat, 1 ≤ N → sat3 N * sat3 N ≤ 4 * N) ∧
    (∀ t : Nat, sat3 (4 ^ t) ≤ 2 ^ t) ∧
    (∀ p q : Nat, 0 < q → 3 * (p * p) < 2 * (q * q) →
      ∀ N : Nat, 1 ≤ N → p * p * N < q * q * (sat3 N * sat3 N)) ∧
    (∀ N : Nat, N ≤ sat4 N * sat4 N) ∧
    (∀ t : Nat, sat4 (5 ^ t) ≤ 3 ^ t) :=
  ⟨sat3_exact_quadratic_lower, sat3_sq_lower, sat3_sq_upper, sat3_pow4_upper,
   sat3_theta_sqrt_asymptotic.1, sat4_sq_lower, sat4_pow5_upper⟩

end Neon4Erdos142
