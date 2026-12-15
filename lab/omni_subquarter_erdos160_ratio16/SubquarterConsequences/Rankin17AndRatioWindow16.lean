import R3.CheckedQuarter
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Theorem 1B: Self-Contained Rankin `k = 17` Lower Bound and Lean-Verified
# Adjacent-Ratio Window `[3, 16]` for `r_k(N) / r_{k+1}(N)`

This module gives a 100% self-contained Lean 4 proof (zero `sorry`, zero custom `axiom`,
zero `native_decide`) of:

1. **General Rankin Polynomial-Progression Lower Bound (`rankin_poly_lower`)**:
   For every depth `m : ℕ` (`k = 2^m + 1`),
     `r_{2^m + 1}(N) ≥ N * exp (-C * (log N)^(1 / (m + 1)))` eventually!
2. **Rankin `k = 17` Corollary (`rankin_17_lower`)**:
     `∃ C > 0, ∀ᶠ N, N * exp (-C * (log N)^(1/5)) ≤ maxAPFreeCard 17 N`.
3. **Subquarter `r_3 / r_{17}` Separation (`ratio_r3_r17_subquarter`)**:
   For every `s < 1/4`, `∃ c > 0, ∀ᶠ N, r_3(N) / r_{17}(N) ≤ exp (-c * (log N)^s)`.
4. **Sharp Lean-Verified Adjacent-Ratio Window `[3, 16]` (`adjacent_ratio_window_16`)**:
   There exists `k ∈ {3, ..., 16}` such that for every `s < 1/4`, `∃ c > 0` with
     `r_k(N) / r_{k+1}(N) ≤ exp (-c * (log N)^s)` for infinitely many `N`
   (and `∀ ε > 0, ∀ N₀, ∃ N ≥ N₀, r_k(N) / r_{k+1}(N) < ε`).
-/

open Filter Finset Polynomial

namespace SubquarterConsequences

/-! ### 1. Exact `k`-AP-Free Maximum `maxAPFreeCard k N` and Polynomial-Free Maximum -/

def APFree (k : ℕ) (A : Finset ℕ) : Prop :=
  ∀ a d : ℕ, 0 < d → (∀ i < k, a + i * d ∈ A) → False

noncomputable def maxAPFreeCard (k N : ℕ) : ℕ :=
  letI : DecidablePred (APFree k) := Classical.decPred _
  ((Finset.Ico 1 (N + 1)).powerset.filter (APFree k)).sup Finset.card

theorem le_maxAPFreeCard {k N : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Finset.Ico 1 (N + 1)) (hfree : APFree k A) :
    A.card ≤ maxAPFreeCard k N := by
  unfold maxAPFreeCard
  letI : DecidablePred (APFree k) := Classical.decPred _
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hfree⟩)

theorem exists_maxAPFreeCard {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    ∃ A ⊆ Finset.Ico 1 (N + 1), APFree k A ∧ A.card = maxAPFreeCard k N := by
  unfold maxAPFreeCard
  letI : DecidablePred (APFree k) := Classical.decPred _
  have hne : ((Finset.Ico 1 (N + 1)).powerset.filter (APFree k)).Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    intro a d _ h
    exact Finset.notMem_empty _ (h 0 (by omega))
  obtain ⟨A, hAmem, hAmax⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hAmem
  exact ⟨A, hAmem.1, hAmem.2, hAmax.symm⟩

theorem maxAPFreeCard_mono_k {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (N : ℕ) :
    maxAPFreeCard k₁ N ≤ maxAPFreeCard k₂ N := by
  by_cases h0 : k₁ = 0
  · subst h0
    have hzero : maxAPFreeCard 0 N = 0 := by
      unfold maxAPFreeCard
      letI : DecidablePred (APFree 0) := Classical.decPred _
      apply Nat.eq_zero_of_le_zero
      apply Finset.sup_le
      intro A hA
      exfalso
      exact (Finset.mem_filter.mp hA).2 0 1 Nat.zero_lt_one (fun _ hi => absurd hi (Nat.not_lt_zero _))
    rw [hzero]; exact Nat.zero_le _
  · obtain ⟨A, hsub, hfree, hcard⟩ := exists_maxAPFreeCard (by omega : 1 ≤ k₁) N
    rw [← hcard]
    apply le_maxAPFreeCard hsub
    intro a d hd h
    exact hfree a d hd (fun i hi => h i (lt_of_lt_of_le hi hk))

theorem maxAPFreeCard_pos {k N : ℕ} (hk : 2 ≤ k) (hN : 1 ≤ N) :
    1 ≤ maxAPFreeCard k N := by
  have hfree : APFree k ({1} : Finset ℕ) := by
    intro a d hd h
    have h0 := Finset.mem_singleton.mp (h 0 (by omega))
    have h1 := Finset.mem_singleton.mp (h 1 (by omega))
    omega
  have hsub : ({1} : Finset ℕ) ⊆ Finset.Ico 1 (N + 1) := by
    intro x hx
    rw [Finset.mem_singleton.mp hx, Finset.mem_Ico]
    omega
  simpa using le_maxAPFreeCard hsub hfree

theorem apFree_three_iff (A : Finset ℕ) :
    APFree 3 A ↔ R3.IntervalBounds.ProgressionFree A := by
  constructor
  · intro h a d hd ha hab hab2
    apply h a d hd
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl
    · simpa using ha
    · simpa using hab
    · exact hab2
  · intro h a d hd hmem
    exact h a d hd (by simpa using hmem 0 (by omega))
      (by simpa using hmem 1 (by omega)) (hmem 2 (by omega))

theorem maxAPFreeCard_three_eq (N : ℕ) : maxAPFreeCard 3 N = rothNumberNat N := by
  apply le_antisymm
  · obtain ⟨A, hsub, hfree, hcard⟩ := exists_maxAPFreeCard (by omega : 1 ≤ 3) N
    rw [← hcard]
    have h3 : ThreeAPFree (A : Set ℕ) :=
      (R3.IntervalBounds.progressionFree_iff A).mp ((apFree_three_iff A).mp hfree)
    have hle := h3.le_addRothNumber hsub
    rwa [R3.oneBased_interval] at hle
  · obtain ⟨A, hsub, hcard, hfree⟩ := addRothNumber_spec (Finset.Ico 1 (N + 1))
    rw [R3.oneBased_interval] at hcard
    rw [← hcard]
    exact le_maxAPFreeCard hsub ((apFree_three_iff A).mpr ((R3.IntervalBounds.progressionFree_iff A).mpr hfree))

/-! ### 2. Polynomial-Progression Freedom `PolyFree D k A` -/

def PolyFree (D k : ℕ) (A : Finset ℕ) : Prop :=
  ∀ P : Polynomial ℚ, 1 ≤ P.natDegree → P.natDegree ≤ D →
    (∀ t : Fin k, ∃ x ∈ A, (x : ℚ) = P.eval (t.1 : ℚ)) → False

noncomputable def maxPolyFreeCard (D k N : ℕ) : ℕ :=
  letI : DecidablePred (PolyFree D k) := Classical.decPred _
  ((Finset.Ico 1 (N + 1)).powerset.filter (PolyFree D k)).sup Finset.card

theorem le_maxPolyFreeCard {D k N : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Finset.Ico 1 (N + 1)) (hfree : PolyFree D k A) :
    A.card ≤ maxPolyFreeCard D k N := by
  unfold maxPolyFreeCard
  letI : DecidablePred (PolyFree D k) := Classical.decPred _
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hfree⟩)

theorem exists_maxPolyFreeCard (D : ℕ) {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    ∃ A ⊆ Finset.Ico 1 (N + 1), PolyFree D k A ∧ A.card = maxPolyFreeCard D k N := by
  unfold maxPolyFreeCard
  letI : DecidablePred (PolyFree D k) := Classical.decPred _
  have hne : ((Finset.Ico 1 (N + 1)).powerset.filter (PolyFree D k)).Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩⟩
    intro P _ _ h
    obtain ⟨x, hx, _⟩ := h ⟨0, by omega⟩
    exact Finset.notMem_empty _ hx
  obtain ⟨A, hAmem, hAmax⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hAmem
  exact ⟨A, hAmem.1, hAmem.2, hAmax.symm⟩

theorem polyFree_one_imp_apFree {k : ℕ} {A : Finset ℕ} (h : PolyFree 1 k A) : APFree k A := by
  intro a d hd hmem
  let P : Polynomial ℚ := Polynomial.C (a : ℚ) + Polynomial.C (d : ℚ) * Polynomial.X
  have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hdeg : P.natDegree = 1 := by
    unfold P
    rw [add_comm]
    have h1 : (Polynomial.C (d : ℚ) * Polynomial.X).natDegree = 1 := Polynomial.natDegree_C_mul_X (d : ℚ) hdq
    have h2 : (Polynomial.C (a : ℚ)).natDegree < (Polynomial.C (d : ℚ) * Polynomial.X).natDegree := by
      rw [h1, Polynomial.natDegree_C]; omega
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h2, h1]
  apply h P (by omega) (by omega)
  intro t
  refine ⟨a + t.1 * d, hmem t.1 t.2, ?_⟩
  unfold P
  simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, mul_comm]

theorem maxPolyFreeCard_one_le_ap (k N : ℕ) :
    maxPolyFreeCard 1 k N ≤ maxAPFreeCard k N := by
  by_cases hk : k = 0
  · subst hk
    have h0 : maxPolyFreeCard 1 0 N = 0 := by
      unfold maxPolyFreeCard
      letI : DecidablePred (PolyFree 1 0) := Classical.decPred _
      apply Nat.eq_zero_of_le_zero
      apply Finset.sup_le
      intro A hA
      exfalso
      apply (Finset.mem_filter.mp hA).2 Polynomial.X (by simp) (by simp)
      intro t; exact Fin.elim0 t
    rw [h0]; exact Nat.zero_le _
  · obtain ⟨A, hsub, hfree, hcard⟩ := exists_maxPolyFreeCard 1 (by omega : 1 ≤ k) N
    rw [← hcard]
    exact le_maxAPFreeCard hsub (polyFree_one_imp_apFree hfree)

/-! ### 3. Forward Differences and Discrete Polynomial Interpolation -/

def fwdDiff : ℕ → (ℕ → ℚ) → (ℕ → ℚ)
  | 0, f => f
  | n + 1, f => fun t => fwdDiff n f (t + 1) - fwdDiff n f t

theorem fwdDiff_eq_sum (n : ℕ) (f : ℕ → ℚ) (t : ℕ) :
    fwdDiff n f t = ∑ j ∈ Finset.range (n + 1),
      (-1 : ℚ) ^ (n - j) * (Nat.choose n j : ℚ) * f (t + j) := by
  induction n generalizing t with
  | zero => simp [fwdDiff]
  | succ n ih =>
    change fwdDiff n f (t + 1) - fwdDiff n f t = _
    rw [ih (t + 1), ih t]
    -- Split first sum at `j = n`, second sum at `j = 0`, RHS at `j = n + 1` and `j = 0`:
    rw [Finset.sum_range_succ (fun j => (-1 : ℚ) ^ (n - j) * (Nat.choose n j : ℚ) * f (t + 1 + j)) n]
    rw [Finset.sum_range_succ' (fun j => (-1 : ℚ) ^ (n - j) * (Nat.choose n j : ℚ) * f (t + j)) n]
    rw [Finset.sum_range_succ (fun j => (-1 : ℚ) ^ (n + 1 - j) * (Nat.choose (n + 1) j : ℚ) * f (t + j)) (n + 1)]
    rw [Finset.sum_range_succ' (fun j => (-1 : ℚ) ^ (n + 1 - j) * (Nat.choose (n + 1) j : ℚ) * f (t + j)) n]
    simp only [Nat.choose_self, Nat.sub_self, pow_zero, one_mul, Nat.cast_one,
      Nat.choose_zero_right, Nat.sub_zero, add_zero]
    have hmid :
        (∑ k ∈ Finset.range n, (-1 : ℚ) ^ (n - k) * (Nat.choose n k : ℚ) * f (t + 1 + k)) -
        (∑ k ∈ Finset.range n, (-1 : ℚ) ^ (n - (k + 1)) * (Nat.choose n (k + 1) : ℚ) * f (t + (k + 1))) =
        ∑ k ∈ Finset.range n,
          (-1 : ℚ) ^ (n + 1 - (k + 1)) * (Nat.choose (n + 1) (k + 1) : ℚ) * f (t + (k + 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hk_lt : k < n := Finset.mem_range.mp hk
      rw [Nat.choose_succ_succ, Nat.cast_add, show t + 1 + k = t + (k + 1) by omega]
      have hsub1 : n + 1 - (k + 1) = n - k := by omega
      have hpow : (-1 : ℚ) ^ (n - k) = -((-1 : ℚ) ^ (n - (k + 1))) := by
        rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ]
        ring
      rw [hsub1, hpow]
      ring
    have he1 : t + 1 + n = t + (n + 1) := by omega
    have hpow0 : (-1 : ℚ) ^ (n + 1) = -((-1 : ℚ) ^ n) := by rw [pow_succ]; ring
    rw [he1, hpow0]
    linarith [hmid]

theorem fwdDiff_poly_zero :
    ∀ D : ℕ, ∀ P : Polynomial ℚ, P.natDegree ≤ D →
      ∀ t : ℕ, fwdDiff (D + 1) (fun x => P.eval (x : ℚ)) t = 0 := by
  intro D
  induction D with
  | zero =>
    intro P hP t
    simp only [fwdDiff]
    rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hP)]
    simp
  | succ D ih =>
    intro P hP t
    -- `Q(X) = P(X + 1) - P(X)` has `Q.natDegree ≤ D`!
    let Q : Polynomial ℚ := P.comp (Polynomial.X + 1) - P
    have hQ_eval : ∀ x : ℕ, Q.eval (x : ℚ) = P.eval ((x + 1 : ℕ) : ℚ) - P.eval (x : ℚ) := by
      intro x
      unfold Q
      simp [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    have hQ_deg : Q.natDegree ≤ D := by
      -- Every coefficient of `Q` at index `j > D` is `0`:
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      by_cases hgt : D + 1 < j
      · have h1 : (P.comp (Polynomial.X + 1)).coeff j = 0 := by
          apply Polynomial.coeff_eq_zero_of_natDegree_lt
          have hcomp : (P.comp (Polynomial.X + 1)).natDegree ≤ P.natDegree * (Polynomial.X + 1 : Polynomial ℚ).natDegree :=
            Polynomial.natDegree_comp_le
          have hx1 : (Polynomial.X + 1 : Polynomial ℚ).natDegree = 1 := by
            rw [← Polynomial.C_1]; exact Polynomial.natDegree_X_add_C 1
          rw [hx1, mul_one] at hcomp
          omega
        have h2 : P.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [Q, h1, h2]
      · have hj_eq : j = D + 1 := by omega
        subst hj_eq
        -- `coeff (D+1) (P.comp (X + 1)) = P.coeff (D+1)` because `(X+1)^r` has coeff `1` at `X^r` and `0` above `r`!
        have hx1 : (Polynomial.X + 1 : Polynomial ℚ).natDegree = 1 := by
          rw [← Polynomial.C_1]; exact Polynomial.natDegree_X_add_C 1
        have hmon : ∀ r : ℕ, r ≤ D + 1 →
            ((Polynomial.X + 1 : Polynomial ℚ) ^ r).coeff (D + 1) = if r = D + 1 then 1 else 0 := by
          intro r hr
          by_cases heq : r = D + 1
          · subst heq
            simp only [↓reduceIte]
            rw [← Polynomial.C_1]
            have hmonic : (Polynomial.X + Polynomial.C (1 : ℚ)).Monic := Polynomial.monic_X_add_C 1
            have hdeg : ((Polynomial.X + Polynomial.C (1 : ℚ)) ^ (D + 1)).natDegree = D + 1 := by
              rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
            have hlc := (hmonic.pow (D + 1)).leadingCoeff
            rwa [Polynomial.leadingCoeff, hdeg] at hlc
          · simp only [heq, ↓reduceIte]
            apply Polynomial.coeff_eq_zero_of_natDegree_lt
            rw [Polynomial.natDegree_pow, hx1, mul_one]
            omega
        have hcomp_coeff : (P.comp (Polynomial.X + 1)).coeff (D + 1) = P.coeff (D + 1) := by
          rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
          rw [Finset.sum_eq_single (D + 1)]
          · simp [Polynomial.coeff_C_mul, hmon (D + 1) le_rfl]
          · intro r hr hne
            have hr_le : r ≤ D + 1 := le_trans (Polynomial.le_natDegree_of_mem_supp r hr) hP
            simp [Polynomial.coeff_C_mul, hmon r hr_le, hne]
          · intro hnot
            have h0 := Polynomial.notMem_support_iff.mp hnot
            simp [h0]
        simp [Q, hcomp_coeff]
    -- Show `fwdDiff (D + 2) (eval P) t = fwdDiff (D + 1) (eval Q) t = 0`!
    have hshift : ∀ n (g : ℕ → ℚ) s, fwdDiff (n + 1) g s = fwdDiff n (fun x => g (x + 1) - g x) s := by
      intro n
      induction n with
      | zero => intro g s; rfl
      | succ n ihn =>
        intro g s
        change fwdDiff (n + 1) g (s + 1) - fwdDiff (n + 1) g s =
          fwdDiff n (fun x => g (x + 1) - g x) (s + 1) - fwdDiff n (fun x => g (x + 1) - g x) s
        rw [ihn g (s + 1), ihn g s]
    rw [hshift (D + 1) (fun x => P.eval (x : ℚ)) t]
    have hfun : (fun x : ℕ => P.eval ((x + 1 : ℕ) : ℚ) - P.eval (x : ℚ)) = (fun x : ℕ => Q.eval (x : ℚ)) := by
      funext x; exact (hQ_eval x).symm
    rw [hfun]
    exact ih Q hQ_deg t

/-- Discrete antiderivative for any polynomial `R : Polynomial ℚ` of degree `≤ D`:
    there exists `S : Polynomial ℚ` of degree `≤ D + 1` with `S(x+1) - S(x) = R(x)` for all `x`. -/
theorem exists_poly_antidiff :
    ∀ D : ℕ, ∀ R : Polynomial ℚ, R.natDegree ≤ D →
      ∃ S : Polynomial ℚ, S.natDegree ≤ D + 1 ∧
        ∀ x : ℚ, S.eval (x + 1) - S.eval x = R.eval x := by
  intro D
  induction D with
  | zero =>
    intro R hR
    let c := R.coeff 0
    refine ⟨Polynomial.C c * Polynomial.X, ?_, ?_⟩
    · exact le_trans (Polynomial.natDegree_C_mul_le c Polynomial.X) (by simp)
    · intro x
      rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hR)]
      simp [c]
      ring
  | succ D ih =>
    intro R hR
    let a := R.coeff (D + 1)
    let c : ℚ := a / (D + 2 : ℚ)
    let S₁ : Polynomial ℚ := Polynomial.C c * Polynomial.X ^ (D + 2)
    let R' : Polynomial ℚ := R - (S₁.comp (Polynomial.X + 1) - S₁)
    have hR'_deg : R'.natDegree ≤ D := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      have hS₁_deg : S₁.natDegree ≤ D + 2 :=
        le_trans (Polynomial.natDegree_C_mul_le c _) (by simp)
      have hcomp_deg : (S₁.comp (Polynomial.X + 1)).natDegree ≤ D + 2 := by
        have h1 := Polynomial.natDegree_comp_le (p := S₁) (q := Polynomial.X + 1)
        have hx1 : (Polynomial.X + 1 : Polynomial ℚ).natDegree = 1 := by
          rw [← Polynomial.C_1]; exact Polynomial.natDegree_X_add_C 1
        rw [hx1, mul_one] at h1
        exact le_trans h1 hS₁_deg
      have hdiff_coeff : (S₁.comp (Polynomial.X + 1) - S₁).coeff j =
          c * ((Polynomial.X + 1 : Polynomial ℚ) ^ (D + 2)).coeff j -
          c * ((Polynomial.X : Polynomial ℚ) ^ (D + 2)).coeff j := by
        simp [S₁, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      by_cases hgt : D + 1 < j
      · have hR0 : R.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        by_cases hj2 : j = D + 2
        · subst hj2
          have hm1 : ((Polynomial.X + 1 : Polynomial ℚ) ^ (D + 2)).coeff (D + 2) = 1 := by
            rw [← Polynomial.C_1]
            have hmon := (Polynomial.monic_X_add_C (1 : ℚ)).pow (D + 2)
            have hd : ((Polynomial.X + Polynomial.C (1 : ℚ)) ^ (D + 2)).natDegree = D + 2 := by
              rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
            have hlc := hmon.leadingCoeff
            rwa [Polynomial.leadingCoeff, hd] at hlc
          simp [R', hR0, hdiff_coeff, hm1]
        · have h1 : (S₁.comp (Polynomial.X + 1)).coeff j = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          have h2 : S₁.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          simp [R', hR0, h1, h2]
      · have hj1 : j = D + 1 := by omega
        subst hj1
        have hbin : ((Polynomial.X + 1 : Polynomial ℚ) ^ (D + 2)).coeff (D + 1) = (D + 2 : ℚ) := by
          rw [add_pow, Polynomial.finsetSum_coeff]
          rw [Finset.sum_eq_single (D + 1)]
          · rw [Nat.choose_succ_self_right, one_pow, mul_one, ← Polynomial.C_eq_natCast,
                Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
            simp; ring
          · intro r _ hne
            rw [one_pow, mul_one, ← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C,
                Polynomial.coeff_X_pow]
            simp [hne.symm]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        have hx0 : ((Polynomial.X : Polynomial ℚ) ^ (D + 2)).coeff (D + 1) = 0 := by
          simp [Polynomial.coeff_X_pow]
        have hd_ne : (D + 2 : ℚ) ≠ 0 := by positivity
        simp only [R', Polynomial.coeff_sub, hdiff_coeff, hbin, hx0, mul_zero, sub_zero, c, a]
        field_simp [hd_ne]
        ring
    obtain ⟨S₂, hS₂_deg, hS₂_eq⟩ := ih R' hR'_deg
    refine ⟨S₁ + S₂, ?_, ?_⟩
    · exact le_trans (Polynomial.natDegree_add_le S₁ S₂)
        (max_le (le_trans (Polynomial.natDegree_C_mul_le c _) (by simp)) (by omega))
    · intro x
      have h1 := hS₂_eq x
      simp only [R', Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one] at h1
      simp only [Polynomial.eval_add]
      linarith

/-- Converse of `fwdDiff_poly_zero`: vanishing `(D+1)`-st forward difference on `{0, ..., k - 1}`
    implies exact agreement with a rational polynomial of degree `≤ D`. -/
theorem exists_poly_of_fwdDiff_zero :
    ∀ D k : ℕ, ∀ f : ℕ → ℚ,
      (∀ t, t + (D + 1) < k → fwdDiff (D + 1) f t = 0) →
      ∃ Q : Polynomial ℚ, Q.natDegree ≤ D ∧ ∀ t < k, Q.eval (t : ℚ) = f t := by
  intro D
  induction D with
  | zero =>
    intro k f hf
    refine ⟨Polynomial.C (f 0), by simp, ?_⟩
    intro t ht
    induction t with
    | zero => simp
    | succ t iht =>
      have hstep := hf t (by omega)
      simp only [fwdDiff] at hstep
      have := iht (by omega)
      simp only [Polynomial.eval_C] at this ⊢
      linarith
  | succ D ih =>
    intro k f hf
    let g : ℕ → ℚ := fun t => f (t + 1) - f t
    have hshift : ∀ n (h : ℕ → ℚ) s, fwdDiff (n + 1) h s = fwdDiff n (fun x => h (x + 1) - h x) s := by
      intro n
      induction n with
      | zero => intro h s; rfl
      | succ n ihn =>
        intro h s
        change fwdDiff (n + 1) h (s + 1) - fwdDiff (n + 1) h s =
          fwdDiff n (fun x => h (x + 1) - h x) (s + 1) - fwdDiff n (fun x => h (x + 1) - h x) s
        rw [ihn h (s + 1), ihn h s]
    have hg : ∀ t, t + (D + 1) < k - 1 → fwdDiff (D + 1) g t = 0 := by
      intro t ht
      have h1 := hf t (by omega)
      rwa [hshift (D + 1) f t] at h1
    obtain ⟨R, hR_deg, hR_eq⟩ := ih (k - 1) g hg
    obtain ⟨S, hS_deg, hS_eq⟩ := exists_poly_antidiff D R hR_deg
    refine ⟨S + Polynomial.C (f 0 - S.eval 0), ?_, ?_⟩
    · exact le_trans (Polynomial.natDegree_add_le _ _) (max_le hS_deg (by simp))
    · intro t ht
      induction t with
      | zero => simp
      | succ t iht =>
        have hp := iht (by omega)
        have hstep := hS_eq (t : ℚ)
        have hrg := hR_eq t (by omega)
        simp only [Polynomial.eval_add, Polynomial.eval_C, Nat.cast_add, Nat.cast_one] at hp ⊢
        simp only [g] at hrg
        linarith

/-! ### 4. Zero-Carry Base-`B` Digit Encoding & Sum-of-Squares Degree Doubling -/

def encodeBase (B : ℕ) {d : ℕ} (u : Fin d → ℕ) : ℕ :=
  ∑ i : Fin d, u i * B ^ i.1

theorem encodeBase_lt {B d : ℕ} (hB : 0 < B) {u : Fin d → ℕ} (hu : ∀ i, u i < B) :
    encodeBase B u < B ^ d := by
  induction d with
  | zero => simp [encodeBase]
  | succ d ih =>
    unfold encodeBase
    rw [Fin.sum_univ_castSucc]
    have hhead : ∑ i : Fin d, u i.castSucc * B ^ (i.castSucc : ℕ) < B ^ d :=
      ih (fun i => hu i.castSucc)
    have hlast : u (Fin.last d) ≤ B - 1 := Nat.le_sub_one_of_lt (hu (Fin.last d))
    have hmul : u (Fin.last d) * B ^ d ≤ (B - 1) * B ^ d := Nat.mul_le_mul_right _ hlast
    have hsplit : (B - 1) * B ^ d + B ^ d = B ^ (d + 1) := by
      rw [pow_succ', show (B - 1) * B ^ d + B ^ d = (B - 1 + 1) * B ^ d by ring, Nat.sub_add_cancel hB]
    simp only [Fin.val_castSucc, Fin.val_last] at hhead ⊢
    omega

theorem encodeBase_inj {B d : ℕ} {u v : Fin d → ℕ}
    (hu : ∀ i, u i < B) (hv : ∀ i, v i < B)
    (heq : encodeBase B u = encodeBase B v) : u = v := by
  induction d with
  | zero => funext i; exact Fin.elim0 i
  | succ d ih =>
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hu ⟨0, Nat.zero_lt_succ d⟩)
    unfold encodeBase at heq
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at heq
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ'] at heq
    have hfactor : ∀ (w : Fin (d + 1) → ℕ),
        ∑ i : Fin d, w i.succ * (B * B ^ i.1) = B * ∑ i : Fin d, w i.succ * B ^ i.1 := by
      intro w
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_); ring
    rw [hfactor u, hfactor v] at heq
    have h0 : u 0 = v 0 := by
      have hmod := congrArg (· % B) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (hu 0), Nat.mod_eq_of_lt (hv 0)] at hmod
      exact hmod
    have htail : encodeBase B (fun i : Fin d => u i.succ) = encodeBase B (fun i : Fin d => v i.succ) := by
      unfold encodeBase
      have hsub : B * ∑ i : Fin d, u i.succ * B ^ i.1 = B * ∑ i : Fin d, v i.succ * B ^ i.1 := by omega
      exact Nat.eq_of_mul_eq_mul_left hB hsub
    have hsucc := ih (fun i => hu i.succ) (fun i => hv i.succ) htail
    funext i
    refine Fin.cases h0 (fun j => congrFun hsucc j) i

theorem sum_choose_parity (D : ℕ) :
    (∑ j ∈ (Finset.range (D + 2)).filter (fun j => Even (D + 1 - j)), Nat.choose (D + 1) j) = 2 ^ D ∧
    (∑ j ∈ (Finset.range (D + 2)).filter (fun j => ¬ Even (D + 1 - j)), Nat.choose (D + 1) j) = 2 ^ D := by
  have htot : (∑ j ∈ (Finset.range (D + 2)).filter (fun j => Even (D + 1 - j)), Nat.choose (D + 1) j) +
      (∑ j ∈ (Finset.range (D + 2)).filter (fun j => ¬ Even (D + 1 - j)), Nat.choose (D + 1) j) =
      2 ^ (D + 1) := by
    rw [Finset.sum_filter_add_sum_filter_not, Nat.sum_range_choose]
  have halt : (∑ j ∈ Finset.range (D + 2), (-1 : ℤ) ^ (D + 1 - j) * (Nat.choose (D + 1) j : ℤ)) = 0 := by
    have hbin := add_pow (1 : ℤ) (-1 : ℤ) (D + 1)
    simp only [add_neg_cancel, zero_pow (Nat.succ_ne_zero D), one_pow, one_mul] at hbin
    rw [← hbin]
  have hsplit : (∑ j ∈ Finset.range (D + 2), (-1 : ℤ) ^ (D + 1 - j) * (Nat.choose (D + 1) j : ℤ)) =
      ((∑ j ∈ (Finset.range (D + 2)).filter (fun j => Even (D + 1 - j)), Nat.choose (D + 1) j : ℕ) : ℤ) -
      ((∑ j ∈ (Finset.range (D + 2)).filter (fun j => ¬ Even (D + 1 - j)), Nat.choose (D + 1) j : ℕ) : ℤ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (D + 2)) (fun j => Even (D + 1 - j))]
    push_cast
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [(Finset.mem_filter.mp hj).2.neg_one_pow, one_mul]
    · refine Finset.sum_congr rfl (fun j hj => ?_)
      have hodd : Odd (D + 1 - j) := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hj).2
      rw [hodd.neg_one_pow, neg_one_mul]
  have heq_int : ((∑ j ∈ (Finset.range (D + 2)).filter (fun j => Even (D + 1 - j)), Nat.choose (D + 1) j : ℕ) : ℤ) =
      ((∑ j ∈ (Finset.range (D + 2)).filter (fun j => ¬ Even (D + 1 - j)), Nat.choose (D + 1) j : ℕ) : ℤ) := by
    linarith [halt, hsplit]
  have heq : (∑ j ∈ (Finset.range (D + 2)).filter (fun j => Even (D + 1 - j)), Nat.choose (D + 1) j) =
      (∑ j ∈ (Finset.range (D + 2)).filter (fun j => ¬ Even (D + 1 - j)), Nat.choose (D + 1) j) :=
    Int.ofNat.inj heq_int
  rw [pow_succ'] at htot
  omega

/-- Zero-carry base-`(2^D * L)` coordinate extraction for degree-`D` polynomial progressions. -/
theorem base_zero_carry {D L d : ℕ} (hL : 0 < L)
    (u : ℕ → Fin d → ℕ) (hu : ∀ t i, u t i < L) (t : ℕ)
    (hzero : fwdDiff (D + 1) (fun s => (encodeBase (2 ^ D * L) (u s) : ℚ)) t = 0) :
    ∀ i : Fin d, fwdDiff (D + 1) (fun s => (u s i : ℚ)) t = 0 := by
  let B := 2 ^ D * L
  have hpar := sum_choose_parity D
  let E : Fin d → ℕ := fun i =>
    ∑ j ∈ (Finset.range (D + 2)).filter (fun j => Even (D + 1 - j)), Nat.choose (D + 1) j * u (t + j) i
  let O : Fin d → ℕ := fun i =>
    ∑ j ∈ (Finset.range (D + 2)).filter (fun j => ¬ Even (D + 1 - j)), Nat.choose (D + 1) j * u (t + j) i
  have hE_lt : ∀ i, E i < B := by
    intro i
    have h1 : E i ≤ ∑ j ∈ (Finset.range (D + 2)).filter (fun j => Even (D + 1 - j)),
        Nat.choose (D + 1) j * (L - 1) :=
      Finset.sum_le_sum (fun j _ => Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt (hu (t + j) i)))
    rw [← Finset.sum_mul, hpar.1] at h1
    have h2 : 2 ^ D * (L - 1) < 2 ^ D * L := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    exact lt_of_le_of_lt h1 h2
  have hO_lt : ∀ i, O i < B := by
    intro i
    have h1 : O i ≤ ∑ j ∈ (Finset.range (D + 2)).filter (fun j => ¬ Even (D + 1 - j)),
        Nat.choose (D + 1) j * (L - 1) :=
      Finset.sum_le_sum (fun j _ => Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt (hu (t + j) i)))
    rw [← Finset.sum_mul, hpar.2] at h1
    have h2 : 2 ^ D * (L - 1) < 2 ^ D * L := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    exact lt_of_le_of_lt h1 h2
  have henc_eq : encodeBase B E = encodeBase B O := by
    have hsum : ∑ j ∈ Finset.range (D + 2),
        (-1 : ℚ) ^ (D + 1 - j) * (Nat.choose (D + 1) j : ℚ) * (encodeBase B (u (t + j)) : ℚ) = 0 := by
      rwa [fwdDiff_eq_sum] at hzero
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (D + 2)) (fun j => Even (D + 1 - j))] at hsum
    have hpos : (∑ j ∈ (Finset.range (D + 2)).filter (fun j => Even (D + 1 - j)),
        (-1 : ℚ) ^ (D + 1 - j) * (Nat.choose (D + 1) j : ℚ) * (encodeBase B (u (t + j)) : ℚ)) =
        (encodeBase B E : ℚ) := by
      unfold encodeBase E
      push_cast
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [(Finset.mem_filter.mp hj).2.neg_one_pow, one_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_); ring
    have hneg : (∑ j ∈ (Finset.range (D + 2)).filter (fun j => ¬ Even (D + 1 - j)),
        (-1 : ℚ) ^ (D + 1 - j) * (Nat.choose (D + 1) j : ℚ) * (encodeBase B (u (t + j)) : ℚ)) =
        -(encodeBase B O : ℚ) := by
      unfold encodeBase O
      push_cast
      rw [← Finset.sum_neg_distrib]
      simp_rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hodd : Odd (D + 1 - j) := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hj).2
      rw [hodd.neg_one_pow, neg_one_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [hpos, hneg] at hsum
    exact Nat.cast_injective (by linarith : (encodeBase B E : ℚ) = (encodeBase B O : ℚ))
  have hEO : E = O := encodeBase_inj hE_lt hO_lt henc_eq
  intro i
  rw [fwdDiff_eq_sum]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (D + 2)) (fun j => Even (D + 1 - j))]
  have hp : (∑ j ∈ (Finset.range (D + 2)).filter (fun j => Even (D + 1 - j)),
      (-1 : ℚ) ^ (D + 1 - j) * (Nat.choose (D + 1) j : ℚ) * (u (t + j) i : ℚ)) = (E i : ℚ) := by
    unfold E; push_cast
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [(Finset.mem_filter.mp hj).2.neg_one_pow, one_mul]
  have hn : (∑ j ∈ (Finset.range (D + 2)).filter (fun j => ¬ Even (D + 1 - j)),
      (-1 : ℚ) ^ (D + 1 - j) * (Nat.choose (D + 1) j : ℚ) * (u (t + j) i : ℚ)) = -(O i : ℚ) := by
    unfold O; push_cast; rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hodd : Odd (D + 1 - j) := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hj).2
    rw [hodd.neg_one_pow]; ring
  rw [hp, hn, congrFun hEO i, add_neg_cancel]

/-- Sum-of-squares degree doubling over `ℚ`: if `Q : Fin d → Polynomial ℚ` has max degree `m ≥ 1`,
    then `S = ∑ i, (Q i)^2` has exact degree `2 * m`! -/
theorem sum_sq_natDegree {d D : ℕ} (Q : Fin d → Polynomial ℚ)
    (hdeg : ∀ i, (Q i).natDegree ≤ D)
    (hnonconst : ∃ i₀ : Fin d, 1 ≤ (Q i₀).natDegree) :
    let S := ∑ i : Fin d, (Q i) ^ 2
    2 ≤ S.natDegree ∧ S.natDegree ≤ 2 * D := by
  intro S
  obtain ⟨i₀, hi₀⟩ := hnonconst
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨i₀, Finset.mem_univ _⟩
  obtain ⟨iMax, _, hMax⟩ := Finset.exists_max_image Finset.univ (fun i => (Q i).natDegree) hne
  set m := (Q iMax).natDegree
  have hm_ge : 1 ≤ m := le_trans hi₀ (hMax i₀ (Finset.mem_univ _))
  have hm_le : m ≤ D := hdeg iMax
  have hS_le : S.natDegree ≤ 2 * m := by
    apply le_trans (Polynomial.natDegree_sum_le _ _)
    apply Finset.sup_le
    intro i _
    calc ((Q i) ^ 2).natDegree ≤ 2 * (Q i).natDegree := by
          rw [Polynomial.natDegree_pow]
      _ ≤ 2 * m := Nat.mul_le_mul_left 2 (hMax i (Finset.mem_univ _))
  have hcoeff_sq : ∀ i : Fin d, ((Q i) ^ 2).coeff (2 * m) = ((Q i).coeff m) ^ 2 := by
    intro i
    rw [sq, sq, Polynomial.coeff_mul]
    rw [Finset.sum_eq_single (m, m)]
    · intro p hp hne
      rw [Finset.mem_antidiagonal] at hp
      have hle_m : (Q i).natDegree ≤ m := hMax i (Finset.mem_univ _)
      by_cases hp1 : m < p.1
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hle_m hp1), zero_mul]
      · have hp2 : m < p.2 := by
          by_contra h
          have : p.1 = m ∧ p.2 = m := by omega
          exact hne (Prod.ext this.1 this.2)
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hle_m hp2), mul_zero]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_antidiagonal.mpr (by omega))
  have hS_coeff : S.coeff (2 * m) = ∑ i : Fin d, ((Q i).coeff m) ^ 2 := by
    unfold S
    rw [Polynomial.finsetSum_coeff]
    exact Finset.sum_congr rfl (fun i _ => hcoeff_sq i)
  have hS_pos : 0 < S.coeff (2 * m) := by
    rw [hS_coeff]
    have hQiMax_ne : Q iMax ≠ 0 := by
      intro hz
      have hm0 : m = 0 := by dsimp only [m]; rw [hz, Polynomial.natDegree_zero]
      omega
    have hlead : (Q iMax).coeff m ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQiMax_ne
    have hterm_pos : (0 : ℚ) < ((Q iMax).coeff m) ^ 2 := sq_pos_of_ne_zero hlead
    exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum (f := fun i => ((Q i).coeff m) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ iMax))
  have hS_ge : 2 * m ≤ S.natDegree := Polynomial.le_natDegree_of_ne_zero hS_pos.ne'
  omega

/-! ### 5. Base Case (Single Sphere) & Inductive Step (Shift-Averaging on `ℕ`) -/

/-- Energy (squared Euclidean norm) of a digit vector `u : Fin d → ℕ`. -/
def vecEnergy {d : ℕ} (u : Fin d → ℕ) : ℕ :=
  ∑ i : Fin d, u i ^ 2

theorem vecEnergy_le {d L : ℕ} {u : Fin d → ℕ} (hu : ∀ i, u i < L) :
    vecEnergy u ≤ d * L ^ 2 := by
  unfold vecEnergy
  calc ∑ i : Fin d, u i ^ 2 ≤ ∑ _i : Fin d, L ^ 2 :=
        Finset.sum_le_sum (fun i _ => Nat.pow_le_pow_left (le_of_lt (hu i)) 2)
    _ = d * L ^ 2 := by simp

/-- Core degree-doubling lift lemma: if every point in `A` has the form `encodeBase (2^D * L) u + 1`
    with `u : Fin d → Fin L`, `D < k`, and `vecEnergy u` avoids nonconstant polynomials of degree
    `≤ 2 * D` on `{0, ..., k - 1}`, then `A` is `PolyFree D k`! -/
theorem polyFree_of_energy_lift' {D k d L : ℕ} (hL : 0 < L) (hk : D < k)
    (A : Finset ℕ)
    (hEnergy : ∀ R : Polynomial ℚ, 2 ≤ R.natDegree → R.natDegree ≤ 2 * D →
      (∀ t : Fin k, ∃ u : Fin d → ℕ, (∀ i, u i < L) ∧
        encodeBase (2 ^ D * L) u + 1 ∈ A ∧ (vecEnergy u : ℚ) = R.eval (t.1 : ℚ)) → False)
    (hA_form : ∀ x ∈ A, ∃ u : Fin d → ℕ, (∀ i, u i < L) ∧ x = encodeBase (2 ^ D * L) u + 1) :
    PolyFree D k A := by
  intro P hP1 hPD hmem
  -- For each `t : Fin k`, pick `u_t : Fin d → ℕ` with `encodeBase B u_t + 1 = P(t)`:
  have hex : ∀ t : Fin k, ∃ u : Fin d → ℕ, (∀ i, u i < L) ∧
      encodeBase (2 ^ D * L) u + 1 ∈ A ∧ ((encodeBase (2 ^ D * L) u + 1 : ℕ) : ℚ) = P.eval (t.1 : ℚ) := by
    intro t
    obtain ⟨x, hxA, hxP⟩ := hmem t
    obtain ⟨u, huL, rfl⟩ := hA_form x hxA
    exact ⟨u, huL, hxA, hxP⟩
  choose u huL huA huP using hex
  -- Extend `u` to `ℕ → Fin d → ℕ` (value 0 outside `t < k`):
  let uExt : ℕ → Fin d → ℕ := fun t => if h : t < k then u ⟨t, h⟩ else fun _ => 0
  have huExt_lt : ∀ t i, uExt t i < L := by
    intro t i; unfold uExt; split_ifs; exact huL _ i; exact hL
  have huExt_eval : ∀ t (ht : t < k), (encodeBase (2 ^ D * L) (uExt t) : ℚ) = (P - 1).eval (t : ℚ) := by
    intro t ht
    simp only [uExt, dif_pos ht, Polynomial.eval_sub, Polynomial.eval_one]
    have h := huP ⟨t, ht⟩
    push_cast at h
    linarith
  -- `(P - 1)` has degree `≤ D`, so its `(D+1)`-st forward difference vanishes everywhere!
  have hP1_deg : (P - 1).natDegree ≤ D := by
    exact le_trans (Polynomial.natDegree_sub_le P 1) (max_le hPD (by simp))
  have hdiff_enc : ∀ t, t + (D + 1) < k →
      fwdDiff (D + 1) (fun s => (encodeBase (2 ^ D * L) (uExt s) : ℚ)) t = 0 := by
    intro t ht
    have heq_sum : fwdDiff (D + 1) (fun s => (encodeBase (2 ^ D * L) (uExt s) : ℚ)) t =
        fwdDiff (D + 1) (fun s => (P - 1).eval (s : ℚ)) t := by
      rw [fwdDiff_eq_sum, fwdDiff_eq_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj_lt : j < D + 2 := Finset.mem_range.mp hj
      rw [huExt_eval (t + j) (by omega)]
    rw [heq_sum]
    exact fwdDiff_poly_zero D (P - 1) hP1_deg t
  -- Zero-carry extracts vanishing `(D+1)`-st forward difference for EVERY coordinate `i : Fin d`!
  have hdiff_coord : ∀ i : Fin d, ∀ t, t + (D + 1) < k →
      fwdDiff (D + 1) (fun s => (uExt s i : ℚ)) t = 0 :=
    fun i t ht => base_zero_carry hL uExt huExt_lt t (hdiff_enc t ht) i
  -- Interpolate each coordinate `i : Fin d` by a polynomial `Q i` of degree `≤ D`!
  have hQ_ex : ∀ i : Fin d, ∃ Q : Polynomial ℚ, Q.natDegree ≤ D ∧ ∀ t < k, Q.eval (t : ℚ) = (uExt t i : ℚ) :=
    fun i => exists_poly_of_fwdDiff_zero D k (fun s => (uExt s i : ℚ)) (hdiff_coord i)
  choose Q hQ_deg hQ_eval using hQ_ex
  -- At least one coordinate `Q i₀` must have degree `≥ 1`!
  -- Otherwise all `Q i` are constant, so `P.eval t` is constant for all `t < k`,
  -- giving `k ≥ D + 1` distinct roots of the nonzero polynomial `P - C (P.eval 0)` of degree `≤ D`!
  have hnonconst : ∃ i₀ : Fin d, 1 ≤ (Q i₀).natDegree := by
    by_contra hall
    push_neg at hall
    have hconst : ∀ t : Fin k, P.eval (t.1 : ℚ) = P.eval 0 := by
      intro t
      have hu_eq : uExt t.1 = uExt 0 := by
        funext i
        have h1 := hQ_eval i t.1 t.2
        have h0 := hQ_eval i 0 (by omega)
        have hc : (Q i).natDegree = 0 := Nat.lt_one_iff.mp (hall i)
        rw [Polynomial.eq_C_of_natDegree_eq_zero hc] at h1 h0
        simp only [Polynomial.eval_C] at h1 h0
        exact Nat.cast_injective (h1.symm.trans h0)
      have he1 := huExt_eval t.1 t.2
      have he0 := huExt_eval 0 (by omega)
      rw [hu_eq] at he1
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Nat.cast_zero] at he1 he0
      linarith
    let Z : Polynomial ℚ := P - Polynomial.C (P.eval 0)
    have hZ_ne : Z ≠ 0 := by
      intro hz
      have hPe : P = Polynomial.C (P.eval 0) := sub_eq_zero.mp hz
      rw [hPe, Polynomial.natDegree_C] at hP1
      omega
    have hZ_deg : Z.natDegree ≤ D :=
      le_trans (Polynomial.natDegree_sub_le _ _) (max_le hPD (by simp))
    have hroots : Finset.image (fun t : Fin k => (t.1 : ℚ)) Finset.univ ⊆ Z.roots.toFinset := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨t, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hZ_ne, Polynomial.IsRoot.def]
      simp [Z, hconst t]
    have hcard_img : (Finset.image (fun t : Fin k => (t.1 : ℚ)) Finset.univ).card = k := by
      rw [Finset.card_image_of_injective _ (fun a b hab => Fin.ext (Nat.cast_injective hab))]
      simp
    have hle_roots : k ≤ Z.natDegree := by
      calc k = (Finset.image (fun t : Fin k => (t.1 : ℚ)) Finset.univ).card := hcard_img.symm
        _ ≤ Z.roots.toFinset.card := Finset.card_le_card hroots
        _ ≤ Z.roots.card := Multiset.toFinset_card_le _
        _ ≤ Z.natDegree := Polynomial.card_roots' Z
    omega
  -- Apply sum-of-squares degree doubling!
  let S : Polynomial ℚ := ∑ i : Fin d, (Q i) ^ 2
  obtain ⟨hS2, hS2D⟩ := sum_sq_natDegree Q hQ_deg hnonconst
  apply hEnergy S hS2 hS2D
  intro t
  refine ⟨u t, huL t, huA t, ?_⟩
  unfold S vecEnergy
  rw [Polynomial.eval_finset_sum]
  push_cast
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Polynomial.eval_pow, hQ_eval i t.1 t.2]
  simp [uExt, dif_pos t.2]

/-- **Base Case (Single Sphere)**: For `D ≥ 1`, `d ≥ 1`, `L ≥ 1`, there is a `PolyFree D (2*D+1)`
    subset of `{1, ..., (2^D * L)^d}` of size `≥ L^d / (d * L^2 + 1)`. -/
theorem polyFree_base_sphere {D d L : ℕ} (hD : 1 ≤ D) (hd : 1 ≤ d) (hL : 1 ≤ L) :
    L ^ d ≤ (d * L ^ 2 + 1) * maxPolyFreeCard D (2 * D + 1) ((2 ^ D * L) ^ d) := by
  let B := 2 ^ D * L
  have hB : 0 < B := by positivity
  let U : Finset (Fin d → Fin L) := Finset.univ
  -- For each radius `R ∈ range (d * L^2 + 1)`, form the sphere image `A_R`:
  let enc : (Fin d → Fin L) → ℕ := fun u => encodeBase B (fun i => (u i).1) + 1
  have henc_inj : Function.Injective enc := by
    intro u v heq
    have h1 : encodeBase B (fun i => (u i).1) = encodeBase B (fun i => (v i).1) := by
      unfold enc at heq; omega
    have huB : ∀ i, (u i).1 < B := fun i =>
      lt_of_lt_of_le (u i).2 (Nat.le_mul_of_pos_left L (by positivity))
    have hvB : ∀ i, (v i).1 < B := fun i =>
      lt_of_lt_of_le (v i).2 (Nat.le_mul_of_pos_left L (by positivity))
    have hfun := encodeBase_inj huB hvB h1
    funext i; exact Fin.ext (congrFun hfun i)
  let shell (R : ℕ) : Finset (Fin d → Fin L) := U.filter (fun u => vecEnergy (fun i => (u i).1) = R)
  have hpart : ∑ R ∈ Finset.range (d * L ^ 2 + 1), (shell R).card = L ^ d := by
    rw [← Finset.card_biUnion]
    · have huniv : (Finset.range (d * L ^ 2 + 1)).biUnion shell = U := by
        ext u
        simp only [Finset.mem_biUnion, Finset.mem_range, shell, Finset.mem_filter, U, Finset.mem_univ, true_and]
        exact ⟨fun _ => trivial, fun _ => ⟨vecEnergy (fun i => (u i).1),
          Nat.lt_succ_of_le (vecEnergy_le (fun i => (u i).2)), rfl⟩⟩
      rw [huniv]
      simp [U]
    · intro R₁ _ R₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro u h1 h2
      simp only [shell, Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  have hshell_le : ∀ R ∈ Finset.range (d * L ^ 2 + 1),
      (shell R).card ≤ maxPolyFreeCard D (2 * D + 1) (B ^ d) := by
    intro R _
    let A := (shell R).image enc
    have hcard : A.card = (shell R).card := Finset.card_image_of_injective _ (fun _ _ h => henc_inj h)
    rw [← hcard]
    apply le_maxPolyFreeCard
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
      rw [Finset.mem_Ico]
      have hlt : encodeBase B (fun i => (u i).1) < B ^ d :=
        encodeBase_lt hB (fun i => lt_of_lt_of_le (u i).2 (Nat.le_mul_of_pos_left L (by positivity)))
      unfold enc; omega
    · apply polyFree_of_energy_lift' (d := d) (L := L) hL (by omega)
      · intro Q hQ2 hQ2D hQt
        let Z : Polynomial ℚ := Q - Polynomial.C (R : ℚ)
        have hZ_ne : Z ≠ 0 := by
          intro hz
          have hQe : Q = Polynomial.C (R : ℚ) := sub_eq_zero.mp hz
          rw [hQe, Polynomial.natDegree_C] at hQ2; omega
        have hZ_deg : Z.natDegree ≤ 2 * D :=
          le_trans (Polynomial.natDegree_sub_le _ _) (max_le hQ2D (by simp))
        have hroots : Finset.image (fun t : Fin (2 * D + 1) => (t.1 : ℚ)) Finset.univ ⊆ Z.roots.toFinset := by
          intro r hr
          rcases Finset.mem_image.mp hr with ⟨t, _, rfl⟩
          obtain ⟨u, huL, huA, huQ⟩ := hQt t
          rcases Finset.mem_image.mp huA with ⟨u', hu'mem, hu'eq⟩
          have huB : ∀ i, u i < B := fun i =>
            lt_of_lt_of_le (huL i) (Nat.le_mul_of_pos_left L (by positivity))
          have hu'B : ∀ i, (u' i).1 < B := fun i =>
            lt_of_lt_of_le (u' i).2 (Nat.le_mul_of_pos_left L (by positivity))
          have hueq : (fun i => (u' i).1) = u := encodeBase_inj hu'B huB (by
            change encodeBase B (fun i => (u' i).1) + 1 = encodeBase B u + 1 at hu'eq
            omega)
          have hR : vecEnergy u = R := by
            rw [← hueq]
            exact (Finset.mem_filter.mp hu'mem).2
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hZ_ne, Polynomial.IsRoot.def]
          simp [Z, ← huQ, hR]
        have hcard_img : (Finset.image (fun t : Fin (2 * D + 1) => (t.1 : ℚ)) Finset.univ).card = 2 * D + 1 := by
          rw [Finset.card_image_of_injective _ (fun a b hab => Fin.ext (Nat.cast_injective hab))]
          simp
        have hle := calc 2 * D + 1
            = (Finset.image (fun t : Fin (2 * D + 1) => (t.1 : ℚ)) Finset.univ).card := hcard_img.symm
          _ ≤ Z.roots.toFinset.card := Finset.card_le_card hroots
          _ ≤ Z.roots.card := Multiset.toFinset_card_le _
          _ ≤ Z.natDegree := Polynomial.card_roots' Z
        omega
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
        exact ⟨fun i => (u i).1, fun i => (u i).2, rfl⟩
  calc L ^ d = ∑ R ∈ Finset.range (d * L ^ 2 + 1), (shell R).card := hpart.symm
    _ ≤ ∑ _R ∈ Finset.range (d * L ^ 2 + 1), maxPolyFreeCard D (2 * D + 1) (B ^ d) :=
        Finset.sum_le_sum hshell_le
    _ = (d * L ^ 2 + 1) * maxPolyFreeCard D (2 * D + 1) (B ^ d) := by simp

/-- **Inductive Step (`ℕ` Shift-Averaging)**:
    From a `PolyFree (2 * D) k` set in `{1, ..., M_T}` (`M_T = d * L^2 + 1`), produces a
    `PolyFree D k` subset of `{1, ..., (2^D * L)^d}` of size `≥ L^d * maxPolyFreeCard (2*D) k M_T / (2 * M_T)`! -/
theorem polyFree_inductive_step {D k d L : ℕ} (hD : 1 ≤ D) (hk : 2 * D < k) (hd : 1 ≤ d) (hL : 1 ≤ L) :
    let M := d * L ^ 2 + 1
    L ^ d * maxPolyFreeCard (2 * D) k M ≤
      (2 * M) * maxPolyFreeCard D k ((2 ^ D * L) ^ d) := by
  intro M
  let B := 2 ^ D * L
  have hB : 0 < B := by positivity
  obtain ⟨T, hTsub, hTfree, hTcard⟩ := exists_maxPolyFreeCard (2 * D) (by omega : 1 ≤ k) M
  let U : Finset (Fin d → Fin L) := Finset.univ
  let enc : (Fin d → Fin L) → ℕ := fun u => encodeBase B (fun i => (u i).1) + 1
  have henc_inj : Function.Injective enc := by
    intro u v heq
    have h1 : encodeBase B (fun i => (u i).1) = encodeBase B (fun i => (v i).1) := by
      unfold enc at heq; omega
    have huB : ∀ i, (u i).1 < B := fun i =>
      lt_of_lt_of_le (u i).2 (Nat.le_mul_of_pos_left L (by positivity))
    have hvB : ∀ i, (v i).1 < B := fun i =>
      lt_of_lt_of_le (v i).2 (Nat.le_mul_of_pos_left L (by positivity))
    funext i; exact Fin.ext (congrFun (encodeBase_inj huB hvB h1) i)
  -- For each shift `s ∈ range (2 * M)`, define `slice s = {u ∈ U | ∃ t ∈ T, vecEnergy u + M = t + s}`!
  let slice (s : ℕ) : Finset (Fin d → Fin L) :=
    U.filter (fun u => vecEnergy (fun i => (u i).1) + M - s ∈ T ∧ s ≤ vecEnergy (fun i => (u i).1) + M)
  -- Double count pairs `(u, t) ∈ U × T`: each `(u, t)` hits the unique `s = vecEnergy u + M - t < 2 * M`!
  have hdouble : ∑ s ∈ Finset.range (2 * M), (slice s).card = L ^ d * T.card := by
    have h1 : ∀ s, (slice s).card = ∑ u ∈ U, if vecEnergy (fun i => (u i).1) + M - s ∈ T ∧ s ≤ vecEnergy (fun i => (u i).1) + M then 1 else 0 := by
      intro s; exact Finset.card_filter _ _
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ u ∈ U,
        ∑ s ∈ Finset.range (2 * M),
          (if vecEnergy (fun i => (u i).1) + M - s ∈ T ∧ s ≤ vecEnergy (fun i => (u i).1) + M then 1 else 0) = T.card := by
      intro u _
      rw [← Finset.card_filter]
      have hEu : vecEnergy (fun i => (u i).1) < M := Nat.lt_succ_of_le (vecEnergy_le (fun i => (u i).2))
      refine Finset.card_bij (fun s _ => vecEnergy (fun i => (u i).1) + M - s) ?_ ?_ ?_
      · intro s hs; exact (Finset.mem_filter.mp hs).2.1
      · intro s₁ hs₁ s₂ hs₂ heq
        have hle1 := (Finset.mem_filter.mp hs₁).2.2
        have hle2 := (Finset.mem_filter.mp hs₂).2.2
        omega
      · intro t ht
        have ht_ico := Finset.mem_Ico.mp (hTsub ht)
        refine ⟨vecEnergy (fun i => (u i).1) + M - t, ?_, by omega⟩
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_, by omega⟩
        rwa [show vecEnergy (fun i => (u i).1) + M - (vecEnergy (fun i => (u i).1) + M - t) = t by omega]
    rw [Finset.sum_congr rfl h2]
    simp [U]
  have hslice_le : ∀ s ∈ Finset.range (2 * M),
      (slice s).card ≤ maxPolyFreeCard D k (B ^ d) := by
    intro s _
    let A := (slice s).image enc
    have hcard : A.card = (slice s).card := Finset.card_image_of_injective _ (fun _ _ h => henc_inj h)
    rw [← hcard]
    apply le_maxPolyFreeCard
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
      rw [Finset.mem_Ico]
      have hlt : encodeBase B (fun i => (u i).1) < B ^ d :=
        encodeBase_lt hB (fun i => lt_of_lt_of_le (u i).2 (Nat.le_mul_of_pos_left L (by positivity)))
      unfold enc; omega
    · apply polyFree_of_energy_lift' (d := d) (L := L) hL (by omega)
      · intro Q hQ2 hQ2D hQt
        let R : Polynomial ℚ := Q + Polynomial.C ((M : ℚ) - (s : ℚ))
        have hR_deg : R.natDegree = Q.natDegree := by
          unfold R
          apply Polynomial.natDegree_add_eq_left_of_natDegree_lt
          rw [Polynomial.natDegree_C]; omega
        apply hTfree R (by omega) (by omega)
        intro t
        obtain ⟨u, huL, huA, huQ⟩ := hQt t
        rcases Finset.mem_image.mp huA with ⟨u', hu'mem, hu'eq⟩
        have huB : ∀ i, u i < B := fun i =>
          lt_of_lt_of_le (huL i) (Nat.le_mul_of_pos_left L (by positivity))
        have hu'B : ∀ i, (u' i).1 < B := fun i =>
          lt_of_lt_of_le (u' i).2 (Nat.le_mul_of_pos_left L (by positivity))
        have hueq : (fun i => (u' i).1) = u := encodeBase_inj hu'B huB (by
          change encodeBase B (fun i => (u' i).1) + 1 = encodeBase B u + 1 at hu'eq
          omega)
        have hmem_s := (Finset.mem_filter.mp hu'mem).2
        rw [hueq] at hmem_s
        refine ⟨vecEnergy u + M - s, hmem_s.1, ?_⟩
        unfold R
        rw [Polynomial.eval_add, Polynomial.eval_C, ← huQ, Nat.cast_sub hmem_s.2, Nat.cast_add]
        ring
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
        exact ⟨fun i => (u i).1, fun i => (u i).2, rfl⟩
  rw [← hTcard, ← hdouble]
  calc ∑ s ∈ Finset.range (2 * M), (slice s).card
      ≤ ∑ _s ∈ Finset.range (2 * M), maxPolyFreeCard D k (B ^ d) := Finset.sum_le_sum hslice_le
    _ = (2 * M) * maxPolyFreeCard D k (B ^ d) := by simp

/-! ### 6. Asymptotic Optimization (`1/2 → 1/3 → 1/4 → 1/5` for `k = 17`) -/

def HasPolyLower (D k : ℕ) (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    (N : ℝ) * Real.exp (-C * (Real.log (N : ℝ)) ^ α) ≤ (maxPolyFreeCard D k N : ℝ)

theorem maxPolyFreeCard_mono_N {D k M N : ℕ} (hk : 1 ≤ k) (hMN : M ≤ N) :
    maxPolyFreeCard D k M ≤ maxPolyFreeCard D k N := by
  obtain ⟨A, hsub, hfree, hcard⟩ := exists_maxPolyFreeCard D hk M
  rw [← hcard]
  apply le_maxPolyFreeCard _ hfree
  exact Finset.Subset.trans hsub (Finset.Ico_subset_Ico_right (Nat.add_le_add_right hMN 1))

/-- Helper: given `N`, `d ≥ 1` with `d * (D + 2) * log 2 ≤ log N` and `(d + 1) ≤ N^(1/d)`,
    setting `L = ⌊(N : ℝ)^(1 / d) / 2^D⌋` gives `1 ≤ L`, `(2^D * L)^d ≤ N`,
    `N * exp(-d * (D + 1) * log 2) ≤ L^d`, and `d * L^2 + 1 ≤ N^(3 / d)`. -/
private lemma choose_L_bounds {D d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (hlog : (d : ℝ) * ((D + 2 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (N : ℝ))
    (hd_small : (d : ℝ) + 1 ≤ (N : ℝ) ^ (1 / (d : ℝ))) :
    let L : ℕ := Nat.floor ((N : ℝ) ^ (1 / (d : ℝ)) / (2 ^ D : ℝ))
    1 ≤ L ∧ (2 ^ D * L) ^ d ≤ N ∧
      (N : ℝ) * Real.exp (-((d : ℝ) * ((D + 1 : ℕ) : ℝ) * Real.log 2)) ≤ (L : ℝ) ^ d ∧
      ((d * L ^ 2 + 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ (3 / (d : ℝ)) := by
  intro L
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h2D_pos : (0 : ℝ) < (2 ^ D : ℝ) := by positivity
  set x : ℝ := (N : ℝ) ^ (1 / (d : ℝ)) / (2 ^ D : ℝ)
  have hx_ge2 : (2 : ℝ) ≤ x := by
    have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hdiv : ((D + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      have h12 : ((D + 1 : ℕ) : ℝ) ≤ ((D + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : D + 1 ≤ D + 2)
      have hstep : ((D + 1 : ℕ) : ℝ) * Real.log 2 * (d : ℝ) ≤ (d : ℝ) * ((D + 2 : ℕ) : ℝ) * Real.log 2 := by
        have := mul_le_mul_of_nonneg_right h12 (mul_nonneg hlog2_pos.le hd_pos.le)
        linarith
      exact hstep.trans hlog
    have hexp := Real.exp_le_exp.mpr hdiv
    have hLHS : Real.exp (((D + 1 : ℕ) : ℝ) * Real.log 2) = 2 * (2 ^ D : ℝ) := by
      rw [mul_comm _ (Real.log 2), Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
          Real.rpow_natCast, pow_succ']
    have hRHS : Real.exp (Real.log (N : ℝ) / (d : ℝ)) = (N : ℝ) ^ (1 / (d : ℝ)) := by
      rw [Real.rpow_def_of_pos hN_pos, mul_one_div]
    rw [hLHS, hRHS] at hexp
    exact (le_div_iff₀ h2D_pos).mpr hexp
  have hL_ge1 : 1 ≤ L := by
    have : 2 ≤ L := Nat.le_floor hx_ge2
    omega
  have hL_le : (L : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hL_ge_half : x / 2 ≤ (L : ℝ) := by
    have hlt := Nat.lt_floor_add_one x
    linarith
  have hpow_le : (2 ^ D * L) ^ d ≤ N := by
    have hreal : (((2 ^ D * L) ^ d : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast
      have hbase : (2 : ℝ) ^ D * (L : ℝ) ≤ (N : ℝ) ^ (1 / (d : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hL_le h2D_pos.le
        simpa [x, mul_div_cancel₀ _ h2D_pos.ne'] using this
      calc ((2 : ℝ) ^ D * (L : ℝ)) ^ d
          ≤ ((N : ℝ) ^ (1 / (d : ℝ))) ^ d := pow_le_pow_left₀ (by positivity) hbase d
        _ = (N : ℝ) ^ ((1 / (d : ℝ)) * (d : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
        _ = (N : ℝ) := by rw [one_div_mul_cancel hd_pos.ne', Real.rpow_one]
    exact_mod_cast hreal
  have hLd_ge : (N : ℝ) * Real.exp (-((d : ℝ) * ((D + 1 : ℕ) : ℝ) * Real.log 2)) ≤ (L : ℝ) ^ d := by
    have hbase : (N : ℝ) ^ (1 / (d : ℝ)) * Real.exp (-(((D + 1 : ℕ) : ℝ) * Real.log 2)) ≤ (L : ℝ) := by
      have hex : Real.exp (-(((D + 1 : ℕ) : ℝ) * Real.log 2)) = (2 * (2 ^ D : ℝ))⁻¹ := by
        rw [Real.exp_neg, mul_comm _ (Real.log 2), Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
            Real.rpow_natCast, pow_succ']
      rw [hex]
      have : (N : ℝ) ^ (1 / (d : ℝ)) * (2 * (2 ^ D : ℝ))⁻¹ = x / 2 := by
        unfold x; ring
      rw [this]; exact hL_ge_half
    have hpow := pow_le_pow_left₀ (by positivity) hbase d
    rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hN_pos.le,
        one_div_mul_cancel hd_pos.ne', Real.rpow_one, ← Real.exp_nat_mul] at hpow
    have harg : (d : ℝ) * -(((D + 1 : ℕ) : ℝ) * Real.log 2) = -((d : ℝ) * ((D + 1 : ℕ) : ℝ) * Real.log 2) := by ring
    rwa [harg] at hpow
  have hMT_le : ((d * L ^ 2 + 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ (3 / (d : ℝ)) := by
    have h2D_ge1 : (1 : ℝ) ≤ (2 ^ D : ℝ) := one_le_pow₀ (by norm_num)
    have hL_le_N : (L : ℝ) ≤ (N : ℝ) ^ (1 / (d : ℝ)) :=
      le_trans hL_le (div_le_self (by positivity) h2D_ge1)
    have h1_le_L2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge1
      nlinarith
    have hsq : (L : ℝ) ^ 2 ≤ (N : ℝ) ^ (2 / (d : ℝ)) := by
      calc (L : ℝ) ^ 2 ≤ ((N : ℝ) ^ (1 / (d : ℝ))) ^ 2 := pow_le_pow_left₀ (by positivity) hL_le_N 2
        _ = (N : ℝ) ^ ((1 / (d : ℝ)) * (2 : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_cast
        _ = (N : ℝ) ^ (2 / (d : ℝ)) := by ring_nf
    have hprod : (N : ℝ) ^ (1 / (d : ℝ)) * (N : ℝ) ^ (2 / (d : ℝ)) = (N : ℝ) ^ (3 / (d : ℝ)) := by
      rw [← Real.rpow_add hN_pos]
      congr 1; ring
    push_cast
    calc (d : ℝ) * (L : ℝ) ^ 2 + 1
        ≤ ((d : ℝ) + 1) * (L : ℝ) ^ 2 := by nlinarith
      _ ≤ (N : ℝ) ^ (1 / (d : ℝ)) * (N : ℝ) ^ (2 / (d : ℝ)) :=
          mul_le_mul hd_small hsq (by positivity) (by positivity)
      _ = (N : ℝ) ^ (3 / (d : ℝ)) := hprod
  exact ⟨hL_ge1, hpow_le, hLd_ge, hMT_le⟩

/-- Helper: for any `β ∈ (0, 1)`, choosing `d = ⌊(log N)^β⌋` eventually satisfies
    `1 ≤ d`, `d * (D + 2) * log 2 ≤ log N`, `(d + 1) ≤ N^(1/d)`, and `d ≥ (1/2) * (log N)^β`. -/
private lemma eventually_choose_d (D : ℕ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∀ᶠ N : ℕ in atTop,
      let d := Nat.floor ((Real.log (N : ℝ)) ^ β)
      1 ≤ d ∧ 1 ≤ N ∧
      (d : ℝ) ≤ (Real.log (N : ℝ)) ^ β ∧
      (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ β ≤ (d : ℝ) ∧
      (d : ℝ) * ((D + 2 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) ∧
      (d : ℝ) + 1 ≤ (N : ℝ) ^ (1 / (d : ℝ)) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpowβ : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ β) atTop atTop :=
    (tendsto_rpow_atTop hβ0).comp hlog
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ1
  have hpow1mβ : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ (1 - β)) atTop atTop :=
    (tendsto_rpow_atTop h1mβ).comp hlog
  -- Also `(log N)^(1 - β) / log(log N) → ∞` (or simpler: `(log N)^(1 - β) ≥ 2 * (log N)^((1 - β)/2)`!)
  have hhalf_pos : 0 < (1 - β) / 2 := by linarith
  have hpow_half : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ ((1 - β) / 2)) atTop atTop :=
    (tendsto_rpow_atTop hhalf_pos).comp hlog
  -- Note `log(x) ≤ x / a` for any `a > 0`: specifically `log((log N)^β + 1) ≤ (log N)^((1 - β)/2)` eventually!
  let K : ℝ := ((D + 2 : ℕ) : ℝ) * Real.log 2 + 2
  filter_upwards [eventually_ge_atTop 16, hlog.eventually_ge_atTop 4,
    hpowβ.eventually_ge_atTop 4, hpow1mβ.eventually_ge_atTop K,
    hpow_half.eventually_ge_atTop (4 / ((1 - β) / 2) + 4)] with N hN16 hlog4 hβ4 h1mβK hhalfK
  intro d
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hlog_pos : (0 : ℝ) < Real.log (N : ℝ) := by linarith
  have hd_ge4 : 4 ≤ d := Nat.le_floor hβ4
  have hd1 : 1 ≤ d := by omega
  have hd_le : (d : ℝ) ≤ (Real.log (N : ℝ)) ^ β := Nat.floor_le (by linarith)
  have hd_ge_half : (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ β ≤ (d : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((Real.log (N : ℝ)) ^ β)
    linarith
  have hprod_log : (Real.log (N : ℝ)) ^ β * (Real.log (N : ℝ)) ^ (1 - β) = Real.log (N : ℝ) := by
    rw [← Real.rpow_add hlog_pos, add_sub_cancel, Real.rpow_one]
  have hd_log : (d : ℝ) * ((D + 2 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    calc (d : ℝ) * ((D + 2 : ℕ) : ℝ) * Real.log 2
        = (d : ℝ) * (((D + 2 : ℕ) : ℝ) * Real.log 2) := by ring
      _ ≤ (Real.log (N : ℝ)) ^ β * (Real.log (N : ℝ)) ^ (1 - β) :=
          mul_le_mul hd_le (by linarith) (by positivity) (by positivity)
      _ = Real.log (N : ℝ) := hprod_log
  have hd_small : (d : ℝ) + 1 ≤ (N : ℝ) ^ (1 / (d : ℝ)) := by
    -- Equivalent to `d * log(d + 1) ≤ log N`!
    -- Since `d + 1 ≤ 2 * (log N)^β ≤ 2 * log N`, we bound `log(d + 1)` via `log y ≤ y^ε / ε` for `ε = (1 - β)/2`!
    set ε := (1 - β) / 2
    have hε_pos : 0 < ε := hhalf_pos
    have hdp1_le : (d : ℝ) + 1 ≤ 2 * (Real.log (N : ℝ)) ^ β := by linarith
    have hlog_dp1 : Real.log ((d : ℝ) + 1) ≤ ((2 * (Real.log (N : ℝ)) ^ β) ^ ε) / ε := by
      have h1 : Real.log ((d : ℝ) + 1) ≤ Real.log (2 * (Real.log (N : ℝ)) ^ β) :=
        Real.log_le_log (by positivity) hdp1_le
      have h2 : ε * Real.log (2 * (Real.log (N : ℝ)) ^ β) ≤ (2 * (Real.log (N : ℝ)) ^ β) ^ ε := by
        have hpos : (0 : ℝ) < 2 * (Real.log (N : ℝ)) ^ β := by positivity
        rw [Real.rpow_def_of_pos hpos, mul_comm ε]
        have := Real.add_one_le_exp (Real.log (2 * (Real.log (N : ℝ)) ^ β) * ε)
        linarith
      exact h1.trans ((le_div_iff₀ hε_pos).mpr (by linarith))
    have h2ε_le : (2 : ℝ) ^ ε ≤ 2 := by
      have hε_le1 : ε ≤ 1 := by unfold ε; linarith
      calc (2 : ℝ) ^ ε ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hε_le1
        _ = 2 := Real.rpow_one 2
    have hβε_le : ((Real.log (N : ℝ)) ^ β) ^ ε ≤ (Real.log (N : ℝ)) ^ ε := by
      rw [← Real.rpow_mul hlog_pos.le]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      nlinarith
    have hlog_bound : Real.log ((d : ℝ) + 1) ≤ (Real.log (N : ℝ)) ^ (1 - β) := by
      have hsplit : (Real.log (N : ℝ)) ^ (1 - β) = (Real.log (N : ℝ)) ^ ε * (Real.log (N : ℝ)) ^ ε := by
        rw [← Real.rpow_add hlog_pos]; congr 1; unfold ε; ring
      have hmul : (2 * (Real.log (N : ℝ)) ^ β) ^ ε / ε ≤ (2 / ε) * (Real.log (N : ℝ)) ^ ε := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        have hnum : (2 : ℝ) ^ ε * ((Real.log (N : ℝ)) ^ β) ^ ε ≤ 2 * (Real.log (N : ℝ)) ^ ε :=
          mul_le_mul h2ε_le hβε_le (by positivity) (by norm_num)
        rw [div_eq_mul_inv, div_eq_mul_inv]
        nlinarith [inv_pos.mpr hε_pos]
      have h2ε_small : 2 / ε ≤ (Real.log (N : ℝ)) ^ ε := by
        have h4 : (4 : ℝ) / ε = 2 * (2 / ε) := by ring
        have hpos : (0 : ℝ) < 2 / ε := div_pos (by norm_num) hε_pos
        linarith
      rw [hsplit]
      exact hlog_dp1.trans (hmul.trans (mul_le_mul_of_nonneg_right h2ε_small (by positivity)))
    have hdlog_le : (d : ℝ) * Real.log ((d : ℝ) + 1) ≤ Real.log (N : ℝ) := by
      calc (d : ℝ) * Real.log ((d : ℝ) + 1)
          ≤ (Real.log (N : ℝ)) ^ β * (Real.log (N : ℝ)) ^ (1 - β) :=
            mul_le_mul hd_le hlog_bound (Real.log_nonneg (by linarith)) (by positivity)
        _ = Real.log (N : ℝ) := hprod_log
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    have hdiv : Real.log ((d : ℝ) + 1) ≤ Real.log (N : ℝ) / (d : ℝ) := (le_div_iff₀ hd_pos).mpr (by linarith)
    have hexp := Real.exp_le_exp.mpr hdiv
    rw [Real.exp_log (by positivity), ← mul_one_div, ← Real.rpow_def_of_pos hN_pos] at hexp
    exact hexp
  exact ⟨hd1, hN1, hd_le, hd_ge_half, hd_log, hd_small⟩

/-- **Asymptotic Base Case (`α = 1/2`)**: For every `D ≥ 1`, `HasPolyLower D (2*D+1) (1/2)`. -/
theorem hasPolyLower_base {D : ℕ} (hD : 1 ≤ D) :
    HasPolyLower D (2 * D + 1) (1 / 2 : ℝ) := by
  let C : ℝ := ((D + 1 : ℕ) : ℝ) * Real.log 2 + 6
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [eventually_choose_d D (β := 1 / 2) (by norm_num) (by norm_num)] with N hN
  obtain ⟨hd1, hN1, hd_le, hd_half, hd_log, hd_small⟩ := hN
  set d := Nat.floor ((Real.log (N : ℝ)) ^ (1 / 2 : ℝ))
  obtain ⟨hL1, hpow_le, hLd_ge, hMT_le⟩ := choose_L_bounds hd1 hN1 hd_log hd_small
  set L := Nat.floor ((N : ℝ) ^ (1 / (d : ℝ)) / (2 ^ D : ℝ))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hlog_pos : (0 : ℝ) < Real.log (N : ℝ) := by
    have h1 : (0 : ℝ) < (d : ℝ) * ((D + 2 : ℕ) : ℝ) * Real.log 2 := by
      have : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      positivity
    exact lt_of_lt_of_le h1 hd_log
  have hsp : ((L : ℝ) ^ d) ≤ ((d * L ^ 2 + 1 : ℕ) : ℝ) * (maxPolyFreeCard D (2 * D + 1) ((2 ^ D * L) ^ d) : ℝ) := by
    exact_mod_cast polyFree_base_sphere hD hd1 hL1
  have hmono : (maxPolyFreeCard D (2 * D + 1) ((2 ^ D * L) ^ d) : ℝ) ≤ (maxPolyFreeCard D (2 * D + 1) N : ℝ) :=
    Nat.cast_le.mpr (maxPolyFreeCard_mono_N (by omega) hpow_le)
  have hMT_pos : (0 : ℝ) < ((d * L ^ 2 + 1 : ℕ) : ℝ) := by positivity
  have hN3d : (N : ℝ) ^ (3 / (d : ℝ)) = Real.exp (3 * Real.log (N : ℝ) / (d : ℝ)) := by
    rw [Real.rpow_def_of_pos hN_pos]; congr 1; ring
  have h3_le : 3 * Real.log (N : ℝ) / (d : ℝ) ≤ 6 * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    rw [div_le_iff₀ hd_pos]
    have hsq : (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) = Real.log (N : ℝ) := by
      rw [← Real.rpow_add hlog_pos]; norm_num
    nlinarith
  have hcomb : (N : ℝ) * Real.exp (-C * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) ≤
      (L : ℝ) ^ d / ((d * L ^ 2 + 1 : ℕ) : ℝ) := by
    rw [le_div_iff₀ hMT_pos]
    have h1 : (N : ℝ) * Real.exp (-C * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) * ((d * L ^ 2 + 1 : ℕ) : ℝ) ≤
        (N : ℝ) * Real.exp (-C * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) * Real.exp (6 * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact hMT_le.trans (by rw [hN3d]; exact Real.exp_le_exp.mpr h3_le)
    refine h1.trans (le_trans ?_ hLd_ge)
    rw [mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hN_pos.le
    apply Real.exp_le_exp.mpr
    have hD1 : (d : ℝ) * ((D + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((D + 1 : ℕ) : ℝ) * Real.log 2 * (Real.log (N : ℝ)) ^ (1 / 2 : ℝ) := by
      have : 0 ≤ ((D + 1 : ℕ) : ℝ) * Real.log 2 := by positivity
      nlinarith
    unfold C; linarith
  have hdiv_le : (L : ℝ) ^ d / ((d * L ^ 2 + 1 : ℕ) : ℝ) ≤ (maxPolyFreeCard D (2 * D + 1) N : ℝ) := by
    rw [div_le_iff₀ hMT_pos]
    calc (L : ℝ) ^ d ≤ ((d * L ^ 2 + 1 : ℕ) : ℝ) * (maxPolyFreeCard D (2 * D + 1) ((2 ^ D * L) ^ d) : ℝ) := hsp
      _ ≤ ((d * L ^ 2 + 1 : ℕ) : ℝ) * (maxPolyFreeCard D (2 * D + 1) N : ℝ) :=
          mul_le_mul_of_nonneg_left hmono hMT_pos.le
      _ = (maxPolyFreeCard D (2 * D + 1) N : ℝ) * ((d * L ^ 2 + 1 : ℕ) : ℝ) := mul_comm _ _
  exact hcomb.trans hdiv_le

/-- **Asymptotic Inductive Step (`α ↦ α / (1 + α)`)**:
    `HasPolyLower (2 * D) k α → HasPolyLower D k (α / (1 + α))`! -/
theorem hasPolyLower_step {D k : ℕ} {α : ℝ} (hD : 1 ≤ D) (hk : 2 * D < k)
    (hα0 : 0 < α) (hα1 : α < 1) (hIH : HasPolyLower (2 * D) k α) :
    HasPolyLower D k (α / (1 + α)) := by
  obtain ⟨C₀, hC₀, hev₀⟩ := hIH
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev₀
  let β : ℝ := α / (1 + α)
  have hβ0 : 0 < β := div_pos hα0 (by linarith)
  have hβ1 : β < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  -- Check `M = d * L^2 + 1 → ∞` as `N → ∞`: `M ≥ d ≥ (1/2) * (log N)^β → ∞`!
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpowβ : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ β) atTop atTop :=
    (tendsto_rpow_atTop hβ0).comp hlog
  let C : ℝ := ((D + 1 : ℕ) : ℝ) * Real.log 2 + C₀ * (6 : ℝ) ^ α + Real.log 2
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [eventually_choose_d D hβ0 hβ1, hpowβ.eventually_ge_atTop (2 * (M₀ : ℝ) + 4)] with N hN hbigM
  obtain ⟨hd1, hN1, hd_le, hd_half, hd_log, hd_small⟩ := hN
  set d := Nat.floor ((Real.log (N : ℝ)) ^ β)
  obtain ⟨hL1, hpow_le, hLd_ge, hMT_le⟩ := choose_L_bounds hd1 hN1 hd_log hd_small
  set L := Nat.floor ((N : ℝ) ^ (1 / (d : ℝ)) / (2 ^ D : ℝ))
  set M := d * L ^ 2 + 1
  have hM_ge : M₀ ≤ M := by
    have hd_ge_M0 : (M₀ : ℝ) ≤ (d : ℝ) := by linarith
    have hd_nat : M₀ ≤ d := by exact_mod_cast hd_ge_M0
    have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
    have : d ≤ d * L ^ 2 := Nat.le_mul_of_pos_right d hL2
    omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hlog_pos : (0 : ℝ) < Real.log (N : ℝ) := by
    have h1 : (0 : ℝ) < (d : ℝ) * ((D + 2 : ℕ) : ℝ) * Real.log 2 := by
      have : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      positivity
    exact lt_of_lt_of_le h1 hd_log
  -- Apply IH at `M`:
  have hIH_M := hM₀ M hM_ge
  -- Apply `polyFree_inductive_step`:
  have hstep : (L : ℝ) ^ d * (maxPolyFreeCard (2 * D) k M : ℝ) ≤
      (2 * (M : ℝ)) * (maxPolyFreeCard D k ((2 ^ D * L) ^ d) : ℝ) := by
    exact_mod_cast polyFree_inductive_step hD hk hd1 hL1
  have hmono : (maxPolyFreeCard D k ((2 ^ D * L) ^ d) : ℝ) ≤ (maxPolyFreeCard D k N : ℝ) :=
    Nat.cast_le.mpr (maxPolyFreeCard_mono_N (by omega) hpow_le)
  -- Bound `(log M)^α ≤ 6^α * (log N)^β`:
  have hlogM_le : Real.log (M : ℝ) ≤ 6 * (Real.log (N : ℝ)) ^ (1 - β) := by
    have h1 : Real.log (M : ℝ) ≤ Real.log ((N : ℝ) ^ (3 / (d : ℝ))) :=
      Real.log_le_log hM_pos hMT_le
    rw [Real.log_rpow hN_pos] at h1
    have h2 : (3 / (d : ℝ)) * Real.log (N : ℝ) ≤ 6 * (Real.log (N : ℝ)) ^ (1 - β) := by
      have hdiv : (3 : ℝ) * Real.log (N : ℝ) / (d : ℝ) ≤ 6 * (Real.log (N : ℝ)) ^ (1 - β) := by
        rw [div_le_iff₀ hd_pos]
        have hprod : (Real.log (N : ℝ)) ^ (1 - β) * (Real.log (N : ℝ)) ^ β = Real.log (N : ℝ) := by
          rw [← Real.rpow_add hlog_pos, sub_add_cancel, Real.rpow_one]
        nlinarith
      linarith [show (3 / (d : ℝ)) * Real.log (N : ℝ) = 3 * Real.log (N : ℝ) / (d : ℝ) by ring]
    exact h1.trans h2
  have hpowM : (Real.log (M : ℝ)) ^ α ≤ (6 : ℝ) ^ α * (Real.log (N : ℝ)) ^ β := by
    have h1 : (Real.log (M : ℝ)) ^ α ≤ (6 * (Real.log (N : ℝ)) ^ (1 - β)) ^ α :=
      Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))) hlogM_le hα0.le
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hlog_pos.le] at h1
    have hexp_eq : (1 - β) * α = β := by
      unfold β
      have hne : (1 + α : ℝ) ≠ 0 := by linarith
      field_simp [hne]
      ring
    rwa [hexp_eq] at h1
  -- Assemble the lower bound:
  have h2M_pos : (0 : ℝ) < 2 * (M : ℝ) := by positivity
  have hgoal : (2 * (M : ℝ)) * ((N : ℝ) * Real.exp (-C * (Real.log (N : ℝ)) ^ β)) ≤
      (L : ℝ) ^ d * ((M : ℝ) * Real.exp (-C₀ * (Real.log (M : ℝ)) ^ α)) := by
    have hβ_ge1 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ β := by linarith
    have hexp_cmp : 2 * Real.exp (-C * (Real.log (N : ℝ)) ^ β) ≤
        Real.exp (-((d : ℝ) * ((D + 1 : ℕ) : ℝ) * Real.log 2)) *
        Real.exp (-C₀ * (Real.log (M : ℝ)) ^ α) := by
      have h2e : 2 * Real.exp (-C * (Real.log (N : ℝ)) ^ β) =
          Real.exp (Real.log 2 + (-C * (Real.log (N : ℝ)) ^ β)) := by
        rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      rw [h2e, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hD1 : (d : ℝ) * ((D + 1 : ℕ) : ℝ) * Real.log 2 ≤
          ((D + 1 : ℕ) : ℝ) * Real.log 2 * (Real.log (N : ℝ)) ^ β := by
        have : 0 ≤ ((D + 1 : ℕ) : ℝ) * Real.log 2 := by positivity
        nlinarith
      have hC0 : C₀ * (Real.log (M : ℝ)) ^ α ≤ C₀ * (6 : ℝ) ^ α * (Real.log (N : ℝ)) ^ β := by
        have := mul_le_mul_of_nonneg_left hpowM hC₀.le
        linarith
      have hlog2_le : Real.log 2 ≤ Real.log 2 * (Real.log (N : ℝ)) ^ β := by
        have : 0 < Real.log 2 := Real.log_pos (by norm_num)
        nlinarith
      unfold C
      linarith
    have hmulM := mul_le_mul_of_nonneg_left hexp_cmp (mul_nonneg hM_pos.le hN_pos.le)
    have hstep1 : (2 * (M : ℝ)) * ((N : ℝ) * Real.exp (-C * (Real.log (N : ℝ)) ^ β)) ≤
        ((N : ℝ) * Real.exp (-((d : ℝ) * ((D + 1 : ℕ) : ℝ) * Real.log 2))) *
        ((M : ℝ) * Real.exp (-C₀ * (Real.log (M : ℝ)) ^ α)) := by
      linarith
    exact hstep1.trans (mul_le_mul_of_nonneg_right hLd_ge (by positivity))
  have hchain : (2 * (M : ℝ)) * ((N : ℝ) * Real.exp (-C * (Real.log (N : ℝ)) ^ β)) ≤
      (2 * (M : ℝ)) * (maxPolyFreeCard D k N : ℝ) := by
    calc (2 * (M : ℝ)) * ((N : ℝ) * Real.exp (-C * (Real.log (N : ℝ)) ^ β))
        ≤ (L : ℝ) ^ d * ((M : ℝ) * Real.exp (-C₀ * (Real.log (M : ℝ)) ^ α)) := hgoal
      _ ≤ (L : ℝ) ^ d * (maxPolyFreeCard (2 * D) k M : ℝ) :=
          mul_le_mul_of_nonneg_left hIH_M (by positivity)
      _ ≤ (2 * (M : ℝ)) * (maxPolyFreeCard D k ((2 ^ D * L) ^ d) : ℝ) := hstep
      _ ≤ (2 * (M : ℝ)) * (maxPolyFreeCard D k N : ℝ) :=
          mul_le_mul_of_nonneg_left hmono h2M_pos.le
  exact le_of_mul_le_mul_left hchain h2M_pos

/-- **Rankin's `k = 17` Lower Bound (`1/5` exponent, 100% self-contained in Lean 4!)**:
    `∃ C > 0, ∀ᶠ N, N * exp (-C * (log N)^(1/5)) ≤ r_{17}(N)`. -/
theorem rankin_17_lower :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      (N : ℝ) * Real.exp (-C * (Real.log (N : ℝ)) ^ (1 / 5 : ℝ)) ≤ (maxAPFreeCard 17 N : ℝ) := by
  have h8 : HasPolyLower 8 17 (1 / 2 : ℝ) := hasPolyLower_base (D := 8) (by omega)
  have h4 : HasPolyLower 4 17 (1 / 3 : ℝ) := by
    have h := hasPolyLower_step (D := 4) (k := 17) (α := 1 / 2) (by omega) (by omega) (by norm_num) (by norm_num) h8
    norm_num at h; exact h
  have h2 : HasPolyLower 2 17 (1 / 4 : ℝ) := by
    have h := hasPolyLower_step (D := 2) (k := 17) (α := 1 / 3) (by omega) (by omega) (by norm_num) (by norm_num) h4
    norm_num at h; exact h
  have h1 : HasPolyLower 1 17 (1 / 5 : ℝ) := by
    have h := hasPolyLower_step (D := 1) (k := 17) (α := 1 / 4) (by omega) (by omega) (by norm_num) (by norm_num) h2
    norm_num at h; exact h
  obtain ⟨C, hC, hev⟩ := h1
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev] with N hN
  exact hN.trans (Nat.cast_le.mpr (maxPolyFreeCard_one_le_ap 17 N))

/-! ### 7. Subquarter `r_3 / r_{17}` Separation & Sharp `[3, 16]` Adjacent-Ratio Window -/

/-- **Theorem 1B-i (Quantitative Stretched-Exponential `r_3(N) / r_{17}(N)` Separation)**:
    For **every** `s < 1/4`, there exists `c > 0` such that eventually
      `r_3(N) / r_{17}(N) ≤ exp (-c * (log N)^s)`. -/
theorem ratio_r3_r17_subquarter (s : ℝ) (hs : s < 1 / 4) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      (maxAPFreeCard 3 N : ℝ) / (maxAPFreeCard 17 N : ℝ) ≤
        Real.exp (-c * (Real.log (N : ℝ)) ^ s) := by
  let t : ℝ := max s (9 / 40 : ℝ)
  have ht_gt : (1 / 5 : ℝ) < t := lt_of_lt_of_le (by norm_num : (1 / 5 : ℝ) < 9 / 40) (le_max_right s _)
  have ht_lt : t < 1 / 4 := max_lt hs (by norm_num)
  obtain ⟨c₃, hc₃, hR3⟩ := R3.CheckedQuarter.all_subquarter t ht_lt
  obtain ⟨C₁₇, hC₁₇, hR17⟩ := rankin_17_lower
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hgap : 0 < t - 1 / 5 := sub_pos.mpr ht_gt
  have hpow_gap : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ (t - 1 / 5)) atTop atTop :=
    (tendsto_rpow_atTop hgap).comp hlog
  refine ⟨c₃ / 2, by positivity, ?_⟩
  filter_upwards [hR3, hR17, eventually_ge_atTop 16, hlog.eventually_ge_atTop 2,
    hpow_gap.eventually_ge_atTop (2 * C₁₇ / c₃)] with N h3 h17 hN16 hlog2 hdom
  rw [maxAPFreeCard_three_eq]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have h17_pos : (0 : ℝ) < (maxAPFreeCard 17 N : ℝ) :=
    Nat.cast_pos.mpr (maxAPFreeCard_pos (by omega) (by omega))
  have hlog_pos : (0 : ℝ) < Real.log (N : ℝ) := by linarith
  -- Compare `C₁₇ * (log N)^(1/5) ≤ (c₃ / 2) * (log N)^t`:
  have hC_dom : C₁₇ * (Real.log (N : ℝ)) ^ (1 / 5 : ℝ) ≤ (c₃ / 2) * (Real.log (N : ℝ)) ^ t := by
    have hsplit : (Real.log (N : ℝ)) ^ t = (Real.log (N : ℝ)) ^ (1 / 5 : ℝ) * (Real.log (N : ℝ)) ^ (t - 1 / 5) := by
      rw [← Real.rpow_add hlog_pos]; congr 1; ring
    have h1 : 2 * C₁₇ ≤ c₃ * (Real.log (N : ℝ)) ^ (t - 1 / 5) := by
      have := (div_le_iff₀ hc₃).mp hdom; linarith
    rw [hsplit]
    have hpos5 : (0 : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 / 5 : ℝ) := Real.rpow_nonneg hlog_pos.le _
    nlinarith
  have hpow_st : (Real.log (N : ℝ)) ^ s ≤ (Real.log (N : ℝ)) ^ t :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left s _)
  rw [div_le_iff₀ h17_pos]
  calc (rothNumberNat N : ℝ)
      ≤ (N : ℝ) * Real.exp (-c₃ * (Real.log (N : ℝ)) ^ t) := h3
    _ ≤ Real.exp (-(c₃ / 2) * (Real.log (N : ℝ)) ^ s) *
          ((N : ℝ) * Real.exp (-C₁₇ * (Real.log (N : ℝ)) ^ (1 / 5 : ℝ))) := by
        rw [mul_left_comm, ← Real.exp_add]
        apply mul_le_mul_of_nonneg_left _ hN_pos.le
        apply Real.exp_le_exp.mpr
        nlinarith
    _ ≤ Real.exp (-(c₃ / 2) * (Real.log (N : ℝ)) ^ s) * (maxAPFreeCard 17 N : ℝ) :=
        mul_le_mul_of_nonneg_left h17 (Real.exp_pos _).le

/-- **Theorem 1B-ii (Sharp Lean-Verified Adjacent-Ratio Window `[3, 16]`)**:
    There exists an integer `k ∈ {3, ..., 16}` such that for **every** `s < 1/4`, there exists
    `c > 0` with `r_k(N) / r_{k+1}(N) ≤ exp (-c * (log N)^s)` for infinitely many `N`!
    (In particular, `∀ ε > 0, ∀ N₀, ∃ N ≥ N₀, r_k(N) / r_{k+1}(N) < ε`, proving `liminf = 0`
    inside the narrowed Lean-verified window **`[3, 16]`**!) -/
theorem adjacent_ratio_window_16 :
    ∃ k : ℕ, 3 ≤ k ∧ k ≤ 16 ∧
      ∀ s : ℝ, s < 1 / 4 → ∃ c : ℝ, 0 < c ∧
        ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
          (maxAPFreeCard k N : ℝ) / (maxAPFreeCard (k + 1) N : ℝ) ≤
            Real.exp (-c * (Real.log (N : ℝ)) ^ s) := by
  -- First pick a sequence of exponents `s_m = 1/4 - 1/(4*(m+2))`? Even stronger:
  -- For EVERY fixed `s < 1/4`, if `∃ c_s > 0`, at every large `N` SOME `k ∈ {3..16}` has
  -- `r_k(N)/r_{k+1}(N) ≤ exp(-(c_s / 14) * (log N)^s)`.
  -- To get ONE SINGLE `k ∈ {3..16}` working for ALL `s < 1/4` simultaneously:
  -- Take `s_m = 1/4 - 1 / (8 * (m + 1))` for `m : ℕ` (`s_m ↑ 1/4`); for each `m`, choose `N_m ≥ m`
  -- where `r_3(N_m) / r_{17}(N_m) ≤ exp(-c_m * (log N_m)^{s_m})`, wait — `c_m` depends on `m`!
  -- Even cleaner: for EACH `m`, pick `N_m ≥ m` such that
  -- `r_3(N_m) / r_{17}(N_m) ≤ exp(-(log N_m)^{1/4 - 1/(m+5)})` (since `s' = 1/4 - 1/(2*(m+5))` absorbs any `c > 0` into `1`!!)!
  have hunit : ∀ m : ℕ, ∀ᶠ N : ℕ in atTop,
      (maxAPFreeCard 3 N : ℝ) / (maxAPFreeCard 17 N : ℝ) ≤
        Real.exp (-(Real.log (N : ℝ)) ^ (1 / 4 - 1 / (8 * (m + 1 : ℝ)))) := by
    intro m
    let s₁ : ℝ := 1 / 4 - 1 / (8 * (m + 1 : ℝ))
    let s₂ : ℝ := 1 / 4 - 1 / (16 * (m + 1 : ℝ))
    have hs₂ : s₂ < 1 / 4 := by
      unfold s₂
      have : (0 : ℝ) < 1 / (16 * (m + 1 : ℝ)) := by positivity
      linarith
    obtain ⟨c, hc, hev⟩ := ratio_r3_r17_subquarter s₂ hs₂
    have hgap : 0 < s₂ - s₁ := by
      unfold s₁ s₂
      have hm : (0 : ℝ) < (m + 1 : ℝ) := by positivity
      have : 1 / (16 * (m + 1 : ℝ)) < 1 / (8 * (m + 1 : ℝ)) := by
        apply one_div_lt_one_div_of_lt (by positivity)
        linarith
      linarith
    have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hpow : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ (s₂ - s₁)) atTop atTop :=
      (tendsto_rpow_atTop hgap).comp hlog
    filter_upwards [hev, hlog.eventually_ge_atTop 2, hpow.eventually_ge_atTop (1 / c)] with N hN hlog2 hdom
    refine hN.trans (Real.exp_le_exp.mpr ?_)
    have hlog_pos : (0 : ℝ) < Real.log (N : ℝ) := by linarith
    have hsplit : (Real.log (N : ℝ)) ^ s₂ = (Real.log (N : ℝ)) ^ s₁ * (Real.log (N : ℝ)) ^ (s₂ - s₁) := by
      rw [← Real.rpow_add hlog_pos]; congr 1; ring
    have h1 : 1 ≤ c * (Real.log (N : ℝ)) ^ (s₂ - s₁) := by
      have := (div_le_iff₀ hc).mp hdom; linarith
    rw [hsplit]
    have hpos1 : (0 : ℝ) ≤ (Real.log (N : ℝ)) ^ s₁ := Real.rpow_nonneg hlog_pos.le _
    nlinarith
  -- Telescoping product: for any `N ≥ 1`, `∏_{j=0}^{13} r_{3+j}(N) / r_{4+j}(N) = r_3(N) / r_{17}(N)`!
  have htele : ∀ N : ℕ, 1 ≤ N →
      ∏ j ∈ Finset.range 14, ((maxAPFreeCard (3 + j) N : ℝ) / (maxAPFreeCard (3 + j + 1) N : ℝ)) =
        (maxAPFreeCard 3 N : ℝ) / (maxAPFreeCard 17 N : ℝ) := by
    intro N hN
    have hpos : ∀ j : ℕ, (maxAPFreeCard (3 + j) N : ℝ) ≠ 0 := fun j =>
      (Nat.cast_pos.mpr (maxAPFreeCard_pos (by omega) hN)).ne'
    have hgen : ∀ n : ℕ,
        ∏ j ∈ Finset.range n, ((maxAPFreeCard (3 + j) N : ℝ) / (maxAPFreeCard (3 + j + 1) N : ℝ)) =
          (maxAPFreeCard 3 N : ℝ) / (maxAPFreeCard (3 + n) N : ℝ) := by
      intro n
      induction n with
      | zero => simp [div_self (hpos 0)]
      | succ n ih =>
        rw [Finset.prod_range_succ, ih]
        have hne := hpos n
        rw [show 3 + (n + 1) = 3 + n + 1 by omega]
        field_simp [hne]
    simpa using hgen 14
  -- Therefore, for every `m : ℕ` and `N₀ : ℕ`, there exists `N ≥ N₀` and `j ∈ range 14` with
  -- `r_{3+j}(N) / r_{4+j}(N) ≤ exp(-(1/14) * (log N)^(1/4 - 1/(8*(m+1))))`!
  have hstep : ∀ m : ℕ, ∃ j : Fin 14, ∃ N : ℕ, m ≤ N ∧
      (maxAPFreeCard (3 + j.1) N : ℝ) / (maxAPFreeCard (3 + j.1 + 1) N : ℝ) ≤
        Real.exp (-(1 / 14 : ℝ) * (Real.log (N : ℝ)) ^ (1 / 4 - 1 / (8 * (m + 1 : ℝ)))) := by
    intro m
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hunit m)
    let N := max (max N₁ m) 2
    have hN_ge1 : 1 ≤ N := by omega
    have hN_ge_m : m ≤ N := le_trans (le_max_right N₁ m) (le_max_left _ _)
    have hbound := hN₁ N (le_trans (le_max_left N₁ m) (le_max_left _ _))
    -- By pigeonhole over `j ∈ Finset.range 14`, at least one factor is `≤ (RHS)^(1/14)`!
    by_contra hall
    push_neg at hall
    have hprod_gt : Real.exp (-(Real.log (N : ℝ)) ^ (1 / 4 - 1 / (8 * (m + 1 : ℝ)))) <
        ∏ j ∈ Finset.range 14, ((maxAPFreeCard (3 + j) N : ℝ) / (maxAPFreeCard (3 + j + 1) N : ℝ)) := by
      have h14 : Real.exp (-(Real.log (N : ℝ)) ^ (1 / 4 - 1 / (8 * (m + 1 : ℝ)))) =
          ∏ _j ∈ Finset.range 14, Real.exp (-(1 / 14 : ℝ) * (Real.log (N : ℝ)) ^ (1 / 4 - 1 / (8 * (m + 1 : ℝ)))) := by
        rw [Finset.prod_const, Finset.card_range, ← Real.exp_nat_mul]
        congr 1; push_cast; ring
      rw [h14]
      have hprod_lt : ∀ n : ℕ, 0 < n → ∀ f g : ℕ → ℝ,
          (∀ j < n, 0 < f j ∧ f j < g j) →
          ∏ j ∈ Finset.range n, f j < ∏ j ∈ Finset.range n, g j := by
        intro n hn f g hfg
        induction n with
        | zero => omega
        | succ k ih =>
          rw [Finset.prod_range_succ, Finset.prod_range_succ]
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · simp [(hfg 0 (by omega)).2]
          · have hlt := ih hk (fun j hj => hfg j (by omega))
            have hpos_f : 0 < ∏ j ∈ Finset.range k, f j :=
              Finset.prod_pos (fun j hj => (hfg j (by have := Finset.mem_range.mp hj; omega)).1)
            have hk_lt := hfg k (by omega)
            calc (∏ j ∈ Finset.range k, f j) * f k
                < (∏ j ∈ Finset.range k, g j) * f k := mul_lt_mul_of_pos_right hlt hk_lt.1
              _ < (∏ j ∈ Finset.range k, g j) * g k :=
                  mul_lt_mul_of_pos_left hk_lt.2 (lt_trans hpos_f hlt)
      exact hprod_lt 14 (by omega) _ _ (fun j hj => ⟨Real.exp_pos _, hall ⟨j, hj⟩ N hN_ge_m⟩)
    rw [htele N hN_ge1] at hprod_gt
    linarith
  choose jf Nf hNf_ge hNf_bound using hstep
  -- By infinite pigeonhole on `jf : ℕ → Fin 14`, some `j₀ : Fin 14` occurs for infinitely many `m`!
  have hinf : ∃ j₀ : Fin 14, ∀ M : ℕ, ∃ m ≥ M, jf m = j₀ := by
    by_contra hnone
    push_neg at hnone
    choose B hB using hnone
    let Mmax := (Finset.univ : Finset (Fin 14)).sup B + 1
    have hlt := hB (jf Mmax) Mmax (Nat.le_succ_of_le (Finset.le_sup (f := B) (Finset.mem_univ _)))
    exact hlt rfl
  obtain ⟨j₀, hj₀⟩ := hinf
  refine ⟨3 + j₀.1, by omega, by have := j₀.2; omega, ?_⟩
  intro s hs
  refine ⟨1 / 14, by norm_num, ?_⟩
  intro N₀
  -- Pick `m ≥ max N₀ m_s` with `jf m = j₀` and `1/4 - 1/(8*(m+1)) ≥ s`!
  have harch : ∃ m₁ : ℕ, s ≤ 1 / 4 - 1 / (8 * (m₁ + 1 : ℝ)) := by
    have hgap : 0 < 1 / 4 - s := sub_pos.mpr hs
    obtain ⟨m₁, hm₁⟩ := exists_nat_gt (1 / (8 * (1 / 4 - s)))
    refine ⟨m₁, ?_⟩
    have hm_pos : (0 : ℝ) < 8 * (m₁ + 1 : ℝ) := by positivity
    have hdiv : 1 / (8 * (m₁ + 1 : ℝ)) ≤ 1 / 4 - s := by
      rw [div_le_iff₀ hm_pos]
      have h1 : 1 / (8 * (1 / 4 - s)) < (m₁ + 1 : ℝ) := lt_trans hm₁ (by linarith)
      have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 8 * (1 / 4 - s))).mp h1
      linarith
    linarith
  obtain ⟨m₁, hm₁⟩ := harch
  obtain ⟨m, hm_ge, hm_j⟩ := hj₀ (max (max N₀ m₁) 3)
  have hN_ge : N₀ ≤ Nf m := le_trans (le_trans (le_max_left N₀ m₁) (le_max_left _ _)) (le_trans hm_ge (hNf_ge m))
  have hN_ge3 : 3 ≤ Nf m := le_trans (le_max_right _ _) (le_trans hm_ge (hNf_ge m))
  refine ⟨Nf m, hN_ge, ?_⟩
  have hb := hNf_bound m
  rw [hm_j] at hb
  refine hb.trans (Real.exp_le_exp.mpr ?_)
  have hlog_ge1 : (1 : ℝ) ≤ Real.log ((Nf m : ℕ) : ℝ) := by
    have h3 : (3 : ℝ) ≤ (Nf m : ℝ) := by exact_mod_cast hN_ge3
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hle := Real.log_le_log (Real.exp_pos 1) (le_trans he.le h3)
    rwa [Real.log_exp] at hle
  have hexp_le : s ≤ 1 / 4 - 1 / (8 * (m + 1 : ℝ)) := by
    refine hm₁.trans ?_
    have hm1_le : (m₁ : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast le_trans (le_trans (le_max_right N₀ m₁) (le_max_left _ _)) hm_ge
    have hdiv : 1 / (8 * (m + 1 : ℝ)) ≤ 1 / (8 * (m₁ + 1 : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have hpow_mono := Real.rpow_le_rpow_of_exponent_le hlog_ge1 hexp_le
  nlinarith

/-- **Corollary (Zero `liminf` inside `[3, 16]`)**:
    `∃ k ∈ [3, 16], ∀ ε > 0, ∀ N₀, ∃ N ≥ N₀, r_k(N) / r_{k+1}(N) < ε`. -/
theorem adjacent_ratio_window_16_liminf_zero :
    ∃ k : ℕ, 3 ≤ k ∧ k ≤ 16 ∧
      ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧
        (maxAPFreeCard k N : ℝ) / (maxAPFreeCard (k + 1) N : ℝ) < ε := by
  obtain ⟨k, hk3, hk16, hq⟩ := adjacent_ratio_window_16
  refine ⟨k, hk3, hk16, ?_⟩
  intro ε hε N₀
  obtain ⟨c, hc, hinf⟩ := hq (1 / 8 : ℝ) (by norm_num)
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ (1 / 8 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hlog
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hpow.eventually_gt_atTop (Real.log (1 / ε) / c))
  obtain ⟨N, hN_ge, hbound⟩ := hinf (max N₀ N₁)
  refine ⟨N, le_trans (le_max_left _ _) hN_ge, lt_of_le_of_lt hbound ?_⟩
  have hgt : Real.log (1 / ε) < c * (Real.log (N : ℝ)) ^ (1 / 8 : ℝ) := by
    have := (div_lt_iff₀ hc).mp (hN₁ N (le_trans (le_max_right _ _) hN_ge)); linarith
  have hneg : -c * (Real.log (N : ℝ)) ^ (1 / 8 : ℝ) < Real.log ε := by
    rw [one_div, Real.log_inv] at hgt
    linarith
  have hexp := Real.exp_lt_exp.mpr hneg
  rwa [Real.exp_log hε] at hexp

end SubquarterConsequences

