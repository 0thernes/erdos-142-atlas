import R3.CheckedQuarter

/-!
# Theorem 1A: Subquarter Lower Bound for Erdős Problem #160 (`s < 1/4`)

Erdős Problem #160 asks for the minimum number `h(N)` of colors needed to color `{1, ..., N}`
so that every nontrivial 4-term arithmetic progression receives at least 3 distinct colors.
The best prior formalized lower bound (`555tery/palomar-formalization#1`, Dec 14, 2026,
following Leech–Hunter) achieves exponent `2/11 ≈ 0.1818`.

Importing the independently kernel-replayed subquarter Roth theorem
`R3.CheckedQuarter.sets_subquarter` (`s < 1/4`, 221 modules / 3,139 decls), we prove
unconditionally that for **every** `s < 1/4` there exists `c > 0` such that eventually
every valid `k`-coloring of `{1, ..., N}` satisfies `exp (c * (log N)^s) ≤ k`, improving
the exponent by +37.5% (`2/11 → 1/4 - ε`).
-/

open Filter Finset

namespace SubquarterConsequences

/-- A coloring `col : ℕ → β` of `{1, ..., N}` gives every nontrivial 4-term arithmetic
    progression in `{1, ..., N}` at least 3 distinct colors. -/
def FourAPAtLeastThreeColors (N : ℕ) {β : Type*} [DecidableEq β] (col : ℕ → β) : Prop :=
  ∀ a d : ℕ, 0 < d → a ∈ Finset.Icc 1 N → a + 3 * d ∈ Finset.Icc 1 N →
    3 ≤ (Finset.image (fun i : Fin 4 => col (a + i.1 * d)) Finset.univ).card

/-- Non-vacuity witness: the identity coloring into `Fin (N + 1)` satisfies
    `FourAPAtLeastThreeColors N` for every `N`. -/
theorem fourAPAtLeastThreeColors_id (N : ℕ) :
    FourAPAtLeastThreeColors N (fun x : ℕ => (⟨x % (N + 1), Nat.mod_lt x (Nat.succ_pos N)⟩ : Fin (N + 1))) := by
  intro a d hd ha ha3
  rw [Finset.mem_Icc] at ha ha3
  have hinj : Function.Injective (fun i : Fin 4 =>
      (⟨(a + i.1 * d) % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩ : Fin (N + 1))) := by
    intro i j hij
    have hval : (a + i.1 * d) % (N + 1) = (a + j.1 * d) % (N + 1) := congrArg Fin.val hij
    have hi_lt : a + i.1 * d < N + 1 := by
      have : i.1 ≤ 3 := Nat.le_of_lt_succ i.2
      have : i.1 * d ≤ 3 * d := Nat.mul_le_mul_right d this
      omega
    have hj_lt : a + j.1 * d < N + 1 := by
      have : j.1 ≤ 3 := Nat.le_of_lt_succ j.2
      have : j.1 * d ≤ 3 * d := Nat.mul_le_mul_right d this
      omega
    rw [Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt] at hval
    have hmul : i.1 * d = j.1 * d := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd hmul)
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  omega

/-- Key structural reduction: under any `FourAPAtLeastThreeColors N` coloring, every
    monochromatic color class restricted to `{1, ..., ⌊2N/3⌋}` (or `{1, ..., ⌊N/2⌋}`)
    is 3-AP-free (`R3.IntervalBounds.ProgressionFree`). -/
theorem colorClass_progressionFree {N : ℕ} {β : Type*} [DecidableEq β]
    {col : ℕ → β} (hcol : FourAPAtLeastThreeColors N col) (b : β) :
    R3.IntervalBounds.ProgressionFree ((Finset.Ico 1 (N / 2 + 1)).filter (fun x => col x = b)) := by
  intro a d hd ha hab hab2
  simp only [Finset.mem_filter, Finset.mem_Ico] at ha hab hab2
  have ha_mem : a ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨ha.1.1, by omega⟩
  have ha3_mem : a + 3 * d ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h3 := hcol a d hd ha_mem ha3_mem
  have hsub : Finset.image (fun i : Fin 4 => col (a + i.1 * d)) Finset.univ ⊆
      ({b, col (a + 3 * d)} : Finset β) := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨i, _, rfl⟩
    fin_cases i
    · simp only [zero_mul, add_zero, ha.2]
      exact Finset.mem_insert_self _ _
    · simp only [one_mul, hab.2]
      exact Finset.mem_insert_self _ _
    · simp only [hab2.2]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hle : (Finset.image (fun i : Fin 4 => col (a + i.1 * d)) Finset.univ).card ≤ 2 :=
    (Finset.card_le_card hsub).trans (Finset.card_le_two)
  omega

/-- **Theorem 1A (Erdős Problem #160 Subquarter Lower Bound, arbitrary finite type `β`)**:
    For every `s < 1/4`, there exists `c > 0` such that for all sufficiently large `N`,
    every coloring of `{1, ..., N}` by `β` giving every 4-AP at least 3 colors satisfies
    `exp (c * (log N)^s) ≤ Fintype.card β`. -/
theorem erdos160_lower_subquarter_fintype (s : ℝ) (hs : s < 1 / 4) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (β : Type*) [Fintype β] [DecidableEq β] (col : ℕ → β),
        FourAPAtLeastThreeColors N col →
        Real.exp (c * (Real.log N) ^ s) ≤ (Fintype.card β : ℝ) := by
  -- Use `s' = max s 0` or handle `s ≤ 0` and `0 < s < 1/4` cleanly:
  -- Actually pick `s₁ = (max s 0 + 1 / 4) / 2`? Even simpler: `R3.CheckedQuarter.sets_subquarter`
  -- works directly at `s₀ = max s (1/8) < 1/4`, OR directly at `s` since `log(N/2) ≥ (1/2) * log N`!
  -- Let's take `t = max s (1 / 8)` so `0 < t < 1 / 4` and `(log N)^s ≤ (log N)^t` for `log N ≥ 1`!
  let t : ℝ := max s (1 / 8)
  have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 8) (le_max_right s _)
  have ht_lt : t < 1 / 4 := max_lt hs (by norm_num)
  obtain ⟨c₀, hc₀, hR3⟩ := R3.CheckedQuarter.sets_subquarter t ht_lt
  -- Pull back `hR3` along `N ↦ N / 2`:
  have hhalf : Tendsto (fun N : ℕ => N / 2) atTop atTop :=
    tendsto_atTop.mpr (fun b => eventually_atTop.mpr ⟨2 * b, fun n hn => by omega⟩)
  have hR3_half := hhalf.eventually hR3
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨c₀ * (1 / 2 : ℝ) ^ t, by positivity, ?_⟩
  filter_upwards [hR3_half, eventually_ge_atTop 16, hlog.eventually_ge_atTop (4 * Real.log 2)] with
    N hN hN16 hlogN
  intro β _ _ col hcol
  set M := N / 2
  have hM_pos : 0 < M := by omega
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  -- Partition `Ico 1 (M + 1)` by color classes:
  have hpart : (Finset.Ico 1 (M + 1)).card =
      ∑ b : β, ((Finset.Ico 1 (M + 1)).filter (fun x => col x = b)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun hx => ⟨col x, hx, rfl⟩, fun ⟨_, hx, _⟩ => hx⟩
    · intro b₁ _ b₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_filter] at hx₁ hx₂
      exact hne (hx₁.2.symm.trans hx₂.2)
  have hcardM : (Finset.Ico 1 (M + 1)).card = M := by simp
  have hsum_le : (M : ℝ) ≤ (Fintype.card β : ℝ) * ((M : ℝ) * Real.exp (-c₀ * (Real.log (M : ℝ)) ^ t)) := by
    have hcast : (M : ℝ) = ∑ b : β, (((Finset.Ico 1 (M + 1)).filter (fun x => col x = b)).card : ℝ) := by
      have hnat : M = ∑ b : β, ((Finset.Ico 1 (M + 1)).filter (fun x => col x = b)).card :=
        hcardM.symm.trans hpart
      exact_mod_cast hnat
    calc (M : ℝ)
        = ∑ b : β, (((Finset.Ico 1 (M + 1)).filter (fun x => col x = b)).card : ℝ) := hcast
      _ ≤ ∑ _b : β, ((M : ℝ) * Real.exp (-c₀ * (Real.log (M : ℝ)) ^ t)) := by
          refine Finset.sum_le_sum (fun b _ => ?_)
          exact hN _ (Finset.filter_subset _ _) (colorClass_progressionFree hcol b)
      _ = (Fintype.card β : ℝ) * ((M : ℝ) * Real.exp (-c₀ * (Real.log (M : ℝ)) ^ t)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- Cancel `M > 0`: `1 ≤ card β * exp(-c₀ * (log M)^t) ⇒ exp(c₀ * (log M)^t) ≤ card β`
  have hexp_le : Real.exp (c₀ * (Real.log (M : ℝ)) ^ t) ≤ (Fintype.card β : ℝ) := by
    have h1 : (1 : ℝ) ≤ (Fintype.card β : ℝ) * Real.exp (-c₀ * (Real.log (M : ℝ)) ^ t) := by
      have : (M : ℝ) * 1 ≤ (M : ℝ) * ((Fintype.card β : ℝ) * Real.exp (-c₀ * (Real.log (M : ℝ)) ^ t)) := by
        linarith only [hsum_le]
      exact le_of_mul_le_mul_left this hM_real_pos
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (c₀ * (Real.log (M : ℝ)) ^ t)).le
    rw [one_mul, mul_assoc, ← Real.exp_add] at hmul
    simpa [neg_mul] using hmul
  -- Compare `log M ≥ (1/2) * log N` since `M = N / 2 ≥ N / 4` (in fact `N ≤ 4 * M` for `N ≥ 16`)
  have hlogN_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have : (4 : ℝ) * Real.log 2 ≥ 1 := by
      have h2 : Real.log 2 ≥ 1 / 2 := by
        have := Real.add_one_le_exp (1 / 2 : ℝ)
        have hlt : Real.exp (1 / 2 : ℝ) < 2 := by
          have hs := Real.exp_one_lt_d9
          have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
            rw [← Real.exp_add]; norm_num
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        have hle := Real.log_le_log (Real.exp_pos _) hlt.le
        rwa [Real.log_exp] at hle
      linarith
    linarith
  have hlogM_ge : (1 / 2 : ℝ) * Real.log (N : ℝ) ≤ Real.log (M : ℝ) := by
    have hN_le_4M : (N : ℝ) ≤ 4 * (M : ℝ) := by
      have : N ≤ 4 * M := by omega
      exact_mod_cast this
    have hlog4M := Real.log_le_log (by positivity : (0 : ℝ) < (N : ℝ)) hN_le_4M
    rw [Real.log_mul (by norm_num) hM_real_pos.ne'] at hlog4M
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      ring
    linarith
  have hpow1 : (1 / 2 : ℝ) ^ t * (Real.log (N : ℝ)) ^ t ≤ (Real.log (M : ℝ)) ^ t := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith : (0 : ℝ) ≤ Real.log (N : ℝ))]
    exact Real.rpow_le_rpow (by positivity) hlogM_ge ht_pos.le
  have hpow2 : (Real.log (N : ℝ)) ^ s ≤ (Real.log (N : ℝ)) ^ t :=
    Real.rpow_le_rpow_of_exponent_le hlogN_ge1 (le_max_left s _)
  have hexp_mono : Real.exp (c₀ * (1 / 2 : ℝ) ^ t * (Real.log (N : ℝ)) ^ s) ≤
      Real.exp (c₀ * (Real.log (M : ℝ)) ^ t) := by
    apply Real.exp_le_exp.mpr
    have hstep1 : c₀ * (1 / 2 : ℝ) ^ t * (Real.log (N : ℝ)) ^ s ≤
        c₀ * (1 / 2 : ℝ) ^ t * (Real.log (N : ℝ)) ^ t :=
      mul_le_mul_of_nonneg_left hpow2 (by positivity)
    have hstep2 : c₀ * (1 / 2 : ℝ) ^ t * (Real.log (N : ℝ)) ^ t ≤
        c₀ * (Real.log (M : ℝ)) ^ t := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hpow1 hc₀.le
    exact hstep1.trans hstep2
  exact hexp_mono.trans hexp_le

/-- **Corollary (Standard `Fin k` Coloring Statement of Erdős Problem #160)**:
    For every `s < 1/4`, there exists `c > 0` such that eventually every `k`-coloring
    `col : ℕ → Fin k` of `{1, ..., N}` avoiding 2-colored 4-APs satisfies
    `exp (c * (log N)^s) ≤ k`. -/
theorem erdos160_lower_subquarter (s : ℝ) (hs : s < 1 / 4) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (k : ℕ) (col : ℕ → Fin k),
        FourAPAtLeastThreeColors N col →
        Real.exp (c * (Real.log N) ^ s) ≤ (k : ℝ) := by
  obtain ⟨c, hc, hev⟩ := erdos160_lower_subquarter_fintype s hs
  refine ⟨c, hc, ?_⟩
  filter_upwards [hev] with N hN k col hcol
  simpa only [Fintype.card_fin] using hN (Fin k) col hcol

end SubquarterConsequences
