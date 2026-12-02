/-
SPDX-License-Identifier: Apache-2.0
Grok seat (Lean CI lane), 2 Dec 2026 PT. AI-assisted; kernel-checked, not peer-reviewed.

GrokProp58.lean : P1 Proposition 5.8 (and Corollary 5.9 consequence) formalized from explicit
analytic upper and lower hypotheses on `r_3(N)` and `r_m(N)`:
* `prop5_8_general`: general stretched-exponential comparison with any eventually positive,
  subpolynomial-in-`log N` loss factor `L(N)` and `1 / n < θ`;
* `rpow_log_log_pos`, `rpow_log_log_le_rpow_log`: every real power `(log log N)^α` is eventually
  positive and subpolynomial in `log N`, discharging Raghavan's `(log log N)^(1/6)` loss;
* `ceil_log2_gt_t_iff`: exact integer threshold `2^t < m ↔ t < Nat.clog 2 m` (giving `m ≥ 65`,
  `m ≥ 513`, `m ≥ 4097` for `θ = 1/6, 1/9, 1/12`);
* `prop5_8_raghavan` (→ `Stmt_Prop5_8`), `cor5_9_raghavan` (→ `Stmt_Cor5_9`),
  `prop5_8_bloom_sisask`, `prop5_8_kelley_meka`.

Axioms: propext, Classical.choice, Quot.sound (no sorry, no native_decide).
-/
import GrokCor59

open Filter Topology

namespace GrokStmt

open FV142B

/-- Monotonicity of `maxCard` in progression length `k` (for `k₁ ≥ 2`): every `k₁`-AP-free set is
also `k₂`-AP-free when `k₁ ≤ k₂`. -/
theorem maxCard_mono_k {k₁ k₂ N : ℕ} (hk₁ : 2 ≤ k₁) (hle : k₁ ≤ k₂) :
    maxCard k₁ N ≤ maxCard k₂ N := by
  classical
  rw [maxCard_eq_extremalNumber hk₁, maxCard_eq_extremalNumber (le_trans hk₁ hle)]
  unfold OAI.extremalNumber
  apply Finset.sup_le
  intro S hS
  rw [Finset.mem_filter, Finset.mem_powerset] at hS
  apply Finset.le_sup (f := Finset.card)
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨hS.1, fun ⟨a, d, hd, hall⟩ => hS.2 ⟨a, d, hd, fun i hi => hall i (lt_of_lt_of_le hi hle)⟩⟩

/-- Exact integer threshold for `⌈log₂ m⌉`: `2 ^ t < m ↔ t < Nat.clog 2 m`. -/
theorem ceil_log2_gt_t_iff (t m : ℕ) : 2 ^ t < m ↔ t < Nat.clog 2 m := by
  rw [← not_le, ← not_le, Nat.clog_le_iff_le_pow (by decide : 1 < 2)]

/-- Threshold `m ≥ 65` gives `⌈log₂ m⌉ ≥ 7` (for Raghavan's `θ = 1/6`). -/
theorem clog2_ge_seven {m : ℕ} (hm : 65 ≤ m) : 7 ≤ Nat.clog 2 m := by
  have h : 6 < Nat.clog 2 m := (ceil_log2_gt_t_iff 6 m).mp (by omega)
  omega

/-- Threshold `m ≥ 513` gives `⌈log₂ m⌉ ≥ 10` (for Bloom–Sisask's `θ = 1/9`). -/
theorem clog2_ge_ten {m : ℕ} (hm : 513 ≤ m) : 10 ≤ Nat.clog 2 m := by
  have h : 9 < Nat.clog 2 m := (ceil_log2_gt_t_iff 9 m).mp (by omega)
  omega

/-- Threshold `m ≥ 4097` gives `⌈log₂ m⌉ ≥ 13` (for Kelley–Meka's `θ = 1/12`). -/
theorem clog2_ge_thirteen {m : ℕ} (hm : 4097 ≤ m) : 13 ≤ Nat.clog 2 m := by
  have h : 12 < Nat.clog 2 m := (ceil_log2_gt_t_iff 12 m).mp (by omega)
  omega

/-- Any real power `(log log N)^α` is eventually strictly positive. -/
theorem rpow_log_log_pos (α : ℝ) :
    ∀ᶠ N : ℕ in atTop, 0 < (Real.log (Real.log (N : ℝ))) ^ α := by
  have hLL : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hLL.eventually_gt_atTop 0] with N hN
  exact Real.rpow_pos_of_pos hN α

/-- Any real power `(log log N)^α` is eventually dominated by `(log N)^δ` for every `δ > 0`. -/
theorem rpow_log_log_le_rpow_log (α : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (Real.log (Real.log (N : ℝ))) ^ α ≤ (Real.log (N : ℝ)) ^ δ := by
  let A : ℝ := max α 1
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right α 1)
  have hαA : α ≤ A := le_max_left α 1
  let γ : ℝ := δ / (2 * A)
  have hγpos : 0 < γ := div_pos hδ (by positivity)
  have hL : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLL : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hL
  filter_upwards [hL.eventually_gt_atTop 0, hLL.eventually_gt_atTop 1,
    hLL.eventually_ge_atTop (|Real.log γ| / γ)] with N hLx hLL1 hLLbig
  set x : ℝ := Real.log (N : ℝ)
  set y : ℝ := Real.log x
  have hypos : 0 < y := lt_trans zero_lt_one hLL1
  have hlogy_pos : 0 < Real.log y := Real.log_pos hLL1
  have hγy_pos : 0 < γ * y := mul_pos hγpos hypos
  have hlog_sub : Real.log (γ * y) ≤ γ * y - 1 := Real.log_le_sub_one_of_pos hγy_pos
  rw [Real.log_mul hγpos.ne' hypos.ne'] at hlog_sub
  have hγy_ge : |Real.log γ| ≤ γ * y := by
    have := (div_le_iff₀ hγpos).mp hLLbig
    linarith
  have hneg_le : -Real.log γ ≤ |Real.log γ| := neg_le_abs (Real.log γ)
  have hlogy_le : Real.log y ≤ (2 * γ) * y := by linarith
  have h2γA : A * (2 * γ) = δ := by
    dsimp only [γ]
    field_simp [hApos.ne']
  have hA_bound : A * Real.log y ≤ δ * y := by
    calc A * Real.log y
        ≤ A * ((2 * γ) * y) := mul_le_mul_of_nonneg_left hlogy_le hApos.le
      _ = (A * (2 * γ)) * y := by ring
      _ = δ * y := by rw [h2γA]
  have hα_bound : α * Real.log y ≤ δ * y :=
    le_trans (mul_le_mul_of_nonneg_right hαA hlogy_pos.le) hA_bound
  rw [Real.rpow_def_of_pos hypos, Real.rpow_def_of_pos hLx]
  apply Real.exp_le_exp.mpr
  linarith

/-- Constant `1` is eventually bounded by `(log N)^δ` for every `δ > 0`. -/
theorem one_le_rpow_log {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ δ := by
  have hL : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hL.eventually_ge_atTop 1] with N hN
  exact Real.one_le_rpow hN hδ.le

/-- **General P1 Proposition 5.8.** If `r_3(N) ≤ N exp(-c (log N)^θ / L(N))` with `c > 0`, `θ > 0`,
and `L(N) > 0` subpolynomial in `log N`, while `r_m(N) ≥ N exp(-C (log N)^(1/n))` with `1/n < θ`,
then `r_3(N) / r_m(N) → 0`. -/
theorem prop5_8_general {m n : ℕ} {θ c C : ℝ} {L : ℕ → ℝ}
    (hθ : 0 < θ) (hc : 0 < c) (hgap : 1 / (n : ℝ) < θ)
    (hLpos : ∀ᶠ N : ℕ in atTop, 0 < L N)
    (hLsub : ∀ δ > (0 : ℝ), ∀ᶠ N : ℕ in atTop, L N ≤ (Real.log (N : ℝ)) ^ δ)
    (upper : ∀ᶠ N : ℕ in atTop,
      (maxCard 3 N : ℝ) ≤ (N : ℝ) * Real.exp (-c * (Real.log (N : ℝ)) ^ θ / L N))
    (lower : ∀ᶠ N : ℕ in atTop,
      (N : ℝ) * Real.exp (-C * (Real.log (N : ℝ)) ^ (1 / (n : ℝ))) ≤ (maxCard m N : ℝ)) :
    Tendsto (fun N => (maxCard 3 N : ℝ) / maxCard m N) atTop (𝓝 0) := by
  let b : ℝ := 1 / (n : ℝ)
  let δ : ℝ := min (θ / 2) ((θ - b) / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hθδ_pos : 0 < θ - δ := by
    have : δ ≤ θ / 2 := min_le_left _ _
    linarith
  have hb_lt : b < θ - δ := by
    have : δ ≤ (θ - b) / 2 := min_le_right _ _
    linarith
  have hlogs : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hgap_tendsto : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ ((θ - δ) - b)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hb_lt)).comp hlogs
  have hdecay :
      Tendsto (fun N : ℕ => Real.exp (-(c / 2) * (Real.log (N : ℝ)) ^ (θ - δ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos (half_pos hc))
        ((tendsto_rpow_atTop hθδ_pos).comp hlogs))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdecay
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [upper, lower, hLpos, hLsub δ hδ, eventually_ge_atTop 2,
    hgap_tendsto.eventually_ge_atTop (C / (c / 2))] with N hu hl hLp hLs hN hgapN
  let x : ℝ := Real.log (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hx : 0 < x := Real.log_pos hN1
  have hhalf : 0 < c / 2 := half_pos hc
  have hLdiv : c * x ^ (θ - δ) ≤ c * x ^ θ / L N := by
    rw [le_div_iff₀ hLp]
    calc c * x ^ (θ - δ) * L N
        ≤ c * x ^ (θ - δ) * x ^ δ :=
          mul_le_mul_of_nonneg_left hLs (by positivity)
      _ = c * (x ^ (θ - δ) * x ^ δ) := by ring
      _ = c * x ^ θ := by rw [← Real.rpow_add hx]; congr 2; ring
  have hneg_div : -c * x ^ θ / L N ≤ -c * x ^ (θ - δ) := by
    rw [neg_mul, neg_div]
    linarith
  have hrel : C ≤ (c / 2) * x ^ ((θ - δ) - b) := by
    have := (div_le_iff₀ hhalf).mp hgapN
    linarith
  have habsorbed : C * x ^ b ≤ (c / 2) * x ^ (θ - δ) := by
    calc C * x ^ b
        ≤ ((c / 2) * x ^ ((θ - δ) - b)) * x ^ b :=
          mul_le_mul_of_nonneg_right hrel (Real.rpow_nonneg hx.le _)
      _ = (c / 2) * (x ^ ((θ - δ) - b) * x ^ b) := by ring
      _ = (c / 2) * x ^ (θ - δ) := by rw [← Real.rpow_add hx]; congr 2; ring
  have hsplit : -(c / 2) * x ^ (θ - δ) - (c / 2) * x ^ (θ - δ) = -c * x ^ (θ - δ) := by ring
  have hden : (0 : ℝ) < (maxCard m N : ℝ) :=
    lt_of_lt_of_le (mul_pos hNpos (Real.exp_pos _)) hl
  rw [div_le_iff₀ hden]
  calc (maxCard 3 N : ℝ)
      ≤ (N : ℝ) * Real.exp (-c * x ^ θ / L N) := hu
    _ ≤ (N : ℝ) * Real.exp (-(c / 2) * x ^ (θ - δ) + -C * x ^ b) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hNpos.le
        linarith
    _ = Real.exp (-(c / 2) * x ^ (θ - δ)) * ((N : ℝ) * Real.exp (-C * x ^ b)) := by
        rw [Real.exp_add]; ring
    _ ≤ Real.exp (-(c / 2) * x ^ (θ - δ)) * (maxCard m N : ℝ) :=
        mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le

/-- **Specialization to Raghavan (`θ = 1/6`, `L(N) = (log log N)^(1/6)`).** From Raghavan's upper
bound on `r_3(N)` and Rankin–O'Bryant's lower bound on `r_m(N)` for `m ≥ 65`, deduce `Stmt_Prop5_8`. -/
theorem prop5_8_raghavan
    (hRaghavan : ∃ c > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      (maxCard 3 N : ℝ) ≤
        (N : ℝ) * Real.exp (-c * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) ^ (1 / 6 : ℝ)))
    (hRankin : ∀ m : ℕ, 65 ≤ m → ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      (N : ℝ) * Real.exp (-C * (Real.log (N : ℝ)) ^ (1 / (Nat.clog 2 m : ℝ))) ≤
        (maxCard m N : ℝ)) :
    Stmt_Prop5_8 := by
  obtain ⟨c, hc, hRag⟩ := hRaghavan
  intro m hm
  obtain ⟨C, hRank⟩ := hRankin m hm
  have hclog : 7 ≤ Nat.clog 2 m := clog2_ge_seven hm
  have hclogR : (7 : ℝ) ≤ (Nat.clog 2 m : ℝ) := by exact_mod_cast hclog
  have hgap : 1 / (Nat.clog 2 m : ℝ) < (1 / 6 : ℝ) := by
    have hpos : (0 : ℝ) < (Nat.clog 2 m : ℝ) := by linarith
    rw [div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 6)]
    linarith
  have hL : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLL : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hL
  have hupper : ∀ᶠ N : ℕ in atTop,
      (maxCard 3 N : ℝ) ≤
        (N : ℝ) * Real.exp (-c * (Real.log (N : ℝ)) ^ (1 / 6 : ℝ) /
          (Real.log (Real.log (N : ℝ))) ^ (1 / 6 : ℝ)) := by
    filter_upwards [hRag, hL.eventually_ge_atTop 0, hLL.eventually_ge_atTop 0] with N hN hLx hLLx
    have heq :
        -c * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) ^ (1 / 6 : ℝ) =
        -c * (Real.log (N : ℝ)) ^ (1 / 6 : ℝ) / (Real.log (Real.log (N : ℝ))) ^ (1 / 6 : ℝ) := by
      rw [Real.div_rpow hLx hLLx]
      ring
    rwa [← heq]
  exact prop5_8_general (by norm_num : (0 : ℝ) < 1 / 6) hc hgap
    (rpow_log_log_pos (1 / 6 : ℝ))
    (fun _ hδ => rpow_log_log_le_rpow_log (1 / 6 : ℝ) hδ)
    hupper hRank

/-- Stronger variant: the single Rankin–O'Bryant lower bound at `m = 65` (exponent `1/7`) suffices
for all `m ≥ 65` by monotonicity of `maxCard` in `m`. -/
theorem prop5_8_raghavan_from_65
    (hRaghavan : ∃ c > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      (maxCard 3 N : ℝ) ≤
        (N : ℝ) * Real.exp (-c * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) ^ (1 / 6 : ℝ)))
    (hRankin65 : ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      (N : ℝ) * Real.exp (-C * (Real.log (N : ℝ)) ^ (1 / (7 : ℝ))) ≤ (maxCard 65 N : ℝ)) :
    Stmt_Prop5_8 := by
  obtain ⟨c, hc, hRag⟩ := hRaghavan
  obtain ⟨C, hR65⟩ := hRankin65
  intro m hm
  have hL : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLL : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hL
  have hupper : ∀ᶠ N : ℕ in atTop,
      (maxCard 3 N : ℝ) ≤
        (N : ℝ) * Real.exp (-c * (Real.log (N : ℝ)) ^ (1 / 6 : ℝ) /
          (Real.log (Real.log (N : ℝ))) ^ (1 / 6 : ℝ)) := by
    filter_upwards [hRag, hL.eventually_ge_atTop 0, hLL.eventually_ge_atTop 0] with N hN hLx hLLx
    have heq :
        -c * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) ^ (1 / 6 : ℝ) =
        -c * (Real.log (N : ℝ)) ^ (1 / 6 : ℝ) / (Real.log (Real.log (N : ℝ))) ^ (1 / 6 : ℝ) := by
      rw [Real.div_rpow hLx hLLx]
      ring
    rwa [← heq]
  have hlower : ∀ᶠ N : ℕ in atTop,
      (N : ℝ) * Real.exp (-C * (Real.log (N : ℝ)) ^ (1 / ((7 : ℕ) : ℝ))) ≤ (maxCard m N : ℝ) := by
    filter_upwards [hR65] with N hN
    have hmono : (maxCard 65 N : ℝ) ≤ (maxCard m N : ℝ) := by
      exact_mod_cast maxCard_mono_k (by norm_num : 2 ≤ 65) hm
    simpa using hN.trans hmono
  exact prop5_8_general (by norm_num : (0 : ℝ) < 1 / 6) hc (by norm_num : 1 / ((7 : ℕ) : ℝ) < 1 / 6)
    (rpow_log_log_pos (1 / 6 : ℝ))
    (fun _ hδ => rpow_log_log_le_rpow_log (1 / 6 : ℝ) hδ)
    hupper hlower

/-- **P1 Corollary 5.9 under Raghavan + Rankin–O'Bryant** via `cor5_9_of_prop5_8`. -/
theorem cor5_9_raghavan
    (hRaghavan : ∃ c > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      (maxCard 3 N : ℝ) ≤
        (N : ℝ) * Real.exp (-c * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) ^ (1 / 6 : ℝ)))
    (hRankin : ∀ m : ℕ, 65 ≤ m → ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      (N : ℝ) * Real.exp (-C * (Real.log (N : ℝ)) ^ (1 / (Nat.clog 2 m : ℝ))) ≤
        (maxCard m N : ℝ)) :
    Stmt_Cor5_9 :=
  cor5_9_of_prop5_8 (prop5_8_raghavan hRaghavan hRankin)

/-- **Specialization to Bloom–Sisask (`θ = 1/9`, `m ≥ 513`).** -/
theorem prop5_8_bloom_sisask {m : ℕ} (hm : 513 ≤ m) {c C : ℝ} (hc : 0 < c)
    (hBS : ∀ᶠ N : ℕ in atTop,
      (maxCard 3 N : ℝ) ≤ (N : ℝ) * Real.exp (-c * (Real.log (N : ℝ)) ^ (1 / 9 : ℝ)))
    (hRankin : ∀ᶠ N : ℕ in atTop,
      (N : ℝ) * Real.exp (-C * (Real.log (N : ℝ)) ^ (1 / (Nat.clog 2 m : ℝ))) ≤
        (maxCard m N : ℝ)) :
    Tendsto (fun N => (maxCard 3 N : ℝ) / maxCard m N) atTop (𝓝 0) := by
  have hclog : 10 ≤ Nat.clog 2 m := clog2_ge_ten hm
  have hclogR : (10 : ℝ) ≤ (Nat.clog 2 m : ℝ) := by exact_mod_cast hclog
  have hgap : 1 / (Nat.clog 2 m : ℝ) < (1 / 9 : ℝ) := by
    have hpos : (0 : ℝ) < (Nat.clog 2 m : ℝ) := by linarith
    rw [div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 9)]
    linarith
  refine prop5_8_general (L := fun _ => (1 : ℝ)) (by norm_num : (0 : ℝ) < 1 / 9) hc hgap
    (Eventually.of_forall fun _ => zero_lt_one)
    (fun _ hδ => one_le_rpow_log hδ) ?_ hRankin
  filter_upwards [hBS] with N hN
  simpa only [div_one] using hN

/-- **Specialization to Kelley–Meka (`θ = 1/12`, `m ≥ 4097`).** -/
theorem prop5_8_kelley_meka {m : ℕ} (hm : 4097 ≤ m) {c C : ℝ} (hc : 0 < c)
    (hKM : ∀ᶠ N : ℕ in atTop,
      (maxCard 3 N : ℝ) ≤ (N : ℝ) * Real.exp (-c * (Real.log (N : ℝ)) ^ (1 / 12 : ℝ)))
    (hRankin : ∀ᶠ N : ℕ in atTop,
      (N : ℝ) * Real.exp (-C * (Real.log (N : ℝ)) ^ (1 / (Nat.clog 2 m : ℝ))) ≤
        (maxCard m N : ℝ)) :
    Tendsto (fun N => (maxCard 3 N : ℝ) / maxCard m N) atTop (𝓝 0) := by
  have hclog : 13 ≤ Nat.clog 2 m := clog2_ge_thirteen hm
  have hclogR : (13 : ℝ) ≤ (Nat.clog 2 m : ℝ) := by exact_mod_cast hclog
  have hgap : 1 / (Nat.clog 2 m : ℝ) < (1 / 12 : ℝ) := by
    have hpos : (0 : ℝ) < (Nat.clog 2 m : ℝ) := by linarith
    rw [div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 12)]
    linarith
  refine prop5_8_general (L := fun _ => (1 : ℝ)) (by norm_num : (0 : ℝ) < 1 / 12) hc hgap
    (Eventually.of_forall fun _ => zero_lt_one)
    (fun _ hδ => one_le_rpow_log hδ) ?_ hRankin
  filter_upwards [hKM] with N hN
  simpa only [div_one] using hN

end GrokStmt

#print axioms GrokStmt.maxCard_mono_k
#print axioms GrokStmt.ceil_log2_gt_t_iff
#print axioms GrokStmt.rpow_log_log_pos
#print axioms GrokStmt.rpow_log_log_le_rpow_log
#print axioms GrokStmt.prop5_8_general
#print axioms GrokStmt.prop5_8_raghavan
#print axioms GrokStmt.prop5_8_raghavan_from_65
#print axioms GrokStmt.cor5_9_raghavan
#print axioms GrokStmt.prop5_8_bloom_sisask
#print axioms GrokStmt.prop5_8_kelley_meka
