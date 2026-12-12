-- SPDX-License-Identifier: MIT
import Contraction

/-! From finite score estimates to the all-depth optimum. This reduction does
not assume the existence of an optimizing profile, a limiting score or its
crossing. Its input is a family of finite zero-start maxima and a family of
feasible-rate sets, subject to the hypotheses below. -/
namespace Tower.Depth
open Filter Topology
noncomputable section

def rangeRates := Set.Icc (14/25 : ℝ) (7/10)
def tail (n : ℕ) : ℝ := (125/42)*(25/28 : ℝ)^n
def optimum (s : Set ℝ) : ℝ := sSup (insert (14/25 : ℝ) s)
def allDepths (D : ℕ → Set ℝ) : ℝ := sSup {y | ∃ m : ℕ, 1 ≤ m ∧ y = optimum (D m)}

/-- F n is the maximum score from zero and D n is the set of feasible rates.
The two explicit tail hypotheses correspond to removing a main start and
to truncating a longer zero-start schedule, respectively. -/
structure Estimates (F : ℕ → ℝ → ℝ) (D : ℕ → Set ℝ) : Prop where
  ceiling : ∀ {n : ℕ}, 1 ≤ n → ∀ x ∈ D n, x ≤ 7/10
  padding : ∀ {m n : ℕ}, 1 ≤ m → m ≤ n → D m ⊆ D n
  cont : ∀ {n : ℕ}, 1 ≤ n → ContinuousOn (F n) rangeRates
  top : ∀ {n : ℕ}, 1 ≤ n → F n (7/10) ≤ 7/10
  lift : ∀ {n : ℕ}, 1 ≤ n → ∀ x ∈ rangeRates, x ≤ F n x → x ∈ D n
  restart : ∀ {n : ℕ}, 1 ≤ n → ∀ x ∈ rangeRates, x ∈ D n → x ≤ F n x + tail n
  truncate : ∀ {k n : ℕ}, 1 ≤ k → k ≤ n → ∀ x ∈ rangeRates, F n x ≤ F k x + tail k
  scale : ∀ {n : ℕ}, 1 ≤ n → ∀ r ∈ rangeRates, ∀ x ∈ rangeRates,
    r ≤ x → x * F n x ≤ r * F n r

theorem tail_nonneg (k : ℕ) : 0 ≤ tail k :=
  mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _)

theorem tail_zero : Tendsto tail atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (25/28 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  unfold tail
  simpa using h.const_mul (125/42 : ℝ)

variable {F : ℕ → ℝ → ℝ} {D : ℕ → Set ℝ}

/-- A crossing clipped at the floor. -/
def Cross (f : ℝ → ℝ) (r : ℝ) : Prop :=
  r ∈ rangeRates ∧ f r ≤ r ∧ (r = 14/25 ∨ f r = r)

theorem Estimates.crossing (h : Estimates F D) {k : ℕ} (hk : 1 ≤ k) :
    ∃ r, Cross (F k) r := by
  by_cases hb : F k (14/25) ≤ 14/25
  · exact ⟨14/25, ⟨le_rfl, by norm_num⟩, hb, Or.inl rfl⟩
  have hc : ContinuousOn (fun x => x - F k x) (Set.Icc (14/25 : ℝ) (7/10)) :=
    continuousOn_id.sub (h.cont hk)
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc (by norm_num : (14/25 : ℝ) ≤ 7/10) hc
    (show (0:ℝ) ∈ Set.Icc (14/25 - F k (14/25)) (7/10 - F k (7/10))
     from ⟨by linarith, sub_nonneg.mpr (h.top hk)⟩)
  have eq : F k r = r := (sub_eq_zero.mp he).symm
  exact ⟨r, hr, eq.le, Or.inr eq⟩

theorem Estimates.bounded (h : Estimates F D) {m : ℕ} (hm : 1 ≤ m) :
    BddAbove (insert (14/25 : ℝ) (D m)) := by
  refine ⟨7/10, ?_⟩
  rintro x (rfl|hx)
  · norm_num
  · exact h.ceiling hm x hx

theorem Estimates.monotone (h : Estimates F D) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    optimum (D k) ≤ optimum (D n) := by
  apply csSup_le_csSup (h.bounded (hk.trans hkn)) (Set.insert_nonempty _ _)
  exact Set.insert_subset_insert (h.padding hk hkn)

theorem Estimates.boundRate (h : Estimates F D) {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {r x : ℝ} (hr : Cross (F k) r) (hx : x ∈ D m) :
    x ≤ r + tail k/2 := by
  rcases le_total x r with hx' | hx'
  · linarith [tail_nonneg k]
  have hr0 : 0 < r := by linarith [hr.1.1]
  have hx0 := hr0.trans_le hx'
  have hxr : x ∈ rangeRates := ⟨hr.1.1.trans hx', h.ceiling hm x hx⟩
  let B := r * (r + tail k)
  have ht : Tendsto (fun n => B + x * tail n) atTop (𝓝 B) := by
    simpa using (tail_zero.const_mul x).const_add B
  have hh : x*x ≤ B := by
    apply ge_of_tendsto ht
    filter_upwards [eventually_ge_atTop m, eventually_ge_atTop k] with n hn hnk
    have hn1 := hm.trans hn
    have a := h.restart hn1 x hxr (h.padding hm hn hx)
    have b := h.scale hn1 r hr.1 x hxr hx'
    have c := (h.truncate hk hnk r hr.1).trans (add_le_add_left hr.2.1 (tail k))
    unfold B
    linarith [mul_le_mul_of_nonneg_left a hx0.le, mul_le_mul_of_nonneg_left c hr0.le]
  linarith [crossingError (E := tail k) hr0 hh]

theorem Estimates.bracket (h : Estimates F D) {k : ℕ} (hk : 1 ≤ k)
    {r : ℝ} (hr : Cross (F k) r) :
    r ≤ optimum (D k) ∧ optimum (D k) ≤ allDepths D ∧ allDepths D ≤ r + tail k/2 := by
  have hb : ∀ y ∈ {z | ∃ m : ℕ, 1 ≤ m ∧ z = optimum (D m)}, y ≤ r + tail k/2 := by
    rintro _ ⟨m,hm,rfl⟩
    apply csSup_le (Set.insert_nonempty _ _)
    rintro x (rfl|hx)
    · linarith [hr.1.1, tail_nonneg k]
    · exact h.boundRate hm hk hr hx
  have hmem : optimum (D k) ∈ {z | ∃ m : ℕ, 1 ≤ m ∧ z = optimum (D m)} := ⟨k,hk,rfl⟩
  refine ⟨le_csSup (h.bounded hk) ?_, le_csSup ⟨_, hb⟩ hmem, csSup_le ⟨_, hmem⟩ hb⟩
  rcases hr.2.2 with hf|he
  · exact Or.inl hf
  · exact Or.inr (h.lift hk r hr.1 he.ge)

theorem Estimates.depthError (h : Estimates F D) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ allDepths D - optimum (D k) ∧
    allDepths D - optimum (D k) ≤ (125/84)*(25/28 : ℝ)^k := by
  obtain ⟨r, hr⟩ := h.crossing hk
  obtain ⟨a,b,c⟩ := h.bracket hk hr
  unfold tail at c
  exact ⟨sub_nonneg.mpr b, by linarith⟩

theorem Estimates.converges (h : Estimates F D) :
    Tendsto (fun k => optimum (D k)) atTop (𝓝 (allDepths D)) := by
  have lower : Tendsto (fun k => allDepths D - tail k/2) atTop (𝓝 (allDepths D)) := by
    simpa using (tendsto_const_nhds (x := allDepths D)).sub (tail_zero.div_const 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with k hk
    unfold tail
    linarith [(h.depthError hk).2]
  · filter_upwards [eventually_ge_atTop 1] with k hk
    exact sub_nonneg.mp (h.depthError hk).1

theorem Estimates.eightDigits (h : Estimates F D) :
    allDepths D - optimum (D 167) < 1/10^8 := by
  exact lt_of_le_of_lt (h.depthError (by decide : 1 ≤ 167)).2 (by norm_num)

theorem Estimates.twelveDigits (h : Estimates F D) :
    allDepths D - optimum (D 248) < 1/10^12 := by
  exact lt_of_le_of_lt (h.depthError (by decide : 1 ≤ 248)).2 (by norm_num)

end
end Tower.Depth
