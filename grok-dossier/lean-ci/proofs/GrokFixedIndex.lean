/- SPDX-License-Identifier: Apache-2.0 -/
import GrokCor59

/-! Positive upper density for a fixed adjacent ratio, conditional in Lean
on the two explicitly stated literature estimates for the extremal numbers. -/

open Filter Topology

namespace GrokStmt
open FV142B

/-- A logarithmic power gap between the two extremal estimates gives an
eventual stretched-exponential bound for the endpoint ratio. -/
theorem endpoint_of_exponential_bounds {m : ℕ} {a b c C : ℝ}
    (hab : b < a) (hc : 0 < c)
    (upper : ∀ᶠ N : ℕ in atTop, (maxCard 3 N : ℝ) ≤
      (N : ℝ) * Real.exp (-c * (Real.log N) ^ a))
    (lower : ∀ᶠ N : ℕ in atTop, (N : ℝ) * Real.exp (-C * (Real.log N) ^ b) ≤
      (maxCard m N : ℝ)) :
    ∀ᶠ N : ℕ in atTop, (maxCard 3 N : ℝ) / maxCard m N ≤
      Real.exp (-(c / 2) * (Real.log N) ^ a) := by
  have logs : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have growth := (tendsto_rpow_atTop (sub_pos.mpr hab)).comp logs
  filter_upwards [upper, lower, eventually_ge_atTop 2,
    (tendsto_atTop.1 growth) (C / (c / 2))] with N hu hl hN hgap
  let L : ℝ := Real.log N
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hN)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hhalf : 0 < c / 2 := by positivity
  have rel : C ≤ c / 2 * L ^ (a - b) := by
    simpa [mul_comm] using (div_le_iff₀ hhalf).mp hgap
  have absorbed : C * L ^ b ≤ (c / 2) * L ^ a := by
    calc C * L ^ b ≤ (c / 2 * L ^ (a - b)) * L ^ b :=
            mul_le_mul_of_nonneg_right rel (Real.rpow_nonneg hL.le _)
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hL]; congr 2; ring
  have denominator : (0 : ℝ) < maxCard m N := lt_of_lt_of_le (mul_pos hNpos (Real.exp_pos _)) hl
  rw [div_le_iff₀ denominator]
  calc (maxCard 3 N : ℝ) ≤ N * Real.exp (-c * L ^ a) := hu
    _ ≤ N * Real.exp (-(c / 2) * L ^ a + -C * L ^ b) := by
        gcongr
        linarith
    _ = Real.exp (-(c / 2) * L ^ a) * (N * Real.exp (-C * L ^ b)) := by
        rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le

/-- Every sufficiently large length has an adjacent ratio below the envelope. -/
theorem eventually_some_adjacent {t : ℕ} (ht : 0 < t) {a b c C : ℝ}
    (hab : b < a) (hc : 0 < c)
    (upper : ∀ᶠ N : ℕ in atTop, (maxCard 3 N : ℝ) ≤
      (N : ℝ) * Real.exp (-c * (Real.log N) ^ a))
    (lower : ∀ᶠ N : ℕ in atTop, (N : ℝ) * Real.exp (-C * (Real.log N) ^ b) ≤
      (maxCard (3+t) N : ℝ)) :
    ∀ᶠ N : ℕ in atTop, ∃ j ∈ Finset.Ico 3 (3+t),
      (maxCard j N : ℝ) / maxCard (j+1) N ≤
        Real.exp (-(c / (2*t)) * (Real.log N) ^ a) := by
  have bound := endpoint_of_exponential_bounds hab hc upper lower
  filter_upwards [bound, eventually_ge_atTop 1] with N hb hN
  obtain ⟨j, hj, hj', _, ratio⟩ := adjacent_minimum hN ht
  refine ⟨j, Finset.mem_Ico.mpr ⟨hj, hj'⟩, ratio.trans ?_⟩
  calc ((maxCard 3 N : ℝ) / maxCard (3+t) N) ^ (1/t : ℝ)
          ≤ (Real.exp (-(c / 2) * (Real.log N) ^ a)) ^ (1/t : ℝ) :=
        Real.rpow_le_rpow (by positivity) hb (by positivity)
    _ = _ := by rw [← Real.exp_mul]; congr 1; ring

/-- Number of good lengths below M for a given index. -/
noncomputable def goodLengthCount (p : ℕ → ℕ → Prop) (j M : ℕ) : ℕ := by
  classical
  exact ((Finset.range M).filter (p j)).card

/-- Finite pigeonhole with a counting estimate. If all sufficiently large
lengths belong to at least one of finitely many classes, one fixed class
covers at least (M-B)/|J| lengths below M for unbounded M. -/
theorem frequently_many_in_one_class (J : Finset ℕ) (hJ : J.Nonempty)
    (p : ℕ → ℕ → Prop) (cover : ∀ᶠ N : ℕ in atTop, ∃ j ∈ J, p j N) :
    ∃ B j, j ∈ J ∧ (∃ᶠ N : ℕ in atTop, p j N) ∧
      ∃ᶠ M : ℕ in atTop, M-B ≤ J.card * goodLengthCount p j M := by
  classical
  obtain ⟨B, hB⟩ := eventually_atTop.1 cover
  have many (M : ℕ) : ∃ j ∈ J, M-B ≤ J.card * goodLengthCount p j M := by
    let G (j : ℕ) := (Finset.range M).filter (p j)
    have subset : Finset.Ico B M ⊆ J.biUnion G := by
      intro N hN
      obtain ⟨lo, hi⟩ := Finset.mem_Ico.mp hN
      obtain ⟨j, hj, hp⟩ := hB N lo
      exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hp⟩⟩
    obtain ⟨j, hj, best⟩ := J.exists_max_image (fun j => (G j).card) hJ
    refine ⟨j, hj, ?_⟩
    calc M-B = (Finset.Ico B M).card := (Nat.card_Ico B M).symm
      _ ≤ (J.biUnion G).card := Finset.card_le_card subset
      _ ≤ ∑ i ∈ J, (G i).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ J, (G j).card := Finset.sum_le_sum best
      _ = _ := by simp [G, goodLengthCount]
  obtain ⟨j, hj, freq⟩ := (J.frequently_exists (l := (atTop : Filter ℕ))).mp (Frequently.of_forall many)
  refine ⟨B, j, hj, ?_, freq⟩
  by_contra h
  obtain ⟨A, hA⟩ := eventually_atTop.1 (not_frequently.mp h)
  obtain ⟨M, hM, hlarge⟩ := (freq.and_eventually
    (eventually_ge_atTop (B + J.card * A + 1))).exists
  have bounded : ((Finset.range M).filter (p j)).card ≤ A := by
    calc _ ≤ (Finset.range A).card := Finset.card_le_card (by
           intro N hN
           obtain ⟨_, hp⟩ := Finset.mem_filter.mp hN
           exact Finset.mem_range.mpr (lt_of_not_ge (fun h => hA N h hp)))
         _ = A := Finset.card_range A
  change ((Finset.range M).filter (p j)).card ≤ A at bounded
  have := hM.trans (Nat.mul_le_mul_left J.card bounded)
  omega

/-- The unbounded prefix-count estimate implies the corresponding ordinary
upper asymptotic density, defined with [0,M) and the real limit superior. -/
theorem upper_density_of_good_counts {p : ℕ → ℕ → Prop} {B j t : ℕ} (ht : 0 < t)
    (often : ∃ᶠ M : ℕ in atTop, M-B ≤ t * goodLengthCount p j M) :
    1/(t:ℝ) ≤ Filter.limsup (fun M : ℕ => (goodLengthCount p j M : ℝ) / M) atTop := by
  classical
  have bounded : ∀ᶠ M : ℕ in atTop, (goodLengthCount p j M : ℝ) / M ≤ 1 := by
    filter_upwards [eventually_ge_atTop 1] with M hM
    have leM : goodLengthCount p j M ≤ M := by
      simpa [goodLengthCount] using Finset.card_filter_le (Finset.range M) (p j)
    exact (div_le_iff₀ (by exact_mod_cast (show 0 < M by omega))).mpr (by simpa using
      (show (goodLengthCount p j M : ℝ) ≤ M by exact_mod_cast leM))
  have conv : Tendsto (fun M : ℕ => (1-(B:ℝ)/M)/(t:ℝ)) atTop (𝓝 (1/(t:ℝ))) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat (B:ℝ))).div_const (t:ℝ)
  refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
  apply le_limsup_of_frequently_le _ (isBoundedUnder_of_eventually_le bounded)
  apply (((often.and_eventually (conv.eventually (lt_mem_nhds ha))).and_eventually
    (eventually_ge_atTop B)).and_eventually (eventually_ge_atTop 1)).mono
  rintro M ⟨⟨⟨hcount, hsmall⟩, hB⟩, hM⟩
  have hMpos : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have htpos : (0:ℝ) < t := by exact_mod_cast ht
  have hdiff : (M:ℝ) - B ≤ t * (goodLengthCount p j M : ℝ) := by
    rw [← Nat.cast_sub hB]; exact_mod_cast hcount
  apply hsmall.le.trans
  apply (div_le_div_iff₀ htpos hMpos).mpr
  simpa [sub_mul, div_mul_cancel₀ _ hMpos.ne', mul_comm (goodLengthCount p j M : ℝ)] using hdiff

/-- The same fixed index has both an abundance bound in prefixes and a
stretched-exponential bound along arbitrarily large interval lengths. -/
theorem fixed_index_of_exponential_bounds {t : ℕ} (ht : 0 < t) {a b c C : ℝ}
    (hab : b < a) (hc : 0 < c)
    (upper : ∀ᶠ N : ℕ in atTop, (maxCard 3 N : ℝ) ≤
      (N : ℝ) * Real.exp (-c * (Real.log N) ^ a))
    (lower : ∀ᶠ N : ℕ in atTop, (N : ℝ) * Real.exp (-C * (Real.log N) ^ b) ≤
      (maxCard (3+t) N : ℝ)) :
    let p := fun (j N : ℕ) => (maxCard j N : ℝ) / maxCard (j+1) N ≤
      Real.exp (-(c / (2*t)) * (Real.log N) ^ a)
    ∃ B j, 3 ≤ j ∧ j < 3+t ∧ (∃ᶠ N : ℕ in atTop, p j N) ∧
      ∃ᶠ M : ℕ in atTop, M-B ≤ t * goodLengthCount p j M := by
  dsimp only
  obtain ⟨B, j, hj, freq, count⟩ := frequently_many_in_one_class (Finset.Ico 3 (3+t))
    (Finset.nonempty_Ico.mpr (by omega)) _ (eventually_some_adjacent ht hab hc upper lower)
  exact ⟨B, j, (Finset.mem_Ico.mp hj).1, (Finset.mem_Ico.mp hj).2, freq, by simpa using count⟩

/-- The qualitative fixed-index result at the endpoint 4097, and a quantitative upper-density conclusion from the explicit
published upper and lower estimates supplied as hypotheses. -/
theorem fixed_index_4096_from_estimates {c C : ℝ} (hc : 0 < c)
    (kelleyMeka : ∀ᶠ N : ℕ in atTop, (maxCard 3 N : ℝ) ≤
      (N : ℝ) * Real.exp (-c * (Real.log N) ^ (1/12 : ℝ)))
    (rankin : ∀ᶠ N : ℕ in atTop, (N : ℝ) * Real.exp (-C * (Real.log N) ^ (1/13 : ℝ)) ≤
      (maxCard 4097 N : ℝ)) :
    ∃ j, 3 ≤ j ∧ j ≤ 4096 ∧
      Filter.liminf (fun N : ℕ => (maxCard j N : ℝ) / maxCard (j+1) N) atTop = 0 ∧
      (1:ℝ)/4094 ≤ Filter.limsup (fun M : ℕ =>
        (goodLengthCount (fun i N => (maxCard i N : ℝ) / maxCard (i+1) N ≤
          Real.exp (-(c / (2*(4094:ℝ))) * (Real.log N) ^ (1/12 : ℝ))) j M : ℝ) / M) atTop := by
  obtain ⟨_, j, hj, hj', freq, count⟩ := fixed_index_of_exponential_bounds
    (t := 4094) (by decide) (by norm_num) hc kelleyMeka rankin
  refine ⟨j, hj, by omega, ?_, upper_density_of_good_counts (t := 4094) (by decide) count⟩
  have logs : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have dec := Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
    (show -(c/(2*(4094:ℝ))) < 0 from neg_neg_of_pos (by positivity))
    ((tendsto_rpow_atTop (show (0:ℝ) < 1/12 by norm_num)).comp logs))
  have small (ε : ℝ) (hε : 0 < ε) : ∃ᶠ N : ℕ in atTop,
      (maxCard j N : ℝ) / maxCard (j+1) N ≤ ε := by
    exact (freq.and_eventually (dec.eventually (gt_mem_nhds hε))).mono
      fun _ ⟨hu, hv⟩ => hu.trans (le_of_lt hv)
  have nn : ∀ᶠ N : ℕ in atTop, (0:ℝ) ≤ (maxCard j N : ℝ) / maxCard (j+1) N :=
    Eventually.of_forall fun _ => by positivity
  apply le_antisymm
  · exact le_of_forall_gt_imp_ge_of_dense fun ε hε =>
      liminf_le_of_frequently_le (small ε hε) (isBoundedUnder_of_eventually_ge nn)
  · exact le_liminf_of_le (.of_frequently_le (small 1 one_pos)) nn

/-- Positive factors can have product tending to zero although neither fixed
factor tends to zero. They are abstract sequences, not progression numbers. -/
theorem alternating_product_counterexample :
    ∃ u v : ℕ → ℝ, (∀ n, 0 < u n ∧ u n ≤ 1 ∧ 0 < v n ∧ v n ≤ 1) ∧
      Tendsto (fun n => u n * v n) atTop (𝓝 0) ∧
      ¬Tendsto u atTop (𝓝 0) ∧ ¬Tendsto v atTop (𝓝 0) := by
  let f := fun n : ℕ => 1 / ((n:ℝ)+1)
  let u := fun n : ℕ => if Even n then f n else 1
  let v := fun n : ℕ => if Even n then 1 else f n
  have pos (n : ℕ) : 0 < f n ∧ f n ≤ 1 := by
    dsimp [f]; exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have noLimit (w : ℕ → ℝ) (ones : ∃ᶠ n : ℕ in atTop, w n = 1) :
      ¬ Tendsto w atTop (𝓝 0) := by
    intro h
    obtain ⟨n, heq, hlt⟩ := (ones.and_eventually (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))).exists
    simp [heq] at hlt
  refine ⟨u, v, ?_, ?_, ?_, ?_⟩
  · intro n
    by_cases h : Even n <;> simp [u, v, h, (pos n).1, (pos n).2]
  · have eqn (n : ℕ) : u n * v n = f n := by by_cases h : Even n <;> simp [u, v, h]
    simpa only [eqn, f] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · exact noLimit u (Nat.frequently_odd.mono fun n hn => by simp [u, Nat.not_even_iff_odd.mpr hn])
  · exact noLimit v (Nat.frequently_even.mono fun n hn => by simp [v, hn])

#print axioms alternating_product_counterexample

#print axioms adjacent_minimum
#print axioms endpoint_of_exponential_bounds
#print axioms frequently_many_in_one_class
#print axioms fixed_index_of_exponential_bounds
#print axioms upper_density_of_good_counts
#print axioms fixed_index_4096_from_estimates

end GrokStmt
