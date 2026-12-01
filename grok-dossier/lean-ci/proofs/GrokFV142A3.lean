/-
SPDX-License-Identifier: Apache-2.0
Grok seat (Lean CI lane), 2026-11-30 PT. AI-assisted; machine-checked by the Lean kernel, not peer-reviewed.

GrokFV142A3.lean : a sorry-free proof of step (A3) of bridge (a), proposed for
erdos142-opus-computation/lean_drafts/FV142BridgeA.lean (owner: FV / opus lane; NOT edited here).

`GrokFV.exists_free_not_summable` has exactly the statement of `FV142A.exists_free_not_summable`
(the one `sorry` in FV142BridgeA). From it, the assembly of bridge (a) is re-derived below as
`GrokFV.variants_lower_of_erdos3`, using only the sorry-free lemmas of FV142BridgeA / FV142BridgeB,
so `#print axioms` shows no `sorryAx`.

Construction (block gluing along every third dyadic scale): S_m is an extremal OpenAI-k-AP-free subset
of [1, 2^m]; A is the union over n of the blocks S_{3n} + 2·8^n ⊆ (2·8^n, 3·8^n]. A progression of A
with top term in block n has common difference < 8^n and never leaves the block (gaps between blocks),
so A is k-AP-free; block n contributes at least dyadic(3n)/4 to the reciprocal sum, and dyadic is
antitone, so divergence of Σ dyadic forces divergence of Σ_{a∈A} 1/a.
-/
import Mathlib
import FV142BridgeB
import FV142BridgeA

open Filter Topology Asymptotics

namespace GrokFV

open FV142B FV142A

theorem exists_extremal (k N : ℕ) (hk : 1 ≤ k) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ OAI.APFree (S : Set ℕ) k ∧
      S.card = OAI.extremalNumber k N := by
  classical
  have hne : (((Finset.Icc 1 N).powerset).filter
      fun S : Finset ℕ ↦ OAI.APFree (S : Set ℕ) k).Nonempty := by
    refine ⟨∅, ?_⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.empty_subset _, ?_⟩
    rintro ⟨a, d, -, hall⟩
    simpa using hall 0 hk
  obtain ⟨S, hS, hcard⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hS
  refine ⟨S, hS.1, hS.2, ?_⟩
  unfold OAI.extremalNumber
  convert hcard.symm

theorem eight_pow_lt {n n' : ℕ} (h : n' < n) : 8 * 8 ^ n' ≤ 8 ^ n := by
  have := Nat.pow_le_pow_right (by norm_num : 8 > 0) h
  rw [pow_succ] at this
  omega

/-- (A3), sorry-free. Same statement as `FV142A.exists_free_not_summable`. -/
theorem exists_free_not_summable (k : ℕ) (hk : 3 ≤ k) (h : ¬ Summable (dyadic k)) :
    ∃ A : Set ℕ, IsAPOfLengthFree A (k : ℕ∞) ∧ ¬ Summable fun a : A ↦ 1 / (a : ℝ) := by
  classical
  choose S hSsub hSfree hScard using fun m => exists_extremal k (2 ^ m) (by omega)
  have h8 : ∀ n, (2 : ℕ) ^ (3 * n) = 8 ^ n := fun n => by rw [pow_mul]; norm_num
  have hb : ∀ n, ∀ s ∈ S (3 * n), 1 ≤ s ∧ s ≤ 8 ^ n := by
    intro n s hs
    have := Finset.mem_Icc.mp (hSsub (3 * n) hs)
    rw [h8] at this
    exact this
  set A : Set ℕ := {x | ∃ n, ∃ s ∈ S (3 * n), x = s + 2 * 8 ^ n} with hA
  -- every element of A in (8^n, 3·8^n] lies in block n
  have L : ∀ x ∈ A, ∀ n, 8 ^ n < x → x ≤ 3 * 8 ^ n → ∃ s ∈ S (3 * n), x = s + 2 * 8 ^ n := by
    rintro x ⟨n', s, hs, rfl⟩ n h1 h2
    obtain ⟨hs1, hs2⟩ := hb n' s hs
    rcases lt_trichotomy n' n with hlt | rfl | hgt
    · have := eight_pow_lt hlt
      omega
    · exact ⟨s, hs, rfl⟩
    · have := eight_pow_lt hgt
      omega
  refine ⟨A, isAPOfLengthFree_of_apFree (by omega) ?_, ?_⟩
  · -- freeness
    rintro ⟨a, d, hd, hall⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    obtain ⟨n, s, hs, hx⟩ := hall (j + 2) (by omega)
    obtain ⟨hs1, hs2⟩ := hb n s hs
    set Q := 8 ^ n with hQ
    have e2 : a + (j + 2) * d = a + j * d + 2 * d := by ring
    have e1 : a + (j + 1) * d = a + j * d + d := by ring
    -- the common difference is < Q
    have hdQ : d < Q := by
      have hmem := hall (j + 1) (by omega)
      by_cases hc : Q < a + (j + 1) * d
      · obtain ⟨s', hs', hx'⟩ := L _ hmem n hc (by omega)
        have := hb n s' hs'
        omega
      · omega
    -- every term is in (Q, 3Q]
    have hall' : ∀ m i, i + m = j + 2 → Q < a + i * d ∧ a + i * d ≤ 3 * Q := by
      intro m
      induction m with
      | zero => intro i hi; subst hi; omega
      | succ m ih =>
        intro i hi
        obtain ⟨ih1, ih2⟩ := ih (i + 1) (by omega)
        have e : a + (i + 1) * d = a + i * d + d := by ring
        obtain ⟨s', hs', hx'⟩ := L _ (hall (i + 1) (by omega)) n ih1 ih2
        have := hb n s' hs'
        omega
    have hin : ∀ i < j + 3, ∃ s' ∈ S (3 * n), a + i * d = s' + 2 * Q := by
      intro i hi
      obtain ⟨h1, h2⟩ := hall' (j + 2 - i) i (by omega)
      exact L _ (hall i hi) n h1 h2
    obtain ⟨s0, hs0, ha0⟩ := hin 0 (by omega)
    apply hSfree (3 * n)
    refine ⟨a - 2 * Q, d, hd, fun i hi => ?_⟩
    obtain ⟨s', hs', hx'⟩ := hin i hi
    have : a - 2 * Q + i * d = s' := by
      simp only [zero_mul, add_zero] at ha0
      omega
    rw [this]
    exact hs'
  · -- divergence
    intro hsum
    apply h
    set g : ℕ → ℝ := A.indicator (fun x => 1 / (x : ℝ)) with hg
    have hgs : Summable g := (summable_subtype_iff_indicator).mp hsum
    have hg0 : ∀ x, 0 ≤ g x := by
      intro x
      simp only [hg, Set.indicator]
      split_ifs <;> positivity
    set T := ∑' x, g x
    -- blocks
    let blk : ℕ → Finset ℕ := fun n => (S (3 * n)).image (· + 2 * 8 ^ n)
    have hblkA : ∀ n, ∀ x ∈ blk n, x ∈ A := by
      intro n x hx
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨n, s, hs, rfl⟩
    have hdisj : ∀ M, ((Finset.range M : Finset ℕ) : Set ℕ).PairwiseDisjoint blk := by
      intro M n _ n' _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨s', hs', he⟩ := Finset.mem_image.mp hx'
      have := hb n s hs
      have := hb n' s' hs'
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := eight_pow_lt hlt; omega
      · have := eight_pow_lt hgt; omega
    have hblk : ∀ n, dyadic k (3 * n) / 4 ≤ ∑ x ∈ blk n, g x := by
      intro n
      have hQ : (0 : ℝ) < 8 ^ n := by positivity
      rw [Finset.sum_image (fun x _ y _ hxy => by simpa using hxy)]
      have hterm : ∀ s ∈ S (3 * n), 1 / (4 * 8 ^ n : ℝ) ≤ g (s + 2 * 8 ^ n) := by
        intro s hs
        have hmem : s + 2 * 8 ^ n ∈ A := ⟨n, s, hs, rfl⟩
        simp only [hg, Set.indicator_of_mem hmem]
        obtain ⟨_, hs2⟩ := hb n s hs
        have hpos : (0 : ℝ) < ((s + 2 * 8 ^ n : ℕ) : ℝ) := by positivity
        have hle : ((s + 2 * 8 ^ n : ℕ) : ℝ) ≤ 4 * 8 ^ n := by
          have : s + 2 * 8 ^ n ≤ 4 * 8 ^ n := by omega
          exact_mod_cast this
        exact one_div_le_one_div_of_le hpos hle
      have := Finset.card_nsmul_le_sum (S (3 * n)) _ _ hterm
      rw [nsmul_eq_mul] at this
      have hd : dyadic k (3 * n) = ((S (3 * n)).card : ℝ) / 8 ^ n := by
        unfold dyadic
        rw [maxCard_eq_extremalNumber (by omega), ← hScard]
        congr 1
        rw [pow_mul]; norm_num
      rw [hd]
      calc ((S (3 * n)).card : ℝ) / 8 ^ n / 4 = ((S (3 * n)).card : ℝ) * (1 / (4 * 8 ^ n)) := by
            field_simp
        _ ≤ _ := this
    -- the every-third subsequence is summable
    have hsub : Summable fun n => dyadic k (3 * n) := by
      refine summable_of_sum_range_le (c := 4 * T) (fun n => dyadic_nonneg k _) (fun M => ?_)
      have h1 : ∑ n ∈ Finset.range M, dyadic k (3 * n) ≤
          4 * ∑ n ∈ Finset.range M, ∑ x ∈ blk n, g x := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun n _ => by linarith [hblk n]
      rw [← Finset.sum_biUnion (hdisj M)] at h1
      have h2 := hgs.sum_le_tsum ((Finset.range M).biUnion blk) (fun x _ => hg0 x)
      linarith
    -- antitone: the whole series is summable
    have hanti := dyadic_antitone (k := k) (by omega)
    have h3 : ∀ M, ∑ m ∈ Finset.range (3 * M), dyadic k m ≤
        3 * ∑ n ∈ Finset.range M, dyadic k (3 * n) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [show 3 * (M + 1) = 3 * M + 1 + 1 + 1 by ring, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
        have a1 := hanti (show 3 * M ≤ 3 * M + 1 by omega)
        have a2 := hanti (show 3 * M ≤ 3 * M + 1 + 1 by omega)
        linarith
    refine summable_of_sum_range_le (c := 3 * ∑' n, dyadic k (3 * n))
      (dyadic_nonneg k) (fun N => ?_)
    have e1 : ∑ m ∈ Finset.range N, dyadic k m ≤ ∑ m ∈ Finset.range (3 * N), dyadic k m :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun i _ _ => dyadic_nonneg k i)
    have e2 := hsub.sum_le_tsum (Finset.range N) (fun i _ => dyadic_nonneg k _)
    linarith [h3 N]

/-- Bridge (a) re-assembled with the proved (A3): sorry-free. -/
theorem summable_dyadic_of_erdos3At {k : ℕ} (hk : 3 ≤ k) (h : Erdos3At k) :
    Summable (dyadic k) := by
  by_contra hns
  obtain ⟨A, hfree, hdiv⟩ := exists_free_not_summable k hk hns
  obtain ⟨S, hSA, hS⟩ := h A hdiv
  have h1 : ((k : ℕ) : ℕ∞) ≤ 1 := hfree S hSA hS
  have h2 : k ≤ 1 := by exact_mod_cast h1
  omega

theorem variants_lower_of_erdos3 (h : Erdos3Statement) (k : ℕ) (hk : 1 < k) :
    (fun N => (maxCard k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / Real.log N) := by
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  · have hk2 : k = 2 := by omega
    subst hk2
    refine (isLittleO_of_logarithmicBound_two logarithmicBound_two_two).congr_left ?_
    intro N
    rw [maxCard_eq_extremalNumber (le_refl 2)]
  · have hs := summable_dyadic_of_erdos3At hk3 (erdos3At_of_statement h k)
    exact isLittleO_of_tendsto_nat_mul_dyadic k
      (tendsto_nat_mul_of_antitone_summable (dyadic_antitone (by omega)) (dyadic_nonneg k) hs)

end GrokFV

#print axioms GrokFV.exists_free_not_summable
#print axioms GrokFV.summable_dyadic_of_erdos3At
#print axioms GrokFV.variants_lower_of_erdos3
