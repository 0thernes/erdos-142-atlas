/-
AI-assisted working document, not peer-reviewed.
Prepared for the user by claude-opus-5-5 (workflow 2, formal-variants researcher FV), 2026-11-30 PT.

FV142BridgeA.lean : bridge (a) of note 25 (E142-SP-01).

  formal-conjectures `Erdos3.erdos_3` (the statement, taken as a hypothesis)
    ⇒  formal-conjectures `erdos_142.variants.lower` for every k > 1,
  by dyadic block gluing (necessity half of the dyadic criterion) plus Olivier's theorem.

Builds on FV142BridgeB.lean (definitions copied there from formal-conjectures @ d0fda09 and
openai/math @ 3344da5; see that file's header). Compile FV142BridgeB.lean to an .olean first.

The block-gluing argument (A3) is due to the Grok seat. Together with the dyadic
monotonicity and interpolation estimates it gives the conditional bridge below.
-/
import Mathlib
import FV142BridgeB

open Filter Topology Asymptotics

namespace FV142A

open FV142B

/-- The formal-conjectures statement `Erdos3.erdos_3` (FormalConjectures/ErdosProblems/3.lean
@ d0fda09), as a proposition. Tagged `research solved` there, linked to OpenAI's proof. -/
def Erdos3Statement : Prop :=
  ∀ A : Set ℕ, (¬ Summable fun a : A ↦ 1 / (a : ℝ)) →
    ∃ᶠ (k : ℕ) in Filter.atTop, ∃ S ⊆ A, IsAPOfLength S (k : ℕ∞)

/-- Erdős #3 for one length `k`: every set with divergent reciprocal sum contains a
formal-conjectures progression of length `k`. -/
def Erdos3At (k : ℕ) : Prop :=
  ∀ A : Set ℕ, (¬ Summable fun a : A ↦ 1 / (a : ℝ)) → ∃ S ⊆ A, IsAPOfLength S (k : ℕ∞)

/-- Dyadic densities `a_m = r_k(2^m) / 2^m`. -/
noncomputable def dyadic (k m : ℕ) : ℝ := (maxCard k (2 ^ m) : ℝ) / 2 ^ m

theorem dyadic_nonneg (k m : ℕ) : 0 ≤ dyadic k m := by
  unfold dyadic
  positivity

/-! ## (A0) Truncation -/

/-- (A0) An FC progression of length `l ≥ max k 2` inside `A` contains one of length exactly
`k`, so the `∃ᶠ k` form of `erdos_3` gives every single length. -/
theorem erdos3At_of_statement (h : Erdos3Statement) (k : ℕ) : Erdos3At k := by
  intro A hA
  obtain ⟨l, ⟨S, hSA, a, d, hcard, heq⟩, hl⟩ :=
    ((h A hA).and_eventually (eventually_ge_atTop (max k 2))).exists
  have hkl : k ≤ l := le_trans (le_max_left _ _) hl
  have h2l : 2 ≤ l := le_trans (le_max_right _ _) hl
  have hd : d ≠ 0 := by
    rintro rfl
    have hsub : S ⊆ {a} := by
      rw [heq]
      rintro x ⟨n, -, rfl⟩
      simp
    have h1 : S.encard ≤ 1 := (Set.encard_le_encard hsub).trans_eq (Set.encard_singleton a)
    have h3 : ((l : ℕ) : ℕ∞) ≤ 1 := by
      rw [← hcard]
      exact h1
    have h4 : l ≤ 1 := by exact_mod_cast h3
    omega
  refine ⟨{a + n • d | (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞))}, ?_,
    fc_isAPOfLength_of_pos (Nat.pos_of_ne_zero hd)⟩
  rintro x ⟨n, hn, rfl⟩
  apply hSA
  rw [heq]
  refine ⟨n, ?_, rfl⟩
  have hn' : n < k := by exact_mod_cast hn
  exact_mod_cast (show n < l by omega)

/-! ## (A1) Monotonicity in N and (A2) doubling -/

theorem maxCard_mono (k : ℕ) {N M : ℕ} (h : N ≤ M) : maxCard k N ≤ maxCard k M := by
  apply csSup_le'
  rintro x ⟨S, hS, hf, rfl⟩
  exact le_csSup (maxCard_bddAbove k M) ⟨S, hS.trans (Finset.Icc_subset_Icc_right h), hf, rfl⟩

/-- Translation: if the shifted set `S - N` has an OpenAI progression, so does `S`
(all elements of `S` exceed `N`). -/
theorem hasAP_of_shift {S : Finset ℕ} {N k : ℕ} (hS : ∀ x ∈ S, N < x)
    (h : OAI.HasAP ((S.image (· - N) : Finset ℕ) : Set ℕ) k) : OAI.HasAP (S : Set ℕ) k := by
  obtain ⟨a, d, hd, hall⟩ := h
  refine ⟨a + N, d, hd, fun i hi => ?_⟩
  have hmem := hall i hi
  rw [Finset.coe_image] at hmem
  obtain ⟨y, hy, hya⟩ := hmem
  have hyN := hS y hy
  have : a + N + i * d = y := by simp only at hya; omega
  rw [this]
  exact hy

/-- (A2) Doubling `r(2N) ≤ 2 r(N)` in the OpenAI normalization. -/
theorem extremalNumber_two_mul_le (k N : ℕ) :
    OAI.extremalNumber k (2 * N) ≤ 2 * OAI.extremalNumber k N := by
  classical
  unfold OAI.extremalNumber
  apply Finset.sup_le
  intro S hS
  rw [Finset.mem_filter, Finset.mem_powerset] at hS
  obtain ⟨hSsub, hSfree⟩ := hS
  set E := (((Finset.Icc 1 N).powerset).filter
    fun T : Finset ℕ ↦ OAI.APFree (T : Set ℕ) k).sup Finset.card with hE
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun x => x ≤ N)
  -- lower half
  have hlow : (S.filter (fun x => x ≤ N)).card ≤ E := by
    apply Finset.le_sup (f := Finset.card)
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [Finset.mem_filter] at hx
      have := Finset.mem_Icc.mp (hSsub hx.1)
      exact Finset.mem_Icc.mpr ⟨this.1, hx.2⟩
    · intro hap
      apply hSfree
      obtain ⟨a, d, hd, hall⟩ := hap
      exact ⟨a, d, hd, fun i hi => (Finset.mem_filter.mp (hall i hi)).1⟩
  -- upper half, shifted down by N
  have hup : (S.filter (fun x => ¬ x ≤ N)).card ≤ E := by
    have hinj : Set.InjOn (· - N) ((S.filter (fun x => ¬ x ≤ N) : Finset ℕ) : Set ℕ) := by
      intro x hx y hy hxy
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
      simp only at hxy
      omega
    rw [← Finset.card_image_of_injOn hinj]
    apply Finset.le_sup (f := Finset.card)
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_⟩
    · intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      rw [Finset.mem_filter] at hx
      have := Finset.mem_Icc.mp (hSsub hx.1)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro hap
      apply hSfree
      have hS' : ∀ x ∈ S.filter (fun x => ¬ x ≤ N), N < x := by
        intro x hx
        rw [Finset.mem_filter] at hx
        omega
      obtain ⟨a, d, hd, hall⟩ := hasAP_of_shift hS' hap
      exact ⟨a, d, hd, fun i hi => (Finset.mem_filter.mp (hall i hi)).1⟩
  omega

theorem maxCard_two_mul_le {k : ℕ} (hk : 2 ≤ k) (N : ℕ) :
    maxCard k (2 * N) ≤ 2 * maxCard k N := by
  rw [maxCard_eq_extremalNumber hk, maxCard_eq_extremalNumber hk]
  exact extremalNumber_two_mul_le k N

theorem dyadic_antitone {k : ℕ} (hk : 2 ≤ k) : Antitone (dyadic k) := by
  apply antitone_nat_of_succ_le
  intro m
  unfold dyadic
  have h := maxCard_two_mul_le hk (2 ^ m)
  have hpow : 2 * 2 ^ m = 2 ^ (m + 1) := by ring
  rw [hpow] at h
  have h' : (maxCard k (2 ^ (m + 1)) : ℝ) ≤ 2 * maxCard k (2 ^ m) := by exact_mod_cast h
  have hp : (0 : ℝ) < 2 ^ m := by positivity
  have hp1 : ((2 : ℝ) ^ (m + 1)) = 2 * 2 ^ m := by ring
  rw [hp1, div_le_div_iff₀ (by positivity) hp]
  have := mul_le_mul_of_nonneg_right h' hp.le
  linarith

/-! ## (A3) Block gluing

The Grok seat supplied this proof and its two helpers in
`grok-dossier/lean-ci/proofs/GrokFV142A3.lean`. -/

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

/-- Divergence of the dyadic extremal densities yields an AP-free set of divergent reciprocal sum. -/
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

theorem summable_dyadic_of_erdos3At {k : ℕ} (hk : 3 ≤ k) (h : Erdos3At k) :
    Summable (dyadic k) := by
  by_contra hns
  obtain ⟨A, hfree, hdiv⟩ := exists_free_not_summable k hk hns
  obtain ⟨S, hSA, hS⟩ := h A hdiv
  have h1 : ((k : ℕ) : ℕ∞) ≤ 1 := hfree S hSA hS
  have h2 : k ≤ 1 := by exact_mod_cast h1
  omega

/-! ## (A4) Olivier's theorem -/

/-- (A4) Olivier / Pringsheim: a non-increasing, non-negative, summable sequence satisfies
`m · a_m → 0`. -/
theorem tendsto_nat_mul_of_antitone_summable {a : ℕ → ℝ} (ha : Antitone a)
    (h0 : ∀ m, 0 ≤ a m) (hs : Summable a) :
    Tendsto (fun m : ℕ => (m : ℝ) * a m) atTop (𝓝 0) := by
  set t : ℕ → ℝ := fun n => ∑' i, a (i + n) with ht_def
  have ht : Tendsto t atTop (𝓝 0) := tendsto_sum_nat_add a
  have hdiv : Tendsto (fun m : ℕ => m / 2) atTop atTop := Nat.tendsto_div_const_atTop (by norm_num)
  have hbound : ∀ m : ℕ, (m : ℝ) * a m ≤ 2 * t (m / 2) + a m := by
    intro m
    set n := m / 2 with hn
    have hsum : ((m - n : ℕ) : ℝ) * a m ≤ ∑ i ∈ Finset.range (m - n), a (i + n) := by
      have hle : ∀ i ∈ Finset.range (m - n), a m ≤ a (i + n) := by
        intro i hi
        rw [Finset.mem_range] at hi
        exact ha (by omega)
      calc ((m - n : ℕ) : ℝ) * a m = ∑ _i ∈ Finset.range (m - n), a m := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ i ∈ Finset.range (m - n), a (i + n) := Finset.sum_le_sum hle
    have htail : ∑ i ∈ Finset.range (m - n), a (i + n) ≤ t n := by
      have hs' : Summable (fun i => a (i + n)) := (summable_nat_add_iff n).mpr hs
      exact hs'.sum_le_tsum (Finset.range (m - n)) (fun i _ => h0 (i + n))
    have hm : (m : ℝ) ≤ 2 * ((m - n : ℕ) : ℝ) + 1 := by
      have : m ≤ 2 * (m - n) + 1 := by omega
      exact_mod_cast this
    have ham := h0 m
    calc (m : ℝ) * a m ≤ (2 * ((m - n : ℕ) : ℝ) + 1) * a m :=
          mul_le_mul_of_nonneg_right hm ham
      _ = 2 * (((m - n : ℕ) : ℝ) * a m) + a m := by ring
      _ ≤ 2 * t n + a m := by linarith
  have hlim : Tendsto (fun m : ℕ => 2 * t (m / 2) + a m) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => t (m / 2)) atTop (𝓝 0) := ht.comp hdiv
    have h2 : Tendsto a atTop (𝓝 0) := hs.tendsto_atTop_zero
    simpa using (h1.const_mul 2).add h2
  exact squeeze_zero (fun m => mul_nonneg (Nat.cast_nonneg m) (h0 m)) hbound hlim

/-! ## (A5) Interpolation between dyadic scales -/

theorem isLittleO_of_tendsto_nat_mul_dyadic (k : ℕ)
    (h : Tendsto (fun m : ℕ => (m : ℝ) * dyadic k m) atTop (𝓝 0)) :
    (fun N => (maxCard k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / Real.log N) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hε' : 0 < ε / (2 * Real.log 2) := by positivity
  obtain ⟨M0, hM0⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds hε'))
  filter_upwards [eventually_ge_atTop (max 2 (2 ^ M0))] with N hN
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < N := by positivity
  set m := Nat.log 2 N with hm
  have hlt : N < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hpowle : 2 ^ m ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hmM0 : M0 ≤ m := Nat.le_log_of_pow_le (by norm_num) (le_trans (le_max_right _ _) hN)
  have hmono : (maxCard k N : ℝ) ≤ maxCard k (2 ^ (m + 1)) := by
    exact_mod_cast maxCard_mono k hlt.le
  have hdy : (maxCard k (2 ^ (m + 1)) : ℝ) = 2 ^ (m + 1) * dyadic k (m + 1) := by
    unfold dyadic
    field_simp
  have hlogpos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlogN : Real.log N ≤ ((m : ℝ) + 1) * Real.log 2 := by
    have hle : (N : ℝ) ≤ 2 ^ (m + 1) := by exact_mod_cast hlt.le
    calc Real.log N ≤ Real.log ((2 : ℝ) ^ (m + 1)) := Real.log_le_log hNpos hle
      _ = ((m : ℝ) + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
  have h2N : (2 : ℝ) ^ (m + 1) ≤ 2 * N := by
    have : 2 ^ (m + 1) ≤ 2 * N := by rw [pow_succ]; omega
    exact_mod_cast this
  have hsmall := hM0 (m + 1) (by omega)
  have hdy0 : 0 ≤ dyadic k (m + 1) := dyadic_nonneg k (m + 1)
  have hkey : 2 * dyadic k (m + 1) * Real.log N ≤ ε := by
    have h1 : 2 * dyadic k (m + 1) * Real.log N ≤
        2 * dyadic k (m + 1) * (((m : ℝ) + 1) * Real.log 2) :=
      mul_le_mul_of_nonneg_left hlogN (by positivity)
    have h2 : ((m + 1 : ℕ) : ℝ) * dyadic k (m + 1) * (2 * Real.log 2) < ε :=
      (lt_div_iff₀ (by positivity)).mp hsmall
    push_cast at h2
    linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc (maxCard k N : ℝ) ≤ 2 ^ (m + 1) * dyadic k (m + 1) := hmono.trans hdy.le
    _ ≤ 2 * N * dyadic k (m + 1) := mul_le_mul_of_nonneg_right h2N hdy0
    _ ≤ ε * (N / Real.log N) := by
        rw [mul_div_assoc', le_div_iff₀ hlogpos]
        have := mul_le_mul_of_nonneg_right hkey hNpos.le
        linarith

/-! ## Assembly -/

/-- **Bridge (a).** The formal-conjectures statement of Erdős #3 implies
`erdos_142.variants.lower` for every `k > 1`, independently of any quantitative bound. -/
theorem variants_lower_of_erdos3 (h : Erdos3Statement) (k : ℕ) (hk : 1 < k) :
    (fun N => (maxCard k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / Real.log N) := by
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  · -- k = 2 needs no #3 at all: r_2 ≤ 1 (FV142BridgeB)
    have hk2 : k = 2 := by omega
    subst hk2
    refine (isLittleO_of_logarithmicBound_two logarithmicBound_two_two).congr_left ?_
    intro N
    rw [maxCard_eq_extremalNumber (le_refl 2)]
  · have hs := summable_dyadic_of_erdos3At hk3 (erdos3At_of_statement h k)
    exact isLittleO_of_tendsto_nat_mul_dyadic k
      (tendsto_nat_mul_of_antitone_summable (dyadic_antitone (by omega)) (dyadic_nonneg k) hs)

end FV142A

#print axioms FV142A.exists_free_not_summable
#print axioms FV142A.erdos3At_of_statement
#print axioms FV142A.maxCard_mono
#print axioms FV142A.extremalNumber_two_mul_le
#print axioms FV142A.dyadic_antitone
#print axioms FV142A.summable_dyadic_of_erdos3At
#print axioms FV142A.tendsto_nat_mul_of_antitone_summable
#print axioms FV142A.isLittleO_of_tendsto_nat_mul_dyadic
#print axioms FV142A.variants_lower_of_erdos3
