/-
SPDX-License-Identifier: Apache-2.0
Grok seat (Lean CI lane), 2 Dec 2026 PT. AI-assisted; kernel-checked, not peer-reviewed.

GrokThm513.lean : Theorem 5.13 formalization, general sound rational dual-certificate checker for the
round-2 Sherali–Adams LP on H_3(N), Fekete limit, complete block-cover induction (N ≥ 17), lower
half (N ≤ 16), and a kernel-checked formal-audit finding on `GrokU.feasible`.

Key results (all sorry-free, no `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`):
1. **Audit of `GrokU.feasible` (`grokU_four_sevenths_barrier`)**: because `GrokU.lean:51` restricts
   pair-lifted 3-AP inequalities to `{u, v} ⊆ {a, b, c}` rather than arbitrary pairs `u < v < N`,
   the symmetric 4/7 moment vector is feasible for `GrokU.feasible N` for EVERY `N`, proving
   `4 * N / 7 ≤ GrokU.U N` (hence `¬ GrokU.U N < N / 2` for every `N ≥ 1`).
2. **Full round-2 Sherali–Adams LP (`feasibleFull`, `UFull`)**: identical to `GrokU.feasible` / `GrokU.U`
   with `u < v < N` matching `sa_r2_lp.py` and `verify_sa_round2_certs.py` verbatim, together with all
   four Lemma 5.12 properties (`UFull_one`, `UFull_three`, `UFull_subadditive`, `r3_le_UFull`).
3. **Atom-sum [0, 1] moment bounds (`zero_le_moment_le_one`)**: for `N ≥ 3`, every degree-≤3 moment
   of any feasible vector lies in `[0, 1]` by an exact inclusion–exclusion involution over 3-variable atoms.
4. **General sound rational dual-certificate verifier (`DualTag`, `DualCert`, `UFull_le_of_dualCert`,
   `U_le_of_dualCert_intra`)**: exact integer O(M log M) polynomial accumulation over `atom`, `ap0`,
   and `ap2` tags with exact `[0, 1]` residual slack absorption. Live kernel-verified on:
   - `cert3` (`UFull 3 ≤ 2`, `U 3 ≤ 2`),
   - `cert5` (`UFull 5 ≤ 4`, exercising `atom` + external `ap2`),
   - `cert10` (the 116-term `lab/atlas_review_20261130/sa_N10.json` certificate, proving unconditionally
     `UFull 10 ≤ 137 / 27` and strictly separating `UFull 10 < GrokU.U 10` in the Lean kernel!).
5. **Fekete limit (`tendsto_UFull_div`, `UFull_lim_le_div`, `thm5_13_limit_of_N26`)** and
   `U_lim_ge_four_sevenths`.
6. **Complete block-cover induction (`thm5_13_below_half_all_N` for all `N ≥ 17`,
   `thm5_13_below_half_ge_27_of_SA_BLOCKS` for all `N ≥ 27`)** and **unconditional lower half
   (`thm5_13_ge_half_le_16` for all `N ≤ 16`)**.
-/
import GrokU
import GrokCor54

open Filter Topology FV142B

namespace GrokU

/-! ## Section 1. Atom expansion identities and the [0, 1] moment bound -/

lemma atomVal_empty_neg (y : Moment) (T : Finset ℕ) :
    atomVal y T ∅ = y T := by
  simp [atomVal]

lemma atomVal_insert_neg (y : Moment) {T neg : Finset ℕ} {x : ℕ}
    (hxT : x ∈ T) (hxneg : x ∉ neg) :
    atomVal y T (insert x neg) = atomVal y (T.erase x) neg - atomVal y T neg := by
  classical
  unfold atomVal
  rw [Finset.powerset_insert, Finset.sum_union]
  · have h1 : ∀ K ∈ neg.powerset,
        (T \ insert x neg) ∪ K = ((T.erase x) \ neg) ∪ K := by
      intro K _
      ext u
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      tauto
    have h2 : ∀ K ∈ neg.powerset,
        (-1 : ℝ) ^ (insert x K).card * y ((T \ insert x neg) ∪ insert x K) =
        -((-1 : ℝ) ^ K.card * y ((T \ neg) ∪ K)) := by
      intro K hK
      have hxK : x ∉ K := fun h => hxneg (Finset.mem_powerset.mp hK h)
      have hset : (T \ insert x neg) ∪ insert x K = (T \ neg) ∪ K := by
        ext u
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, not_or]
        constructor
        · rintro (⟨huT, _, huneg⟩ | rfl | huK)
          · exact Or.inl ⟨huT, huneg⟩
          · exact Or.inl ⟨hxT, hxneg⟩
          · exact Or.inr huK
        · rintro (⟨huT, huneg⟩ | huK)
          · by_cases hux : u = x
            · subst hux; exact Or.inr (Or.inl rfl)
            · exact Or.inl ⟨huT, hux, huneg⟩
          · exact Or.inr (Or.inr huK)
      rw [Finset.card_insert_of_notMem hxK, pow_succ, hset]
      ring
    have hinj : Set.InjOn (insert x) (neg.powerset : Set (Finset ℕ)) := by
      intro K hK L hL hKL
      have hxK : x ∉ K := fun h => hxneg (Finset.mem_powerset.mp hK h)
      have hxL : x ∉ L := fun h => hxneg (Finset.mem_powerset.mp hL h)
      have := congrArg (fun s => s.erase x) hKL
      simpa [Finset.erase_insert hxK, Finset.erase_insert hxL] using this
    rw [Finset.sum_image hinj, Finset.sum_congr rfl (fun K hK => by rw [h1 K hK]),
      Finset.sum_congr rfl h2, Finset.sum_neg_distrib, sub_eq_add_neg]
  · rw [Finset.disjoint_left]
    intro K hK hK'
    obtain ⟨L, _, rfl⟩ := Finset.mem_image.mp hK'
    exact hxneg (Finset.mem_powerset.mp hK (Finset.mem_insert_self x L))

lemma atomVal_singleton_neg (y : Moment) {T : Finset ℕ} {x : ℕ} (hxT : x ∈ T) :
    atomVal y T {x} = y (T.erase x) - y T := by
  rw [show ({x} : Finset ℕ) = insert x ∅ from rfl, atomVal_insert_neg y hxT (by simp),
    atomVal_empty_neg, atomVal_empty_neg]

lemma atomVal_pair_neg (y : Moment) {T : Finset ℕ} {x z : ℕ}
    (hxT : x ∈ T) (hzT : z ∈ T) (hxz : x ≠ z) :
    atomVal y T {x, z} = y ((T.erase x).erase z) - y (T.erase x) - y (T.erase z) + y T := by
  rw [atomVal_insert_neg y hxT (by simp [hxz]),
    atomVal_singleton_neg y (Finset.mem_erase.mpr ⟨hxz.symm, hzT⟩),
    atomVal_singleton_neg y hzT]
  ring

lemma atomVal_triple_neg (y : Moment) {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    atomVal y {a, b, c} {a, b, c} =
    y ∅ - y {a} - y {b} - y {c} + y {a, b} + y {a, c} + y {b, c} - y {a, b, c} := by
  have e1 : ({a, b, c} : Finset ℕ).erase a = {b, c} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega
  have e2 : ({b, c} : Finset ℕ).erase b = {c} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega
  have e3 : ({c} : Finset ℕ).erase c = ∅ := by simp
  have e4 : ({b, c} : Finset ℕ).erase c = {b} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega
  have e5 : ({a, b, c} : Finset ℕ).erase b = {a, c} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega
  have e6 : ({a, c} : Finset ℕ).erase c = {a} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega
  have e7 : ({a, b, c} : Finset ℕ).erase c = {a, b} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [atomVal_insert_neg y (by simp) (by simp [hab, hac]), e1,
    atomVal_pair_neg y (by simp) (by simp) hbc,
    atomVal_pair_neg y (by simp) (by simp) hbc,
    e2, e3, e4, e5, e6, e7]
  ring

/-- Inclusion–exclusion involution: summing `atomVal y T neg` over `neg ⊆ T \ S` recovers `y S`. -/
theorem sum_atomVal_eq (y : Moment) {S T : Finset ℕ} (hST : S ⊆ T) :
    ∑ neg ∈ (T \ S).powerset, atomVal y T neg = y S := by
  classical
  set R : Finset ℕ := T \ S
  let P : Finset (Σ _ : Finset ℕ, Finset ℕ) := R.powerset.sigma (fun X => X.powerset)
  have hsigma :
      ∑ neg ∈ R.powerset, atomVal y T neg =
      ∑ p ∈ P, (-1 : ℝ) ^ p.2.card * y ((T \ p.1) ∪ p.2) := by
    unfold atomVal
    exact Finset.sum_sigma' R.powerset (fun X => X.powerset)
      (fun neg K => (-1 : ℝ) ^ K.card * y ((T \ neg) ∪ K))
  let inv : (Σ _ : Finset ℕ, Finset ℕ) → (Σ _ : Finset ℕ, Finset ℕ) :=
    fun p => ⟨(R \ p.1) ∪ p.2, p.2⟩
  have hinv_mem : ∀ p ∈ P, inv p ∈ P := by
    intro p hp
    rcases p with ⟨X, K⟩
    rw [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_powerset] at hp ⊢
    exact ⟨Finset.union_subset Finset.sdiff_subset (hp.2.trans hp.1), Finset.subset_union_right⟩
  have hinv_inv : ∀ p ∈ P, inv (inv p) = p := by
    intro p hp
    rcases p with ⟨X, K⟩
    rw [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_powerset] at hp
    simp only [inv, Sigma.mk.inj_iff, heq_eq_eq, and_true]
    ext x
    have hXR := hp.1
    have hKX := hp.2
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (⟨hxR, hnot⟩ | hxK)
      · by_contra hxX
        exact hnot (Or.inl ⟨hxR, hxX⟩)
      · exact hKX hxK
    · intro hxX
      by_cases hxK : x ∈ K
      · exact Or.inr hxK
      · exact Or.inl ⟨hXR hxX, fun h => by rcases h with ⟨_, hnx⟩ | hk <;> contradiction⟩
  have hset_eq : ∀ p ∈ P, (T \ p.1) ∪ p.2 = S ∪ (inv p).1 := by
    intro p hp
    rcases p with ⟨X, K⟩
    rw [Finset.mem_sigma, Finset.mem_powerset, Finset.mem_powerset] at hp
    have hXR := hp.1
    have hKX := hp.2
    ext x
    simp only [inv, R, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (⟨hxT, hxX⟩ | hxK)
      · by_cases hxS : x ∈ S
        · exact Or.inl hxS
        · exact Or.inr (Or.inl ⟨⟨hxT, hxS⟩, hxX⟩)
      · exact Or.inr (Or.inr hxK)
    · rintro (hxS | ⟨⟨hxT, _⟩, hxX⟩ | hxK)
      · refine Or.inl ⟨hST hxS, fun hxX => ?_⟩
        exact (Finset.mem_sdiff.mp (hXR hxX)).2 hxS
      · exact Or.inl ⟨hxT, hxX⟩
      · exact Or.inr hxK
  have hrew :
      ∑ p ∈ P, (-1 : ℝ) ^ p.2.card * y ((T \ p.1) ∪ p.2) =
      ∑ p ∈ P, (-1 : ℝ) ^ p.2.card * y (S ∪ p.1) := by
    rw [Finset.sum_congr rfl (fun p hp => by rw [hset_eq p hp])]
    refine Finset.sum_nbij' inv inv hinv_mem hinv_mem hinv_inv hinv_inv ?_
    intro p _
    rfl
  have hsigma2 :
      ∑ p ∈ P, (-1 : ℝ) ^ p.2.card * y (S ∪ p.1) =
      ∑ U ∈ R.powerset, ∑ K ∈ U.powerset, (-1 : ℝ) ^ K.card * y (S ∪ U) :=
    (Finset.sum_sigma' R.powerset (fun X => X.powerset)
      (fun U K => (-1 : ℝ) ^ K.card * y (S ∪ U))).symm
  rw [hsigma, hrew, hsigma2]
  have hgroup :
      (∑ U ∈ R.powerset, ∑ K ∈ U.powerset, (-1 : ℝ) ^ K.card * y (S ∪ U)) =
      ∑ U ∈ R.powerset, if U = ∅ then y (S ∪ U) else 0 := by
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [← Finset.sum_mul, sum_powerset_neg_one]
    split_ifs <;> ring
  rw [hgroup, Finset.sum_ite_eq']
  simp

lemma exists_ordered_triple {u : Finset ℕ} (hu : u.card = 3) :
    ∃ a b c : ℕ, a < b ∧ b < c ∧ u = {a, b, c} := by
  classical
  have hne : u.Nonempty := Finset.card_pos.mp (by omega)
  let a := u.min' hne
  have ha_mem : a ∈ u := Finset.min'_mem u hne
  let u1 := u.erase a
  have hu1_card : u1.card = 2 := by rw [Finset.card_erase_of_mem ha_mem, hu]
  have hu1_ne : u1.Nonempty := Finset.card_pos.mp (by omega)
  let b := u1.min' hu1_ne
  have hb_mem1 : b ∈ u1 := Finset.min'_mem u1 hu1_ne
  have hb_ne_a : b ≠ a := (Finset.mem_erase.mp hb_mem1).1
  have hb_mem : b ∈ u := (Finset.mem_erase.mp hb_mem1).2
  have hab : a < b := lt_of_le_of_ne (Finset.min'_le u b hb_mem) (Ne.symm hb_ne_a)
  let u2 := u1.erase b
  have hu2_card : u2.card = 1 := by rw [Finset.card_erase_of_mem hb_mem1, hu1_card]
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hu2_card
  have hc_mem2 : c ∈ u2 := by rw [hc_eq]; simp
  have hc_ne_b : c ≠ b := (Finset.mem_erase.mp hc_mem2).1
  have hc_mem1 : c ∈ u1 := (Finset.mem_erase.mp hc_mem2).2
  have hbc : b < c := lt_of_le_of_ne (Finset.min'_le u1 c hc_mem1) (Ne.symm hc_ne_b)
  refine ⟨a, b, c, hab, hbc, ?_⟩
  have hu1_eq : u1 = insert b {c} := by
    rw [← hc_eq, Finset.insert_erase hb_mem1]
  rw [← Finset.insert_erase ha_mem, show u.erase a = u1 from rfl, hu1_eq]

lemma exists_triple_superset {N : ℕ} (hN : 3 ≤ N) {S : Finset ℕ}
    (hsub : S ⊆ Finset.range N) (hcard : S.card ≤ 3) :
    ∃ a b c : ℕ, a < b ∧ b < c ∧ c < N ∧ S ⊆ {a, b, c} := by
  classical
  have hd : 3 - S.card ≤ (Finset.range N \ S).card := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_range]
    omega
  obtain ⟨W, hWsub, hWcard⟩ := Finset.exists_subset_card_eq hd
  have hdisj : Disjoint S W :=
    Finset.disjoint_left.mpr fun x hxS hxW => (Finset.mem_sdiff.mp (hWsub hxW)).2 hxS
  have huR : S ∪ W ⊆ Finset.range N :=
    Finset.union_subset hsub (hWsub.trans Finset.sdiff_subset)
  have hucard : (S ∪ W).card = 3 := by
    rw [Finset.card_union_of_disjoint hdisj, hWcard]
    omega
  obtain ⟨a, b, c, hab, hbc, heq⟩ := exists_ordered_triple hucard
  have hc : c < N := Finset.mem_range.mp (huR (by rw [heq]; simp))
  exact ⟨a, b, c, hab, hbc, hc, by rw [← heq]; exact Finset.subset_union_left⟩

/-- For `N ≥ 3`, every degree-≤3 moment of a `GrokU.feasible` vector lies in `[0, 1]`. -/
theorem zero_le_moment_le_one {N : ℕ} (hN : 3 ≤ N) {y : Moment} (hy : feasible N y)
    {S : Finset ℕ} (hsub : S ⊆ Finset.range N) (hcard : S.card ≤ 3) :
    0 ≤ y S ∧ y S ≤ 1 := by
  obtain ⟨a, b, c, hab, hbc, hc, hST⟩ := exists_triple_superset hN hsub hcard
  set T : Finset ℕ := {a, b, c}
  have hnonneg : ∀ neg ∈ T.powerset, 0 ≤ atomVal y T neg := fun neg hneg =>
    hy.2.2.2.2.2.1 a b c hab hbc hc neg (Finset.mem_powerset.mp hneg)
  have hyS : y S = ∑ neg ∈ (T \ S).powerset, atomVal y T neg :=
    (sum_atomVal_eq y hST).symm
  have hy0 : (1 : ℝ) = ∑ neg ∈ T.powerset, atomVal y T neg := by
    have := sum_atomVal_eq y (Finset.empty_subset T)
    simpa [hy.1] using this.symm
  have hpow : (T \ S).powerset ⊆ T.powerset := Finset.powerset_mono.mpr Finset.sdiff_subset
  refine ⟨?_, ?_⟩
  · rw [hyS]
    exact Finset.sum_nonneg fun neg hneg => hnonneg neg (hpow hneg)
  · rw [hyS, hy0]
    exact Finset.sum_le_sum_of_subset_of_nonneg hpow fun neg hneg _ => hnonneg neg hneg

/-! ## Section 2. Kernel-checked audit of `GrokU.feasible` (`4N/7 ≤ GrokU.U N`) -/

/-- `S` is the underlying 3-element set of a 3-term arithmetic progression. -/
def Is3APSet (S : Finset ℕ) : Prop :=
  ∃ a b c : ℕ, Is3AP a b c ∧ S = {a, b, c}

/-- Symmetric 4/7 moment vector: `y(∅) = 1`, `y({i}) = 4/7`, `y({i,j}) = 2/7`,
`y({a,b,c}) = 0` on 3-APs and `1/7` on non-3-AP triples. -/
noncomputable def fourSeventhsMoment (N : ℕ) : Moment := by
  classical
  exact fun S =>
    if S ⊆ Finset.range N then
      if S.card = 0 then (1 : ℝ)
      else if S.card = 1 then (4 : ℝ) / 7
      else if S.card = 2 then (2 : ℝ) / 7
      else if S.card = 3 then if Is3APSet S then 0 else (1 : ℝ) / 7
      else 0
    else 0

private lemma fourSevenths_empty (N : ℕ) : fourSeventhsMoment N ∅ = 1 := by
  classical simp [fourSeventhsMoment]

private lemma fourSevenths_singleton {N i : ℕ} (hi : i < N) :
    fourSeventhsMoment N {i} = 4 / 7 := by
  classical
  have hsub : ({i} : Finset ℕ) ⊆ Finset.range N := singleton_subset_range hi
  simp [fourSeventhsMoment, hsub]

private lemma fourSevenths_pair {N x y : ℕ} (hxy : x ≠ y) (hx : x < N) (hy : y < N) :
    fourSeventhsMoment N {x, y} = 2 / 7 := by
  classical
  have hsub : ({x, y} : Finset ℕ) ⊆ Finset.range N := pair_subset_range hx hy
  have hcard : ({x, y} : Finset ℕ).card = 2 := Finset.card_pair hxy
  simp [fourSeventhsMoment, hsub, hcard]

private lemma fourSevenths_triple_ap {N a b c : ℕ} (h : Is3AP a b c) (hc : c < N) :
    fourSeventhsMoment N {a, b, c} = 0 := by
  classical
  have hsub : ({a, b, c} : Finset ℕ) ⊆ Finset.range N :=
    triple_subset_range (lt_of_Is3AP_left h hc) (lt_of_Is3AP_mid h hc) hc
  have hcard : ({a, b, c} : Finset ℕ).card = 3 := card_triple h.1 h.2.1
  have hap : Is3APSet {a, b, c} := ⟨a, b, c, h, rfl⟩
  simp [fourSeventhsMoment, hsub, hcard, hap]

private lemma fourSevenths_triple_bounds {N a b c : ℕ} (hab : a < b) (hbc : b < c) (hc : c < N) :
    0 ≤ fourSeventhsMoment N {a, b, c} ∧ fourSeventhsMoment N {a, b, c} ≤ 1 / 7 := by
  classical
  have hsub : ({a, b, c} : Finset ℕ) ⊆ Finset.range N :=
    triple_subset_range (lt_trans hab (lt_trans hbc hc)) (lt_trans hbc hc) hc
  have hcard : ({a, b, c} : Finset ℕ).card = 3 := card_triple hab hbc
  simp only [fourSeventhsMoment, hsub, ↓reduceIte, hcard, OfNat.ofNat_ne_zero,
    Nat.reduceEqDiff]
  split_ifs <;> norm_num

private lemma fourSevenths_atom_nonneg {N a b c : ℕ} (hab : a < b) (hbc : b < c) (hc : c < N)
    {neg : Finset ℕ} (hneg : neg ⊆ {a, b, c}) :
    0 ≤ atomVal (fourSeventhsMoment N) {a, b, c} neg := by
  classical
  have ha : a < N := lt_trans hab (lt_trans hbc hc)
  have hb : b < N := lt_trans hbc hc
  have hab' : a ≠ b := ne_of_lt hab
  have hac' : a ≠ c := ne_of_lt (lt_trans hab hbc)
  have hbc' : b ≠ c := ne_of_lt hbc
  have h0 : fourSeventhsMoment N ∅ = 1 := fourSevenths_empty N
  have hA : fourSeventhsMoment N {a} = 4 / 7 := fourSevenths_singleton ha
  have hB : fourSeventhsMoment N {b} = 4 / 7 := fourSevenths_singleton hb
  have hC : fourSeventhsMoment N {c} = 4 / 7 := fourSevenths_singleton hc
  have hAB : fourSeventhsMoment N {a, b} = 2 / 7 := fourSevenths_pair hab' ha hb
  have hAC : fourSeventhsMoment N {a, c} = 2 / 7 := fourSevenths_pair hac' ha hc
  have hBC : fourSeventhsMoment N {b, c} = 2 / 7 := fourSevenths_pair hbc' hb hc
  obtain ⟨ht0, ht1⟩ := fourSevenths_triple_bounds hab hbc hc
  have e1 : ({a, b, c} : Finset ℕ).erase a = {b, c} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega
  have e2 : ({b, c} : Finset ℕ).erase b = {c} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega
  have e4 : ({b, c} : Finset ℕ).erase c = {b} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega
  have e5 : ({a, b, c} : Finset ℕ).erase b = {a, c} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega
  have e6 : ({a, c} : Finset ℕ).erase c = {a} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega
  have e7 : ({a, b, c} : Finset ℕ).erase c = {a, b} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega
  have heq : neg =
      (if a ∈ neg then ({a} : Finset ℕ) else ∅) ∪
      (if b ∈ neg then ({b} : Finset ℕ) else ∅) ∪
      (if c ∈ neg then ({c} : Finset ℕ) else ∅) := by
    ext x
    simp only [Finset.mem_union]
    constructor
    · intro hx
      rcases mem_of_triple (hneg hx) with rfl | rfl | rfl <;> simp [hx]
    · rintro ((h | h) | h) <;> split_ifs at h with hm <;> simp_all
  rw [heq]
  by_cases ha' : a ∈ neg <;> by_cases hb' : b ∈ neg <;> by_cases hc' : c ∈ neg
  · have hset : ({a} : Finset ℕ) ∪ {b} ∪ {c} = {a, b, c} := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    simp only [ha', hb', hc', ↓reduceIte, hset]
    rw [atomVal_triple_neg _ hab' hac' hbc', h0, hA, hB, hC, hAB, hAC, hBC]
    linarith
  · have hset : ({a} : Finset ℕ) ∪ {b} ∪ ∅ = {a, b} := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty]; tauto
    simp only [ha', hb', hc', ↓reduceIte, hset]
    rw [atomVal_pair_neg _ (by simp) (by simp) hab', e1, e2, e5, hC, hAC, hBC]
    linarith
  · have hset : ({a} : Finset ℕ) ∪ ∅ ∪ {c} = {a, c} := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty]; tauto
    simp only [ha', hb', hc', ↓reduceIte, hset]
    rw [atomVal_pair_neg _ (by simp) (by simp) hac', e1, e4, e7, hB, hAB, hBC]
    linarith
  · have hset : ({a} : Finset ℕ) ∪ ∅ ∪ ∅ = {a} := by simp
    simp only [ha', hb', hc', ↓reduceIte, hset]
    rw [atomVal_singleton_neg _ (by simp), e1, hBC]
    linarith
  · have hset : (∅ : Finset ℕ) ∪ {b} ∪ {c} = {b, c} := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty]; tauto
    simp only [ha', hb', hc', ↓reduceIte, hset]
    rw [atomVal_pair_neg _ (by simp) (by simp) hbc', e5, e6, e7, hA, hAB, hAC]
    linarith
  · have hset : (∅ : Finset ℕ) ∪ {b} ∪ ∅ = {b} := by simp
    simp only [ha', hb', hc', ↓reduceIte, hset]
    rw [atomVal_singleton_neg _ (by simp), e5, hAC]
    linarith
  · have hset : (∅ : Finset ℕ) ∪ ∅ ∪ {c} = {c} := by simp
    simp only [ha', hb', hc', ↓reduceIte, hset]
    rw [atomVal_singleton_neg _ (by simp), e7, hAB]
    linarith
  · have hset : (∅ : Finset ℕ) ∪ ∅ ∪ ∅ = ∅ := by simp
    simp only [ha', hb', hc', ↓reduceIte, hset, atomVal_empty_neg]
    exact ht0

private lemma pair_subset_triple_cases {a b c u v : ℕ} (hab : a < b) (hbc : b < c)
    (huv : u < v) (hsub : ({u, v} : Finset ℕ) ⊆ {a, b, c}) :
    (u = a ∧ v = b) ∨ (u = a ∧ v = c) ∨ (u = b ∧ v = c) := by
  have hu := mem_of_triple (hsub (by simp : u ∈ ({u, v} : Finset ℕ)))
  have hv := mem_of_triple (hsub (by simp : v ∈ ({u, v} : Finset ℕ)))
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> omega

private lemma union_sing_pair_1 (x y : ℕ) : (({x} : Finset ℕ) ∪ {x, y}) = {x, y} :=
  Finset.union_eq_right.mpr (by simp)

private lemma union_sing_pair_2 (x y : ℕ) : (({y} : Finset ℕ) ∪ {x, y}) = {x, y} :=
  Finset.union_eq_right.mpr (by simp)

private lemma union_sing_pair_3a (a b c : ℕ) : (({c} : Finset ℕ) ∪ {a, b}) = {a, b, c} := by
  ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma union_sing_pair_3b (a b c : ℕ) : (({b} : Finset ℕ) ∪ {a, c}) = {a, b, c} := by
  ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma union_sing_pair_3c (a b c : ℕ) : (({a} : Finset ℕ) ∪ {b, c}) = {a, b, c} := by
  ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]

private lemma fourSevenths_ap2_intra_nonneg {N a b c u v kind : ℕ}
    (h3 : Is3AP a b c) (hc : c < N) (huv : u < v) (hsub : ({u, v} : Finset ℕ) ⊆ {a, b, c})
    (hk : kind ≤ 3) :
    0 ≤ ap2Val (fourSeventhsMoment N) a b c u v kind := by
  have ha : a < N := lt_of_Is3AP_left h3 hc
  have hb : b < N := lt_of_Is3AP_mid h3 hc
  have hab' : a ≠ b := ne_of_lt h3.1
  have hac' : a ≠ c := ne_of_lt (lt_trans h3.1 h3.2.1)
  have hbc' : b ≠ c := ne_of_lt h3.2.1
  have hA := fourSevenths_singleton ha
  have hB := fourSevenths_singleton hb
  have hC := fourSevenths_singleton hc
  have hAB := fourSevenths_pair hab' ha hb
  have hAC := fourSevenths_pair hac' ha hc
  have hBC := fourSevenths_pair hbc' hb hc
  have hBA := fourSevenths_pair hab'.symm hb ha
  have hCA := fourSevenths_pair hac'.symm hc ha
  have hCB := fourSevenths_pair hbc'.symm hc hb
  have hABC := fourSevenths_triple_ap h3 hc
  have hcases := pair_subset_triple_cases h3.1 h3.2.1 huv hsub
  have s_self (x : ℕ) : ({x} ∪ {x} : Finset ℕ) = {x} := by simp
  have s_pair (x y : ℕ) : ({x} ∪ {y} : Finset ℕ) = {x, y} := Finset.insert_eq x {y}
  rcases hcases with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rw [hu, hv]
    interval_cases kind
    · simp only [ap2Val, union_sing_pair_1, union_sing_pair_2, union_sing_pair_3a, hAB, hABC]; norm_num
    · simp only [ap2Val, union_sing_pair_1, union_sing_pair_2, union_sing_pair_3a, s_self, s_pair,
        hA, hAB, hBA, hCA, hABC]; norm_num
    · simp only [ap2Val, union_sing_pair_1, union_sing_pair_2, union_sing_pair_3a, s_self, s_pair,
        hB, hAB, hCB, hABC]; norm_num
    · simp only [ap2Val, union_sing_pair_1, union_sing_pair_2, union_sing_pair_3a, s_self, s_pair,
        hA, hB, hC, hAB, hBA, hCA, hCB, hABC]; norm_num
  · rw [hu, hv]
    interval_cases kind
    · simp only [ap2Val, union_sing_pair_1, union_sing_pair_2, union_sing_pair_3b, hAC, hABC]; norm_num
    · simp only [ap2Val, union_sing_pair_1, union_sing_pair_2, union_sing_pair_3b, s_self, s_pair,
        hA, hAC, hBA, hCA, hABC]; norm_num
    · simp only [ap2Val, union_sing_pair_1, union_sing_pair_2, union_sing_pair_3b, s_self, s_pair,
        hC, hAC, hBC, hABC]; norm_num
    · simp only [ap2Val, union_sing_pair_1, union_sing_pair_2, union_sing_pair_3b, s_self, s_pair,
        hA, hB, hC, hAC, hBA, hBC, hCA, hABC]; norm_num
  · rw [hu, hv]
    interval_cases kind
    · simp only [ap2Val, union_sing_pair_1, union_sing_pair_2, union_sing_pair_3c, hBC, hABC]; norm_num
    · simp only [ap2Val, union_sing_pair_1, union_sing_pair_2, union_sing_pair_3c, s_self, s_pair,
        hB, hAB, hBC, hCB, hABC]; norm_num
    · simp only [ap2Val, union_sing_pair_1, union_sing_pair_2, union_sing_pair_3c, s_self, s_pair,
        hC, hAC, hBC, hABC]; norm_num
    · simp only [ap2Val, union_sing_pair_1, union_sing_pair_2, union_sing_pair_3c, s_self, s_pair,
        hA, hB, hC, hAB, hAC, hBC, hCB, hABC]; norm_num

/-- The symmetric 4/7 moment vector is feasible for `GrokU.feasible N` for EVERY `N`. -/
theorem feasible_fourSevenths (N : ℕ) : feasible N (fourSeventhsMoment N) := by
  classical
  refine ⟨fourSevenths_empty N, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S hS
    simp only [fourSeventhsMoment]
    split_ifs <;> first | rfl | omega
  · intro S hS
    simp [fourSeventhsMoment, hS]
  · intro a b c h3 hc
    exact fourSevenths_triple_ap h3 hc
  · intro i hi
    rw [fourSevenths_singleton hi]
    norm_num
  · intro a b c hab hbc hc neg hneg
    exact fourSevenths_atom_nonneg hab hbc hc hneg
  · intro a b c h3 hc
    rw [fourSevenths_singleton (lt_of_Is3AP_left h3 hc),
      fourSevenths_singleton (lt_of_Is3AP_mid h3 hc),
      fourSevenths_singleton hc]
    norm_num
  · intro a b c h3 hc u v huv hsub kind hk
    exact fourSevenths_ap2_intra_nonneg h3 hc huv hsub hk

/-- **Audit theorem:** because `GrokU.feasible` (`GrokU.lean:51`) restricts `ap2Val` to intra-AP
pairs `{u, v} ⊆ {a, b, c}`, `GrokU.U N ≥ 4N/7` for EVERY `N`. -/
theorem grokU_four_sevenths_barrier (N : ℕ) : (4 : ℝ) * N / 7 ≤ U N := by
  have hobj : obj (fourSeventhsMoment N) N = (4 : ℝ) * N / 7 := by
    unfold obj
    have hsum : ∑ i ∈ Finset.range N, fourSeventhsMoment N {i} =
        ∑ _i ∈ Finset.range N, ((4 : ℝ) / 7) :=
      Finset.sum_congr rfl fun i hi => fourSevenths_singleton (Finset.mem_range.mp hi)
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  exact hobj ▸ le_U (feasible_fourSevenths N)

/-- Consequence: `GrokU.U N < N / 2` is FALSE for every `N ≥ 1`. -/
theorem grokU_not_below_half {N : ℕ} (hN : 1 ≤ N) : ¬ U N < (N : ℝ) / 2 := by
  have h47 := grokU_four_sevenths_barrier N
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  linarith

/-! ## Section 3. Repaired full round-2 Sherali–Adams LP (`feasibleFull`, `UFull`) -/

/-- Full linear round-2 Sherali–Adams feasibility on `{0, …, N-1}`: every 3-AP inequality is lifted
by EVERY pair `u < v < N`, matching `sa_r2_lp.py` and `verify_sa_round2_certs.py` verbatim. -/
def feasibleFull (N : ℕ) (y : Moment) : Prop :=
  y ∅ = 1 ∧
  (∀ S : Finset ℕ, 3 < S.card → y S = 0) ∧
  (∀ S : Finset ℕ, ¬ S ⊆ Finset.range N → y S = 0) ∧
  (∀ a b c, Is3AP a b c → c < N → y {a, b, c} = 0) ∧
  (∀ i, i < N → 0 ≤ y {i} ∧ y {i} ≤ 1) ∧
  (∀ a b c, a < b → b < c → c < N → ∀ neg ⊆ ({a, b, c} : Finset ℕ),
      0 ≤ atomVal y {a, b, c} neg) ∧
  (∀ a b c, Is3AP a b c → c < N → 0 ≤ (2 : ℝ) - y {a} - y {b} - y {c}) ∧
  (∀ a b c, Is3AP a b c → c < N → ∀ u v, u < v → v < N →
      ∀ kind ≤ 3, 0 ≤ ap2Val y a b c u v kind)

/-- True round-2 Sherali–Adams optimum `U_full(N)`. -/
noncomputable def UFull (N : ℕ) : ℝ :=
  sSup {t | ∃ y, feasibleFull N y ∧ obj y N = t}

lemma feasibleFull.to_feasible {N : ℕ} {y : Moment} (hy : feasibleFull N y) : feasible N y := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hy
  refine ⟨h1, h2, h3, h4, h5, h6, h7, fun a b c hap hc u v huv hsub kind hk => ?_⟩
  exact h8 a b c hap hc u v huv (pair_lt_of_subset hap hc hsub).2 kind hk

lemma feasibleFull_empty (N : ℕ) : feasibleFull N (indicator (∅ : Finset ℕ)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ := feasible_empty N
  refine ⟨h1, h2, h3, h4, h5, h6, h7, fun a b c _ _ u v _ _ kind hk => ?_⟩
  have h0 : ∀ T : Finset ℕ, indicator (∅ : Finset ℕ) T = if T = ∅ then (1 : ℝ) else 0 :=
    indicator_eq_ite_empty
  interval_cases kind <;> simp [ap2Val, h0, Finset.insert_ne_empty, Finset.singleton_ne_empty]

lemma UFull_nonempty (N : ℕ) : {t | ∃ y, feasibleFull N y ∧ obj y N = t}.Nonempty :=
  ⟨obj (indicator ∅) N, indicator ∅, feasibleFull_empty N, rfl⟩

lemma UFull_bdd (N : ℕ) : BddAbove {t | ∃ y, feasibleFull N y ∧ obj y N = t} :=
  ⟨N, by rintro t ⟨y, hy, rfl⟩; exact obj_le_N hy.to_feasible⟩

lemma le_UFull {N : ℕ} {y : Moment} (hy : feasibleFull N y) : obj y N ≤ UFull N :=
  le_csSup (UFull_bdd N) ⟨y, hy, rfl⟩

theorem UFull_le_GrokU (N : ℕ) : UFull N ≤ U N := by
  apply csSup_le (UFull_nonempty N)
  rintro t ⟨y, hy, rfl⟩
  exact le_U hy.to_feasible

theorem UFull_one : UFull 1 ≤ 1 := (UFull_le_GrokU 1).trans U_one
theorem UFull_three : UFull 3 ≤ 2 := (UFull_le_GrokU 3).trans U_three

lemma feasibleFull_restrict {y : Moment} {N M : ℕ} (hNM : N ≤ M) (hy : feasibleFull M y) :
    feasibleFull N (restrict y N) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ := feasible_restrict hNM hy.to_feasible
  refine ⟨h1, h2, h3, h4, h5, h6, h7, fun a b c h3' hc u v huv hv kind hk => ?_⟩
  have ha := lt_of_Is3AP_left h3' hc
  have hb := lt_of_Is3AP_mid h3' hc
  have hu : u < N := lt_trans huv hv
  have h := hy.2.2.2.2.2.2.2 a b c h3' (lt_of_lt_of_le hc hNM) u v huv (lt_of_lt_of_le hv hNM) kind hk
  simpa [ap2Val_restrict y N a b c u v kind ha hb hc hu hv] using h

lemma feasibleFull_slice {y : Moment} {off M : ℕ} (hy : feasibleFull (off + M) y) :
    feasibleFull M (slice y off M) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ := feasible_slice (off := off) (M := M) hy.to_feasible
  refine ⟨h1, h2, h3, h4, h5, h6, h7, fun a b c h3' hc u v huv hv kind hk => ?_⟩
  have ha := lt_of_Is3AP_left h3' hc
  have hb := lt_of_Is3AP_mid h3' hc
  have hu : u < M := lt_trans huv hv
  have h := hy.2.2.2.2.2.2.2 (a + off) (b + off) (c + off) (Is3AP_add.mpr h3')
    (mem_range_of_add hc) (u + off) (v + off) (Nat.add_lt_add_right huv off)
    (mem_range_of_add hv) kind hk
  simpa [ap2Val_slice y off M a b c u v kind ha hb hc hu hv] using h

/-- Lemma 5.12 (subadditivity) for the true full round-2 SA LP `UFull`. -/
theorem UFull_subadditive : ∀ a b : ℕ, UFull (a + b) ≤ UFull a + UFull b := by
  intro a b
  apply csSup_le (UFull_nonempty (a + b))
  rintro t ⟨y, hy, rfl⟩
  have h1 : feasibleFull a (restrict y a) := feasibleFull_restrict (Nat.le_add_right a b) hy
  have h2 : feasibleFull b (slice y a b) := feasibleFull_slice (off := a) (M := b) hy
  have hsplit := obj_split y a b
  have := add_le_add (le_UFull h1) (le_UFull h2)
  linarith

private lemma ap2Val_indicator_nonneg_full {S : Finset ℕ} {a b c u v kind : ℕ}
    (hfree : IsAPOfLengthFree (S : Set ℕ) 3) (h : Is3AP a b c)
    (huv : u < v) (hk : kind ≤ 3) :
    0 ≤ ap2Val (indicator S) a b c u v kind := by
  let ind (x : ℕ) : ℝ := if x ∈ S then 1 else 0
  have hind01 (x : ℕ) : 0 ≤ ind x ∧ ind x ≤ 1 := by
    by_cases hx : x ∈ S <;> simp [ind, hx]
  have hsing (p : ℕ) : indicator S {p} = ind p := indicator_singleton S p
  have hpair : indicator S {u, v} = ind u * ind v := by
    rw [indicator_pair S huv]
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · simp [ind, hu, hv, pair_subset_of_mem hu hv]
    · have : ¬ ({u, v} : Finset ℕ) ⊆ S := fun hs => hv (hs (by simp))
      simp [ind, hu, hv, this]
    · have : ¬ ({u, v} : Finset ℕ) ⊆ S := fun hs => hu (hs (by simp))
      simp [ind, hu, hv, this]
    · have : ¬ ({u, v} : Finset ℕ) ⊆ S := fun hs => hu (hs (by simp))
      simp [ind, hu, hv, this]
  have hpu (p q : ℕ) : indicator S ({p} ∪ {q}) = ind p * ind q := by
    rw [indicator_of_card_le_three S _ (union_singleton_card_le_three p q)]
    by_cases hp : p ∈ S <;> by_cases hq : q ∈ S <;>
      simp [ind, hp, hq, Finset.insert_subset_iff]
  have hpuv (p : ℕ) : indicator S ({p} ∪ {u, v}) = ind p * ind u * ind v := by
    rw [indicator_of_card_le_three S _ (union_card_le_three p u v (card_pair huv))]
    by_cases hp : p ∈ S <;> by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
      simp [ind, hp, hu, hv, Finset.insert_subset_iff]
  have h2 : 0 ≤ 2 - ind a - ind b - ind c := by
    have := sum_indicators_le_two_of_free hfree h
    rw [hsing a, hsing b, hsing c] at this
    linarith
  have hu0 := (hind01 u).1
  have hu1 : 0 ≤ 1 - ind u := by linarith [(hind01 u).2]
  have hv0 := (hind01 v).1
  have hv1 : 0 ≤ 1 - ind v := by linarith [(hind01 v).2]
  interval_cases kind
  · have heq : ap2Val (indicator S) a b c u v 0 = (ind u * ind v) * (2 - ind a - ind b - ind c) := by
      simp only [ap2Val, hpair, hpuv]; ring
    rw [heq]; exact mul_nonneg (mul_nonneg hu0 hv0) h2
  · have heq : ap2Val (indicator S) a b c u v 1 =
        (ind u * (1 - ind v)) * (2 - ind a - ind b - ind c) := by
      simp only [ap2Val, hsing, hpair, hpu, hpuv]; ring
    rw [heq]; exact mul_nonneg (mul_nonneg hu0 hv1) h2
  · have heq : ap2Val (indicator S) a b c u v 2 =
        ((1 - ind u) * ind v) * (2 - ind a - ind b - ind c) := by
      simp only [ap2Val, hsing, hpair, hpu, hpuv]; ring
    rw [heq]; exact mul_nonneg (mul_nonneg hu1 hv0) h2
  · have heq : ap2Val (indicator S) a b c u v 3 =
        ((1 - ind u) * (1 - ind v)) * (2 - ind a - ind b - ind c) := by
      simp only [ap2Val, hsing, hpair, hpu, hpuv]; ring
    rw [heq]; exact mul_nonneg (mul_nonneg hu1 hv1) h2

lemma feasibleFull_indicator {N : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.range N) (hfree : IsAPOfLengthFree (S : Set ℕ) 3) :
    feasibleFull N (indicator S) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, _⟩ := feasible_indicator hS hfree
  exact ⟨h1, h2, h3, h4, h5, h6, h7,
    fun a b c h3' _ u v huv _ kind hk => ap2Val_indicator_nonneg_full hfree h3' huv hk⟩

/-- Lemma 5.12 (integral lower bound) for the true full round-2 SA LP `UFull`. -/
theorem r3_le_UFull (N : ℕ) : (maxCard 3 N : ℝ) ≤ UFull N := by
  obtain ⟨S, hsub, hfree, hcard⟩ := exists_maxCard_witness N
  let S0 := S.image (fun x : ℕ => x - 1)
  have hS0 : S0 ⊆ Finset.range N := shift_subset hsub
  have hk : (2 : ℕ) ≤ 3 := by omega
  have hfree0 : IsAPOfLengthFree (S0 : Set ℕ) (3 : ℕ∞) :=
    isAPOfLengthFree_of_apFree hk
      (apFree_shift hsub (apFree_of_isAPOfLengthFree hk hfree))
  have hfeas : feasibleFull N (indicator S0) := feasibleFull_indicator hS0 hfree0
  have hobj : obj (indicator S0) N = (S0.card : ℝ) := obj_indicator_subset hS0
  have : (maxCard 3 N : ℝ) = obj (indicator S0) N := by
    rw [hobj, shift_card hsub, hcard]
  exact (le_of_eq this).trans (le_UFull hfeas)

lemma UFull_nonneg (N : ℕ) : 0 ≤ UFull N :=
  le_trans (Nat.cast_nonneg _) (r3_le_UFull N)

lemma U_nonneg (N : ℕ) : 0 ≤ U N :=
  le_trans (UFull_nonneg N) (UFull_le_GrokU N)

/-! ## Section 4. General Sound Rational Dual-Certificate Verifier -/

/-- Canonical degree-≤3 monomial. -/
inductive Mono where
  | empty
  | one (a : ℕ)
  | two (a b : ℕ)
  | three (a b c : ℕ)
  deriving DecidableEq, Repr

/-- Underlying `Finset ℕ` of a monomial. -/
def Mono.toFinset : Mono → Finset ℕ
  | .empty => ∅
  | .one a => {a}
  | .two a b => {a, b}
  | .three a b c => {a, b, c}

/-- Canonical monomial for `{x, y}`. -/
def Mono.pair (x y : ℕ) : Mono :=
  if x = y then .one x
  else if x < y then .two x y
  else .two y x

/-- Canonical monomial for `{p} ∪ {u, v}` (for `u < v`). -/
def Mono.triple (p u v : ℕ) : Mono :=
  if p = u ∨ p = v then .two u v
  else if p < u then .three p u v
  else if p < v then .three u p v
  else .three u v p

/-- Fast comparison on `ℕ` using kernel-native `==` and `<`. -/
def cmpNat (a b : ℕ) : Ordering :=
  if a == b then .eq else if a < b then .lt else .gt

lemma eq_of_cmpNat_eq {a b : ℕ} (h : cmpNat a b = .eq) : a = b := by
  unfold cmpNat at h
  by_cases h1 : (a == b) = true
  · exact eq_of_beq h1
  · by_cases h2 : a < b <;> simp [h1, h2] at h

/-- Total comparison on `Mono` for O(M log M) sorted merging. -/
def Mono.cmp : Mono → Mono → Ordering
  | .empty, .empty => .eq
  | .empty, _ => .lt
  | _, .empty => .gt
  | .one a, .one a' => cmpNat a a'
  | .one _, _ => .lt
  | _, .one _ => .gt
  | .two a b, .two a' b' =>
      match cmpNat a a' with
      | .eq => cmpNat b b'
      | o => o
  | .two _ _, .three _ _ _ => .lt
  | .three _ _ _, .two _ _ => .gt
  | .three a b c, .three a' b' c' =>
      match cmpNat a a' with
      | .eq =>
          match cmpNat b b' with
          | .eq => cmpNat c c'
          | o => o
      | o => o

lemma Mono.eq_of_cmp_eq {m₁ m₂ : Mono} (h : Mono.cmp m₁ m₂ = .eq) : m₁ = m₂ := by
  cases m₁ <;> cases m₂ <;> simp only [Mono.cmp] at h <;> try cases h
  · rfl
  · exact congrArg Mono.one (eq_of_cmpNat_eq h)
  · cases ha : cmpNat _ _ with
    | lt => rw [ha] at h; cases h
    | gt => rw [ha] at h; cases h
    | eq =>
      rw [ha] at h
      exact congrArg₂ Mono.two (eq_of_cmpNat_eq ha) (eq_of_cmpNat_eq h)
  · cases ha : cmpNat _ _ with
    | lt => rw [ha] at h; cases h
    | gt => rw [ha] at h; cases h
    | eq =>
      rw [ha] at h
      cases hb : cmpNat _ _ with
      | lt => rw [hb] at h; cases h
      | gt => rw [hb] at h; cases h
      | eq =>
        rw [hb] at h
        rw [eq_of_cmpNat_eq ha, eq_of_cmpNat_eq hb, eq_of_cmpNat_eq h]

lemma Mono.pair_toFinset (x y : ℕ) : (Mono.pair x y).toFinset = {x} ∪ {y} := by
  unfold Mono.pair
  split_ifs with h1 h2
  · subst h1; ext u; simp [Mono.toFinset]
  · ext u; simp [Mono.toFinset]
  · ext u; simp only [Mono.toFinset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

lemma Mono.triple_toFinset {p u v : ℕ} :
    (Mono.triple p u v).toFinset = {p} ∪ {u, v} := by
  unfold Mono.triple
  split_ifs with h1 h2 h3
  · rcases h1 with rfl | rfl <;>
      (ext x; simp only [Mono.toFinset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; try tauto)
  · ext x; simp only [Mono.toFinset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; try tauto
  · ext x; simp only [Mono.toFinset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; try tauto
  · ext x; simp only [Mono.toFinset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; try tauto

/-- Well-formedness of a monomial in `Finset.range N`. -/
def Mono.InRange (N : ℕ) : Mono → Prop
  | .empty => True
  | .one a => a < N
  | .two a b => a < N ∧ b < N
  | .three a b c => a < N ∧ b < N ∧ c < N

lemma Mono.toFinset_subset_range {N : ℕ} {m : Mono} (hm : m.InRange N) :
    m.toFinset ⊆ Finset.range N := by
  cases m with
  | empty => exact Finset.empty_subset _
  | one a => exact singleton_subset_range hm
  | two a b => exact pair_subset_range hm.1 hm.2
  | three a b c => exact triple_subset_range hm.1 hm.2.1 hm.2.2

lemma Mono.toFinset_card_le_three (m : Mono) : m.toFinset.card ≤ 3 := by
  classical
  cases m with
  | empty => simp [Mono.toFinset]
  | one a => simp [Mono.toFinset]
  | two a b =>
    simpa [Mono.toFinset] using (Finset.card_insert_le a ({b} : Finset ℕ)).trans (by simp)
  | three a b c =>
    have h1 := Finset.card_insert_le a ({b, c} : Finset ℕ)
    have h2 := Finset.card_insert_le b ({c} : Finset ℕ)
    have h3 : ({c} : Finset ℕ).card = 1 := Finset.card_singleton c
    simp only [Mono.toFinset]
    omega

lemma Mono.pair_inRange {N x y : ℕ} (hx : x < N) (hy : y < N) :
    (Mono.pair x y).InRange N := by
  unfold Mono.pair
  split_ifs <;> simp [Mono.InRange, hx, hy]

lemma Mono.triple_inRange {N p u v : ℕ} (hp : p < N) (hu : u < N) (hv : v < N) :
    (Mono.triple p u v).InRange N := by
  unfold Mono.triple
  split_ifs <;> simp [Mono.InRange, hp, hu, hv]

/-- Sparse integer multilinear polynomial of degree ≤ 3. -/
abbrev Poly := List (Mono × ℤ)

/-- Evaluate a `Poly` on a moment vector `y`. -/
noncomputable def evalPoly (y : Moment) (p : Poly) : ℝ :=
  (p.map fun t => (t.2 : ℝ) * y t.1.toFinset).sum

lemma evalPoly_nil (y : Moment) : evalPoly y [] = 0 := rfl

lemma evalPoly_cons (y : Moment) (m : Mono) (c : ℤ) (p : Poly) :
    evalPoly y ((m, c) :: p) = (c : ℝ) * y m.toFinset + evalPoly y p := rfl

lemma evalPoly_append (y : Moment) (p q : Poly) :
    evalPoly y (p ++ q) = evalPoly y p + evalPoly y q := by
  simp [evalPoly]

/-- Scale a `Poly` by a nonnegative integer weight `w`. -/
def scalePoly (w : ℕ) (p : Poly) : Poly :=
  p.map fun t => (t.1, (w : ℤ) * t.2)

lemma evalPoly_scalePoly (y : Moment) (w : ℕ) (p : Poly) :
    evalPoly y (scalePoly w p) = (w : ℝ) * evalPoly y p := by
  induction p with
  | nil => simp [scalePoly, evalPoly]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [scalePoly, List.map_cons, evalPoly_cons, Int.cast_mul, Int.cast_natCast] at ih ⊢
    rw [ih]; ring

lemma forall_scalePoly {P : Mono → Prop} {w : ℕ} {p : Poly}
    (hp : ∀ t ∈ p, P t.1) : ∀ t ∈ scalePoly w p, P t.1 := by
  intro t ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  exact hp s hs

/-- Structurally recursive sorted linear merge (reduces purely in the Lean kernel under `decide`). -/
def mergePolyAux : ℕ → Poly → Poly → Poly
  | 0, p, q => p ++ q
  | _ + 1, [], q => q
  | _ + 1, p, [] => p
  | fuel + 1, (m₁, c₁) :: p, (m₂, c₂) :: q =>
      match Mono.cmp m₁ m₂ with
      | .lt => (m₁, c₁) :: mergePolyAux fuel p ((m₂, c₂) :: q)
      | .gt => (m₂, c₂) :: mergePolyAux fuel ((m₁, c₁) :: p) q
      | .eq =>
          let s := c₁ + c₂
          if s == 0 then mergePolyAux fuel p q
          else (m₁, s) :: mergePolyAux fuel p q

/-- Sorted linear merge combining duplicate `Mono` keys and dropping exact zeros. -/
def mergePoly (p q : Poly) : Poly :=
  mergePolyAux (p.length + q.length) p q

lemma evalPoly_mergePolyAux (y : Moment) (fuel : ℕ) (p q : Poly) :
    evalPoly y (mergePolyAux fuel p q) = evalPoly y p + evalPoly y q := by
  induction fuel generalizing p q with
  | zero => exact evalPoly_append y p q
  | succ f ih =>
    cases p with
    | nil => simp [mergePolyAux, evalPoly]
    | cons h1 p' =>
      cases q with
      | nil => simp [mergePolyAux, evalPoly]
      | cons h2 q' =>
        rcases h1 with ⟨m₁, c₁⟩
        rcases h2 with ⟨m₂, c₂⟩
        simp only [mergePolyAux]
        cases hcmp : Mono.cmp m₁ m₂ with
        | lt =>
          simp only [evalPoly_cons, ih]
          ring
        | gt =>
          simp only [evalPoly_cons, ih]
          ring
        | eq =>
          have hm : m₁ = m₂ := Mono.eq_of_cmp_eq hcmp
          subst hm
          simp only
          split_ifs with hz
          · have hzero : (c₁ : ℝ) + (c₂ : ℝ) = 0 := by
              have : c₁ + c₂ = 0 := eq_of_beq hz
              exact_mod_cast this
            rw [ih]
            simp only [evalPoly_cons]
            linear_combination -y m₁.toFinset * hzero
          · simp only [evalPoly_cons, Int.cast_add, ih]
            ring

lemma evalPoly_mergePoly (y : Moment) (p q : Poly) :
    evalPoly y (mergePoly p q) = evalPoly y p + evalPoly y q :=
  evalPoly_mergePolyAux y _ p q

lemma forall_mergePolyAux {P : Mono → Prop} (fuel : ℕ) {p q : Poly}
    (hp : ∀ t ∈ p, P t.1) (hq : ∀ t ∈ q, P t.1) : ∀ t ∈ mergePolyAux fuel p q, P t.1 := by
  induction fuel generalizing p q with
  | zero =>
    intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact hp t h
    · exact hq t h
  | succ f ih =>
    intro t ht
    cases p with
    | nil => exact hq t ht
    | cons h1 p' =>
      cases q with
      | nil => exact hp t ht
      | cons h2 q' =>
        rcases h1 with ⟨m₁, c₁⟩
        rcases h2 with ⟨m₂, c₂⟩
        simp only [mergePolyAux] at ht
        have hp' : ∀ s ∈ p', P s.1 := fun s hs => hp s (List.mem_cons_of_mem _ hs)
        have hq' : ∀ s ∈ q', P s.1 := fun s hs => hq s (List.mem_cons_of_mem _ hs)
        cases hcmp : Mono.cmp m₁ m₂ with
        | lt =>
          rw [hcmp] at ht
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact hp (m₁, c₁) List.mem_cons_self
          · exact ih hp' hq t ht'
        | gt =>
          rw [hcmp] at ht
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact hq (m₂, c₂) List.mem_cons_self
          · exact ih hp hq' t ht'
        | eq =>
          rw [hcmp] at ht
          dsimp only at ht
          split_ifs at ht with hz
          · exact ih hp' hq' t ht
          · rcases List.mem_cons.mp ht with rfl | ht'
            · exact hp (m₁, c₁) List.mem_cons_self
            · exact ih hp' hq' t ht'

lemma forall_mergePoly {P : Mono → Prop} {p q : Poly}
    (hp : ∀ t ∈ p, P t.1) (hq : ∀ t ∈ q, P t.1) : ∀ t ∈ mergePoly p q, P t.1 :=
  forall_mergePolyAux _ hp hq

/-- Sort and combine a small polynomial (≤ 16 terms) into ascending `Mono.cmp` order. -/
def sortPoly : Poly → Poly
  | [] => []
  | (m, c) :: rest => mergePoly [(m, c)] (sortPoly rest)

lemma evalPoly_sortPoly (y : Moment) (p : Poly) : evalPoly y (sortPoly p) = evalPoly y p := by
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [sortPoly, evalPoly_mergePoly, evalPoly_cons, evalPoly_nil, add_zero, ih]

lemma forall_sortPoly {P : Mono → Prop} {p : Poly} (hp : ∀ t ∈ p, P t.1) :
    ∀ t ∈ sortPoly p, P t.1 := by
  induction p with
  | nil => intro t ht; cases ht
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    refine forall_mergePoly ?_ (ih fun s hs => hp s (List.mem_cons_of_mem _ hs))
    intro t ht
    rw [List.mem_singleton.mp ht]
    exact hp _ List.mem_cons_self

/-- Pairwise merge step for O(M log M) binary-tree reduction. -/
def mergePairs : List Poly → List Poly
  | [] => []
  | [p] => [p]
  | p :: q :: rest => mergePoly p q :: mergePairs rest

lemma evalPoly_mergePairs (y : Moment) (ps : List Poly) :
    ((mergePairs ps).map (evalPoly y)).sum = (ps.map (evalPoly y)).sum := by
  suffices h : ∀ n ps, ps.length = n →
      ((mergePairs ps).map (evalPoly y)).sum = (ps.map (evalPoly y)).sum from h _ ps rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ps hlen
    match ps with
    | [] => rfl
    | [p] => rfl
    | p :: q :: rest =>
      simp only [mergePairs, List.map_cons, List.sum_cons, evalPoly_mergePoly]
      rw [ih rest.length (by simp at hlen ⊢; omega) rest rfl]
      ring

lemma forall_mergePairs {P : Mono → Prop} {ps : List Poly}
    (hps : ∀ p ∈ ps, ∀ t ∈ p, P t.1) : ∀ p ∈ mergePairs ps, ∀ t ∈ p, P t.1 := by
  suffices h : ∀ n ps, ps.length = n →
      (∀ p ∈ ps, ∀ t ∈ p, P t.1) → ∀ p ∈ mergePairs ps, ∀ t ∈ p, P t.1 from h _ ps rfl hps
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ps hlen hps p hp t ht
    match ps with
    | [] => cases hp
    | [q] =>
      simp only [mergePairs, List.mem_singleton] at hp
      rw [hp] at ht
      exact hps q List.mem_cons_self t ht
    | p₁ :: p₂ :: rest =>
      simp only [mergePairs, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact forall_mergePoly (hps p₁ List.mem_cons_self)
          (hps p₂ (List.mem_cons_of_mem _ List.mem_cons_self)) t ht
      · exact ih rest.length (by simp at hlen ⊢; omega) rest rfl
          (fun r hr => hps r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))) p hp' t ht

def mergeAllAux : ℕ → List Poly → Poly
  | 0, ps => ps.foldl mergePoly []
  | _ + 1, [] => []
  | _ + 1, [p] => p
  | fuel + 1, ps => mergeAllAux fuel (mergePairs ps)

/-- Binary-tree O(M log M) merge of a list of polynomials. -/
def mergeAll (ps : List Poly) : Poly :=
  mergeAllAux ps.length ps

private lemma evalPoly_foldl_mergePoly (y : Moment) (init : Poly) (ps : List Poly) :
    evalPoly y (ps.foldl mergePoly init) = evalPoly y init + (ps.map (evalPoly y)).sum := by
  induction ps generalizing init with
  | nil => simp [evalPoly]
  | cons p rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, evalPoly_mergePoly]
    ring

private lemma forall_foldl_mergePoly {P : Mono → Prop} (init : Poly) (ps : List Poly)
    (hinit : ∀ t ∈ init, P t.1) (hps : ∀ p ∈ ps, ∀ t ∈ p, P t.1) :
    ∀ t ∈ ps.foldl mergePoly init, P t.1 := by
  induction ps generalizing init with
  | nil => exact hinit
  | cons p rest ih =>
    exact ih (mergePoly init p) (forall_mergePoly hinit (hps p List.mem_cons_self))
      (fun q hq => hps q (List.mem_cons_of_mem _ hq))

lemma evalPoly_mergeAllAux (y : Moment) (fuel : ℕ) (ps : List Poly) :
    evalPoly y (mergeAllAux fuel ps) = (ps.map (evalPoly y)).sum := by
  induction fuel generalizing ps with
  | zero =>
    simp [mergeAllAux, evalPoly_foldl_mergePoly, evalPoly_nil]
  | succ f ih =>
    match ps with
    | [] => simp [mergeAllAux, evalPoly]
    | [p] => simp [mergeAllAux]
    | p :: q :: rest =>
      simpa only [mergeAllAux, ih] using evalPoly_mergePairs y (p :: q :: rest)

lemma forall_mergeAllAux {P : Mono → Prop} (fuel : ℕ) (ps : List Poly)
    (hps : ∀ p ∈ ps, ∀ t ∈ p, P t.1) : ∀ t ∈ mergeAllAux fuel ps, P t.1 := by
  induction fuel generalizing ps with
  | zero =>
    exact forall_foldl_mergePoly [] ps (fun _ h => by cases h) hps
  | succ f ih =>
    match ps with
    | [] => intro _ h; cases h
    | [p] => exact hps p List.mem_cons_self
    | p :: q :: rest =>
      exact ih (mergePairs (p :: q :: rest)) (forall_mergePairs hps)

/-- Symbolic constraint tags matching `verify_sa_round2_certs.py` (`atom`, `ap0`, `ap2`). -/
inductive DualTag where
  | atom (a b c : ℕ) (m : Fin 8)
  | ap0 (a b c : ℕ)
  | ap2 (a b c u v : ℕ) (kind : Fin 4)
  deriving DecidableEq, Repr

/-- Decidable check for a 3-term AP in `Finset.range N`. -/
def is3APBool (a b c N : ℕ) : Bool :=
  decide (a < b ∧ b < c ∧ c < N ∧ 2 * b = a + c)

lemma is3APBool_iff {a b c N : ℕ} :
    is3APBool a b c N = true ↔ Is3AP a b c ∧ c < N := by
  unfold is3APBool Is3AP
  simp only [decide_eq_true_eq]
  tauto

/-- Validity of a tag for the full round-2 SA LP `feasibleFull N`. -/
def DualTag.valid (N : ℕ) : DualTag → Bool
  | .atom a b c _ => decide (a < b ∧ b < c ∧ c < N)
  | .ap0 a b c => is3APBool a b c N
  | .ap2 a b c u v _ => is3APBool a b c N && decide (u < v ∧ v < N)

/-- Stronger validity for `GrokU.feasible N` (requiring `{u, v} ⊆ {a, b, c}` on `ap2` tags). -/
def DualTag.validIntra (N : ℕ) : DualTag → Bool
  | .atom a b c _ => decide (a < b ∧ b < c ∧ c < N)
  | .ap0 a b c => is3APBool a b c N
  | .ap2 a b c u v _ =>
      is3APBool a b c N && decide (u < v ∧ (u = a ∨ u = b ∨ u = c) ∧ (v = a ∨ v = b ∨ v = c))

/-- Exact polynomial expansion of the 8 Boolean atoms on `a < b < c` (`bit k = 1` means positive
literal `x`, `bit k = 0` means `1 - x`, matching `verify_sa_round2_certs.py`). -/
def atomPoly (a b c : ℕ) (m : Fin 8) : Poly :=
  match m.val with
  | 0 => [(.empty, 1), (.one a, -1), (.one b, -1), (.one c, -1),
          (.two a b, 1), (.two a c, 1), (.two b c, 1), (.three a b c, -1)]
  | 1 => [(.one a, 1), (.two a b, -1), (.two a c, -1), (.three a b c, 1)]
  | 2 => [(.one b, 1), (.two a b, -1), (.two b c, -1), (.three a b c, 1)]
  | 3 => [(.two a b, 1), (.three a b c, -1)]
  | 4 => [(.one c, 1), (.two a c, -1), (.two b c, -1), (.three a b c, 1)]
  | 5 => [(.two a c, 1), (.three a b c, -1)]
  | 6 => [(.two b c, 1), (.three a b c, -1)]
  | _ => [(.three a b c, 1)]

/-- Negated subset corresponding to bitmask `m : Fin 8` on `{a, b, c}`. -/
def atomNeg (a b c : ℕ) (m : Fin 8) : Finset ℕ :=
  match m.val with
  | 0 => {a, b, c}
  | 1 => {b, c}
  | 2 => {a, c}
  | 3 => {c}
  | 4 => {a, b}
  | 5 => {b}
  | 6 => {a}
  | _ => ∅

lemma atomNeg_subset (a b c : ℕ) (m : Fin 8) : atomNeg a b c m ⊆ {a, b, c} := by
  fin_cases m <;> (intro x hx; simp [atomNeg] at hx ⊢; try tauto)

/-- Exact polynomial expansion of a lifted `ap2` inequality matching `GrokU.ap2Val`. -/
def ap2Poly (a b c u v : ℕ) (kind : Fin 4) : Poly :=
  match kind.val with
  | 0 => [(.two u v, 2), (Mono.triple a u v, -1), (Mono.triple b u v, -1), (Mono.triple c u v, -1)]
  | 1 => [(.one u, 2), (.two u v, -2),
          (Mono.pair a u, -1), (Mono.triple a u v, 1),
          (Mono.pair b u, -1), (Mono.triple b u v, 1),
          (Mono.pair c u, -1), (Mono.triple c u v, 1)]
  | 2 => [(.one v, 2), (.two u v, -2),
          (Mono.pair a v, -1), (Mono.triple a u v, 1),
          (Mono.pair b v, -1), (Mono.triple b u v, 1),
          (Mono.pair c v, -1), (Mono.triple c u v, 1)]
  | _ => [(.empty, 2), (.one u, -2), (.one v, -2), (.two u v, 2),
          (.one a, -1), (Mono.pair a u, 1), (Mono.pair a v, 1), (Mono.triple a u v, -1),
          (.one b, -1), (Mono.pair b u, 1), (Mono.pair b v, 1), (Mono.triple b u v, -1),
          (.one c, -1), (Mono.pair c u, 1), (Mono.pair c v, 1), (Mono.triple c u v, -1)]

/-- Polynomial expansion of any `DualTag`. -/
def tagPoly : DualTag → Poly
  | .atom a b c m => atomPoly a b c m
  | .ap0 a b c => [(.empty, 2), (.one a, -1), (.one b, -1), (.one c, -1)]
  | .ap2 a b c u v kind => ap2Poly a b c u v kind

lemma evalPoly_atomPoly (y : Moment) {a b c : ℕ} (hab : a < b) (hbc : b < c) (m : Fin 8) :
    evalPoly y (atomPoly a b c m) = atomVal y {a, b, c} (atomNeg a b c m) := by
  classical
  have hab' : a ≠ b := ne_of_lt hab
  have hac' : a ≠ c := ne_of_lt (lt_trans hab hbc)
  have hbc' : b ≠ c := ne_of_lt hbc
  have e1 : ({a, b, c} : Finset ℕ).erase a = {b, c} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega
  have e2 : ({b, c} : Finset ℕ).erase b = {c} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega
  have e4 : ({b, c} : Finset ℕ).erase c = {b} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega
  have e5 : ({a, b, c} : Finset ℕ).erase b = {a, c} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega
  have e6 : ({a, c} : Finset ℕ).erase c = {a} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega
  have e7 : ({a, b, c} : Finset ℕ).erase c = {a, b} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; omega
  fin_cases m
  · -- m = 0: neg = {a, b, c}
    simp only [atomPoly, atomNeg, evalPoly, Mono.toFinset, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    rw [atomVal_triple_neg y hab' hac' hbc']
    push_cast; ring
  · -- m = 1: neg = {b, c}
    simp only [atomPoly, atomNeg, evalPoly, Mono.toFinset, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    rw [atomVal_pair_neg y (by simp) (by simp) hbc', e5, e6, e7]
    push_cast; ring
  · -- m = 2: neg = {a, c}
    simp only [atomPoly, atomNeg, evalPoly, Mono.toFinset, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    rw [atomVal_pair_neg y (by simp) (by simp) hac', e1, e4, e7]
    push_cast; ring
  · -- m = 3: neg = {c}
    simp only [atomPoly, atomNeg, evalPoly, Mono.toFinset, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    rw [atomVal_singleton_neg y (by simp), e7]
    push_cast; ring
  · -- m = 4: neg = {a, b}
    simp only [atomPoly, atomNeg, evalPoly, Mono.toFinset, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    rw [atomVal_pair_neg y (by simp) (by simp) hab', e1, e2, e5]
    push_cast; ring
  · -- m = 5: neg = {b}
    simp only [atomPoly, atomNeg, evalPoly, Mono.toFinset, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    rw [atomVal_singleton_neg y (by simp), e5]
    push_cast; ring
  · -- m = 6: neg = {a}
    simp only [atomPoly, atomNeg, evalPoly, Mono.toFinset, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    rw [atomVal_singleton_neg y (by simp), e1]
    push_cast; ring
  · -- m = 7: neg = ∅
    simp only [atomPoly, atomNeg, evalPoly, Mono.toFinset, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, atomVal_empty_neg]
    push_cast; ring

lemma evalPoly_ap2Poly (y : Moment) (hy0 : y ∅ = 1) (a b c u v : ℕ) (kind : Fin 4) :
    evalPoly y (ap2Poly a b c u v kind) = ap2Val y a b c u v kind.val := by
  fin_cases kind <;>
    (simp only [ap2Poly, ap2Val, evalPoly, List.map_cons, List.map_nil,
       List.sum_cons, List.sum_nil]
     simp only [Mono.pair_toFinset, Mono.triple_toFinset]
     simp only [Mono.toFinset, hy0]
     push_cast; ring)

lemma evalPoly_tagPoly_nonneg_full {N : ℕ} {y : Moment} (hy : feasibleFull N y)
    {tag : DualTag} (ht : tag.valid N = true) :
    0 ≤ evalPoly y (tagPoly tag) := by
  cases tag with
  | atom a b c m =>
    simp only [DualTag.valid, decide_eq_true_eq] at ht
    rw [tagPoly, evalPoly_atomPoly y ht.1 ht.2.1 m]
    exact hy.2.2.2.2.2.1 a b c ht.1 ht.2.1 ht.2.2 (atomNeg a b c m) (atomNeg_subset a b c m)
  | ap0 a b c =>
    obtain ⟨hap, hc⟩ := is3APBool_iff.mp ht
    have hval : evalPoly y (tagPoly (.ap0 a b c)) = 2 - y {a} - y {b} - y {c} := by
      simp only [tagPoly, evalPoly, Mono.toFinset, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, hy.1]
      push_cast; ring
    rw [hval]
    exact hy.2.2.2.2.2.2.1 a b c hap hc
  | ap2 a b c u v kind =>
    simp only [DualTag.valid, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨hap, hc⟩ := is3APBool_iff.mp ht.1
    rw [tagPoly, evalPoly_ap2Poly y hy.1 a b c u v kind]
    exact hy.2.2.2.2.2.2.2 a b c hap hc u v ht.2.1 ht.2.2 kind.val (Nat.le_of_lt_succ kind.isLt)

lemma evalPoly_tagPoly_nonneg_intra {N : ℕ} {y : Moment} (hy : feasible N y)
    {tag : DualTag} (ht : tag.validIntra N = true) :
    0 ≤ evalPoly y (tagPoly tag) := by
  cases tag with
  | atom a b c m =>
    simp only [DualTag.validIntra, decide_eq_true_eq] at ht
    rw [tagPoly, evalPoly_atomPoly y ht.1 ht.2.1 m]
    exact hy.2.2.2.2.2.1 a b c ht.1 ht.2.1 ht.2.2 (atomNeg a b c m) (atomNeg_subset a b c m)
  | ap0 a b c =>
    obtain ⟨hap, hc⟩ := is3APBool_iff.mp ht
    have hval : evalPoly y (tagPoly (.ap0 a b c)) = 2 - y {a} - y {b} - y {c} := by
      simp only [tagPoly, evalPoly, Mono.toFinset, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, hy.1]
      push_cast; ring
    rw [hval]
    exact hy.2.2.2.2.2.2.1 a b c hap hc
  | ap2 a b c u v kind =>
    simp only [DualTag.validIntra, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨hap, hc⟩ := is3APBool_iff.mp ht.1
    have hsub : ({u, v} : Finset ℕ) ⊆ {a, b, c} := by
      intro x hx
      rcases mem_pair.mp hx with rfl | rfl
      · rcases ht.2.2.1 with rfl | rfl | rfl <;> simp
      · rcases ht.2.2.2 with rfl | rfl | rfl <;> simp
    rw [tagPoly, evalPoly_ap2Poly y hy.1 a b c u v kind]
    exact hy.2.2.2.2.2.2.2 a b c hap hc u v ht.2.1 hsub kind.val (Nat.le_of_lt_succ kind.isLt)

lemma tagPoly_inRange {N : ℕ} {tag : DualTag} (ht : tag.valid N = true) :
    ∀ t ∈ tagPoly tag, t.1.InRange N := by
  cases tag with
  | atom a b c m =>
    simp only [DualTag.valid, decide_eq_true_eq] at ht
    have ha : a < N := lt_trans ht.1 (lt_trans ht.2.1 ht.2.2)
    have hb : b < N := lt_trans ht.2.1 ht.2.2
    have hc : c < N := ht.2.2
    fin_cases m <;> intro t hmem <;> simp [tagPoly, atomPoly] at hmem <;>
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Mono.InRange, ha, hb, hc]
  | ap0 a b c =>
    obtain ⟨hap, hc⟩ := is3APBool_iff.mp ht
    have ha := lt_of_Is3AP_left hap hc
    have hb := lt_of_Is3AP_mid hap hc
    intro t hmem
    simp [tagPoly] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> simp [Mono.InRange, ha, hb, hc]
  | ap2 a b c u v kind =>
    simp only [DualTag.valid, Bool.and_eq_true, decide_eq_true_eq] at ht
    obtain ⟨hap, hc⟩ := is3APBool_iff.mp ht.1
    have ha := lt_of_Is3AP_left hap hc
    have hb := lt_of_Is3AP_mid hap hc
    have hv : v < N := ht.2.2
    have hu : u < N := lt_trans ht.2.1 hv
    fin_cases kind <;> intro t hmem <;> simp [tagPoly, ap2Poly] at hmem <;>
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact Mono.pair_inRange ‹_› ‹_› | exact Mono.triple_inRange ‹_› ‹_› ‹_› | simp [Mono.InRange, ha, hb, hc, hu, hv]

lemma tag_valid_implies_three_le {N : ℕ} {tag : DualTag} (ht : tag.valid N = true) : 3 ≤ N := by
  cases tag with
  | atom a b c _ =>
    simp only [DualTag.valid, decide_eq_true_eq] at ht; omega
  | ap0 a b c =>
    obtain ⟨hap, hc⟩ := is3APBool_iff.mp ht
    have := hap.1; have := hap.2.1; omega
  | ap2 a b c u v _ =>
    simp only [DualTag.valid, Bool.and_eq_true] at ht
    obtain ⟨hap, hc⟩ := is3APBool_iff.mp ht.1
    have := hap.1; have := hap.2.1; omega

lemma tag_valid_of_validIntra {N : ℕ} {tag : DualTag} (ht : tag.validIntra N = true) :
    tag.valid N = true := by
  cases tag with
  | atom a b c m => exact ht
  | ap0 a b c => exact ht
  | ap2 a b c u v kind =>
    simp only [DualTag.validIntra, DualTag.valid, Bool.and_eq_true, decide_eq_true_eq] at ht ⊢
    obtain ⟨hap, hc⟩ := is3APBool_iff.mp ht.1
    have ha := lt_of_Is3AP_left hap hc
    have hb := lt_of_Is3AP_mid hap hc
    refine ⟨ht.1, ht.2.1, ?_⟩
    rcases ht.2.2.2 with rfl | rfl | rfl <;> assumption

/-- A finite rational dual certificate: positive integer denominator `denom` and nonnegative
integer-weighted constraint tags. -/
structure DualCert where
  denom : ℕ
  terms : List (ℕ × DualTag)
  deriving Repr

/-- Decidable validity of a dual certificate for `feasibleFull N`. -/
def DualCert.valid (N : ℕ) (cert : DualCert) : Bool :=
  decide (0 < cert.denom) && cert.terms.all (fun t => t.2.valid N)

/-- Stronger decidable validity for `GrokU.feasible N` (intra-AP `ap2` only). -/
def DualCert.validIntra (N : ℕ) (cert : DualCert) : Bool :=
  decide (0 < cert.denom) && cert.terms.all (fun t => t.2.validIntra N)

/-- Objective polynomial `D · ∑_{i < N} x_i`. -/
def objPoly (N D : ℕ) : Poly :=
  (List.range N).map fun i => (Mono.one i, (D : ℤ))

lemma evalPoly_objPoly (y : Moment) (N D : ℕ) :
    evalPoly y (objPoly N D) = (D : ℝ) * obj y N := by
  induction N with
  | zero => simp [objPoly, evalPoly, obj]
  | succ n ih =>
    simp only [objPoly, List.range_succ, List.map_append, List.map_cons, List.map_nil,
      evalPoly_append, evalPoly_cons, evalPoly_nil, add_zero, Mono.toFinset, Int.cast_natCast,
      obj, Finset.sum_range_succ] at ih ⊢
    rw [ih]; ring

/-- Combined deduplicated polynomial `D · obj + ∑ w_k · tagPoly_k`. -/
def combinedPoly (N : ℕ) (cert : DualCert) : Poly :=
  mergeAll (objPoly N cert.denom :: cert.terms.map fun t => sortPoly (scalePoly t.1 (tagPoly t.2)))

/-- Exact `[0, 1]` upper-bound contribution of one reduced monomial `(m, c)` (using `y ∅ = 1` and
`y {a,b,c} = 0` on 3-APs). -/
def termUpper (N : ℕ) : Mono × ℤ → ℤ
  | (.empty, c) => c
  | (.three a b c, coeff) => if is3APBool a b c N then 0 else max coeff 0
  | (_, c) => max c 0

/-- Exact integer numerator of the proved rational upper bound (`rhs_num + slack_num`). -/
def DualCert.upperNum (N : ℕ) (cert : DualCert) : ℤ :=
  ((combinedPoly N cert).map (termUpper N)).sum

/-- Exact real upper bound `upperNum / denom`. -/
noncomputable def DualCert.upperBound (N : ℕ) (cert : DualCert) : ℝ :=
  (cert.upperNum N : ℝ) / (cert.denom : ℝ)

private lemma term_le_termUpper {N : ℕ} {y : Moment} (hy : feasible N y)
    {t : Mono × ℤ} (h01 : t.1 ≠ .empty → 0 ≤ y t.1.toFinset ∧ y t.1.toFinset ≤ 1) :
    (t.2 : ℝ) * y t.1.toFinset ≤ (termUpper N t : ℝ) := by
  rcases t with ⟨m, c⟩
  cases m with
  | empty =>
    simp only [Mono.toFinset, termUpper, hy.1, mul_one, le_refl]
  | one a =>
    obtain ⟨hlo, hhi⟩ := h01 (by intro h; cases h)
    simp only [termUpper, Int.cast_max, Int.cast_zero]
    by_cases hc : (0 : ℝ) ≤ (c : ℝ)
    · calc (c : ℝ) * y ({a} : Finset ℕ) ≤ (c : ℝ) * 1 := mul_le_mul_of_nonneg_left hhi hc
        _ = (c : ℝ) := mul_one _
        _ ≤ max (c : ℝ) 0 := le_max_left _ _
    · push Not at hc
      calc (c : ℝ) * y ({a} : Finset ℕ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc.le hlo
        _ ≤ max (c : ℝ) 0 := le_max_right _ _
  | two a b =>
    obtain ⟨hlo, hhi⟩ := h01 (by intro h; cases h)
    simp only [termUpper, Int.cast_max, Int.cast_zero]
    by_cases hc : (0 : ℝ) ≤ (c : ℝ)
    · calc (c : ℝ) * y ({a, b} : Finset ℕ) ≤ (c : ℝ) * 1 := mul_le_mul_of_nonneg_left hhi hc
        _ = (c : ℝ) := mul_one _
        _ ≤ max (c : ℝ) 0 := le_max_left _ _
    · push Not at hc
      calc (c : ℝ) * y ({a, b} : Finset ℕ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc.le hlo
        _ ≤ max (c : ℝ) 0 := le_max_right _ _
  | three a b c' =>
    simp only [termUpper]
    by_cases hap : is3APBool a b c' N = true
    · obtain ⟨h3, hcN⟩ := is3APBool_iff.mp hap
      simp [hap, Mono.toFinset, hy.2.2.2.1 a b c' h3 hcN]
    · simp only [hap, Bool.false_eq_true, ↓reduceIte, Int.cast_max, Int.cast_zero]
      obtain ⟨hlo, hhi⟩ := h01 (by intro h; cases h)
      by_cases hc : (0 : ℝ) ≤ (c : ℝ)
      · calc (c : ℝ) * y ({a, b, c'} : Finset ℕ) ≤ (c : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hhi hc
          _ = (c : ℝ) := mul_one _
          _ ≤ max (c : ℝ) 0 := le_max_left _ _
      · push Not at hc
        calc (c : ℝ) * y ({a, b, c'} : Finset ℕ) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hc.le hlo
          _ ≤ max (c : ℝ) 0 := le_max_right _ _

private lemma evalPoly_le_upperNum {N : ℕ} {y : Moment} (hy : feasible N y)
    {p : Poly} (h01 : ∀ t ∈ p, t.1 ≠ .empty → 0 ≤ y t.1.toFinset ∧ y t.1.toFinset ≤ 1) :
    evalPoly y p ≤ ((p.map (termUpper N)).sum : ℝ) := by
  induction p with
  | nil => simp [evalPoly]
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add]
    exact add_le_add
      (term_le_termUpper hy (h01 hd List.mem_cons_self))
      (ih fun s hs => h01 s (List.mem_cons_of_mem _ hs))

private lemma obj_le_upperBound_of_eval {N : ℕ} {y : Moment} (hy : feasible N y)
    {cert : DualCert} (hD : 0 < cert.denom)
    (hvalid : ∀ t ∈ cert.terms, t.2.valid N = true)
    (hnonneg : ∀ t ∈ cert.terms, 0 ≤ evalPoly y (tagPoly t.2)) :
    obj y N ≤ cert.upperBound N := by
  have hcomb_eval :
      evalPoly y (combinedPoly N cert) =
      (cert.denom : ℝ) * obj y N +
      (cert.terms.map fun t => (t.1 : ℝ) * evalPoly y (tagPoly t.2)).sum := by
    unfold combinedPoly mergeAll
    rw [evalPoly_mergeAllAux, List.map_cons, List.sum_cons, evalPoly_objPoly]
    congr 1
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro t _
    simp only [Function.comp_apply, evalPoly_sortPoly, evalPoly_scalePoly]
  have hsum_nonneg :
      0 ≤ (cert.terms.map fun t => (t.1 : ℝ) * evalPoly y (tagPoly t.2)).sum := by
    apply List.sum_nonneg
    intro r hr
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    exact mul_nonneg (Nat.cast_nonneg t.1) (hnonneg t ht)
  have hbound : evalPoly y (combinedPoly N cert) ≤ (cert.upperNum N : ℝ) := by
    unfold DualCert.upperNum
    apply evalPoly_le_upperNum hy
    by_cases hN3 : 3 ≤ N
    · have hinR : ∀ t ∈ combinedPoly N cert, t.1.InRange N := by
        unfold combinedPoly mergeAll
        apply forall_mergeAllAux (P := Mono.InRange N)
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · intro t ht
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
          exact List.mem_range.mp hi
        · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hp'
          exact forall_sortPoly (forall_scalePoly (tagPoly_inRange (hvalid s hs)))
      intro t ht _
      exact zero_le_moment_le_one hN3 hy (Mono.toFinset_subset_range (hinR t ht))
        (Mono.toFinset_card_le_three t.1)
    · have hempty : cert.terms = [] := by
        cases hts : cert.terms with
        | nil => rfl
        | cons s rest =>
          have := tag_valid_implies_three_le (hvalid s (by rw [hts]; exact List.mem_cons_self))
          omega
      have hsing : ∀ t ∈ combinedPoly N cert, ∃ i < N, t.1 = .one i := by
        unfold combinedPoly mergeAll
        apply forall_mergeAllAux (P := fun m => ∃ i < N, m = .one i)
        intro p hp
        rw [hempty, List.map_nil] at hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · intro t ht
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
          exact ⟨i, List.mem_range.mp hi, rfl⟩
        · cases hp'
      intro t ht _
      obtain ⟨i, hi, hti⟩ := hsing t ht
      rw [hti, Mono.toFinset]
      exact hy.2.2.2.2.1 i hi
  have hDpos : (0 : ℝ) < (cert.denom : ℝ) := by exact_mod_cast hD
  unfold DualCert.upperBound
  rw [le_div_iff₀ hDpos]
  linarith

/-- **General Dual-Certificate Soundness Theorem for `UFull` (full round-2 Sherali–Adams LP):**
for EVERY `N : ℕ` and EVERY valid `DualCert`, `UFull N ≤ cert.upperBound N`. -/
theorem UFull_le_of_dualCert {N : ℕ} (cert : DualCert) (hv : cert.valid N = true) :
    UFull N ≤ cert.upperBound N := by
  simp only [DualCert.valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
  apply csSup_le (UFull_nonempty N)
  rintro _ ⟨y, hy, rfl⟩
  exact obj_le_upperBound_of_eval hy.to_feasible hv.1 hv.2
    fun t ht => evalPoly_tagPoly_nonneg_full hy (hv.2 t ht)

/-- **Dual-Certificate Soundness Theorem for `GrokU.U` (when all `ap2` tags are intra-AP):**
every `validIntra` certificate yields `GrokU.U N ≤ cert.upperBound N`. -/
theorem U_le_of_dualCert_intra {N : ℕ} (cert : DualCert) (hv : cert.validIntra N = true) :
    U N ≤ cert.upperBound N := by
  simp only [DualCert.validIntra, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
  apply csSup_le (U_nonempty N)
  rintro _ ⟨y, hy, rfl⟩
  exact obj_le_upperBound_of_eval hy hv.1
    (fun t ht => tag_valid_of_validIntra (hv.2 t ht))
    (fun t ht => evalPoly_tagPoly_nonneg_intra hy (hv.2 t ht))

/-! ## Section 5. Live kernel-verified certificate instances (`N = 3`, `N = 5`, `N = 10`) -/

/-- Minimal `N = 3` dual certificate: single `ap0` tag giving `UFull 3 ≤ 2` and `U 3 ≤ 2`. -/
def cert3 : DualCert := ⟨1, [(1, .ap0 0 1 2)]⟩

theorem cert3_valid : cert3.valid 3 = true := by decide
theorem cert3_validIntra : cert3.validIntra 3 = true := by decide
theorem cert3_upperNum : cert3.upperNum 3 = 2 := by decide

theorem UFull_three_via_cert : UFull 3 ≤ 2 := by
  have h := UFull_le_of_dualCert cert3 cert3_valid
  unfold DualCert.upperBound at h
  rw [cert3_upperNum] at h
  simpa [cert3] using h

theorem U_three_via_cert : U 3 ≤ 2 := by
  have h := U_le_of_dualCert_intra cert3 cert3_validIntra
  unfold DualCert.upperBound at h
  rw [cert3_upperNum] at h
  simpa [cert3] using h

/-- Small `N = 5` dual certificate exercising `atom` and external `ap2` tags (`{3, 4} ⊈ {0, 1, 2}`),
proving `UFull 5 ≤ 4` via kernel reduction. -/
def cert5 : DualCert :=
  ⟨1, [(1, .ap2 0 1 2 3 4 0), (1, .ap2 0 1 2 3 4 1),
       (1, .ap2 0 1 2 3 4 2), (1, .ap2 0 1 2 3 4 3),
       (1, .atom 1 2 3 7)]⟩

theorem cert5_valid : cert5.valid 5 = true := by decide
theorem cert5_upperNum : cert5.upperNum 5 = 4 := by decide

theorem UFull_five_via_cert : UFull 5 ≤ 4 := by
  have h := UFull_le_of_dualCert cert5 cert5_valid
  unfold DualCert.upperBound at h
  rw [cert5_upperNum] at h
  simpa [cert5] using h

/-- Published 116-term rational dual certificate at `N = 10` (`lab/atlas_review_20261130/sa_N10.json`):
`denom = 378`, `rhs = 1918`, `slack = 0`, proving `UFull 10 ≤ 1918 / 378 = 137 / 27`. -/
def cert10 : DualCert :=
  ⟨378, [
    (51, .atom 0 3 5 6), (21, .atom 2 7 9 1), (64, .atom 6 7 9 0),
    (28, .ap2 0 1 2 0 4 1), (5, .ap2 0 1 2 1 4 1), (3, .ap2 0 1 2 1 7 0),
    (132, .ap2 0 1 2 2 3 1), (12, .ap2 0 1 2 2 4 1), (38, .ap2 0 1 2 2 7 1),
    (33, .ap2 0 1 2 2 8 0), (23, .ap2 0 1 2 3 5 3), (79, .ap2 0 1 2 4 5 3),
    (50, .ap2 0 1 2 4 7 2), (18, .ap2 0 1 2 4 8 3), (25, .ap2 0 2 4 0 8 1),
    (28, .ap2 0 2 4 1 8 3), (28, .ap2 0 2 4 2 6 1), (20, .ap2 0 2 4 3 4 2),
    (50, .ap2 0 2 4 4 7 0), (69, .ap2 0 2 4 4 8 1), (138, .ap2 0 3 6 0 5 1),
    (45, .ap2 0 3 6 0 7 1), (25, .ap2 0 3 6 1 6 2), (42, .ap2 0 3 6 3 4 1),
    (56, .ap2 0 3 6 3 5 0), (48, .ap2 0 3 6 3 7 0), (15, .ap2 0 3 6 4 7 3),
    (110, .ap2 0 3 6 5 6 0), (13, .ap2 0 3 6 6 8 0), (53, .ap2 0 4 8 1 4 0),
    (62, .ap2 0 4 8 2 5 2), (41, .ap2 0 4 8 2 7 3), (79, .ap2 0 4 8 4 5 1),
    (45, .ap2 0 4 8 4 6 1), (15, .ap2 0 4 8 4 7 1), (41, .ap2 0 4 8 6 8 2),
    (3, .ap2 1 2 3 0 7 2), (8, .ap2 1 2 3 0 8 2), (26, .ap2 1 2 3 3 5 1),
    (12, .ap2 1 2 3 5 7 3), (50, .ap2 1 3 5 1 9 1), (9, .ap2 1 3 5 2 9 3),
    (41, .ap2 1 3 5 5 9 1), (28, .ap2 1 3 5 8 9 1), (45, .ap2 1 4 7 0 6 3),
    (99, .ap2 1 4 7 1 8 1), (17, .ap2 1 4 7 2 4 0), (13, .ap2 1 4 7 2 5 3),
    (58, .ap2 1 4 7 2 7 2), (51, .ap2 1 4 7 2 8 3), (7, .ap2 1 4 7 3 6 3),
    (28, .ap2 1 4 7 3 9 3), (1, .ap2 1 4 7 4 5 1), (28, .ap2 1 4 7 5 8 3),
    (7, .ap2 1 5 9 1 2 1), (6, .ap2 1 5 9 2 5 2), (46, .ap2 1 5 9 2 7 3),
    (2, .ap2 1 5 9 2 9 2), (78, .ap2 1 5 9 4 5 2), (53, .ap2 1 5 9 4 7 1),
    (3, .ap2 1 5 9 5 6 0), (66, .ap2 1 5 9 5 7 1), (45, .ap2 1 5 9 5 8 0),
    (13, .ap2 1 5 9 7 9 2), (50, .ap2 2 3 4 2 6 1), (3, .ap2 2 3 4 4 5 1),
    (99, .ap2 2 3 4 4 6 1), (62, .ap2 2 4 6 0 3 3), (3, .ap2 2 4 6 5 6 2),
    (8, .ap2 2 5 8 0 3 3), (28, .ap2 2 5 8 0 6 3), (47, .ap2 2 5 8 1 7 3),
    (112, .ap2 2 5 8 1 8 2), (67, .ap2 2 5 8 2 7 1), (41, .ap2 2 5 8 3 9 3),
    (27, .ap2 2 5 8 4 5 2), (62, .ap2 3 4 5 0 2 3), (15, .ap2 3 4 5 3 7 1),
    (24, .ap2 3 4 5 4 6 1), (28, .ap2 3 4 5 5 6 1), (107, .ap2 3 5 7 5 6 1),
    (64, .ap2 3 5 7 6 7 2), (35, .ap2 3 5 7 6 9 3), (28, .ap2 3 5 7 7 9 1),
    (18, .ap2 3 6 9 1 3 0), (4, .ap2 3 6 9 1 9 0), (3, .ap2 3 6 9 2 5 3),
    (50, .ap2 3 6 9 2 6 0), (50, .ap2 3 6 9 2 9 2), (91, .ap2 3 6 9 3 4 0),
    (13, .ap2 3 6 9 3 8 1), (106, .ap2 3 6 9 4 6 0), (119, .ap2 3 6 9 4 9 2),
    (31, .ap2 3 6 9 5 6 2), (9, .ap2 3 6 9 6 7 0), (15, .ap2 4 5 6 7 8 3),
    (53, .ap2 4 5 6 7 9 3), (20, .ap2 4 6 8 0 1 2), (15, .ap2 4 6 8 6 7 1),
    (3, .ap2 5 6 7 1 6 2), (7, .ap2 5 6 7 5 9 1), (32, .ap2 5 7 9 1 8 3),
    (31, .ap2 5 7 9 2 5 0), (39, .ap2 5 7 9 7 8 1), (13, .ap2 5 7 9 8 9 2),
    (3, .ap2 6 7 8 1 7 0), (4, .ap2 6 7 8 1 9 1), (13, .ap2 6 7 8 4 9 3),
    (161, .ap2 6 7 8 7 9 1), (7, .ap2 7 8 9 1 5 3), (17, .ap2 7 8 9 1 7 0),
    (35, .ap2 7 8 9 2 5 1), (25, .ap2 7 8 9 2 7 2), (78, .ap2 7 8 9 4 5 3),
    (13, .ap2 7 8 9 4 9 2), (4, .ap2 7 8 9 5 8 2)]⟩

section Cert10Check
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem cert10_valid : cert10.valid 10 = true := by decide
theorem cert10_upperNum : cert10.upperNum 10 = 1918 := by decide

end Cert10Check

/-- Unconditional kernel-verified bound `UFull 10 ≤ 137 / 27` from the 116-term `sa_N10.json` dual. -/
theorem UFull_ten_le : UFull 10 ≤ (137 : ℝ) / 27 := by
  have h := UFull_le_of_dualCert cert10 cert10_valid
  unfold DualCert.upperBound at h
  rw [cert10_upperNum] at h
  have hrat : ((1918 : ℤ) : ℝ) / ((cert10.denom : ℕ) : ℝ) = (137 : ℝ) / 27 := by
    norm_num [cert10]
  linarith

/-- Unconditional strict kernel separation between the true round-2 SA LP `UFull` and `GrokU.U`
at `N = 10` (`UFull 10 ≤ 137 / 27 < 40 / 7 ≤ U 10`). -/
theorem UFull_strictly_lt_GrokU_at_10 : UFull 10 < U 10 := by
  have hlo := UFull_ten_le
  have hhi := grokU_four_sevenths_barrier 10
  linarith

/-! ## Section 6. Fekete limit theorems -/

theorem UFull_subadditive_mathlib : Subadditive UFull := UFull_subadditive
theorem U_subadditive_mathlib : Subadditive U := U_subadditive

/-- Fekete limiting density `lim_{N → ∞} UFull(N) / N`. -/
noncomputable def UFull_lim : ℝ := UFull_subadditive_mathlib.lim

/-- Fekete limiting density `lim_{N → ∞} U(N) / N` for `GrokU.U`. -/
noncomputable def U_lim : ℝ := U_subadditive_mathlib.lim

theorem tendsto_UFull_div : Tendsto (fun N : ℕ => UFull N / (N : ℝ)) atTop (𝓝 UFull_lim) :=
  UFull_subadditive_mathlib.tendsto_lim
    ⟨0, by rintro _ ⟨N, rfl⟩; exact div_nonneg (UFull_nonneg N) (Nat.cast_nonneg N)⟩

theorem UFull_lim_le_div {N : ℕ} (hN : N ≠ 0) : UFull_lim ≤ UFull N / (N : ℝ) :=
  UFull_subadditive_mathlib.lim_le_div
    ⟨0, by rintro _ ⟨M, rfl⟩; exact div_nonneg (UFull_nonneg M) (Nat.cast_nonneg M)⟩ hN

/-- Unconditional kernel-verified limit upper bound `UFull_lim ≤ 137 / 270 ≈ 0.50741` from `cert10`. -/
theorem UFull_lim_le_of_cert10 : UFull_lim ≤ (137 : ℝ) / 270 := by
  have h1 := UFull_lim_le_div (N := 10) (by decide)
  have h2 := UFull_ten_le
  linarith

/-- P1 Theorem 5.13 limit bound from the certified `N = 26` rational dual (`123372457 / 10000000`). -/
theorem thm5_13_limit_of_N26 (h26 : UFull 26 ≤ (123372457 : ℝ) / 10000000) :
    UFull_lim ≤ (123372457 : ℝ) / 260000000 := by
  have h1 := UFull_lim_le_div (N := 26) (by decide)
  linarith

/-- Fekete limit for `GrokU.U` (also exists, and satisfies `4/7 ≤ U_lim`). -/
theorem tendsto_U_div : Tendsto (fun N : ℕ => U N / (N : ℝ)) atTop (𝓝 U_lim) :=
  U_subadditive_mathlib.tendsto_lim
    ⟨0, by rintro _ ⟨N, rfl⟩; exact div_nonneg (U_nonneg N) (Nat.cast_nonneg N)⟩

theorem U_lim_le_div {N : ℕ} (hN : N ≠ 0) : U_lim ≤ U N / (N : ℝ) :=
  U_subadditive_mathlib.lim_le_div
    ⟨0, by rintro _ ⟨M, rfl⟩; exact div_nonneg (U_nonneg M) (Nat.cast_nonneg M)⟩ hN

theorem U_lim_ge_four_sevenths : (4 : ℝ) / 7 ≤ U_lim := by
  refine ge_of_tendsto tendsto_U_div ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h47 := grokU_four_sevenths_barrier N
  rw [le_div_iff₀ hNpos]
  linarith

/-! ## Section 7. Complete block-cover induction (`N ≥ 17`) and lower half (`N ≤ 16`) -/

/-- Abstract block-cover induction: any subadditive `f` with `f 10 ≤ 137 / 27`,
`f k < k / 2 - 2 / 27` for `17 ≤ k ≤ 23`, and `f k < k / 2` for `24 ≤ k ≤ 26` satisfies
`f N < N / 2` for EVERY `N ≥ 17`. -/
theorem below_half_of_subadditive_blocks {f : ℕ → ℝ}
    (hsub : ∀ a b : ℕ, f (a + b) ≤ f a + f b)
    (h10 : f 10 ≤ (137 : ℝ) / 27)
    (h17_23 : ∀ k, 17 ≤ k → k ≤ 23 → f k < (k : ℝ) / 2 - (2 : ℝ) / 27)
    (h24_26 : ∀ k, 24 ≤ k → k ≤ 26 → f k < (k : ℝ) / 2) :
    ∀ N : ℕ, 17 ≤ N → f N < (N : ℝ) / 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hN
    by_cases h23 : N ≤ 23
    · have := h17_23 N hN h23
      linarith
    · by_cases h26 : N ≤ 26
      · exact h24_26 N (by omega) h26
      · by_cases h33 : N ≤ 33
        · have hsplit : N - 10 + 10 = N := by omega
          have hcast : ((N - 10 : ℕ) : ℝ) + 10 = (N : ℝ) := by exact_mod_cast hsplit
          have hbase := h17_23 (N - 10) (by omega) (by omega)
          have hadd := hsub (N - 10) 10
          rw [hsplit] at hadd
          linarith
        · have hsplit : N - 17 + 17 = N := by omega
          have hcast : ((N - 17 : ℕ) : ℝ) + 17 = (N : ℝ) := by exact_mod_cast hsplit
          have hprev := ih (N - 17) (by omega) (by omega)
          have h17 := h17_23 17 le_rfl (by omega)
          have hadd := hsub (N - 17) 17
          rw [hsplit] at hadd
          linarith

/-- **P1 Theorem 5.13 (`UFull N < N / 2` for ALL `N ≥ 17`):**
using the unconditionally kernel-verified `UFull 10 ≤ 137 / 27` (`cert10`) together with the ten
certified rational dual bounds at `N = 17..26` from `SA_BLOCKS.md` and `tsotchke-lab/README.md`. -/
theorem thm5_13_below_half_all_N
    (h17 : UFull 17 ≤ (20715833 : ℝ) / 2500000)
    (h18 : UFull 18 ≤ (43538257 : ℝ) / 5000000)
    (h19 : UFull 19 ≤ (22829073 : ℝ) / 2500000)
    (h20 : UFull 20 ≤ (1198211 : ℝ) / 125000)
    (h21 : UFull 21 ≤ (100402677 : ℝ) / 10000000)
    (h22 : UFull 22 ≤ (13100797 : ℝ) / 1250000)
    (h23 : UFull 23 ≤ (109452849 : ℝ) / 10000000)
    (h24 : UFull 24 ≤ (57044927 : ℝ) / 5000000)
    (h25 : UFull 25 ≤ (118697327 : ℝ) / 10000000)
    (h26 : UFull 26 ≤ (123372457 : ℝ) / 10000000) :
    ∀ N : ℕ, 17 ≤ N → UFull N < (N : ℝ) / 2 := by
  refine below_half_of_subadditive_blocks UFull_subadditive UFull_ten_le ?_ ?_
  · intro k hk1 hk2
    interval_cases k <;> norm_num <;> linarith
  · intro k hk1 hk2
    interval_cases k <;> norm_num <;> linarith

/-- Historical `SA_BLOCKS.md` block-cover theorem: from ONLY `{1, 3, 10, 12, 16, 17, 18, 19, 20}`
(with `1`, `3`, `10` unconditionally proved here), `UFull N < N / 2` for EVERY `N ≥ 27`. -/
theorem thm5_13_below_half_ge_27_of_SA_BLOCKS
    (h12 : UFull 12 ≤ (6083753 : ℝ) / 1000000)
    (h16 : UFull 16 ≤ (8000009 : ℝ) / 1000000)
    (h17 : UFull 17 ≤ (20715833 : ℝ) / 2500000)
    (h18 : UFull 18 ≤ (43538257 : ℝ) / 5000000)
    (h19 : UFull 19 ≤ (22829073 : ℝ) / 2500000)
    (h20 : UFull 20 ≤ (1198211 : ℝ) / 125000) :
    ∀ N : ℕ, 27 ≤ N → UFull N < (N : ℝ) / 2 := by
  have h10 := UFull_ten_le
  have h3 := UFull_three
  have hadd (a b : ℕ) : UFull (a + b) ≤ UFull a + UFull b := UFull_subadditive a b
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hN
    by_cases h43 : N ≤ 43
    · interval_cases N
      · have := hadd 17 10; norm_num at this ⊢; linarith -- 27
      · have := hadd 18 10; norm_num at this ⊢; linarith -- 28
      · have := hadd 19 10; norm_num at this ⊢; linarith -- 29
      · have := hadd 20 10; norm_num at this ⊢; linarith -- 30
      · have := hadd 19 12; norm_num at this ⊢; linarith -- 31
      · have := hadd 20 12; norm_num at this ⊢; linarith -- 32
      · have := hadd 17 16; norm_num at this ⊢; linarith -- 33
      · have := hadd 17 17; norm_num at this ⊢; linarith -- 34
      · have := hadd 17 18; norm_num at this ⊢; linarith -- 35
      · have := hadd 18 18; norm_num at this ⊢; linarith -- 36
      · have := hadd 18 19; norm_num at this ⊢; linarith -- 37
      · have := hadd 19 19; norm_num at this ⊢; linarith -- 38
      · have := hadd 19 20; norm_num at this ⊢; linarith -- 39
      · have := hadd 20 20; norm_num at this ⊢; linarith -- 40
      · have h1 := hadd 20 18; have h2 := hadd 38 3; norm_num at h1 h2 ⊢; linarith -- 41
      · have h1 := hadd 20 19; have h2 := hadd 39 3; norm_num at h1 h2 ⊢; linarith -- 42
      · have h1 := hadd 20 20; have h2 := hadd 40 3; norm_num at h1 h2 ⊢; linarith -- 43
    · have hsplit : N - 17 + 17 = N := by omega
      have hcast : ((N - 17 : ℕ) : ℝ) + 17 = (N : ℝ) := by exact_mod_cast hsplit
      have hprev := ih (N - 17) (by omega) (by omega)
      have hsub := hadd (N - 17) 17
      rw [hsplit] at hsub
      linarith

/-- Unconditional 16-site 3-AP-free witness `{1, 2, 4, 5, 10, 11, 13, 14}` of cardinality 8. -/
theorem eight_le_maxCard_three_16 : 8 ≤ maxCard 3 16 := by
  let S : Finset ℕ := {1, 2, 4, 5, 10, 11, 13, 14}
  have hsub : S ⊆ Finset.Icc 1 16 := by decide
  have hfree : ¬ GrokCor54.Has3APFin S := by decide
  have hcard : S.card = 8 := by decide
  exact hcard ▸ GrokCor54.card_le_maxCard hsub (GrokCor54.free_of_not_has3APFin hfree)

/-- Unconditional lower half: `N / 2 ≤ r_3(N)` for every `N ≤ 16`. -/
theorem maxCard_three_ge_half_le_16 {N : ℕ} (hN : N ≤ 16) :
    (N : ℝ) / 2 ≤ (maxCard 3 N : ℝ) := by
  by_cases h15 : N ≤ 15
  · rw [GrokCor54.r3Claim_eq_maxCard_le_15 h15]
    have hnat : N ≤ 2 * GrokCor54.r3ClaimAt N := by
      interval_cases N <;> decide
    have hR : (N : ℝ) ≤ 2 * (GrokCor54.r3ClaimAt N : ℝ) := by exact_mod_cast hnat
    linarith
  · have h16 : N = 16 := by omega
    subst h16
    have hR : (8 : ℝ) ≤ (maxCard 3 16 : ℝ) := by exact_mod_cast eight_le_maxCard_three_16
    linarith

/-- **P1 Theorem 5.13 (unconditional lower half):** `N / 2 ≤ UFull N` for every `N ≤ 16`. -/
theorem thm5_13_ge_half_le_16 {N : ℕ} (hN : N ≤ 16) : (N : ℝ) / 2 ≤ UFull N :=
  (maxCard_three_ge_half_le_16 hN).trans (r3_le_UFull N)

theorem grokU_ge_half_le_16 {N : ℕ} (hN : N ≤ 16) : (N : ℝ) / 2 ≤ U N :=
  (thm5_13_ge_half_le_16 hN).trans (UFull_le_GrokU N)

end GrokU

#print axioms GrokU.zero_le_moment_le_one
#print axioms GrokU.grokU_four_sevenths_barrier
#print axioms GrokU.grokU_not_below_half
#print axioms GrokU.UFull_one
#print axioms GrokU.UFull_three
#print axioms GrokU.UFull_subadditive
#print axioms GrokU.r3_le_UFull
#print axioms GrokU.UFull_le_of_dualCert
#print axioms GrokU.U_le_of_dualCert_intra
#print axioms GrokU.UFull_three_via_cert
#print axioms GrokU.U_three_via_cert
#print axioms GrokU.UFull_five_via_cert
#print axioms GrokU.UFull_ten_le
#print axioms GrokU.UFull_strictly_lt_GrokU_at_10
#print axioms GrokU.tendsto_UFull_div
#print axioms GrokU.UFull_lim_le_div
#print axioms GrokU.UFull_lim_le_of_cert10
#print axioms GrokU.thm5_13_limit_of_N26
#print axioms GrokU.tendsto_U_div
#print axioms GrokU.U_lim_ge_four_sevenths
#print axioms GrokU.thm5_13_below_half_all_N
#print axioms GrokU.thm5_13_below_half_ge_27_of_SA_BLOCKS
#print axioms GrokU.thm5_13_ge_half_le_16
