/-
SPDX-License-Identifier: Apache-2.0
The indexed three-term problem and the exact archived raw-count statement.
-/
import GrokChallenges
import CountDoubling

open Filter Topology FV142B Finset
namespace CountDoubling

private theorem no_mid {S : Finset ℕ} (hf : OAI.APFree (S : Set ℕ) 3)
    {a b c : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (he : a+c = 2*b) :
    a = b ∧ b = c := by
  have bad (x y : ℕ) (hx : x ∈ S) (hy : y ∈ S) (eq : x+y = 2*b)
      (lt : x < b) : False := by
    apply hf
    refine ⟨x,b-x,by omega,?_⟩
    intro i hi
    change x + i*(b-x) ∈ S
    interval_cases i
    · simpa using hx
    · rw [show x+1*(b-x) = b by omega]
      exact hb
    · rw [show x+2*(b-x) = y by omega]
      exact hy
  have h1 : b ≤ a := le_of_not_gt (bad a c ha hc he)
  have h2 : b ≤ c := le_of_not_gt (bad c a hc ha (by omega))
  omega

/-- Enumerate a set in [1,n] and subtract one. The ENat length
convention is converted with the existing bridge at length three. -/
theorem pack_of_finset {n : ℕ} {S : Finset ℕ} (hs : S ⊆ Icc 1 n)
    (hf : IsAPOfLengthFree (S : Set ℕ) (3 : ℕ∞)) : Pack n S.card := by
  classical
  let e : Fin S.card ≃ ↥S :=
    (Fintype.equivFinOfCardEq (show Fintype.card ↥S = S.card by simp)).symm
  let f (i : ℕ) := if hi : i < S.card then (e ⟨i,hi⟩).val - 1 else 0
  have spec (i : ℕ) (hi : i < S.card) :
      f i + 1 = (e ⟨i,hi⟩).val ∧ f i < n := by
    have bounds := mem_Icc.mp (hs (e ⟨i,hi⟩).property)
    unfold f
    rw [dif_pos hi]
    omega
  have mem (i : ℕ) (hi : i < S.card) : f i + 1 ∈ S := by
    rw [(spec i hi).1]
    exact (e ⟨i,hi⟩).property
  have inj (i j : ℕ) (hi : i < S.card) (hj : j < S.card)
      (eq : f i + 1 = f j + 1) : i = j := by
    rw [(spec i hi).1,(spec j hj).1] at eq
    exact congrArg Fin.val (e.injective (Subtype.ext eq))
  refine ⟨f,fun i hi => (spec i hi).2,?_⟩
  intro i j k hi hj hk he
  have hfree := apFree_of_isAPOfLengthFree (k:=3) (by decide) hf
  have h := no_mid hfree (mem i hi) (mem j hj) (mem k hk) (by omega)
  exact ⟨inj i j hi hj h.1,inj j k hj hk h.2⟩

/-- The midpoint test in Pack itself forces injectivity. -/
theorem finset_of_pack {n m : ℕ} (h : Pack n m) :
    ∃ S : Finset ℕ, S ⊆ Icc 1 n ∧ IsAPOfLengthFree (S : Set ℕ) (3 : ℕ∞) ∧
      S.card = m := by
  obtain ⟨f,small,free⟩ := h
  let S := (range m).image (fun i => f i + 1)
  have sub : S ⊆ Icc 1 n := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    have := small i (mem_range.mp hi)
    exact mem_Icc.mpr (by omega)
  have card : S.card = m := by
    unfold S
    rw [card_image_of_injOn,card_range]
    intro i hi j hj he
    change f i + 1 = f j + 1 at he
    exact (free i j j (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hj) (by omega)).1
  refine ⟨S,sub,isAPOfLengthFree_of_apFree (k:=3) (by decide) ?_,card⟩
  rintro ⟨a,d,hd,all⟩
  obtain ⟨i,hi,ei⟩ := mem_image.mp (show a + 0*d ∈ S from all 0 (by decide))
  obtain ⟨j,hj,ej⟩ := mem_image.mp (show a + 1*d ∈ S from all 1 (by decide))
  obtain ⟨k,hk,ek⟩ := mem_image.mp (show a + 2*d ∈ S from all 2 (by decide))
  change f i + 1 = a + 0*d at ei
  change f j + 1 = a + 1*d at ej
  change f k + 1 = a + 2*d at ek
  have ij := (free i j k (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hk) (by omega)).1
  subst j
  omega

theorem pack_iff (n m : ℕ) :
    Pack n m ↔ ∃ S : Finset ℕ, S ⊆ Icc 1 n ∧
      IsAPOfLengthFree (S : Set ℕ) (3 : ℕ∞) ∧ S.card = m := by
  refine ⟨finset_of_pack,?_⟩
  rintro ⟨S,hs,hf,rfl⟩
  exact pack_of_finset hs hf

theorem canonical : Extremal (maxCard 3) := by
  constructor
  · intro n
    exact (pack_iff _ _).mpr (GrokU.exists_maxCard_witness n)
  · intro n m hp
    obtain ⟨S,hs,hf,rfl⟩ := finset_of_pack hp
    exact GrokCor54.card_le_maxCard (k:=3) hs hf

theorem fourfold (n : ℕ) : 2 * maxCard 3 n ≤ maxCard 3 (4*n) :=
  quadruple canonical n

/-- No regularity of the interpolating function is needed. In particular,
eventual positive ratios exclude any division by zero at the chosen index. -/
theorem no_interpolation (f : ℝ → ℝ)
    (agree : ∀ᶠ n : ℕ in atTop, (maxCard 3 n : ℝ) = f (n:ℝ)) :
    ¬ Tendsto (fun t : ℝ => f (2*t)/f t) atTop (𝓝 (1:ℝ)) := by
  intro lim
  have seq : Tendsto (fun n : ℕ => f (2*(n:ℝ))/f (n:ℝ)) atTop (𝓝 (1:ℝ)) :=
    lim.comp tendsto_natCast_atTop_atTop
  obtain ⟨A,hA⟩ := eventually_atTop.1 agree
  obtain ⟨B,hB⟩ := eventually_atTop.1 (seq.eventually
    (Ioo_mem_nhds (show (0:ℝ) < 1 by norm_num) (show (1:ℝ) < 7/5 by norm_num)))
  obtain ⟨n,hn,_,large⟩ := frequent canonical (max A B)
  have q := hB n (by omega)
  change 0 < f (2*(n:ℝ))/f (n:ℝ) ∧ f (2*(n:ℝ))/f (n:ℝ) < 7/5 at q
  have top := hA (2*n) (by omega)
  rw [Nat.cast_mul, Nat.cast_ofNat] at top
  rw [← top, ← hA n (by omega)] at q
  have pos : 0 < (maxCard 3 n : ℝ) := by
    by_contra! bad
    have eq := le_antisymm bad (Nat.cast_nonneg _)
    rw [eq,div_zero] at q
    exact (lt_irrefl _ q.1)
  have upper := (div_lt_iff₀ pos).mp q.2
  have lower : 7 * (maxCard 3 n : ℝ) ≤ 5 * (maxCard 3 (2*n) : ℝ) := by
    exact_mod_cast large
  linarith only [upper,lower]

theorem refute_raw : ¬ GrokChallenges.Erdos142_regularly_varying := by
  intro h
  obtain ⟨f,agree,lim⟩ := h 3 (by decide)
  exact no_interpolation f agree lim

#print axioms pack_iff
#print axioms canonical
#print axioms fourfold
#print axioms no_interpolation
#print axioms refute_raw
end CountDoubling
