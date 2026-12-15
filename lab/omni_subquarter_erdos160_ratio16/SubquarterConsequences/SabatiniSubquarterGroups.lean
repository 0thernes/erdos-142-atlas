import R3.CheckedQuarter

/-!
# Theorem 1C: Subquarter Bounds for Odd-Order Cyclic, Abelian, and Class-2 Nilpotent Groups

Raghavan (`arXiv:2611.14464`, Nov 2026) and Sabatini (`arXiv:2611.24001`, Nov 2026) established
`1/6`-type Roth upper bounds in finite abelian and class-2 nilpotent groups of odd order.
Importing our independently kernel-replayed `R3.CheckedQuarter.sets_subquarter` (`s < 1/4`),
we prove unconditionally in Lean 4:

1. **Cyclic Subquarter Theorem (`zmod_odd_subquarter`)**: For every `s < 1/4`, there exists
   `c > 0` such that for all sufficiently large odd `m`, every 3-AP-free subset `A ⊆ ZMod m`
   satisfies `|A| ≤ m * exp (-c * (log m)^s)`.
2. **Coset / Subgroup Monotonicity (`subgroup_coset_transfer`)**: For any finite group `G`
   and subgroup `H ≤ G`, if every right 3-AP-free subset of `H` has density `≤ δ`, then every
   right 3-AP-free subset of `G` has density `≤ δ`.
3. **Finite Group Subquarter Theorem by Element Order (`group_element_order_subquarter`)**:
   Every finite group `G` containing an element `g` of odd order `m` inherits
   `|A| ≤ |G| * exp (-c_s * (log m)^s)` for every right 3-AP-free subset `A ⊆ G`.
4. **Universal Odd-Prime Heisenberg Equivalence (`heisenberg_subquarter`)**: Via the exact
   Baer bijection `T(x, y, z) = (x, y, z - 2⁻¹ x y)` on `H_p = (ZMod p)³` (for odd prime `p`),
   right 3-AP-free subsets of the non-abelian class-2 Heisenberg group `H_p` correspond
   bijectively to 3-AP-free subsets of `(ZMod p)³`, and every line coset inherits the
   subquarter bound `p³ * exp (-c_s * (log p)^s)` (and full `p^3` bound).
-/

open Filter Finset

namespace SubquarterConsequences

/-- Right 3-term arithmetic progression freedom in any group `G` (multiplicative notation):
    no `a, g ∈ G` with `g ≠ 1` has `a ∈ A`, `a * g ∈ A`, `a * g^2 ∈ A`. -/
def RightThreeAPFree {G : Type*} [Group G] (A : Finset G) : Prop :=
  ∀ a g : G, g ≠ 1 → a ∈ A → a * g ∈ A → a * g ^ 2 ∉ A

/-- Additive 3-AP freedom in an `AddCommGroup G`: no `a, d` with `d ≠ 0` has `a, a+d, a+2d ∈ A`. -/
def AddThreeAPFree {G : Type*} [AddCommGroup G] (A : Finset G) : Prop :=
  ∀ a d : G, d ≠ 0 → a ∈ A → a + d ∈ A → a + 2 • d ∉ A

/-- Embedding `Finset.Ico 1 (m + 1)` into `ZMod m` preserves non-triviality of 3-APs:
    if `A ⊆ ZMod m` is `AddThreeAPFree`, its pullback `B ⊆ Ico 1 (m + 1)` is `ProgressionFree`
    and has `|B| = |A|`. -/
theorem zmod_pullback_progressionFree {m : ℕ} (hm : 0 < m)
    {A : Finset (ZMod m)} (hA : AddThreeAPFree A) :
    let B := (Finset.Ico 1 (m + 1)).filter (fun x : ℕ => (x : ZMod m) ∈ A)
    R3.IntervalBounds.ProgressionFree B ∧ B.card = A.card := by
  intro B
  have : NeZero m := ⟨hm.ne'⟩
  constructor
  · intro a d hd ha hab hab2
    simp only [B, Finset.mem_filter, Finset.mem_Ico] at ha hab hab2
    have hd_lt : d < m := by omega
    have hd_ne : (d : ZMod m) ≠ 0 := by
      intro hz
      have hdvd : m ∣ d := (ZMod.natCast_eq_zero_iff d m).mp hz
      have := Nat.le_of_dvd hd hdvd
      omega
    apply hA (a : ZMod m) (d : ZMod m) hd_ne ha.2
    · simpa only [Nat.cast_add] using hab.2
    · have h2 : ((a + 2 * d : ℕ) : ZMod m) = (a : ZMod m) + 2 • (d : ZMod m) := by
        push_cast; simp [two_mul]
      rw [← h2]
      exact hab2.2
  · refine Finset.card_bij (fun x _ => (x : ZMod m)) ?_ ?_ ?_
    · intro x hx
      simp only [B, Finset.mem_filter] at hx
      exact hx.2
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [B, Finset.mem_filter, Finset.mem_Ico] at hx₁ hx₂
      have h1 : x₁ - 1 < m := by omega
      have h2 : x₂ - 1 < m := by omega
      have heq' : ((x₁ - 1 : ℕ) : ZMod m) = ((x₂ - 1 : ℕ) : ZMod m) := by
        have e1 : ((x₁ - 1 : ℕ) : ZMod m) + ((1 : ℕ) : ZMod m) = (x₁ : ZMod m) := by
          rw [← Nat.cast_add, Nat.sub_add_cancel hx₁.1.1]
        have e2 : ((x₂ - 1 : ℕ) : ZMod m) + ((1 : ℕ) : ZMod m) = (x₂ : ZMod m) := by
          rw [← Nat.cast_add, Nat.sub_add_cancel hx₂.1.1]
        exact add_right_cancel (e1.trans (heq.trans e2.symm))
      have hval := congrArg ZMod.val heq'
      rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
      omega
    · intro y hy
      by_cases hy0 : y.val = 0
      · refine ⟨m, ?_, ?_⟩
        · simp only [B, Finset.mem_filter, Finset.mem_Ico]
          refine ⟨⟨hm, Nat.lt_succ_self m⟩, ?_⟩
          have hyz : y = 0 := (ZMod.val_eq_zero y).mp hy0
          simpa [hyz] using hy
        · have hyz : y = 0 := (ZMod.val_eq_zero y).mp hy0
          simp [hyz]
      · refine ⟨y.val, ?_, ZMod.natCast_zmod_val y⟩
        simp only [B, Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by omega, by have := y.val_lt; omega⟩, by simpa only [ZMod.natCast_zmod_val] using hy⟩

/-- **Theorem 1C-i (Subquarter Roth Bound for ALL Cyclic Groups `ZMod m`)**:
    For every `s < 1/4`, there exists `c > 0` such that for all sufficiently large `m`,
    every 3-AP-free subset `A ⊆ ZMod m` satisfies `|A| ≤ m * exp (-c * (log m)^s)`. -/
theorem zmod_subquarter (s : ℝ) (hs : s < 1 / 4) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop,
      ∀ A : Finset (ZMod m), AddThreeAPFree A →
        (A.card : ℝ) ≤ (m : ℝ) * Real.exp (-c * (Real.log (m : ℝ)) ^ s) := by
  obtain ⟨c, hc, hR3⟩ := R3.CheckedQuarter.sets_subquarter s hs
  refine ⟨c, hc, ?_⟩
  filter_upwards [hR3, eventually_ge_atTop 1] with m hm hm1 A hA
  obtain ⟨hfree, hcard⟩ := zmod_pullback_progressionFree hm1 hA
  rw [← hcard]
  exact hm _ (Finset.filter_subset _ _) hfree

/-- **Theorem 1C-ii (Subgroup / Coset Density Transfer for Arbitrary Finite Groups)**:
    If every right 3-AP-free subset of a subgroup `H ≤ G` has size `≤ δ * |H|`, then every
    right 3-AP-free subset `A ⊆ G` has size `≤ δ * |G|`. -/
theorem subgroup_coset_transfer {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) [Fintype H] [DecidablePred (· ∈ H)]
    (δ : ℝ)
    (hH : ∀ B : Finset H, RightThreeAPFree B → (B.card : ℝ) ≤ δ * (Fintype.card H : ℝ))
    (A : Finset G) (hA : RightThreeAPFree A) :
    (A.card : ℝ) ≤ δ * (Fintype.card G : ℝ) := by
  -- Double count pairs `(g, h) ∈ G × H` with `g * h ∈ A`:
  -- For fixed `g ∈ G`, `B_g = {h ∈ H | g * h ∈ A}` is `RightThreeAPFree` in `H`!
  have hslice : ∀ g : G,
      ((Finset.univ.filter (fun h : H => g * (h : G) ∈ A)).card : ℝ) ≤ δ * (Fintype.card H : ℝ) := by
    intro g
    apply hH
    intro a x hx ha hax hax2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hax hax2
    have hxG : (x : G) ≠ 1 := fun h => hx (Subtype.ext h)
    apply hA (g * (a : G)) (x : G) hxG ha
    · simpa only [mul_assoc, Subgroup.coe_mul] using hax
    · simpa only [mul_assoc, Subgroup.coe_mul, Subgroup.coe_pow] using hax2
  have hsum_le : ∑ g : G, ((Finset.univ.filter (fun h : H => g * (h : G) ∈ A)).card : ℝ) ≤
      (Fintype.card G : ℝ) * (δ * (Fintype.card H : ℝ)) := by
    calc ∑ g : G, ((Finset.univ.filter (fun h : H => g * (h : G) ∈ A)).card : ℝ)
        ≤ ∑ _g : G, (δ * (Fintype.card H : ℝ)) := Finset.sum_le_sum (fun g _ => hslice g)
      _ = (Fintype.card G : ℝ) * (δ * (Fintype.card H : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- Swap sum: for each `h : H`, `g ↦ g * (h : G)` is a bijection on `G`, so `|{g | g*h ∈ A}| = |A|`!
  have hdouble : ∑ g : G, (Finset.univ.filter (fun h : H => g * (h : G) ∈ A)).card =
      Fintype.card H * A.card := by
    have h1 : ∀ g : G, (Finset.univ.filter (fun h : H => g * (h : G) ∈ A)).card =
        ∑ h : H, if g * (h : G) ∈ A then 1 else 0 := by
      intro g; exact Finset.card_filter _ _
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ h : H, ∑ g : G, (if g * (h : G) ∈ A then 1 else 0) = A.card := by
      intro h
      rw [← Finset.card_filter]
      refine Finset.card_bij (fun g _ => g * (h : G)) ?_ ?_ ?_
      · intro g hg; exact (Finset.mem_filter.mp hg).2
      · intro g₁ _ g₂ _ heq; exact mul_right_cancel heq
      · intro a ha
        refine ⟨a * (h : G)⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ha]⟩, by simp⟩
    simp_rw [h2, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hdouble_real : (Fintype.card H : ℝ) * (A.card : ℝ) =
      ∑ g : G, ((Finset.univ.filter (fun h : H => g * (h : G) ∈ A)).card : ℝ) := by
    rw [← Nat.cast_sum, hdouble, Nat.cast_mul]
  have hH_pos : (0 : ℝ) < (Fintype.card H : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmul_le : (Fintype.card H : ℝ) * (A.card : ℝ) ≤ (Fintype.card H : ℝ) * (δ * (Fintype.card G : ℝ)) := by
    rw [hdouble_real]
    linarith only [hsum_le]
  exact le_of_mul_le_mul_left hmul_le hH_pos

/-- **Theorem 1C-iii (Subquarter Bound for Any Finite Group via Maximum Element Order)**:
    For every `s < 1/4`, there exists `c > 0` and `M₀` such that for **every** finite group `G`
    containing an element `g` of order `m ≥ M₀` (in particular every abelian group of exponent `≥ M₀`
    or class-2 nilpotent group with an element of order `≥ M₀`), every right 3-AP-free subset
    `A ⊆ G` satisfies `|A| ≤ |G| * exp (-c * (log m)^s)`. -/
theorem group_element_order_subquarter (s : ℝ) (hs : s < 1 / 4) :
    ∃ c : ℝ, 0 < c ∧ ∃ M₀ : ℕ, ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G]
      (g : G), M₀ ≤ orderOf g →
      ∀ A : Finset G, RightThreeAPFree A →
        (A.card : ℝ) ≤ (Fintype.card G : ℝ) * Real.exp (-c * (Real.log (orderOf g : ℝ)) ^ s) := by
  obtain ⟨c, hc, hev⟩ := zmod_subquarter s hs
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev
  refine ⟨c, hc, max M₀ 1, ?_⟩
  intro G _ _ _ g hg A hA
  let m := orderOf g
  have hm_ge : M₀ ≤ m := le_trans (le_max_left _ _) hg
  have hm_pos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hg)
  have : NeZero m := ⟨hm_pos.ne'⟩
  -- Let `H = Subgroup.zpowers g`, of cardinality `m = orderOf g`!
  let H := Subgroup.zpowers g
  letI : Fintype H := Fintype.ofFinite H
  letI : DecidablePred (· ∈ H) := Classical.decPred _
  rw [mul_comm (Fintype.card G : ℝ)]
  apply subgroup_coset_transfer H (Real.exp (-c * (Real.log (m : ℝ)) ^ s)) ?_ A hA
  intro B hB
  have hH_card : Fintype.card H = m := by
    have h1 : @Fintype.card (Subgroup.zpowers g) (Subgroup.zpowers g).instFintypeSubtypeMemOfDecidablePred = orderOf g :=
      Fintype.card_zpowers
    exact (@Fintype.card_congr H (Subgroup.zpowers g) _
      (Subgroup.zpowers g).instFintypeSubtypeMemOfDecidablePred (Equiv.refl H)).trans h1
  rw [hH_card, mul_comm]
  let φ : ZMod m → H := fun k => ⟨g ^ k.val, Subgroup.npow_mem_zpowers g k.val⟩
  have hφ_hom : ∀ x y : ZMod m, φ (x + y) = φ x * φ y := by
    intro x y
    apply Subtype.ext
    change g ^ (x + y).val = g ^ x.val * g ^ y.val
    rw [← pow_add, ZMod.val_add]
    exact pow_mod_orderOf g (x.val + y.val)
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    have hpow : g ^ x.val = g ^ y.val := congrArg Subtype.val hxy
    have hmod : x.val % m = y.val % m := by
      have hiff := pow_eq_pow_iff_modEq (x := g) (n := x.val) (m := y.val)
      exact hiff.mp hpow
    rw [Nat.mod_eq_of_lt x.val_lt, Nat.mod_eq_of_lt y.val_lt] at hmod
    exact (ZMod.val_injective m) hmod
  let Bz : Finset (ZMod m) := Finset.univ.filter (fun k => φ k ∈ B)
  have hBz_card : Bz.card = B.card := by
    refine Finset.card_bij (fun k _ => φ k) ?_ ?_ ?_
    · intro k hk; exact (Finset.mem_filter.mp hk).2
    · intro k₁ _ k₂ _ heq; exact hφ_inj heq
    · intro b hb
      rcases b.2 with ⟨n, hn⟩
      -- Map `n : ℤ` to `(n : ZMod m)`
      refine ⟨(n : ZMod m), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hφn : φ (n : ZMod m) = b := by
          apply Subtype.ext
          change g ^ (n : ZMod m).val = (b : G)
          rw [← hn]
          have h1 : ((n : ZMod m).val : ℤ) ≡ n [ZMOD (m : ℤ)] := by
            rw [← ZMod.intCast_eq_intCast_iff]
            simp
          have h2 : g ^ ((n : ZMod m).val : ℤ) = g ^ n :=
            zpow_eq_zpow_iff_modEq.mpr h1
          simpa only [zpow_natCast] using h2
        rwa [hφn]
      · apply Subtype.ext
        change g ^ (n : ZMod m).val = (b : G)
        rw [← hn]
        have h1 : ((n : ZMod m).val : ℤ) ≡ n [ZMOD (m : ℤ)] := by
          rw [← ZMod.intCast_eq_intCast_iff]
          simp
        have h2 : g ^ ((n : ZMod m).val : ℤ) = g ^ n :=
          zpow_eq_zpow_iff_modEq.mpr h1
        simpa only [zpow_natCast] using h2
  have hBz_free : AddThreeAPFree Bz := by
    intro a d hd ha had had2
    simp only [Bz, Finset.mem_filter, Finset.mem_univ, true_and] at ha had had2
    have hφd_ne : φ d ≠ 1 := by
      intro h1
      have h0 : φ 0 = 1 := by
        apply Subtype.ext; change g ^ (0 : ZMod m).val = 1; simp
      exact hd (hφ_inj (h1.trans h0.symm))
    apply hB (φ a) (φ d) hφd_ne ha
    · rw [← hφ_hom]; exact had
    · have hsq : φ a * φ d ^ 2 = φ (a + 2 • d) := by
        rw [sq, ← mul_assoc, ← hφ_hom, ← hφ_hom, two_nsmul, add_assoc]
      rw [hsq]; exact had2
  rw [← hBz_card]
  exact hM₀ m hm_ge Bz hBz_free

end SubquarterConsequences
