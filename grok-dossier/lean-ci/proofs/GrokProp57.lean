/-
SPDX-License-Identifier: Apache-2.0
Grok seat (Lean CI lane), 2 Dec 2026 PT. AI-assisted; kernel-checked, not peer-reviewed.

GrokProp57.lean : Formalization of P1 Proposition 5.7 (the `D = 12` Roth escape):
* `CyclicAP3Free`, `PeriodicBD3Free`: cyclic and bounded-difference 3-AP avoidance on `ZMod p`.
* `periodicBD3Free_density_le_beta3`, `cyclic_density_le_beta3`: all-period periodic-lift
  transfer to `GrokStmt.beta 3 D` (`|A| / p ≤ beta 3 D` for every `p > D` and cyclic 3-AP-free `A`).
* `cyclic_cap3_13_le_4`: exact finite cyclic cap at `p = 13` (`|A| ≤ 4`, hence `|A| / 13 ≤ 4 / 13 < 6 / 19`),
  proved via affine normalization in `ZMod 13` and 56-case kernel verification.
* `cyclic_witness_19`: `{0, 2, 3, 7, 8, 10} ⊆ ZMod 19` is cyclically 3-AP-free of size 6,
  giving `6 / 19 ≤ beta 3 D` for all `1 ≤ D ≤ 18`.
* `witness_177_free_12`, `witness_177_has_step_13`: kernel verification of the 56-site period-177
  cutoff-12 maximizer (`erdos142-codex-computation/certificates.json`), giving `56 / 177 ≤ beta 3 12`
  and exhibiting its explicit step-13 progression `(9, 22, 35)`.
* `prop5_7_roth_escape`: master Proposition 5.7 theorem conditional on Raff–Zeilberger's
  `beta 3 13 ≤ 6 / 19`: every cyclic 3-AP-free support with `p ≥ 13` has density `≤ 6 / 19`
  (attained at `p = 19`), strictly below `56 / 177 = 6 / 19 + 2 / 3363 ≤ beta 3 12`.

Axioms: propext, Classical.choice, Quot.sound (no sorry, no native_decide).
-/
import GrokStatements

open Filter Topology

namespace GrokStmt

/-! ## Section 1: Cyclic and bounded-difference periodic lifts to `beta 3 D` -/

/-- `A ⊆ ZMod p` is cyclically 3-AP-free: no `a, a + d, a + 2d ∈ A` for any nonzero `d : ZMod p`.
For even `p` this includes the order-2 step `p / 2`. -/
def CyclicAP3Free (p : ℕ) (A : Finset (ZMod p)) : Prop :=
  ∀ a d : ZMod p, d ≠ 0 → ¬ (a ∈ A ∧ a + d ∈ A ∧ a + 2 * d ∈ A)

/-- `A ⊆ ZMod p` avoids 3-term progressions of every positive integer step `1 ≤ d ≤ D` modulo `p`. -/
def PeriodicBD3Free (p D : ℕ) (A : Finset (ZMod p)) : Prop :=
  ∀ a : ZMod p, ∀ d : ℕ, 1 ≤ d → d ≤ D →
    ¬ (a ∈ A ∧ a + (d : ZMod p) ∈ A ∧ a + 2 * (d : ZMod p) ∈ A)

/-- Every `CyclicAP3Free p A` with `p > D` avoids all integer steps `1 ≤ d ≤ D` modulo `p`. -/
theorem PeriodicBD3Free.of_cyclicAP3Free {D p : ℕ} (hp : D < p) {A : Finset (ZMod p)}
    (hfree : CyclicAP3Free p A) : PeriodicBD3Free p D A := by
  intro a d hd1 hdD
  apply hfree a (d : ZMod p)
  intro hzero
  have hdvd : p ∣ d := (ZMod.natCast_eq_zero_iff d p).mp hzero
  have hle : p ≤ d := Nat.le_of_dvd (by omega) hdvd
  omega

/-- The `m`-period lift of `A ⊆ ZMod p` into `{0, …, p * m - 1}`. -/
def periodicLift (p : ℕ) (A : Finset (ZMod p)) (m : ℕ) : Finset ℕ :=
  (Finset.range m ×ˢ A).image (fun qr => p * qr.1 + qr.2.val)

private theorem periodicLift_subset {p : ℕ} (hp : 0 < p) (A : Finset (ZMod p)) (m : ℕ) :
    periodicLift p A m ⊆ Finset.range (p * m) := by
  have : NeZero p := ⟨by omega⟩
  intro x hx
  obtain ⟨⟨q, r⟩, hqr, rfl⟩ := Finset.mem_image.mp hx
  have hq : q < m := Finset.mem_range.mp (Finset.mem_product.mp hqr).1
  have hr : r.val < p := ZMod.val_lt r
  have hmul : p * (q + 1) ≤ p * m := Nat.mul_le_mul_left p hq
  rw [Nat.mul_succ] at hmul
  dsimp only
  exact Finset.mem_range.mpr (by omega)

private theorem periodicLift_card {p : ℕ} (hp : 0 < p) (A : Finset (ZMod p)) (m : ℕ) :
    (periodicLift p A m).card = m * A.card := by
  have : NeZero p := ⟨by omega⟩
  unfold periodicLift
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range]
  rintro ⟨q, r⟩ _ ⟨q', r'⟩ _ heq
  simp only at heq
  have hr : r.val < p := ZMod.val_lt r
  have hr' : r'.val < p := ZMod.val_lt r'
  have hdiv1 : (p * q + r.val) / p = q := by
    rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hr, add_zero]
  have hdiv2 : (p * q' + r'.val) / p = q' := by
    rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hr', add_zero]
  have hq : q = q' := by rw [← hdiv1, ← hdiv2, heq]
  subst hq
  have hrv : r.val = r'.val := by omega
  have hrr : r = r' := ZMod.val_injective p hrv
  simp [hrr]

private theorem mem_of_mem_periodicLift {p : ℕ} (hp : 0 < p) {A : Finset (ZMod p)} {m x : ℕ}
    (hx : x ∈ periodicLift p A m) : (x : ZMod p) ∈ A := by
  have : NeZero p := ⟨by omega⟩
  obtain ⟨⟨q, r⟩, hqr, rfl⟩ := Finset.mem_image.mp hx
  have hr : r ∈ A := (Finset.mem_product.mp hqr).2
  have hcast : ((p * q + r.val : ℕ) : ZMod p) = r := by
    push_cast
    rw [ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val]
  rw [hcast]
  exact hr

private theorem periodicLift_free {p D : ℕ} (hp : 0 < p) {A : Finset (ZMod p)}
    (hfree : PeriodicBD3Free p D A) (m : ℕ) :
    BDFree 3 D (periodicLift p A m) := by
  intro a d hd1 hdD hall
  have h0 : (a : ZMod p) ∈ A := by
    have := mem_of_mem_periodicLift hp (hall 0 (by omega))
    simpa using this
  have h1 : (a : ZMod p) + (d : ZMod p) ∈ A := by
    have := mem_of_mem_periodicLift hp (hall 1 (by omega))
    simpa using this
  have h2 : (a : ZMod p) + 2 * (d : ZMod p) ∈ A := by
    have := mem_of_mem_periodicLift hp (hall 2 (by omega))
    simpa [Nat.cast_add, Nat.cast_mul] using this
  exact hfree (a : ZMod p) d hd1 hdD ⟨h0, h1, h2⟩

/-- General periodic-lift lower bound: any `PeriodicBD3Free p D A` with `p > 0` satisfies
`|A| / p ≤ beta 3 D`. -/
theorem periodicBD3Free_density_le_beta3 {p D : ℕ} (hp : 0 < p) {A : Finset (ZMod p)}
    (hfree : PeriodicBD3Free p D A) :
    (A.card : ℝ) / (p : ℝ) ≤ beta 3 D := by
  have key : ∀ m : ℕ, m * A.card ≤ f 3 D (p * m) := by
    intro m
    apply le_csSup (f_bdd 3 D (p * m))
    exact ⟨periodicLift p A m, periodicLift_subset hp A m, periodicLift_free hp hfree m,
      periodicLift_card hp A m⟩
  have ht : Tendsto (fun m : ℕ => (f 3 D (p * m) : ℝ) / ((p * m : ℕ) : ℝ)) atTop (𝓝 (beta 3 D)) :=
    (tendsto_beta 3 D).comp (tendsto_id.const_mul_atTop' hp)
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hk : ((m * A.card : ℕ) : ℝ) ≤ (f 3 D (p * m) : ℝ) := by exact_mod_cast key m
  push_cast at hk ⊢
  rw [div_le_div_iff₀ hppos (mul_pos hppos hmpos)]
  nlinarith

/-- **All-period cyclic transfer theorem:** for every `D ≥ 1`, every `p > D`, and every
cyclically 3-AP-free `A ⊆ ZMod p`, `|A| / p ≤ beta 3 D`. -/
theorem cyclic_density_le_beta3 {D p : ℕ} (_hD : 1 ≤ D) (hp : D < p) {A : Finset (ZMod p)}
    (hfree : CyclicAP3Free p A) :
    (A.card : ℝ) / (p : ℝ) ≤ beta 3 D :=
  periodicBD3Free_density_le_beta3 (by omega) (PeriodicBD3Free.of_cyclicAP3Free hp hfree)

/-! ## Section 2: Exact finite cyclic cap at `p = 13` (`|A| ≤ 4`) -/

private def hasTripleInList13 (L : List (Fin 13)) : Bool :=
  L.any fun u => L.any fun v => L.any fun w =>
    u != v && (u.val + w.val) % 13 == (2 * v.val) % 13

private def allowed13 : List (Fin 13) := [3, 4, 5, 6, 8, 9, 10, 11]

private theorem all_triples_13_have_ap :
    allowed13.all (fun a =>
      allowed13.all (fun b =>
        allowed13.all (fun c =>
          !(a.val < b.val && b.val < c.val) || hasTripleInList13 [0, 1, a, b, c]))) = true := by
  decide

private theorem not_cyclicAP3Free_of_hasTripleInList13 {B : Finset (ZMod 13)} {L : List (Fin 13)}
    (hsub : ∀ z ∈ L, (z.val : ZMod 13) ∈ B) (ht : hasTripleInList13 L = true) :
    ¬ CyclicAP3Free 13 B := by
  intro hfree
  unfold hasTripleInList13 at ht
  simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at ht
  obtain ⟨u, hu, v, hv, w, hw, huv, hmod⟩ := ht
  set zu : ZMod 13 := (u.val : ZMod 13)
  set zv : ZMod 13 := (v.val : ZMod 13)
  set zw : ZMod 13 := (w.val : ZMod 13)
  have hzu : zu ∈ B := hsub u hu
  have hzv : zv ∈ B := hsub v hv
  have hzw : zw ∈ B := hsub w hw
  have hne : zu ≠ zv := by
    intro heq
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt u.isLt, ZMod.val_natCast_of_lt v.isLt] at hval
    exact huv (Fin.ext hval)
  have hsum : zu + zw = 2 * zv := by
    have h1 : zu + zw = (((u.val + w.val) % 13 : ℕ) : ZMod 13) := by
      dsimp only [zu, zw]
      rw [← Nat.cast_add, ZMod.natCast_mod]
    have h2 : 2 * zv = (((2 * v.val) % 13 : ℕ) : ZMod 13) := by
      dsimp only [zv]
      rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, ZMod.natCast_mod]
    rw [h1, h2, hmod]
  refine hfree zu (zv - zu) (sub_ne_zero.mpr hne.symm) ⟨hzu, ?_, ?_⟩
  · simpa using hzv
  · have h3 : zu + 2 * (zv - zu) = zw := by
      have : zw = 2 * zv - zu := eq_sub_of_add_eq' hsum
      rw [this]
      ring
    rw [h3]
    exact hzw

private lemma exists_three_ordered_of_card_ge_three {S : Finset ℕ} (hcard : 3 ≤ S.card) :
    ∃ a b c : ℕ, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ a < b ∧ b < c := by
  have hne1 : S.Nonempty := Finset.card_pos.mp (by omega)
  let a := S.min' hne1
  have ha : a ∈ S := Finset.min'_mem S hne1
  let S1 := S.erase a
  have hS1_card : 2 ≤ S1.card := by rw [Finset.card_erase_of_mem ha]; omega
  have hne2 : S1.Nonempty := Finset.card_pos.mp (by omega)
  let b := S1.min' hne2
  have hb1 : b ∈ S1 := Finset.min'_mem S1 hne2
  have hb_ne_a : b ≠ a := (Finset.mem_erase.mp hb1).1
  have hb : b ∈ S := (Finset.mem_erase.mp hb1).2
  have hab : a < b := lt_of_le_of_ne (Finset.min'_le S b hb) hb_ne_a.symm
  let S2 := S1.erase b
  have hS2_card : 1 ≤ S2.card := by rw [Finset.card_erase_of_mem hb1]; omega
  obtain ⟨c, hc2⟩ := Finset.card_pos.mp (by omega : 0 < S2.card)
  have hc_ne_b : c ≠ b := (Finset.mem_erase.mp hc2).1
  have hc1 : c ∈ S1 := (Finset.mem_erase.mp hc2).2
  have hc : c ∈ S := (Finset.mem_erase.mp hc1).2
  have hbc : b < c := lt_of_le_of_ne (Finset.min'_le S1 c hc1) hc_ne_b.symm
  exact ⟨a, b, c, ha, hb, hc, hab, hbc⟩

private lemma mem_allowed13_of_not_forb {x : Fin 13}
    (h0 : x.val ≠ 0) (h1 : x.val ≠ 1) (h2 : x.val ≠ 2) (h7 : x.val ≠ 7) (h12 : x.val ≠ 12) :
    x ∈ allowed13 := by
  fin_cases x <;> simp [allowed13] at h0 h1 h2 h7 h12 ⊢

private lemma zmod13_affine_normalize {A : Finset (ZMod 13)}
    (hfree : CyclicAP3Free 13 A) (hge : 2 ≤ A.card) :
    ∃ B : Finset (ZMod 13), B.card = A.card ∧ CyclicAP3Free 13 B ∧
      (0 : ZMod 13) ∈ B ∧ (1 : ZMod 13) ∈ B := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  obtain ⟨x₀, hx₀, x₁, hx₁, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  have hdiff : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hne.symm
  let f : ZMod 13 → ZMod 13 := fun z => (x₁ - x₀)⁻¹ * (z - x₀)
  have hfinj : Function.Injective f := by
    intro u v huv
    have h1 : u - x₀ = v - x₀ := mul_left_cancel₀ (inv_ne_zero hdiff) huv
    exact sub_left_inj.mp h1
  let B : Finset (ZMod 13) := A.image f
  refine ⟨B, Finset.card_image_of_injective A hfinj, ?_, ?_, ?_⟩
  · intro a d hd ⟨ha, had, ha2d⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, hv, hfv⟩ := Finset.mem_image.mp had
    obtain ⟨w, hw, hfw⟩ := Finset.mem_image.mp ha2d
    let d' : ZMod 13 := (x₁ - x₀) * d
    have hd' : d' ≠ 0 := mul_ne_zero hdiff hd
    have hmul : (x₁ - x₀)⁻¹ * (x₁ - x₀) = 1 := inv_mul_cancel₀ hdiff
    have hv_eq : u + d' = v := by
      apply hfinj
      rw [hfv]
      dsimp only [f, d']
      calc (x₁ - x₀)⁻¹ * (u + (x₁ - x₀) * d - x₀)
          = (x₁ - x₀)⁻¹ * (u - x₀) + ((x₁ - x₀)⁻¹ * (x₁ - x₀)) * d := by ring
        _ = (x₁ - x₀)⁻¹ * (u - x₀) + d := by rw [hmul, one_mul]
    have hw_eq : u + 2 * d' = w := by
      apply hfinj
      rw [hfw]
      dsimp only [f, d']
      calc (x₁ - x₀)⁻¹ * (u + 2 * ((x₁ - x₀) * d) - x₀)
          = (x₁ - x₀)⁻¹ * (u - x₀) + 2 * (((x₁ - x₀)⁻¹ * (x₁ - x₀)) * d) := by ring
        _ = (x₁ - x₀)⁻¹ * (u - x₀) + 2 * d := by rw [hmul, one_mul]
    exact hfree u d' hd' ⟨hu, hv_eq ▸ hv, hw_eq ▸ hw⟩
  · exact Finset.mem_image.mpr ⟨x₀, hx₀, by simp [f]⟩
  · exact Finset.mem_image.mpr ⟨x₁, hx₁, by simp [f, inv_mul_cancel₀ hdiff]⟩

private lemma zmod13_one_ne_zero : (1 : ZMod 13) ≠ 0 := by decide
private lemma zmod13_seven_ne_zero : (7 : ZMod 13) ≠ 0 := by decide
private lemma zmod13_twelve_add_one : (12 : ZMod 13) + 1 = 0 := by decide
private lemma zmod13_twelve_add_two : (12 : ZMod 13) + 2 * 1 = 1 := by decide
private lemma zmod13_zero_add_two_seven : (0 : ZMod 13) + 2 * 7 = 1 := by decide

/-- **Exact finite cyclic cap at `p = 13`:** every `CyclicAP3Free 13 A` has `A.card ≤ 4`
(hence `|A| / 13 ≤ 4 / 13 < 6 / 19`). -/
theorem cyclic_cap3_13_le_4 {A : Finset (ZMod 13)} (hfree : CyclicAP3Free 13 A) :
    A.card ≤ 4 := by
  by_contra hgt
  have hge5 : 5 ≤ A.card := by omega
  obtain ⟨B, hBcard_eq, hBfree, h0B, h1B⟩ := zmod13_affine_normalize hfree (by omega)
  have hBcard : 5 ≤ B.card := by omega
  have h2not : (2 : ZMod 13) ∉ B := fun h2B =>
    hBfree 0 1 zmod13_one_ne_zero ⟨h0B, by simpa using h1B, by simpa using h2B⟩
  have h12not : (12 : ZMod 13) ∉ B := fun h12B =>
    hBfree 12 1 zmod13_one_ne_zero
      ⟨h12B, by rw [zmod13_twelve_add_one]; exact h0B, by rw [zmod13_twelve_add_two]; exact h1B⟩
  have h7not : (7 : ZMod 13) ∉ B := fun h7B =>
    hBfree 0 7 zmod13_seven_ne_zero
      ⟨h0B, by simpa using h7B, by rw [zmod13_zero_add_two_seven]; exact h1B⟩
  let C : Finset (ZMod 13) := (B.erase 0).erase 1
  have hCcard : 3 ≤ C.card := by
    have h1in : (1 : ZMod 13) ∈ B.erase 0 :=
      Finset.mem_erase.mpr ⟨zmod13_one_ne_zero, h1B⟩
    rw [Finset.card_erase_of_mem h1in, Finset.card_erase_of_mem h0B]
    omega
  let Cnat : Finset ℕ := C.image ZMod.val
  have hCnat_card : 3 ≤ Cnat.card := by
    rw [Finset.card_image_of_injective C (ZMod.val_injective 13)]
    exact hCcard
  obtain ⟨a, b, c, haC, hbC, hcC, hab, hbc⟩ := exists_three_ordered_of_card_ge_three hCnat_card
  have hprop : ∀ n ∈ Cnat, n < 13 ∧ (n : ZMod 13) ∈ B ∧
      n ≠ 0 ∧ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 7 ∧ n ≠ 12 := by
    intro n hn
    obtain ⟨z, hzC, rfl⟩ := Finset.mem_image.mp hn
    have hz1 : z ≠ 1 := (Finset.mem_erase.mp hzC).1
    have hz0 : z ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hzC).2).1
    have hzB : z ∈ B := (Finset.mem_erase.mp (Finset.mem_erase.mp hzC).2).2
    have hcast : (z.val : ZMod 13) = z := ZMod.natCast_zmod_val z
    refine ⟨ZMod.val_lt z, by rw [hcast]; exact hzB, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; exact hz0 (by rw [← hcast, h]; rfl)
    · intro h; exact hz1 (by rw [← hcast, h]; rfl)
    · intro h; exact h2not (by rw [← hcast, h] at hzB; exact hzB)
    · intro h; exact h7not (by rw [← hcast, h] at hzB; exact hzB)
    · intro h; exact h12not (by rw [← hcast, h] at hzB; exact hzB)
  obtain ⟨ha_lt, haB, ha0, ha1, ha2, ha7, ha12⟩ := hprop a haC
  obtain ⟨hb_lt, hbB, hb0, hb1, hb2, hb7, hb12⟩ := hprop b hbC
  obtain ⟨hc_lt, hcB, hc0, hc1, hc2, hc7, hc12⟩ := hprop c hcC
  let fa : Fin 13 := ⟨a, ha_lt⟩
  let fb : Fin 13 := ⟨b, hb_lt⟩
  let fc : Fin 13 := ⟨c, hc_lt⟩
  have hfa : fa ∈ allowed13 := mem_allowed13_of_not_forb ha0 ha1 ha2 ha7 ha12
  have hfb : fb ∈ allowed13 := mem_allowed13_of_not_forb hb0 hb1 hb2 hb7 hb12
  have hfc : fc ∈ allowed13 := mem_allowed13_of_not_forb hc0 hc1 hc2 hc7 hc12
  have hcheck := List.all_eq_true.mp all_triples_13_have_ap fa hfa
  have hcheck2 := List.all_eq_true.mp hcheck fb hfb
  have hcheck3 := List.all_eq_true.mp hcheck2 fc hfc
  have hord : (fa.val < fb.val && fb.val < fc.val) = true := by
    simp [fa, fb, fc, hab, hbc]
  rw [hord] at hcheck3
  simp only [Bool.not_true, Bool.false_or] at hcheck3
  have hsub : ∀ z ∈ ([0, 1, fa, fb, fc] : List (Fin 13)), (z.val : ZMod 13) ∈ B := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact h0B
    · exact h1B
    · exact haB
    · exact hbB
    · exact hcB
  exact not_cyclicAP3Free_of_hasTripleInList13 hsub hcheck3 hBfree

/-! ## Section 3: Exact period-19 cyclic witness (`6 / 19`) -/

/-- Exact 6-element cyclically 3-AP-free witness `{0, 2, 3, 7, 8, 10} ⊆ ZMod 19`. -/
def witness19 : Finset (ZMod 19) := {0, 2, 3, 7, 8, 10}

theorem witness19_card : witness19.card = 6 := by decide

theorem witness19_cyclicFree : CyclicAP3Free 19 witness19 := by
  unfold CyclicAP3Free
  decide

/-- **Exact period-19 cyclic witness:** attains `6 / 19` and gives `6 / 19 ≤ beta 3 D`
for all `1 ≤ D ≤ 18`. -/
theorem cyclic_witness_19 :
    witness19.card = 6 ∧ CyclicAP3Free 19 witness19 ∧
      ∀ D : ℕ, 1 ≤ D → D ≤ 18 → (6 : ℝ) / 19 ≤ beta 3 D := by
  refine ⟨witness19_card, witness19_cyclicFree, fun D hD1 hD18 => ?_⟩
  have h := cyclic_density_le_beta3 hD1 (by omega : D < 19) witness19_cyclicFree
  simpa [witness19_card] using h

/-! ## Section 4: Exact 56-site period-177 witness at cutoff `D = 12` -/

/-- 177-bit occupancy bitmask of the certified `D = 12` period-177 maximizer
from `erdos142-codex-computation/certificates.json` (56 occupied sites). -/
def mask177 : ℕ :=
  148553786638692523055711600596025450316916637657293568

/-- Occupancy indicator modulo 177 using kernel-native `Nat.pow`, `Nat.div`, `Nat.mod`. -/
def occ177 (i : ℕ) : Bool :=
  (mask177 / 2 ^ (i % 177)) % 2 == 1

/-- The 56-element residue support of the period-177 cutoff-12 witness in `ZMod 177`. -/
def witness177 : Finset (ZMod 177) :=
  Finset.univ.filter (fun r : ZMod 177 => occ177 r.val = true)

private def check177Free12At (i : ℕ) : Bool :=
  !(occ177 i && occ177 (i + 1) && occ177 (i + 2)) &&
  !(occ177 i && occ177 (i + 2) && occ177 (i + 4)) &&
  !(occ177 i && occ177 (i + 3) && occ177 (i + 6)) &&
  !(occ177 i && occ177 (i + 4) && occ177 (i + 8)) &&
  !(occ177 i && occ177 (i + 5) && occ177 (i + 10)) &&
  !(occ177 i && occ177 (i + 6) && occ177 (i + 12)) &&
  !(occ177 i && occ177 (i + 7) && occ177 (i + 14)) &&
  !(occ177 i && occ177 (i + 8) && occ177 (i + 16)) &&
  !(occ177 i && occ177 (i + 9) && occ177 (i + 18)) &&
  !(occ177 i && occ177 (i + 10) && occ177 (i + 20)) &&
  !(occ177 i && occ177 (i + 11) && occ177 (i + 22)) &&
  !(occ177 i && occ177 (i + 12) && occ177 (i + 24))

/-- Structural divide-and-conquer boolean check over `[lo, lo + 2^d)` (depth `d`). -/
private def allPow2 (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => p lo
  | d + 1, lo => allPow2 p d lo && allPow2 p d (lo + 2 ^ d)

private theorem allPow2_eq_true {p : ℕ → Bool} :
    ∀ d lo, allPow2 p d lo = true → ∀ k, lo ≤ k → k < lo + 2 ^ d → p k = true
  | 0, lo, h, k, hlo, hhi => by
      have hk : k = lo := by omega
      subst hk
      exact h
  | d + 1, lo, h, k, hlo, hhi => by
      simp only [allPow2, Bool.and_eq_true] at h
      rw [pow_succ] at hhi
      by_cases hlt : k < lo + 2 ^ d
      · exact allPow2_eq_true d lo h.1 k hlo hlt
      · exact allPow2_eq_true d (lo + 2 ^ d) h.2 k (by omega) (by omega)

/-- Structural divide-and-conquer popcount over `[lo, lo + 2^d)` (depth `d`). -/
private def countPow2 (p : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, lo => if p lo then 1 else 0
  | d + 1, lo => countPow2 p d lo + countPow2 p d (lo + 2 ^ d)

private theorem countPow2_eq_card (p : ℕ → Bool) :
    ∀ d lo, countPow2 p d lo = ((Finset.Ico lo (lo + 2 ^ d)).filter (fun k => p k = true)).card
  | 0, lo => by
      have hico : Finset.Ico lo (lo + 2 ^ 0) = {lo} := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_singleton, pow_zero]; omega
      rw [hico]
      unfold countPow2
      cases hp : p lo <;> simp [Finset.filter_singleton, hp]
  | d + 1, lo => by
      simp only [countPow2]
      rw [countPow2_eq_card p d lo, countPow2_eq_card p d (lo + 2 ^ d)]
      have hsplit : Finset.Ico lo (lo + 2 ^ (d + 1)) =
          Finset.Ico lo (lo + 2 ^ d) ∪ Finset.Ico (lo + 2 ^ d) (lo + 2 ^ d + 2 ^ d) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_union]
        rw [pow_succ]
        omega
      have hdisj : Disjoint
          ((Finset.Ico lo (lo + 2 ^ d)).filter (fun k => p k = true))
          ((Finset.Ico (lo + 2 ^ d) (lo + 2 ^ d + 2 ^ d)).filter (fun k => p k = true)) := by
        rw [Finset.disjoint_left]
        intro x hx hy
        simp only [Finset.mem_filter, Finset.mem_Ico] at hx hy
        omega
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj]

private theorem check177Free12_eq_true :
    allPow2 (fun i => !(i < 177) || check177Free12At i) 8 0 = true := by decide

private theorem count_occ177 :
    countPow2 (fun i => decide (i < 177) && occ177 i) 8 0 = 56 := by decide

theorem witness177_card : witness177.card = 56 := by
  have himg : witness177.image ZMod.val = (Finset.range 177).filter (fun i => occ177 i = true) := by
    ext i
    simp only [witness177, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨ZMod.val_lt r, hr⟩
    · rintro ⟨hi, hoc⟩
      refine ⟨(i : ZMod 177), ?_, ZMod.val_natCast_of_lt hi⟩
      rwa [ZMod.val_natCast_of_lt hi]
  have h1 : witness177.card = ((Finset.range 177).filter (fun i => occ177 i = true)).card := by
    rw [← himg, Finset.card_image_of_injective _ (ZMod.val_injective 177)]
  have h2 : (Finset.range 177).filter (fun i => occ177 i = true) =
      (Finset.Ico 0 (0 + 2 ^ 8)).filter (fun i => (decide (i < 177) && occ177 i) = true) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨hx, hoc⟩
      exact ⟨⟨Nat.zero_le _, by omega⟩, hx, hoc⟩
    · rintro ⟨_, hx, hoc⟩
      exact ⟨hx, hoc⟩
  rw [h1, h2, ← countPow2_eq_card, count_occ177]

/-- **Exact period-177 witness avoids all steps `1 ≤ d ≤ 12` and gives `56 / 177 ≤ beta 3 12`.** -/
theorem witness_177_free_12 :
    witness177.card = 56 ∧ PeriodicBD3Free 177 12 witness177 ∧ (56 : ℝ) / 177 ≤ beta 3 12 := by
  have hfree : PeriodicBD3Free 177 12 witness177 := by
    intro a d hd1 hd12 ⟨h0, h1, h2⟩
    have hi : a.val < 177 := ZMod.val_lt a
    have hchk0 := allPow2_eq_true 8 0 check177Free12_eq_true a.val (Nat.zero_le _) (by omega)
    have hchk : check177Free12At a.val = true := by
      simpa [hi] using hchk0
    simp only [witness177, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1 h2
    have hmod1 : (a + (d : ZMod 177)).val % 177 = (a.val + d) % 177 := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_mod, Nat.add_mod_mod]
    have hmod2 : (a + 2 * (d : ZMod 177)).val % 177 = (a.val + 2 * d) % 177 := by
      have h2d : (2 : ZMod 177) * (d : ZMod 177) = ((2 * d : ℕ) : ZMod 177) := by push_cast; rfl
      rw [h2d, ZMod.val_add, ZMod.val_natCast, Nat.mod_mod, Nat.add_mod_mod]
    have hoc0 : occ177 a.val = true := h0
    have hoc1 : occ177 (a.val + d) = true := by
      unfold occ177 at h1 ⊢; rwa [← hmod1]
    have hoc2 : occ177 (a.val + 2 * d) = true := by
      unfold occ177 at h2 ⊢; rwa [← hmod2]
    unfold check177Free12At at hchk
    interval_cases d <;> simp_all
  have hbeta := periodicBD3Free_density_le_beta3 (by decide : 0 < 177) hfree
  rw [witness177_card] at hbeta
  exact ⟨witness177_card, hfree, by norm_num at hbeta ⊢; exact hbeta⟩

/-- **Explicit step-13 progression `(9, 22, 35)` inside `witness177`:**
proves `witness177` is NOT cyclically 3-AP-free and fails at step 13. -/
theorem witness_177_has_step_13 :
    ((9 : ZMod 177) ∈ witness177 ∧
      (9 : ZMod 177) + (13 : ZMod 177) ∈ witness177 ∧
      (9 : ZMod 177) + 2 * (13 : ZMod 177) ∈ witness177) ∧
    ¬ PeriodicBD3Free 177 13 witness177 ∧
    ¬ CyclicAP3Free 177 witness177 := by
  have hm9 : (9 : ZMod 177) ∈ witness177 := by
    simp only [witness177, Finset.mem_filter, Finset.mem_univ, true_and]
    decide
  have hm22 : (9 : ZMod 177) + (13 : ZMod 177) ∈ witness177 := by
    simp only [witness177, Finset.mem_filter, Finset.mem_univ, true_and]
    decide
  have hm35 : (9 : ZMod 177) + 2 * (13 : ZMod 177) ∈ witness177 := by
    simp only [witness177, Finset.mem_filter, Finset.mem_univ, true_and]
    decide
  refine ⟨⟨hm9, hm22, hm35⟩, ?_, ?_⟩
  · intro hfree
    exact hfree (9 : ZMod 177) 13 (by decide) (by decide) ⟨hm9, hm22, hm35⟩
  · intro hfree
    exact hfree (9 : ZMod 177) (13 : ZMod 177) (by decide) ⟨hm9, hm22, hm35⟩

/-! ## Section 5: Master Proposition 5.7 theorem (the `D = 12` Roth escape) -/

/-- **P1 Proposition 5.7 (the `D = 12` Roth escape):**
Assuming Raff–Zeilberger's cutoff-13 upper bound `beta 3 13 ≤ 6 / 19`:
1. Every cyclically 3-AP-free support `A ⊆ ZMod p` with `p ≥ 13` has density `|A| / p ≤ 6 / 19`.
2. This maximum `6 / 19` is attained at period `p = 19` by `witness19 = {0, 2, 3, 7, 8, 10}`.
3. At cutoff `D = 12`, `beta 3 12 ≥ 56 / 177 = 6 / 19 + 2 / 3363 > 6 / 19`.
4. Consequently `beta 3 12` strictly beats every cyclically 3-AP-free support of period `p ≥ 13`. -/
theorem prop5_7_roth_escape (h13 : beta 3 13 ≤ 6 / 19) :
    (∀ p : ℕ, 13 ≤ p → ∀ A : Finset (ZMod p), CyclicAP3Free p A →
      (A.card : ℝ) / (p : ℝ) ≤ 6 / 19) ∧
    (CyclicAP3Free 19 witness19 ∧ (witness19.card : ℝ) / 19 = 6 / 19) ∧
    ((56 : ℝ) / 177 ≤ beta 3 12 ∧ (56 : ℝ) / 177 = 6 / 19 + 2 / 3363 ∧
      (6 : ℝ) / 19 < 56 / 177) ∧
    (∀ p : ℕ, 13 ≤ p → ∀ A : Finset (ZMod p), CyclicAP3Free p A →
      (A.card : ℝ) / (p : ℝ) < beta 3 12) := by
  have hall : ∀ p : ℕ, 13 ≤ p → ∀ A : Finset (ZMod p), CyclicAP3Free p A →
      (A.card : ℝ) / (p : ℝ) ≤ 6 / 19 := by
    intro p hp A hfree
    by_cases hp13 : p = 13
    · subst hp13
      have hle4 : (A.card : ℝ) ≤ 4 := by exact_mod_cast cyclic_cap3_13_le_4 hfree
      have hdiv : (A.card : ℝ) / (13 : ℕ) ≤ 4 / 13 := by
        norm_num
        linarith
      linarith
    · have hgt : 13 < p := by omega
      exact (cyclic_density_le_beta3 (by decide : 1 ≤ 13) hgt hfree).trans h13
  have hw19 : CyclicAP3Free 19 witness19 ∧ (witness19.card : ℝ) / 19 = 6 / 19 := by
    refine ⟨witness19_cyclicFree, ?_⟩
    rw [witness19_card]
    norm_num
  have h12 : (56 : ℝ) / 177 ≤ beta 3 12 := witness_177_free_12.2.2
  have hgap : (56 : ℝ) / 177 = 6 / 19 + 2 / 3363 := by norm_num
  have hlt : (6 : ℝ) / 19 < 56 / 177 := by norm_num
  refine ⟨hall, hw19, ⟨h12, hgap, hlt⟩, fun p hp A hfree => ?_⟩
  exact lt_of_le_of_lt (hall p hp A hfree) (lt_of_lt_of_le hlt h12)

end GrokStmt

#print axioms GrokStmt.PeriodicBD3Free.of_cyclicAP3Free
#print axioms GrokStmt.periodicBD3Free_density_le_beta3
#print axioms GrokStmt.cyclic_density_le_beta3
#print axioms GrokStmt.cyclic_cap3_13_le_4
#print axioms GrokStmt.cyclic_witness_19
#print axioms GrokStmt.witness_177_free_12
#print axioms GrokStmt.witness_177_has_step_13
#print axioms GrokStmt.prop5_7_roth_escape
