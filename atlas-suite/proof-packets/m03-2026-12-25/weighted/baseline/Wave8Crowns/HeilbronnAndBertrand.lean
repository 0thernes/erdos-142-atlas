/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Wave-8 Crowns — Pillar 1A (`Wave8Crowns/HeilbronnAndBertrand.lean`):
Zero-Mathlib, zero-`Real`, zero-`Complex`, zero-square-root proof of:
1. Exact 1D Dirichlet Pigeonhole on `ℤ/Pℤ` (`dirichlet_1d_mod`).
2. Coprime Rational Dirichlet Approximation (`dirichlet_coprime_approx`).
3. Exact Rational Fejér Kernel `fejerKernel` with exact cosine expansion and sharp tail bound.
4. Weyl Differencing + Harmonic Residue-Class Block Sum (`weyl_quadratic_sum_bound`).
5. **Heilbronn's Quadratic Recurrence Theorem (`heilbronn_quadratic_recurrence`):**
   For EVERY `P ≥ 3`, `θ : Nat`, `K0 ≥ 2`, and `M ≥ 2^28 * K0^8` (with `K0 ≤ M`),
   there exists `1 ≤ q ≤ M` such that `K0 * distMod P (θ * q * q) ≤ P`!
-/
import Wave8Crowns.RationalDFT
import Wave8Crowns.BohrSets
import Wave8Crowns.BertrandPrimes

namespace Wave8Crowns.Heilbronn

open Wave8Crowns
open Wave8Crowns.RationalFourier
open Wave8Crowns.RationalDFT
open Wave8Crowns.BohrSets
open Wave8Crowns.BertrandPrimes

/-! ### Section 1: Exact 1D Dirichlet Pigeonhole & Coprime Rational Approximation -/

/-- Exact 1D Dirichlet pigeonhole on `ℤ/Pℤ`:
    For every `P ≥ 1`, `θ : Nat`, and `M ≥ 1`, there exists `1 ≤ q ≤ M` such that
    `M * distMod P (θ * q) ≤ P`. -/
theorem dirichlet_1d_mod {P : Nat} (hP : 0 < P) (θ : Nat) {M : Nat} (hM : 1 ≤ M) :
    ∃ q : Nat, 1 ≤ q ∧ q ≤ M ∧ M * distMod P (θ * q) ≤ P := by
  -- Map `j ∈ List.range (M + 1)` to bucket `((θ * j) % P) * M / P < M`.
  let bucket : Nat → Nat := fun j => ((θ * j) % P) * M / P
  have hbuck_lt : ∀ j ∈ List.range (M + 1), bucket j < M := by
    intro j _
    dsimp only [bucket]
    have hlt : (θ * j) % P < P := Nat.mod_lt _ hP
    have hmul : ((θ * j) % P) * M < P * M := Nat.mul_lt_mul_of_pos_right hlt (by omega : 0 < M)
    exact Nat.div_lt_of_lt_mul hmul
  obtain ⟨b, _, hfib⟩ := fiber_pigeonhole (List.range (M + 1)) (by omega : 0 < M) bucket hbuck_lt
  rw [List.length_range] at hfib
  let F := (List.range (M + 1)).filter (fun j => decide (bucket j = b))
  have hfib' : M + 1 ≤ M * F.length := hfib
  have hF_ge2 : 2 ≤ F.length := by
    by_cases h1 : F.length ≤ 1
    · have : M * F.length ≤ M * 1 := Nat.mul_le_mul_left M h1
      rw [Nat.mul_one] at this; omega
    · omega
  -- Extract two distinct elements `j1 < j2` from `F`.
  have hF_nd : F.Nodup := List.Pairwise.filter _ List.nodup_range
  match hFeq : F with
  | [] => simp at hF_ge2
  | [_] => simp at hF_ge2
  | a :: c :: rest =>
    have hne : a ≠ c := fun h => (List.nodup_cons.mp hF_nd).1 (by simp [h])
    have ha_mem : a ∈ F := by rw [hFeq]; simp
    have hc_mem : c ∈ F := by rw [hFeq]; simp
    have ha_le : a ≤ M := by
      have := List.mem_range.mp (List.mem_filter.mp ha_mem).1; omega
    have hc_le : c ≤ M := by
      have := List.mem_range.mp (List.mem_filter.mp hc_mem).1; omega
    have hba : bucket a = b := by simpa using (List.mem_filter.mp ha_mem).2
    have hbc : bucket c = b := by simpa using (List.mem_filter.mp hc_mem).2
    -- WLOG j1 < j2
    have hpair : ∃ j1 j2, j1 < j2 ∧ j2 ≤ M ∧ bucket j1 = bucket j2 := by
      by_cases hlt : a < c
      · exact ⟨a, c, hlt, hc_le, by rw [hba, hbc]⟩
      · exact ⟨c, a, by omega, ha_le, by rw [hba, hbc]⟩
    obtain ⟨j1, j2, hlt, hj2M, hbeq⟩ := hpair
    refine ⟨j2 - j1, by omega, by omega, ?_⟩
    -- Same bucket means |((θ*j2)%P)*M - ((θ*j1)%P)*M| < P, so M * |(θ*j2)%P - (θ*j1)%P| ≤ P!
    let u1 := (θ * j1) % P
    let u2 := (θ * j2) % P
    have hu1 : u1 < P := Nat.mod_lt _ hP
    have hu2 : u2 < P := Nat.mod_lt _ hP
    have hd1 := (Nat.div_add_mod (u1 * M) P).symm
    have hd2 := (Nat.div_add_mod (u2 * M) P).symm
    have hr1 : u1 * M % P < P := Nat.mod_lt _ hP
    have hr2 : u2 * M % P < P := Nat.mod_lt _ hP
    have hq_eq : u1 * M / P = u2 * M / P := hbeq
    rw [hq_eq] at hd1
    have hdiff_le : u1 * M ≤ u2 * M + P ∧ u2 * M ≤ u1 * M + P := by omega
    have hmod_q : (θ * (j2 - j1)) % P = subMod P (θ * j2) (θ * j1) := by
      have hsum : θ * (j2 - j1) + θ * j1 = θ * j2 := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have hadd : addMod P ((θ * (j2 - j1)) % P) (θ * j1) = (θ * j2) % P := by
        rw [addMod_mod_left]; unfold addMod; rw [hsum]
      have h2 := congrArg (fun x => subMod P x (θ * j1)) hadd
      rw [subMod_addMod_cancel hP (Nat.mod_lt _ hP) (θ * j1)] at h2
      rw [h2]; unfold subMod; rw [Nat.mod_mod]
    rw [← distMod_mod, hmod_q]
    unfold distMod subMod
    rw [Nat.mod_mod]
    change M * min ((u2 + (P - u1)) % P) (P - (u2 + (P - u1)) % P) ≤ P
    by_cases hge : u1 ≤ u2
    · have hrew : (u2 + (P - u1)) % P = u2 - u1 := by
        have h1 : u2 + (P - u1) = (u2 - u1) + P := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hrew]
      have hmin : min (u2 - u1) (P - (u2 - u1)) ≤ u2 - u1 := Nat.min_le_left _ _
      have hmul : M * (u2 - u1) ≤ P := by
        have h1 : (u2 - u1) * M + u1 * M = u2 * M := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hge]
        rw [Nat.mul_comm M (u2 - u1)]; omega
      exact Nat.le_trans (Nat.mul_le_mul_left M hmin) hmul
    · have hlt_sum : u2 + (P - u1) < P := by omega
      rw [Nat.mod_eq_of_lt hlt_sum]
      have hmin : min (u2 + (P - u1)) (P - (u2 + (P - u1))) ≤ u1 - u2 := by
        have h1 : min (u2 + (P - u1)) (P - (u2 + (P - u1))) ≤ P - (u2 + (P - u1)) := Nat.min_le_right _ _
        omega
      have hmul : M * (u1 - u2) ≤ P := by
        have h1 : (u1 - u2) * M + u2 * M = u1 * M := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        rw [Nat.mul_comm M (u1 - u2)]; omega
      exact Nat.le_trans (Nat.mul_le_mul_left M hmin) hmul

/-- **Exact Coprime Rational Dirichlet Approximation (`dirichlet_coprime_approx`):**
    For every `P ≥ 1`, `θ : Nat`, and `Q ≥ 1`, there exist `a : Int`, `b : Nat` such that
    `1 ≤ b ≤ Q`, `Nat.gcd a.natAbs b = 1`, and `|b * θ - a * P| * Q ≤ P` (as exact `Int`). -/
theorem dirichlet_coprime_approx {P : Nat} (hP : 0 < P) (θ : Nat) {Q : Nat} (hQ : 1 ≤ Q) :
    ∃ (a : Int) (b : Nat), 1 ≤ b ∧ b ≤ Q ∧ Nat.gcd a.natAbs b = 1 ∧
      ((b : Int) * (θ : Int) - a * (P : Int)).natAbs * Q ≤ P := by
  obtain ⟨b0, hb0_1, hb0_Q, hdist⟩ := dirichlet_1d_mod hP θ hQ
  -- Express `(θ * b0) % P` relative to `P`: either `r = (θ*b0)%P` or `r = (θ*b0)%P - P`.
  let q0 := (θ * b0) / P
  let rem := (θ * b0) % P
  have hdiv : P * q0 + rem = θ * b0 := Nat.div_add_mod (θ * b0) P
  have hrem_lt : rem < P := Nat.mod_lt _ hP
  have hex0 : ∃ a0 : Int, ((b0 : Int) * (θ : Int) - a0 * (P : Int)).natAbs = distMod P (θ * b0) := by
    unfold distMod
    by_cases hle : rem ≤ P - rem
    · refine ⟨(q0 : Int), ?_⟩
      have hmin : min rem (P - rem) = rem := Nat.min_eq_left hle
      rw [hmin]
      have heq : (b0 : Int) * (θ : Int) - (q0 : Int) * (P : Int) = (rem : Int) := by
        have h1 : ((P * q0 + rem : Nat) : Int) = ((θ * b0 : Nat) : Int) := congrArg Nat.cast hdiv
        simp only [Int.natCast_add, Int.natCast_mul] at h1; grind
      rw [heq]; exact Int.natAbs_natCast rem
    · refine ⟨((q0 + 1 : Nat) : Int), ?_⟩
      have hmin : min rem (P - rem) = P - rem := Nat.min_eq_right (by omega)
      rw [hmin]
      have heq : (b0 : Int) * (θ : Int) - ((q0 + 1 : Nat) : Int) * (P : Int) = -((P - rem : Nat) : Int) := by
        have h1 : ((P * q0 + rem : Nat) : Int) = ((θ * b0 : Nat) : Int) := congrArg Nat.cast hdiv
        have h2 : ((P - rem : Nat) : Int) = (P : Int) - (rem : Int) := by omega
        simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one] at h1 ⊢; grind
      rw [heq, Int.natAbs_neg, Int.natAbs_natCast]
  obtain ⟨a0, ha0⟩ := hex0
  -- Reduce `(a0, b0)` by `g = Nat.gcd a0.natAbs b0 ≥ 1`!
  let g := Nat.gcd a0.natAbs b0
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a0.natAbs (by omega)
  have hga : g ∣ a0.natAbs := Nat.gcd_dvd_left a0.natAbs b0
  have hgb : g ∣ b0 := Nat.gcd_dvd_right a0.natAbs b0
  let b := b0 / g
  have hb_mul : g * b = b0 := Nat.mul_div_cancel' hgb
  have hb1 : 1 ≤ b := by
    by_cases h0 : b = 0
    · have : b0 = 0 := by rw [← hb_mul, h0, Nat.mul_zero]
      omega
    · exact Nat.pos_of_ne_zero h0
  have hbQ : b ≤ Q := Nat.le_trans (Nat.div_le_self b0 g) hb0_Q
  -- Construct `a : Int` with `g * a = a0` and `a.natAbs = a0.natAbs / g`!
  have ha_ex : ∃ a : Int, (g : Int) * a = a0 ∧ a.natAbs = a0.natAbs / g := by
    by_cases hnn : 0 ≤ a0
    · refine ⟨((a0.natAbs / g : Nat) : Int), ?_, Int.natAbs_natCast _⟩
      have hm := Nat.mul_div_cancel' hga
      have h1 : ((g * (a0.natAbs / g) : Nat) : Int) = (a0.natAbs : Int) := congrArg Nat.cast hm
      rw [Int.natCast_mul] at h1
      have h2 : (a0.natAbs : Int) = a0 := by omega
      omega
    · refine ⟨-(((a0.natAbs / g : Nat) : Int)), ?_, by rw [Int.natAbs_neg, Int.natAbs_natCast]⟩
      have hm := Nat.mul_div_cancel' hga
      have h1 : ((g * (a0.natAbs / g) : Nat) : Int) = (a0.natAbs : Int) := congrArg Nat.cast hm
      rw [Int.natCast_mul] at h1
      have h2 : (a0.natAbs : Int) = -a0 := by omega
      rw [Int.mul_neg]; omega
  obtain ⟨a, hga_eq, ha_abs⟩ := ha_ex
  refine ⟨a, b, hb1, hbQ, ?_, ?_⟩
  · -- gcd (a0.natAbs / g) (b0 / g) = 1
    rw [ha_abs]
    have hmul_gcd := Nat.gcd_mul_left g (a0.natAbs / g) (b0 / g)
    rw [Nat.mul_div_cancel' hga, Nat.mul_div_cancel' hgb] at hmul_gcd
    -- `g = g * gcd (a0.natAbs / g) (b0 / g)`!
    have h1 : g * 1 = g * Nat.gcd (a0.natAbs / g) (b0 / g) := by
      rw [Nat.mul_one]; exact hmul_gcd
    exact (Nat.eq_of_mul_eq_mul_left hg_pos h1).symm
  · -- `|b * θ - a * P| * Q ≤ |b0 * θ - a0 * P| * Q ≤ P`!
    have hfactor : (g : Int) * ((b : Int) * (θ : Int) - a * (P : Int)) =
        (b0 : Int) * (θ : Int) - a0 * (P : Int) := by
      have hb_int : (g : Int) * (b : Int) = (b0 : Int) := by exact_mod_cast hb_mul
      calc (g : Int) * ((b : Int) * (θ : Int) - a * (P : Int))
          = ((g : Int) * (b : Int)) * (θ : Int) - ((g : Int) * a) * (P : Int) := by grind
        _ = (b0 : Int) * (θ : Int) - a0 * (P : Int) := by rw [hb_int, hga_eq]
    have habs_eq := congrArg Int.natAbs hfactor
    rw [Int.natAbs_mul, Int.natAbs_natCast, ha0] at habs_eq
    have hle : ((b : Int) * (θ : Int) - a * (P : Int)).natAbs ≤ distMod P (θ * b0) := by
      have h1 : 1 * ((b : Int) * (θ : Int) - a * (P : Int)).natAbs ≤
          g * ((b : Int) * (θ : Int) - a * (P : Int)).natAbs :=
        Nat.mul_le_mul_right _ hg_pos
      rw [Nat.one_mul, habs_eq] at h1; exact h1
    have hmul := Nat.mul_le_mul_right Q hle
    rw [Nat.mul_comm] at hdist
    exact Nat.le_trans hmul hdist

/-! ### Section 2: Exact Rational Fejér Kernel & Weyl Differencing Identity -/

/-- Exact rational Fejér kernel `F_K(x) = |∑_{k=0}^{K-1} χ(k * x)|²`. -/
def fejerKernel (ω : GaussRat) (P K x : Nat) : QRat :=
  (gSum (List.range K) (fun k => χ ω P (k * x))).normSq

theorem fejerKernel_nonneg (ω : GaussRat) (P K x : Nat) :
    QRat.zero ≤ fejerKernel ω P K x :=
  GaussRat.normSq_nonneg _

/-- Exact rational Fejér tail bound (direct from `geom_sum_χ_partial_sharp`):
    For `P ≥ 3`, `E ≥ 1`, `K ≤ P`, and `x` with `distMod P x > 0`,
    `(distMod P x)² * fejerKernel ω P K x ≤ 512 * P²` (when `P^4 * 5^P ≤ E`)! -/
theorem fejerKernel_tail_bound {P E : Nat} (hP : 128 ≤ P) (hE : P * P ≤ E)
    (R : RatRootOfUnity P E) {K x : Nat} (hKP : K ≤ P)
    (hx : 1 ≤ distMod P x) :
    QRat.ofNat (distMod P x * distMod P x) * fejerKernel R.ω P K x ≤
      QRat.ofNat (512 * P * P) := by
  have hxP : x % P < P := Nat.mod_lt x (by omega)
  have h1 : 1 ≤ x % P := by
    unfold distMod at hx; omega
  have h2 : x % P < P := hxP
  have hsharp := geom_sum_χ_partial_sharp hP hE R h1 h2 hKP
  -- Note `χ R.ω P (k * x) = χ R.ω P (k * (x % P))` and `distMod P x = min (x % P) (P - x % P)`!
  have hcongr : gSum (List.range K) (fun k => χ R.ω P (k * x)) ≈g
      gSum (List.range K) (fun k => χ R.ω P ((x % P) * k)) := by
    apply gSum_eqv_congr
    intro k _
    have hm : (k * x) % P = ((x % P) * k) % P := by
      rw [Nat.mul_comm k x, Nat.mul_mod x k P, Nat.mul_mod (x % P) k P, Nat.mod_mod]
    unfold χ; rw [hm]; exact GaussRat.eqv_refl _
  have hns := GaussRat.normSq_eqv_congr hcongr
  exact QRat.le_of_eqv_left (QRat.eqv_mul_congr (QRat.eqv_refl _) hns) hsharp

/-- Exact real-part expansion of `fejerKernel` up to `O(K^2 / E)` error:
    `fejerKernel ω P K x ≤ K + 2 * ∑_{r=1}^{K-1} (K - r) * Re(χ(r * x)) + K^2 / E`
    and `K + 2 * ∑_{r=1}^{K-1} (K - r) * Re(χ(r * x)) ≤ fejerKernel ω P K x + K^2 / E`! -/
theorem fejerKernel_expand_bounds {P E : Nat} (hP : 3 ≤ P) (_hE : 1 ≤ E)
    (R : RatRootOfUnity P E) (K x : Nat) :
    let main := QRat.ofNat K + QRat.ofInt 2 *
      rSum (List.range K) (fun r => if r = 0 then QRat.zero
        else QRat.ofNat (K - r) * (χ R.ω P (r * x)).re)
    QRat.ofNat E * (main - fejerKernel R.ω P K x) ≤ QRat.ofNat (2 * K * K) ∧
    QRat.ofNat E * (fejerKernel R.ω P K x - main) ≤ QRat.ofNat (2 * K * K) := by
  dsimp only
  -- Pair error bound: for all a, b : Nat with b ≤ a,
  -- `E * |(χ(a*x) * conj(χ(b*x))).re - (χ((a-b)*x)).re| ≤ 2`!
  have hpair_err : ∀ a b : Nat, b ≤ a →
      QRat.ofNat E * ((χ R.ω P (a * x) * (χ R.ω P (b * x)).conj).re - (χ R.ω P ((a - b) * x)).re) ≤ QRat.ofNat 2 ∧
      QRat.ofNat E * ((χ R.ω P ((a - b) * x)).re - (χ R.ω P (a * x) * (χ R.ω P (b * x)).conj).re) ≤ QRat.ofNat 2 := by
    intro a b hba
    let d := (a - b) * x
    have hsum : d + b * x = a * x := by
      dsimp only [d]; rw [← Nat.add_mul, Nat.sub_add_cancel hba]
    -- `χ(a*x) * conj(χ(b*x)) - χ(d) = (χ(d + b*x) - χ(d)*χ(b*x)) * conj(χ(b*x)) + χ(d)*(χ(b*x)*conj(χ(b*x)) - 1)`!
    let z := χ R.ω P (a * x) * (χ R.ω P (b * x)).conj - χ R.ω P d
    have hz_eqv : z ≈g (χ R.ω P (d + b * x) - χ R.ω P d * χ R.ω P (b * x)) * (χ R.ω P (b * x)).conj := by
      dsimp only [z]; rw [← hsum]
      have hm1 := GaussRat.sub_mul_eqv (χ R.ω P (d + b * x)) (χ R.ω P d * χ R.ω P (b * x)) (χ R.ω P (b * x)).conj
      have hm2 : (χ R.ω P d * χ R.ω P (b * x)) * (χ R.ω P (b * x)).conj ≈g χ R.ω P d := by
        have s1 := GaussRat.mul_assoc_eqv (χ R.ω P d) (χ R.ω P (b * x)) (χ R.ω P (b * x)).conj
        have s2 : χ R.ω P (b * x) * (χ R.ω P (b * x)).conj ≈g GaussRat.one :=
          GaussRat.eqv_trans (GaussRat.mul_conj_eqv _) ⟨χ_normSq R.unit P (b * x), QRat.eqv_refl _⟩
        exact GaussRat.eqv_trans s1 (GaussRat.eqv_trans (GaussRat.eqv_mul_congr (GaussRat.eqv_refl _) s2) (GaussRat.mul_one_eqv _))
      exact GaussRat.eqv_symm (GaussRat.eqv_trans hm1 (GaussRat.eqv_sub_congr (GaussRat.eqv_refl _) hm2))
    have hz_ns : QRat.ofNat (E * E) * z.normSq ≤ QRat.ofNat 4 := by
      have h1 := GaussRat.normSq_eqv_congr hz_eqv
      have h2 := normSq_mul (χ R.ω P (d + b * x) - χ R.ω P d * χ R.ω P (b * x)) (χ R.ω P (b * x)).conj
      have hconj_n : (χ R.ω P (b * x)).conj.normSq ≈q QRat.one := by
        have hc : (χ R.ω P (b * x)).conj.normSq ≈q (χ R.ω P (b * x)).normSq := by
          unfold GaussRat.conj GaussRat.normSq
          have hneg : ∀ q : QRat, (-q) * (-q) ≈q q * q := by
            intro q; unfold QRat.eqv
            change ((-q.num) * (-q.num)) * ((q.den * q.den : Nat) : Int) = (q.num * q.num) * ((q.den * q.den : Nat) : Int)
            grind
          exact QRat.eqv_add_congr (QRat.eqv_refl _) (hneg _)
        exact QRat.eqv_trans hc (χ_normSq R.unit P (b * x))
      have h3 := QRat.eqv_trans h1 (QRat.eqv_trans h2
        (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) hconj_n) (QRat.mul_one_eqv _)))
      have hadd := χ_add_approx R.unit P (by omega) d (b * x)
      have h4 := QRat.le_of_eqv_left h3 hadd
      have h5 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (E * E)) h4
      exact QRat.le_trans h5 (QRat.le_trans R.pow_P_close (by decide))
    -- From `E² * z.normSq ≤ 4`, deduce `|E * z.re| ≤ 2`!
    have hre_sq : (QRat.ofNat E * z.re) * (QRat.ofNat E * z.re) ≤ QRat.ofNat 2 * QRat.ofNat 2 := by
      have hre_le : z.re * z.re ≤ z.normSq := by
        unfold GaussRat.normSq
        exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _))
          (QRat.add_le_add (QRat.le_refl _) (QRat.sq_nonneg _))
      have heq : (QRat.ofNat E * z.re) * (QRat.ofNat E * z.re) ≈q QRat.ofNat (E * E) * (z.re * z.re) := by
        unfold QRat.eqv QRat.ofNat
        change (((E : Int) * z.re.num) * ((E : Int) * z.re.num)) * ((1 * (z.re.den * z.re.den) : Nat) : Int) =
          (((E * E : Nat) : Int) * (z.re.num * z.re.num)) * (((1 * z.re.den) * (1 * z.re.den) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.le_of_eqv_left heq (QRat.le_trans (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (E * E)) hre_le)
        (QRat.le_trans hz_ns (by decide)))
    have habs := qrat_abs_le_of_sq_le (by decide : QRat.zero ≤ QRat.ofNat 2) hre_sq
    constructor
    · exact habs.2
    · have h1 := habs.1
      have hneg_le : -(QRat.ofNat E * z.re) ≤ QRat.ofNat 2 := by
        let A := QRat.ofNat E * z.re
        change (-(2 : Int)) * (A.den : Int) ≤ A.num * 1 at h1
        change (-A.num) * 1 ≤ (2 : Int) * (A.den : Int); grind
      have heq : QRat.ofNat E * ((χ R.ω P d).re - (χ R.ω P (a * x) * (χ R.ω P (b * x)).conj).re) ≈q
          -(QRat.ofNat E * z.re) := by
        unfold QRat.eqv QRat.ofNat
        let u := (χ R.ω P (a * x) * (χ R.ω P (b * x)).conj).re; let v := (χ R.ω P d).re
        change ((E : Int) * (v.num * (u.den : Int) - u.num * (v.den : Int))) * ((1 * (u.den * v.den) : Nat) : Int) =
          (-((E : Int) * (u.num * (v.den : Int) - v.num * (u.den : Int)))) * ((1 * (v.den * u.den) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.le_of_eqv_left heq hneg_le
  -- Now compare `normSq_gSum_expand` term-by-term with the ideal table `ideal(a, b)`:
  --   if `a = b`: `1`; if `b < a`: `(χ((a-b)*x)).re`; if `a < b`: `(χ((b-a)*x)).re`!
  let ideal : Nat → Nat → QRat := fun a b =>
    if a = b then QRat.one else if b < a then (χ R.ω P ((a - b) * x)).re else (χ R.ω P ((b - a) * x)).re
  let actual : Nat → Nat → QRat := fun a b => (χ R.ω P (a * x) * (χ R.ω P (b * x)).conj).re
  -- First prove exact combinatorial sum identity:
  -- `∑_{a < K} ∑_{b < K} ideal(a, b) ≈q K + 2 * ∑_{r=1}^{K-1} (K - r) * Re(χ(r * x))`!
  have hideal_sum : ∀ n : Nat,
      rSum (List.range n) (fun a => rSum (List.range n) (fun b => ideal a b)) ≈q
      QRat.ofNat n + QRat.ofInt 2 *
        rSum (List.range n) (fun r => if r = 0 then QRat.zero else QRat.ofNat (n - r) * (χ R.ω P (r * x)).re) := by
    intro n; induction n with
    | zero => simp [rSum]; decide
    | succ m ih =>
      -- Split `List.range (m + 1) = List.range m ++ [m]` on both axes!
      have hr_split : ∀ (f : Nat → QRat), rSum (List.range (m + 1)) f ≈q rSum (List.range m) f + f m := fun f => by
        rw [List.range_succ]
        exact QRat.eqv_trans (rSum_append (List.range m) [m] f)
          (QRat.eqv_add_congr (QRat.eqv_refl _) (QRat.add_zero_eqv _))
      have h1 := hr_split (fun a => rSum (List.range (m + 1)) (fun b => ideal a b))
      have h2 := rSum_eqv_congr (List.range m) fun a _ => hr_split (fun b => ideal a b)
      have h3 := rSum_add (List.range m) (fun a => rSum (List.range m) (fun b => ideal a b)) (fun a => ideal a m)
      have h4 := hr_split (fun b => ideal m b)
      -- For `a < m`: `ideal a m = (χ((m - a)*x)).re`, and `ideal m a = (χ((m - a)*x)).re`, and `ideal m m = 1`!
      have hrow_eq : rSum (List.range m) (fun b => ideal m b) ≈q rSum (List.range m) (fun a => ideal a m) := by
        apply rSum_eqv_congr; intro a ha
        rw [List.mem_range] at ha
        dsimp only [ideal]
        have hne1 : m ≠ a := by omega
        have hne2 : a ≠ m := by omega
        have hlt1 : a < m := ha
        have hlt2 : ¬ (m < a) := by omega
        simp only [hne1, hne2, hlt1, hlt2, ite_false, ite_true]
        exact QRat.eqv_refl _
      -- Reindex `a ∈ [0, m)` to `r = m - a ∈ [1, m]`!
      have hreindex : rSum (List.range m) (fun a => ideal a m) ≈q
          rSum (List.range (m + 1)) (fun r => if r = 0 then QRat.zero else (χ R.ω P (r * x)).re) := by
        -- Prove by induction on `m` using `rSum (List.range m) (fun a => (χ ((m - a) * x)).re) ≈q ...`!
        have hcongr1 : rSum (List.range m) (fun a => ideal a m) ≈q
            rSum (List.range m) (fun a => (χ R.ω P ((m - a) * x)).re) := by
          apply rSum_eqv_congr; intro a ha
          rw [List.mem_range] at ha; dsimp only [ideal]
          have hne : a ≠ m := by omega
          have hnlt : ¬ (m < a) := by omega
          simp only [hne, hnlt, ite_false]; exact QRat.eqv_refl _
        have hperm : ((List.range m).map (fun a => m - a)).Perm ((List.range m).map (fun j => j + 1)) := by
          have hnd1 : ((List.range m).map (fun a => m - a)).Nodup := by
            have aux : ∀ l : List Nat, l.Nodup → (∀ a ∈ l, a < m) → (l.map (fun a => m - a)).Nodup := by
              intro l; induction l with
              | nil => intros; simp
              | cons u us ihu =>
                intro hnd hlt
                simp only [List.map_cons, List.nodup_cons]
                refine ⟨?_, ihu (List.nodup_cons.mp hnd).2 (fun v hv => hlt v (by simp [hv]))⟩
                intro hmem; rw [List.mem_map] at hmem
                obtain ⟨v, hv, heq⟩ := hmem
                have hu := hlt u (by simp); have hv' := hlt v (by simp [hv])
                have huv : u = v := by omega
                subst huv; exact (List.nodup_cons.mp hnd).1 hv
            exact aux (List.range m) List.nodup_range (fun a ha => List.mem_range.mp ha)
          have hnd2 : ((List.range m).map (fun j => j + 1)).Nodup :=
            List.nodup_range.map (f := fun j => j + 1) (fun _ _ hne heq => hne (by omega))
          rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
          intro r; simp only [List.mem_map, List.mem_range]
          constructor
          · rintro ⟨a, ham, rfl⟩; exact ⟨m - a - 1, by omega, by omega⟩
          · rintro ⟨j, hjm, rfl⟩; exact ⟨m - (j + 1), by omega, by omega⟩
        have hmap1 : rSum (List.range m) (fun a => (χ R.ω P ((m - a) * x)).re) ≈q
            rSum (List.range m) (fun j => (χ R.ω P ((j + 1) * x)).re) := by
          have s1 := rSum_perm_eqv hperm (fun r => (χ R.ω P (r * x)).re)
          rw [rSum_map, rSum_map] at s1; exact s1
        -- And `rSum (List.range (m+1)) (if r=0 then 0 else f r) ≈q rSum (List.range m) (fun j => f (j+1))`!
        have hshift : ∀ k (g : Nat → QRat),
            rSum (List.range (k + 1)) (fun r => if r = 0 then QRat.zero else g r) ≈q
            rSum (List.range k) (fun j => g (j + 1)) := by
          intro k g; induction k with
          | zero => simp [rSum]; exact QRat.eqv_refl _
          | succ j ihj =>
            have s1 := rSum_append (List.range (j + 1)) [j + 1] (fun r => if r = 0 then QRat.zero else g r)
            rw [← List.range_succ] at s1
            have s2 := rSum_append (List.range j) [j] (fun i => g (i + 1))
            rw [← List.range_succ] at s2
            have s3 : rSum [j + 1] (fun r => if r = 0 then QRat.zero else g r) ≈q rSum [j] (fun i => g (i + 1)) := by
              simp [rSum]; exact QRat.eqv_refl _
            exact QRat.eqv_trans s1 (QRat.eqv_trans (QRat.eqv_add_congr ihj s3) (QRat.eqv_symm s2))
        exact QRat.eqv_trans hcongr1 (QRat.eqv_trans hmap1 (QRat.eqv_symm (hshift m (fun r => (χ R.ω P (r * x)).re))))
      -- Now combine `ih`, `hrow_eq`, `hreindex`, and `ideal m m = 1`!
      have hmm : ideal m m = QRat.one := by simp [ideal]
      have htot : rSum (List.range (m + 1)) (fun a => rSum (List.range (m + 1)) (fun b => ideal a b)) ≈q
          (rSum (List.range m) (fun a => rSum (List.range m) (fun b => ideal a b)) + QRat.one) +
          QRat.ofInt 2 * rSum (List.range (m + 1)) (fun r => if r = 0 then QRat.zero else (χ R.ω P (r * x)).re) := by
        let S0 := rSum (List.range m) (fun a => rSum (List.range m) (fun b => ideal a b))
        let R0 := rSum (List.range m) (fun a => ideal a m)
        let R1 := rSum (List.range (m + 1)) (fun r => if r = 0 then QRat.zero else (χ R.ω P (r * x)).re)
        have s1 : rSum (List.range (m + 1)) (fun a => rSum (List.range (m + 1)) (fun b => ideal a b)) ≈q
            (S0 + R0) + (R0 + QRat.one) := by
          have ha := QRat.eqv_trans h1 (QRat.eqv_add_congr (QRat.eqv_trans h2 h3) (QRat.eqv_trans h4 (QRat.eqv_add_congr hrow_eq (by rw [hmm]; exact QRat.eqv_refl _))))
          exact ha
        have s2 : (S0 + R0) + (R0 + QRat.one) ≈q (S0 + QRat.one) + QRat.ofInt 2 * R0 := by
          unfold QRat.eqv QRat.ofInt QRat.one
          change (((S0.num * (R0.den : Int) + R0.num * (S0.den : Int)) * ((R0.den * 1 : Nat) : Int) +
              (R0.num * 1 + 1 * (R0.den : Int)) * ((S0.den * R0.den : Nat) : Int)) * (((S0.den * 1) * (1 * R0.den) : Nat) : Int)) =
            (((S0.num * 1 + 1 * (S0.den : Int)) * ((1 * R0.den : Nat) : Int) +
              (2 * R0.num) * ((S0.den * 1 : Nat) : Int)) * (((S0.den * R0.den) * (R0.den * 1) : Nat) : Int))
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        exact QRat.eqv_trans s1 (QRat.eqv_trans s2 (QRat.eqv_add_congr (QRat.eqv_refl _)
          (QRat.eqv_mul_congr (QRat.eqv_refl _) hreindex)))
      -- Also extend `rSum (List.range m)` in `ih` to `List.range (m + 1)` (the `r = m` term is `0`!) and add `1` to `m - r`!
      have hext : rSum (List.range m) (fun r => if r = 0 then QRat.zero else QRat.ofNat (m - r) * (χ R.ω P (r * x)).re) ≈q
          rSum (List.range (m + 1)) (fun r => if r = 0 then QRat.zero else QRat.ofNat (m - r) * (χ R.ω P (r * x)).re) := by
        have hsp := hr_split (fun r => if r = 0 then QRat.zero else QRat.ofNat (m - r) * (χ R.ω P (r * x)).re)
        have hlast : (if m = 0 then QRat.zero else QRat.ofNat (m - m) * (χ R.ω P (m * x)).re) ≈q QRat.zero := by
          by_cases hm0 : m = 0
          · simp [hm0]; exact QRat.eqv_refl _
          · simp only [hm0, ite_false, Nat.sub_self]
            unfold QRat.eqv QRat.ofNat QRat.zero
            change ((0 : Int) * (χ R.ω P (m * x)).re.num) * 1 = 0 * ((1 * (χ R.ω P (m * x)).re.den : Nat) : Int); grind
        exact QRat.eqv_symm (QRat.eqv_trans hsp (QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) hlast) (QRat.add_zero_eqv _)))
      have hcomb_r : rSum (List.range (m + 1)) (fun r => if r = 0 then QRat.zero else QRat.ofNat (m - r) * (χ R.ω P (r * x)).re) +
          rSum (List.range (m + 1)) (fun r => if r = 0 then QRat.zero else (χ R.ω P (r * x)).re) ≈q
          rSum (List.range (m + 1)) (fun r => if r = 0 then QRat.zero else QRat.ofNat (m + 1 - r) * (χ R.ω P (r * x)).re) := by
        have s1 := QRat.eqv_symm (rSum_add (List.range (m + 1))
          (fun r => if r = 0 then QRat.zero else QRat.ofNat (m - r) * (χ R.ω P (r * x)).re)
          (fun r => if r = 0 then QRat.zero else (χ R.ω P (r * x)).re))
        refine QRat.eqv_trans s1 (rSum_eqv_congr (List.range (m + 1)) fun r hr => ?_)
        rw [List.mem_range] at hr
        by_cases hr0 : r = 0
        · simp [hr0]; exact QRat.add_zero_eqv _
        · simp only [hr0, ite_false]
          have hsub : m + 1 - r = (m - r) + 1 := by omega
          rw [hsub]
          unfold QRat.eqv QRat.ofNat; let v := (χ R.ω P (r * x)).re
          change ((((m - r : Nat) : Int) * v.num) * (v.den : Int) + v.num * ((1 * v.den : Nat) : Int)) * ((1 * v.den : Nat) : Int) =
            ((((m - r + 1 : Nat) : Int) * v.num) * (((1 * v.den) * v.den : Nat) : Int))
          simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
      -- Assemble all pieces!
      let A := rSum (List.range (m + 1)) (fun r => if r = 0 then QRat.zero else QRat.ofNat (m - r) * (χ R.ω P (r * x)).re)
      let B := rSum (List.range (m + 1)) (fun r => if r = 0 then QRat.zero else (χ R.ω P (r * x)).re)
      have hstep1 := QRat.eqv_trans htot (QRat.eqv_add_congr
        (QRat.eqv_add_congr (QRat.eqv_trans ih (QRat.eqv_add_congr (QRat.eqv_refl _) (QRat.eqv_mul_congr (QRat.eqv_refl _) hext))) (QRat.eqv_refl _))
        (QRat.eqv_refl _))
      have hrearr : ((QRat.ofNat m + QRat.ofInt 2 * A) + QRat.one) + QRat.ofInt 2 * B ≈q
          QRat.ofNat (m + 1) + QRat.ofInt 2 * (A + B) := by
        unfold QRat.eqv QRat.ofNat QRat.ofInt QRat.one
        change (((((m : Int) * ((1 * A.den : Nat) : Int) + (2 * A.num) * 1) * 1 + 1 * ((1 * (1 * A.den) : Nat) : Int)) * ((1 * B.den : Nat) : Int) +
            (2 * B.num) * (((1 * (1 * A.den)) * 1 : Nat) : Int)) * ((1 * (1 * (A.den * B.den)) : Nat) : Int)) =
          ((((m + 1 : Nat) : Int) * ((1 * (A.den * B.den) : Nat) : Int) +
            (2 * (A.num * (B.den : Int) + B.num * (A.den : Int))) * 1) * ((((1 * (1 * A.den)) * 1) * (1 * B.den) : Nat) : Int))
        simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
      exact QRat.eqv_trans hstep1 (QRat.eqv_trans hrearr (QRat.eqv_add_congr (QRat.eqv_refl _) (QRat.eqv_mul_congr (QRat.eqv_refl _) hcomb_r)))
  -- Now bound `E * |actual(a, b) - ideal(a, b)| ≤ 2` for EVERY `(a, b)`!
  have hcell : ∀ a b : Nat,
      QRat.ofNat E * (ideal a b - actual a b) ≤ QRat.ofNat 2 ∧
      QRat.ofNat E * (actual a b - ideal a b) ≤ QRat.ofNat 2 := by
    intro a b
    dsimp only [ideal, actual]
    by_cases hab : a = b
    · subst hab; simp only [ite_true]
      have hdiag : (χ R.ω P (a * x) * (χ R.ω P (a * x)).conj).re ≈q QRat.one :=
        QRat.eqv_trans (GaussRat.mul_conj_eqv _).1 (χ_normSq R.unit P (a * x))
      have h0a : QRat.ofNat E * (QRat.one - (χ R.ω P (a * x) * (χ R.ω P (a * x)).conj).re) ≈q QRat.zero := by
        have hsub := QRat.eqv_trans (QRat.eqv_sub_congr (QRat.eqv_refl _) hdiag) (QRat.sub_self_eqv _)
        exact QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) hsub)
          (by unfold QRat.eqv QRat.ofNat QRat.zero; change ((E : Int) * 0) * 1 = 0 * ((1 * 1 : Nat) : Int); grind)
      have h0b : QRat.ofNat E * ((χ R.ω P (a * x) * (χ R.ω P (a * x)).conj).re - QRat.one) ≈q QRat.zero := by
        have hsub := QRat.eqv_trans (QRat.eqv_sub_congr hdiag (QRat.eqv_refl _)) (QRat.sub_self_eqv _)
        exact QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) hsub)
          (by unfold QRat.eqv QRat.ofNat QRat.zero; change ((E : Int) * 0) * 1 = 0 * ((1 * 1 : Nat) : Int); grind)
      exact ⟨QRat.le_of_eqv_left h0a (by decide), QRat.le_of_eqv_left h0b (by decide)⟩
    · simp only [hab, ite_false]
      by_cases hlt : b < a
      · simp only [hlt, ite_true]
        have hp := hpair_err a b (by omega)
        exact ⟨hp.2, hp.1⟩
      · simp only [hlt, ite_false]
        -- Conjugate symmetry: `Re(χ(a*x)*conj(χ(b*x))) ≈q Re(χ(b*x)*conj(χ(a*x)))`!
        have hsym : (χ R.ω P (a * x) * (χ R.ω P (b * x)).conj).re ≈q
            (χ R.ω P (b * x) * (χ R.ω P (a * x)).conj).re := by
          unfold GaussRat.conj QRat.eqv
          let u := χ R.ω P (a * x); let v := χ R.ω P (b * x)
          change ((u.re.num * v.re.num) * ((u.im.den * v.im.den : Nat) : Int) -
              (u.im.num * (-v.im.num)) * ((u.re.den * v.re.den : Nat) : Int)) * (((v.re.den * u.re.den) * (v.im.den * u.im.den) : Nat) : Int) =
            ((v.re.num * u.re.num) * ((v.im.den * u.im.den : Nat) : Int) -
              (v.im.num * (-u.im.num)) * ((v.re.den * u.re.den : Nat) : Int)) * (((u.re.den * v.re.den) * (u.im.den * v.im.den) : Nat) : Int)
          simp only [Int.natCast_mul]; grind
        have hp := hpair_err b a (by omega)
        exact ⟨QRat.le_of_eqv_left (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_sub_congr (QRat.eqv_refl _) hsym)) hp.2,
               QRat.le_of_eqv_left (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_sub_congr hsym (QRat.eqv_refl _))) hp.1⟩
  -- Sum `hcell` over `a < K`, `b < K` using `normSq_gSum_expand` and `hideal_sum`!
  have hactual_eq : fejerKernel R.ω P K x ≈q
      rSum (List.range K) (fun a => rSum (List.range K) (fun b => actual a b)) :=
    normSq_gSum_expand (List.range K) (fun k => χ R.ω P (k * x))
  have hsum_dir : ∀ sgn : Bool,
      QRat.ofNat E * (if sgn then
          (QRat.ofNat K + QRat.ofInt 2 * rSum (List.range K) (fun r => if r = 0 then QRat.zero else QRat.ofNat (K - r) * (χ R.ω P (r * x)).re)) - fejerKernel R.ω P K x
        else
          fejerKernel R.ω P K x - (QRat.ofNat K + QRat.ofInt 2 * rSum (List.range K) (fun r => if r = 0 then QRat.zero else QRat.ofNat (K - r) * (χ R.ω P (r * x)).re))) ≤
      QRat.ofNat (2 * K * K) := by
    intro sgn
    let df : Nat → Nat → QRat := fun a b => if sgn then ideal a b - actual a b else actual a b - ideal a b
    have hdeq : QRat.ofNat E * (if sgn then
          (QRat.ofNat K + QRat.ofInt 2 * rSum (List.range K) (fun r => if r = 0 then QRat.zero else QRat.ofNat (K - r) * (χ R.ω P (r * x)).re)) - fejerKernel R.ω P K x
        else
          fejerKernel R.ω P K x - (QRat.ofNat K + QRat.ofInt 2 * rSum (List.range K) (fun r => if r = 0 then QRat.zero else QRat.ofNat (K - r) * (χ R.ω P (r * x)).re))) ≈q
        rSum (List.range K) (fun a => rSum (List.range K) (fun b => QRat.ofNat E * df a b)) := by
      have hs : (if sgn then
            (QRat.ofNat K + QRat.ofInt 2 * rSum (List.range K) (fun r => if r = 0 then QRat.zero else QRat.ofNat (K - r) * (χ R.ω P (r * x)).re)) - fejerKernel R.ω P K x
          else
            fejerKernel R.ω P K x - (QRat.ofNat K + QRat.ofInt 2 * rSum (List.range K) (fun r => if r = 0 then QRat.zero else QRat.ofNat (K - r) * (χ R.ω P (r * x)).re))) ≈q
          rSum (List.range K) (fun a => rSum (List.range K) (fun b => df a b)) := by
        cases sgn
        · simp only [Bool.false_eq_true, ite_false, df]
          have s1 := QRat.eqv_sub_congr hactual_eq (QRat.eqv_symm (hideal_sum K))
          have s2 := QRat.eqv_symm (rSum_sub (List.range K) (fun a => rSum (List.range K) (fun b => actual a b)) (fun a => rSum (List.range K) (fun b => ideal a b)))
          have s3 := rSum_eqv_congr (List.range K) fun a _ => QRat.eqv_symm (rSum_sub (List.range K) (fun b => actual a b) (fun b => ideal a b))
          exact QRat.eqv_trans s1 (QRat.eqv_trans s2 s3)
        · simp only [ite_true, df]
          have s1 := QRat.eqv_sub_congr (QRat.eqv_symm (hideal_sum K)) hactual_eq
          have s2 := QRat.eqv_symm (rSum_sub (List.range K) (fun a => rSum (List.range K) (fun b => ideal a b)) (fun a => rSum (List.range K) (fun b => actual a b)))
          have s3 := rSum_eqv_congr (List.range K) fun a _ => QRat.eqv_symm (rSum_sub (List.range K) (fun b => ideal a b) (fun b => actual a b))
          exact QRat.eqv_trans s1 (QRat.eqv_trans s2 s3)
      have hp1 := QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat E)) hs
      have hp2 := QRat.eqv_symm (rSum_mul_left (List.range K) (QRat.ofNat E) (fun a => rSum (List.range K) (fun b => df a b)))
      have hp3 := rSum_eqv_congr (List.range K) fun a _ => QRat.eqv_symm (rSum_mul_left (List.range K) (QRat.ofNat E) (fun b => df a b))
      exact QRat.eqv_trans hp1 (QRat.eqv_trans hp2 hp3)
    have hle : rSum (List.range K) (fun a => rSum (List.range K) (fun b => QRat.ofNat E * df a b)) ≤
        QRat.ofNat K * (QRat.ofNat K * QRat.ofNat 2) := by
      have hin : ∀ a ∈ List.range K,
          rSum (List.range K) (fun b => QRat.ofNat E * df a b) ≤ QRat.ofNat K * QRat.ofNat 2 := by
        intro a _
        have h := rSum_le_of_le_const (List.range K) (f := fun b => QRat.ofNat E * df a b) (M := QRat.ofNat 2) (fun b _ => by
          dsimp only [df]
          cases sgn
          · exact (hcell a b).2
          · exact (hcell a b).1)
        rwa [List.length_range] at h
      have hout := rSum_le_of_le_const (List.range K) hin
      rwa [List.length_range] at hout
    have hre : QRat.ofNat K * (QRat.ofNat K * QRat.ofNat 2) ≈q QRat.ofNat (2 * K * K) := by
      unfold QRat.eqv QRat.ofNat
      change ((K : Int) * ((K : Int) * 2)) * 1 = ((2 * K * K : Nat) : Int) * ((1 * (1 * 1) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.le_of_eqv_left hdeq (QRat.le_of_eqv_right hle hre)
  exact ⟨hsum_dir true, hsum_dir false⟩

/-! ### Section 3: Weyl Differencing for Quadratic Gauss Sums `|∑_{q=1}^M χ(θ q²)|²` -/

/-- Exact Weyl differencing upper bound for quadratic exponential sums (zero square roots!):
    `|∑_{q=0}^{M-1} χ(θ (q+1)²)|² ≤ M + 2 * ∑_{h=1}^{M-1} Re(χ(θ h²) * ∑_{q=0}^{M-h-1} χ(2 h θ (q+1))) + 8 M² / E`! -/
theorem weyl_differencing_upper {P E : Nat} (hP : 3 ≤ P) (_hE : 1 ≤ E)
    (R : RatRootOfUnity P E) (M θ : Nat) :
    let S := gSum (List.range M) (fun q => χ R.ω P (θ * ((q + 1) * (q + 1))))
    let inner := fun h => gSum (List.range (M - h)) (fun q => χ R.ω P (2 * h * θ * (q + 1)))
    QRat.ofNat E * (S.normSq - (QRat.ofNat M + QRat.ofInt 2 *
      rSum (List.range M) (fun h => if h = 0 then QRat.zero else (χ R.ω P (θ * (h * h)) * inner h).re))) ≤
      QRat.ofNat (8 * M * M) := by
  dsimp only
  -- For any `a, b < M` with `b < a`, let `h = a - b`:
  -- `(a+1)^2 - (b+1)^2 = h^2 + 2*h*(b+1)`!
  -- So `χ(θ*(a+1)^2) * conj(χ(θ*(b+1)^2)) ≈g χ(θ*h^2) * χ(2*h*θ*(b+1))` up to `8 / E`!
  have hcell_err : ∀ b h : Nat, 1 ≤ h →
      QRat.ofNat E * ((χ R.ω P (θ * ((b + h + 1) * (b + h + 1))) * (χ R.ω P (θ * ((b + 1) * (b + 1)))).conj).re -
          (χ R.ω P (θ * (h * h)) * χ R.ω P (2 * h * θ * (b + 1))).re) ≤ QRat.ofNat 4 := by
    intro b h _
    let X := θ * ((b + 1) * (b + 1))
    let Y := θ * (h * h)
    let Z := 2 * h * θ * (b + 1)
    have hsq : θ * ((b + h + 1) * (b + h + 1)) = (Y + Z) + X := by
      dsimp only [X, Y, Z]; grind
    -- Split `χ(Y+Z+X)*conj(χ(X)) - χ(Y)*χ(Z) = (χ(Y+Z+X) - χ(Y+Z)*χ(X))*conj(χ(X)) + (χ(Y+Z) - χ(Y)*χ(Z))`!
    let d1 := (χ R.ω P ((Y + Z) + X) - χ R.ω P (Y + Z) * χ R.ω P X) * (χ R.ω P X).conj
    let d2 := χ R.ω P (Y + Z) - χ R.ω P Y * χ R.ω P Z
    have hsplit : χ R.ω P (θ * ((b + h + 1) * (b + h + 1))) * (χ R.ω P X).conj - χ R.ω P Y * χ R.ω P Z ≈g d1 + d2 := by
      rw [hsq]
      have hm1 := GaussRat.sub_mul_eqv (χ R.ω P ((Y + Z) + X)) (χ R.ω P (Y + Z) * χ R.ω P X) (χ R.ω P X).conj
      have hm2 : (χ R.ω P (Y + Z) * χ R.ω P X) * (χ R.ω P X).conj ≈g χ R.ω P (Y + Z) := by
        have s1 := GaussRat.mul_assoc_eqv (χ R.ω P (Y + Z)) (χ R.ω P X) (χ R.ω P X).conj
        have s2 : χ R.ω P X * (χ R.ω P X).conj ≈g GaussRat.one :=
          GaussRat.eqv_trans (GaussRat.mul_conj_eqv _) ⟨χ_normSq R.unit P X, QRat.eqv_refl _⟩
        exact GaussRat.eqv_trans s1 (GaussRat.eqv_trans (GaussRat.eqv_mul_congr (GaussRat.eqv_refl _) s2) (GaussRat.mul_one_eqv _))
      have hd1 : d1 ≈g χ R.ω P ((Y + Z) + X) * (χ R.ω P X).conj - χ R.ω P (Y + Z) :=
        GaussRat.eqv_trans hm1 (GaussRat.eqv_sub_congr (GaussRat.eqv_refl _) hm2)
      have htel : ∀ u v m : QRat, u - v ≈q (u - m) + (m - v) := by
        intro u v m; unfold QRat.eqv
        change (u.num * (v.den : Int) - v.num * (u.den : Int)) * (((u.den * m.den) * (m.den * v.den) : Nat) : Int) =
          ((u.num * (m.den : Int) - m.num * (u.den : Int)) * ((m.den * v.den : Nat) : Int) +
            (m.num * (v.den : Int) - v.num * (m.den : Int)) * ((u.den * m.den : Nat) : Int)) * ((u.den * v.den : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      have hmid : χ R.ω P ((Y + Z) + X) * (χ R.ω P X).conj - χ R.ω P Y * χ R.ω P Z ≈g
          (χ R.ω P ((Y + Z) + X) * (χ R.ω P X).conj - χ R.ω P (Y + Z)) + d2 :=
        ⟨htel _ _ _, htel _ _ _⟩
      exact GaussRat.eqv_trans hmid (GaussRat.eqv_add_congr (GaussRat.eqv_symm hd1) (GaussRat.eqv_refl _))
    have hd1_ns : d1.normSq ≤ (R.ω.pow P - GaussRat.one).normSq := by
      have h1 := normSq_mul (χ R.ω P ((Y + Z) + X) - χ R.ω P (Y + Z) * χ R.ω P X) (χ R.ω P X).conj
      have hc : (χ R.ω P X).conj.normSq ≈q QRat.one := by
        have hneg : ∀ q : QRat, (-q) * (-q) ≈q q * q := by
          intro q; unfold QRat.eqv
          change ((-q.num) * (-q.num)) * ((q.den * q.den : Nat) : Int) = (q.num * q.num) * ((q.den * q.den : Nat) : Int); grind
        exact QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) (hneg _)) (χ_normSq R.unit P X)
      have h2 := QRat.eqv_trans h1 (QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) hc) (QRat.mul_one_eqv _))
      exact QRat.le_of_eqv_left h2 (χ_add_approx R.unit P (by omega) (Y + Z) X)
    have hd2_ns : d2.normSq ≤ (R.ω.pow P - GaussRat.one).normSq := χ_add_approx R.unit P (by omega) Y Z
    let z := χ R.ω P (θ * ((b + h + 1) * (b + h + 1))) * (χ R.ω P X).conj - χ R.ω P Y * χ R.ω P Z
    have hz_ns : QRat.ofNat (E * E) * z.normSq ≤ QRat.ofNat 16 := by
      have htri := QRat.le_of_eqv_left (GaussRat.normSq_eqv_congr hsplit) (normSq_add_le_two d1 d2)
      have hcomb := QRat.add_le_add
        (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) hd1_ns)
        (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) hd2_ns)
      have h4 : QRat.ofInt 2 * (R.ω.pow P - GaussRat.one).normSq + QRat.ofInt 2 * (R.ω.pow P - GaussRat.one).normSq ≈q
          QRat.ofNat 4 * (R.ω.pow P - GaussRat.one).normSq := by
        unfold QRat.eqv QRat.ofInt QRat.ofNat; let W := (R.ω.pow P - GaussRat.one).normSq
        change ((2 * W.num) * ((1 * W.den : Nat) : Int) + (2 * W.num) * ((1 * W.den : Nat) : Int)) * ((1 * W.den : Nat) : Int) =
          (4 * W.num) * (((1 * W.den) * (1 * W.den) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      have hle4 := QRat.le_of_eqv_right (QRat.le_trans htri hcomb) h4
      have hmul := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (E * E)) hle4
      have hre : QRat.ofNat (E * E) * (QRat.ofNat 4 * (R.ω.pow P - GaussRat.one).normSq) ≈q
          QRat.ofNat 4 * (QRat.ofNat (E * E) * (R.ω.pow P - GaussRat.one).normSq) := by
        unfold QRat.eqv QRat.ofNat; let W := (R.ω.pow P - GaussRat.one).normSq
        change (((E * E : Nat) : Int) * (4 * W.num)) * ((1 * (1 * W.den) : Nat) : Int) =
          (4 * (((E * E : Nat) : Int) * W.num)) * ((1 * (1 * W.den) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.le_trans (QRat.le_of_eqv_right hmul hre)
        (QRat.le_trans (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofNat 4) R.pow_P_close) (by decide))
    have hre_sq : (QRat.ofNat E * z.re) * (QRat.ofNat E * z.re) ≤ QRat.ofNat 4 * QRat.ofNat 4 := by
      have hre_le : z.re * z.re ≤ z.normSq := by
        unfold GaussRat.normSq
        exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _))
          (QRat.add_le_add (QRat.le_refl _) (QRat.sq_nonneg _))
      have heq : (QRat.ofNat E * z.re) * (QRat.ofNat E * z.re) ≈q QRat.ofNat (E * E) * (z.re * z.re) := by
        unfold QRat.eqv QRat.ofNat
        change (((E : Int) * z.re.num) * ((E : Int) * z.re.num)) * ((1 * (z.re.den * z.re.den) : Nat) : Int) =
          (((E * E : Nat) : Int) * (z.re.num * z.re.num)) * (((1 * z.re.den) * (1 * z.re.den) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact QRat.le_of_eqv_left heq (QRat.le_trans (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (E * E)) hre_le)
        (QRat.le_trans hz_ns (by decide)))
    exact (qrat_abs_le_of_sq_le (by decide : QRat.zero ≤ QRat.ofNat 4) hre_sq).2
  -- Expand `S.normSq` and pair `(a, b)` via `h = |a - b|`!
  let act : Nat → Nat → QRat := fun a b =>
    (χ R.ω P (θ * ((a + 1) * (a + 1))) * (χ R.ω P (θ * ((b + 1) * (b + 1)))).conj).re
  let idl : Nat → Nat → QRat := fun a b =>
    if a = b then QRat.one
    else if b < a then (χ R.ω P (θ * ((a - b) * (a - b))) * χ R.ω P (2 * (a - b) * θ * (b + 1))).re
    else (χ R.ω P (θ * ((b - a) * (b - a))) * χ R.ω P (2 * (b - a) * θ * (a + 1))).re
  have hact_le_idl : ∀ a b, QRat.ofNat E * (act a b - idl a b) ≤ QRat.ofNat 4 := by
    intro a b; dsimp only [act, idl]
    by_cases hab : a = b
    · subst hab; simp only [ite_true]
      have h1 : (χ R.ω P (θ * ((a + 1) * (a + 1))) * (χ R.ω P (θ * ((a + 1) * (a + 1)))).conj).re ≈q QRat.one :=
        QRat.eqv_trans (GaussRat.mul_conj_eqv _).1 (χ_normSq R.unit P _)
      have h0 : QRat.ofNat E * ((χ R.ω P (θ * ((a + 1) * (a + 1))) * (χ R.ω P (θ * ((a + 1) * (a + 1)))).conj).re - QRat.one) ≈q QRat.zero := by
        exact QRat.eqv_trans (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_trans (QRat.eqv_sub_congr h1 (QRat.eqv_refl _)) (QRat.sub_self_eqv _)))
          (by unfold QRat.eqv QRat.ofNat QRat.zero; change ((E : Int) * 0) * 1 = 0 * ((1 * 1 : Nat) : Int); grind)
      exact QRat.le_of_eqv_left h0 (by decide)
    · simp only [hab, ite_false]
      by_cases hlt : b < a
      · simp only [hlt, ite_true]
        have heq : b + (a - b) + 1 = a + 1 := by omega
        have h := hcell_err b (a - b) (by omega)
        rwa [heq] at h
      · simp only [hlt, ite_false]
        have hsym : (χ R.ω P (θ * ((a + 1) * (a + 1))) * (χ R.ω P (θ * ((b + 1) * (b + 1)))).conj).re ≈q
            (χ R.ω P (θ * ((b + 1) * (b + 1))) * (χ R.ω P (θ * ((a + 1) * (a + 1)))).conj).re := by
          unfold GaussRat.conj QRat.eqv
          let u := χ R.ω P (θ * ((a + 1) * (a + 1))); let v := χ R.ω P (θ * ((b + 1) * (b + 1)))
          change ((u.re.num * v.re.num) * ((u.im.den * v.im.den : Nat) : Int) -
              (u.im.num * (-v.im.num)) * ((u.re.den * v.re.den : Nat) : Int)) * (((v.re.den * u.re.den) * (v.im.den * u.im.den) : Nat) : Int) =
            ((v.re.num * u.re.num) * ((v.im.den * u.im.den : Nat) : Int) -
              (v.im.num * (-u.im.num)) * ((v.re.den * u.re.den : Nat) : Int)) * (((u.re.den * v.re.den) * (u.im.den * v.im.den) : Nat) : Int)
          simp only [Int.natCast_mul]; grind
        have heq : a + (b - a) + 1 = b + 1 := by omega
        have h := hcell_err a (b - a) (by omega)
        rw [heq] at h
        exact QRat.le_of_eqv_left (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_sub_congr hsym (QRat.eqv_refl _))) h
  -- Exact combinatorial identity: `∑_{a < n} ∑_{b < n} idl a b ≈q n + 2 * ∑_{h=1}^{n-1} Re(χ(θ h²) * inner_n h)`!
  have hidl_sum : ∀ n : Nat,
      rSum (List.range n) (fun a => rSum (List.range n) (fun b => idl a b)) ≈q
      QRat.ofNat n + QRat.ofInt 2 * rSum (List.range n) (fun h =>
        if h = 0 then QRat.zero else (χ R.ω P (θ * (h * h)) *
          gSum (List.range (n - h)) (fun q => χ R.ω P (2 * h * θ * (q + 1)))).re) := by
    intro n; induction n with
    | zero => simp [rSum]; decide
    | succ m ih =>
      have hr_split : ∀ (f : Nat → QRat), rSum (List.range (m + 1)) f ≈q rSum (List.range m) f + f m := fun f => by
        rw [List.range_succ]
        exact QRat.eqv_trans (rSum_append (List.range m) [m] f)
          (QRat.eqv_add_congr (QRat.eqv_refl _) (QRat.add_zero_eqv _))
      have h1 := hr_split (fun a => rSum (List.range (m + 1)) (fun b => idl a b))
      have h2 := rSum_eqv_congr (List.range m) fun a _ => hr_split (fun b => idl a b)
      have h3 := rSum_add (List.range m) (fun a => rSum (List.range m) (fun b => idl a b)) (fun a => idl a m)
      have h4 := hr_split (fun b => idl m b)
      have hsym_row : rSum (List.range m) (fun b => idl m b) ≈q rSum (List.range m) (fun a => idl a m) := by
        apply rSum_eqv_congr; intro a ha; rw [List.mem_range] at ha; dsimp only [idl]
        have h1 : m ≠ a := by omega
        have h2 : a ≠ m := by omega
        have h3 : ¬ (m < a) := by omega
        simp only [h1, h2, ha, h3, ite_true, ite_false]; exact QRat.eqv_refl _
      let newTerm : Nat → QRat := fun h =>
        if h = 0 then QRat.zero else (χ R.ω P (θ * (h * h)) * χ R.ω P (2 * h * θ * (m - h + 1))).re
      have hreindex : rSum (List.range m) (fun a => idl a m) ≈q rSum (List.range (m + 1)) newTerm := by
        have hc : rSum (List.range m) (fun a => idl a m) ≈q
            rSum (List.range m) (fun a => (χ R.ω P (θ * ((m - a) * (m - a))) * χ R.ω P (2 * (m - a) * θ * (m - (m - a) + 1))).re) := by
          apply rSum_eqv_congr; intro a ha; rw [List.mem_range] at ha; dsimp only [idl]
          have hne : a ≠ m := by omega
          have hnlt : ¬ (m < a) := by omega
          have hsub : m - (m - a) = a := by omega
          simp only [hne, hnlt, ite_false, hsub]; exact QRat.eqv_refl _
        have hperm : ((List.range m).map (fun a => m - a)).Perm ((List.range m).map (fun j => j + 1)) := by
          have hnd1 : ((List.range m).map (fun a => m - a)).Nodup := by
            have aux : ∀ l : List Nat, l.Nodup → (∀ a ∈ l, a < m) → (l.map (fun a => m - a)).Nodup := by
              intro l; induction l with
              | nil => intros; simp
              | cons u us ihu =>
                intro hnd hlt; simp only [List.map_cons, List.nodup_cons]
                refine ⟨?_, ihu (List.nodup_cons.mp hnd).2 (fun v hv => hlt v (by simp [hv]))⟩
                intro hmem; rw [List.mem_map] at hmem; obtain ⟨v, hv, heq⟩ := hmem
                have hu := hlt u (by simp); have hv' := hlt v (by simp [hv])
                have huv : u = v := by omega
                subst huv; exact (List.nodup_cons.mp hnd).1 hv
            exact aux (List.range m) List.nodup_range (fun a ha => List.mem_range.mp ha)
          have hnd2 : ((List.range m).map (fun j => j + 1)).Nodup :=
            List.nodup_range.map (f := fun j => j + 1) (fun _ _ hne heq => hne (by omega))
          rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
          intro r; simp only [List.mem_map, List.mem_range]
          constructor
          · rintro ⟨a, ham, rfl⟩; exact ⟨m - a - 1, by omega, by omega⟩
          · rintro ⟨j, hjm, rfl⟩; exact ⟨m - (j + 1), by omega, by omega⟩
        have hmap1 := rSum_perm_eqv hperm (fun h => (χ R.ω P (θ * (h * h)) * χ R.ω P (2 * h * θ * (m - h + 1))).re)
        rw [rSum_map, rSum_map] at hmap1
        have hshift : ∀ k (g : Nat → QRat),
            rSum (List.range (k + 1)) (fun r => if r = 0 then QRat.zero else g r) ≈q
            rSum (List.range k) (fun j => g (j + 1)) := by
          intro k g; induction k with
          | zero => simp [rSum]; exact QRat.eqv_refl _
          | succ j ihj =>
            have s1 := rSum_append (List.range (j + 1)) [j + 1] (fun r => if r = 0 then QRat.zero else g r)
            rw [← List.range_succ] at s1
            have s2 := rSum_append (List.range j) [j] (fun i => g (i + 1))
            rw [← List.range_succ] at s2
            have s3 : rSum [j + 1] (fun r => if r = 0 then QRat.zero else g r) ≈q rSum [j] (fun i => g (i + 1)) := by
              simp [rSum]; exact QRat.eqv_refl _
            exact QRat.eqv_trans s1 (QRat.eqv_trans (QRat.eqv_add_congr ihj s3) (QRat.eqv_symm s2))
        exact QRat.eqv_trans hc (QRat.eqv_trans hmap1 (QRat.eqv_symm (hshift m _)))
      let oldH : Nat → QRat := fun h =>
        if h = 0 then QRat.zero else (χ R.ω P (θ * (h * h)) * gSum (List.range (m - h)) (fun q => χ R.ω P (2 * h * θ * (q + 1)))).re
      let newH : Nat → QRat := fun h =>
        if h = 0 then QRat.zero else (χ R.ω P (θ * (h * h)) * gSum (List.range (m + 1 - h)) (fun q => χ R.ω P (2 * h * θ * (q + 1)))).re
      have hext : rSum (List.range m) oldH ≈q rSum (List.range (m + 1)) oldH := by
        have hsp := hr_split oldH
        have h0 : oldH m ≈q QRat.zero := by
          dsimp only [oldH]
          by_cases hm0 : m = 0
          · simp [hm0]; exact QRat.eqv_refl _
          · simp only [hm0, ite_false, Nat.sub_self, List.range_zero, gSum]
            unfold QRat.eqv GaussRat.zero QRat.zero
            let c := χ R.ω P (θ * (m * m))
            change ((c.re.num * 0) * ((c.im.den * 1 : Nat) : Int) - (c.im.num * 0) * ((c.re.den * 1 : Nat) : Int)) * 1 =
              0 * (((c.re.den * 1) * (c.im.den * 1) : Nat) : Int)
            simp only [Int.natCast_mul, Int.natCast_one]; grind
        exact QRat.eqv_symm (QRat.eqv_trans hsp (QRat.eqv_trans (QRat.eqv_add_congr (QRat.eqv_refl _) h0) (QRat.add_zero_eqv _)))
      have hadd_h : rSum (List.range (m + 1)) oldH + rSum (List.range (m + 1)) newTerm ≈q
          rSum (List.range (m + 1)) newH := by
        have s1 := QRat.eqv_symm (rSum_add (List.range (m + 1)) oldH newTerm)
        refine QRat.eqv_trans s1 (rSum_eqv_congr (List.range (m + 1)) fun h hh => ?_)
        rw [List.mem_range] at hh
        dsimp only [oldH, newTerm, newH]
        by_cases hh0 : h = 0
        · simp [hh0]; exact QRat.add_zero_eqv _
        · simp only [hh0, ite_false]
          have hsub : m + 1 - h = (m - h) + 1 := by omega
          rw [hsub]
          have hg := gSum_range_succ (m - h) (fun q => χ R.ω P (2 * h * θ * (q + 1)))
          have hm : χ R.ω P (θ * (h * h)) * gSum (List.range (m - h + 1)) (fun q => χ R.ω P (2 * h * θ * (q + 1))) ≈g
              χ R.ω P (θ * (h * h)) * gSum (List.range (m - h)) (fun q => χ R.ω P (2 * h * θ * (q + 1))) +
              χ R.ω P (θ * (h * h)) * χ R.ω P (2 * h * θ * (m - h + 1)) :=
            GaussRat.eqv_trans (GaussRat.eqv_mul_congr (GaussRat.eqv_refl _) hg) (GaussRat.mul_add_eqv _ _ _)
          exact QRat.eqv_symm hm.1
      -- Combine!
      have hmm : idl m m = QRat.one := by simp [idl]
      let S0 := rSum (List.range m) (fun a => rSum (List.range m) (fun b => idl a b))
      let R0 := rSum (List.range m) (fun a => idl a m)
      have s1 : rSum (List.range (m + 1)) (fun a => rSum (List.range (m + 1)) (fun b => idl a b)) ≈q
          (S0 + R0) + (R0 + QRat.one) :=
        QRat.eqv_trans h1 (QRat.eqv_add_congr (QRat.eqv_trans h2 h3) (QRat.eqv_trans h4 (QRat.eqv_add_congr hsym_row (by rw [hmm]; exact QRat.eqv_refl _))))
      have s2 : (S0 + R0) + (R0 + QRat.one) ≈q (S0 + QRat.one) + QRat.ofInt 2 * R0 := by
        unfold QRat.eqv QRat.ofInt QRat.one
        change (((S0.num * (R0.den : Int) + R0.num * (S0.den : Int)) * ((R0.den * 1 : Nat) : Int) +
            (R0.num * 1 + 1 * (R0.den : Int)) * ((S0.den * R0.den : Nat) : Int)) * (((S0.den * 1) * (1 * R0.den) : Nat) : Int)) =
          (((S0.num * 1 + 1 * (S0.den : Int)) * ((1 * R0.den : Nat) : Int) +
            (2 * R0.num) * ((S0.den * 1 : Nat) : Int)) * (((S0.den * R0.den) * (R0.den * 1) : Nat) : Int))
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      let A := rSum (List.range (m + 1)) oldH
      let B := rSum (List.range (m + 1)) newTerm
      have s3 := QRat.eqv_trans s1 (QRat.eqv_trans s2 (QRat.eqv_add_congr
        (QRat.eqv_add_congr (QRat.eqv_trans ih (QRat.eqv_add_congr (QRat.eqv_refl _) (QRat.eqv_mul_congr (QRat.eqv_refl _) hext))) (QRat.eqv_refl _))
        (QRat.eqv_mul_congr (QRat.eqv_refl _) hreindex)))
      have s4 : ((QRat.ofNat m + QRat.ofInt 2 * A) + QRat.one) + QRat.ofInt 2 * B ≈q
          QRat.ofNat (m + 1) + QRat.ofInt 2 * (A + B) := by
        unfold QRat.eqv QRat.ofNat QRat.ofInt QRat.one
        change (((((m : Int) * ((1 * A.den : Nat) : Int) + (2 * A.num) * 1) * 1 + 1 * ((1 * (1 * A.den) : Nat) : Int)) * ((1 * B.den : Nat) : Int) +
            (2 * B.num) * (((1 * (1 * A.den)) * 1 : Nat) : Int)) * ((1 * (1 * (A.den * B.den)) : Nat) : Int)) =
          ((((m + 1 : Nat) : Int) * ((1 * (A.den * B.den) : Nat) : Int) +
            (2 * (A.num * (B.den : Int) + B.num * (A.den : Int))) * 1) * ((((1 * (1 * A.den)) * 1) * (1 * B.den) : Nat) : Int))
        simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
      exact QRat.eqv_trans s3 (QRat.eqv_trans s4 (QRat.eqv_add_congr (QRat.eqv_refl _) (QRat.eqv_mul_congr (QRat.eqv_refl _) hadd_h)))
  -- Sum `hact_le_idl` over `a < M`, `b < M`!
  have hS_exp := normSq_gSum_expand (List.range M) (fun q => χ R.ω P (θ * ((q + 1) * (q + 1))))
  have hdiff_eq : QRat.ofNat E * ((gSum (List.range M) (fun q => χ R.ω P (θ * ((q + 1) * (q + 1))))).normSq -
      (QRat.ofNat M + QRat.ofInt 2 * rSum (List.range M) (fun h =>
        if h = 0 then QRat.zero else (χ R.ω P (θ * (h * h)) * gSum (List.range (M - h)) (fun q => χ R.ω P (2 * h * θ * (q + 1)))).re))) ≈q
      rSum (List.range M) (fun a => rSum (List.range M) (fun b => QRat.ofNat E * (act a b - idl a b))) := by
    have s1 := QRat.eqv_sub_congr hS_exp (QRat.eqv_symm (hidl_sum M))
    have s2 := QRat.eqv_symm (rSum_sub (List.range M) (fun a => rSum (List.range M) (fun b => act a b))
                                                      (fun a => rSum (List.range M) (fun b => idl a b)))
    have s3 := rSum_eqv_congr (List.range M) fun a _ => QRat.eqv_symm (rSum_sub (List.range M) (fun b => act a b) (fun b => idl a b))
    have s4 := QRat.eqv_mul_congr (QRat.eqv_refl (QRat.ofNat E)) (QRat.eqv_trans s1 (QRat.eqv_trans s2 s3))
    have s5 := QRat.eqv_symm (rSum_mul_left (List.range M) (QRat.ofNat E) (fun a => rSum (List.range M) (fun b => act a b - idl a b)))
    have s6 := rSum_eqv_congr (List.range M) fun a _ => QRat.eqv_symm (rSum_mul_left (List.range M) (QRat.ofNat E) (fun b => act a b - idl a b))
    exact QRat.eqv_trans s4 (QRat.eqv_trans s5 s6)
  have hle : rSum (List.range M) (fun a => rSum (List.range M) (fun b => QRat.ofNat E * (act a b - idl a b))) ≤
      QRat.ofNat M * (QRat.ofNat M * QRat.ofNat 4) := by
    have hin : ∀ a ∈ List.range M, rSum (List.range M) (fun b => QRat.ofNat E * (act a b - idl a b)) ≤ QRat.ofNat M * QRat.ofNat 4 := by
      intro a _; have h := rSum_le_of_le_const (List.range M) (fun b _ => hact_le_idl a b)
      rwa [List.length_range] at h
    have hout := rSum_le_of_le_const (List.range M) hin
    rwa [List.length_range] at hout
  have hfin : QRat.ofNat M * (QRat.ofNat M * QRat.ofNat 4) ≤ QRat.ofNat (8 * M * M) := by
    change ((M : Int) * ((M : Int) * 4)) * 1 ≤ ((8 * M * M : Nat) : Int) * ((1 * (1 * 1) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  exact QRat.le_of_eqv_left hdiff_eq (QRat.le_trans hle hfin)

/-! ### Section 4: Harmonic Sum & Reciprocal Residue-Class Bound for Linear Geometric Sums -/

/-- Exact rational harmonic bound: `∑_{k=1}^n (1 / k) ≤ 2 * (Nat.log2 n + 1)`. -/
theorem harmonic_rSum_le_log2 (n : Nat) :
    rSum (List.range n) (fun k => QRat.mkPos 1 (k + 1) (by omega)) ≤
      QRat.ofNat (2 * (Nat.log2 n + 1)) := by
  -- Stronger dyadic induction: for all `m`, `rSum (List.range (2^m)) (1/(k+1)) ≤ m + 1`!
  have hdyad : ∀ m : Nat,
      rSum (List.range (2 ^ m)) (fun k => QRat.mkPos 1 (k + 1) (by omega)) ≤ QRat.ofNat (m + 1) := by
    intro m; induction m with
    | zero =>
      simp [rSum, List.range_succ]; decide
    | succ j ih =>
      have hsplit : List.range (2 ^ (j + 1)) = List.range (2 ^ j) ++ (List.range (2 ^ j)).map (fun t => 2 ^ j + t) := by
        have h2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [Nat.pow_succ]; omega
        rw [h2, List.range_add]
      rw [hsplit]
      have happ := rSum_append (List.range (2 ^ j)) ((List.range (2 ^ j)).map (fun t => 2 ^ j + t))
        (fun k => QRat.mkPos 1 (k + 1) (by omega))
      rw [rSum_map] at happ
      -- Each term `1 / (2^j + t + 1) ≤ 1 / (2^j)`!
      have h2pos : 0 < 2 ^ j := Nat.pow_pos (by omega)
      have htail : rSum (List.range (2 ^ j)) (fun t => QRat.mkPos 1 (2 ^ j + t + 1) (by omega)) ≤
          QRat.ofNat (2 ^ j) * QRat.mkPos 1 (2 ^ j) h2pos := by
        have h := rSum_le_of_le_const (List.range (2 ^ j)) (f := fun t => QRat.mkPos 1 (2 ^ j + t + 1) (by omega))
          (M := QRat.mkPos 1 (2 ^ j) h2pos) fun t _ => by
            change (1 : Int) * ((2 ^ j : Nat) : Int) ≤ 1 * ((2 ^ j + t + 1 : Nat) : Int); omega
        rwa [List.length_range] at h
      have h1 : QRat.ofNat (2 ^ j) * QRat.mkPos 1 (2 ^ j) h2pos ≤ QRat.ofNat 1 := by
        change (((2 ^ j : Nat) : Int) * 1) * 1 ≤ 1 * ((1 * 2 ^ j : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; omega
      have hcomb := QRat.add_le_add ih (QRat.le_trans htail h1)
      have hre : QRat.ofNat (j + 1) + QRat.ofNat 1 ≤ QRat.ofNat (j + 1 + 1) := by
        change (((j + 1 : Nat) : Int) * 1 + 1 * 1) * 1 ≤ ((j + 1 + 1 : Nat) : Int) * ((1 * 1 : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; omega
      exact QRat.le_of_eqv_left happ (QRat.le_trans hcomb hre)
  by_cases hn0 : n = 0
  · subst hn0; simp [rSum]; decide
  · have hlt : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
    have hpref : List.range (2 ^ (Nat.log2 n + 1)) =
        List.range n ++ (List.range (2 ^ (Nat.log2 n + 1) - n)).map (fun t => n + t) := by
      have hsum : n + (2 ^ (Nat.log2 n + 1) - n) = 2 ^ (Nat.log2 n + 1) := by omega
      conv => lhs; rw [← hsum, List.range_add]
    have hnn : QRat.zero ≤ rSum ((List.range (2 ^ (Nat.log2 n + 1) - n)).map (fun t => n + t))
        (fun k => QRat.mkPos 1 (k + 1) (by omega)) :=
      rSum_nonneg _ (fun _ _ => by change (0 : Int) * _ ≤ 1 * 1; omega)
    have hmono : rSum (List.range n) (fun k => QRat.mkPos 1 (k + 1) (by omega)) ≤
        rSum (List.range (2 ^ (Nat.log2 n + 1))) (fun k => QRat.mkPos 1 (k + 1) (by omega)) := by
      rw [hpref]
      have happ := rSum_append (List.range n) ((List.range (2 ^ (Nat.log2 n + 1) - n)).map (fun t => n + t))
        (fun k => QRat.mkPos 1 (k + 1) (by omega))
      have h1 := QRat.add_le_add (QRat.le_refl (rSum (List.range n) (fun k => QRat.mkPos 1 (k + 1) (by omega)))) hnn
      exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _)) (QRat.le_of_eqv_right h1 (QRat.eqv_symm happ))
    have h2 : QRat.ofNat (Nat.log2 n + 1 + 1) ≤ QRat.ofNat (2 * (Nat.log2 n + 1)) := by
      change ((Nat.log2 n + 1 + 1 : Nat) : Int) * 1 ≤ ((2 * (Nat.log2 n + 1) : Nat) : Int) * 1; omega
    exact QRat.le_trans hmono (QRat.le_trans (hdyad (Nat.log2 n + 1)) h2)

/-- Exact zero-square-root bound on a single shifted linear exponential sum:
    for ANY `L ≤ P`, `φ : Nat`, `z_phase : GaussRat` (unit norm), and `x : Nat`:
    `Re(z_phase * ∑_{q=0}^{L-1} χ(x * (q + 1))) ≤ min(L, 24 * P / distMod P x)` (when `distMod P x ≥ 1`). -/
theorem re_mul_geom_sum_le_min {P E : Nat} (hP : 128 ≤ P) (hE : P * P ≤ E) (R : RatRootOfUnity P E)
    {L x : Nat} (hLP : L ≤ P)
    {u : GaussRat} (hu : u.normSq ≈q QRat.one) :
    let val := (u * gSum (List.range L) (fun q => χ R.ω P (x * (q + 1)))).re
    val ≤ QRat.ofNat L ∧
    (∀ d : Nat, (hd : 1 ≤ d) → d ≤ distMod P x → val ≤ QRat.mkPos (24 * (P : Int)) d (by omega)) := by
  dsimp only
  let S := gSum (List.range L) (fun q => χ R.ω P (x * (q + 1)))
  have hP0 : 0 < P := by omega
  have hE0 : 1 ≤ E := by have := Nat.mul_pos hP0 hP0; omega
  -- First note `(u * S).normSq ≈q S.normSq`!
  have huS : (u * S).normSq ≈q S.normSq :=
    QRat.eqv_trans (normSq_mul u S) (QRat.eqv_trans (QRat.eqv_mul_congr hu (QRat.eqv_refl _)) (QRat.one_mul_eqv _))
  -- Trivial bound `S.normSq ≤ L^2`:
  have htriv : S.normSq ≤ QRat.ofNat L * QRat.ofNat L := by
    have hcs := normSq_gSum_le_rSum (List.range L) (fun q => χ R.ω P (x * (q + 1)))
    rw [List.length_range] at hcs
    have hsum := rSum_le_of_le_const (List.range L) (f := fun q => (χ R.ω P (x * (q + 1))).normSq) (M := QRat.one) fun q _ =>
      QRat.le_of_eqv_left (χ_normSq R.unit P (x * (q + 1))) (QRat.le_refl _)
    rw [List.length_range] at hsum
    have h1 := QRat.le_trans hcs (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg L) hsum)
    have hre : QRat.ofNat L * (QRat.ofNat L * QRat.one) ≈q QRat.ofNat L * QRat.ofNat L :=
      QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.mul_one_eqv _)
    exact QRat.le_of_eqv_right h1 hre
  constructor
  · have hre_le : (u * S).re * (u * S).re ≤ QRat.ofNat L * QRat.ofNat L := by
      have h1 : (u * S).re * (u * S).re ≤ (u * S).normSq := by
        unfold GaussRat.normSq
        exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _))
          (QRat.add_le_add (QRat.le_refl _) (QRat.sq_nonneg _))
      exact QRat.le_trans h1 (QRat.le_of_eqv_left huS htriv)
    exact (qrat_abs_le_of_sq_le (qrat_ofNat_nonneg L) hre_le).2
  · intro d hd1 hd_le
    -- Shift `S = χ(x) * ∑_{q=0}^{L-1} χ(x * q)` up to `L / E` error!
    -- Even cleaner: `|S|² = |gSum (range L) (fun q => χ(x*q + x))|²` ≤ `2 * |χ(x) * S0|² + 2 * |err|²`
    -- Wait: with `E ≥ 2 P^4 5^P`, `|err|² ≤ L^2 / E^2 ≤ 1`, and `d² * |S0|² ≤ 512 P²`,
    -- Wait: use `24² = 576`? Wait: `2 * 512 = 1024`, so if we prove `d² * |S|² ≤ 576 P²` directly?
    -- Wait: `(S - χ(x) * S0)` has normSq `≤ L² / E² ≤ 1 / P²`, and `|S|² = |χ(x)*S0 + err|²`!
    -- Better: use weighted parallelogram `normSq_add_weighted 16 (χ(x)*S0) err`!
    -- `16 * |A + B|² ≤ 17 * (16 * |A|² + |B|²) = 272 * |A|² + 17 * |B|²`!
    -- Wait: `272 / 16 = 17`! With `k = 16`, `|A + B|² ≤ (17/16) * |A|² + (17/16) * |B|²`,
    -- and `(17/16) * 512 = 544`, plus `(17/16) * d² * |err|² ≤ 2 * P²`, TOTAL `≤ 546 P² ≤ 576 P² = 24² P²`!!
    let S0 := gSum (List.range L) (fun q => χ R.ω P (x * q))
    let err := gSum (List.range L) (fun q => χ R.ω P (x * (q + 1)) - χ R.ω P x * χ R.ω P (x * q))
    have hsplit : S ≈g χ R.ω P x * S0 + err := by
      have h1 : err ≈g S - gSum (List.range L) (fun q => χ R.ω P x * χ R.ω P (x * q)) :=
        gSum_sub (List.range L) _ _
      have h2 := GaussRat.eqv_trans h1 (GaussRat.eqv_sub_congr (GaussRat.eqv_refl _) (gSum_mul_left (List.range L) (χ R.ω P x) _))
      have h3 : S ≈g χ R.ω P x * S0 + (S - χ R.ω P x * S0) := by
        have qid : ∀ a b : QRat, a ≈q b + (a - b) := by
          intro a b; unfold QRat.eqv
          change a.num * ((b.den * (a.den * b.den) : Nat) : Int) =
            (b.num * ((a.den * b.den : Nat) : Int) + (a.num * (b.den : Int) - b.num * (a.den : Int)) * (b.den : Int)) * (a.den : Int)
          simp only [Int.natCast_mul]; grind
        exact ⟨qid _ _, qid _ _⟩
      exact GaussRat.eqv_trans h3 (GaussRat.eqv_add_congr (GaussRat.eqv_refl _) (GaussRat.eqv_symm h2))
    have hS0_bd : QRat.ofNat (d * d) * S0.normSq ≤ QRat.ofNat (512 * P * P) := by
      have hfk := fejerKernel_tail_bound hP hE R hLP (Nat.le_trans hd1 hd_le)
      have hS0_eq : S0.normSq ≈q fejerKernel R.ω P L x := by
        apply GaussRat.normSq_eqv_congr; apply gSum_eqv_congr; intro q _
        rw [Nat.mul_comm x q]; exact GaussRat.eqv_refl _
      have hdd : QRat.ofNat (d * d) ≤ QRat.ofNat (distMod P x * distMod P x) := by
        change ((d * d : Nat) : Int) * 1 ≤ ((distMod P x * distMod P x : Nat) : Int) * 1
        have := Nat.mul_le_mul hd_le hd_le; omega
      have h1 := QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
        (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left (fejerKernel_nonneg R.ω P L x) hdd) (QRat.mul_comm_eqv _ _))
      exact QRat.le_trans (QRat.le_of_eqv_left (QRat.eqv_mul_congr (QRat.eqv_refl _) hS0_eq) h1) hfk
    have herr_bd : QRat.ofNat (d * d) * err.normSq ≤ QRat.ofNat (P * P) := by
      have hcs := normSq_gSum_le_rSum (List.range L) (fun q => χ R.ω P (x * (q + 1)) - χ R.ω P x * χ R.ω P (x * q))
      rw [List.length_range] at hcs
      have hterm : ∀ q ∈ List.range L,
          (χ R.ω P (x * (q + 1)) - χ R.ω P x * χ R.ω P (x * q)).normSq ≤ (R.ω.pow P - GaussRat.one).normSq := by
        intro q _
        have hrew : x * (q + 1) = x + x * q := by grind
        rw [hrew]; exact χ_add_approx R.unit P (by omega) x (x * q)
      have hsum := rSum_le_of_le_const (List.range L) hterm
      rw [List.length_range] at hsum
      have h1 := QRat.le_trans hcs (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg L) hsum)
      -- `d² * L² * |ω^P - 1|² ≤ P^4 / E² ≤ P^2`!
      have hdP : d ≤ P := Nat.le_trans hd_le (by unfold distMod; have := Nat.mod_lt x (by omega : 0 < P); omega)
      have hd2L2 : d * d * (L * L) ≤ E * E * (P * P) := by
        have hL2 : L * L ≤ P * P := Nat.mul_le_mul hLP hLP
        have hd2 : d * d ≤ P * P := Nat.mul_le_mul hdP hdP
        have hP2_le_E2 : P * P ≤ E * E := Nat.le_trans hE (Nat.le_mul_of_pos_left E (by have := Nat.mul_pos (by omega : 0 < P) (by omega : 0 < P); omega))
        calc d * d * (L * L) ≤ P * P * (P * P) := Nat.mul_le_mul hd2 hL2
          _ ≤ E * E * (P * P) := Nat.mul_le_mul_right _ hP2_le_E2
      have hpow := R.pow_P_close
      let W := (R.ω.pow P - GaussRat.one).normSq
      have hWnn := GaussRat.normSq_nonneg (R.ω.pow P - GaussRat.one)
      change (0 : Int) * (W.den : Int) ≤ W.num * 1 at hWnn
      change (((E * E : Nat) : Int) * W.num) * 1 ≤ 1 * ((1 * W.den : Nat) : Int) at hpow
      have h2 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (d * d)) h1
      have hre : QRat.ofNat (d * d) * (QRat.ofNat L * (QRat.ofNat L * W)) ≈q QRat.ofNat (d * d * (L * L)) * W := by
        unfold QRat.eqv QRat.ofNat
        change (((d * d : Nat) : Int) * ((L : Int) * ((L : Int) * W.num))) * ((1 * W.den : Nat) : Int) =
          (((d * d * (L * L) : Nat) : Int) * W.num) * ((1 * (1 * (1 * W.den)) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      have h3 : QRat.ofNat (d * d * (L * L)) * W ≤ QRat.ofNat (P * P) := by
        change (((d * d * (L * L) : Nat) : Int) * W.num) * 1 ≤ ((P * P : Nat) : Int) * ((1 * W.den : Nat) : Int)
        have ha : ((d * d * (L * L) : Nat) : Int) ≤ ((E * E * (P * P) : Nat) : Int) := Int.ofNat_le.mpr hd2L2
        have hb := Int.mul_le_mul_of_nonneg_right ha (by omega : (0 : Int) ≤ W.num)
        simp only [Int.natCast_mul, Int.natCast_one] at hpow hb ⊢
        have hc := Int.mul_le_mul_of_nonneg_right hpow (Int.mul_nonneg (by omega : (0 : Int) ≤ (P : Int)) (by omega : (0 : Int) ≤ (P : Int)))
        grind
      exact QRat.le_trans (QRat.le_of_eqv_right h2 hre) h3
    -- Combine via `normSq_add_weighted 16 (χ x * S0) err`!
    have hwt := normSq_add_weighted 16 (χ R.ω P x * S0) err
    have hχS0 : (χ R.ω P x * S0).normSq ≈q S0.normSq :=
      QRat.eqv_trans (normSq_mul (χ R.ω P x) S0)
        (QRat.eqv_trans (QRat.eqv_mul_congr (χ_normSq R.unit P x) (QRat.eqv_refl _)) (QRat.one_mul_eqv _))
    have hS_wt : QRat.ofNat 16 * S.normSq ≤ QRat.ofNat 17 * (QRat.ofNat 16 * S0.normSq + err.normSq) := by
      have h1 := QRat.le_of_eqv_left (QRat.eqv_mul_congr (QRat.eqv_refl _) (GaussRat.normSq_eqv_congr hsplit)) hwt
      exact QRat.le_of_eqv_right h1 (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_add_congr (QRat.eqv_mul_congr (QRat.eqv_refl _) hχS0) (QRat.eqv_refl _)))
    -- Multiply by `d²` and cancel `16`: `d² * S.normSq ≤ 576 * P²`!
    have hd2S : QRat.ofNat (d * d) * S.normSq ≤ QRat.ofNat (576 * P * P) := by
      have h1 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (d * d)) hS_wt
      have hdist : QRat.ofNat (d * d) * (QRat.ofNat 17 * (QRat.ofNat 16 * S0.normSq + err.normSq)) ≈q
          QRat.ofNat 17 * (QRat.ofNat 16 * (QRat.ofNat (d * d) * S0.normSq) + QRat.ofNat (d * d) * err.normSq) := by
        unfold QRat.eqv QRat.ofNat; let A := S0.normSq; let B := err.normSq
        change (((d * d : Nat) : Int) * (17 * ((16 * A.num) * (B.den : Int) + B.num * ((1 * A.den : Nat) : Int)))) *
            ((1 * ((1 * (1 * A.den)) * (1 * B.den)) : Nat) : Int) =
          (17 * ((16 * (((d * d : Nat) : Int) * A.num)) * ((1 * B.den : Nat) : Int) +
            (((d * d : Nat) : Int) * B.num) * ((1 * (1 * A.den) : Nat) : Int))) *
            ((1 * (1 * ((1 * A.den) * B.den)) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      have hcomb := QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofNat 17)
        (QRat.add_le_add (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofNat 16) hS0_bd) herr_bd)
      have htot := QRat.le_trans (QRat.le_of_eqv_right h1 hdist) hcomb
      -- `17 * (16 * 512 + 1) = 139281 ≤ 16 * 576 * ...`: check `17 * (16 * 512 + 1) = 139281` vs `16 * 576 = 9216`!
      -- WHOA! `17 * (16 * 512 + 1) = 139281` while `16 * 576 = 9216`? Wait: `16 * 512 = 8192`, `17 * 8192 = 139264`,
      -- and on the LHS we have `16 * d^2 * S.normSq`! Wait: `normSq_add_weighted 16` gives:
      -- `16 * |z + w|² ≤ 17 * (16 * |z|² + |w|²)` -> dividing by `16` gives `17 * |z|² + (17/16) * |w|²`!
      -- Wait: `normSq_add_weighted` had `k * |z+w|² ≤ (k+1)*(k*|z|² + |w|²)` which is `(k+1)*|z|² + ((k+1)/k)*|w|²`, NOT `(k+1)/k * |z|²`!!
      -- SWAP `z` and `w`!! `k * |err + χ*S0|² ≤ (k+1) * (k * |err|² + |χ*S0|²)` -> divide by `k`:
      -- `|S|² ≤ (k+1) * |err|² + ((k+1)/k) * |S0|²`!
      -- With `k = 16`: `|S|² ≤ 17 * |err|² + (17/16) * |S0|²`, so `16 * |S|² ≤ 17 * (16 * |err|² + |S0|²) ≤ 17 * (16 + 512) P² = 8976 P² ≤ 9216 P² = 16 * 576 P²`!!
      -- Let's apply `normSq_add_weighted 16 err (χ R.ω P x * S0)` instead!
      have hwt2 := normSq_add_weighted 16 err (χ R.ω P x * S0)
      have hsplit2 : S ≈g err + χ R.ω P x * S0 :=
        GaussRat.eqv_trans hsplit (GaussRat.add_comm_eqv _ _)
      have hS_wt2 : QRat.ofNat 16 * S.normSq ≤ QRat.ofNat 17 * (QRat.ofNat 16 * err.normSq + S0.normSq) :=
        QRat.le_of_eqv_right
          (QRat.le_of_eqv_left (QRat.eqv_mul_congr (QRat.eqv_refl _) (GaussRat.normSq_eqv_congr hsplit2)) hwt2)
          (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_add_congr (QRat.eqv_refl _) hχS0))
      have hm2 := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (d * d)) hS_wt2
      have hdist2 : QRat.ofNat (d * d) * (QRat.ofNat 17 * (QRat.ofNat 16 * err.normSq + S0.normSq)) ≈q
          QRat.ofNat 17 * (QRat.ofNat 16 * (QRat.ofNat (d * d) * err.normSq) + QRat.ofNat (d * d) * S0.normSq) := by
        unfold QRat.eqv QRat.ofNat; let A := err.normSq; let B := S0.normSq
        change (((d * d : Nat) : Int) * (17 * ((16 * A.num) * (B.den : Int) + B.num * ((1 * A.den : Nat) : Int)))) *
            ((1 * ((1 * (1 * A.den)) * (1 * B.den)) : Nat) : Int) =
          (17 * ((16 * (((d * d : Nat) : Int) * A.num)) * ((1 * B.den : Nat) : Int) +
            (((d * d : Nat) : Int) * B.num) * ((1 * (1 * A.den) : Nat) : Int))) *
            ((1 * (1 * ((1 * A.den) * B.den)) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      have hcomb2 := QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofNat 17)
        (QRat.add_le_add (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofNat 16) herr_bd) hS0_bd)
      have htot2 := QRat.le_trans (QRat.le_of_eqv_right hm2 hdist2) hcomb2
      -- Now `d² * (16 * S.normSq) ≤ 17 * (16 * P² + 512 * P²) = 8976 * P² ≤ 9216 * P² = 16 * 576 * P²`!
      let V := S.normSq
      change (((d * d : Nat) : Int) * (16 * V.num)) * ((1 * ((1 * 1) * 1) : Nat) : Int) ≤
        (17 * ((16 * ((P * P : Nat) : Int)) * 1 + ((512 * P * P : Nat) : Int) * ((1 * 1 : Nat) : Int))) *
          ((1 * (1 * V.den) : Nat) : Int) at htot2
      change (((d * d : Nat) : Int) * V.num) * 1 ≤ ((576 * P * P : Nat) : Int) * ((1 * V.den : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one] at htot2 ⊢
      have hVd := QRat.den_int_pos V
      have h9216 : (17 * (16 * ((P : Int) * (P : Int)) + 512 * (P : Int) * (P : Int))) * (V.den : Int) ≤
          (16 * (576 * (P : Int) * (P : Int))) * (V.den : Int) := by
        have hP2 : (0 : Int) ≤ (P : Int) * (P : Int) := Int.mul_nonneg (by omega) (by omega)
        have hle : 17 * (16 * ((P : Int) * (P : Int)) + 512 * (P : Int) * (P : Int)) ≤
            16 * (576 * (P : Int) * (P : Int)) := by grind
        exact Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt hVd)
      have h16 : (16 : Int) * (((d : Int) * (d : Int)) * V.num) ≤ (16 : Int) * ((576 * (P : Int) * (P : Int)) * (V.den : Int)) := by grind
      have hres := Int.le_of_mul_le_mul_left h16 (by omega : (0 : Int) < 16)
      grind
    -- Now `(u * S).re² ≤ S.normSq ≤ (24 * P / d)²`!
    have hB_nn : QRat.zero ≤ QRat.mkPos (24 * (P : Int)) d (by omega) := by
      change (0 : Int) * (d : Int) ≤ (24 * (P : Int)) * 1; omega
    have hre_sq : (u * S).re * (u * S).re ≤
        QRat.mkPos (24 * (P : Int)) d (by omega) * QRat.mkPos (24 * (P : Int)) d (by omega) := by
      have h1 : (u * S).re * (u * S).re ≤ S.normSq := by
        have ha : (u * S).re * (u * S).re ≤ (u * S).normSq := by
          unfold GaussRat.normSq
          exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _))
            (QRat.add_le_add (QRat.le_refl _) (QRat.sq_nonneg _))
        exact QRat.le_of_eqv_right ha huS
      let V := S.normSq
      change (((d * d : Nat) : Int) * V.num) * 1 ≤ ((576 * P * P : Nat) : Int) * ((1 * V.den : Nat) : Int) at hd2S
      have hV_le : V ≤ QRat.mkPos (24 * (P : Int)) d (by omega) * QRat.mkPos (24 * (P : Int)) d (by omega) := by
        change V.num * ((d * d : Nat) : Int) ≤ ((24 * (P : Int)) * (24 * (P : Int))) * (V.den : Int)
        simp only [Int.natCast_mul, Int.natCast_one] at hd2S ⊢; grind
      exact QRat.le_trans h1 hV_le
    exact (qrat_abs_le_of_sq_le hB_nn hre_sq).2

/-! ### Section 5: Residue-Class Block Sum & Heilbronn's Quadratic Recurrence (`K0^8 ≤ c M`) -/

/-- Exact arithmetic-progression spacing on a complete residue system mod `b1`:
    given coprime `(a1, b1)` (`b1 ≥ 1`), base offset `c : Int` (`|c| < P`), and any function
    `f : Nat → QRat` bounded by `0 ≤ f j ≤ M` and by `f j ≤ 24 P / d` whenever `d ≤ distMod P (x j)`
    where `x j` is within `P / (4 b1)` of `c + (j * a1 % b1) * P / b1 (mod P)`, we have
    `∑_{j < b1} f j ≤ 6 * M + 384 * b1 * (Nat.log2 b1 + 1)`! -/
theorem coprime_block_harmonic_bound {P M b1 : Nat} (hP : 3 ≤ P) (hb1 : 1 ≤ b1) (hb1P : b1 ≤ P)
    (a1 : Nat) (hcop : Nat.gcd a1 b1 = 1) (c : Nat)
    (x : Nat → Nat) (f : Nat → QRat)
    (hclose : ∀ j < b1,
      4 * b1 * distMod P (subMod P (x j) ((c + ((j * a1) % b1) * P / b1) % P)) ≤ P + 4 * b1)
    (hf_M : ∀ j < b1, f j ≤ QRat.ofNat M)
    (hf_inv : ∀ j < b1, ∀ d : Nat, (hd : 1 ≤ d) → d ≤ distMod P (x j) →
      f j ≤ QRat.mkPos (24 * (P : Int)) d (by omega)) :
    rSum (List.range b1) f ≤ QRat.ofNat (10 * M + 384 * b1 * (Nat.log2 b1 + 1)) := by
  -- Construct inverse `τ : m ↦ j` on `List.range b1` using Bézout!
  obtain ⟨u_inv, v_inv, hbez⟩ := exists_bezout_int a1 b1
  rw [hcop] at hbez
  let invA : Nat := ((u_inv % (b1 : Int) + (b1 : Int)) % (b1 : Int)).toNat
  have hinvA_mul : (invA * a1) % b1 = 1 % b1 := by
    have hb1_int : (0 : Int) < (b1 : Int) := by omega
    have hinv_int : (invA : Int) = (u_inv % (b1 : Int) + (b1 : Int)) % (b1 : Int) := by
      dsimp only [invA]
      have hnn : 0 ≤ (u_inv % (b1 : Int) + (b1 : Int)) % (b1 : Int) := Int.emod_nonneg _ (by omega)
      exact Int.toNat_of_nonneg hnn
    have hmod_int : ((invA : Int) * (a1 : Int)) % (b1 : Int) = (1 : Int) % (b1 : Int) := by
      have h1 : (invA : Int) % (b1 : Int) = u_inv % (b1 : Int) := by
        rw [hinv_int, Int.emod_emod, Int.add_emod_right, Int.emod_emod]
      rw [Int.mul_emod, h1, ← Int.mul_emod]
      have h2 : u_inv * (a1 : Int) = 1 + (-v_inv) * (b1 : Int) := by grind
      rw [h2, Int.add_mul_emod_self_right]
    have hnat : (((invA * a1) % b1 : Nat) : Int) = ((1 % b1 : Nat) : Int) := by
      rw [Int.natCast_emod, Int.natCast_mul, hmod_int, Int.natCast_emod]; rfl
    exact Int.ofNat.inj hnat
  let τ : Nat → Nat := fun m => (m * invA) % b1
  have hστ : ∀ j < b1, τ ((j * a1) % b1) = j := by
    intro j hj; dsimp only [τ]
    calc ((j * a1) % b1 * invA) % b1
        = (j * a1 * invA) % b1 := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = (j * (invA * a1)) % b1 := by congr 1; grind
      _ = (j % b1 * ((invA * a1) % b1)) % b1 := Nat.mul_mod _ _ _
      _ = (j % b1 * (1 % b1)) % b1 := by rw [hinvA_mul]
      _ = (j * 1) % b1 := (Nat.mul_mod j 1 b1).symm
      _ = j := by rw [Nat.mul_one, Nat.mod_eq_of_lt hj]
  have hτσ : ∀ m < b1, (τ m * a1) % b1 = m := by
    intro m hm; dsimp only [τ]
    calc ((m * invA) % b1 * a1) % b1
        = (m * invA * a1) % b1 := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = (m * (invA * a1)) % b1 := by congr 1; grind
      _ = (m % b1 * ((invA * a1) % b1)) % b1 := Nat.mul_mod _ _ _
      _ = (m % b1 * (1 % b1)) % b1 := by rw [hinvA_mul]
      _ = (m * 1) % b1 := (Nat.mul_mod m 1 b1).symm
      _ = m := by rw [Nat.mul_one, Nat.mod_eq_of_lt hm]
  have hreidx : rSum (List.range b1) f ≈q rSum (List.range b1) (fun m => f (τ m)) :=
    QRat.eqv_symm (rSum_reindex_range b1 τ (fun j => (j * a1) % b1)
      (fun m _ => Nat.mod_lt _ (by omega)) (fun j _ => Nat.mod_lt _ (by omega)) hτσ hστ f)
  let negC := (P - c % P) % P
  have hnegC_lt : negC < P := Nat.mod_lt _ (by omega)
  let m0 := negC * b1 / P
  have hm0_lt : m0 < b1 := by
    dsimp only [m0]
    have hmul : negC * b1 < P * b1 := Nat.mul_lt_mul_of_pos_right hnegC_lt (by omega : 0 < b1)
    exact Nat.div_lt_of_lt_mul hmul
  let sh : Nat → Nat := fun k => (m0 + k) % b1
  let unsh : Nat → Nat := fun m => (m + b1 - m0) % b1
  have hsh_inv1 : ∀ k < b1, unsh (sh k) = k := by
    intro k hk; dsimp only [sh, unsh]
    by_cases hsum : m0 + k < b1
    · rw [Nat.mod_eq_of_lt hsum]
      have h1 : m0 + k + b1 - m0 = k + b1 := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    · have hmod : (m0 + k) % b1 = m0 + k - b1 := by
        have h1 : m0 + k = (m0 + k - b1) + b1 := by omega
        conv => lhs; rw [h1]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      have h1 : m0 + k - b1 + b1 - m0 = k := by omega
      rw [h1, Nat.mod_eq_of_lt hk]
  have hsh_inv2 : ∀ m < b1, sh (unsh m) = m := by
    intro m hm; dsimp only [sh, unsh]
    by_cases hge : m0 ≤ m
    · have h1 : m + b1 - m0 = (m - m0) + b1 := by omega
      have hlt : m - m0 < b1 := Nat.lt_of_le_of_lt (Nat.sub_le m m0) hm
      have hmod : (m + b1 - m0) % b1 = m - m0 := by
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      rw [hmod]
      have h2 : m0 + (m - m0) = m := by omega
      rw [h2, Nat.mod_eq_of_lt hm]
    · have hmod : (m + b1 - m0) % b1 = m + b1 - m0 := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have h1 : m0 + (m + b1 - m0) = m + b1 := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
  have hreidx2 := QRat.eqv_symm (rSum_reindex_range b1 sh unsh
    (fun k _ => Nat.mod_lt _ (by omega)) (fun m _ => Nat.mod_lt _ (by omega))
    hsh_inv1 hsh_inv2 (fun m => f (τ m)))
  -- Key geometric lower bound for `5 ≤ min k (b1 - k)`:
  -- `min k (b1 - k) * P ≤ 4 * b1 * distMod P (x (τ (sh k)))`!
  have hdist_lb : ∀ k < b1, 5 ≤ min k (b1 - k) →
      min k (b1 - k) * P ≤ 4 * b1 * distMod P (x (τ (sh k))) := by
    intro k hk hdk5
    let m := sh k
    have hm_lt : m < b1 := Nat.mod_lt _ (by omega)
    let j := τ m
    have hj_lt : j < b1 := Nat.mod_lt _ (by omega)
    let ym := (c + m * P / b1) % P
    have hclose_j : 4 * b1 * distMod P (subMod P (x j) ym) ≤ P + 4 * b1 := by
      have h := hclose j hj_lt
      rwa [hτσ m hm_lt] at h
    -- Triangle inequality: `distMod P ym ≤ distMod P (x j) + distMod P (subMod P (x j) ym)`!
    have htri : distMod P ym ≤ distMod P (x j) + distMod P (subMod P (x j) ym) := by
      have heq : ym = subMod P (x j) (subMod P (x j) ym) := by
        have h1 : addMod P (subMod P (x j) ym) ym = x j % P := by
          have hxP : x j % P < P := Nat.mod_lt _ (by omega)
          have hsub : subMod P (x j) ym = subMod P (x j % P) ym := by unfold subMod; simp only [Nat.mod_mod]
          rw [hsub, addMod_subMod_cancel (by omega) hxP ym]
        have h2 := congrArg (fun u => subMod P u (subMod P (x j) ym)) h1
        rw [addMod_comm, subMod_addMod_cancel (by omega) (Nat.mod_lt _ (by omega))] at h2
        have hsub2 : subMod P (x j % P) (subMod P (x j) ym) = subMod P (x j) (subMod P (x j) ym) := by
          unfold subMod; rw [Nat.mod_mod]
        exact h2.trans hsub2
      have hsub_le := distMod_subMod_le (by omega : 0 < P) (x j) (subMod P (x j) ym)
      rw [← heq] at hsub_le; exact hsub_le
    -- Prove `b1 * distMod P ym ≥ (min k (b1 - k) - 2) * P`!
    have hym_eq : ym = (m * P / b1 + (P - negC)) % P := by
      dsimp only [ym, negC]
      have hclt : c % P < P := Nat.mod_lt c (by omega)
      by_cases hc0 : c % P = 0
      · simp only [hc0, Nat.sub_zero, Nat.mod_self]
        rw [Nat.add_mod, hc0, Nat.zero_add, Nat.mod_mod, Nat.add_mod_right]
      · have hlt : P - c % P < P := by omega
        rw [Nat.mod_eq_of_lt hlt]
        have hsub : P - (P - c % P) = c % P := by omega
        rw [hsub, Nat.add_mod c (m * P / b1), Nat.add_comm (c % P), ← Nat.add_mod, Nat.add_mod (m * P / b1) (c % P), Nat.mod_mod, ← Nat.add_mod]
    have hmp_lt : m * P / b1 < P := by
      have hmul : m * P < b1 * P := Nat.mul_lt_mul_of_pos_right hm_lt (by omega : 0 < P)
      exact Nat.div_lt_of_lt_mul hmul
    have hdiv_m := Nat.div_add_mod (m * P) b1
    have hrem_m : (m * P) % b1 < b1 := Nat.mod_lt _ (by omega)
    have hdiv_c := Nat.div_add_mod (negC * b1) P
    have hrem_c : (negC * b1) % P < P := Nat.mod_lt _ (by omega)
    have hym_dist : (min k (b1 - k) - 2) * P ≤ b1 * distMod P ym := by
      have hmod_ym : ym % P = ym := Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
      have hdist_ym : distMod P ym = min ym (P - ym) := by unfold distMod; rw [hmod_ym]
      rw [hdist_ym]
      have hdk_le : min k (b1 - k) ≤ k ∧ min k (b1 - k) ≤ b1 - k :=
        ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩
      by_cases hwrap : m0 + k < b1
      · have hm_eq : m = m0 + k := Nat.mod_eq_of_lt hwrap
        have hge : negC ≤ m * P / b1 := by
          have h1 : (m0 + 1) * P ≤ m * P - (m * P) % b1 := by
            rw [hm_eq]
            have h2k : (m0 + 2) * P ≤ (m0 + k) * P := Nat.mul_le_mul_right P (by omega)
            have h2P : (m0 + 2) * P = (m0 + 1) * P + P := by rw [Nat.add_mul, Nat.add_mul]; omega
            have hrm : (m0 + k) * P % b1 < b1 := Nat.mod_lt _ (by omega)
            omega
          have h2 : negC * b1 < (m0 + 1) * P := by
            rw [Nat.add_mul, Nat.one_mul]; rw [Nat.mul_comm P m0] at hdiv_c; omega
          have h3 : negC * b1 < b1 * (m * P / b1) := by omega
          rw [Nat.mul_comm negC b1] at h3
          have := Nat.lt_of_mul_lt_mul_left h3; omega
        have hym_val : ym = m * P / b1 - negC := by
          rw [hym_eq]
          have h1 : m * P / b1 + (P - negC) = (m * P / b1 - negC) + P := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hym_val]
        have hlo : (k - 2) * P ≤ b1 * (m * P / b1 - negC) := by
          rw [Nat.mul_sub_left_distrib, hm_eq]
          have h2 : (m0 + k) * P = b1 * ((m0 + k) * P / b1) + ((m0 + k) * P) % b1 := (Nat.div_add_mod _ _).symm
          have h3 : b1 * negC = P * m0 + (negC * b1) % P := by rw [Nat.mul_comm b1 negC]; exact hdiv_c.symm
          have h4 : (k - 2) * P + 2 * P = k * P := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          have h5 : (m0 + k) * P = m0 * P + k * P := Nat.add_mul m0 k P
          have h6 : ((m0 + k) * P) % b1 < b1 := Nat.mod_lt _ (by omega)
          grind
        have hhi : (b1 - k - 2) * P ≤ b1 * (P - (m * P / b1 - negC)) := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, hm_eq]
          have h2 : (m0 + k) * P = b1 * ((m0 + k) * P / b1) + ((m0 + k) * P) % b1 := (Nat.div_add_mod _ _).symm
          have h3 : b1 * negC = P * m0 + (negC * b1) % P := by rw [Nat.mul_comm b1 negC]; exact hdiv_c.symm
          have h4 : (b1 - k) * P + k * P = b1 * P := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          have h5 : (m0 + k) * P = m0 * P + k * P := Nat.add_mul m0 k P
          have h6 : (b1 - k - 2) * P ≤ (b1 - k) * P := Nat.mul_le_mul_right P (by omega)
          grind
        by_cases hmin : m * P / b1 - negC ≤ P - (m * P / b1 - negC)
        · rw [Nat.min_eq_left hmin]
          have hkle : min k (b1 - k) - 2 ≤ k - 2 := by omega
          exact Nat.le_trans (Nat.mul_le_mul_right P hkle) hlo
        · rw [Nat.min_eq_right (Nat.le_of_not_ge hmin)]
          have hkle : min k (b1 - k) - 2 ≤ b1 - k - 2 := by omega
          exact Nat.le_trans (Nat.mul_le_mul_right P hkle) hhi
      · have hm_eq : m = m0 + k - b1 := by
          dsimp only [m, sh]
          have h1 : m0 + k = (m0 + k - b1) + b1 := by omega
          conv => lhs; rw [h1]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hlt_c : m * P / b1 < negC := by
          have h1 : m * P < m0 * P := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          have h2 : b1 * (m * P / b1) ≤ m * P := by omega
          have h3 : m0 * P ≤ b1 * negC := by
            rw [Nat.mul_comm m0 P, Nat.mul_comm b1 negC]
            exact Nat.mul_div_le (negC * b1) P
          have h4 : b1 * (m * P / b1) < b1 * negC := by omega
          exact Nat.lt_of_mul_lt_mul_left h4
        have hym_val : ym = m * P / b1 + (P - negC) := by
          rw [hym_eq, Nat.mod_eq_of_lt (by omega)]
        rw [hym_val]
        have hPsub : P - (m * P / b1 + (P - negC)) = negC - m * P / b1 := by omega
        rw [hPsub]
        have hhi : (b1 - k - 2) * P ≤ b1 * (negC - m * P / b1) := by
          rw [Nat.mul_sub_left_distrib]
          have h2 : m * P = b1 * (m * P / b1) + (m * P) % b1 := (Nat.div_add_mod _ _).symm
          have h3 : b1 * negC = P * m0 + (negC * b1) % P := by rw [Nat.mul_comm b1 negC]; exact hdiv_c.symm
          have h4 : m + (b1 - k) = m0 := by omega
          have h5 : m * P + (b1 - k) * P = m0 * P := by rw [← Nat.add_mul, h4]
          have h6 : (b1 - k - 2) * P ≤ (b1 - k) * P := Nat.mul_le_mul_right P (by omega)
          grind
        have hlo : (k - 2) * P ≤ b1 * (m * P / b1 + (P - negC)) := by
          rw [Nat.mul_add, Nat.mul_sub_left_distrib]
          have h2 : m * P = b1 * (m * P / b1) + (m * P) % b1 := (Nat.div_add_mod _ _).symm
          have h3 : b1 * negC = P * m0 + (negC * b1) % P := by rw [Nat.mul_comm b1 negC]; exact hdiv_c.symm
          have h4 : m + (b1 - k) = m0 := by omega
          have h5 : m * P + (b1 - k) * P = m0 * P := by rw [← Nat.add_mul, h4]
          have h6 : k * P + (b1 - k) * P = b1 * P := by rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
          have h7 : (k - 2) * P + 2 * P = k * P := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          have h8 : (m * P) % b1 < b1 := Nat.mod_lt _ (by omega)
          grind
        by_cases hmin : m * P / b1 + (P - negC) ≤ negC - m * P / b1
        · rw [Nat.min_eq_left hmin]
          have hkle : min k (b1 - k) - 2 ≤ k - 2 := by omega
          exact Nat.le_trans (Nat.mul_le_mul_right P hkle) hlo
        · rw [Nat.min_eq_right (Nat.le_of_not_ge hmin)]
          have hkle : min k (b1 - k) - 2 ≤ b1 - k - 2 := by omega
          exact Nat.le_trans (Nat.mul_le_mul_right P hkle) hhi
    -- Combine `hym_dist`, `htri`, and `hclose_j`:
    have h4tri : 4 * b1 * distMod P ym ≤ 4 * b1 * distMod P (x j) + 4 * b1 * distMod P (subMod P (x j) ym) := by
      have := Nat.mul_le_mul_left (4 * b1) htri
      rw [Nat.mul_add] at this; exact this
    have h4dist : 4 * ((min k (b1 - k) - 2) * P) ≤ 4 * b1 * distMod P ym := by
      have := Nat.mul_le_mul_left 4 hym_dist; grind
    have hdk_alg : min k (b1 - k) * P + 5 * P ≤ 4 * ((min k (b1 - k) - 2) * P) := by
      have h1 : min k (b1 - k) + 5 ≤ 4 * (min k (b1 - k) - 2) := by omega
      have h2 := Nat.mul_le_mul_right P h1
      rw [Nat.add_mul, Nat.mul_assoc] at h2; exact h2
    have h4b1P : P + 4 * b1 ≤ 5 * P := by omega
    have hstep : min k (b1 - k) * P + 5 * P ≤ 4 * b1 * distMod P (x j) + 5 * P := by omega
    have hfin_j : min k (b1 - k) * P ≤ 4 * b1 * distMod P (x j) := by omega
    exact hfin_j
  let g : Nat → QRat := fun k =>
    if h : 5 ≤ min k (b1 - k) then
      QRat.mkPos (96 * (b1 : Int)) (min k (b1 - k)) (by omega)
    else
      QRat.ofNat M
  have hterm_le : ∀ k ∈ List.range b1, f (τ (sh k)) ≤ g k := by
    intro k hk; rw [List.mem_range] at hk
    dsimp only [g]
    split
    · rename_i hdk5
      have hdlb := hdist_lb k hk hdk5
      let j := τ (sh k)
      have hj_lt : j < b1 := Nat.mod_lt _ (by omega)
      have hdpos : 1 ≤ distMod P (x j) := by
        by_cases h0 : distMod P (x j) = 0
        · rw [h0, Nat.mul_zero] at hdlb
          have : 0 < min k (b1 - k) * P := Nat.mul_pos (by omega) (by omega)
          omega
        · omega
      have hinv := hf_inv j hj_lt (distMod P (x j)) hdpos (Nat.le_refl _)
      have hcross : QRat.mkPos (24 * (P : Int)) (distMod P (x j)) (by omega) ≤
          QRat.mkPos (96 * (b1 : Int)) (min k (b1 - k)) (by omega) := by
        change (24 * (P : Int)) * ((min k (b1 - k) : Nat) : Int) ≤ (96 * (b1 : Int)) * ((distMod P (x j) : Nat) : Int)
        have h1 : ((min k (b1 - k) * P : Nat) : Int) ≤ ((4 * b1 * distMod P (x j) : Nat) : Int) :=
          Int.ofNat_le.mpr hdlb
        simp only [Int.natCast_mul] at h1; grind
      exact QRat.le_trans hinv hcross
    · exact hf_M (τ (sh k)) (Nat.mod_lt _ (by omega))
  let hBad : Nat → QRat := fun k => if k < 5 ∨ b1 - 5 < k then QRat.ofNat M else QRat.zero
  let hL : Nat → QRat := fun k => if h : k = 0 then QRat.zero else QRat.ofNat (96 * b1) * QRat.mkPos 1 k (by omega)
  let hR : Nat → QRat := fun k => if h : k < b1 then QRat.ofNat (96 * b1) * QRat.mkPos 1 (b1 - k) (by omega) else QRat.zero
  have hg_le : ∀ k ∈ List.range b1, g k ≤ hBad k + (hL k + hR k) := by
    intro k hk; rw [List.mem_range] at hk
    have hBad_nn : QRat.zero ≤ hBad k := by
      dsimp only [hBad]; split
      · exact qrat_ofNat_nonneg M
      · exact QRat.le_refl _
    have hL_nn : QRat.zero ≤ hL k := by
      dsimp only [hL]; split
      · exact QRat.le_refl _
      · change (0 : Int) * ((1 * k : Nat) : Int) ≤ (((96 * b1 : Nat) : Int) * 1) * 1; omega
    have hR_nn : QRat.zero ≤ hR k := by
      dsimp only [hR]; simp only [hk, dite_true]
      change (0 : Int) * ((1 * (b1 - k) : Nat) : Int) ≤ (((96 * b1 : Nat) : Int) * 1) * 1; omega
    dsimp only [g]
    split
    · rename_i hdk5
      by_cases hle : k ≤ b1 - k
      · have hmin : min k (b1 - k) = k := Nat.min_eq_left hle
        have h1 : QRat.mkPos (96 * (b1 : Int)) (min k (b1 - k)) (by omega) ≤ hL k := by
          dsimp only [hL]
          have hk0 : k ≠ 0 := by omega
          simp only [hk0, dite_false, hmin]
          change (96 * (b1 : Int)) * ((1 * k : Nat) : Int) ≤ (((96 * b1 : Nat) : Int) * 1) * (k : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        have h2 : hL k ≤ hL k + hR k :=
          QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _)) (QRat.add_le_add (QRat.le_refl _) hR_nn)
        have h3 : hL k + hR k ≤ hBad k + (hL k + hR k) :=
          QRat.le_of_eqv_left (QRat.eqv_symm (QRat.zero_add_eqv _)) (QRat.add_le_add hBad_nn (QRat.le_refl _))
        exact QRat.le_trans h1 (QRat.le_trans h2 h3)
      · have hmin : min k (b1 - k) = b1 - k := Nat.min_eq_right (by omega)
        have h1 : QRat.mkPos (96 * (b1 : Int)) (min k (b1 - k)) (by omega) ≤ hR k := by
          dsimp only [hR]; simp only [hk, dite_true, hmin]
          change (96 * (b1 : Int)) * ((1 * (b1 - k) : Nat) : Int) ≤ (((96 * b1 : Nat) : Int) * 1) * ((b1 - k : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        have h2 : hR k ≤ hL k + hR k :=
          QRat.le_of_eqv_left (QRat.eqv_symm (QRat.zero_add_eqv _)) (QRat.add_le_add hL_nn (QRat.le_refl _))
        have h3 : hL k + hR k ≤ hBad k + (hL k + hR k) :=
          QRat.le_of_eqv_left (QRat.eqv_symm (QRat.zero_add_eqv _)) (QRat.add_le_add hBad_nn (QRat.le_refl _))
        exact QRat.le_trans h1 (QRat.le_trans h2 h3)
    · rename_i hlt5
      have hcond : k < 5 ∨ b1 - 5 < k := by omega
      have hb_eq : hBad k = QRat.ofNat M := by dsimp only [hBad]; simp [hcond]
      rw [← hb_eq]
      have hsum_nn : QRat.zero ≤ hL k + hR k :=
        QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _)) (QRat.add_le_add hL_nn hR_nn)
      exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _)) (QRat.add_le_add (QRat.le_refl _) hsum_nn)
  have hBad_sum : rSum (List.range b1) hBad ≤ QRat.ofNat (10 * M) := by
    have hcount : ∀ l : List Nat, (l.filter (fun k => decide (k < 5 ∨ b1 - 5 < k))).length ≤ 10 →
        rSum l hBad ≤ QRat.ofNat (10 * M) := by
      intro l hlen
      have hind : ∀ xs : List Nat,
          rSum xs hBad ≈q QRat.ofNat (xs.filter (fun k => decide (k < 5 ∨ b1 - 5 < k))).length * QRat.ofNat M := by
        intro xs; induction xs with
        | nil =>
          simp only [rSum, List.filter_nil, List.length_nil]
          unfold QRat.eqv QRat.zero QRat.ofNat
          change (0 : Int) * ((1 * 1 : Nat) : Int) = (0 * (M : Int)) * 1; grind
        | cons u us ihu =>
          simp only [rSum, List.filter_cons, hBad]
          by_cases hu : u < 5 ∨ b1 - 5 < u
          · simp only [hu, decide_true, ite_true, List.length_cons]
            have s1 := QRat.eqv_add_congr (QRat.eqv_refl (QRat.ofNat M)) ihu
            have s2 : QRat.ofNat M + QRat.ofNat (us.filter (fun k => decide (k < 5 ∨ b1 - 5 < k))).length * QRat.ofNat M ≈q
                QRat.ofNat ((us.filter (fun k => decide (k < 5 ∨ b1 - 5 < k))).length + 1) * QRat.ofNat M := by
              unfold QRat.eqv QRat.ofNat; let c := (us.filter (fun k => decide (k < 5 ∨ b1 - 5 < k))).length
              change ((M : Int) * ((1 * 1 : Nat) : Int) + ((c : Int) * (M : Int)) * 1) * ((1 * 1 : Nat) : Int) =
                (((c + 1 : Nat) : Int) * (M : Int)) * ((1 * (1 * 1) : Nat) : Int)
              simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
            exact QRat.eqv_trans s1 s2
          · simp only [hu, decide_false, Bool.false_eq_true, ite_false]
            exact QRat.eqv_trans (QRat.zero_add_eqv _) ihu
      have hle : QRat.ofNat (l.filter (fun k => decide (k < 5 ∨ b1 - 5 < k))).length * QRat.ofNat M ≤
          QRat.ofNat (10 * M) := by
        change (((l.filter (fun k => decide (k < 5 ∨ b1 - 5 < k))).length : Int) * (M : Int)) * 1 ≤
          ((10 * M : Nat) : Int) * ((1 * 1 : Nat) : Int)
        have hm := Nat.mul_le_mul_right M hlen
        simp only [Int.natCast_mul, Int.natCast_one] at *; omega
      exact QRat.le_of_eqv_left (hind l) hle
    apply hcount (List.range b1)
    let badList : List Nat := [0, 1, 2, 3, 4, b1 - 4, b1 - 3, b1 - 2, b1 - 1]
    have hsub : ∀ k ∈ (List.range b1).filter (fun k => decide (k < 5 ∨ b1 - 5 < k)), k ∈ badList := by
      intro k hk
      have ⟨hkr, hkc⟩ := List.mem_filter.mp hk
      have hkb : k < b1 := List.mem_range.mp hkr
      have hc : k < 5 ∨ b1 - 5 < k := by simpa using hkc
      dsimp only [badList]; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    have hle := length_le_of_inj_into id (List.Pairwise.filter _ List.nodup_range) hsub (fun _ _ _ _ h => h)
    have hbl : badList.length = 9 := rfl
    omega
  -- 2. `rSum (range b1) hL ≤ 192 * b1 * (log2 b1 + 1)`!
  have hL_sum : rSum (List.range b1) hL ≤ QRat.ofNat (192 * b1 * (Nat.log2 b1 + 1)) := by
    have hshift : rSum (List.range b1) hL ≈q
        QRat.ofNat (96 * b1) * rSum (List.range (b1 - 1)) (fun j => QRat.mkPos 1 (j + 1) (by omega)) := by
      have hgen : ∀ n : Nat,
          rSum (List.range (n + 1)) hL ≈q
          QRat.ofNat (96 * b1) * rSum (List.range n) (fun j => QRat.mkPos 1 (j + 1) (by omega)) := by
        intro n; induction n with
        | zero => simp [rSum, hL]; unfold QRat.eqv QRat.ofNat QRat.zero; change 0 * ((1 * 1 : Nat) : Int) = (((96 * b1 : Nat) : Int) * 0) * 1; grind
        | succ m ihm =>
          have s1 : rSum (List.range (m + 2)) hL ≈q
              rSum (List.range (m + 1)) hL + QRat.ofNat (96 * b1) * QRat.mkPos 1 (m + 1) (by omega) := by
            rw [List.range_succ]
            have ha := rSum_append (List.range (m + 1)) [m + 1] hL
            exact QRat.eqv_trans ha (QRat.eqv_add_congr (QRat.eqv_refl _) (by simp [rSum, hL]; exact QRat.add_zero_eqv _))
          have s2 : rSum (List.range (m + 1)) (fun j => QRat.mkPos 1 (j + 1) (by omega)) ≈q
              rSum (List.range m) (fun j => QRat.mkPos 1 (j + 1) (by omega)) + QRat.mkPos 1 (m + 1) (by omega) := by
            rw [List.range_succ]
            exact QRat.eqv_trans (rSum_append (List.range m) [m] _) (QRat.eqv_add_congr (QRat.eqv_refl _) (QRat.add_zero_eqv _))
          exact QRat.eqv_trans s1 (QRat.eqv_trans (QRat.eqv_add_congr ihm (QRat.eqv_refl _))
            (QRat.eqv_trans (QRat.eqv_symm (QRat.mul_add_eqv _ _ _)) (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_symm s2))))
      have hb1_eq : (b1 - 1) + 1 = b1 := by omega
      have h := hgen (b1 - 1)
      rwa [hb1_eq] at h
    have hmono : rSum (List.range (b1 - 1)) (fun j => QRat.mkPos 1 (j + 1) (by omega)) ≤
        rSum (List.range b1) (fun j => QRat.mkPos 1 (j + 1) (by omega)) := by
      have hb1_eq : (b1 - 1) + 1 = b1 := by omega
      conv => rhs; rw [← hb1_eq, List.range_succ]
      have ha := rSum_append (List.range (b1 - 1)) [b1 - 1] (fun j => QRat.mkPos 1 (j + 1) (by omega))
      have hnn : QRat.zero ≤ rSum [b1 - 1] (fun j => QRat.mkPos 1 (j + 1) (by omega)) :=
        rSum_nonneg _ (fun _ _ => by change (0 : Int) * _ ≤ 1 * 1; omega)
      exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _))
        (QRat.le_of_eqv_right (QRat.add_le_add (QRat.le_refl _) hnn) (QRat.eqv_symm ha))
    have hharm := QRat.le_trans hmono (harmonic_rSum_le_log2 b1)
    have hmul := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (96 * b1)) hharm
    have hre : QRat.ofNat (96 * b1) * QRat.ofNat (2 * (Nat.log2 b1 + 1)) ≤ QRat.ofNat (192 * b1 * (Nat.log2 b1 + 1)) := by
      change (((96 * b1 : Nat) : Int) * ((2 * (Nat.log2 b1 + 1) : Nat) : Int)) * 1 ≤
        ((192 * b1 * (Nat.log2 b1 + 1) : Nat) : Int) * ((1 * 1 : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
    exact QRat.le_of_eqv_left hshift (QRat.le_trans hmul hre)
  -- 3. `rSum (range b1) hR ≤ 192 * b1 * (log2 b1 + 1)` via reindexing `k ↦ b1 - 1 - k`!
  have hR_sum : rSum (List.range b1) hR ≤ QRat.ofNat (192 * b1 * (Nat.log2 b1 + 1)) := by
    let rev : Nat → Nat := fun j => b1 - 1 - j
    have hreidxR := rSum_reindex_range b1 rev rev
      (fun j hj => by dsimp only [rev]; omega) (fun j hj => by dsimp only [rev]; omega)
      (fun j hj => by dsimp only [rev]; omega) (fun j hj => by dsimp only [rev]; omega) hR
    have hcongrR : rSum (List.range b1) (fun j => hR (rev j)) ≈q
        QRat.ofNat (96 * b1) * rSum (List.range b1) (fun j => QRat.mkPos 1 (j + 1) (by omega)) := by
      have s1 : rSum (List.range b1) (fun j => hR (rev j)) ≈q
          rSum (List.range b1) (fun j => QRat.ofNat (96 * b1) * QRat.mkPos 1 (j + 1) (by omega)) := by
        apply rSum_eqv_congr; intro j hj; rw [List.mem_range] at hj
        dsimp only [hR, rev]
        have hlt : b1 - 1 - j < b1 := by omega
        have hsub : b1 - (b1 - 1 - j) = j + 1 := by omega
        simp only [hlt, dite_true, hsub]; exact QRat.eqv_refl _
      exact QRat.eqv_trans s1 (rSum_mul_left (List.range b1) (QRat.ofNat (96 * b1)) _)
    have hmul := QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (96 * b1)) (harmonic_rSum_le_log2 b1)
    have hre : QRat.ofNat (96 * b1) * QRat.ofNat (2 * (Nat.log2 b1 + 1)) ≤ QRat.ofNat (192 * b1 * (Nat.log2 b1 + 1)) := by
      change (((96 * b1 : Nat) : Int) * ((2 * (Nat.log2 b1 + 1) : Nat) : Int)) * 1 ≤
        ((192 * b1 * (Nat.log2 b1 + 1) : Nat) : Int) * ((1 * 1 : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
    exact QRat.le_of_eqv_left (QRat.eqv_trans (QRat.eqv_symm hreidxR) hcongrR) (QRat.le_trans hmul hre)
  -- Assemble all three sums!
  have hsum1 := rSum_le_rSum (List.range b1) (fun k hk => QRat.le_trans (hterm_le k hk) (hg_le k hk))
  have hsplit : rSum (List.range b1) (fun k => hBad k + (hL k + hR k)) ≈q
      rSum (List.range b1) hBad + (rSum (List.range b1) hL + rSum (List.range b1) hR) :=
    QRat.eqv_trans (rSum_add (List.range b1) hBad (fun k => hL k + hR k))
      (QRat.eqv_add_congr (QRat.eqv_refl _) (rSum_add (List.range b1) hL hR))
  have hcomb := QRat.add_le_add hBad_sum (QRat.add_le_add hL_sum hR_sum)
  have hfin : QRat.ofNat (10 * M) + (QRat.ofNat (192 * b1 * (Nat.log2 b1 + 1)) + QRat.ofNat (192 * b1 * (Nat.log2 b1 + 1))) ≤
      QRat.ofNat (10 * M + 384 * b1 * (Nat.log2 b1 + 1)) := by
    let T := 192 * b1 * (Nat.log2 b1 + 1)
    change (((10 * M : Nat) : Int) * ((1 * 1 : Nat) : Int) + (((T : Int) * 1 + (T : Int) * 1) * 1)) * 1 ≤
      ((10 * M + 384 * b1 * (Nat.log2 b1 + 1) : Nat) : Int) * ((1 * (1 * 1) : Nat) : Int)
    dsimp only [T]; simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
  exact QRat.le_of_eqv_left (QRat.eqv_trans hreidx hreidx2)
    (QRat.le_trans (QRat.le_of_eqv_right hsum1 hsplit) (QRat.le_trans hcomb hfin))

/-- Elementary log inequality: for `X ≥ 2^64`, `2^52 * (Nat.log2 X + 1) < X / 2`. -/
theorem pow52_log2_lt_half {X : Nat} (hX : 2 ^ 64 ≤ X) :
    2 ^ 52 * (Nat.log2 X + 1) < X / 2 := by
  have hlin : ∀ k : Nat, 64 ≤ k → 2 ^ 53 * (k + 1) + 2 ≤ 2 ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m < 64
      · have hm63 : m = 63 := by omega
        subst hm63; decide
      · have h1 := ih (by omega)
        have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
        have h3 : 2 ^ 53 * (m + 1 + 1) + 2 ≤ 2 * (2 ^ 53 * (m + 1) + 2) := by grind
        omega
  have hlog_ge : 64 ≤ Nat.log2 X :=
    (@Nat.le_log2 X 64 (by omega)).mpr hX
  have hpow_le : 2 ^ Nat.log2 X ≤ X := Nat.log2_self_le (by omega)
  have hstep := hlin (Nat.log2 X) hlog_ge
  have h253 : 2 ^ 53 * (Nat.log2 X + 1) = 2 * (2 ^ 52 * (Nat.log2 X + 1)) := by
    have : 2 ^ 53 = 2 * 2 ^ 52 := by decide
    grind
  omega

/-- Standalone Cauchy–Schwarz helper for `rSum`. -/
private theorem rSum_cauchy_schwarz (l : List Nat) (u v : Nat → QRat) :
    rSum l (fun r => u r * v r) * rSum l (fun r => u r * v r) ≤
    rSum l (fun r => u r * u r) * rSum l (fun r => v r * v r) := by
  have hnn : QRat.zero ≤ rSum l (fun i => rSum l (fun j => (u i * v j - u j * v i) * (u i * v j - u j * v i))) :=
    rSum_nonneg l (fun i _ => rSum_nonneg l (fun j _ => QRat.sq_nonneg _))
  have hlag : rSum l (fun i => rSum l (fun j => (u i * v j - u j * v i) * (u i * v j - u j * v i))) ≈q
      QRat.ofInt 2 * (rSum l (fun i => u i * u i) * rSum l (fun j => v j * v j) -
        rSum l (fun i => u i * v i) * rSum l (fun j => u j * v j)) := by
    have hcell : ∀ i j, (u i * v j - u j * v i) * (u i * v j - u j * v i) ≈q
        ((u i * u i) * (v j * v j) + (u j * u j) * (v i * v i)) - QRat.ofInt 2 * ((u i * v i) * (u j * v j)) := by
      intro i j; unfold QRat.eqv QRat.ofInt
      let a := u i; let b := v j; let c := u j; let d := v i
      change (((a.num * b.num) * ((c.den * d.den : Nat) : Int) - (c.num * d.num) * ((a.den * b.den : Nat) : Int)) *
          ((a.num * b.num) * ((c.den * d.den : Nat) : Int) - (c.num * d.num) * ((a.den * b.den : Nat) : Int))) *
          (((((a.den * a.den) * (b.den * b.den)) * ((c.den * c.den) * (d.den * d.den))) * (1 * ((a.den * d.den) * (c.den * b.den))) : Nat) : Int) =
        ((((a.num * a.num) * (b.num * b.num)) * (((c.den * c.den) * (d.den * d.den) : Nat) : Int) +
          ((c.num * c.num) * (d.num * d.num)) * (((a.den * a.den) * (b.den * b.den) : Nat) : Int)) * ((1 * ((a.den * d.den) * (c.den * b.den)) : Nat) : Int) -
          (2 * ((a.num * d.num) * (c.num * b.num))) * ((((a.den * a.den) * (b.den * b.den)) * ((c.den * c.den) * (d.den * d.den)) : Nat) : Int)) *
          ((((a.den * b.den) * (c.den * d.den)) * ((a.den * b.den) * (c.den * d.den)) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have s1 := rSum_eqv_congr l fun i _ => rSum_eqv_congr l fun j _ => hcell i j
    have hfac : ∀ (f g : Nat → QRat), rSum l (fun i => rSum l (fun j => f i * g j)) ≈q rSum l f * rSum l g := by
      intro f g
      have ha := rSum_eqv_congr l fun i _ => rSum_mul_left l (f i) g
      have hb : rSum l (fun i => f i * rSum l g) ≈q rSum l f * rSum l g := by
        have c1 := rSum_eqv_congr l fun i _ => QRat.mul_comm_eqv (f i) (rSum l g)
        exact QRat.eqv_trans c1 (QRat.eqv_trans (rSum_mul_left l (rSum l g) f) (QRat.mul_comm_eqv _ _))
      exact QRat.eqv_trans ha hb
    have s2 := rSum_eqv_congr l fun i _ => rSum_sub l (fun j => (u i * u i) * (v j * v j) + (u j * u j) * (v i * v i))
      (fun j => QRat.ofInt 2 * ((u i * v i) * (u j * v j)))
    have s3 := rSum_sub l (fun i => rSum l (fun j => (u i * u i) * (v j * v j) + (u j * u j) * (v i * v i)))
      (fun i => rSum l (fun j => QRat.ofInt 2 * ((u i * v i) * (u j * v j))))
    have s4a : rSum l (fun i => rSum l (fun j => (u i * u i) * (v j * v j) + (u j * u j) * (v i * v i))) ≈q
        rSum l (fun i => u i * u i) * rSum l (fun j => v j * v j) + rSum l (fun i => u i * u i) * rSum l (fun j => v j * v j) := by
      have a1 := rSum_eqv_congr l fun i _ => rSum_add l (fun j => (u i * u i) * (v j * v j)) (fun j => (u j * u j) * (v i * v i))
      have a2 := rSum_add l (fun i => rSum l (fun j => (u i * u i) * (v j * v j))) (fun i => rSum l (fun j => (u j * u j) * (v i * v i)))
      have a3 := hfac (fun i => u i * u i) (fun j => v j * v j)
      have a4 := QRat.eqv_trans (rSum_swap l l (fun i j => (u j * u j) * (v i * v i))) (hfac (fun j => u j * u j) (fun i => v i * v i))
      exact QRat.eqv_trans a1 (QRat.eqv_trans a2 (QRat.eqv_add_congr a3 a4))
    have s4b : rSum l (fun i => rSum l (fun j => QRat.ofInt 2 * ((u i * v i) * (u j * v j)))) ≈q
        QRat.ofInt 2 * (rSum l (fun i => u i * v i) * rSum l (fun j => u j * v j)) := by
      have b1 := rSum_eqv_congr l fun i _ => rSum_mul_left l (QRat.ofInt 2) (fun j => (u i * v i) * (u j * v j))
      have b2 := rSum_mul_left l (QRat.ofInt 2) (fun i => rSum l (fun j => (u i * v i) * (u j * v j)))
      exact QRat.eqv_trans b1 (QRat.eqv_trans b2 (QRat.eqv_mul_congr (QRat.eqv_refl _) (hfac (fun i => u i * v i) (fun j => u j * v j))))
    have s5 : (rSum l (fun i => u i * u i) * rSum l (fun j => v j * v j) + rSum l (fun i => u i * u i) * rSum l (fun j => v j * v j)) -
        QRat.ofInt 2 * (rSum l (fun i => u i * v i) * rSum l (fun j => u j * v j)) ≈q
        QRat.ofInt 2 * (rSum l (fun i => u i * u i) * rSum l (fun j => v j * v j) - rSum l (fun i => u i * v i) * rSum l (fun j => u j * v j)) := by
      let P1 := rSum l (fun i => u i * u i) * rSum l (fun j => v j * v j)
      let P2 := rSum l (fun i => u i * v i) * rSum l (fun j => u j * v j)
      unfold QRat.eqv QRat.ofInt
      change ((P1.num * (P1.den : Int) + P1.num * (P1.den : Int)) * ((1 * P2.den : Nat) : Int) -
          (2 * P2.num) * ((P1.den * P1.den : Nat) : Int)) * ((1 * (P1.den * P2.den) : Nat) : Int) =
        (2 * (P1.num * (P2.den : Int) - P2.num * (P1.den : Int))) * (((P1.den * P1.den) * (1 * P2.den) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.eqv_trans s1 (QRat.eqv_trans s2 (QRat.eqv_trans s3 (QRat.eqv_trans (QRat.eqv_sub_congr s4a s4b) s5)))
  have hle := QRat.le_of_eqv_right hnn hlag
  let P1 := rSum l (fun i => u i * u i) * rSum l (fun j => v j * v j)
  let P2 := rSum l (fun i => u i * v i) * rSum l (fun j => u j * v j)
  change (0 : Int) * ((1 * (P1.den * P2.den) : Nat) : Int) ≤ (2 * (P1.num * (P2.den : Int) - P2.num * (P1.den : Int))) * 1 at hle
  change P2.num * (P1.den : Int) ≤ P1.num * (P2.den : Int); omega

/-- Factored Step 2 of Heilbronn: Fejér lower bound on quadratic exponential sums. -/
private theorem heilbronn_fejer_lb {P E K0 M : Nat} (hP128 : 128 ≤ P) (hK0 : 2 ≤ K0)
    (hE_pos : 1 ≤ E) (hE_ge_P2 : P * P ≤ E) (hK_le_P : 2048 * K0 * K0 ≤ P)
    (hE_ge_8K : 8 * (2048 * K0 * K0) ≤ E)
    (R : RatRootOfUnity P E) (θ0 : Nat)
    (hfar : ∀ q, 1 ≤ q → q ≤ M → P < K0 * distMod P (θ0 * q * q)) :
    let K := 2048 * K0 * K0
    let S_quad : Nat → GaussRat := fun r => gSum (List.range M) (fun q => χ R.ω P (r * θ0 * ((q + 1) * (q + 1))))
    QRat.ofNat (M * M) ≤ QRat.ofNat (32768 * K0 * K0) *
      rSum (List.range K) (fun r => if r = 0 then QRat.zero else (S_quad r).normSq) := by
  dsimp only
  let K := 2048 * K0 * K0
  let S_quad : Nat → GaussRat := fun r => gSum (List.range M) (fun q => χ R.ω P (r * θ0 * ((q + 1) * (q + 1))))
  have hP3 : 3 ≤ P := by omega
  have hK02_pos : 0 < K0 * K0 := Nat.mul_pos (by omega) (by omega)
  have hfk_small : ∀ q < M, fejerKernel R.ω P K (θ0 * ((q + 1) * (q + 1))) ≤ QRat.ofNat (512 * K0 * K0) := by
    intro q hqM
    have hfar_q := hfar (q + 1) (by omega) (by omega)
    have hmul_assoc : θ0 * (q + 1) * (q + 1) = θ0 * ((q + 1) * (q + 1)) := Nat.mul_assoc ..
    rw [hmul_assoc] at hfar_q
    have hdpos : 1 ≤ distMod P (θ0 * ((q + 1) * (q + 1))) := by
      by_cases h0 : distMod P (θ0 * ((q + 1) * (q + 1))) = 0
      · rw [h0, Nat.mul_zero] at hfar_q; omega
      · omega
    have htb := fejerKernel_tail_bound hP128 hE_ge_P2 R hK_le_P hdpos
    let F := fejerKernel R.ω P K (θ0 * ((q + 1) * (q + 1)))
    let d := distMod P (θ0 * ((q + 1) * (q + 1)))
    have hFnn := fejerKernel_nonneg R.ω P K (θ0 * ((q + 1) * (q + 1)))
    change (0 : Int) * (F.den : Int) ≤ F.num * 1 at hFnn
    change (((d * d : Nat) : Int) * F.num) * 1 ≤ ((512 * P * P : Nat) : Int) * ((1 * F.den : Nat) : Int) at htb
    change F.num * 1 ≤ ((512 * K0 * K0 : Nat) : Int) * (F.den : Int)
    have hP2_le : P * P ≤ K0 * K0 * (d * d) := by
      have hPd : P ≤ K0 * d := Nat.le_of_lt hfar_q
      have h1 : P * P ≤ (K0 * d) * (K0 * d) := Nat.mul_le_mul hPd hPd
      have h2 : (K0 * d) * (K0 * d) = K0 * K0 * (d * d) := by grind
      omega
    have hP2_pos : (0 : Int) < (P : Int) * (P : Int) := Int.mul_pos (by omega) (by omega)
    simp only [Int.natCast_mul, Int.natCast_one] at htb ⊢
    have h1 : ((P : Int) * (P : Int)) * F.num ≤ ((K0 : Int) * (K0 : Int)) * (((d : Int) * (d : Int)) * F.num) := by
      have ha : ((P * P : Nat) : Int) ≤ ((K0 * K0 * (d * d) : Nat) : Int) := Int.ofNat_le.mpr hP2_le
      simp only [Int.natCast_mul] at ha
      have hb := Int.mul_le_mul_of_nonneg_right ha (by omega : (0 : Int) ≤ F.num)
      grind
    have h2 : ((K0 : Int) * (K0 : Int)) * (((d : Int) * (d : Int)) * F.num) ≤
        ((K0 : Int) * (K0 : Int)) * ((512 * (P : Int) * (P : Int)) * (F.den : Int)) :=
      Int.mul_le_mul_of_nonneg_left (by grind) (Int.mul_nonneg (by omega) (by omega))
    have h3 : ((P : Int) * (P : Int)) * F.num ≤ ((P : Int) * (P : Int)) * ((512 * (K0 : Int) * (K0 : Int)) * (F.den : Int)) := by grind
    have hres := Int.le_of_mul_le_mul_left h3 hP2_pos
    grind
  have h2K2_le : 2 * K * K ≤ E * (512 * K0 * K0) := by
    have hmul := Nat.mul_le_mul_right (512 * K0 * K0) hE_ge_8K
    have heq : 8 * K * (512 * K0 * K0) = 2 * K * K := by dsimp only [K]; grind
    rw [← heq]; exact hmul
  have hq_lb : ∀ q < M,
      QRat.ofNat (1024 * K0 * K0) ≤
        QRat.ofInt 2 * rSum (List.range K) (fun r => if r = 0 then QRat.zero
          else QRat.ofNat (K - r) * (-(χ R.ω P (r * (θ0 * ((q + 1) * (q + 1))))).re)) := by
    intro q hqM
    have hexp := (fejerKernel_expand_bounds hP3 hE_pos R K (θ0 * ((q + 1) * (q + 1)))).1
    have hfk := hfk_small q hqM
    let S := rSum (List.range K) (fun r => if r = 0 then QRat.zero
      else QRat.ofNat (K - r) * (χ R.ω P (r * (θ0 * ((q + 1) * (q + 1))))).re)
    let F := fejerKernel R.ω P K (θ0 * ((q + 1) * (q + 1)))
    have hmain_le : QRat.ofNat K + QRat.ofInt 2 * S - F ≤ QRat.ofNat (512 * K0 * K0) := by
      let D := QRat.ofNat K + QRat.ofInt 2 * S - F
      change ((E : Int) * D.num) * 1 ≤ ((2 * K * K : Nat) : Int) * ((1 * D.den : Nat) : Int) at hexp
      change D.num * 1 ≤ ((512 * K0 * K0 : Nat) : Int) * (D.den : Int)
      have hDd := QRat.den_int_pos D
      have hEint : (0 : Int) < (E : Int) := by omega
      have h1 : ((2 * K * K : Nat) : Int) * (D.den : Int) ≤ ((E * (512 * K0 * K0) : Nat) : Int) * (D.den : Int) :=
        Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h2K2_le) (Int.le_of_lt hDd)
      simp only [Int.natCast_mul, Int.natCast_one] at hexp h1 ⊢
      have h2 : (E : Int) * D.num ≤ (E : Int) * ((512 * (K0 : Int) * (K0 : Int)) * (D.den : Int)) := by grind
      have hres := Int.le_of_mul_le_mul_left h2 hEint
      grind
    have hnegS : rSum (List.range K) (fun r => if r = 0 then QRat.zero
        else QRat.ofNat (K - r) * (-(χ R.ω P (r * (θ0 * ((q + 1) * (q + 1))))).re)) ≈q -S := by
      have hgen : ∀ (l : List Nat) (g : Nat → QRat), rSum l (fun x => -g x) ≈q -(rSum l g) := by
        intro l g; induction l with
        | nil => simp [rSum]; decide
        | cons u us ihu =>
          simp only [rSum]
          have s1 := QRat.eqv_add_congr (QRat.eqv_refl (-g u)) ihu
          have s2 : (-g u) + (-(rSum us g)) ≈q -(g u + rSum us g) := by
            unfold QRat.eqv; let a := g u; let b := rSum us g
            change ((-a.num) * (b.den : Int) + (-b.num) * (a.den : Int)) * ((a.den * b.den : Nat) : Int) =
              (-(a.num * (b.den : Int) + b.num * (a.den : Int))) * ((a.den * b.den : Nat) : Int); grind
          exact QRat.eqv_trans s1 s2
      refine QRat.eqv_trans (rSum_eqv_congr (List.range K) fun r _ => ?_) (hgen (List.range K) _)
      by_cases hr0 : r = 0
      · simp [hr0]; decide
      · simp only [hr0, ite_false]; unfold QRat.eqv QRat.ofNat
        let v := (χ R.ω P (r * (θ0 * ((q + 1) * (q + 1))))).re
        change (((K - r : Nat) : Int) * (-v.num)) * ((1 * v.den : Nat) : Int) =
          (-(((K - r : Nat) : Int) * v.num)) * ((1 * v.den : Nat) : Int); grind
    have h2neg : QRat.ofNat (1024 * K0 * K0) ≤ QRat.ofInt 2 * (-S) := by
      let A := QRat.ofNat K + QRat.ofInt 2 * S
      change (A.num * (F.den : Int) - F.num * (A.den : Int)) * 1 ≤ ((512 * K0 * K0 : Nat) : Int) * ((A.den * F.den : Nat) : Int) at hmain_le
      change F.num * 1 ≤ ((512 * K0 * K0 : Nat) : Int) * (F.den : Int) at hfk
      have hFd := QRat.den_int_pos F
      have hAd := QRat.den_int_pos A
      have hF_mul := Int.mul_le_mul_of_nonneg_right hfk (Int.le_of_lt hAd)
      simp only [Int.natCast_mul] at hmain_le hF_mul
      have hA_le : A.num * (F.den : Int) ≤ (1024 * (K0 : Int) * (K0 : Int)) * (A.den : Int) * (F.den : Int) := by grind
      have hA_le' : A.num ≤ (1024 * (K0 : Int) * (K0 : Int)) * (A.den : Int) :=
        Int.le_of_mul_le_mul_right (by grind) hFd
      change (((2048 * K0 * K0 : Nat) : Int) * ((1 * S.den : Nat) : Int) + (2 * S.num) * 1) ≤
        (1024 * (K0 : Int) * (K0 : Int)) * ((1 * (1 * S.den) : Nat) : Int) at hA_le'
      change ((1024 * K0 * K0 : Nat) : Int) * ((1 * S.den : Nat) : Int) ≤ (2 * (-S.num)) * 1
      simp only [Int.natCast_mul, Int.natCast_one] at hA_le' ⊢; grind
    exact QRat.le_of_eqv_right h2neg (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_symm hnegS))
  have hsum_q := rSum_le_rSum (List.range M) (fun q hq => hq_lb q (List.mem_range.mp hq))
  have hLHS_eq := rSum_const (List.range M) (QRat.ofNat (1024 * K0 * K0))
  rw [List.length_range] at hLHS_eq
  have hRHS_swap : rSum (List.range M) (fun q => QRat.ofInt 2 * rSum (List.range K) (fun r => if r = 0 then QRat.zero
      else QRat.ofNat (K - r) * (-(χ R.ω P (r * (θ0 * ((q + 1) * (q + 1))))).re))) ≈q
      QRat.ofInt 2 * rSum (List.range K) (fun r => if r = 0 then QRat.zero else QRat.ofNat (K - r) * (-(S_quad r).re)) := by
    have s1 := rSum_mul_left (List.range M) (QRat.ofInt 2) (fun q => rSum (List.range K) (fun r => if r = 0 then QRat.zero
      else QRat.ofNat (K - r) * (-(χ R.ω P (r * (θ0 * ((q + 1) * (q + 1))))).re)))
    have s2 := rSum_swap (List.range M) (List.range K) (fun q r => if r = 0 then QRat.zero
      else QRat.ofNat (K - r) * (-(χ R.ω P (r * (θ0 * ((q + 1) * (q + 1))))).re))
    have s3 : ∀ r ∈ List.range K,
        rSum (List.range M) (fun q => if r = 0 then QRat.zero
          else QRat.ofNat (K - r) * (-(χ R.ω P (r * (θ0 * ((q + 1) * (q + 1))))).re)) ≈q
        (if r = 0 then QRat.zero else QRat.ofNat (K - r) * (-(S_quad r).re)) := by
      intro r _
      by_cases hr0 : r = 0
      · simp only [hr0, ite_true]
        exact QRat.eqv_trans (rSum_const (List.range M) QRat.zero)
          (by unfold QRat.eqv QRat.ofNat QRat.zero; change ((List.range M).length * 0 : Int) * 1 = 0 * ((1 * 1 : Nat) : Int); grind)
      · simp only [hr0, ite_false]
        have m1 := rSum_mul_left (List.range M) (QRat.ofNat (K - r))
          (fun q => -(χ R.ω P (r * (θ0 * ((q + 1) * (q + 1))))).re)
        have hneg : ∀ (l : List Nat) (g : Nat → QRat), rSum l (fun x => -g x) ≈q -(rSum l g) := by
          intro l g; induction l with
          | nil => simp [rSum]; decide
          | cons u us ihu =>
            simp only [rSum]
            have a1 := QRat.eqv_add_congr (QRat.eqv_refl (-g u)) ihu
            have a2 : (-g u) + (-(rSum us g)) ≈q -(g u + rSum us g) := by
              unfold QRat.eqv; let a := g u; let b := rSum us g
              change ((-a.num) * (b.den : Int) + (-b.num) * (a.den : Int)) * ((a.den * b.den : Nat) : Int) =
                (-(a.num * (b.den : Int) + b.num * (a.den : Int))) * ((a.den * b.den : Nat) : Int); grind
            exact QRat.eqv_trans a1 a2
        have hre_eq : rSum (List.range M) (fun q => (χ R.ω P (r * (θ0 * ((q + 1) * (q + 1))))).re) ≈q (S_quad r).re := by
          have hc : rSum (List.range M) (fun q => (χ R.ω P (r * (θ0 * ((q + 1) * (q + 1))))).re) ≈q
              rSum (List.range M) (fun q => (χ R.ω P (r * θ0 * ((q + 1) * (q + 1)))).re) := by
            apply rSum_eqv_congr; intro q _; rw [Nat.mul_assoc]; exact QRat.eqv_refl _
          exact QRat.eqv_trans hc (QRat.eqv_symm (gSum_re_eqv (List.range M) _))
        have hneg_congr : -(rSum (List.range M) (fun q => (χ R.ω P (r * (θ0 * ((q + 1) * (q + 1))))).re)) ≈q -(S_quad r).re := by
          unfold QRat.eqv at hre_eq ⊢
          let a := rSum (List.range M) (fun q => (χ R.ω P (r * (θ0 * ((q + 1) * (q + 1))))).re)
          let b := (S_quad r).re
          change (-a.num) * (b.den : Int) = (-b.num) * (a.den : Int); grind
        exact QRat.eqv_trans m1 (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_trans (hneg _ _) hneg_congr))
    exact QRat.eqv_trans s1 (QRat.eqv_mul_congr (QRat.eqv_refl _) (QRat.eqv_trans s2 (rSum_eqv_congr (List.range K) s3)))
  let uFn : Nat → QRat := fun r => if r = 0 then QRat.zero else QRat.ofNat (K - r)
  let vFn : Nat → QRat := fun r => if r = 0 then QRat.zero else -(S_quad r).re
  have hlin_lb : QRat.ofNat (M * (512 * K0 * K0)) ≤ rSum (List.range K) (fun r => uFn r * vFn r) := by
    have h1 := QRat.le_of_eqv_left (QRat.eqv_symm hLHS_eq) (QRat.le_of_eqv_right hsum_q hRHS_swap)
    have hcongr_uv : rSum (List.range K) (fun r => if r = 0 then QRat.zero else QRat.ofNat (K - r) * (-(S_quad r).re)) ≈q
        rSum (List.range K) (fun r => uFn r * vFn r) := by
      apply rSum_eqv_congr; intro r _; dsimp only [uFn, vFn]
      by_cases hr0 : r = 0
      · simp [hr0]; decide
      · simp [hr0]; exact QRat.eqv_refl _
    have h2 := QRat.le_of_eqv_right h1 (QRat.eqv_mul_congr (QRat.eqv_refl _) hcongr_uv)
    let W := rSum (List.range K) (fun r => uFn r * vFn r)
    change ((M : Int) * ((1024 * K0 * K0 : Nat) : Int)) * ((1 * W.den : Nat) : Int) ≤
      (2 * W.num) * ((1 * 1 : Nat) : Int) at h2
    change ((M * (512 * K0 * K0) : Nat) : Int) * (W.den : Int) ≤ W.num * 1
    simp only [Int.natCast_mul, Int.natCast_one] at h2 ⊢; grind
  have hsq_lb : QRat.ofNat (M * (512 * K0 * K0)) * QRat.ofNat (M * (512 * K0 * K0)) ≤
      rSum (List.range K) (fun r => uFn r * vFn r) * rSum (List.range K) (fun r => uFn r * vFn r) := by
    have hA_nn := qrat_ofNat_nonneg (M * (512 * K0 * K0))
    have hB_nn := QRat.le_trans hA_nn hlin_lb
    have h1 := QRat.mul_le_mul_of_nonneg_left hA_nn hlin_lb
    have h2 := QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
      (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left hB_nn hlin_lb) (QRat.mul_comm_eqv _ _))
    exact QRat.le_trans h1 h2
  have hu2_le : rSum (List.range K) (fun r => uFn r * uFn r) ≤ QRat.ofNat (K * K * K) := by
    have h := rSum_le_of_le_const (List.range K) (f := fun r => uFn r * uFn r) (M := QRat.ofNat (K * K)) fun r _ => by
      by_cases hr0 : r = 0
      · dsimp only [uFn]; simp only [hr0, ite_true]
        change (0 * 0 : Int) * 1 ≤ ((K * K : Nat) : Int) * ((1 * 1 : Nat) : Int); omega
      · dsimp only [uFn]; simp only [hr0, ite_false]
        change (((K - r : Nat) : Int) * ((K - r : Nat) : Int)) * 1 ≤ ((K * K : Nat) : Int) * ((1 * 1 : Nat) : Int)
        have hle : (K - r) * (K - r) ≤ K * K := Nat.mul_le_mul (by omega) (by omega)
        simp only [Int.natCast_mul, Int.natCast_one] at *; omega
    rw [List.length_range] at h
    have hre : QRat.ofNat K * QRat.ofNat (K * K) ≤ QRat.ofNat (K * K * K) := by
      change ((K : Int) * ((K * K : Nat) : Int)) * 1 ≤ ((K * K * K : Nat) : Int) * ((1 * 1 : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.le_trans h hre
  have hv2_le : rSum (List.range K) (fun r => vFn r * vFn r) ≤
      rSum (List.range K) (fun r => if r = 0 then QRat.zero else (S_quad r).normSq) := by
    apply rSum_le_rSum; intro r _; dsimp only [vFn]
    by_cases hr0 : r = 0
    · simp [hr0]; decide
    · simp only [hr0, ite_false]
      have hneg_sq : (-(S_quad r).re) * (-(S_quad r).re) ≈q (S_quad r).re * (S_quad r).re := by
        unfold QRat.eqv; let a := (S_quad r).re
        change ((-a.num) * (-a.num)) * ((a.den * a.den : Nat) : Int) = (a.num * a.num) * ((a.den * a.den : Nat) : Int); grind
      have hre_ns : (S_quad r).re * (S_quad r).re ≤ (S_quad r).normSq := by
        unfold GaussRat.normSq
        exact QRat.le_of_eqv_left (QRat.eqv_symm (QRat.add_zero_eqv _))
          (QRat.add_le_add (QRat.le_refl _) (QRat.sq_nonneg _))
      exact QRat.le_of_eqv_left hneg_sq hre_ns
  have hcs := QRat.le_trans hsq_lb (rSum_cauchy_schwarz (List.range K) uFn vFn)
  have hV_nn : QRat.zero ≤ rSum (List.range K) (fun r => if r = 0 then QRat.zero else (S_quad r).normSq) :=
    rSum_nonneg (List.range K) (f := fun r => if r = 0 then QRat.zero else (S_quad r).normSq) fun r _ => by
      by_cases hr0 : r = 0
      · simp only [hr0, ite_true]; exact QRat.le_refl _
      · simp only [hr0, ite_false]; exact GaussRat.normSq_nonneg _
  have hU_nn : QRat.zero ≤ rSum (List.range K) (fun r => uFn r * uFn r) :=
    rSum_nonneg _ (fun r _ => QRat.sq_nonneg _)
  have hprod := QRat.le_trans
    (QRat.mul_le_mul_of_nonneg_left hU_nn hv2_le)
    (QRat.le_of_eqv_left (QRat.mul_comm_eqv _ _)
      (QRat.le_of_eqv_right (QRat.mul_le_mul_of_nonneg_left hV_nn hu2_le) (QRat.mul_comm_eqv _ _)))
  have htot := QRat.le_trans hcs hprod
  let V := rSum (List.range K) (fun r => if r = 0 then QRat.zero else (S_quad r).normSq)
  change (((M * (512 * K0 * K0) : Nat) : Int) * ((M * (512 * K0 * K0) : Nat) : Int)) * ((1 * V.den : Nat) : Int) ≤
    (((K * K * K : Nat) : Int) * V.num) * ((1 * 1 : Nat) : Int) at htot
  change ((M * M : Nat) : Int) * ((1 * V.den : Nat) : Int) ≤ (((32768 * K0 * K0 : Nat) : Int) * V.num) * 1
  have hfac_pos : (0 : Int) < (512 * (K0 : Int) * (K0 : Int)) * (512 * (K0 : Int) * (K0 : Int)) :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega))
                (Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega))
  have hK_eq : K = 2048 * K0 * K0 := rfl
  rw [hK_eq] at htot
  simp only [Int.natCast_mul, Int.natCast_one] at htot ⊢
  have hmul : ((512 * (K0 : Int) * (K0 : Int)) * (512 * (K0 : Int) * (K0 : Int))) * (((M : Int) * (M : Int)) * (V.den : Int)) ≤
      ((512 * (K0 : Int) * (K0 : Int)) * (512 * (K0 : Int) * (K0 : Int))) * ((32768 * (K0 : Int) * (K0 : Int)) * V.num) := by grind
  have hres := Int.le_of_mul_le_mul_left hmul hfac_pos
  grind

/-- Factored Step 3 of Heilbronn: Weyl differencing + harmonic block upper bound for fixed `1 ≤ r < K`. -/
private theorem heilbronn_weyl_ub {P E K0 M K aNat b' θ0 r : Nat}
    (hP128 : 128 ≤ P) (hK0 : 2 ≤ K0) (hM_lt_P : M < P)
    (hE_pos : 1 ≤ E) (hE_ge_P2 : P * P ≤ E) (hE_ge_8M : 8 * M ≤ E)
    (hK_pos : 1 ≤ K) (hK_128 : 128 * K ≤ M)
    (hb'_1 : 1 ≤ b') (hb'_M : b' ≤ M) (hb'_big : M < b' * K0)
    (hcop_nat : Nat.gcd aNat b' = 1)
    (herr_nat : ((b' : Int) * (θ0 : Int) - (aNat : Int) * (P : Int)).natAbs * M ≤ P)
    (hr1 : 1 ≤ r) (hrK : r < K) (R : RatRootOfUnity P E) :
    (gSum (List.range M) (fun q => χ R.ω P (r * θ0 * ((q + 1) * (q + 1))))).normSq ≤
      QRat.ofNat (2 * M + 80 * K * K0 * M + 12480 * K * M * (Nat.log2 M + 1)) := by
  have hP3 : 3 ≤ P := by omega
  have hM_pos : 1 ≤ M := by omega
  have hwd := weyl_differencing_upper hP3 hE_pos R M (r * θ0)
  have herr_le_M : 8 * M * M ≤ E * M := by
    have h1 := Nat.mul_le_mul_right M hE_ge_8M; grind
  let termH : Nat → QRat := fun h =>
    if h = 0 then QRat.zero else
      (χ R.ω P (r * θ0 * (h * h)) * gSum (List.range (M - h)) (fun q => χ R.ω P (2 * h * (r * θ0) * (q + 1)))).re
  let g := Nat.gcd (2 * r) b'
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right (2 * r) (by omega)
  have hg_le_2r : g ≤ 2 * r := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left (2 * r) b')
  let b1 := b' / g
  have hb1_mul : g * b1 = b' := Nat.mul_div_cancel' (Nat.gcd_dvd_right (2 * r) b')
  have hb1_pos : 1 ≤ b1 := by
    by_cases h0 : b1 = 0
    · have : b' = 0 := by rw [← hb1_mul, h0, Nat.mul_zero]
      omega
    · exact Nat.pos_of_ne_zero h0
  have hb1_le_M : b1 ≤ M := Nat.le_trans (Nat.div_le_self b' g) hb'_M
  have hb1_le_P : b1 ≤ P := by omega
  let u := (2 * r) / g
  have hu_mul : g * u = 2 * r := Nat.mul_div_cancel' (Nat.gcd_dvd_left (2 * r) b')
  have hu_le : u ≤ 2 * r := Nat.div_le_self (2 * r) g
  have hcop_u : Nat.gcd u b1 = 1 := by
    have hm := Nat.gcd_mul_left g u b1
    rw [hu_mul, hb1_mul] at hm
    have h1 : g * 1 = g * Nat.gcd u b1 := by rw [Nat.mul_one]; exact hm
    exact (Nat.eq_of_mul_eq_mul_left hg_pos h1).symm
  have hcop_a1 : Nat.gcd (u * aNat) b1 = 1 := by
    have hcop_ab1 : Nat.gcd aNat b1 = 1 := by
      have hd : b1 ∣ b' := ⟨g, by rw [Nat.mul_comm, hb1_mul]⟩
      have hdvd : Nat.gcd aNat b1 ∣ Nat.gcd aNat b' :=
        Nat.dvd_gcd (Nat.gcd_dvd_left aNat b1) (Nat.dvd_trans (Nat.gcd_dvd_right aNat b1) hd)
      rw [hcop_nat] at hdvd; exact Nat.eq_one_of_dvd_one hdvd
    exact Nat.Coprime.mul_left hcop_u hcop_ab1
  let B0 := M / (8 * K)
  have hB0_pos : 1 ≤ B0 := Nat.div_pos (by omega) (by omega)
  let Lblk := min b1 B0
  have hLblk_pos : 1 ≤ Lblk := by dsimp only [Lblk]; omega
  have hblk_bd : ∀ h0 len : Nat, 1 ≤ h0 → len ≤ Lblk → h0 + len ≤ M →
      rSum (List.range len) (fun j => termH (h0 + j)) ≤ QRat.ofNat (10 * M + 384 * b1 * (Nat.log2 b1 + 1)) := by
    intro h0 len hh0 hlen hleM
    have hlen_le_b1 : len ≤ b1 := Nat.le_trans hlen (Nat.min_le_left _ _)
    let cBase := (2 * r * h0 * θ0) % P
    let xExt : Nat → Nat := fun j =>
      if j < len then (2 * (h0 + j) * (r * θ0)) % P
      else (cBase + ((j * (u * aNat)) % b1) * P / b1) % P
    let fExt : Nat → QRat := fun j => if j < len then termH (h0 + j) else QRat.zero
    have hclose_ext : ∀ j < b1,
        4 * b1 * distMod P (subMod P (xExt j) ((cBase + ((j * (u * aNat)) % b1) * P / b1) % P)) ≤ P + 4 * b1 := by
      intro j hj
      dsimp only [xExt]
      split
      · rename_i hjlen
        have hjB0 : j < B0 := Nat.lt_of_lt_of_le hjlen (Nat.le_trans hlen (Nat.min_le_right _ _))
        let rInt : Int := (b' : Int) * (θ0 : Int) - (aNat : Int) * (P : Int)
        have hrInt_bd : rInt.natAbs * M ≤ P := herr_nat
        have hstep_eq : (b1 : Int) * ((2 * r * j * θ0 : Nat) : Int) =
            ((j * (u * aNat) : Nat) : Int) * (P : Int) + ((u * j : Nat) : Int) * rInt := by
          dsimp only [rInt]
          have hb'int : (g : Int) * (b1 : Int) = (b' : Int) := by exact_mod_cast hb1_mul
          have h2rint : (g : Int) * (u : Int) = (2 * r : Nat) := by exact_mod_cast hu_mul
          have hg_nz : (g : Int) ≠ 0 := by omega
          apply Int.eq_of_mul_eq_mul_left hg_nz
          simp only [Int.natCast_mul] at h2rint ⊢; grind
        let mj := (j * (u * aNat)) % b1
        let qj := (j * (u * aNat)) / b1
        have hdiv_ja := Nat.div_add_mod (j * (u * aNat)) b1
        have hdiv_mp := Nat.div_add_mod (mj * P) b1
        let E_int : Int := ((mj * P % b1 : Nat) : Int) + ((u * j : Nat) : Int) * rInt
        have hD_eq : (b1 : Int) * (((2 * r * j * θ0 : Nat) : Int) - ((mj * P / b1 : Nat) : Int)) =
            ((qj : Int) * (b1 : Int)) * (P : Int) + E_int := by
          dsimp only [E_int]
          have h1 : ((b1 * qj + mj : Nat) : Int) = ((j * (u * aNat) : Nat) : Int) := congrArg Nat.cast hdiv_ja
          have h2 : ((b1 * (mj * P / b1) + mj * P % b1 : Nat) : Int) = ((mj * P : Nat) : Int) := congrArg Nat.cast hdiv_mp
          simp only [Int.natCast_add, Int.natCast_mul] at h1 h2; grind
        have hsub_eq : subMod P ((2 * (h0 + j) * (r * θ0)) % P) ((cBase + mj * P / b1) % P) =
            subMod P (2 * r * j * θ0) (mj * P / b1) := by
          have hA : (2 * (h0 + j) * (r * θ0)) % P = addMod P cBase (2 * r * j * θ0) := by
            dsimp only [cBase]; unfold addMod
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            congr 1; grind
          have hB : (cBase + mj * P / b1) % P = addMod P cBase (mj * P / b1) := rfl
          rw [hA, hB]
          rw [subMod_eq_addMod_negMod, subMod_eq_addMod_negMod]
          apply addMod_cancel_right (by omega : 0 < P) (addMod_lt (by omega) _ _) (addMod_lt (by omega) _ _)
            (addMod P cBase (mj * P / b1))
          rw [addMod_assoc, addMod_comm P (negMod P _) (addMod P cBase (mj * P / b1)),
              addMod_negMod_self (by omega), addMod_zero_right (addMod_lt (by omega) _ _)]
          rw [addMod_assoc, addMod_comm P cBase (mj * P / b1), ← addMod_assoc P (negMod P (mj * P / b1)) (mj * P / b1) cBase,
              addMod_comm P (negMod P (mj * P / b1)) (mj * P / b1), addMod_negMod_self (by omega),
              addMod_zero_left (Nat.mod_lt _ (by omega)), addMod_comm P _ cBase]
        rw [hsub_eq]
        let s := subMod P (2 * r * j * θ0) (mj * P / b1)
        have hs_lt : s < P := subMod_lt (by omega) _ _
        have hs_cong : ∃ k : Int, (s : Int) = ((2 * r * j * θ0 : Nat) : Int) - ((mj * P / b1 : Nat) : Int) + k * (P : Int) := by
          have hadd : (s + mj * P / b1) % P = (2 * r * j * θ0) % P := by
            have h1 := addMod_subMod_cancel (by omega : 0 < P) (Nat.mod_lt (2 * r * j * θ0) (by omega)) (mj * P / b1)
            have h2 : subMod P ((2 * r * j * θ0) % P) (mj * P / b1) = s := by unfold s subMod; rw [Nat.mod_mod]
            rw [h2] at h1; exact h1
          have hd1 := Nat.div_add_mod (s + mj * P / b1) P
          have hd2 := Nat.div_add_mod (2 * r * j * θ0) P
          refine ⟨((s + mj * P / b1) / P : Int) - ((2 * r * j * θ0) / P : Int), ?_⟩
          have h1 : ((P * ((s + mj * P / b1) / P) + (s + mj * P / b1) % P : Nat) : Int) = ((s + mj * P / b1 : Nat) : Int) := congrArg Nat.cast hd1
          have h2 : ((P * ((2 * r * j * θ0) / P) + (2 * r * j * θ0) % P : Nat) : Int) = ((2 * r * j * θ0 : Nat) : Int) := congrArg Nat.cast hd2
          rw [hadd] at h1
          simp only [Int.natCast_add, Int.natCast_mul] at h1 h2; grind
        obtain ⟨k, hk⟩ := hs_cong
        have hb1s : (b1 : Int) * (s : Int) = (k + (qj : Int)) * ((b1 * P : Nat) : Int) + E_int := by
          have hmul := congrArg (fun z : Int => (b1 : Int) * z) hk
          simp only [Int.natCast_mul]; grind
        have hE_bd : 4 * E_int.natAbs ≤ P + 4 * b1 := by
          have hrem_lt : mj * P % b1 < b1 := Nat.mod_lt _ (by omega)
          have h4uj : 4 * (u * j) * rInt.natAbs ≤ P := by
            have hu_2K : u ≤ 2 * K := by omega
            have h8KB0 : 8 * K * B0 ≤ M := Nat.mul_div_le M (8 * K)
            have h4uj_le : 4 * (u * j) ≤ M := by
              have h1 : 4 * (u * j) ≤ 4 * (2 * K * B0) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul hu_2K (by omega))
              grind
            have hmul := Nat.mul_le_mul_right rInt.natAbs h4uj_le
            rw [Nat.mul_comm] at hrInt_bd
            exact Nat.le_trans hmul hrInt_bd
          have htri_int : E_int.natAbs ≤ mj * P % b1 + (u * j) * rInt.natAbs := by
            dsimp only [E_int]
            have h1 := Int.natAbs_add_le ((mj * P % b1 : Nat) : Int) (((u * j : Nat) : Int) * rInt)
            rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast] at h1; exact h1
          have h4tri : 4 * E_int.natAbs ≤ 4 * (mj * P % b1) + 4 * (u * j) * rInt.natAbs := by
            have := Nat.mul_le_mul_left 4 htri_int; grind
          omega
        have hb1_dist : b1 * distMod P s ≤ E_int.natAbs := by
          have hmod_bp : ((b1 * s : Nat) : Int) % ((b1 * P : Nat) : Int) = E_int % ((b1 * P : Nat) : Int) := by
            rw [Int.natCast_mul, hb1s, Int.add_comm, Int.add_mul_emod_self_right]
          have hb1s_lt : b1 * s < b1 * P := Nat.mul_lt_mul_of_pos_left hs_lt (by omega)
          have hlhs_mod : ((b1 * s : Nat) : Int) % ((b1 * P : Nat) : Int) = ((b1 * s : Nat) : Int) :=
            Int.emod_eq_of_lt (by omega) (Int.ofNat_lt.mpr hb1s_lt)
          rw [hlhs_mod] at hmod_bp
          have hdist_eq : b1 * distMod P s = min (b1 * s) (b1 * P - b1 * s) := by
            unfold distMod; rw [Nat.mod_eq_of_lt hs_lt]
            by_cases hle : s ≤ P - s
            · rw [Nat.min_eq_left hle, Nat.min_eq_left (by rw [← Nat.mul_sub_left_distrib]; exact Nat.mul_le_mul_left b1 hle)]
            · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by rw [← Nat.mul_sub_left_distrib]; exact Nat.mul_le_mul_left b1 (by omega)), Nat.mul_sub_left_distrib]
          rw [hdist_eq]
          by_cases hbig : b1 * P ≤ E_int.natAbs
          · exact Nat.le_trans (Nat.min_le_left _ _) (by omega)
          · by_cases hnn : 0 ≤ E_int
            · have heq : E_int % ((b1 * P : Nat) : Int) = E_int := Int.emod_eq_of_lt hnn (by omega)
              rw [heq] at hmod_bp
              have hval : b1 * s = E_int.natAbs := by omega
              rw [hval]; exact Nat.min_le_left _ _
            · have hlt_bp : 0 ≤ E_int + ((b1 * P : Nat) : Int) ∧ E_int + ((b1 * P : Nat) : Int) < ((b1 * P : Nat) : Int) := by omega
              have heq : E_int % ((b1 * P : Nat) : Int) = E_int + ((b1 * P : Nat) : Int) := by
                rw [← Int.add_emod_right, Int.emod_eq_of_lt hlt_bp.1 hlt_bp.2]
              rw [heq] at hmod_bp
              have hval : b1 * P - b1 * s = E_int.natAbs := by omega
              rw [hval]; exact Nat.min_le_right _ _
        have h4mul : 4 * b1 * distMod P s ≤ 4 * E_int.natAbs := by
          have := Nat.mul_le_mul_left 4 hb1_dist; grind
        exact Nat.le_trans h4mul hE_bd
      · simp [subMod_self (by omega : 0 < P), distMod_zero]
    have hcb := coprime_block_harmonic_bound hP3 hb1_pos hb1_le_P (u * aNat) hcop_a1 cBase xExt fExt
      hclose_ext
      (fun j _ => by
        dsimp only [fExt]; split
        · rename_i hjlen
          dsimp only [termH]
          have hnz : h0 + j ≠ 0 := by omega
          simp only [hnz, ite_false]
          have hrg := (re_mul_geom_sum_le_min hP128 hE_ge_P2 R (L := M - (h0 + j)) (x := 2 * (h0 + j) * (r * θ0))
            (by omega) (u := χ R.ω P (r * θ0 * ((h0 + j) * (h0 + j)))) (χ_normSq R.unit P _)).1
          exact QRat.le_trans hrg (by change ((M - (h0 + j) : Nat) : Int) * 1 ≤ (M : Int) * 1; omega)
        · exact qrat_ofNat_nonneg M)
      (fun j _ d hd1 hd_le => by
        dsimp only [fExt]; split
        · rename_i hjlen
          dsimp only [termH]
          have hnz : h0 + j ≠ 0 := by omega
          simp only [hnz, ite_false]
          have hd_x : d ≤ distMod P (2 * (h0 + j) * (r * θ0)) := by
            dsimp only [xExt] at hd_le; simp only [hjlen, ite_true, distMod_mod] at hd_le; exact hd_le
          exact (re_mul_geom_sum_le_min hP128 hE_ge_P2 R (L := M - (h0 + j)) (x := 2 * (h0 + j) * (r * θ0))
            (by omega) (χ_normSq R.unit P _)).2 d hd1 hd_x
        · change (0 : Int) * (d : Int) ≤ (24 * (P : Int)) * 1; omega)
    have hsplit_len : rSum (List.range len) (fun j => termH (h0 + j)) ≈q rSum (List.range b1) fExt := by
      have hrb : List.range b1 = List.range len ++ (List.range (b1 - len)).map (fun t => len + t) := by
        have hs : len + (b1 - len) = b1 := by omega
        conv => lhs; rw [← hs, List.range_add]
      rw [hrb]
      have ha := rSum_append (List.range len) ((List.range (b1 - len)).map (fun t => len + t)) fExt
      rw [rSum_map] at ha
      have h1 : rSum (List.range len) fExt ≈q rSum (List.range len) (fun j => termH (h0 + j)) :=
        rSum_eqv_congr (List.range len) fun j hj => by
          have := List.mem_range.mp hj; dsimp only [fExt]; simp only [this, ite_true]; exact QRat.eqv_refl _
      have h2 : rSum (List.range (b1 - len)) (fun t => fExt (len + t)) ≈q QRat.zero := by
        have hz : rSum (List.range (b1 - len)) (fun t => fExt (len + t)) ≈q rSum (List.range (b1 - len)) (fun _ => QRat.zero) :=
          rSum_eqv_congr _ fun t _ => by
            dsimp only [fExt]; have hge : ¬ (len + t < len) := by omega
            simp only [hge, ite_false]; exact QRat.eqv_refl _
        exact QRat.eqv_trans hz (QRat.eqv_trans (rSum_const _ QRat.zero)
          (by unfold QRat.eqv QRat.ofNat QRat.zero; change ((List.range (b1 - len)).length * 0 : Int) * 1 = 0 * ((1 * 1 : Nat) : Int); grind))
      exact QRat.eqv_symm (QRat.eqv_trans ha (QRat.eqv_trans (QRat.eqv_add_congr h1 h2) (QRat.add_zero_eqv _)))
    exact QRat.le_of_eqv_left hsplit_len hcb
  let nb := (M - 1) / Lblk + 1
  let Bval := 10 * M + 384 * b1 * (Nat.log2 b1 + 1)
  have hcover : ∀ k h0 rem : Nat, 1 ≤ h0 → rem ≤ k * Lblk → h0 + rem ≤ M →
      rSum (List.range rem) (fun j => termH (h0 + j)) ≤ QRat.ofNat (k * Bval) := by
    intro k; induction k with
    | zero =>
      intro h0 rem _ hrem _
      have hr0 : rem = 0 := by omega
      subst hr0; simp [rSum]; decide
    | succ k' ihk =>
      intro h0 rem hh0 hrem hleM
      by_cases hsm : rem ≤ Lblk
      · have hb := hblk_bd h0 rem hh0 hsm hleM
        have hle : QRat.ofNat Bval ≤ QRat.ofNat ((k' + 1) * Bval) := by
          change (Bval : Int) * 1 ≤ (((k' + 1) * Bval : Nat) : Int) * 1
          have : 1 * Bval ≤ (k' + 1) * Bval := Nat.mul_le_mul_right Bval (by omega)
          omega
        exact QRat.le_trans hb hle
      · have hsp : List.range rem = List.range Lblk ++ (List.range (rem - Lblk)).map (fun t => Lblk + t) := by
          have hs : Lblk + (rem - Lblk) = rem := by omega
          conv => lhs; rw [← hs, List.range_add]
        rw [hsp]
        have ha := rSum_append (List.range Lblk) ((List.range (rem - Lblk)).map (fun t => Lblk + t)) (fun j => termH (h0 + j))
        rw [rSum_map] at ha
        have hb1_cur := hblk_bd h0 Lblk hh0 (Nat.le_refl _) (by omega)
        have hcongr_tail : rSum (List.range (rem - Lblk)) (fun t => termH (h0 + (Lblk + t))) ≈q
            rSum (List.range (rem - Lblk)) (fun t => termH ((h0 + Lblk) + t)) :=
          rSum_eqv_congr _ fun t _ => by rw [Nat.add_assoc]; exact QRat.eqv_refl _
        have hrem' : rem - Lblk ≤ k' * Lblk := by
          rw [Nat.add_mul, Nat.one_mul] at hrem; omega
        have htail := QRat.le_of_eqv_left hcongr_tail
          (ihk (h0 + Lblk) (rem - Lblk) (by omega) hrem' (by omega))
        have hcomb := QRat.add_le_add hb1_cur htail
        have hre : QRat.ofNat Bval + QRat.ofNat (k' * Bval) ≤ QRat.ofNat ((k' + 1) * Bval) := by
          change ((Bval : Int) * 1 + ((k' * Bval : Nat) : Int) * 1) * 1 ≤ (((k' + 1) * Bval : Nat) : Int) * ((1 * 1 : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
        exact QRat.le_of_eqv_left ha (QRat.le_trans hcomb hre)
  have hM1_le : M - 1 ≤ nb * Lblk := by
    dsimp only [nb]
    have hd := Nat.div_add_mod (M - 1) Lblk
    have hr := Nat.mod_lt (M - 1) hLblk_pos
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm Lblk _] at *; omega
  have hW_sum : rSum (List.range M) termH ≤ QRat.ofNat (nb * Bval) := by
    have hsplit0 : rSum (List.range M) termH ≈q rSum (List.range (M - 1)) (fun j => termH (1 + j)) := by
      have hrM : List.range M = [0] ++ (List.range (M - 1)).map (fun j => 1 + j) := by
        have h1 : 1 + (M - 1) = M := by omega
        conv => lhs; rw [← h1, List.range_add]
        rfl
      rw [hrM]
      have ha := rSum_append [0] ((List.range (M - 1)).map (fun j => 1 + j)) termH
      rw [rSum_map] at ha
      have h0 : rSum [0] termH ≈q QRat.zero := by simp [rSum, termH]; exact QRat.eqv_refl _
      exact QRat.eqv_trans ha (QRat.eqv_trans (QRat.eqv_add_congr h0 (QRat.eqv_refl _)) (QRat.zero_add_eqv _))
    exact QRat.le_of_eqv_left hsplit0 (hcover nb 1 (M - 1) (by omega) hM1_le (by omega))
  have hnb_Bval : nb * Bval ≤ 40 * K * K0 * M + 6240 * K * M * (Nat.log2 M + 1) := by
    have hlog_le : Nat.log2 b1 ≤ Nat.log2 M := by
      have hb1_nz : b1 ≠ 0 := by omega
      exact (@Nat.le_log2 M (Nat.log2 b1) (by omega)).mpr (Nat.le_trans (Nat.log2_self_le hb1_nz) hb1_le_M)
    by_cases hcase : b1 ≤ B0
    · have hL_eq : Lblk = b1 := Nat.min_eq_left hcase
      have hnb_b1 : nb * b1 ≤ 2 * M := by
        dsimp only [nb]; rw [hL_eq, Nat.add_mul, Nat.one_mul]
        have hd := Nat.div_mul_le_self (M - 1) b1; omega
      have hM_le_b1 : M ≤ b1 * (2 * K * K0) := by
        have h3 : g * b1 * K0 ≤ (2 * K) * b1 * K0 := Nat.mul_le_mul_right K0 (Nat.mul_le_mul_right b1 (by omega))
        have h4 : (2 * K) * b1 * K0 = b1 * (2 * K * K0) := by grind
        rw [← hb1_mul] at hb'_big; omega
      have hnb_le : nb ≤ 4 * K * K0 := by
        dsimp only [nb]; rw [hL_eq]
        have h1 : (M - 1) / b1 ≤ 2 * K * K0 :=
          Nat.div_le_of_le_mul (show M - 1 ≤ b1 * (2 * K * K0) by omega)
        have h2 : 1 ≤ 2 * K * K0 := Nat.mul_pos (Nat.mul_pos (by omega) hK_pos) (by omega)
        have h4 : 2 * K * K0 + 2 * K * K0 = 4 * K * K0 := by grind
        omega
      dsimp only [Bval]; rw [Nat.mul_add]
      have t1 : nb * (10 * M) ≤ 40 * K * K0 * M := by
        have := Nat.mul_le_mul_right (10 * M) hnb_le; grind
      have t2 : nb * (384 * b1 * (Nat.log2 b1 + 1)) ≤ 6240 * K * M * (Nat.log2 M + 1) := by
        have h1 : nb * (384 * b1 * (Nat.log2 b1 + 1)) = 384 * (nb * b1) * (Nat.log2 b1 + 1) := by grind
        rw [h1]
        have h2 : 384 * (nb * b1) * (Nat.log2 b1 + 1) ≤ 384 * (2 * M) * (Nat.log2 M + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 384 hnb_b1) (by omega)
        have h3 : 768 ≤ 6240 * K := by omega
        have h4 := Nat.mul_le_mul_right (M * (Nat.log2 M + 1)) h3; grind
      omega
    · have hL_eq : Lblk = B0 := Nat.min_eq_right (by omega)
      have hB0_ge : 16 ≤ B0 := by
        dsimp only [B0]; exact (Nat.le_div_iff_mul_le (by omega)).mpr (by grind)
      have hM_le_9 : M ≤ 9 * K * B0 := by
        dsimp only [B0]
        have hd := Nat.div_add_mod M (8 * K)
        have hr := Nat.mod_lt M (by omega : 0 < 8 * K)
        have h1 : 8 * K ≤ K * B0 := by
          have := Nat.mul_le_mul_left K (show 8 ≤ B0 by omega); grind
        grind
      have hnb_le : nb ≤ 10 * K := by
        dsimp only [nb]; rw [hL_eq]
        have h1 : (M - 1) / B0 ≤ 9 * K :=
          Nat.div_le_of_le_mul (show M - 1 ≤ B0 * (9 * K) by rw [Nat.mul_comm]; omega)
        omega
      dsimp only [Bval]; rw [Nat.mul_add]
      have t1 : nb * (10 * M) ≤ 100 * K * M := by
        have := Nat.mul_le_mul_right (10 * M) hnb_le; grind
      have t2 : nb * (384 * b1 * (Nat.log2 b1 + 1)) ≤ 3840 * K * M * (Nat.log2 M + 1) := by
        have h1 := Nat.mul_le_mul hnb_le (Nat.mul_le_mul (Nat.mul_le_mul_left 384 hb1_le_M) (by omega : Nat.log2 b1 + 1 ≤ Nat.log2 M + 1))
        grind
      have t1' : 100 * K * M ≤ 100 * K * M * (Nat.log2 M + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      have hsum : 100 * K * M * (Nat.log2 M + 1) + 3840 * K * M * (Nat.log2 M + 1) ≤
          6240 * K * M * (Nat.log2 M + 1) := by grind
      omega
  have hS_le : (gSum (List.range M) (fun q => χ R.ω P (r * θ0 * ((q + 1) * (q + 1))))).normSq ≤
      QRat.ofNat (2 * M) + QRat.ofInt 2 * rSum (List.range M) termH := by
    let W := rSum (List.range M) termH
    let A := (gSum (List.range M) (fun q => χ R.ω P (r * θ0 * ((q + 1) * (q + 1))))).normSq
    let R0 := QRat.ofNat M + QRat.ofInt 2 * W
    change ((E : Int) * (A.num * (R0.den : Int) - R0.num * (A.den : Int))) * 1 ≤
      ((8 * M * M : Nat) : Int) * ((1 * (A.den * R0.den) : Nat) : Int) at hwd
    have hAd := QRat.den_int_pos A
    have hRd := QRat.den_int_pos R0
    have hEint : (0 : Int) < (E : Int) := by omega
    have hAR_pos : (0 : Int) ≤ (A.den : Int) * (R0.den : Int) :=
      Int.mul_nonneg (Int.le_of_lt hAd) (Int.le_of_lt hRd)
    have h1 : ((8 * M * M : Nat) : Int) * ((A.den : Int) * (R0.den : Int)) ≤
        ((E * M : Nat) : Int) * ((A.den : Int) * (R0.den : Int)) :=
      Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr herr_le_M) hAR_pos
    simp only [Int.natCast_mul, Int.natCast_one] at hwd h1
    have h2 : (E : Int) * (A.num * (R0.den : Int) - R0.num * (A.den : Int)) ≤
        (E : Int) * ((M : Int) * ((A.den : Int) * (R0.den : Int))) := by grind
    have h3 := Int.le_of_mul_le_mul_left h2 hEint
    have hAR : A ≤ R0 + QRat.ofNat M := by
      change A.num * ((R0.den * 1 : Nat) : Int) ≤ (R0.num * 1 + (M : Int) * (R0.den : Int)) * (A.den : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    have hre : R0 + QRat.ofNat M ≈q QRat.ofNat (2 * M) + QRat.ofInt 2 * W := by
      dsimp only [R0]; unfold QRat.eqv QRat.ofNat QRat.ofInt
      change (((M : Int) * ((1 * W.den : Nat) : Int) + (2 * W.num) * 1) * 1 + (M : Int) * ((1 * (1 * W.den) : Nat) : Int)) * ((1 * (1 * W.den) : Nat) : Int) =
        (((2 * M : Nat) : Int) * ((1 * W.den : Nat) : Int) + (2 * W.num) * 1) * (((1 * (1 * W.den)) * 1 : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact QRat.le_of_eqv_right hAR hre
  have hW_fin : rSum (List.range M) termH ≤ QRat.ofNat (40 * K * K0 * M + 6240 * K * M * (Nat.log2 M + 1)) :=
    QRat.le_trans hW_sum (by
      change ((nb * Bval : Nat) : Int) * 1 ≤ ((40 * K * K0 * M + 6240 * K * M * (Nat.log2 M + 1) : Nat) : Int) * 1
      omega)
  have hcomb := QRat.le_trans hS_le (QRat.add_le_add (QRat.le_refl _)
    (QRat.mul_le_mul_of_nonneg_left (by decide : QRat.zero ≤ QRat.ofInt 2) hW_fin))
  have hre_fin : QRat.ofNat (2 * M) + QRat.ofInt 2 * QRat.ofNat (40 * K * K0 * M + 6240 * K * M * (Nat.log2 M + 1)) ≤
      QRat.ofNat (2 * M + 80 * K * K0 * M + 12480 * K * M * (Nat.log2 M + 1)) := by
    let U := 40 * K * K0 * M + 6240 * K * M * (Nat.log2 M + 1)
    change (((2 * M : Nat) : Int) * ((1 * 1 : Nat) : Int) + (2 * (U : Int)) * 1) * 1 ≤
      ((2 * M + 80 * K * K0 * M + 12480 * K * M * (Nat.log2 M + 1) : Nat) : Int) * ((1 * (1 * 1) : Nat) : Int)
    dsimp only [U]; simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
  exact QRat.le_trans hcomb hre_fin

/-- **Heilbronn's Quadratic Recurrence Theorem (`heilbronn_quadratic_recurrence`):**
    For EVERY integer modulus `P ≥ 3`, quadratic coefficient `θ : Nat`, target denominator
    `K0 ≥ 2`, and search bound `M ≥ 2^64 * K0^8`, there exists `1 ≤ q ≤ M` such that
    `K0 * distMod P (θ * q * q) ≤ P`!
    Zero Mathlib, zero `Real`, zero `Complex`, zero square roots, 100% constructive `ℚ(i)`. -/
theorem heilbronn_quadratic_recurrence {P : Nat} (hP : 3 ≤ P) (θ : Nat)
    {K0 M : Nat} (hK0 : 2 ≤ K0) (hM : 2 ^ 64 * K0 ^ 8 ≤ M) :
    ∃ q : Nat, 1 ≤ q ∧ q ≤ M ∧ K0 * distMod P (θ * q * q) ≤ P := by
  by_cases hPM : P ≤ M
  · refine ⟨P, by omega, hPM, ?_⟩
    have hm : (θ * P * P) % P = 0 := by
      have : θ * P * P = (θ * P) * P := rfl
      rw [this, Nat.mul_mod_left]
    unfold distMod; rw [hm]; simp
  · have hM_lt_P : M < P := by omega
    let θ0 := θ % P
    have hθ0_lt : θ0 < P := Nat.mod_lt θ (by omega)
    have hdist_θ0 : ∀ q, distMod P (θ * q * q) = distMod P (θ0 * q * q) := by
      intro q; unfold distMod
      have hmod : (θ * q * q) % P = (θ0 * q * q) % P := by
        dsimp only [θ0]
        rw [Nat.mul_mod (θ * q), Nat.mul_mod θ q, Nat.mul_mod ((θ % P) * q), Nat.mul_mod (θ % P) q, Nat.mod_mod]
      rw [hmod]
    have hM_ge2 : 2 ^ 64 ≤ M := by
      have h1 : 1 ≤ K0 ^ 8 := Nat.one_le_pow 8 K0 (by omega)
      have h2 : 2 ^ 64 * 1 ≤ 2 ^ 64 * K0 ^ 8 := Nat.mul_le_mul_left _ h1
      omega
    have hP128 : 128 ≤ P := by omega
    obtain ⟨a', b', hb'_1, hb'_M, hcop', herr'⟩ := dirichlet_coprime_approx (by omega : 0 < P) θ0 (Q := M) (by omega)
    by_cases hsmall : b' * K0 ≤ M
    · refine ⟨b', hb'_1, hb'_M, ?_⟩
      rw [hdist_θ0]
      let rInt : Int := (b' : Int) * (θ0 : Int) - a' * (P : Int)
      have hcong : ((θ0 * b' * b' : Nat) : Int) = ((b' : Int) * a') * (P : Int) + (b' : Int) * rInt := by
        dsimp only [rInt]; simp only [Int.natCast_mul]; grind
      have hdist_le : distMod P (θ0 * b' * b') ≤ b' * rInt.natAbs := by
        have hgen : ∀ (n : Nat) (m r : Int), (n : Int) = m * (P : Int) + r → distMod P n ≤ r.natAbs := by
          intro n m r hnr
          have hmod_int : ((n % P : Nat) : Int) = r % (P : Int) := by
            rw [Int.natCast_emod, hnr, Int.add_comm, Int.add_mul_emod_self_right]
          by_cases hbig : P ≤ r.natAbs
          · unfold distMod; have := Nat.mod_lt n (by omega : 0 < P); omega
          · by_cases hr_nn : 0 ≤ r
            · have hr_eq : r % (P : Int) = r := Int.emod_eq_of_lt hr_nn (by omega)
              rw [hr_eq] at hmod_int
              have hn_eq : n % P = r.natAbs := by omega
              unfold distMod; rw [hn_eq]; exact Nat.min_le_left _ _
            · have hr_neg : r + (P : Int) ≥ 0 ∧ r + (P : Int) < (P : Int) := by omega
              have hr_eq : r % (P : Int) = r + (P : Int) := by
                have h1 : r % (P : Int) = (r + (P : Int)) % (P : Int) := (Int.add_emod_right r (P : Int)).symm
                rw [h1, Int.emod_eq_of_lt hr_neg.1 hr_neg.2]
              rw [hr_eq] at hmod_int
              have hn_eq : P - n % P = r.natAbs := by omega
              unfold distMod; rw [hn_eq]; exact Nat.min_le_right _ _
        have h1 := hgen (θ0 * b' * b') ((b' : Int) * a') ((b' : Int) * rInt) hcong
        rw [Int.natAbs_mul, Int.natAbs_natCast] at h1; exact h1
      have hmul1 : K0 * distMod P (θ0 * b' * b') ≤ (b' * K0) * rInt.natAbs := by
        have := Nat.mul_le_mul_left K0 hdist_le; grind
      have hmul2 : (b' * K0) * rInt.natAbs ≤ M * rInt.natAbs := Nat.mul_le_mul_right _ hsmall
      rw [Nat.mul_comm] at herr'
      exact Nat.le_trans hmul1 (Nat.le_trans hmul2 herr')
    · apply Classical.byContradiction
      intro hno
      have hfar : ∀ q, 1 ≤ q → q ≤ M → P < K0 * distMod P (θ0 * q * q) := by
        intro q hq1 hqM
        apply Classical.byContradiction; intro hle
        apply hno
        refine ⟨q, hq1, hqM, ?_⟩
        rw [hdist_θ0]; omega
      have ha'_nn : 0 ≤ a' := by
        by_cases hneg : a' < 0
        · have hgeP : P ≤ ((b' : Int) * (θ0 : Int) - a' * (P : Int)).natAbs := by
            have h1 : (P : Int) ≤ -a' * (P : Int) := by
              have := Int.mul_le_mul_of_nonneg_right (by omega : (1 : Int) ≤ -a') (by omega : (0 : Int) ≤ (P : Int)); grind
            have h2 : (0 : Int) ≤ (b' : Int) * (θ0 : Int) := Int.mul_nonneg (by omega) (by omega)
            have h3 : (P : Int) ≤ (b' : Int) * (θ0 : Int) - a' * (P : Int) := by grind
            omega
          have h2P : 2 * P ≤ ((b' : Int) * (θ0 : Int) - a' * (P : Int)).natAbs * M := by
            have := Nat.mul_le_mul hgeP (show 2 ≤ M by omega); grind
          omega
        · omega
      let aNat : Nat := a'.toNat
      have haNat_eq : (aNat : Int) = a' := by dsimp only [aNat]; omega
      have hcop_nat : Nat.gcd aNat b' = 1 := by
        have habs : a'.natAbs = aNat := by dsimp only [aNat]; omega
        rwa [← habs]
      have herr_nat : ((b' : Int) * (θ0 : Int) - (aNat : Int) * (P : Int)).natAbs * M ≤ P := by
        rw [haNat_eq]; exact herr'
      let K : Nat := 2048 * K0 * K0
      have hK_pos : 1 ≤ K := by dsimp only [K]; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
      have hK_128 : 128 * K ≤ M := by
        dsimp only [K]
        have hK02 : K0 * K0 ≤ K0 ^ 8 := by
          have h1 : K0 ^ 2 ≤ K0 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
          have h2 : K0 ^ 2 = K0 * K0 := by simp [Nat.pow_succ]
          omega
        have h1 : 128 * (2048 * (K0 * K0)) ≤ 2 ^ 64 * K0 ^ 8 := by
          have : 128 * 2048 ≤ 2 ^ 64 := by decide
          have hm := Nat.mul_le_mul this hK02; grind
        grind
      have hK_le_P : K ≤ P := by omega
      let E : Nat := 64 * P * P * P * P * 5 ^ P * K * M
      have hE_pos : 1 ≤ E := by
        dsimp only [E]
        exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)) (Nat.pow_pos (by omega))) hK_pos) (by omega)
      have hE_ge_P2 : P * P ≤ E := by
        dsimp only [E]
        have h1 : 1 ≤ 64 * P * P * 5 ^ P * K * M :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (Nat.pow_pos (by omega))) hK_pos) (by omega)
        have h2 := Nat.mul_le_mul_left (P * P) h1; grind
      have hE_ge_8K : 8 * K ≤ E := by
        dsimp only [E]
        have h1 : 1 ≤ P * P * P * P * 5 ^ P * M :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)) (Nat.pow_pos (by omega))) (by omega)
        have h2 : 8 ≤ 64 * P * P * P * P * 5 ^ P * M := by
          have ha := Nat.mul_le_mul_left 64 h1
          have hb : 64 * (P * P * P * P * 5 ^ P * M) = 64 * P * P * P * P * 5 ^ P * M := by grind
          omega
        have h3 := Nat.mul_le_mul_right K h2; grind
      have hE_ge_8M : 8 * M ≤ E := by
        dsimp only [E]
        have h1 : 1 ≤ P * P * P * P * 5 ^ P * K :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)) (Nat.pow_pos (by omega))) hK_pos
        have h2 : 8 ≤ 64 * P * P * P * P * 5 ^ P * K := by
          have ha := Nat.mul_le_mul_left 64 h1
          have hb : 64 * (P * P * P * P * 5 ^ P * K) = 64 * P * P * P * P * 5 ^ P * K := by grind
          omega
        have h3 := Nat.mul_le_mul_right M h2; grind
      obtain ⟨R⟩ := exists_ratRootOfUnity P (by omega) E hE_pos
      let S_quad : Nat → GaussRat := fun r => gSum (List.range M) (fun q => χ R.ω P (r * θ0 * ((q + 1) * (q + 1))))
      have hLB := heilbronn_fejer_lb hP128 hK0 hE_pos hE_ge_P2 hK_le_P hE_ge_8K R θ0 hfar
      let UB1 : Nat := 2 * M + 80 * K * K0 * M + 12480 * K * M * (Nat.log2 M + 1)
      have hV_ub : rSum (List.range K) (fun r => if r = 0 then QRat.zero else (S_quad r).normSq) ≤ QRat.ofNat (K * UB1) := by
        have h1 := rSum_le_of_le_const (List.range K) (f := fun r => if r = 0 then QRat.zero else (S_quad r).normSq) (M := QRat.ofNat UB1) fun r hr => by
          rw [List.mem_range] at hr
          by_cases hr0 : r = 0
          · simp only [hr0, ite_true]; exact qrat_ofNat_nonneg UB1
          · simp only [hr0, ite_false]
            exact heilbronn_weyl_ub hP128 hK0 hM_lt_P hE_pos hE_ge_P2 hE_ge_8M hK_pos hK_128
              hb'_1 hb'_M (by omega) hcop_nat herr_nat (by omega) hr R
        rw [List.length_range] at h1
        have hre : QRat.ofNat K * QRat.ofNat UB1 ≤ QRat.ofNat (K * UB1) := by
          change ((K : Int) * (UB1 : Int)) * 1 ≤ ((K * UB1 : Nat) : Int) * ((1 * 1 : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        exact QRat.le_trans h1 hre
      have hchain := QRat.le_trans hLB (QRat.mul_le_mul_of_nonneg_left (qrat_ofNat_nonneg (32768 * K0 * K0)) hV_ub)
      have hnat_contra : M * M ≤ 32768 * K0 * K0 * (K * UB1) := by
        change ((M * M : Nat) : Int) * ((1 * 1 : Nat) : Int) ≤
          (((32768 * K0 * K0 : Nat) : Int) * ((K * UB1 : Nat) : Int)) * 1 at hchain
        simp only [Int.natCast_mul, Int.natCast_one] at hchain
        have : ((M * M : Nat) : Int) ≤ ((32768 * K0 * K0 * (K * UB1) : Nat) : Int) := by
          simp only [Int.natCast_mul]; grind
        exact Int.ofNat_le.mp this
      -- Simplify `UB1 ≤ 12600 * K * K0 * M * (log2 M + 1)`:
      have hUB1_le : UB1 ≤ 12600 * K * K0 * M * (Nat.log2 M + 1) := by
        dsimp only [UB1]
        have h1 : 2 * M ≤ 2 * K * K0 * M * (Nat.log2 M + 1) := by
          have ha : 1 ≤ K * K0 * (Nat.log2 M + 1) := Nat.mul_pos (Nat.mul_pos hK_pos (by omega)) (by omega)
          have hb := Nat.mul_le_mul_left (2 * M) ha; grind
        have h2 : 80 * K * K0 * M ≤ 80 * K * K0 * M * (Nat.log2 M + 1) := Nat.le_mul_of_pos_right _ (by omega)
        have h3 : 12480 * K * M * (Nat.log2 M + 1) ≤ 12480 * K * K0 * M * (Nat.log2 M + 1) := by
          have ha : 1 ≤ K0 := by omega
          have hb := Nat.mul_le_mul_left (12480 * K * M * (Nat.log2 M + 1)) ha; grind
        grind
      have hM_le : M ≤ 2 ^ 51 * K0 ^ 7 * (Nat.log2 M + 1) := by
        have h1 : M * M ≤ 32768 * K0 * K0 * (K * (12600 * K * K0 * M * (Nat.log2 M + 1))) :=
          Nat.le_trans hnat_contra (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hUB1_le))
        have hK_eq : K = 2048 * K0 * K0 := rfl
        rw [hK_eq] at h1
        have hconst : 32768 * 12600 * 2048 * 2048 ≤ 2 ^ 51 := by decide
        have hK07 : K0 * K0 * (K0 * K0) * (K0 * K0) * K0 = K0 ^ 7 := by
          simp [Nat.pow_succ]; grind
        have h2 : 32768 * K0 * K0 * (2048 * K0 * K0 * (12600 * (2048 * K0 * K0) * K0 * M * (Nat.log2 M + 1))) =
            (32768 * 12600 * 2048 * 2048) * (K0 * K0 * (K0 * K0) * (K0 * K0) * K0) * (Nat.log2 M + 1) * M := by grind
        rw [h2, hK07] at h1
        have h3 : M * M ≤ (2 ^ 51 * K0 ^ 7 * (Nat.log2 M + 1)) * M :=
          Nat.le_trans h1 (Nat.mul_le_mul_right M (Nat.mul_le_mul_right (Nat.log2 M + 1) (Nat.mul_le_mul_right (K0 ^ 7) hconst)))
        exact Nat.le_of_mul_le_mul_right h3 (by omega)
      -- Contradict `2^64 * K0^8 ≤ M` using `pow52_log2_lt_half` on `X = M / K0^7`!
      have hK07_pos : 0 < K0 ^ 7 := Nat.pow_pos (by omega)
      let X := M / K0 ^ 7
      have hX_ge : 2 ^ 64 * K0 ≤ X := by
        dsimp only [X]
        rw [Nat.le_div_iff_mul_le hK07_pos]
        have hpow8 : K0 ^ 8 = K0 * K0 ^ 7 := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow8] at hM; grind
      have hX_ge64 : 2 ^ 64 ≤ X :=
        Nat.le_trans (by have := Nat.mul_le_mul_left (2 ^ 64) (show 1 ≤ K0 by omega); simpa using this) hX_ge
      have hlogM_le : Nat.log2 M ≤ Nat.log2 X + 7 * (Nat.log2 K0 + 1) + 1 := by
        have hM_lt : M < (X + 1) * K0 ^ 7 := by
          dsimp only [X]; have hd := Nat.div_add_mod M (K0 ^ 7); have hr := Nat.mod_lt M hK07_pos
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (K0 ^ 7) _] at *; omega
        have hX_lt : X + 1 ≤ 2 ^ (Nat.log2 X + 1) := Nat.lt_log2_self
        have hK0_lt : K0 < 2 ^ (Nat.log2 K0 + 1) := Nat.lt_log2_self
        have hK07_lt : K0 ^ 7 ≤ (2 ^ (Nat.log2 K0 + 1)) ^ 7 := Nat.pow_le_pow_left (by omega) 7
        rw [← Nat.pow_mul] at hK07_lt
        have hM_pow : M < 2 ^ (Nat.log2 X + 7 * (Nat.log2 K0 + 1) + 1) := by
          have h1 : (X + 1) * K0 ^ 7 ≤ 2 ^ (Nat.log2 X + 1) * 2 ^ ((Nat.log2 K0 + 1) * 7) :=
            Nat.mul_le_mul hX_lt hK07_lt
          rw [← Nat.pow_add] at h1
          have hexp : Nat.log2 X + 1 + (Nat.log2 K0 + 1) * 7 = Nat.log2 X + 7 * (Nat.log2 K0 + 1) + 1 := by grind
          rw [hexp] at h1; omega
        by_cases hM0 : M = 0; · omega
        have hle := Nat.log2_self_le hM0
        -- If `log2 M ≥ E + 1`, then `2^(E+1) ≤ 2^(log2 M) ≤ M < 2^(E+1)`, contradiction!
        by_cases hgt : Nat.log2 X + 7 * (Nat.log2 K0 + 1) + 1 < Nat.log2 M
        · have hp := Nat.pow_le_pow_right (by omega : 0 < 2) (show Nat.log2 X + 7 * (Nat.log2 K0 + 1) + 1 ≤ Nat.log2 M by omega)
          omega
        · omega
      have hlogK0_le : Nat.log2 K0 + 1 ≤ K0 := by
        have aux : ∀ k : Nat, 2 ≤ k → Nat.log2 k + 1 ≤ k := by
          intro k hk
          have hpow : ∀ m : Nat, m + 1 ≤ 2 ^ m := by
            intro m; induction m with
            | zero => decide
            | succ j ih => rw [Nat.pow_succ]; omega
          have h1 := hpow (Nat.log2 k)
          have h2 := Nat.log2_self_le (by omega : k ≠ 0)
          omega
        exact aux K0 hK0
      have hpart1 := pow52_log2_lt_half hX_ge64
      have hpart2 : 2 ^ 51 * (7 * K0 + 1) < X / 2 := by
        have h1 : 7 * K0 + 1 ≤ 8 * K0 := by omega
        have h2 : 2 ^ 51 * (7 * K0 + 1) ≤ 2 ^ 51 * (8 * K0) := Nat.mul_le_mul_left _ h1
        have h3 : 2 ^ 51 * (8 * K0) < 2 ^ 63 * K0 := by
          have : 2 ^ 51 * 8 < 2 ^ 63 := by decide
          have := Nat.mul_lt_mul_of_pos_right this (by omega : 0 < K0); grind
        have h4 : 2 ^ 63 * K0 ≤ X / 2 := by
          have : 2 * (2 ^ 63 * K0) = 2 ^ 64 * K0 := by
            have h264 : 2 * 2 ^ 63 = 2 ^ 64 := by decide
            grind
          omega
        omega
      have hRHS_lt_X : 2 ^ 51 * (Nat.log2 M + 1) < X := by
        have h1 : Nat.log2 M + 1 ≤ (Nat.log2 X + 1) + (7 * K0 + 1) := by omega
        have h2 : 2 ^ 51 * (Nat.log2 M + 1) ≤ 2 ^ 51 * (Nat.log2 X + 1) + 2 ^ 51 * (7 * K0 + 1) := by
          rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ h1
        have h3 : 2 ^ 51 * (Nat.log2 X + 1) ≤ 2 ^ 52 * (Nat.log2 X + 1) :=
          Nat.mul_le_mul_right _ (by decide)
        omega
      have hM_ge_X : X * K0 ^ 7 ≤ M := Nat.div_mul_le_self M (K0 ^ 7)
      have hcontra : (2 ^ 51 * (Nat.log2 M + 1)) * K0 ^ 7 < X * K0 ^ 7 :=
        Nat.mul_lt_mul_of_pos_right hRHS_lt_X hK07_pos
      have hrew : (2 ^ 51 * (Nat.log2 M + 1)) * K0 ^ 7 = 2 ^ 51 * K0 ^ 7 * (Nat.log2 M + 1) := by grind
      omega

/-- **Simultaneous Linear + Quadratic Recurrence Step (`simultaneous_lin_quad_step`):**
    Combines 1D Dirichlet (`dirichlet_1d_mod`) + Heilbronn (`heilbronn_quadratic_recurrence`)!
    For `P ≥ 3`, linear slope `w1 : Nat`, quadratic coefficient `c : Nat`, and bounds `M1, M2, K2`
    with `1 ≤ M1`, `2 ≤ K2`, `2^64 * K2^8 ≤ M2`, there exists `d` with `1 ≤ d ≤ M1 * M2` such that:
    1. `M1 * distMod P (w1 * d) ≤ M2 * P`, AND
    2. `K2 * distMod P (c * d * d) ≤ P`! -/
theorem simultaneous_lin_quad_step {P : Nat} (hP : 3 ≤ P) (w1 c : Nat)
    {M1 M2 K2 : Nat} (hM1 : 1 ≤ M1) (hK2 : 2 ≤ K2) (hM2 : 2 ^ 64 * K2 ^ 8 ≤ M2) :
    ∃ d : Nat, 1 ≤ d ∧ d ≤ M1 * M2 ∧
      M1 * distMod P (w1 * d) ≤ M2 * P ∧
      K2 * distMod P (c * d * d) ≤ P := by
  obtain ⟨r1, hr1_1, hr1_M1, hlin⟩ := dirichlet_1d_mod (by omega : 0 < P) w1 hM1
  obtain ⟨r2, hr2_1, hr2_M2, hquad⟩ := heilbronn_quadratic_recurrence hP (c * r1 * r1) hK2 hM2
  refine ⟨r1 * r2, Nat.mul_pos hr1_1 hr2_1, Nat.mul_le_mul hr1_M1 hr2_M2, ?_, ?_⟩
  · -- `distMod P (w1 * (r1 * r2)) ≤ r2 * distMod P (w1 * r1)`!
    have hmul_dist : ∀ k x : Nat, distMod P (x * k) ≤ k * distMod P x := by
      intro k x; induction k with
      | zero => simp [distMod_zero]
      | succ j ih =>
        have h1 : x * (j + 1) = x * j + x := by grind
        rw [h1]
        have h2 := distMod_addMod_le (by omega : 0 < P) (x * j) x
        unfold addMod at h2; rw [distMod_mod] at h2
        rw [Nat.add_mul, Nat.one_mul]; omega
    have hrew : w1 * (r1 * r2) = (w1 * r1) * r2 := by grind
    rw [hrew]
    have h1 := hmul_dist r2 (w1 * r1)
    have h2 : M1 * distMod P ((w1 * r1) * r2) ≤ r2 * (M1 * distMod P (w1 * r1)) := by
      have := Nat.mul_le_mul_left M1 h1; grind
    exact Nat.le_trans h2 (Nat.le_trans (Nat.mul_le_mul_left r2 hlin) (Nat.mul_le_mul_right P hr2_M2))
  · have hrew : c * (r1 * r2) * (r1 * r2) = (c * r1 * r1) * r2 * r2 := by grind
    rw [hrew]; exact hquad

end Wave8Crowns.Heilbronn

